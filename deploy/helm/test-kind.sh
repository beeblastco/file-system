#!/bin/sh
# End-to-end test of the chart on a throwaway kind cluster: installs the server and the CSI
# driver with TLS, provisions an RWX PVC, mounts it in two pods on two nodes that read each
# other's writes, checks a read-only mount, a static PV, that deleting a pod revokes its session
# and that deleting the PVC trashes the disk, then deletes the cluster. Needs docker, kind, helm, kubectl, openssl and curl.
# Usage: deploy/helm/test-kind.sh. KEEP=1 keeps the cluster for debugging.
set -eu

CLUSTER=${CLUSTER:-file-system-csi-test}
NS=file-system
IMAGE=file-system-csi:kind-test
ROOT=$(realpath "$(dirname "$0")/../..")
WORK=$(mktemp -d)
# The cluster's credentials stay in $WORK, never in the user's kubeconfig.
export KUBECONFIG="$WORK/kubeconfig"
ADMIN_PORT=$((30000 + $$ % 20000))
FORWARD=

main() {
	trap cleanup EXIT
	step "building $IMAGE"
	docker build -q --network host -f "$ROOT/csi/Dockerfile" -t "$IMAGE" \
		--build-arg "CARGO_BUILD_JOBS=${CARGO_BUILD_JOBS:-2}" "$ROOT" >/dev/null
	step "creating kind cluster $CLUSTER"
	kind create cluster --name "$CLUSTER" --wait 120s --config - >/dev/null <<-EOF
		kind: Cluster
		apiVersion: kind.x-k8s.io/v1alpha4
		nodes:
		  - role: control-plane
		  - role: worker
		  - role: worker
	EOF
	for image in "$IMAGE" busybox:1.37 $(sidecar_images); do
		[ "$image" = "$IMAGE" ] || docker pull -q "$image" >/dev/null
		kind load docker-image --name "$CLUSTER" "$image" >/dev/null
	done
	install_chart
	check_rwx_across_nodes
	check_read_only
	check_static_pv
	check_delete_trashes_the_disk
	echo "PASS: kind test"
}

check_delete_trashes_the_disk() {
	step "deleting the PVC trashes its disk"
	kubectl -n "$NS" delete pod writer-a writer-b reader --wait=true >/dev/null
	kubectl -n "$NS" delete pvc shared --wait=true >/dev/null
	for _ in $(seq 60); do
		[ "$(admin GET "/v1/disks/$DISK" -o /dev/null -w '%{http_code}')" = 404 ] && return 0
		sleep 2
	done
	fail "disk $DISK is still live after its PVC was deleted"
}

check_read_only() {
	step "a readOnly pod reads and cannot write"
	pod reader "$WORKER_A" shared true
	[ "$(kubectl -n "$NS" exec reader -- cat /data/from-a)" = "hello from a" ] || fail "reader cannot read"
	if kubectl -n "$NS" exec reader -- sh -c 'echo x > /data/from-reader' 2>/dev/null; then
		fail "a read-only mount took a write"
	fi
}

check_rwx_across_nodes() {
	step "provisioning an RWX PVC"
	kubectl -n "$NS" apply -f - >/dev/null <<-EOF
		apiVersion: v1
		kind: PersistentVolumeClaim
		metadata: { name: shared }
		spec:
		  accessModes: [ReadWriteMany]
		  storageClassName: file-system
		  resources: { requests: { storage: 1Gi } }
	EOF
	kubectl -n "$NS" wait --for=jsonpath='{.status.phase}'=Bound pvc/shared --timeout=120s >/dev/null
	DISK=$(kubectl -n "$NS" get pvc shared -o jsonpath='{.spec.volumeName}')
	[ "$(admin GET "/v1/disks/$DISK" -o /dev/null -w '%{http_code}')" = 200 ] ||
		fail "the admin API has no disk $DISK"
	step "two pods on two nodes see each other's writes"
	pod writer-a "$WORKER_A" shared false
	pod writer-b "$WORKER_B" shared false
	kubectl -n "$NS" exec writer-a -- sh -c 'echo "hello from a" > /data/from-a'
	wait_for writer-b /data/from-a "hello from a"
	kubectl -n "$NS" exec writer-b -- sh -c 'echo "hello from b" > /data/from-b'
	wait_for writer-a /data/from-b "hello from b"
}

# check_session_revoked <disk> <pod uid>: unpublishing the pod's volume revoked its session,
# as the disk's revocation record in the server's store shows.
check_session_revoked() {
	step "deleting a pod revokes its session on the disk"
	for _ in $(seq 30); do
		kubectl -n "$NS" exec deploy/file-system -- cat "/data/store/disks/$1/revoked" 2>/dev/null |
			grep -q "\"$2\"" && return 0
		sleep 1
	done
	fail "session $2 is not revoked on disk $1"
}

check_static_pv() {
	step "a static PV mounts a disk made through the admin API"
	admin PUT /v1/disks/static-disk -o /dev/null
	kubectl apply -f - >/dev/null <<-EOF
		apiVersion: v1
		kind: PersistentVolume
		metadata: { name: file-system-static }
		spec:
		  capacity: { storage: 1Gi }
		  accessModes: [ReadWriteMany]
		  persistentVolumeReclaimPolicy: Retain
		  storageClassName: ""
		  csi: { driver: file-system.csi.beeblast.co, volumeHandle: static-disk }
		---
		apiVersion: v1
		kind: PersistentVolumeClaim
		metadata: { name: static, namespace: $NS }
		spec:
		  accessModes: [ReadWriteMany]
		  storageClassName: ""
		  volumeName: file-system-static
		  resources: { requests: { storage: 1Gi } }
	EOF
	pod static-writer "$WORKER_B" static false
	kubectl -n "$NS" exec static-writer -- sh -c 'echo static > /data/s.txt && sync'
	POD_UID=$(kubectl -n "$NS" get pod static-writer -o jsonpath='{.metadata.uid}')
	kubectl -n "$NS" delete pod static-writer --wait=true >/dev/null
	check_session_revoked static-disk "$POD_UID"
	[ "$(admin GET '/v1/disks/static-disk/file?path=s.txt')" = static ] ||
		fail "the static disk does not hold what the pod wrote"
	kubectl -n "$NS" delete pvc static --wait=true >/dev/null
	kubectl delete pv file-system-static --wait=true >/dev/null
}

install_chart() {
	step "installing the chart with TLS"
	kubectl create namespace "$NS" >/dev/null
	openssl req -x509 -newkey rsa:2048 -nodes -days 1 -subj /CN=file-system-test-ca \
		-keyout "$WORK/ca.key" -out "$WORK/ca.crt" 2>/dev/null
	openssl req -newkey rsa:2048 -nodes -subj /CN=file-system -keyout "$WORK/tls.key" \
		-out "$WORK/tls.csr" 2>/dev/null
	printf 'subjectAltName=DNS:file-system.%s.svc,DNS:file-system-admin.%s.svc,DNS:localhost\n' "$NS" "$NS" \
		>"$WORK/san.ext"
	openssl x509 -req -in "$WORK/tls.csr" -CA "$WORK/ca.crt" -CAkey "$WORK/ca.key" \
		-CAcreateserial -days 1 -extfile "$WORK/san.ext" -out "$WORK/tls.crt" 2>/dev/null
	kubectl -n "$NS" create secret generic file-system-tls --from-file="$WORK/tls.crt" \
		--from-file="$WORK/tls.key" --from-file="$WORK/ca.crt" >/dev/null
	helm install file-system "$ROOT/deploy/helm/file-system" -n "$NS" --wait --timeout 5m \
		--set server.store=file:///data/store \
		--set server.tls.secretName=file-system-tls \
		--set server.image.repository=file-system-csi --set server.image.tag=kind-test \
		--set server.image.pullPolicy=Never \
		--set csi.image.repository=file-system-csi --set csi.image.tag=kind-test \
		--set csi.image.pullPolicy=Never >/dev/null
	WORKER_A=$CLUSTER-worker
	WORKER_B=$CLUSTER-worker2
	ADMIN_SECRET=$(kubectl -n "$NS" get secret file-system-secrets -o jsonpath='{.data.admin-secret}' | base64 -d)
	kubectl -n "$NS" port-forward svc/file-system-admin "$ADMIN_PORT:7071" >"$WORK/forward.log" 2>&1 &
	FORWARD=$!
	for _ in $(seq 50); do
		curl -sf --cacert "$WORK/ca.crt" "https://localhost:$ADMIN_PORT/healthz" >/dev/null && return 0
		sleep 0.2
	done
	fail "the admin port did not answer through port-forward"
}

# admin <method> <path> [curl args]: one admin API call over TLS through the port-forward.
admin() {
	method=$1
	path=$2
	shift 2
	curl -s --cacert "$WORK/ca.crt" -X "$method" -H "Authorization: Bearer $ADMIN_SECRET" \
		"$@" "https://localhost:$ADMIN_PORT$path"
}

cleanup() {
	status=$?
	[ -z "$FORWARD" ] || kill "$FORWARD" 2>/dev/null || true
	if [ "$status" != 0 ] && kubectl -n "$NS" get pods >/dev/null 2>&1; then
		kubectl -n "$NS" get pods -o wide || true
		kubectl -n "$NS" logs -l app.kubernetes.io/component=csi-node -c node --tail 30 || true
		kubectl -n "$NS" logs -l app.kubernetes.io/component=csi-controller --all-containers --tail 30 || true
		kubectl -n "$NS" logs -l app.kubernetes.io/component=server --tail 30 || true
	fi
	if [ "${KEEP:-0}" = 1 ]; then
		echo "kept cluster $CLUSTER; KUBECONFIG=$KUBECONFIG"
	else
		kind delete cluster --name "$CLUSTER" >/dev/null 2>&1 || true
		rm -rf "$WORK"
	fi
	exit "$status"
}

fail() {
	echo "FAIL: $*" >&2
	exit 1
}

# pod <name> <node> <claim> <readOnly>: a busybox pod on <node> with the claim at /data.
pod() {
	kubectl -n "$NS" apply -f - >/dev/null <<-EOF
		apiVersion: v1
		kind: Pod
		metadata: { name: $1 }
		spec:
		  nodeName: $2
		  terminationGracePeriodSeconds: 1
		  containers:
		    - name: main
		      image: busybox:1.37
		      command: [sleep, "3600"]
		      volumeMounts: [{ name: data, mountPath: /data }]
		  volumes:
		    - name: data
		      persistentVolumeClaim: { claimName: $3, readOnly: $4 }
	EOF
	kubectl -n "$NS" wait --for=condition=Ready "pod/$1" --timeout=120s >/dev/null
}

sidecar_images() {
	helm show values "$ROOT/deploy/helm/file-system" | awk '/image: registry.k8s.io/ { print $2 }'
}

step() {
	echo "== $*"
}

# wait_for <pod> <file> <content>: other mounts see a write once the server asked them to pull.
wait_for() {
	for _ in $(seq 50); do
		[ "$(kubectl -n "$NS" exec "$1" -- cat "$2" 2>/dev/null)" = "$3" ] && return 0
		sleep 0.2
	done
	fail "$1 does not see $2"
}

main
