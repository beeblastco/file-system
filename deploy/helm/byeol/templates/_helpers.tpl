{{- define "byeol.fullname" -}}
{{- if contains "byeol" .Release.Name -}}
{{- .Release.Name | trunc 63 | trimSuffix "-" -}}
{{- else -}}
{{- printf "%s-byeol" .Release.Name | trunc 63 | trimSuffix "-" -}}
{{- end -}}
{{- end -}}

{{- define "byeol.labels" -}}
app.kubernetes.io/name: byeol
app.kubernetes.io/instance: {{ .Release.Name }}
app.kubernetes.io/version: {{ .Chart.AppVersion | quote }}
app.kubernetes.io/managed-by: {{ .Release.Service }}
helm.sh/chart: {{ printf "%s-%s" .Chart.Name .Chart.Version }}
{{- end -}}

{{- define "byeol.selector" -}}
app.kubernetes.io/name: byeol
app.kubernetes.io/instance: {{ .Release.Name }}
{{- end -}}

{{- define "byeol.secretName" -}}
{{- .Values.secrets.existingSecret | default (printf "%s-secrets" (include "byeol.fullname" .)) -}}
{{- end -}}

{{- define "byeol.driverName" -}}byeol.csi.beeblast.co{{- end -}}

{{- define "byeol.csiTls" -}}
{{- if kindIs "bool" .Values.csi.tls -}}{{ .Values.csi.tls }}{{- else -}}{{ ne .Values.server.tls.secretName "" }}{{- end -}}
{{- end -}}

{{- define "byeol.caSecretName" -}}
{{- .Values.csi.caSecretName | default .Values.server.tls.secretName -}}
{{- end -}}

{{- define "byeol.mountAddress" -}}
{{- .Values.csi.server | default (printf "%s.%s.svc:%v" (include "byeol.fullname" .) .Release.Namespace .Values.server.service.port) -}}
{{- end -}}

{{- define "byeol.adminUrl" -}}
{{- $scheme := ternary "https" "http" (eq (include "byeol.csiTls" .) "true") -}}
{{- .Values.csi.adminUrl | default (printf "%s://%s-admin.%s.svc:%v" $scheme (include "byeol.fullname" .) .Release.Namespace .Values.server.service.adminPort) -}}
{{- end -}}
