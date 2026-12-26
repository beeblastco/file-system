{{- define "file-system.fullname" -}}
{{- if contains "file-system" .Release.Name -}}
{{- .Release.Name | trunc 63 | trimSuffix "-" -}}
{{- else -}}
{{- printf "%s-file-system" .Release.Name | trunc 63 | trimSuffix "-" -}}
{{- end -}}
{{- end -}}

{{- define "file-system.labels" -}}
app.kubernetes.io/name: file-system
app.kubernetes.io/instance: {{ .Release.Name }}
app.kubernetes.io/version: {{ .Chart.AppVersion | quote }}
app.kubernetes.io/managed-by: {{ .Release.Service }}
helm.sh/chart: {{ printf "%s-%s" .Chart.Name .Chart.Version }}
{{- end -}}

{{- define "file-system.selector" -}}
app.kubernetes.io/name: file-system
app.kubernetes.io/instance: {{ .Release.Name }}
{{- end -}}

{{- define "file-system.secretName" -}}
{{- .Values.secrets.existingSecret | default (printf "%s-secrets" (include "file-system.fullname" .)) -}}
{{- end -}}

{{- define "file-system.driverName" -}}file-system.csi.beeblast.co{{- end -}}

{{- define "file-system.csiTls" -}}
{{- if kindIs "bool" .Values.csi.tls -}}{{ .Values.csi.tls }}{{- else -}}{{ ne .Values.server.tls.secretName "" }}{{- end -}}
{{- end -}}

{{- define "file-system.caSecretName" -}}
{{- .Values.csi.caSecretName | default .Values.server.tls.secretName -}}
{{- end -}}

{{- define "file-system.mountAddress" -}}
{{- .Values.csi.server | default (printf "%s.%s.svc:%v" (include "file-system.fullname" .) .Release.Namespace .Values.server.service.port) -}}
{{- end -}}

{{- define "file-system.adminUrl" -}}
{{- $scheme := ternary "https" "http" (eq (include "file-system.csiTls" .) "true") -}}
{{- .Values.csi.adminUrl | default (printf "%s://%s-admin.%s.svc:%v" $scheme (include "file-system.fullname" .) .Release.Namespace .Values.server.service.adminPort) -}}
{{- end -}}
