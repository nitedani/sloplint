function escapeJavaScriptExpression(js: string): string {
  return js.replace(/</g, '\\u003c')
}

function escapeAttributeValue(value: string): string {
  return value.replace(/&/g, '&amp;').replace(/"/g, '&quot;')
}

export function titleScript(title: string): string {
  return `<script>document.title = ${escapeJavaScriptExpression(JSON.stringify(title))}</script>`
}

export function attribute(name: string, value: string): string {
  return `${name}="${escapeAttributeValue(value)}"`
}

export function text(body: string): string {
  return `<p>${JSON.stringify(body)}</p>`
}
