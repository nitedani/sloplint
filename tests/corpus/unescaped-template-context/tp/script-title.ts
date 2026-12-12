export function titleScript(title: string, nonceAttr: string): string {
  return `<script${nonceAttr}>document.title = ${JSON.stringify(title)}</script>`
  // ^ unescaped-template-context
}
