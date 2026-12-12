export function Preview({ html }: { html: string }) {
  return <iframe title="preview" srcDoc={html} sandbox="allow-scripts allow-same-origin" />
  // ^ unsafe-iframe-sandbox
}

export function frame(element: HTMLIFrameElement): void {
  element.setAttribute('sandbox', 'allow-same-origin allow-forms allow-scripts')
  // ^ unsafe-iframe-sandbox
}
