export function Video() {
  return <iframe title="video" src="https://www.youtube-nocookie.com/embed/x" sandbox="allow-scripts allow-same-origin" />
}

export function Preview({ html }: { html: string }) {
  return <iframe title="preview" srcDoc={html} sandbox="allow-scripts" />
}
