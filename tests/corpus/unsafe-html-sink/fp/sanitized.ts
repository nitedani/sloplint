declare const DOMPurify: { sanitize(html: string): string }

export function show(target: HTMLElement, comment: string, escapeHtml: (s: string) => string): void {
  target.innerHTML = DOMPurify.sanitize(comment)
  target.innerHTML = `<p>${escapeHtml(comment)}</p>`
  target.innerHTML = ''
  target.textContent = comment
}
