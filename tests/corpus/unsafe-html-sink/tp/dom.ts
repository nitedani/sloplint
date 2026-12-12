export async function show(target: HTMLElement, comment: string, response: Response): Promise<void> {
  target.innerHTML = `<p>${comment}</p>`
  // ^ unsafe-html-sink
  target.insertAdjacentHTML('beforeend', await response.text())
  // ^ unsafe-html-sink
  target.outerHTML = location.hash
  // ^ unsafe-html-sink
}
