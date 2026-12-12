export function showHash(target: HTMLElement): void {
  const fragment = location.hash.slice(1)
  target.innerHTML = fragment
  // ^ unsafe-html-sink
}
