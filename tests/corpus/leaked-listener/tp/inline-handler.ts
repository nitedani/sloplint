export function track(target: EventTarget, log: (type: string) => void) {
  target.addEventListener('click', () => log('click'))
  // ^ leaked-listener
}
