export function render(page: { note: string }, isReady: boolean, notify: () => void) {
  const note = page.note
  const nothing = note.length === 0
  if (!note || !nothing) notify()
  // ^ boolean-coercion-trap
  return !isReady
}
