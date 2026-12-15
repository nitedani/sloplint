async function save(data: string): Promise<void> {
  // ^ unread-response-body-leak
  await fetch('/save', { method: 'POST', body: data })
}
export function onSubmit(data: string) {
  save(data)
  // ^ floating-promise
}
