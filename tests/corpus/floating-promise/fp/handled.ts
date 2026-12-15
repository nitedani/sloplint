async function save(data: string): Promise<void> {
  // ^ unread-response-body-leak
  await fetch('/save', { method: 'POST', body: data })
}
export async function onSubmit(data: string) {
  await save(data)
}
export function onClick(data: string) {
  void save(data)
}
export function onLeave(data: string) {
  return save(data.trim())
}
