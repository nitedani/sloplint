async function save(data: string): Promise<void> {
  await fetch('/save', { method: 'POST', body: data })
}
export function onSubmit(data: string) {
  save(data)
  // ^ floating-promise
}
