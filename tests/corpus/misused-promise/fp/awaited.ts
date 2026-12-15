async function save(n: number): Promise<void> {
  // ^ unread-response-body-leak
  await fetch(`/numbers/${n}`, { method: 'POST' })
}
export async function saveAll(numbers: number[]) {
  await Promise.all(numbers.map((n) => save(n)))
  // ^ unbounded-concurrency
}
