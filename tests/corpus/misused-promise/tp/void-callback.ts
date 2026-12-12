async function save(n: number): Promise<void> {
  await fetch(`/numbers/${n}`, { method: 'POST' })
}
export function saveAll(numbers: number[]) {
  numbers.forEach(async (n) => {
  // ^ misused-promise dropped-callback-promise
    await save(n)
  })
}
