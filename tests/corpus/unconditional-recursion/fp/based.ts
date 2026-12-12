export function countdown(n: number): number {
  if (n <= 0) return 0
  return countdown(n - 1) + 1
}

export async function poll(check: () => Promise<boolean>): Promise<void> {
  if (await check()) return
  await new Promise((resolve) => setTimeout(resolve, 100))
  return poll(check)
}
