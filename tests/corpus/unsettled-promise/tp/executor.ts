export function delay(ms: number, cancelled: boolean) {
  return new Promise<void>((resolve) => {
  // ^ unsettled-promise
    if (cancelled) return
    setTimeout(resolve, ms)
  })
}
