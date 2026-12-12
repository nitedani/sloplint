function later(code: string | (() => void)): void {
  setTimeout(code, 10)
  // ^ implied-eval
}

export function schedule(): void {
  later('console.info("tick")')
  // ^ implied-eval
}
