export function build(isBuild: boolean, finish: () => void) {
  if (!isBuild) return
  finish()
}
export class Session {
  constructor(private recovery?: () => void) {}
  finish() {
    if (!this.recovery) return
    this.recovery()
    this.recovery = undefined
  }
}
export function onChange(window: Window, signal: AbortSignal, current: string | null, render: (value: string) => void) {
  window.addEventListener(
    'change',
    () => {
      if (!current) return
      render(current)
    },
    { signal },
  )
}
