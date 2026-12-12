export function run(job: () => void) {
  try {
    job()
  } catch (error: any) {
    throw new Error(String(error.message), { cause: error })
    // ^ unsafe-any-leak
  }
}
export function memo<F extends (...args: any[]) => any>(fn: F): F {
  return fn
}
export function keys<T extends Record<string, any>>(value: T): string[] {
// ^ single-use-type-parameter
  return Object.keys(value)
}
export function format(value: string): string
export function format(value: number): string
export function format(value: any): string {
  return String(value)
}
