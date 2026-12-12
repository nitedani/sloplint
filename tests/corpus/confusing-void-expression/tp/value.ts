declare function log(message: string): void
export function run() {
  const result = log('started')
  // ^ confusing-void-expression
  return result
}
