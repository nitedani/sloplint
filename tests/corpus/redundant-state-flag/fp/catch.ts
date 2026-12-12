export function run(task: () => void) {
  let error: unknown
  let hasError = false
  try {
    task()
  } catch (e) {
    error = e
    hasError = true
  }
  return { error, hasError }
}
