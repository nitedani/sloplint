export function run(task: () => void) {
  try {
    task()
  } catch (error) {
  // ^ rethrow-only-catch
    throw error
  }
}
