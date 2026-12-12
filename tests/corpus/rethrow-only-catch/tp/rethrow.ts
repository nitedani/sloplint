export function run(task: () => void) {
  try {
    task()
  } catch (error) {
  // ^ rethrow-only-catch
    throw error
  }
}

export function runWithCleanup(task: () => void, cleanup: () => void) {
  try {
    task()
  } catch (error) {
  // ^ rethrow-only-catch
    throw error
  } finally {
    cleanup()
  }
}
