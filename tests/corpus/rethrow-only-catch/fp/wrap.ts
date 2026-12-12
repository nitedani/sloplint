export function run(task: () => void) {
  try {
    task()
  } catch (error) {
    throw new Error('the task failed', { cause: error })
  }
}
