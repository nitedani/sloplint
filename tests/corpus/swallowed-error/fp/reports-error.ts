export function run(job: () => void, report: (e: unknown) => void) {
  try {
    job()
  } catch (e) {
    report(e)
  }
}
export function later(job: () => void, report: (e: unknown) => void) {
  try {
    job()
  } catch (e) {
    setTimeout(() => report(e))
  }
}
export function returned(job: () => void) {
  try {
    job()
    return undefined
  } catch (error) {
    return { error }
  }
}
