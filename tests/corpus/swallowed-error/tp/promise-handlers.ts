declare const noop: () => void
export function start(job: Promise<void>, ok: () => void) {
  job.catch(() => {})
  // ^ swallowed-error
  job.catch(noop)
  // ^ swallowed-error
  job.then(ok, () => null)
  // ^ swallowed-error
  job.catch(function () {
    // ^ swallowed-error
    return false
  })
}
