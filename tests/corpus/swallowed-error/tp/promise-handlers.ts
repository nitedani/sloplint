declare const noop: () => void
export function start(job: Promise<void>, ok: () => void) {
  job.catch(() => {})
  // ^ swallowed-error
  void job.catch(noop)
  // ^ swallowed-error
  job.then(ok, function () {})
  // ^ swallowed-error
}
