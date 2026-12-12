declare const noop: () => void
export function start(job: Promise<void>, ok: () => void) {
  job.catch(() => {})
  // ^ swallowed-error then-chain
  job.catch(noop)
  // ^ swallowed-error then-chain
  job.then(ok, () => null)
  // ^ swallowed-error then-chain
  job.catch(function () {
    // ^ swallowed-error then-chain
    return false
  })
}
