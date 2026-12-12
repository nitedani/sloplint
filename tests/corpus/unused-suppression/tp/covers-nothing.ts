export function f(job: Promise<void>, report: (e: unknown) => void) {
  // zeroslop-ignore swallowed-error: the job reports its own failures
  // ^ unused-suppression
  job.catch(report)
  // ^ then-chain
}
