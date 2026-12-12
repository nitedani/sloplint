export function start(job: Promise<void>, report: (e: unknown) => void, ok: () => void) {
  job.catch((e) => report(e))
  // ^ unchecked-rejection-parameter
  job.then(ok, report)
  job.catch(report).finally(ok)
  // ^ then-chain
}
