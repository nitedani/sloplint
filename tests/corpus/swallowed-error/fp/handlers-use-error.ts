export function start(job: Promise<void>, report: (e: unknown) => void, ok: () => void) {
  job.catch((e) => report(e))
  // ^ unchecked-rejection-parameter then-chain
  job.then(ok, report)
  // ^ then-chain
  job.catch(report).finally(ok)
  // ^ then-chain
}
