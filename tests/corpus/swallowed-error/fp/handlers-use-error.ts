export function start(job: Promise<void>, report: (e: unknown) => void, ok: () => void) {
  job.catch((e) => report(e))
  job.then(ok, report)
  job.catch(report).finally(ok)
}
