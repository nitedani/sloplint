export function ordered(job: Promise<string>, wrap: (value: string) => string, recover: (error: unknown) => string) {
  return job.then(wrap, recover)
}
export async function awaited(job: Promise<string>, wrap: (value: string) => string, recover: (error: unknown) => string) {
  const value = await job.catch(recover)
  return value + await job.then(wrap)
}
