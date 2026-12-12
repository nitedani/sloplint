export async function readOrDefault(job: Promise<string>) {
  const value = await job.catch(() => 'default')
  return value.trim()
}
export function dispose(job: Promise<void>) {
  return job.catch(() => {})
}
export function parse(text: string) {
  try {
    return new URL(text)
  } catch {
    return undefined
  }
}
export function read(job: () => string) {
  try {
    return { ok: true, value: job() }
  } catch {
    return { ok: false, error: 'could not read' }
  }
}
export function abortable(signal: AbortSignal, job: () => void) {
  try {
    job()
  } catch (error) {
    if (!signal.aborted) throw error
  }
}
