import { runJob } from 'job-runner'

export function attempt(name: string) {
  let failure: unknown
  try {
    runJob(name)
  } catch (e) {
    failure = e
  }
  if (failure) {
    // ^ falsy-caught-value
    return { ok: false, failure }
  }
  return { ok: true }
}
