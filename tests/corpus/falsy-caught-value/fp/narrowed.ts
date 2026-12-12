import { runJob } from 'job-runner'

export function attempt(name: string) {
  try {
    runJob(name)
  } catch (e) {
    if (e instanceof Error) {
      return e.message
    }
    return String(e)
  }
  return 'ok'
}

export function logged(name: string) {
  try {
    runJob(name)
  } catch (e) {
    if (e) console.error(e)
  }
  return 'done'
}
