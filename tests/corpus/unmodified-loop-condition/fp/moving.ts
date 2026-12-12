import { poll } from 'job-runner'

export function countUp(limit: number) {
  let i = 0
  while (i < limit) {
    i += 1
  }
  return i
}

export function waitFor(ready: boolean) {
  let attempts = 0
  while (!ready) {
    attempts += 1
    if (attempts > 10) break
  }
  return attempts
}

export function polled(done: boolean) {
  let rounds = 0
  while (!done) {
    rounds += poll()
  }
  return rounds
}
