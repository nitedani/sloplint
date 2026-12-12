type Job = { id: string; ready: boolean }

export function anyReadyLogged(jobs: Job[], seen: string[]) {
  return jobs.filter((j) => {
    seen.push(j.id)
    return j.ready
  }).length > 0
}

export function anyReadyCounted(jobs: Job[]) {
  let checked = 0
  const ready = jobs.filter((j) => {
    checked += 1
    return j.ready
  }).length > 0
  return { ready, checked }
}

export function noneValid(jobs: Job[], validate: (job: Job) => boolean) {
  return jobs.filter((j) => validate(j)).length === 0
}

export function anyThrowing(jobs: Job[]) {
  return jobs.filter((j) => {
    if (!j.id) throw new Error(`job without an id: ${j.ready}`)
    return j.ready
  }).length !== 0
}

export function anyByName(jobs: Job[], isReady: (job: Job) => boolean) {
  return jobs.filter(isReady).length > 0
}

export function noneMarked(jobs: Job[], marks: Map<string, boolean>) {
  return jobs.filter((j) => marks.delete(j.id)).length === 0
}
