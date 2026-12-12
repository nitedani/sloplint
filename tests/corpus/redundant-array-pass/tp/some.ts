type Task = { done: boolean; tags: string[] }

export function anyDone(tasks: Task[]) {
  return tasks.filter((t) => t.done).length > 0
  // ^ redundant-array-pass
}

export function noneTagged(tasks: Task[], tag: string) {
  return tasks.filter((t) => t.tags.includes(tag)).length === 0
  // ^ redundant-array-pass
}

export function hasOpen(tasks: Task[]) {
  return Boolean(tasks.filter((t) => !t.done).length)
  // ^ redundant-array-pass
}

export function allOpen(tasks: Task[]) {
  return !tasks.filter((t) => t.done).length
  // ^ redundant-array-pass
}
