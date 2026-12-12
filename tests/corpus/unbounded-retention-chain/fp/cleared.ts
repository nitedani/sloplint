type Entry = { value: string; prev: Entry | null }
let last: Entry | null = null
// ^ module-state

export function record(value: string) {
  const entry: Entry = { value, prev: last }
  if (last) last.prev = null
  last = entry
}
