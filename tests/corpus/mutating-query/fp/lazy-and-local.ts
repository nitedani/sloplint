import { Component } from 'react'

const lengths = new Map<string, number>()
let config: { debug: boolean } | undefined
let instance: object | null = null
const failures = new Set<unknown>()

export function getLength(key: string) {
  let length = lengths.get(key)
  if (!length) {
    length = key.length
    lengths.set(key, length)
  }
  return length
}

export function getConfig() {
  config ??= { debug: false }
  return config
}

export function getInstance() {
  if (instance) return instance
  instance = {}
  return instance
}

export function getOrCreateSession(id: string) {
  lengths.set(id, 1)
  return id
}

export function getTotal(items: number[]) {
  let total = 0
  items.forEach((item) => {
    total += item
  })
  return total
}

export function getShared(key: string) {
  const all = (globalThis.shared = globalThis.shared || {})
  return all[key]
}

export function getSorted(rows: string[]) {
  const copy = [...rows]
  copy.sort()
  return copy
}

export class Boundary extends Component {
  static getDerivedStateFromError(error: unknown) {
    failures.add(error)
    return { failed: true }
  }
}

export function getHandler() {
  return (event: { count: number }) => {
    event.count += 1
  }
}

const loaded = new Set<string>()

// The returned method writes when it is called, not when the query runs.
export function getLoader() {
  return {
    load(key: string) {
      loaded.add(key)
    },
  }
}
