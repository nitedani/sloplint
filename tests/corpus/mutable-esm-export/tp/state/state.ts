export let mode = 'idle'
// ^ mutable-esm-export module-state

export function setMode(next: string): void {
  mode = next
}
