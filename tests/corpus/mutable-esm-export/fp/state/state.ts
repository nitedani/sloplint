export let mode = 'idle'
// ^ module-state

export function setMode(next: string): void {
  mode = next
}

export const settings = { theme: 'light' }
