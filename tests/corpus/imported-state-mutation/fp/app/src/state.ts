export const HEADER = 0
export const STATUS = { ok: 1 }
export const items: string[] = []
// ^ module-state
export function addItem(text: string) {
  items.push(text)
}
