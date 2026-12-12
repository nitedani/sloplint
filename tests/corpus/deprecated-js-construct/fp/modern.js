export const empty = { __proto__: null }
export const mode = 0o755

export function parent(object) {
  return Object.getPrototypeOf(object)
}
