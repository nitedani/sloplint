export function names(list: string[]) {
  return [...list].sort()
}
export function ranks(scores: number[]) {
  return [...scores].sort((a, b) => a - b)
}
