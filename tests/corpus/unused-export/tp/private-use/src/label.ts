export type Label = { text: string }
// ^ unused-export
export function show(text: string) {
  const value: Label = { text }
  return value.text
}
