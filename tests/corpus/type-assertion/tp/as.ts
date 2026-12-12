export function load(raw: string) {
  return JSON.parse(raw) as { port: number }
  // ^ type-assertion
}
