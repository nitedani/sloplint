declare function save(port: number): void
export function load(raw: string) {
  save(JSON.parse(raw))
  // ^ unsafe-argument
}
