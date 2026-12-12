declare function save(port: number): void
export function load(raw: string) {
  save(Number(raw))
}
