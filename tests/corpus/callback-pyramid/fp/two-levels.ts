export function load(paths: string[], read: (path: string) => Promise<string>) {
  return Promise.all(paths.map((path) => read(path)))
}
export function bump(rows: number[][]) {
  return rows.map((row) => row.map((cell) => cell + 1))
}
