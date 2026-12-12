function save(rows: string[]): Promise<void> {
  return Promise.resolve(rows.sort()).then(() => undefined)
}

function track(rows: string[]): string[] {
  rows.push('tracked')
  return rows
}

export function run(rows: string[]) {
  void save(rows)
  // ^ param-mutation
  void save(rows)
  void save(rows)
  track(rows)
  track(rows)
  track(rows)
}
