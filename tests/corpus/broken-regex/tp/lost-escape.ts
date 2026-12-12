const PLAIN = new RegExp('^\d+\.json$')
// ^ broken-regex

export function isJson(file: string, ext: string): boolean {
  const built = new RegExp(`\w+\.${ext}$`)
  // ^ broken-regex
  return PLAIN.test(file) || built.test(file)
}
