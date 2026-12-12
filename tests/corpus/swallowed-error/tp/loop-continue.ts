export function sizes(paths: string[], stat: (p: string) => number) {
  const out: number[] = []
  for (const p of paths) {
    try {
      out.push(stat(p))
    } catch (e) {
      // ^ swallowed-error
      continue
    }
  }
  return out
}
