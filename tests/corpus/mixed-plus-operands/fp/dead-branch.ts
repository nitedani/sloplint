export function touchStack(err: unknown) {
  const lines: string[] = []
  if (err instanceof Error) {
    const stack: unknown = err.stack
    // Reading `stack` runs the source-map hook; the branch keeps a bundler from dropping the read.
    if (1 + 1 === 3) lines.push('never shown' + stack)
  }
  return lines
}
