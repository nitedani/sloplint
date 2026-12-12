export function indent(lines: string[]) {
  return ' '.repeat(lines.length - 1)
  // ^ numeric-contract-violation
}

export function stop(text: string) {
  const pid = Number(text)
  process.kill(pid)
  // ^ numeric-contract-violation
}
