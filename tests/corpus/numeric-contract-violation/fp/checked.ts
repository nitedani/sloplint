export function indent(lines: string[]) {
  if (lines.length === 0) return ''
  return ' '.repeat(lines.length - 1)
}

export function stop(text: string) {
  const pid = Number(text)
  if (!Number.isInteger(pid) || pid <= 0) return
  process.kill(pid)
}

export function fixed(value: number) {
  return value.toFixed(2)
}
