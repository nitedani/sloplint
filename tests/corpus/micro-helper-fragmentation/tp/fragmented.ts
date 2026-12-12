function trim(text: string): string {
  return text.trim()
}
function lower(text: string): string {
  return text.toLowerCase()
}
function dashes(text: string): string {
  return text.replaceAll(' ', '-')
}
function strip(text: string): string {
  return text.replaceAll(/[^a-z0-9-]/g, '')
}
function cap(text: string): string {
  return text.slice(0, 64)
}

export function slug(title: string): string {
  // ^ micro-helper-fragmentation
  const trimmed = trim(title)
  const lowered = lower(trimmed)
  const dashed = dashes(lowered)
  const stripped = strip(dashed)
  return cap(stripped)
}
