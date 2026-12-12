export function check(flags: Record<string, boolean>, name: string): boolean {
  const present = name in flags
  return !present
}
