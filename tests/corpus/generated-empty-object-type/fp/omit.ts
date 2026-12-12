export function size(value: Omit<{ a: number; b: number }, 'a'>) {
  return value.b
}
