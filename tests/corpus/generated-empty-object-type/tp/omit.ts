export function size(value: Omit<{ a: number }, 'a'>) {
  // ^ generated-empty-object-type
  return Object.keys(value).length
}
