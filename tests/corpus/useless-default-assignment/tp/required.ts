export function greet({ name = 'you' }: { name: string }) {
  // ^ useless-default-assignment
  return `hi ${name}`
}
