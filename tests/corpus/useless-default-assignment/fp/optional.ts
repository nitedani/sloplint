export function greet({ name = 'you' }: { name?: string }) {
  return `hi ${name}`
}
