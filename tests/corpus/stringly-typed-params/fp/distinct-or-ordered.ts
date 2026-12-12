export function sendEmail(to: string, message: { subject: string; body: string }): string {
  return `${to}\n${message.subject}\n${message.body}`
}

export function point(x: number, y: number, z: number): number {
  return x + y + z
}

export function tag(name: string, value: string, note?: string): string {
  return `${name}=${value}${note ?? ''}`
}

function joinThree(a: string, b: string, c: string): string {
  return a + b + c
}
export const joined = joinThree('a', 'b', 'c')

export function variadic(first: string, ...rest: string[]): string {
  return [first, ...rest].join(' ')
}
