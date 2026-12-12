export function sendEmail(
  to: string,
  // ^ stringly-typed-params
  subject: string,
  body: string,
): string {
  return `${to}\n${subject}\n${body}`
}

export function scale(count: number, factor: number, offset: number): number {
  // ^ stringly-typed-params
  return count * factor + offset
}
