export interface Reply {
  kind: string
  body: string
}

export function isLate(reply: Reply): boolean {
  return reply.kind === 'timeout'
}
