interface Reply {
  text?: string
  error?: Error
}

export function render(reply: Reply): string {
  if (reply.text) {
    if (reply.error) throw new Error('reply has text and error')
  }
  if (reply.error) {
  // ^ exclusive-optional-fields
    if (reply.text) throw new Error('reply has error and text')
  }
  return reply.text ?? reply.error?.message ?? ''
}
