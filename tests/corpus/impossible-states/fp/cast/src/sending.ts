interface Sending {
  sent?: string
  start?: { prompt: string; title: string }
  unsent?: string
}

export async function send(sessions: string[], text: string): Promise<Sending> {
  // ^ unread-response-body-leak
  for (const session of sessions) {
    try {
      await fetch(session, { method: 'POST', body: text })
      return { sent: session }
    } catch (error) {
      return { unsent: String(error) }
    }
  }
  return { start: { prompt: text, title: 'Design' } }
}

export function restore(saved: object): Sending {
  return saved as Sending
  // ^ type-assertion unnecessary-type-assertion
}
