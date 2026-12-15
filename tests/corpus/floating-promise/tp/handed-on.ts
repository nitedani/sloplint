async function lostReason(delivery: Promise<void>): Promise<string | null> {
  try {
    await delivery
    return null
  } catch (error) {
    return String(error)
  }
}

export class Authority {
  private readonly handing = new Map<string, Promise<string | null>>()

  private async settle(key: string, delivery: Promise<void>): Promise<string | null> {
    const lost = await lostReason(delivery)
    this.handing.delete(key)
    return lost
  }

  private handOn(key: string): Promise<string | null> {
    // ^ unread-response-body-leak
    const handed = this.settle(key, fetch(key).then(() => undefined))
    this.handing.set(key, handed)
    return handed
  }

  close(key: string | null): void {
    if (key !== null) this.handOn(key)
    // ^ floating-promise
  }
}
