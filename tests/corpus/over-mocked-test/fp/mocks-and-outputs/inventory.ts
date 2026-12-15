export function reserve(cart: string): void {
  // ^ unread-response-body-leak
  void fetch(`/reservations/${cart}`, { method: 'POST' })
}
