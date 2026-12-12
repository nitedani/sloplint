export function reserve(cart: string): void {
  void fetch(`/reservations/${cart}`, { method: 'POST' })
}
