export function due(order, discount) {
  return order?.total - discount
  // ^ unsafe-optional-chaining
}
