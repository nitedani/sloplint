interface Order {
  subtotal: number
  tax: number
  shipping: number
  discount: number
  currency: string
}

export class Checkout {
  constructor(private readonly region: string) {}

  label(): string {
    return this.region
  }

  total(order: Order): string {
    // ^ feature-envy
    const amount = order.subtotal + order.tax + order.shipping - order.discount
    return `${amount} ${order.currency}`
  }
}
