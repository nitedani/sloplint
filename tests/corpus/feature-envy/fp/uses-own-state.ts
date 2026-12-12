interface Order {
  subtotal: number
  tax: number
  shipping: number
  discount: number
  currency: string
}

export class Checkout {
  constructor(private readonly region: string) {}

  total(order: Order): string {
    const amount = order.subtotal + order.tax + order.shipping - order.discount
    return `${amount} ${order.currency} ${this.region}`
  }

  formatOrder(order: Order): string {
    return `${order.subtotal} ${order.tax} ${order.shipping} ${order.discount} ${order.currency}`
  }

  brief(order: Order): string {
    return `${order.subtotal} ${order.currency}`
  }
}
