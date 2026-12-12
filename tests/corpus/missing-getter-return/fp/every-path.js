export class Temperature {
  constructor(celsius) {
    this.celsius = celsius
  }

  get label() {
    if (this.celsius > 30) return 'hot'
    if (this.celsius < 10) return 'cold'
    return 'mild'
  }

  get unit() {
    throw new Error('not set')
  }
}
