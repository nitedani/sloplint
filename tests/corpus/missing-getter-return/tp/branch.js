export class Temperature {
  constructor(celsius) {
    this.celsius = celsius
  }

  get label() {
  // ^ missing-getter-return
    if (this.celsius > 30) return 'hot'
    if (this.celsius < 10) return 'cold'
  }
}
