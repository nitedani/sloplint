export const settings = {
  values: {},
  get theme() {
  // ^ missing-getter-return
    this.values.theme
  },
}
