export class Loader {
  // ^ boolean-state-soup
  loading = false
  done = false
  failed = false

  start(): void {
    this.loading = true
    this.done = false
    this.failed = false
  }

  finish(): void {
    this.loading = false
    this.done = true
    this.failed = false
  }

  fail(): void {
    this.loading = false
    this.done = false
    this.failed = true
  }
}
