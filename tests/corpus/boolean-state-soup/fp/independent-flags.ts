export class Loader {
  loading = false
  refreshing = false
  failed = false

  start(): void {
    this.loading = true
    this.refreshing = true
    this.failed = false
  }

  finish(): void {
    this.loading = false
    this.refreshing = false
    this.failed = false
  }

  fail(): void {
    this.loading = false
    this.refreshing = false
    this.failed = true
  }
}

export class Panel {
  open = false
  pinned = false
  dimmed = false

  show(): void {
    this.open = true
    this.pinned = false
    this.dimmed = false
  }

  pin(): void {
    this.open = false
    this.pinned = true
    this.dimmed = false
  }

  dim(): void {
    this.open = false
    this.pinned = false
    this.dimmed = true
  }

  toggle(): void {
    this.open = !this.open
  }
}
