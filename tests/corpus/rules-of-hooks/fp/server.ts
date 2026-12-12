interface App {
  use(handler: () => void): void
}

export function setup(app: App, logger: (() => void) | undefined): void {
  if (logger) {
    app.use(logger)
  }
}
