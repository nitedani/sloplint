declare function log(message: string): void
export function run() {
  void log('started')
  // ^ meaningless-void
}
