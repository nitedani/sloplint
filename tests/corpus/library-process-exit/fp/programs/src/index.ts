export function fail(message: string, { exitOnError }: { exitOnError?: boolean } = {}): void {
  if (!exitOnError) throw new Error(message)
  process.exit(1)
}

export function stopWithin(close: () => void): void {
  const hurry = (): void => {
    close()
    process.exit(130)
  }
  process.on('SIGTERM', hurry)
}

export function installHandlers(isWriteError: (err: unknown) => boolean): void {
  process.addListener('uncaughtException', (err) => {
    if (isWriteError(err)) process.exit(1)
  })
}

export async function runFromCliCommand(run: () => Promise<void>): Promise<void> {
  await run().catch(() => process.exit(1))
}
