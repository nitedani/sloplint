export function fail(message: string): never {
  if (message) process.stderr.write(message)
  process.exit(1)
  // ^ library-process-exit
}
