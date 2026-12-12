type Phase = 'preview' | 'build' | 'dev'

export function logPhase(phase: Phase): void {
  process.stdout.write(`${phase}\n`)
}
