export function deploy(steps: Array<{ run(): void }>, log: (n: number) => void) {
  const done: number[] = []
  for (const [index, step] of steps.entries()) {
    step.run()
    done.push(index)
  }
  log(done.length)
}
