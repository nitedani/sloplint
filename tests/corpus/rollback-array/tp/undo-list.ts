export function deploy(steps: Array<{ run(): void; undo(): void }>) {
  const undo: Array<() => void> = []
  // ^ rollback-array
  try {
    for (const step of steps) {
      step.run()
      undo.push(() => step.undo())
    }
  } catch (error) {
    for (const revert of undo.reverse()) revert()
    throw error
  }
}
