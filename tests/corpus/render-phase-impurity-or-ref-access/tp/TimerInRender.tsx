export function Toast({ text, onDone }: { text: string; onDone: () => void }) {
  setTimeout(onDone, 3000)
  // ^ render-phase-impurity-or-ref-access
  return <p>{text}</p>
}
