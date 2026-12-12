export function Toggle({ on, label }: { on: boolean; label: string }) {
  const toggle = <div role="switch" aria-label={label} tabIndex={0} />
  // ^ broken-accessibility-markup
  const typo = <span aria-labeledby="title" title={String(on)} />
  // ^ broken-accessibility-markup
  const role = <nav role="navigaton" />
  // ^ broken-accessibility-markup
  return <section>{toggle}{typo}{role}</section>
}
