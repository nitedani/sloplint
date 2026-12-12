export function Toggle({ on, label }: { on: boolean; label: string }) {
  return (
    <section>
      <div role="switch" aria-checked={on} aria-label={label} tabIndex={0} />
      <input type="checkbox" role="switch" checked={on} readOnly />
      <span aria-labelledby="title" role="doc-subtitle" />
    </section>
  )
}
