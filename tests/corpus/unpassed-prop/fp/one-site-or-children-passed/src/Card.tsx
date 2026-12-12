export function Card({ title, footer }: { title: string; footer?: string }) {
  return <section>{title}{footer}</section>
}

export function Panel({ title, children }: { title: string; children?: unknown }) {
  return <section>{title}{String(children)}</section>
}
