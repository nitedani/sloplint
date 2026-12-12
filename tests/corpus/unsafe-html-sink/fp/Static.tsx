const ICONS: Record<string, string> = { add: '<svg viewBox="0 0 1 1"></svg>' }

function marks(count: number): string {
  return '<b></b>'.repeat(count)
}

export function Icon({ name, safeHtml, count }: { name: string; safeHtml: string; count: number }) {
  return (
    <span>
      <i dangerouslySetInnerHTML={{ __html: '<b>new</b>' }} />
      <i dangerouslySetInnerHTML={{ __html: safeHtml }} />
      <i dangerouslySetInnerHTML={{ __html: ICONS[name] ?? '' }} />
      <i dangerouslySetInnerHTML={{ __html: marks(count) }} />
    </span>
  )
}
