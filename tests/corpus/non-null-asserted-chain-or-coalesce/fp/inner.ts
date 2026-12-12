export function title(doc?: { head: { title?: string } }): number | undefined {
  return doc?.head.title!.length
  // ^ non-null-assertion
}

export function label(names: Map<string, string>): string {
  return (names.get('x') ?? 'none')!
  // ^ non-null-assertion unnecessary-type-assertion
}
