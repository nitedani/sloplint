export function Terms({ terms }: { terms: { word: string; meaning: string }[] }) {
  const rows = terms.map((term) => {
    return <><dt>{term.word}</dt><dd>{term.meaning}</dd></>
    // ^ missing-jsx-key
  })
  return <dl>{rows}</dl>
}
