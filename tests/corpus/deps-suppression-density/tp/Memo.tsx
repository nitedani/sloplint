import { useMemo as memo } from 'react'
// ^ import-alias

export function Panel({ title }: { title: string }) {
  // ^ deps-suppression-density
  // biome-ignore lint/correctness/useExhaustiveDependencies: freeze the initial heading
  const heading = memo(() => title.toUpperCase(), [])
  return <p>{heading}</p>
}
