export function Search({ query, done }: { query: string; done: boolean }) {
  const field = <input value={query} />
  // ^ controlled-input-without-handler
  const box = <input type="checkbox" checked={done} />
  // ^ controlled-input-without-handler
  return <form>{field}{box}</form>
}
