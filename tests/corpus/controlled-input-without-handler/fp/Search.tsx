export function Search({ query, onQuery }: { query: string; onQuery: (q: string) => void }) {
  return (
    <form>
      <input value={query} onChange={(e) => onQuery(e.target.value)} />
      <input value={query} readOnly />
      <input type="submit" value="Search" />
      <input defaultValue={query} />
    </form>
  )
}
