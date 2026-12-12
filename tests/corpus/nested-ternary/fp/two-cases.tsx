export function Status({ loading, error }: { loading: boolean; error?: string }) {
  return loading ? <p>Loading</p> : error ? <p>{error}</p> : <p>Done</p>
}
export function size(n: number) {
  return n > 100 ? 'large' : n > 10 ? 'medium' : 'small'
}
