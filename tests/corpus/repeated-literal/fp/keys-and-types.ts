type State = 'awaiting-review' | 'approved'
export function headers(token: string, state: State) {
  const all = [{ 'content-type': token }, { 'content-type': token }, { 'content-type': token }]
  all.push({ 'content-type': token }, { 'content-type': state })
  return all
}
export function kinds(values: unknown[]) {
  return values.filter((v) => typeof v === 'function' || typeof v === 'function' || typeof v === 'function' || typeof v === 'function' || typeof v === 'function')
  // ^ repeated-condition repeated-condition repeated-condition repeated-condition
}
interface Upload {
  status: 'first-attach' | 'attached'
}
export function advance(upload: Upload) {
  if (upload.status === 'first-attach') return { status: 'first-attach' }
  const next: Upload = { status: upload.status === 'first-attach' ? 'attached' : 'first-attach' }
  // ^ unnecessary-condition
  return upload.status === 'first-attach' ? next : upload
}
