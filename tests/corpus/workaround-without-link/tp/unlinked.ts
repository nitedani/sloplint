export function load(id: string) {
  // workaround for vite dev
  // ^ workaround-without-link
  if (id.includes('?direct')) return id.slice(0, -7)
  return id
}
// FIXME: this breaks on Windows paths
// ^ workaround-without-link
export const SEP = '/'
