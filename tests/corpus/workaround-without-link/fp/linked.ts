export function load(id: string) {
  // Workaround: vite dev appends `?direct` to CSS requests.
  // - TO-DO/eventually: remove once https://github.com/vitejs/vite/issues/1234 is fixed
  if (id.includes('?direct')) return id.slice(0, -7)
  return id
}
