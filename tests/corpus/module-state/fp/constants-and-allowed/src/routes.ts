let base = '/'
const ROUTES = new Map([['home', '/']])
const NAMES: string[] = ['home']
const DEFAULTS = { home: '/' }
const registry = createRegistry()

declare function createRegistry(): Set<string>

export function route(name: string) {
  const local: string[] = []
  local.push(name)
  registry.add(name)
  return [base, ROUTES.get(name), NAMES.includes(name), DEFAULTS, local]
}
