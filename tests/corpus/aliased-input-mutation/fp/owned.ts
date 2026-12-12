interface Options {
  strict?: boolean
  mode: string
}

export function compile(source: string, options: Options) {
  const own = { ...options }
  delete own.strict
  return `${own.mode}:${source}`
}

export function collect(names: string[], name: string) {
  names.push(name)
}

export function ordered(values: number[]) {
  return values.slice().sort((a, b) => a - b)
}

export function build(source: string) {
  const options: Options = { strict: true, mode: 'fast' }
  const names: string[] = []
  collect(names, compile(source, options))
  const values = [3, 1, 2]
  const sorted = ordered(values)
  return [options.strict, names, values, sorted]
}
