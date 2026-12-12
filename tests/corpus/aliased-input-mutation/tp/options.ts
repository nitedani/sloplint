interface Options {
  strict?: boolean
  mode: string
}

export function compile(source: string, options: Options) {
  delete options.strict
  // ^ aliased-input-mutation
  return `${options.mode}:${source}`
}

export function build(source: string) {
  const options: Options = { strict: true, mode: 'fast' }
  const out = compile(source, options)
  return options.strict ? out : `${out}!`
}
