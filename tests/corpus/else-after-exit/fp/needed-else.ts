export function describe(value: number | undefined, verbose: boolean): string {
  let text: string
  if (value === undefined) {
    text = 'missing'
  } else {
    const rounded = Math.round(value)
    text = `about ${rounded}`
  }
  if (verbose) {
    return `${text}!`
  } else if (value === 0) {
    return 'zero'
  } else {
    const label = text.trim()
    // ^ single-use-alias
    return label
  }
}

export function pick(value: number): string {
  const label = 'none'
  if (value > 0) {
    return 'positive'
  } else {
    const label = 'other'
    // ^ single-use-alias
    return label
  }
  return label
  // ^ unreachable-code
}

export function choose(value: number): string {
  if (value > 0) {
    return 'positive'
  } else {
    console.info('not positive')
    return 'other'
  }
}

export function source(text: string, marked: boolean, standalone: boolean): string {
  let out: string
  if (marked) {
    out = text
  } else if (standalone) {
    return text.trim()
  } else {
    const parts = text.split(',')
    out = parts.join(';')
  }
  return out
}
