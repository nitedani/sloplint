function label(value, index) {
  return `${index}: ${value}`
}

export function convert(texts) {
  return [texts.map(Number), texts.map((text) => parseInt(text, 10)), texts.map(label)]
}
