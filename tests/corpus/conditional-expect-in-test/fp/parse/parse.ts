export function parse(text: string): string {
  if (!text) throw new Error('empty input')
  return text
}

export function load(text: string): Promise<string> {
  return Promise.resolve(parse(text))
}
