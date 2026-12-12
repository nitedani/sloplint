const NUMBER = /^\d+$/
const PATH = /^(?:\/[a-z]+)*$/
const STRING = /"(?:[^"\\]|\\.)*"/
const LIST = /^\w+(?:\s*,\s*\w+)*$/

export function kinds(text: string): boolean[] {
  return [NUMBER.test(text), PATH.test(text), STRING.test(text), LIST.test(text)]
}
