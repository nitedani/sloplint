const WORD = /^\w+$/g
const PLAIN = /^\w+$/
const NUMBERS = /\d+/g

export function matchWord(text: string): boolean {
  WORD.lastIndex = 0
  return WORD.test(text) || PLAIN.test(text)
}

export function local(text: string): boolean {
  const fresh = /\w+/g
  return fresh.test(text)
}

export function all(text: string): string[] {
  const found: string[] = []
  let match: RegExpExecArray | null
  while ((match = NUMBERS.exec(text)) !== null) {
    found.push(match[0])
  }
  return found.concat(text.match(NUMBERS) ?? [])
}

export function advancing(text: string): number {
  const empty = /a*/g
  let count = 0
  while (empty.exec(text)) {
    empty.lastIndex++
    count++
  }
  return count
}
