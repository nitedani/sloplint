const WORD = /^\w+$/g

export function isWord(text: string): boolean {
  return WORD.test(text)
  // ^ stateful-regex-lastindex
}

export function firstNumber(text: string): string | undefined {
  return NUMBERS.exec(text)?.[0]
  // ^ stateful-regex-lastindex
}

const NUMBERS = /\d+/g
