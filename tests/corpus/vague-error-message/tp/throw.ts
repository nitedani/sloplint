export function load(text: string) {
  if (text === '') throw new Error('something went wrong')
  // ^ vague-error-message
  if (text === '-') throw new TypeError()
  // ^ vague-error-message
  return text
}
