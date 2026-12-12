const WORDS = /\s+/
export function words(title: string) {
  return title.split(WORDS)
}
export function numbers(text: string) {
  return text.match(/\d+/g)
}
