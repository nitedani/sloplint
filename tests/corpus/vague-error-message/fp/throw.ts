class NotFoundError extends Error {}

export function load(text: string) {
  if (text === '') throw new Error('the config file is empty')
  if (text === '-') throw new NotFoundError()
  const cause = new Error()
  return [text, cause]
}
