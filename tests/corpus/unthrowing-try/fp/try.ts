export function parse(text: string): unknown {
  try {
    return JSON.parse(text)
  } finally {
    console.info('parsed')
  }
}
