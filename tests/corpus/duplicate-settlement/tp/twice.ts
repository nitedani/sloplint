export function nonEmpty(text: string) {
  return new Promise<string>((resolve, reject) => {
    if (text === '') reject(new Error('the text is empty'))
    resolve(text)
    // ^ duplicate-settlement
  })
}
