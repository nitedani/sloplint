export const codePoints = (text: string) => [...text]
export const copy = (options: { port: number }) => ({ ...options, host: 'localhost' })
export const fromMap = (entries: Map<string, number>) => Object.fromEntries(entries)
