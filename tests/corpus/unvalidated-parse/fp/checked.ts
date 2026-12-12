type Settings = { theme: string }

function isSettings(value: unknown): value is Settings {
  return typeof value === 'object' && value !== null && typeof (value as { theme?: unknown }).theme === 'string'
  // ^ type-assertion
}

export function load(text: string): Settings {
  const value: unknown = JSON.parse(text)
  if (!isSettings(value)) throw new Error(`settings must have a theme: ${text}`)
  return value
}
