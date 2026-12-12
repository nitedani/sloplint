type Settings = { theme: string }

export function load(text: string) {
  return JSON.parse(text) as Settings
  // ^ unvalidated-parse
}

export async function fetchSettings(url: string) {
  return (await (await fetch(url)).json()) as Settings
  // ^ unvalidated-parse
}
