function useFirst(names: string[]): string {
  return names[0] ?? ''
}

export function chooseFirst(names: string[], caller: string | undefined): string {
  if (!caller) return useFirst(names)
  return caller
}
