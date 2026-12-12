export interface Store {
  get(key: string): string | undefined
}

export function openStore(): Store {
  return { get: () => undefined }
}
