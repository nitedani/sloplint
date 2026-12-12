export interface Store {
// ^ unused-export
  get(key: string): string | undefined
}

export function openStore(): Store {
  return { get: () => undefined }
}
