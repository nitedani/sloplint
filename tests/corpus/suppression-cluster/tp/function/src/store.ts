export interface Store {
// ^ unused-export
  get(key: string): string | undefined
}

export function openStore(): Store {
// ^ suppression-cluster
  return { get: () => undefined }
}
