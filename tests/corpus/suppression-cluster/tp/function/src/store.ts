export interface Store {
  get(key: string): string | undefined
}

export function openStore(): Store {
// ^ suppression-cluster
  return { get: () => undefined }
}
