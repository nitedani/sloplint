export interface IdentityChanged { name: string }
export type Change = IdentityChanged | undefined
export function changeProject(name: string): Change {
  return name ? { name } : undefined
}
