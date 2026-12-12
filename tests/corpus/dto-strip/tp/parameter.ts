export interface Row {
  id: string
  name: string
  createdAt: string
  updatedAt: string
  deletedAt: string
  version: number
}

export function toDto({ createdAt: _c, updatedAt: _u, deletedAt: _d, version: _v, ...rest }: Row) {
// ^ dto-strip
  return rest
}
