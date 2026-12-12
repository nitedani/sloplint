export interface Part {
  type: string
  name: string
  id: string
}

export function isPart(value: unknown): value is Part {
  const v = value as Record<string, unknown>
  // ^ unsafe-type-assertion
  return typeof v.type === 'string' && typeof v.name === 'string' && typeof v.id === 'string' && typeof v.size === 'number' && Array.isArray(v.tags)
}

export function assertPart(value: unknown): asserts value is Part {
  const v = value as Record<string, unknown>
  // ^ unsafe-type-assertion
  if (typeof v.type !== 'string' || typeof v.name !== 'string' || typeof v.id !== 'string' || typeof v.size !== 'number' || !v.tags) {
  // ^ long-condition
    throw new Error('not a part')
  }
}
