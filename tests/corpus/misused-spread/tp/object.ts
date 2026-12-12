export const fromPromise = (pending: Promise<number>) => ({ ...pending })
// ^ misused-spread
export const fromMap = (entries: Map<string, number>) => ({ ...entries })
// ^ misused-spread
