export const run = (pending: Promise<void>) => pending.catch((error: unknown) => String(error))
// ^ then-chain
