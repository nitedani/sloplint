export const run = (pending: Promise<void>) => pending.catch((error) => String(error))
// ^ unchecked-rejection-parameter then-chain
