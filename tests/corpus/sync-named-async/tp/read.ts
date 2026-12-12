export async function readConfigSync(load: () => Promise<string>) {
// ^ sync-named-async
  return await load()
}
