export async function addBonus(cache: Map<string, number>, key: string, loadBonus: () => Promise<number>): Promise<void> {
  const prev = cache.get(key) ?? 0
  const bonus = await loadBonus()
  cache.set(key, prev + bonus)
  // ^ stale-async-state-overwrite
}
