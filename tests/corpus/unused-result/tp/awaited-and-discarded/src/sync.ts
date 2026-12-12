function pull(remote: string): Promise<number> {
// ^ unused-result
  return Promise.resolve(remote.length)
}

export async function sync() {
  await pull('origin')
  await pull('upstream')
  void pull('fork')
}
