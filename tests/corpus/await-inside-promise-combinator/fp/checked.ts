export async function load(user: () => Promise<string>, posts: () => Promise<string[]>) {
  const [name, list] = await Promise.all([await user(), posts()])
  // ^ await-non-promise
  return { name, list }
}
