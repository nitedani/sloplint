export async function load(user: () => Promise<string>, posts: () => Promise<string[]>) {
  const [name, list] = await Promise.all([user(), posts()])
  return { name, list }
}
