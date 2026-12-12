export async function load(getUser: () => Promise<{ id: string }>, getPosts: (id: string) => Promise<string[]>) {
  const user = await getUser()
  const posts = await getPosts(user.id)
  return { user, posts }
}
export async function save(db: { insert(row: string): Promise<number> }) {
  const first = await db.insert('a')
  const second = await db.insert('b')
  return first + second
}
