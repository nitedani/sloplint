export async function load(getUser: () => Promise<string>, getPosts: () => Promise<string[]>) {
  const user = await getUser()
  const posts = await getPosts()
  // ^ sequential-await
  return { user, posts }
}
