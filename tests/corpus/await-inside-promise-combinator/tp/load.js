export async function load(user, posts) {
  const [name, list] = await Promise.all([await user(), posts()])
  // ^ await-inside-promise-combinator
  return { name, list }
}
