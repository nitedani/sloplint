export function getUser(id: string) {
// ^ sibling-naming
  return { id }
}
export function fetchPosts(user: { id: string }) {
  return [user.id]
}
export function loadComments(post: string) {
  return [post]
}
