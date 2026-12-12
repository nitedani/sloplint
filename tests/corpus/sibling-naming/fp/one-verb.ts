export function getUser(id: string) {
  return { id }
}
export function getPosts(user: { id: string }) {
  return [user.id]
}
export function fetchComments(post: string) {
  return [post]
}
