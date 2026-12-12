export function slug(title: string) {
  return title.replace(/[^a-z0-9]+/g, '-').split(/\s+/)
  // ^ hoist-regex
}
