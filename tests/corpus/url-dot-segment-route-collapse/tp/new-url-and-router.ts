declare const router: { push(path: string): void }

export function resolveUserSettings(id: string, origin: string): URL {
  return new URL(`/users/${id}/settings`, origin)
  // ^ url-dot-segment-route-collapse
}

export function goToSlug(base: string, slug: string): void {
  router.push(`${base}/${slug}`)
  // ^ url-dot-segment-route-collapse
}
