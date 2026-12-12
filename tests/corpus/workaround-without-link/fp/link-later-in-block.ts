export function load(id: string) {
  // Workaround: vite dev appends `?direct` to CSS requests, and the
  // plugin pipeline sees the suffix before our resolver runs, so we
  // strip it here.
  // TODO: remove once https://github.com/vitejs/vite/issues/1234 is fixed
  if (id.includes('?direct')) return id.slice(0, -7)
  return id
}
/*
 * FIXME: Safari drops the first `pointerdown` after a focus change.
 * Upstream: https://bugs.webkit.org/show_bug.cgi?id=200000
 */
export const SKIP_FIRST_POINTERDOWN = true
// Chrome reports a stale `devicePixelRatio` after zooming:
// https://issues.chromium.org/issues/123456
// Reading it again on every resize is the workaround.
export const pixelRatio = () => globalThis.devicePixelRatio
