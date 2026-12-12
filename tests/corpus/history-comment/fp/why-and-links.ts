// Two copies of the package can patch one request, so the marker is global.
export const MARKER = Symbol.for('zeroslop.marker')
// TODO: remove once https://github.com/vitejs/vite/pull/12345 ships in vite 7.1.0
export const VITE_FIX = true
// The salt is used to compute the cache key.
export const SALT = 'v1'
