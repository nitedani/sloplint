// Needs react@19.2.0 for `use()` in server components, and vike >= 0.4.269.
export const PEERS = ['react', 'vike']
// vike-react 0.6.31 reads this flag; Git 2.32.0 is the oldest with `--config-env`.
export const FLAGS = ['--config-env']
// Firefox 97.0.1 fires `pointercancel` here, so the drag ends on it.
export const END_EVENTS = ['pointerup', 'pointercancel']
