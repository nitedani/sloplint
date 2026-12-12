// Previously we used a module WeakSet; since 0.3.1 this is a Symbol.for marker.
// ^ history-comment
export const MARKER = Symbol.for('sloplint.marker')
// The cache no longer stores errors.
// ^ history-comment
export const cache = new Map<string, string>()
