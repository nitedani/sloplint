export function delay() {
  if (process.env.NODE_ENV === 'test') return 0
  // ^ test-mode-branch
  return process.env.VITEST ? 0 : 500
  // ^ test-mode-branch
}
