export function size(code: number): string {
  let out = ''
  switch (code) {
    case 1:
      out = 'small'
      break
    case 2:
      out = 'large'
      break
    case 1:
    // ^ duplicate-case
      out = 'tiny'
      break
  }
  return out
}
