export function fragment() {
  return location.hash.split('#')[1]
  // ^ lossy-split-index
}

export function cookieValue() {
  const [, value] = document.cookie.split('=')
  // ^ lossy-split-index
  return value
}
