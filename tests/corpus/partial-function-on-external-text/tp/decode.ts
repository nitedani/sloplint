export function currentTab() {
  return decodeURIComponent(location.hash.slice(1))
  // ^ partial-function-on-external-text
}

export function savedToken() {
  return atob(localStorage.getItem('token') ?? '')
  // ^ partial-function-on-external-text
}
