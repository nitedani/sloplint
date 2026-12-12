export function route(path: string, signedIn: boolean): string {
  let page = 'home'
  switch (path) {
    case '/admin':
    // ^ switch-fallthrough
      if (!signedIn) {
        return '/login'
      }
    case '/settings':
      page = 'settings'
      break
    default:
      page = 'missing'
  }
  return page
}
