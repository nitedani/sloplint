export function addSessionCookie(res: Response, token: string) {
  res.headers.set('Set-Cookie', `session=${token}; HttpOnly`)
  // ^ set-cookie-header-overwrite
}

export function setMultipleCookies(cookies: string[]) {
  const headers = new Headers()
  for (const c of cookies) {
    headers.set('set-cookie', c)
    // ^ set-cookie-header-overwrite
  }
  return headers
}
