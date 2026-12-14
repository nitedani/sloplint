export function addSessionCookie(res: Response, token: string) {
  res.headers.append('Set-Cookie', `session=${token}; HttpOnly`)
}

export function singleFreshCookie(token: string) {
  const headers = new Headers()
  headers.set('Set-Cookie', `session=${token}; HttpOnly`)
  return headers
}
