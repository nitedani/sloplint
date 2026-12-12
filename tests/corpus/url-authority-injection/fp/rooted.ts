export function toRequest(path: string, method: string): Request {
  return new Request(new URL(path, 'http://localhost'), { method })
}

export function api(id: string): Promise<Response> {
  return fetch(`http://localhost/api/${id}`)
}

export function local(port: number): Promise<Response> {
  return fetch('http://localhost:' + port)
}

export function parsed(url: string): URL {
  return new URL('http://fake-origin.example.org' + url)
}
