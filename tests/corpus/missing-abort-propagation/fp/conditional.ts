export async function download(url: string, opts: { signal?: AbortSignal } = {}) {
    return fetch(url, { ...(opts.signal !== undefined ? { signal: opts.signal } : {}) });
}
export async function upload(url: string, signal: AbortSignal, body?: string) {
    return fetch(url, body ? { method: "POST", body, signal } : { signal });
}
export async function retry(url: string, signal: AbortSignal, init?: RequestInit) {
    return fetch(url, init ?? { signal });
}
