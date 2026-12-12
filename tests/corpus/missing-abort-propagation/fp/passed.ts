export async function download(url: string, signal: AbortSignal) {
    return fetch(url, { signal });
}
