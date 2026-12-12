export async function download(url: string, cancellation: AbortSignal) {
    return fetch(url);
    // ^ missing-abort-propagation
}
