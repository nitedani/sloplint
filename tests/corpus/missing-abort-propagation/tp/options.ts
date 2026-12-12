export async function load(url: string, options: { signal: AbortSignal }) {
    options.signal.throwIfAborted();
    return fetch(url, {});
    // ^ missing-abort-propagation
}
