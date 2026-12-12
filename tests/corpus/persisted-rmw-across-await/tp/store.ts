declare const storage: Storage;
export async function append(key: string, suffix: Promise<string>) {
    const previous = storage.getItem(key) ?? '';
    const value = previous + await Promise.resolve(suffix);
    storage.setItem(key, value);
    // ^ persisted-rmw-across-await
}
