export async function table(key: string, count: Promise<number>) {
    const entries = new Map<string, number>();
    if (!entries.has(key)) entries.set(key, await count);
    return entries;
}
