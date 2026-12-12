declare function withLock<T>(task: () => Promise<T>): Promise<T>;
declare function readSettings(): Promise<string>;
declare function writeSettings(text: string): Promise<void>;
declare function getSuffix(): Promise<string>;
export async function append() {
    return withLock(async () => {
        const previous = await readSettings();
        const suffix = await getSuffix();
        // ^ sequential-await
        await writeSettings(previous + suffix);
    });
}
