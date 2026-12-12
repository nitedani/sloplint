declare function readSetting(key: string): Promise<string>;
declare function saveSetting(key: string, value: string): Promise<void>;
export async function capitalize(key: string) {
    const value = await readSetting(key);
    return saveSetting(key, value.toUpperCase());
}
