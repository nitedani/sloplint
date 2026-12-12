import { access, mkdir } from 'node:fs/promises';
declare function ready(): Promise<void>;
export async function createDirectory(path: string) {
// ^ toctou-across-await
    await access(path);
    await ready();
    await mkdir(path);
}
