export class Registry {
    private cache = new Map<string, Promise<string>>();
    // ^ mutable-private-field
    async store(key: string, data: Promise<string>, ready: Promise<void>) {
        if (!this.cache.has(key)) {
            await ready;
            this.cache.set(key, data);
        }
    }
}
