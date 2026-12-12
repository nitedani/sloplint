export class Registry {
    private cache = new Map<string, number>();
    // ^ mutable-private-field
    async create(key: string, count: Promise<number>) {
    // ^ toctou-across-await
        if (!this.cache.has(key)) {
            const value = await count;
            this.cache.set(key, value);
        }
    }
}
