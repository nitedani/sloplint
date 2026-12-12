export class Device {
    #data = new Set<number>();
    // ^ mutable-private-field
    accept(item: number) {
        this.#data.add(item);
    }
    next() {
        return this.#data.values().next();
    }
}
