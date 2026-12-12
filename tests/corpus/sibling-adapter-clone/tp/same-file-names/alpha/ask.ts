export function deliver(count: number) {
// ^ sibling-adapter-clone
    const total = count * 2;
    if (total > 5) return total + 1;
    const remainder = total % 3;
    return remainder - count;
}
