export function entry(x: number, y: number, z: number) {
    // ^ inlined-slice-complexity
    if (x === 1) return x + 1;
    if (x === 2) return x + 2;
    if (x === 3) return x + 3;
    if (x === 4) return x + 4;
    if (x === 5) return x + 5;
    if (x === 6) return x + 6;
    if (x === 7) return x + 7;
    if (x === 8) return x + 8;
    if (x === 9) return x + 9;
    if (x === 10) return x + 10;
    if (x === 11) return x + 11;
    if (x === 12) return x + 12;
    if (x === 13) return x + 13;
    if (x === 14) return x + 14;
    if (x === 15) return x + 15;
    return align(x, y, z) + scale(z, x, y);
}
function align(x: number, y: number, z: number) {
    if (y === 1) return y + 1;
    if (y === 2) return y + 2;
    if (y === 3) return y + 3;
    if (y === 4) return y + 4;
    if (y === 5) return y + 5;
    if (y === 6) return y + 6;
    if (y === 7) return y + 7;
    if (y === 8) return y + 8;
    if (y === 9) return y + 9;
    if (y === 10) return y + 10;
    if (y === 11) return y + 11;
    if (y === 12) return y + 12;
    if (y === 13) return y + 13;
    if (y === 14) return y + 14;
    if (y === 15) return y + 15;
    return x + y + z;
}
function scale(x: number, y: number, z: number) {
    if (z === 1) return z + 1;
    if (z === 2) return z + 2;
    if (z === 3) return z + 3;
    if (z === 4) return z + 4;
    if (z === 5) return z + 5;
    if (z === 6) return z + 6;
    if (z === 7) return z + 7;
    if (z === 8) return z + 8;
    if (z === 9) return z + 9;
    if (z === 10) return z + 10;
    if (z === 11) return z + 11;
    if (z === 12) return z + 12;
    if (z === 13) return z + 13;
    if (z === 14) return z + 14;
    if (z === 15) return z + 15;
    return x + y + z;
}
