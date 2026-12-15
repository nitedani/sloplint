export function removeKey(target: Record<PropertyKey, unknown> | Array<unknown>, key: PropertyKey): void {
  const index = typeof key === 'symbol' ? NaN : Number(key);
  const isCanonical = String(index) === key && Number.isInteger(index) && index >= 0 && index < 0xFFFFFFFF;
  if (Array.isArray(target) && (typeof key === 'number' || isCanonical)) {
    target.splice(index, 1);
  }
}
