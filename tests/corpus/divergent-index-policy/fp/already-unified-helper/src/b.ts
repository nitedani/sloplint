import { isUnpaddedDecimal } from './internal/decimalKey';

export function readMaxIndex(keys: ReadonlyArray<string>): number {
  if (keys.length === 0 || !keys.every((k) => isUnpaddedDecimal(k))) {
    return -1;
  }
  return Math.max(...keys.map((k) => parseInt(k, 10)));
}
