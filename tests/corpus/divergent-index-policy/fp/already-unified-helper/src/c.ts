import { parseUnpaddedDecimal } from './internal/decimalKey';

export function parseSlot(token: string): number {
  const parsedIndex = parseUnpaddedDecimal(token);
  if (parsedIndex === undefined) {
    throw new Error(`Invalid slot: ${token}`);
  }
  return parsedIndex;
}
