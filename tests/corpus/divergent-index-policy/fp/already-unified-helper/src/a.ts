import { decodeDigitsOrKey } from './internal/decimalKey';

export function decodeSegments(raw: string): Array<number | string> {
  return raw.split('.').map((segment) => decodeDigitsOrKey(segment));
}
