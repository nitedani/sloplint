const digitsPattern = /^\d+$/;

function hasDecimalDigits(text: string): boolean {
  return digitsPattern.test(text);
}

export function isUnpaddedDecimal(text: string): boolean {
  return hasDecimalDigits(text) && (text.length === 1 || !text.startsWith('0'));
}

export function decodeDigitsOrKey(text: string): number | string {
  return hasDecimalDigits(text) ? Number(text) : text;
}

export function parseUnpaddedDecimal(text: string): number | undefined {
  return isUnpaddedDecimal(text) ? Number(text) : undefined;
}
