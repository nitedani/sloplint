const digits = /^\d+$/;

export function decodeA(key: string): number | string {
  return digits.test(key) ? Number(key) : key;
}
