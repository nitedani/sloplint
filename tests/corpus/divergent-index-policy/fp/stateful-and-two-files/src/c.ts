const statefulDigits = /^\d+$/g;

export function decodeStateful(key: string): number | string {
  statefulDigits.lastIndex = 0;
  return statefulDigits.test(key) ? Number(key) : key;
}
