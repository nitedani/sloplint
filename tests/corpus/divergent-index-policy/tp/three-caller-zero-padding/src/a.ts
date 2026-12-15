const asciiDigits = /^[0-9]+$/;

export function decodeSegment(segment: string): number | string {
  return asciiDigits.test(segment) ? Number(segment) : segment;
  // ^ divergent-index-policy
}
