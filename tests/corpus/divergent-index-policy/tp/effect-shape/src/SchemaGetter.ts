const digitsRegex = /^\d+$/;

export function parseBracketPath(raw: string): Array<string | number> {
  return raw.split('.').map((segment) => (digitsRegex.test(segment) ? globalThis.Number(segment) : segment));
}
