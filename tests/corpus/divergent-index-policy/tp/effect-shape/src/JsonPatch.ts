const patchIndexRegex = /^(0|[1-9]\d*)$/;

export function parsePatchIndex(token: string, length: number): number {
  if (token === '-') {
    return length;
  }
  if (!patchIndexRegex.test(token)) {
    throw new Error(`Invalid index: ${token}`);
  }
  return Number(token);
}
