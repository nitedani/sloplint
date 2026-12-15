const strictDecimal = /^(0|[1-9]\d*)$/;

export function parseSlot(token: string): number {
  if (!strictDecimal.test(token)) {
    throw new Error(`Invalid slot: ${token}`);
  }
  return Number(token);
}
