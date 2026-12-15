export function emitBare(url: string): string {
  return `\nimport "${url}"`;
  // ^ scattered-import-emission
}
