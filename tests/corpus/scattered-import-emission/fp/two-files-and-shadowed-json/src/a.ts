export function emitBare(url: string): string {
  return `import ${JSON.stringify(url)}`;
}
