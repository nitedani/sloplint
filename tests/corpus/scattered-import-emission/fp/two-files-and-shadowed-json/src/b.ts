export function emitLazy(url: string): string {
  return `import(${JSON.stringify(url)})`;
}
