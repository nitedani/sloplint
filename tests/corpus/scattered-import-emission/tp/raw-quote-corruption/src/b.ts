export function emitDynamic(url: string): string {
  return `import("${url}")`;
}
