export function emitDefault(binding: string, url: string): string {
  return `import ${binding} from "${url}"`;
}
