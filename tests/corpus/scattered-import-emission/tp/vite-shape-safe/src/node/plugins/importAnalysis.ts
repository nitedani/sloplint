export function emitInterop(url: string, binding: string): string {
  const dyn = `import(${JSON.stringify(url)}).then((m) => m.default)`;
  const def = `import ${binding} from ${JSON.stringify(url)};\n`;
  return `${dyn}\n${def}`;
}
