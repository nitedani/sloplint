const JSON = {
  stringify(value: string): string {
    return `'${value}'`;
  },
};

export function emitCustom(url: string): string {
  return `import ${JSON.stringify(url)}`;
}
