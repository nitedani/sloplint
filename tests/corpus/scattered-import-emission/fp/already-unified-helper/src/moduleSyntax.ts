export function formatModuleSpecifier(specifier: string): string {
  return JSON.stringify(specifier);
}

export function emitSideEffectImport(specifier: string): string {
  return `import ${formatModuleSpecifier(specifier)}`;
}

export function emitDynamicImport(specifier: string): string {
  return `import(${formatModuleSpecifier(specifier)})`;
}
