import { formatModuleSpecifier } from './moduleSyntax';

export function emitReexport(id: string): string {
  const imported = formatModuleSpecifier(id);
  return `export * from ${imported}`;
}
