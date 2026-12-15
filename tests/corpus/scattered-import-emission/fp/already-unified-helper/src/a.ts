import { emitSideEffectImport } from './moduleSyntax';

export function emitBare(url: string): string {
  return `\n${emitSideEffectImport(url)}`;
}
