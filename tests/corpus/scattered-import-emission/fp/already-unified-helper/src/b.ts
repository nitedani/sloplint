import { emitDynamicImport } from './moduleSyntax';

export function emitLazy(url: string): string {
  return `${emitDynamicImport(url)}.then((m) => m.default)`;
}
