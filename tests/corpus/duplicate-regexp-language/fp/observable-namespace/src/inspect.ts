import * as fontMod from './c';

export function exportedFontHelpers(): string[] {
  return Object.keys(fontMod);
}
