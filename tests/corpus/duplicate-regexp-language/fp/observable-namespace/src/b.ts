const fontRE = /\.(woff|woff2|ttf)$/;

export function collectFonts(items: readonly string[]): string[] {
  return items.filter((item) => fontRE.test(item));
}
