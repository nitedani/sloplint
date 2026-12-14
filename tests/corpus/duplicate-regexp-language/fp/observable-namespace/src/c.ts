const fontRE = /\.(woff|woff2|ttf)$/;

export function hasFont(items: readonly string[]): boolean {
  return items.some((item) => fontRE.test(item));
}
