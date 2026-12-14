const fontRE = /\.(woff|woff2|ttf)$/;

export function isFontPath(href: string): boolean {
  return fontRE.test(href);
}
