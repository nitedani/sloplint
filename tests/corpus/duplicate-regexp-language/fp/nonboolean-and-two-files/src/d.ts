const svgRE = /\.(svg|ico)$/;

export function hasIcon(paths: readonly string[]): boolean {
  return paths.some((p) => svgRE.test(p));
}
