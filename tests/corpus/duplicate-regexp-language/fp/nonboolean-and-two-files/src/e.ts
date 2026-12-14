const svgRE = /\.(svg|ico)$/;

export function listIcons(paths: readonly string[]): string[] {
  return paths.filter((p) => svgRE.test(p));
}
