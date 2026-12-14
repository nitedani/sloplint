const stylePattern = '\\.(less|css|scss)($|\\?)';
const styleRE = new RegExp(stylePattern);

export function hasAnyStyle(entries: readonly string[]): boolean {
  return entries.some((entry) => styleRE.test(entry));
}
