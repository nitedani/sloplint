const cssLangs = new RegExp(`\\.(css|less|sass|scss|styl|stylus|pcss|postcss)($|\\?)`);

export function countStyles(paths: readonly string[]): number {
  let count = 0;
  for (const path of paths) {
    if (cssLangs.test(path)) {
      count += 1;
    }
  }
  return count;
}
