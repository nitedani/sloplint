const styleRE = /\.(css|less|sass|scss|styl|stylus|pcss|postcss)($|\?)/;

export function filterStyleAssets(assets: readonly string[]): string[] {
  return assets.filter((item) => styleRE.test(item));
}
