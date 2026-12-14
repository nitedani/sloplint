const cssFileRE = /\.(css|less|sass|scss|styl|stylus|pcss|postcss)($|\?)/;
// ^ duplicate-regexp-language

export function inferMediaType(href: string): string | null {
  if (cssFileRE.test(href)) {
    return 'text/css';
  }
  return null;
}
