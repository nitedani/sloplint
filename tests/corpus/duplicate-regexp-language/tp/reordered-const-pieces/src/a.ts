const stylePattern = /\.(css|less|scss)($|\?)/;
// ^ duplicate-regexp-language

export function classifyPath(href: string): 'style' | 'other' {
  return stylePattern.test(href) ? 'style' : 'other';
}
