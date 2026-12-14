const altOrder = /\.(scss|less|css)(\?|$)/;

export function selectStyles(urls: readonly string[]): string[] {
  return urls.filter((url) => altOrder.test(url));
}
