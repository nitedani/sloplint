const imgRE = /\.(png|jpg|webp)($|\?)/;

export function describePattern(): string {
  return imgRE.source;
}
