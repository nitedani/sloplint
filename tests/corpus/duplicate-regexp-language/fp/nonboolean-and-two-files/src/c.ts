const imgRE = /\.(png|jpg|webp)($|\?)/;

export function getMatcher(): RegExp {
  return imgRE;
}
