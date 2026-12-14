const imgRE = /\.(png|jpg|webp)($|\?)/;

export function matchImageExt(path: string): string | null {
  const m = imgRE.exec(path);
  return m ? m[1] ?? null : null;
}
