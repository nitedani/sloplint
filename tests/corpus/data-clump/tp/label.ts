export function drawLabel(text: string, font: Font, color: Color): string {
  // ^ data-clump
  return `${text}:${font.family}:${color.hex}`
}

export function measureLabel(text: string, font: Font, color: Color): number {
  return text.length * font.width + color.alpha
}

export function cacheKey(text: string, font: Font, color: Color): string {
  return `label:${text}:${font.width}:${color.alpha}`
}

export interface Font {
  family: string
  width: number
}

export interface Color {
  hex: string
  alpha: number
}
