export function drawLabel(text: string, style: Style, size: number): string {
  return `${text}:${style.font.family}:${style.color.hex}:${size}`
}

export function measureLabel(text: string, style: Style): number {
  return text.length * style.font.width + style.color.alpha
}

export function add(a: number, b: number, c: number): number {
  return a + b + c
}

export function sum(a: number, b: number, c: number): number {
  return a + b + c + 1
}

export function mean(a: number, b: number, c: number): number {
  return (a + b + c) / 3
}

export function cacheKey(text: string, font: Font, color: Color): string {
  return `${text}:${font.family}:${color.hex}`
}

export function cacheLabel(text: string, font: Font, color: Color): string {
  // ^ pure-forwarder
  return cacheKey(text, font, color)
}

export interface Font {
  family: string
  width: number
}

export interface Color {
  hex: string
  alpha: number
}

export interface Style {
  font: Font
  color: Color
}
