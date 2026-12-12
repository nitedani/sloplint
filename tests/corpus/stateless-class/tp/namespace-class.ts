class StringUtils {
  // ^ stateless-class
  static upper(text: string): string {
    return text.toUpperCase()
  }
  static lower(text: string): string {
    return text.toLowerCase()
  }
}

class Formatter {
  // ^ stateless-class
  format(value: number): string {
    return value.toFixed(2)
  }
}

export const shout = StringUtils.upper('hi')
export const whisper = StringUtils.lower('HI')
export const price = new Formatter().format(3)
