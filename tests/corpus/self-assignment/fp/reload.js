export function reload() {
  const image = new Image()
  image.src = image.src
  return image
}
