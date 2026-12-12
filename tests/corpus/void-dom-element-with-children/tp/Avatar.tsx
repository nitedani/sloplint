export function Avatar({ src, name }: { src: string; name: string }) {
  return <img src={src} alt={name}>{name}</img>
  // ^ void-dom-element-with-children
}
