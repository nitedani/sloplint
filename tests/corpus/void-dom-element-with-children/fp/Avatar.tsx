export function Avatar({ src, name }: { src: string; name: string }) {
  return (
    <figure>
      <img src={src} alt={name} />
      <figcaption>{name}</figcaption>
    </figure>
  )
}
