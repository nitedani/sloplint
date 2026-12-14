export function LiveBanner() {
  const stamp = Date.now()
  // ^ ssr-nondeterministic-render
  return (
    <div data-ts={stamp}>
      <time>{new Date().toLocaleTimeString()}</time>
      // ^ ssr-nondeterministic-render
    </div>
  )
}
