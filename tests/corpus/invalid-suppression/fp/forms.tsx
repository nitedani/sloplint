export function f(job: Promise<void>, x: unknown) {
// ^ hotspot-function
  // slopzero-ignore swallowed-error: the job reports its own failures
  job.catch(() => {})
  // ^ then-chain
  job.catch(() => {}) // slopzero-ignore swallowed-error: shutdown races are expected here
  // ^ then-chain
  /* slopzero-ignore side-effect-ternary, swallowed-error: the plugin
     callback contract kept for the plugin API */
  x ? job.catch(() => {}) : job.then(() => {}, () => null)
  // ^ then-chain then-chain
  /**
   * slopzero-ignore then-truthiness: the plugin API accepts foreign thenables
   */
  return x.then ? 1 : 2
}
export const View = (x: unknown) => (
  <div>
    {/* slopzero-ignore then-truthiness: props may carry foreign thenables */}
    {x.then && <span />}
  </div>
)
