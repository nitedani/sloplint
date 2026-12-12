export function f(job: Promise<void>, x: any) {
  // sloplint-ignore swallowed-error: the job reports its own failures
  job.catch(() => {})
  job.catch(() => {}) // sloplint-ignore swallowed-error: shutdown races are expected here
  /* sloplint-ignore side-effect-ternary, swallowed-error: legacy
     callback contract kept for the plugin API */
  x ? job.catch(() => {}) : job.then(() => {}, () => null)
  /**
   * sloplint-ignore then-truthiness: the plugin API accepts foreign thenables
   */
  return x.then ? 1 : 2
}
export const View = (x: any) => (
  <div>
    {/* sloplint-ignore then-truthiness: props may carry foreign thenables */}
    {x.then && <span />}
  </div>
)
