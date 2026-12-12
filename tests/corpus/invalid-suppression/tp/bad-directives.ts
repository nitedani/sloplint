export function f(job: Promise<void>) {
  // sloplint-ignore no-such-rule: the rule id is a typo here
  // ^ invalid-suppression
  job.catch(() => {})
  // ^ swallowed-error
  // sloplint-ignore swallowed-error
  // ^ invalid-suppression
  job.catch(() => {})
  // ^ swallowed-error
  // sloplint-ignore swallowed-error: why
  // ^ invalid-suppression
  job.catch(() => {})
  // ^ swallowed-error
  // sloplint-ignore parse-error: parsing is never suppressible
  // ^ invalid-suppression
  job.catch(() => {})
  // ^ swallowed-error
}
