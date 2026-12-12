export function f(job: Promise<void>) {
  // zeroslop-ignore no-such-rule: the rule id is a typo here
  // ^ invalid-suppression
  job.catch(() => {})
  // ^ swallowed-error
  // zeroslop-ignore swallowed-error
  // ^ invalid-suppression
  job.catch(() => {})
  // ^ swallowed-error
  // zeroslop-ignore swallowed-error: why
  // ^ invalid-suppression
  job.catch(() => {})
  // ^ swallowed-error
  // zeroslop-ignore parse-error: parsing is never suppressible
  // ^ invalid-suppression
  job.catch(() => {})
  // ^ swallowed-error
}
