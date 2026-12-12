const EMPTY = /^a[]b$/
// ^ broken-regex
const FORWARD = /\1(a)/
// ^ broken-regex
const OTHER_BRANCH = /(a)|\1b/
// ^ broken-regex
const MISSING = /(a)\2/
// ^ broken-regex
const PRICE = /^price$5/
// ^ broken-regex

export function check(text: string): boolean[] {
  return [EMPTY, FORWARD, OTHER_BRANCH, MISSING, PRICE].map((r) => r.test(text))
}
