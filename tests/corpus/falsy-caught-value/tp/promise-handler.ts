import { fetchReport } from 'report-client'

export function load(id: string) {
  return fetchReport(id).catch((reason: unknown) => {
    if (reason) {
      // ^ falsy-caught-value
      return { failed: true }
    }
    return { failed: false }
  })
}
