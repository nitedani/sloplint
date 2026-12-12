export function weekday(day: number): string {
  let name = ''
  if (day === 0) {
  // ^ control-flow-as-table
    name = 'Sunday'
  } else if (day === 1) {
    name = 'Monday'
  } else if (day === 2) {
    name = 'Tuesday'
  } else if (day === 3) {
    name = 'Wednesday'
  } else if (day === 4) {
    name = 'Thursday'
  } else if (day === 5) {
    name = 'Friday'
  } else {
    name = 'Saturday'
  }
  return name
}
