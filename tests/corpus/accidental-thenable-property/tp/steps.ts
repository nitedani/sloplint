export const step = {
  when: 'the user signs in',
  then() {
    // ^ accidental-thenable-property
    return 'the dashboard opens'
  },
}

export class Scenario {
  then(_next: () => void) {
    // ^ accidental-thenable-property
    return this
  }
}
