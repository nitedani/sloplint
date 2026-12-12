interface Loader {
  // ^ single-implementation-interface
  load(): Promise<string>
}
export const object: Loader = {
  async load() {
    return 'object'
  },
}
export const property: Loader = { load: async () => 'property' }
export class Factory implements Loader {
  async load() {
    return 'class'
  }
}
export function register(load: (task: () => Promise<string>) => void) {
  load(async () => 'callback')
}
