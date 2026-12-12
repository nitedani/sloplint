// The package's public contract: users implement it.
export interface Plugin {
  name: string
}

export class CorePlugin implements Plugin {
  name = 'core'
}
