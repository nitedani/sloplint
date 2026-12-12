interface Named {
  name: string
}

export interface Tagged extends Named {}

export class Tagged {
  tag = 'x'
}
