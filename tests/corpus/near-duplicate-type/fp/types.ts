export type User = {
  id: string
  name: string
  email: string
  created: Date
}

export type Order = {
  id: string
  total: number
  placed: Date
  items: string[]
}
