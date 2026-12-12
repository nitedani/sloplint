export type User = {
  id: string
  name: string
  email: string
  created: Date
  admin: boolean
}

export type Account = {
// ^ near-duplicate-type
  id: string
  name: string
  email: string
  created: Date
  plan: string
}
