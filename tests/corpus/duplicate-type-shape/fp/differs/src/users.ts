// A member's type differs, or it is optional, or there are only three members.
export type UserAddress = {
  street: string
  city: string
  zip: number
  country?: string
}

export type BillingAddress = {
  street: string
  city: string
  zip: string
  country: string
}

export type Coordinates = {
  x: number
  y: number
  z: number
}
