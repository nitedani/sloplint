export type UserAddress = {
  city: string
  street: string
  country?: string
  zip: string
}

export function format(address: { street: string; city: string; zip: string; country?: string }) {
  return `${address.street}, ${address.zip} ${address.city}`
}
