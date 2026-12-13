interface Meta {
  sender: string
}
export function senderSnapshot(meta: Meta): string {
  Object.freeze(meta)
  // ^ param-mutation
  return meta.sender
}
