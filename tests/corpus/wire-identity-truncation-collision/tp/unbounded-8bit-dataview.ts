export function packSlotHeader(slotId: number, payload: Uint8Array): Uint8Array | null {
  if (Number.isInteger(slotId) && slotId >= 0) {
    // ^ wire-identity-truncation-collision
    const frame = new Uint8Array(1 + payload.byteLength)
    const view = new DataView(frame.buffer)
    view.setUint8(0, slotId)
    frame.set(payload, 1)
    return frame
  }
  return null
}
