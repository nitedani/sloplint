interface ChannelEntry {
  channelId: number
}

function writeChannelHeader(frame: Uint8Array, channelId: number): void {
  frame[0] = (channelId >> 8) & 0xff
  frame[1] = channelId & 0xff
}

export function encodeChannelFrame(entry: ChannelEntry, payload: Uint8Array): Uint8Array {
  if (!Number.isInteger(entry.channelId) || entry.channelId < 0) {
    // ^ wire-identity-truncation-collision
    throw new RangeError('invalid channelId')
  }
  const frame = new Uint8Array(2 + payload.byteLength)
  writeChannelHeader(frame, entry.channelId)
  frame.set(payload, 2)
  return frame
}
