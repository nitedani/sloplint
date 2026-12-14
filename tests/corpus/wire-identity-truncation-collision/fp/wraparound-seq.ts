function writePacketSeq(frame: Uint8Array, seq: number): void {
  frame[0] = (seq >> 8) & 0xff
  frame[1] = seq & 0xff
}

export function encodeSeqPacket(seq: number, color: number): Uint8Array {
  if (!Number.isInteger(seq) || seq < 0) {
    throw new RangeError('invalid seq')
  }
  if (!Number.isInteger(color) || color < 0) {
    throw new RangeError('invalid color')
  }
  const frame = new Uint8Array(3)
  writePacketSeq(frame, seq)
  frame[2] = color & 0xff
  return frame
}
