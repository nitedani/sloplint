export class ProtocolViolationError extends Error {}

export class ParticipantStub {
  publish(): never {
    throw new ProtocolViolationError('a publish request reached a participant stub')
  }
}

export class LoggerNoop {
  info(): void {
    // a no-op stand-in: logging is turned off
  }
}

export function decode(bytes: Uint8Array): string {
  if (bytes.length > 0) return String.fromCharCode(...bytes)
  throw new TypeError('decoding an empty frame is not implemented by the protocol')
}

export function refuse(): never {
  throw new ProtocolViolationError('not implemented by peers of this version')
}
