// Two writers can race on one key; the last write wins.
export const cache = new Map<string, string>()
