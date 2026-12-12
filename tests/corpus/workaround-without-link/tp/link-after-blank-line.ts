// Hack: retry the read once, the file system reports EBUSY on Windows.
// ^ workaround-without-link

// See https://github.com/nodejs/node/issues/1234 for the lock semantics.
export const RETRIES = 1
