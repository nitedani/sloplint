declare function load(): Promise<string>
export async function read() {
  try {
    return load()
    // ^ unawaited-return-in-try
  } catch (error) {
    throw new Error('read failed', { cause: error })
  }
}
