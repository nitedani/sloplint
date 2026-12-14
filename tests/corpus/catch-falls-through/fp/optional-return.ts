export async function probeIsDir(
  stat: (p: string) => Promise<{ isDirectory: () => boolean }>,
  report: (error: unknown) => void,
  path: string,
) {
  let isDir
  try {
    const stats = await stat(path)
    isDir = stats.isDirectory()
  } catch (error) {
    report(error)
  }
  return isDir
}
