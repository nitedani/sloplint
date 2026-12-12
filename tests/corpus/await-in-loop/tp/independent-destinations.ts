export async function record(files: string[], appendLine: (file: string, line: string) => Promise<void>) {
  for (const file of files) {
    await appendLine(file, 'started')
    // ^ await-in-loop
  }
}
