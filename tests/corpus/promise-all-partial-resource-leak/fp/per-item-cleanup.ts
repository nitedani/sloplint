interface FileHandle {
  readText(): Promise<string>
  close(): Promise<void>
}

interface FsPromises {
  open(path: string, flags: string): Promise<FileHandle>
}

export async function readAllFiles(fs: FsPromises, paths: string[]): Promise<string[]> {
  return Promise.all(
    paths.map(async (p) => {
      const handle = await fs.open(p, 'r')
      try {
        return await handle.readText()
      } finally {
        await handle.close()
      }
    }),
  )
}
