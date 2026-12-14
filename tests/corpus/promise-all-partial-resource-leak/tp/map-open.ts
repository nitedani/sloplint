interface FileHandle {
  readText(): Promise<string>
  close(): Promise<void>
}

interface FsPromises {
  open(path: string, flags: string): Promise<FileHandle>
}

export async function readBundle(fs: FsPromises, paths: string[]): Promise<string[]> {
  const handles = await Promise.all(paths.map((p) => fs.open(p, 'r')))
  // ^ promise-all-partial-resource-leak
  try {
    return await Promise.all(handles.map((h) => h.readText()))
  } finally {
    await Promise.allSettled(handles.map((h) => h.close()))
  }
}
