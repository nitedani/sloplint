interface FileHandle {
  readText(): Promise<string>
  close(): Promise<void>
}

interface FsPromises {
  open(path: string, flags: string): Promise<FileHandle>
}

export async function readBundleSafe(fs: FsPromises, paths: string[]): Promise<string[]> {
  const settled = await Promise.allSettled(paths.map((p) => fs.open(p, 'r')))
  const handles = settled
    .filter((r): r is PromiseFulfilledResult<FileHandle> => r.status === 'fulfilled')
    .map((r) => r.value)
  if (handles.length !== paths.length) {
    await Promise.allSettled(handles.map((h) => h.close()))
    throw new Error('failed to open all files')
  }
  try {
    return await Promise.all(handles.map((h) => h.readText()))
  } finally {
    await Promise.allSettled(handles.map((h) => h.close()))
  }
}
