const FILE_SCHEME = /^file:\/\//

export function stripFileScheme(fileUrl: string): string {
  return fileUrl.replace(FILE_SCHEME, '')
  // ^ windows-drive-or-sep-slice
}
