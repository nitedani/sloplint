const FS_PREFIX = '/@fs/';

export function emitDepWrapper(id: string, isCss: boolean): string {
  const imported = JSON.stringify(`${FS_PREFIX}${id}`);
  // ^ scattered-import-emission
  if (isCss) {
    return `import ${imported}`;
  }
  return `export * from ${imported}`;
}
