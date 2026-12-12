import fs from 'node:fs'
import zlib from 'node:zlib'

export function gzip(src: string, dst: NodeJS.WritableStream, onError: (error: Error) => void) {
  const source = fs.createReadStream(src)
  source.on('error', onError)
  source.pipe(zlib.createGzip()).pipe(dst)
}
