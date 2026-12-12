import fs from 'node:fs'
import zlib from 'node:zlib'

export function gzip(src: string, dst: NodeJS.WritableStream) {
  const source = fs.createReadStream(src)
  source.pipe(zlib.createGzip()).pipe(dst)
  // ^ stream-pipe-unhandled-error
}
