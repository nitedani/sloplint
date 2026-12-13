import { readFileSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'

// The launcher ships without the repository's docs or images. Keep its links on the release tag.
export function writePackageReadme(dir, version) {
  const repo = 'nitedani/slopzero'
  const readme = readFileSync(join(import.meta.dirname, '..', 'README.md'), 'utf8')
    .replace(/\b(src|srcset)="assets\//g, `$1="https://raw.githubusercontent.com/${repo}/v${version}/assets/`)
    .replace(/\]\((?=docs\/|\.github\/|LICENSE\))/g, `](https://github.com/${repo}/blob/v${version}/`)
  writeFileSync(join(dir, 'README.md'), readme)
}
