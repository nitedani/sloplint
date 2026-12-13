#!/usr/bin/env node
// Stages the npm packages for a release: one per platform holding its binary, and `slopzero`,
// which installs the one matching the user's platform.
//   node scripts/prepare-npm.mjs --binaries <dir> --out <dir>   <dir>/<rust target>/slopzero[.exe] in
//   node scripts/prepare-npm.mjs --check-sync                    npm/slopzero/package.json matches Cargo.toml
import { chmodSync, copyFileSync, mkdirSync, readFileSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { parseArgs } from 'node:util'
import { writePackageReadme } from './npm-readme.mjs'

const ROOT = join(import.meta.dirname, '..')
const PLATFORMS = [
  { os: 'linux', cpu: 'x64', target: 'x86_64-unknown-linux-musl' },
  { os: 'linux', cpu: 'arm64', target: 'aarch64-unknown-linux-musl' },
  { os: 'darwin', cpu: 'arm64', target: 'aarch64-apple-darwin' },
  { os: 'darwin', cpu: 'x64', target: 'x86_64-apple-darwin' },
  { os: 'win32', cpu: 'x64', target: 'x86_64-pc-windows-msvc' },
]

const packageName = (p) => `@nitedani/slopzero-${p.os}-${p.cpu}`
const stageDir = (p) => `slopzero-${p.os}-${p.cpu}`
const writeJson = (path, value) => writeFileSync(path, `${JSON.stringify(value, null, 2)}\n`)

/** @returns {never} */
function fail(message) {
  console.error(`prepare-npm: ${message}`)
  process.exit(1)
}

const cargo = readFileSync(join(ROOT, 'Cargo.toml'), 'utf8')
const version = cargo.match(/^version = "([^"]+)"$/m)?.[1] ?? fail('no version in Cargo.toml')
const launcher = JSON.parse(readFileSync(join(ROOT, 'npm/slopzero/package.json'), 'utf8'))
const { values } = parseArgs({ options: { 'check-sync': { type: 'boolean' }, binaries: { type: 'string' }, out: { type: 'string' } } })

if (values['check-sync']) {
  const expected = Object.fromEntries(PLATFORMS.map((p) => [packageName(p), version]))
  if (launcher.version !== version) fail(`npm/slopzero/package.json has version ${launcher.version}, Cargo.toml ${version}`)
  for (const field of ['description', 'keywords']) {
    const value = cargo.match(new RegExp(`^${field} = (.+)$`, 'm'))?.[1] ?? fail(`no ${field} in Cargo.toml`)
    if (JSON.stringify(launcher[field]) !== JSON.stringify(JSON.parse(value))) fail(`${field} differs between npm and Cargo`)
  }
  if (JSON.stringify(launcher.optionalDependencies) !== JSON.stringify(expected)) {
    fail(`npm/slopzero/package.json must depend on exactly ${JSON.stringify(expected)}`)
  }
} else {
  if (!values.binaries || !values.out) fail('pass --binaries <dir> and --out <dir>, or --check-sync')
  for (const platform of PLATFORMS) {
    const file = platform.os === 'win32' ? 'slopzero.exe' : 'slopzero'
    const dir = join(values.out, stageDir(platform))
    mkdirSync(join(dir, 'bin'), { recursive: true })
    copyFileSync(join(values.binaries, platform.target, file), join(dir, 'bin', file))
    if (platform.os !== 'win32') chmodSync(join(dir, 'bin', file), 0o755)
    writeJson(join(dir, 'package.json'), {
      name: packageName(platform),
      version,
      description: `The slopzero binary for ${platform.os} ${platform.cpu}`,
      license: launcher.license,
      repository: launcher.repository,
      os: [platform.os],
      cpu: [platform.cpu],
      files: ['bin/'],
    })
  }
  const dir = join(values.out, 'slopzero')
  mkdirSync(join(dir, 'bin'), { recursive: true })
  copyFileSync(join(ROOT, 'npm/slopzero/bin/slopzero.mjs'), join(dir, 'bin/slopzero.mjs'))
  chmodSync(join(dir, 'bin/slopzero.mjs'), 0o755)
  writePackageReadme(dir, version)
  const optionalDependencies = Object.fromEntries(PLATFORMS.map((p) => [packageName(p), version]))
  writeJson(join(dir, 'package.json'), { ...launcher, version, optionalDependencies })
}
