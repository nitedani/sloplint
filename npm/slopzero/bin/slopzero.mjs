#!/usr/bin/env node
// Runs the native slopzero binary that npm installed for this platform, or the newer one
// `slopzero --update` put in the cache, with this process's arguments, output and exit code.
import { spawn } from 'node:child_process'
import { existsSync, readFileSync } from 'node:fs'
import { createRequire } from 'node:module'
import { homedir } from 'node:os'
import { join } from 'node:path'

const PACKAGES = {
  'linux x64': '@nitedani/slopzero-linux-x64',
  'linux arm64': '@nitedani/slopzero-linux-arm64',
  'darwin arm64': '@nitedani/slopzero-darwin-arm64',
  'darwin x64': '@nitedani/slopzero-darwin-x64',
  'win32 x64': '@nitedani/slopzero-win32-x64',
}

/** @returns {never} */
function fail(message) {
  console.error(`slopzero: ${message}`)
  process.exit(2)
}

const VERSION = /^(\d+)\.(\d+)\.(\d+)$/

/** `[major, minor, patch]`, or `[]` for anything else. */
const parseVersion = (text) => VERSION.exec(text.trim())?.slice(1).map(Number) ?? []

/** The binary the background update put in the cache, when it is newer than this package's. */
function updated(file) {
  const { env } = process
  const cache = process.platform === 'win32' ? env.LOCALAPPDATA : (env.XDG_CACHE_HOME?.length ? env.XDG_CACHE_HOME : join(homedir(), '.cache'))
  const bin = cache && join(cache, 'slopzero', 'bin')
  const found = bin && existsSync(join(bin, file)) && existsSync(join(bin, 'version'))
  const cached = parseVersion(found ? readFileSync(join(bin, 'version'), 'utf8') : '')
  const bundled = parseVersion(JSON.parse(readFileSync(new URL('../package.json', import.meta.url), 'utf8')).version)
  const differ = cached.findIndex((part, i) => part !== bundled[i])
  return differ >= 0 && cached[differ] > bundled[differ] ? join(bin, file) : undefined
}

function binary() {
  if (process.env.SLOPZERO_BIN) return process.env.SLOPZERO_BIN
  const file = process.platform === 'win32' ? 'slopzero.exe' : 'slopzero'
  const newer = updated(file)
  if (newer) return newer
  const platform = `${process.platform} ${process.arch}`
  const name = PACKAGES[platform]
  if (!name) fail(`no prebuilt binary for ${platform}; run \`cargo install --git https://github.com/nitedani/slopzero\` and set SLOPZERO_BIN to the binary`)
  try {
    return createRequire(import.meta.url).resolve(`${name}/bin/${file}`)
  } catch (error) {
    fail(`${name} is not installed (${error.code}); reinstall slopzero with optional dependencies, or set SLOPZERO_BIN`)
  }
}

const path = binary()
const child = spawn(path, process.argv.slice(2), { stdio: 'inherit' })
for (const signal of ['SIGINT', 'SIGTERM']) process.on(signal, () => child.kill(signal))
child.on('error', (error) => fail(`cannot run ${path}: ${error.message}`))
child.on('exit', (code, signal) => {
  if (signal) {
    process.removeAllListeners(signal)
    process.kill(process.pid, signal)
  } else {
    process.exit(code)
  }
})
