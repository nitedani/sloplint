#!/usr/bin/env node
// Runs the native slopzero binary that npm installed for this platform, with this process's
// arguments, output and exit code.
import { spawn } from 'node:child_process'
import { createRequire } from 'node:module'

const PACKAGES = {
  'linux x64': 'slopzero-linux-x64',
  'linux arm64': 'slopzero-linux-arm64',
  'darwin arm64': 'slopzero-darwin-arm64',
  'darwin x64': 'slopzero-darwin-x64',
  'win32 x64': 'slopzero-win32-x64',
}

/** @returns {never} */
function fail(message) {
  console.error(`slopzero: ${message}`)
  process.exit(2)
}

function binary() {
  if (process.env.SLOPZERO_BIN) return process.env.SLOPZERO_BIN
  const platform = `${process.platform} ${process.arch}`
  const name = PACKAGES[platform]
  if (!name) fail(`no prebuilt binary for ${platform}; run \`cargo install --git https://github.com/nitedani/slopzero\` and set SLOPZERO_BIN to the binary`)
  const file = process.platform === 'win32' ? 'slopzero.exe' : 'slopzero'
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
