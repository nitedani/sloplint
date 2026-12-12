#!/usr/bin/env node
// Runs the native zeroslop binary that npm installed for this platform, with this process's
// arguments, output and exit code.
import { spawn } from 'node:child_process'
import { createRequire } from 'node:module'

const PACKAGES = {
  'linux x64': 'zeroslop-linux-x64',
  'linux arm64': 'zeroslop-linux-arm64',
  'darwin arm64': 'zeroslop-darwin-arm64',
  'darwin x64': 'zeroslop-darwin-x64',
  'win32 x64': 'zeroslop-win32-x64',
}

/** @returns {never} */
function fail(message) {
  console.error(`zeroslop: ${message}`)
  process.exit(2)
}

function binary() {
  if (process.env.ZEROSLOP_BIN) return process.env.ZEROSLOP_BIN
  const platform = `${process.platform} ${process.arch}`
  const name = PACKAGES[platform]
  if (!name) fail(`no prebuilt binary for ${platform}; run \`cargo install --git https://github.com/nitedani/sloplint\` and set ZEROSLOP_BIN to the binary`)
  const file = process.platform === 'win32' ? 'zeroslop.exe' : 'zeroslop'
  try {
    return createRequire(import.meta.url).resolve(`${name}/bin/${file}`)
  } catch (error) {
    fail(`${name} is not installed (${error.code}); reinstall zeroslop with optional dependencies, or set ZEROSLOP_BIN`)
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
