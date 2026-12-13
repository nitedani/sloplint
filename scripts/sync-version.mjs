#!/usr/bin/env node
// Syncs Cargo.toml, optionalDependencies and npm/slopzero/README.md to npm/slopzero/package.json's version.
// Invoked by `npm/slopzero`'s `build` script during `@brillout/release-me`.
import { readFileSync, writeFileSync } from 'node:fs'
import { join } from 'node:path'
import { writePackageReadme } from './npm-readme.mjs'

const CARGO_VERSION = /^version = "[^"]+"$/m

function main() {
  const root = join(import.meta.dirname, '..')
  const launcherPath = join(root, 'npm/slopzero/package.json')
  const cargoPath = join(root, 'Cargo.toml')

  const launcher = JSON.parse(readFileSync(launcherPath, 'utf8'))
  const version = launcher.version
  if (typeof version !== 'string' || version.length === 0) {
    throw new Error('npm/slopzero/package.json is missing a version string')
  }

  const optionalDependencies = Object.fromEntries(
    Object.keys(launcher.optionalDependencies ?? {}).map((name) => [name, version]),
  )
  const nextLauncher = `${JSON.stringify({ ...launcher, optionalDependencies }, null, 2)}\n`
  if (nextLauncher !== readFileSync(launcherPath, 'utf8')) {
    writeFileSync(launcherPath, nextLauncher)
  }

  const cargo = readFileSync(cargoPath, 'utf8')
  const nextCargo = cargo.replace(CARGO_VERSION, `version = "${version}"`)
  if (nextCargo !== cargo) {
    writeFileSync(cargoPath, nextCargo)
  }

  writePackageReadme(join(root, 'npm/slopzero'), version)
}

main()
