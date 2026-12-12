import { Tree } from './tree'
// ^ type-only-import-export-leak module-cycle

export class Node {
  constructor(readonly tree: Tree) {}
}
