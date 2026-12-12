import { Node } from './node'

export class Tree {
  root(): Node {
    return new Node(this)
  }
}
