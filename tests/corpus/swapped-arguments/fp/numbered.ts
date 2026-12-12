/** Whether `root1` starts with `root2` */
function startsWith(root1: string, root2: string) {
  return root1.startsWith(root2)
}

/** Whether what applies at `location1` also applies at `location2` */
export function isInherited(location1: string, location2: string) {
  const root1 = location1.split('/+')[0] ?? '/'
  const root2 = location2.split('/+')[0] ?? '/'
  return startsWith(root2, root1)
}
