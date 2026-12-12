type Group = { members: string[] }

export function everyone(groups: Group[]) {
  return groups.map((g) => g.members).flat()
  // ^ redundant-array-pass
}

export function everyoneOnce(groups: Group[]) {
  return groups.map((g) => [...g.members, '']).flat(1)
  // ^ redundant-array-pass
}
