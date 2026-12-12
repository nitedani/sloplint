interface Router {
  replace(path: string): void
}
interface Room {
  join(name: string): void
}

export function enter(router: Router, room: Room, name: string): void {
  router.replace('/lobby')
  room.join(name)
}
