const lines: string[] = []

const logger = {
  lines,
  log(line: string) {
    this.lines.push(line)
  },
}

// A method call binds `this`: not a forwarder.
const log = (line: string) => logger.log(line)

function move(from: string, to: string) {
  return `${from}->${to}`
}

const back = (from: string, to: string) => move(to, from)
const fromHome = (to: string) => move('home', to)

function measure(value: unknown) {
  return String(value).length
}

// Narrows what the target accepts.
const measureText = (text: string) => measure(text)

export function counter(start: number) {
  const add = (n: number) => step(n)
  function step(n: number) {
    return start + n
  }
  return [add(1), add(2)]
}

const onClick = (event: Event) => handle(event)

function handle(event: Event) {
  return event.type
}

document.addEventListener('click', onClick)

export function run() {
  log('a')
  return [back('a', 'b'), fromHome('c'), measureText('d')]
}
