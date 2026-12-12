export function load(url: string): Promise<string> {
  return new Promise(async (resolve) => {
    // ^ promise-constructor-antipattern
    const response = await fetch(url)
    resolve(await response.text())
  })
}

export function relay(source: Promise<number>): Promise<number> {
  return new Promise((resolve, reject) => {
    // ^ promise-constructor-antipattern
    source.then(resolve, reject)
    // ^ then-chain
  })
}

export function relayChained(source: Promise<number>): Promise<number> {
  return new Promise((resolve, reject) => source.then(resolve).catch(reject))
  // ^ promise-constructor-antipattern then-chain
}
