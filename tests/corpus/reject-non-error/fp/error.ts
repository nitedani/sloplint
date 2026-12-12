export const fail = () => new Promise<void>((_resolve, reject) => reject(new Error('boom')))
