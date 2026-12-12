export const fail = () => new Promise<void>((_resolve, reject) => reject('boom'))
// ^ reject-non-error
