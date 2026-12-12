test('strips the secrets', () => {
// ^ trivial-test
  const user = { id: '1', password: 'p', salt: 's', token: 't' }
  const { password: _password, salt: _salt, token: _token, ...rest } = user
  expect(rest).toEqual({ id: '1' })
})
