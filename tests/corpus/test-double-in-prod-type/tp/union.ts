export type Backend = 'http' | 'grpc' | 'fake'
// ^ test-double-in-prod-type

export function connect(backend: Backend) {
  return backend === 'fake' ? null : backend
}
