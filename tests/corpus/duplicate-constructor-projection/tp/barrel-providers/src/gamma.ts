import { Adapter } from './adapter';

export function buildGamma(baseUrl: string | undefined, model: string) {
  return new Adapter({ apiKey: 'local', baseUrl: baseUrl ?? 'http://localhost:8080/v1' }, model);
}
