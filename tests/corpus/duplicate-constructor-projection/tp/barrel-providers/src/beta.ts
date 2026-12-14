import { Adapter } from './adapter';

export function buildBeta(apiKey: string, baseUrl: string | undefined, model: string) {
  return new Adapter({ apiKey, baseUrl }, model);
}
