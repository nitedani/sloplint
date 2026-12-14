import { Adapter } from './adapter';

export function buildAlpha(apiKey: string, baseUrl: string | undefined, model: string) {
  return new Adapter({ apiKey, baseUrl: baseUrl ?? 'https://alpha.example/v1' }, model);
  // ^ duplicate-constructor-projection
}
