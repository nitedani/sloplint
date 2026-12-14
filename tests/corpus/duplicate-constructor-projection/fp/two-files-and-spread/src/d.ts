import { Client, type ClientConfig } from './client';

export function makeD(config: ClientConfig, model: string) {
  return new Client(config, model);
}
