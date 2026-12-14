export interface ClientConfig {
  apiKey: string;
  baseUrl?: string;
}

export class Client {
  constructor(
    public readonly config: ClientConfig,
    public readonly model: string,
  ) {}
}
