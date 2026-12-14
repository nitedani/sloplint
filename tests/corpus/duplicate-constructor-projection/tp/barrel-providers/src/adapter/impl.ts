export interface AdapterConfig {
  apiKey: string;
  baseUrl?: string;
}

export class Adapter {
  constructor(
    public readonly config: AdapterConfig,
    public readonly model: string,
  ) {}
}
