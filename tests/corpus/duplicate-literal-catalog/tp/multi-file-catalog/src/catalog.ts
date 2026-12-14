const chatModelIds = ['alpha-1', 'alpha-2', 'alpha-3'] as const;

export function listChatModels(): readonly string[] {
  return [...chatModelIds];
}
