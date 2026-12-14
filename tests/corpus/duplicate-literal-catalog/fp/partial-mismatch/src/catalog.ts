const chatModelIds = ['model-a', 'model-b', 'model-c', 'model-d'] as const;

export function listChatModels(): readonly string[] {
  return [...chatModelIds];
}
