export const label = 'ui';
export const load = async () => (await import('../api/index')).api();
