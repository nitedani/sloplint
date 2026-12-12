interface Quota { used: number }
declare function loadQuota(): Promise<Quota>;
declare function saveQuota(quota: Quota): Promise<void>;
declare function charge(): Promise<number>;
export async function invoice() {
    const quota = await loadQuota();
    const used = quota.used + await charge();
    await saveQuota({ used });
    // ^ persisted-rmw-across-await
}
