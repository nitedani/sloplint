// The status was wrong after a cancelled request.
// ^ history-comment
// The guard was too narrow for requests that ended early.
// A retry would begin with an already finished status.
// The request remains visible in the queue.
// The controller owns the status throughout the request.
export const defaultStatus = 'pending'
