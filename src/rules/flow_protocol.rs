//! Engine 3, protocols, settlement and ticks: handles released on every path, promises settled,
//! state that outlives a suspension. Each rule reports what one check of `flow::{protocol, settle,
//! tick}` proves, with its trace.

use super::flow_rule;

flow_rule!(
    RESOURCE_LEAK_ON_ERROR_PATH,
    "resource-leak-on-error-path",
    ResourceLeakOnErrorPath,
    P2,
    Lifecycle,
    Local,
    "A handle the function releases on its normal path but not when a call between the acquire and the release throws",
    "release in `finally`, or with `using`"
);

flow_rule!(
    USE_AFTER_CLOSE,
    "use-after-close",
    UseAfterClose,
    P1,
    Lifecycle,
    Local,
    "A second `response.json()` without `clone()`, a header set after `res.end()`, or a read after `close()`: a use of a handle every path has already released",
    "read the body once and keep the value, or return after ending the response"
);

flow_rule!(
    UNCHECKED_FETCH_STATUS,
    "unchecked-fetch-status",
    UncheckedFetchStatus,
    P2,
    Errors,
    Local,
    "`await (await fetch(url)).json()` with no read of `ok` or `status`: an error page is parsed as data",
    "check `response.ok` (or the status) before reading the body"
);

flow_rule!(
    DROPPED_DISPOSER,
    "dropped-disposer",
    DroppedDisposer,
    P2,
    Lifecycle,
    Local,
    "`subscribe(listener)`, `store.watch(f)` or `on(event, f)` as a statement whose returned unsubscribe function is thrown away",
    "keep the returned function and call it when the subscriber goes away"
);

flow_rule!(
    STREAM_PIPE_UNHANDLED_ERROR,
    "stream-pipe-unhandled-error",
    StreamPipeUnhandledError,
    P3,
    Errors,
    Local,
    "`readable.pipe(writable)` with no `'error'` listener on the source: an error is unhandled and the destination stays open",
    "use `pipeline(readable, writable, callback)` from `node:stream`"
);

flow_rule!(
    REENTRANT_ACQUIRE,
    "reentrant-acquire",
    ReentrantAcquire,
    P1,
    Async,
    Local,
    "A call that takes a non-reentrant lock while this function already holds it: the second acquire waits for itself",
    "release the lock before the call, or pass the held lock down"
);

flow_rule!(
    UNBOUNDED_RETENTION_CHAIN,
    "unbounded-retention-chain",
    UnboundedRetentionChain,
    P3,
    Lifecycle,
    Local,
    "`node.prev = last; last = node` on module state with nothing ever cutting the link: every call keeps every earlier object alive",
    "clear the old link (`prev.next = null`), or keep a bounded window"
);

flow_rule!(
    UNHANDLED_NODE_CALLBACK_ERROR,
    "unhandled-node-callback-error",
    UnhandledNodeCallbackError,
    P2,
    Errors,
    Local,
    "A callback that the API calls with an error first, `(err, value) => …`, that never reads `err`",
    "handle `err` first: `if (err) return done(err)`"
);

flow_rule!(
    SYNC_IO_IN_ASYNC_HANDLER,
    "sync-io-in-async-handler",
    SyncIoInAsyncHandler,
    P3,
    Async,
    Local,
    "`readFileSync`, `execSync` or another blocking call inside an `async` function that also awaits: it stalls every request while it runs",
    "use the promise form (`fs.promises.readFile`, `execFile` with `promisify`)"
);

flow_rule!(
    UNSETTLED_PROMISE,
    "unsettled-promise",
    UnsettledPromise,
    P1,
    Async,
    Local,
    "`new Promise((resolve, reject) => …)` with a path that calls neither, or a stored resolver that a throw skips while the promise is awaited elsewhere: the waiter hangs",
    "settle on every path: `reject` in the `catch`, or settle in `finally`"
);

flow_rule!(
    DELAYED_REJECTION,
    "delayed-rejection",
    DelayedRejection,
    P2,
    Async,
    Local,
    "`const p = load(); await other(); await p`: if `p` rejects while the function waits on `other`, the rejection is unhandled",
    "await both together (`Promise.all`), or attach `.catch` to `p` before the first `await`"
);

flow_rule!(
    DROPPED_CALLBACK_PROMISE,
    "dropped-callback-promise",
    DroppedCallbackPromise,
    P2,
    Async,
    Local,
    "An `async` function passed where the callee calls it and drops the result: its rejection is never handled",
    "catch inside the callback, or pass a function that returns nothing"
);

flow_rule!(
    AMBIENT_STATE_ACROSS_AWAIT,
    "ambient-state-across-await",
    AmbientStateAcrossAwait,
    P1,
    Async,
    Local,
    "A request's value stored in module state and restored only after an `await`, a timer or a callback: another request running in between reads it",
    "restore the state in a `finally` in the same tick, or carry the value in `AsyncLocalStorage`"
);
