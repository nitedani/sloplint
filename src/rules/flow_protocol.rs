//! Engine 3, protocols, settlement and ticks: handles released on every path, promises settled,
//! state that outlives a suspension. Each rule reports what one check of `flow::{protocol, settle,
//! tick}` proves, with its trace.

use super::{Rule, Run};
use crate::finding::Finding;
use crate::flow::{protocol, settle, tick};
use crate::model::{FlowFinding, Program, Trace};

/// A rule of Engine 3: it reports the findings `$check` proves over the program.
macro_rules! engine_rule {
    ($name:ident, $id:literal, $check:path, $priority:ident, $category:ident, $lane:ident, $summary:literal, $help:literal) => {
        pub static $name: Rule = Rule {
            id: $id,
            summary: $summary,
            help: $help,
            profile: None,
            priority: super::Priority::$priority,
            category: super::Category::$category,
            lane: super::Lane::$lane,
            shadows: &[],
            suppressible: true,
            max: None,
            run: Run::Program({
                fn run(program: &Program, out: &mut Vec<Finding>) {
                    emit(program, $check(program), &$name, out);
                }
                run
            }),
            rewitness: None,
        };
    };
}

/// A `finally` is lowered once per way into it, so one source line can be found once per copy.
fn emit(program: &Program, found: Vec<FlowFinding>, rule: &'static Rule, out: &mut Vec<Finding>) {
    let mut seen = std::collections::BTreeSet::new();
    for found in found {
        if !seen.insert((found.function, found.span.start, found.message.clone())) {
            continue;
        }
        let function = program.function(found.function);
        let path = program.function_path(found.function);
        let mut finding = Finding::new(rule, path, found.span, &function.anchor, &found.message, found.message.clone());
        finding.trace = found.trace.steps.into_iter().take(Trace::MAX_STEPS).collect();
        out.push(finding);
    }
}

engine_rule!(
    RESOURCE_LEAK_ON_ERROR_PATH,
    "resource-leak-on-error-path",
    protocol::resource_leaks,
    P2,
    Lifecycle,
    Local,
    "A handle the function releases on its normal path but not when a call between the acquire and the release throws",
    "release in `finally`, or with `using`"
);

engine_rule!(
    USE_AFTER_CLOSE,
    "use-after-close",
    protocol::uses_after_close,
    P1,
    Lifecycle,
    Local,
    "A second `response.json()` without `clone()`, a header set after `res.end()`, or a read after `close()`: a use of a handle every path has already released",
    "read the body once and keep the value, or return after ending the response"
);

engine_rule!(
    UNCHECKED_FETCH_STATUS,
    "unchecked-fetch-status",
    protocol::unchecked_fetch_statuses,
    P2,
    Errors,
    Local,
    "`await (await fetch(url)).json()` with no read of `ok` or `status`: an error page is parsed as data",
    "check `response.ok` (or the status) before reading the body"
);

engine_rule!(
    DROPPED_DISPOSER,
    "dropped-disposer",
    protocol::dropped_disposers,
    P2,
    Lifecycle,
    Local,
    "`subscribe(listener)`, `store.watch(f)` or `on(event, f)` as a statement whose returned unsubscribe function is thrown away",
    "keep the returned function and call it when the subscriber goes away"
);

engine_rule!(
    STREAM_PIPE_UNHANDLED_ERROR,
    "stream-pipe-unhandled-error",
    protocol::unhandled_pipes,
    P3,
    Errors,
    Local,
    "`readable.pipe(writable)` with no `'error'` listener on the source: an error is unhandled and the destination stays open",
    "use `pipeline(readable, writable, callback)` from `node:stream`"
);

engine_rule!(
    REENTRANT_ACQUIRE,
    "reentrant-acquire",
    protocol::reentrant_acquires,
    P1,
    Async,
    Local,
    "A call that takes a non-reentrant lock while this function already holds it: the second acquire waits for itself",
    "release the lock before the call, or pass the held lock down"
);

engine_rule!(
    UNBOUNDED_RETENTION_CHAIN,
    "unbounded-retention-chain",
    protocol::retention_chains,
    P3,
    Lifecycle,
    Local,
    "`node.prev = last; last = node` on module state with nothing ever cutting the link: every call keeps every earlier object alive",
    "clear the old link (`prev.next = null`), or keep a bounded window"
);

engine_rule!(
    UNHANDLED_NODE_CALLBACK_ERROR,
    "unhandled-node-callback-error",
    protocol::unread_callback_errors,
    P2,
    Errors,
    Local,
    "A callback that the API calls with an error first, `(err, value) => …`, that never reads `err`",
    "handle `err` first: `if (err) return done(err)`"
);

engine_rule!(
    SYNC_IO_IN_ASYNC_HANDLER,
    "sync-io-in-async-handler",
    protocol::blocking_calls,
    P3,
    Async,
    Local,
    "`readFileSync`, `execSync` or another blocking call inside an `async` function that also awaits: it stalls every request while it runs",
    "use the promise form (`fs.promises.readFile`, `execFile` with `promisify`)"
);

engine_rule!(
    UNSETTLED_PROMISE,
    "unsettled-promise",
    settle::unsettled_promises,
    P1,
    Async,
    Local,
    "`new Promise((resolve, reject) => …)` with a path that calls neither, or a stored resolver that a throw skips while the promise is awaited elsewhere: the waiter hangs",
    "settle on every path: `reject` in the `catch`, or settle in `finally`"
);

engine_rule!(
    DELAYED_REJECTION,
    "delayed-rejection",
    settle::delayed_rejections,
    P2,
    Async,
    Local,
    "`const p = load(); await other(); await p`: if `p` rejects while the function waits on `other`, the rejection is unhandled",
    "await both together (`Promise.all`), or attach `.catch` to `p` before the first `await`"
);

engine_rule!(
    DROPPED_CALLBACK_PROMISE,
    "dropped-callback-promise",
    settle::dropped_callback_promises,
    P2,
    Async,
    Local,
    "An `async` function passed where the callee calls it and drops the result: its rejection is never handled",
    "catch inside the callback, or pass a function that returns nothing"
);

engine_rule!(
    AMBIENT_STATE_ACROSS_AWAIT,
    "ambient-state-across-await",
    tick::ambient_states,
    P1,
    Async,
    Local,
    "A request's value stored in module state and restored only after an `await`, a timer or a callback: another request running in between reads it",
    "restore the state in a `finally` in the same tick, or carry the value in `AsyncLocalStorage`"
);
