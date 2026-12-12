//! Engine 3's React part: render purity, state identity, and what deferred callbacks and effect
//! dependencies read. `flow::react` proves each fault; each rule reports its `FlowKind`.

/// A rule that reports one `FlowKind` of the React domain.
macro_rules! react_rule {
    ($name:ident, $id:literal, $kind:ident, $priority:ident, $category:ident, $lane:ident, $summary:literal, $help:literal) => {
        pub static $name: crate::rules::Rule = crate::rules::Rule {
            id: $id,
            summary: $summary,
            help: $help,
            profile: None,
            priority: crate::rules::Priority::$priority,
            category: crate::rules::Category::$category,
            lane: crate::rules::Lane::$lane,
            shadows: &[],
            suppressible: true,
            max: None,
            run: crate::rules::Run::Program({
                fn run(program: &crate::model::Program, out: &mut Vec<crate::finding::Finding>) {
                    crate::flow::react::emit(program, crate::model::FlowKind::$kind, &$name, out);
                }
                run
            }),
            rewitness: None,
        };
    };
}

react_rule!(
    DIRECT_STATE_OR_PROP_MUTATION,
    "direct-state-or-prop-mutation",
    DirectStateOrPropMutation,
    P1,
    Lifecycle,
    Local,
    "`state.items.push(x); setState(state)` or a prop changed in place: React compares by identity and skips the update",
    "build a new value: `setState({ ...state, items: [...state.items, x] })`"
);

react_rule!(
    RENDER_PHASE_IMPURITY_OR_REF_ACCESS,
    "render-phase-impurity-or-ref-access",
    RenderPhaseImpurityOrRefAccess,
    P1,
    Lifecycle,
    Local,
    "A component body that writes outer state, reads `ref.current` or does I/O while rendering: renders can run twice or be thrown away",
    "move the side effect into an effect or an event handler"
);

react_rule!(
    INVALID_DOM_EVENT_USAGE,
    "invalid-dom-event-usage",
    InvalidDomEventUsage,
    P1,
    Lifecycle,
    Local,
    "`removeEventListener(type, () => …)` with a new function, or `event.currentTarget` read after an `await`: nothing is removed, or the target is `null`",
    "keep the handler in a variable and pass the same one, and read `currentTarget` before awaiting"
);

react_rule!(
    STALE_STATE_IN_DEFERRED_CALLBACK,
    "stale-state-in-deferred-callback",
    StaleStateInDeferredCallback,
    P2,
    Lifecycle,
    Local,
    "An effect's timer, listener or `.then` callback that sets a state cell from its value while the effect's dependencies omit the cell: it reads the value of the render that created it",
    "use the setter's function form (`setCount((c) => c + 1)`), or list the cell"
);

react_rule!(
    UNSTABLE_DEP_EFFECT_LOOP,
    "unstable-dep-effect-loop",
    UnstableDepEffectLoop,
    P1,
    Lifecycle,
    Local,
    "An effect that depends on an object or function created during render and sets state on every run: each render makes a new dependency, so it loops",
    "memoize the dependency (`useMemo`, `useCallback`), or depend on its primitive fields"
);
