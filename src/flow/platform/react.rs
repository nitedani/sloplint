//! React's hooks, by name: they dispatch through a mutable dispatcher no bounded lowering follows, so
//! their contracts are written here. Each marks its caller as calling a hook; the callbacks they take
//! run during render (`now`) or after commit (`later`).

use super::{Of, Returns, Row};
use crate::model::{Effects, TyTag};

const fn hook(member: &'static str) -> Row {
    Row { effects: Effects::HOOKS, ..Row::pure(Of::Hook, member) }
}

/// A hook whose callback runs after the commit, and whose callback's result is a cleanup.
const fn effect(member: &'static str) -> Row {
    Row { later: 1, effects: Effects::HOOKS.with(Effects::SCHEDULES), ..hook(member) }
}

pub static ROWS: &[Row] = &[
    // `[state, setState]`: a lazy initializer runs during the first render.
    Row { now: 1, returns: Returns::Fresh, tag: TyTag::Array, ..hook("useState") },
    Row { now: 0b100, later: 1, returns: Returns::Fresh, tag: TyTag::Array, ..hook("useReducer") },
    Row { later: 0b10, returns: Returns::Fresh, tag: TyTag::Array, ..hook("useOptimistic") },
    Row { later: 1, returns: Returns::Fresh, tag: TyTag::Array, ..hook("useActionState") },
    Row { returns: Returns::Fresh, tag: TyTag::Array, ..hook("useTransition") },
    effect("useEffect"),
    effect("useLayoutEffect"),
    effect("useInsertionEffect"),
    Row { now: 1, ..hook("useMemo") },
    // The same function back until a dependency changes.
    Row { returns: Returns::Arg(0), tag: TyTag::Function, ..hook("useCallback") },
    Row { returns: Returns::Fresh, tag: TyTag::Function, ..hook("useEffectEvent") },
    // `{ current }`, the same object on every render.
    Row { returns: Returns::Fresh, tag: TyTag::PlainObject, ..hook("useRef") },
    hook("useContext"),
    Row { tag: TyTag::String, ..hook("useId") },
    hook("useDeferredValue"),
    // `subscribe` runs after commit; the snapshot getters run during render.
    Row { now: 0b110, later: 1, effects: Effects::HOOKS.with(Effects::SCHEDULES), ..hook("useSyncExternalStore") },
    Row { later: 0b10, ..hook("useImperativeHandle") },
    hook("useDebugValue"),
    Row { returns: Returns::Fresh, tag: TyTag::PlainObject, ..hook("useFormStatus") },
    // Suspends by throwing while the promise is pending.
    Row { throws: true, ..hook("use") },
];
