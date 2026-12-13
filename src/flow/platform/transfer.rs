//! Instantiate platform facts at a concrete operation. Identities refer to caller locals.
use super::{EVERY_ARG, On, Returns, Row, protocol, value};
use crate::model::{Effects, Invoked, Local, MutationKind, Protocol, SinkKind, TaintSet, TyTag};
use std::collections::BTreeMap;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Descriptor {
    Inherited,
    Hidden,
    Enumerable,
}

/// An own descriptor wins even on an Error subclass or for a name on Object.prototype.
pub fn descriptor(tag: TyTag, name: &str, own_enumerable: Option<bool>) -> Option<Descriptor> {
    classify(tag, name, own_enumerable, value::ERROR_HIDDEN, value::OBJECT_PROTOTYPE)
}

fn classify(tag: TyTag, name: &str, own_enumerable: Option<bool>, hidden: &[&str], inherited: &[&str]) -> Option<Descriptor> {
    match own_enumerable {
        Some(true) => Some(Descriptor::Enumerable),
        Some(false) => Some(Descriptor::Hidden),
        None if tag == TyTag::Error && hidden.contains(&name) => Some(Descriptor::Hidden),
        None if matches!(tag, TyTag::PlainObject | TyTag::Error) && inherited.contains(&name) => Some(Descriptor::Inherited),
        _ => None,
    }
}

/// Enumeration observes own descriptors only. Keep the omissions for spread and JSON loss queries.
pub fn enumerate(tag: TyTag, own: Option<&BTreeMap<String, bool>>) -> BTreeMap<String, Descriptor> {
    let mut fields = BTreeMap::new();
    if tag == TyTag::Error {
        fields.extend(value::ERROR_HIDDEN.iter().map(|&name| (name.into(), Descriptor::Hidden)));
    }
    for (name, &enumerable) in own.into_iter().flatten() {
        if let Some(d) = descriptor(tag, name, Some(enumerable)) {
            fields.insert(name.clone(), d);
        }
    }
    fields
}

#[derive(Clone, Copy, Default)]
pub struct Input {
    pub local: Local,
    pub tag: TyTag,
    pub number: Option<f64>,
    pub taint: TaintSet,
    pub sanitized: u16,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Resource {
    pub protocol: Protocol,
    pub name: &'static str,
    pub handle: Option<&'static str>,
    pub token: Local,
    pub listener: Option<(Local, Local)>,
    pub capture: Option<bool>,
    pub options: Option<Local>,
    pub once: bool,
    pub signal: Option<Local>,
}

#[derive(Clone, Copy, Default)]
pub struct Options {
    pub once: bool,
    pub signal: Option<Local>,
    pub capture: Option<bool>,
}

#[derive(Debug, PartialEq)]
pub struct Transfer {
    pub effects: Effects,
    pub writes: Vec<(Local, MutationKind)>,
    pub alias: Option<Local>,
    pub fresh: bool,
    pub tag: TyTag,
    pub nullable: bool,
    pub resolves: TyTag,
    pub invokes: Vec<(Local, Invoked)>,
    pub throws: bool,
    pub handles_rejection: bool,
    pub taint: TaintSet,
    pub sanitized: u16,
    pub sinks: Vec<(Local, SinkKind)>,
    pub invalid_number: Option<Local>,
    pub acquired: Option<Resource>,
    pub released: Option<Resource>,
}

impl Row {
    pub fn invoked(&self, index: usize) -> Invoked {
        let bit = |mask| mask == EVERY_ARG || index < 8 && mask & (1u8 << index) != 0;
        Invoked { now: bit(self.now), later: bit(self.later), result_dropped: false }
    }

    pub fn apply(&self, result: Local, receiver: Option<Input>, args: &[Input], options: Options) -> Transfer {
        self.instantiate(result, receiver, args, options, protocol::PROTOCOLS, protocol::HANDLES)
    }

    fn instantiate(
        &self,
        result: Local,
        receiver: Option<Input>,
        args: &[Input],
        options: Options,
        protocols: &[protocol::ProtocolDef],
        handles: &[&'static str],
    ) -> Transfer {
        let arg = |i: u8| args.get(usize::from(i)).copied();
        let alias = match self.returns {
            Returns::Arg(i) => arg(i),
            Returns::Receiver => receiver,
            _ => None,
        };
        let resource = |(protocol, on): (Protocol, On)| {
            let def = protocols.get(usize::from(protocol.0))?;
            let token = match on {
                On::Result => result,
                On::Arg(i) => arg(i)?.local,
                On::Receiver => receiver?.local,
            };
            let handle = match def.handle {
                TyTag::Handle(index) => handles.get(usize::from(index)).copied(),
                _ => None,
            };
            let listener = if protocol == protocol::LISTENER { Some((arg(0)?.local, arg(1)?.local)) } else { None };
            Some(Resource {
                protocol,
                name: def.name,
                handle,
                token,
                listener,
                options: listener.and_then(|_| arg(2).map(|a| a.local)),
                once: options.once && def.released_by_options.contains(&"once"),
                signal: options.signal.filter(|_| def.released_by_options.contains(&"signal")),
                capture: listener.and(options.capture),
            })
        };
        let mut writes = Vec::new();
        if self.receiver != MutationKind::None
            && let Some(base) = receiver
        {
            writes.push((base.local, self.receiver));
        }
        if let Some(target) = self.writes_arg.and_then(arg) {
            writes.push((target.local, MutationKind::Writes));
        }
        let mut sinks = Vec::new();
        let mut invokes = Vec::new();
        let mut invalid_number = None;
        let mut taint = self.source;
        let mut sanitized = u16::MAX;
        for (i, input) in args.iter().enumerate() {
            let invoked = self.invoked(i);
            if invoked.now || invoked.later {
                invokes.push((input.local, invoked));
            }
            if let Some((kind, pos)) = self.sink
                && (pos == EVERY_ARG || usize::from(pos) == i)
            {
                sinks.push((input.local, kind));
            }
            if let Some(c) = self.contract
                && (usize::from(c.arg) == i || self.member == "fromCodePoint")
                && (self.member != "Array" || args.len() == 1)
                && let Some(n) = input.number
                && (n < c.min || n > c.max || c.integer && n.fract() != 0.0)
            {
                invalid_number = Some(input.local);
            }
            taint.0 |= input.taint.0;
            sanitized &= input.sanitized;
        }
        if args.is_empty() {
            sanitized = 0;
        }
        let handler = if self.member == "then" { arg(1) } else { arg(0) };
        Transfer {
            effects: self.effects,
            writes,
            alias: alias.map(|a| a.local),
            fresh: self.returns == Returns::Fresh,
            tag: if self.tag == TyTag::Unknown { alias.map_or(self.tag, |a| a.tag) } else { self.tag },
            nullable: self.nullable,
            resolves: self.resolves,
            invokes,
            throws: self.throws,
            handles_rejection: self.handles_promise && handler.is_some_and(|a| a.tag == TyTag::Function),
            taint,
            sanitized: sanitized | self.sanitizes,
            sinks,
            invalid_number,
            acquired: self.acquires.and_then(resource),
            released: self.releases.and_then(resource),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::flow::platform::{self, Of, Row};
    use crate::model::Resolution;

    fn input(local: Local) -> Input {
        Input { local, ..Input::default() }
    }

    #[test]
    fn receivers_and_access_kind_select_distinct_contracts() {
        assert_eq!(platform::property(protocol::RESPONSE, "ok").unwrap().tag, TyTag::Bool);
        assert!(platform::method(protocol::RESPONSE, "ok").is_none());
        assert!(platform::property(TyTag::Map, "get").is_none());
        assert!(platform::method(TyTag::Map, "get").unwrap().apply(1, None, &[], Options::default()).nullable);
        let source = platform::global_property("location", "search").unwrap();
        assert_eq!(source.apply(1, None, &[], Options::default()).taint, TaintSet::URL);
        assert!(platform::namespace("location", "search").is_none());
        assert!(platform::import(&Resolution::External("other".into()), "other", "useState").is_none());
        assert!(platform::import(&Resolution::File(crate::model::RepoPath::new("mock.ts")), "react", "useState").is_none());
    }

    #[test]
    fn mutations_change_the_instantiated_operation() {
        let args = [Input { number: Some(1.5), tag: TyTag::Function, ..input(7) }, input(8), input(9)];
        let apply = |r: Row| r.apply(12, Some(input(4)), &args, Options { once: true, signal: Some(99), capture: Some(false) });
        let baseline = apply(Row::PURE);
        for row in [
            Row { effects: Effects::IO, ..Row::PURE },
            Row { receiver: MutationKind::Appends, ..Row::PURE },
            Row { writes_arg: Some(1), ..Row::PURE },
            Row { returns: Returns::Arg(0), ..Row::PURE },
            Row { returns: Returns::Fresh, ..Row::PURE },
            Row { returns: Returns::Receiver, ..Row::PURE },
            Row { tag: TyTag::String, ..Row::PURE },
            Row { now: 1, ..Row::PURE },
            Row { later: 1, ..Row::PURE },
            Row { throws: true, ..Row::PURE },
            Row { handles_promise: true, ..Row::PURE },
            Row { nullable: true, ..Row::PURE },
            Row { resolves: protocol::RESPONSE, ..Row::PURE },
            Row { source: TaintSet::URL, ..Row::PURE },
            Row { sink: Some((SinkKind::Code, 2)), ..Row::PURE },
            Row { sanitizes: platform::taint::URL_COMPONENT, ..Row::PURE },
            Row { acquires: Some((protocol::LISTENER, On::Receiver)), ..Row::PURE },
            Row { releases: Some((protocol::TIMEOUT, On::Arg(1))), ..Row::PURE },
            Row { contract: platform::Contract::new(0, 0.0, 2.0, true), ..Row::PURE },
        ] {
            assert_ne!(apply(row), baseline);
        }
        let mut row = Row { of: Of::Global, member: "f", now: EVERY_ARG, later: EVERY_ARG, ..Row::PURE };
        assert_eq!(row.invoked(8), Invoked { now: true, later: true, result_dropped: false });
        row.sink = Some((SinkKind::Html, EVERY_ARG));
        assert_eq!(apply(row).sinks.iter().map(|(i, _)| *i).collect::<Vec<_>>(), [7, 8, 9]);
    }

    #[test]
    fn release_uses_the_same_token_and_the_listener_options_are_conditional() {
        let opts = Options { once: true, signal: Some(42), capture: Some(true) };
        let args = [input(4), input(5), input(6)];
        let acquire =
            platform::method(TyTag::Unknown, "addEventListener").unwrap().apply(10, Some(input(3)), &args, opts).acquired.unwrap();
        assert_eq!(
            (acquire.name, acquire.token, acquire.listener, acquire.once, acquire.signal, acquire.capture),
            ("listener", 3, Some((4, 5)), true, Some(42), Some(true))
        );
        let response = platform::function("fetch").unwrap().apply(10, None, &args, opts);
        let resource = response.acquired.unwrap();
        assert_eq!(
            (response.resolves, resource.name, resource.token, resource.handle, resource.signal),
            (protocol::RESPONSE, "response body", 10, Some("Response"), None)
        );
        let released =
            platform::method(response.resolves, "text").unwrap().apply(11, Some(input(10)), &[], Options::default()).released.unwrap();
        assert_eq!(released, resource);
        let timer = platform::function("clearTimeout").unwrap().apply(11, None, &args, opts);
        assert_eq!(timer.released.unwrap().token, 4);
    }

    #[test]
    fn rejection_passes_through_a_fulfillment_only_chain() {
        let then = platform::method(TyTag::Promise, "then").unwrap();
        let cb = Input { tag: TyTag::Function, ..input(1) };
        assert!(!then.apply(4, Some(input(3)), &[cb], Options::default()).handles_rejection);
        let handled = then.apply(4, Some(input(3)), &[cb, cb], Options::default());
        assert!(handled.handles_rejection && handled.fresh && handled.tag == TyTag::Promise);
    }

    #[test]
    fn mutations_of_handle_and_protocol_tables_change_ownership() {
        let options = Options { once: true, signal: Some(3), capture: Some(true) };
        let instantiate = |row: &Row, defs: &[protocol::ProtocolDef], names: &[&'static str]| {
            row.instantiate(10, Some(input(4)), &[input(1), input(2)], options, defs, names).acquired.unwrap()
        };
        let fetch = platform::function("fetch").unwrap();
        let listen = platform::method(TyTag::Unknown, "addEventListener").unwrap();
        for row in [fetch, listen] {
            let baseline = instantiate(row, protocol::PROTOCOLS, protocol::HANDLES);
            let mut defs = protocol::PROTOCOLS.to_vec();
            let id = usize::from(baseline.protocol.0);
            defs[id].name = "different";
            assert_ne!(instantiate(row, &defs, protocol::HANDLES), baseline);
            defs[id] = protocol::PROTOCOLS[id];
            defs[id].handle = protocol::REQUEST;
            assert_ne!(instantiate(row, &defs, protocol::HANDLES), baseline);
            let changed = Row { acquires: Some((baseline.protocol, On::Arg(0))), ..*row };
            assert_ne!(instantiate(&changed, protocol::PROTOCOLS, protocol::HANDLES), baseline);
        }
        let mut names = protocol::HANDLES.to_vec();
        let TyTag::Handle(response) = protocol::RESPONSE else { unreachable!() };
        names[usize::from(response)] = "other handle";
        assert_ne!(instantiate(fetch, protocol::PROTOCOLS, &names), instantiate(fetch, protocol::PROTOCOLS, protocol::HANDLES));
        let mut defs = protocol::PROTOCOLS.to_vec();
        defs[usize::from(protocol::LISTENER.0)].released_by_options = &[];
        let changed = instantiate(listen, &defs, protocol::HANDLES);
        assert!(!changed.once && changed.signal.is_none());
    }

    #[test]
    fn own_properties_override_inheritance_and_error_defaults() {
        assert_eq!(classify(TyTag::PlainObject, "constructor", None, value::ERROR_HIDDEN, &[]), None);
        assert_eq!(classify(TyTag::Error, "message", None, &[], value::OBJECT_PROTOTYPE), None);
        assert_eq!(descriptor(TyTag::PlainObject, "constructor", None), Some(Descriptor::Inherited));
        assert_eq!(descriptor(TyTag::OtherObject, "constructor", None), None);
        assert_eq!(descriptor(TyTag::Error, "message", None), Some(Descriptor::Hidden));
        assert_eq!(descriptor(TyTag::Error, "message", Some(true)), Some(Descriptor::Enumerable));
    }
}
