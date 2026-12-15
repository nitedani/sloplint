//! The semantic engines: an abstract interpreter over each function's `FlowBody` with pluggable
//! domains, the platform's built-ins as data, and the report that turns what the domains prove into
//! findings. Nothing here names the parser's or the type checker's types: `front` lowers the syntax
//! into `FlowBody`s, this reads them.

pub mod arrays;
pub mod context;
pub mod dump;
pub mod effects;
pub mod interp;
pub mod numeric;
pub mod observation;
pub mod observe;
pub mod platform;
pub mod presence;
pub mod promises;
pub mod protocol;
pub mod query;
pub mod react;
pub mod regex;
pub mod report;
pub mod representation;
pub mod settle;
pub mod taint;
pub mod text;
pub mod tick;
pub mod value;

pub use effects::EffectsDomain;
