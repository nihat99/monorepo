//! What the Reed-Solomon codec guarantees, stated in Rust and proved in Lean: the public
//! `engine::tables::mul` is the field product, the `Scalar` engine's chunk primitives work element
//! by element, and the encoding and decoding schedules of both rates are MDS on one element per
//! shard.
//!
//! `verification/reed_solomon` compiles `engine/field.rs`, `engine/fwht.rs`,
//! `engine/transform.rs`, `rate/schedule.rs` and this module unchanged, extracts them to Lean
//! with Aeneas and proves that every function of [`claims`] returns `true` on every input.
//!
//! The module is split by how much review each part needs:
//!
//! - [`claims`]: the claims, and in [`claims::inputs`] what each quantifies over. An auditor
//!   reads all of it.
//! - [`environment`]: what the claims run on. In [`environment::model::reference`] the textbook
//!   definitions the claims compare production with, which an auditor reads all of, and in
//!   [`environment::model::elements`] and [`environment::model::rate`] the shards of one field
//!   element each on which the claims run production's schedules. In [`environment::harness`]
//!   plumbing that copies and places elements for the claims, which adds no assumption.
//! - `fuzz`: the claims under a fuzzer, with inputs built from production's values.
//! - `tests`: the claims and the model run on production's functions.

#![allow(
    clippy::missing_const_for_fn,
    reason = "Claims and their harness run on arbitrary inputs, not at compile time."
)]
// cargo lawful compiles this module with cfg(lawful) for its claims alone, without the tests
// and the fuzzer that call the rest.
#![cfg_attr(lawful, allow(dead_code))]

#[path = "formal/claims.rs"]
pub(crate) mod claims;
#[path = "formal/environment.rs"]
pub(crate) mod environment;
#[cfg(any(test, feature = "fuzz"))]
#[path = "formal/fuzz.rs"]
pub(crate) mod fuzz;
#[cfg(all(test, feature = "std"))]
#[path = "formal/tests.rs"]
mod tests;
