//! Extracts production's GF(2^16) arithmetic, its transform and rate schedules and the claims
//! about them to Lean.
//!
//! All are compiled unchanged from `cryptography`: `reed_solomon/engine/field.rs`,
//! `engine/fwht.rs`, `engine/transform.rs` and `rate/schedule.rs` are the code under proof, and
//! `reed_solomon/formal.rs` (with `formal/`) states, in Rust, the claims that Lean proves. The modules mirror `cryptography::reed_solomon`, so `formal.rs` reaches
//! the arithmetic as `super::engine::field` in both crates. See the README for what an auditor
//! reads.

#![allow(dead_code)]

extern crate alloc;

mod engine;
mod rate;

#[path = "../../../cryptography/src/reed_solomon/formal.rs"]
mod formal;
