//! What the claims call of production's public Merkle API: [`Proof`] and its `verify_*`
//! functions, the types and traits their signatures name, [`multi_proof_positions`], and
//! [`FamilyNodes`], which gives the reconstructions of `proof/range.rs` and `proof/multi.rs`
//! their geometry and hash.
//!
//! In `commonware-storage` these are production's items. Aeneas cannot extract `proof.rs`, so
//! `verification/merkle` compiles with `--cfg formal_stock` and mounts [`trusted`]'s file as
//! `crate::merkle` instead: the same paths then name a trusted copy of these items, and the claims
//! and the Lean names of what they call are the same in both crates. `fuzz` runs the copy and
//! production on the same inputs and asserts that they agree.

#[cfg(not(formal_stock))]
#[path = "surface/trusted.rs"]
pub(crate) mod trusted;

#[cfg(not(formal_stock))]
pub(crate) use commonware_cryptography::Digest;
#[cfg(formal_stock)]
pub(crate) use crate::merkle::Digest;
pub(crate) use crate::merkle::{
    Family, Location, Position,
    hasher::Hasher,
    proof::{FamilyNodes, Proof, multi_proof_positions},
};
