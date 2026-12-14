//! The inputs of the claims of [`super`]: one struct per claim, named for it, holding everything
//! the claim quantifies over except the hasher it runs with, and [`Operation`], an operation given
//! by the encodings of its parts. What the adversary sends is in [`attacker`].
//!
//! [`attacker`]: super::super::attacker

use super::super::attacker::{LocatedProof, OperationProof};
use crate::{
    merkle::{Family, Location},
    qmdb::operation::frame::Keyless,
};
use alloc::vec::Vec;
use commonware_cryptography::Digest;

/// A keyless operation, production's [`Keyless`] over the encodings of its parts: an append of a
/// value, or a commit with optional metadata and a floor.
pub type Operation = Keyless<Vec<u8>, Vec<u8>>;

/// The input of [`super::variable_injective`]: two operations.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct VariableInjective {
    /// The first operation.
    pub a: Operation,
    /// The second operation.
    pub b: Operation,
}

/// The input of [`super::fixed_injective`]: the size of fixed values, and two operations.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct FixedInjective {
    /// The size of every encoded value.
    pub value_size: usize,
    /// The first operation.
    pub a: Operation,
    /// The second operation.
    pub b: Operation,
}

/// The input of [`super::value_binding`]: a root, and two proofs of operations at one location.
#[cfg_attr(
    feature = "arbitrary",
    derive(arbitrary::Arbitrary),
    arbitrary(bound = "F: Family, D: Digest + for<'b> arbitrary::Arbitrary<'b>")
)]
pub struct ValueBinding<F: Family, D: Digest> {
    /// The root both proofs are verified against.
    pub root: D,
    /// The location both proofs claim.
    pub location: Location<F>,
    /// The first proof.
    pub a: OperationProof<F, D>,
    /// The second proof.
    pub b: OperationProof<F, D>,
}

/// The input of [`super::commit_binding`]: a root, and two proofs of a last commit.
#[cfg_attr(
    feature = "arbitrary",
    derive(arbitrary::Arbitrary),
    arbitrary(bound = "F: Family, D: Digest + for<'b> arbitrary::Arbitrary<'b>")
)]
pub struct CommitBinding<F: Family, D: Digest> {
    /// The root both proofs are verified against.
    pub root: D,
    /// The first proof.
    pub a: LocatedProof<F, D>,
    /// The second proof.
    pub b: LocatedProof<F, D>,
}
