//! What the adversary controls in the claims of [`super::claims`]: the proofs it sends. Every field of these types is the adversary's choice, so they bound what the claims
//! quantify over and need review. Elements are bytes, or any type the claim reads as bytes (`E`).

use super::super::{Family, Location, proof::Proof as Verified};
use alloc::vec::Vec;
use commonware_cryptography::Digest;

/// What every proof against a root carries: the size it claims and its digests.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct Proof<D> {
    /// The leaf count the proof claims.
    pub leaves: u64,
    /// The number of inactive peaks the proof claims.
    pub inactive: usize,
    /// The digests of the proof.
    pub digests: Vec<D>,
}

/// A range proof as production's `verify_range_inclusion` takes it: the proof, the location of
/// the first element, and the elements of consecutive locations from there.
#[cfg_attr(
    feature = "arbitrary",
    derive(arbitrary::Arbitrary),
    arbitrary(bound = "F: Family, D: Digest + for<'b> arbitrary::Arbitrary<'b>, E: arbitrary::Arbitrary<'arbitrary>")
)]
pub struct RangeInclusion<F: Family, D: Digest, E> {
    /// The proof.
    pub proof: Verified<F, D>,
    /// The location of the first element.
    pub start: Location<F>,
    /// The elements.
    pub elements: Vec<E>,
}

/// A multi-proof as production's `verify_multi_inclusion` takes it: the proof, and each selected
/// location with its element.
#[cfg_attr(
    feature = "arbitrary",
    derive(arbitrary::Arbitrary),
    arbitrary(bound = "F: Family, D: Digest + for<'b> arbitrary::Arbitrary<'b>, E: arbitrary::Arbitrary<'arbitrary>")
)]
pub struct MultiInclusion<F: Family, D: Digest, E> {
    /// The proof.
    pub proof: Verified<F, D>,
    /// The selected locations, each with its element.
    pub elements: Vec<(Location<F>, E)>,
}
