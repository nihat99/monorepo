//! What the adversary controls in the claims of [`super::claims`]: the openings and proofs it
//! sends. Every field of these types is the adversary's choice, so they bound what the claims
//! quantify over and need review. Elements are bytes, or any type the claim reads as bytes (`E`).

use super::super::{Family, Location, proof::Proof as Verified};
use alloc::vec::Vec;
use commonware_cryptography::Digest;

/// An opening of one leaf of a peak: the element claimed at the leaf, and the digests of the other
/// subtrees on its path to the peak, in left-first order.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct PeakOpening<D> {
    /// The element claimed at the leaf.
    pub element: Vec<u8>,
    /// The digests of the siblings on the path.
    pub siblings: Vec<D>,
}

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

/// A single-element proof: the element and the proof of it.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct Opening<D> {
    /// The element.
    pub element: Vec<u8>,
    /// The proof.
    pub proof: Proof<D>,
}

/// A range proof: the elements of consecutive locations from `start`, and the proof of them.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct RangeProof<D, E> {
    /// The location of the first element.
    pub start: u64,
    /// The elements.
    pub elements: Vec<E>,
    /// The proof.
    pub proof: Proof<D>,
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

/// A multi-proof: the elements at the selected locations, the positions of the proof's digests,
/// and the proof.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct MultiProof<D, E> {
    /// The selected locations.
    pub locations: Vec<u64>,
    /// The elements at the selected locations.
    pub elements: Vec<E>,
    /// The positions of the proof's digests.
    pub positions: Vec<u64>,
    /// The proof.
    pub proof: Proof<D>,
}
