//! A trusted copy of what the claims call of production's Merkle API, for the extraction to Lean,
//! which cannot translate `proof.rs`: `Proof::verify_element_inclusion`,
//! `verify_range_inclusion` and `verify_multi_inclusion`, the types and traits their signatures
//! name, `multi_proof_positions` and `FamilyNodes`.
//!
//! `verification/merkle` compiles with `--cfg formal_stock` and mounts this file as
//! `crate::merkle`, so every item has production's path and name. Under that cfg the file also
//! mounts production's `formal.rs` and `proof/{element,range,multi}.rs`, so the reconstructions
//! the copy calls are production's own. Only the wrappers here are trusted: they make the checks
//! production's make, in the same order, and pass the same arguments to `range_root` and
//! `multi_root`. They differ from production in types only:
//!
//! - elements are a slice, not an iterator, so there is no length to disagree with;
//! - `Family::peaks` returns a vector, and `Hasher::root` takes a slice and returns `None`
//!   where production returns an error;
//! - `multi_proof_positions` is a function of the family (`Family::multi_proof_positions`),
//!   which the claims quantify over, instead of a copy of production's;
//! - `verify_multi_inclusion` clones the selected elements where production borrows them.
//!
//! `formal::fuzz` runs this copy and production on the same inputs and asserts the same verdicts.

// Explicit matches and loops keep the code in the subset Aeneas translates; in
// `commonware-storage` only the fuzzer runs the copy.
#![allow(
    clippy::option_if_let_else,
    clippy::len_zero,
    clippy::manual_map,
    clippy::manual_ok_err,
    dead_code
)]

use alloc::vec::Vec;

// rustfmt ignores the cfg: skipping keeps it from mounting this file again through \`formal\`.
#[cfg(formal_stock)]
#[rustfmt::skip]
#[path = "../../formal.rs"]
pub(crate) mod formal;

pub(crate) use location::Location;
pub(crate) use position::Position;

/// Production's `Bagging`: how the peaks fold into the root.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Bagging {
    /// Peaks are bagged forward from oldest to newest.
    ForwardFold,
    /// Peaks are bagged backward from newest to oldest.
    BackwardFold,
}

/// What production's `commonware_cryptography::Digest` gives the verifiers: a digest is a value.
pub(crate) trait Digest: Copy {}

impl<T: Copy> Digest for T {}

/// The error of [`proof::multi_proof_positions`].
pub(crate) struct Error;

/// Production's `Family`, with the functions the verifiers call.
pub(crate) trait Family: Copy {
    /// The maximum valid leaf count.
    const MAX_LEAVES: Location<Self>;

    /// The size of a structure with `loc` leaves.
    fn location_to_position(loc: Location<Self>) -> Position<Self>;

    /// The peaks of a structure of `size` nodes as `(position, height)` pairs, oldest first.
    fn peaks(size: Position<Self>) -> Vec<(Position<Self>, u32)>;

    /// The positions of the two children of the node at `pos`, of height `height`.
    fn children(pos: Position<Self>, height: u32) -> (Position<Self>, Position<Self>);

    /// Production's `proof::multi_proof_positions` for this family: the positions a multi-proof
    /// of `locations` reads from a structure of `leaves` leaves, or `None` if it rejects them.
    fn multi_proof_positions(
        leaves: Location<Self>,
        locations: &[Location<Self>],
    ) -> Option<Vec<Position<Self>>>;
}

/// Production's `Location`.
pub(crate) mod location {
    use super::Family;
    use core::marker::PhantomData;

    /// A leaf index or leaf count.
    pub(crate) struct Location<F: Family>(u64, PhantomData<F>);

    impl<F: Family> Clone for Location<F> {
        fn clone(&self) -> Self {
            *self
        }
    }

    impl<F: Family> Copy for Location<F> {}

    impl<F: Family> Location<F> {
        /// The location `loc`.
        pub(crate) const fn new(loc: u64) -> Self {
            Self(loc, PhantomData)
        }

        /// The underlying value.
        pub(crate) const fn as_u64(self) -> u64 {
            self.0
        }

        /// Whether this is a valid leaf count.
        pub(crate) const fn is_valid(self) -> bool {
            self.0 <= F::MAX_LEAVES.as_u64()
        }

        /// Whether this is a valid leaf index.
        pub(crate) const fn is_valid_index(self) -> bool {
            self.0 < F::MAX_LEAVES.as_u64()
        }

        /// `self + rhs`, or `None` on overflow or past the maximum leaf count.
        pub(crate) const fn checked_add(self, rhs: u64) -> Option<Self> {
            match self.0.checked_add(rhs) {
                Some(value) => {
                    if value <= F::MAX_LEAVES.as_u64() {
                        Some(Self::new(value))
                    } else {
                        None
                    }
                }
                None => None,
            }
        }
    }
}

/// Production's `Position`.
pub(crate) mod position {
    use super::Family;
    use core::marker::PhantomData;

    /// A node index or node count.
    pub(crate) struct Position<F: Family>(u64, PhantomData<F>);

    impl<F: Family> Clone for Position<F> {
        fn clone(&self) -> Self {
            *self
        }
    }

    impl<F: Family> Copy for Position<F> {}

    impl<F: Family> Position<F> {
        /// The position `pos`.
        pub(crate) const fn new(pos: u64) -> Self {
            Self(pos, PhantomData)
        }

        /// The underlying value.
        pub(crate) const fn as_u64(self) -> u64 {
            self.0
        }
    }
}

/// Production's `Hasher`.
pub(crate) mod hasher {
    use super::{Bagging, Digest, Family, Location, Position};

    /// The digests of a Merkle structure, with the functions the verifiers call.
    pub(crate) trait Hasher<F: Family> {
        /// The digest.
        type Digest: Digest;

        /// How the peaks fold into the root.
        fn root_bagging(&self) -> Bagging;

        /// The digest of the node at `pos` whose children have digests `left` and `right`.
        fn node_digest(
            &self,
            pos: Position<F>,
            left: &Self::Digest,
            right: &Self::Digest,
        ) -> Self::Digest;

        /// The digest of the leaf at `pos` holding `element`.
        fn leaf_digest(&self, pos: Position<F>, element: &[u8]) -> Self::Digest;

        /// Folds `peak` into the accumulator `acc`.
        fn fold(&self, acc: &Self::Digest, peak: &Self::Digest) -> Self::Digest;

        /// The root of a structure of `leaves` leaves with `inactive_peaks` inactive peaks whose
        /// peaks have the digests `peak_digests`, or `None` if there are fewer peaks than that.
        fn root(
            &self,
            leaves: Location<F>,
            inactive_peaks: usize,
            peak_digests: &[Self::Digest],
        ) -> Option<Self::Digest>;

        /// The root of a structure of `leaves` leaves, `committed_inactive_peaks` of whose peaks
        /// are inactive, whose peaks fold to `folded_peaks`.
        fn root_from_folded_peaks(
            &self,
            leaves: Location<F>,
            committed_inactive_peaks: usize,
            folded_peaks: &Self::Digest,
        ) -> Self::Digest;
    }
}

/// Production's `proof.rs`: the verifiers, and the nodes they reconstruct with.
#[cfg_attr(formal_stock, path = "../../proof")]
pub(crate) mod proof {
    #[cfg(formal_stock)]
    #[rustfmt::skip]
    #[path = "element.rs"]
    pub(crate) mod element;
    #[cfg(formal_stock)]
    #[rustfmt::skip]
    #[path = "multi.rs"]
    pub(crate) mod multi;
    #[cfg(formal_stock)]
    #[rustfmt::skip]
    #[path = "range.rs"]
    pub(crate) mod range;

    use super::{Bagging, Digest, Error, Family, Location, Position, hasher::Hasher};
    use crate::merkle::proof::element::{Nodes, Peak};
    use alloc::vec::Vec;
    use core::marker::PhantomData;

    /// A proof of inclusion against a root.
    pub(crate) struct Proof<F: Family, D: Digest> {
        /// The number of leaves of the structure.
        pub(crate) leaves: Location<F>,
        /// The number of inactive peaks of the structure.
        pub(crate) inactive_peaks: usize,
        /// The digests of the proof.
        pub(crate) digests: Vec<D>,
    }

    impl<F: Family, D: Digest> Proof<F, D> {
        /// Whether this proof proves that `element` is at `loc` under `root`.
        pub(crate) fn verify_element_inclusion<H>(
            &self,
            hasher: &H,
            loc: Location<F>,
            element: &[u8],
            root: &D,
        ) -> bool
        where
            H: Hasher<F, Digest = D>,
            D: PartialEq + AsRef<[u8]>,
        {
            self.verify_range_inclusion(hasher, loc, &[Element(element)], root)
        }

        /// Whether this proof proves that `elements` are at the locations from `start_loc` on
        /// under `root`.
        pub(crate) fn verify_range_inclusion<H, E>(
            &self,
            hasher: &H,
            start_loc: Location<F>,
            elements: &[E],
            root: &D,
        ) -> bool
        where
            H: Hasher<F, Digest = D>,
            D: PartialEq + AsRef<[u8]>,
            E: AsRef<[u8]>,
        {
            match self.reconstruct_root(hasher, start_loc, elements) {
                Some(reconstructed_root) => *root == reconstructed_root,
                None => false,
            }
        }

        /// Whether this proof is a multi-proof of `elements`, each at its location, under `root`.
        pub(crate) fn verify_multi_inclusion<H, E>(
            &self,
            hasher: &H,
            elements: &[(Location<F>, E)],
            root: &D,
        ) -> bool
        where
            H: Hasher<F, Digest = D>,
            D: PartialEq + AsRef<[u8]>,
            E: AsRef<[u8]> + Clone,
        {
            if elements.len() == 0 {
                return self.digests.len() == 0
                    && self.leaves.as_u64() == 0
                    && self.inactive_peaks == 0
                    && *root
                        == hasher
                            .root(Location::new(0), 0, &[])
                            .expect("zero inactive peaks is always valid");
            }
            let locations = locations_of(elements, 0, Vec::new());
            let positions = match multi_proof_positions(self.leaves, &locations) {
                Ok(positions) => positions,
                Err(_) => return false,
            };
            if positions.len() != self.digests.len() {
                return false;
            }
            let locations = location_values(&locations, 0, Vec::new());
            let positions = position_values(&positions, 0, Vec::new());
            let selected = elements_of(elements, 0, Vec::new());
            let inputs = crate::merkle::proof::multi::Multi {
                locations: &locations,
                elements: &selected,
                positions: &positions,
                digests: &self.digests,
            };
            match crate::merkle::proof::multi::multi_root(
                &FamilyNodes::new(hasher),
                self.leaves.as_u64(),
                self.inactive_peaks,
                &inputs,
            ) {
                Some(reconstructed) => reconstructed == *root,
                None => false,
            }
        }

        /// The root this range proof of `elements` from `start_loc` gives, or `None` if it is
        /// invalid: production's `reconstruct_root_inner` without collection.
        fn reconstruct_root<H, E>(
            &self,
            hasher: &H,
            start_loc: Location<F>,
            elements: &[E],
        ) -> Option<D>
        where
            H: Hasher<F, Digest = D>,
            D: AsRef<[u8]>,
            E: AsRef<[u8]>,
        {
            let elements_len = elements.len();
            if elements_len == 0 {
                if start_loc.as_u64() == 0 {
                    if self.inactive_peaks != 0 {
                        return None;
                    }
                    if self.leaves.as_u64() != 0 {
                        return None;
                    }
                    return if self.digests.len() == 0 {
                        Some(
                            hasher
                                .root(self.leaves, 0, &[])
                                .expect("zero inactive peaks is always valid"),
                        )
                    } else {
                        None
                    };
                }
                return None;
            }
            if !start_loc.is_valid_index() {
                return None;
            }
            let end_loc = match start_loc.checked_add(elements_len as u64) {
                Some(end_loc) => end_loc,
                None => return None,
            };
            if end_loc.as_u64() > self.leaves.as_u64() {
                return None;
            }
            let mut nodes = Vec::new();
            match crate::merkle::proof::range::range_root(
                &FamilyNodes::<F, H>::new(hasher),
                self.leaves.as_u64(),
                self.inactive_peaks,
                start_loc.as_u64(),
                elements_len as u64,
                elements,
                &self.digests,
                false,
                &mut nodes,
            ) {
                Ok(root) => Some(root),
                Err(_) => None,
            }
        }
    }

    /// One element of a single-element proof, read as bytes.
    struct Element<'a>(&'a [u8]);

    impl AsRef<[u8]> for Element<'_> {
        fn as_ref(&self) -> &[u8] {
            self.0
        }
    }

    /// `list` followed by the locations of `elements[i..]`.
    fn locations_of<F: Family, E>(
        elements: &[(Location<F>, E)],
        i: usize,
        mut list: Vec<Location<F>>,
    ) -> Vec<Location<F>> {
        if i >= elements.len() {
            return list;
        }
        list.push(elements[i].0);
        locations_of(elements, i + 1, list)
    }

    /// `list` followed by the values of `locations[i..]`.
    fn location_values<F: Family>(
        locations: &[Location<F>],
        i: usize,
        mut list: Vec<u64>,
    ) -> Vec<u64> {
        if i >= locations.len() {
            return list;
        }
        list.push(locations[i].as_u64());
        location_values(locations, i + 1, list)
    }

    /// `list` followed by the values of `positions[i..]`.
    fn position_values<F: Family>(
        positions: &[Position<F>],
        i: usize,
        mut list: Vec<u64>,
    ) -> Vec<u64> {
        if i >= positions.len() {
            return list;
        }
        list.push(positions[i].as_u64());
        position_values(positions, i + 1, list)
    }

    /// `list` followed by copies of the elements of `elements[i..]`.
    fn elements_of<F: Family, E: Clone>(
        elements: &[(Location<F>, E)],
        i: usize,
        mut list: Vec<E>,
    ) -> Vec<E> {
        if i >= elements.len() {
            return list;
        }
        list.push(elements[i].1.clone());
        elements_of(elements, i + 1, list)
    }

    /// The positions a multi-proof of `locations` reads from a structure of `leaves` leaves.
    pub(crate) fn multi_proof_positions<F: Family>(
        leaves: Location<F>,
        locations: &[Location<F>],
    ) -> Result<Vec<Position<F>>, Error> {
        match F::multi_proof_positions(leaves, locations) {
            Some(positions) => Ok(positions),
            None => Err(Error),
        }
    }

    /// The nodes of family `F`, hashed by `H`, for the reconstructions in `range.rs` and
    /// `multi.rs`.
    pub(crate) struct FamilyNodes<'a, F: Family, H: Hasher<F>> {
        hasher: &'a H,
        family: PhantomData<F>,
    }

    impl<'a, F: Family, H: Hasher<F>> FamilyNodes<'a, F, H> {
        /// The nodes `hasher` hashes.
        pub(crate) const fn new(hasher: &'a H) -> Self {
            Self {
                hasher,
                family: PhantomData,
            }
        }
    }

    impl<F: Family, H: Hasher<F>> Nodes for FamilyNodes<'_, F, H> {
        type Digest = H::Digest;

        fn children(&self, position: u64, height: u32) -> (u64, u64) {
            let (left, right) = F::children(Position::new(position), height);
            (left.as_u64(), right.as_u64())
        }

        fn leaf_digest(&self, position: u64, element: &[u8]) -> H::Digest {
            self.hasher.leaf_digest(Position::new(position), element)
        }

        fn node_digest(&self, position: u64, left: &H::Digest, right: &H::Digest) -> H::Digest {
            self.hasher
                .node_digest(Position::new(position), left, right)
        }

        fn fold(&self, acc: &H::Digest, peak: &H::Digest) -> H::Digest {
            self.hasher.fold(acc, peak)
        }

        fn commit(&self, leaves: u64, inactive: usize, folded: &H::Digest) -> H::Digest {
            self.hasher
                .root_from_folded_peaks(Location::new(leaves), inactive, folded)
        }

        fn backward(&self) -> bool {
            self.hasher.root_bagging() == Bagging::BackwardFold
        }

        fn peaks(&self, leaves: u64) -> Option<Vec<Peak>> {
            // Production's `Position::try_from(Location)`.
            let leaves = Location::<F>::new(leaves);
            if !leaves.is_valid() {
                return None;
            }
            let all = F::peaks(F::location_to_position(leaves));
            list_peaks(&all, 0, 0, Vec::new())
        }
    }

    /// `list` followed by the peaks `all[i..]`, the first starting at location `start`, or
    /// `None` if one has `2^64` leaves or more or ends past `u64::MAX`: the loop of production's
    /// `FamilyNodes::peaks`.
    fn list_peaks<F: Family>(
        all: &[(Position<F>, u32)],
        i: usize,
        start: u64,
        mut list: Vec<Peak>,
    ) -> Option<Vec<Peak>> {
        if i >= all.len() {
            return Some(list);
        }
        let (position, height) = all[i];
        if height >= u64::BITS {
            return None;
        }
        list.push(Peak {
            position: position.as_u64(),
            height,
            start,
        });
        match start.checked_add(1u64 << height) {
            Some(next) => list_peaks(all, i + 1, next, list),
            None => None,
        }
    }
}
