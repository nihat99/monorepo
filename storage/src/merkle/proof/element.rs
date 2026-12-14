//! The geometry and hashing that range and multi-proof verification share: [`Nodes`], [`Peak`],
//! the reasons a proof is rejected ([`Error`]), and the bagging of the peak list
//! ([`fold_peaks`]). Like `range.rs` and `multi.rs`, the file depends on nothing else in the
//! crate, so that `verification/merkle` can extract it to Lean with Aeneas. It uses plain
//! integers, explicit matches instead of `?`, and no iterator adapters, which Aeneas translates
//! without hand-written models.

// Explicit matches keep the code in the subset Aeneas translates.
#![allow(clippy::question_mark)]

use alloc::vec::Vec;

/// Geometry and hashing of the nodes of one Merkle family.
pub(crate) trait Nodes {
    /// Digest of a node.
    type Digest: Copy;

    /// Positions of the two children of the node at `position`, whose subtree has `2^height`
    /// leaves.
    fn children(&self, position: u64, height: u32) -> (u64, u64);

    /// Digest of the leaf at `position` holding `element`.
    fn leaf_digest(&self, position: u64, element: &[u8]) -> Self::Digest;

    /// Digest of the node at `position` whose children have digests `left` and `right`.
    fn node_digest(&self, position: u64, left: &Self::Digest, right: &Self::Digest)
    -> Self::Digest;

    /// Folds `peak` into the accumulator `acc`.
    fn fold(&self, acc: &Self::Digest, peak: &Self::Digest) -> Self::Digest;

    /// The root of a structure with `leaves` leaves and `inactive` committed inactive peaks,
    /// whose peaks fold to `folded`.
    fn commit(&self, leaves: u64, inactive: usize, folded: &Self::Digest) -> Self::Digest;

    /// Whether the peaks after the folded prefix are bagged from the newest to the oldest.
    fn backward(&self) -> bool;

    /// The peaks of a structure with `leaves` leaves, oldest first, or `None` if there is no such
    /// structure.
    fn peaks(&self, leaves: u64) -> Option<Vec<Peak>>;
}

/// A peak of a structure: the subtree at `position` with `2^height` leaves, the first at location
/// `start`.
pub(crate) struct Peak {
    /// Position of the peak.
    pub(crate) position: u64,
    /// Height of the peak.
    pub(crate) height: u32,
    /// Location of the peak's first leaf.
    pub(crate) start: u64,
}

/// Why a single-element opening of a peak was rejected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Error {
    /// The location is not one of the peak's leaves.
    Outside,
    /// The opening has fewer sibling digests than the path needs.
    MissingDigests,
    /// The opening has more sibling digests than the path needs.
    ExtraDigests,
    /// The structure has no layout for the proof.
    InvalidSize,
    /// The peak list is too short to fold.
    InvalidProof,
    /// A range proof has fewer elements than its range.
    MissingElements,
}

/// Folds `peaks[i..end]` into `acc`, oldest first, or `None` if `peaks` ends before `end`.
pub(crate) fn fold_from<N: Nodes>(
    nodes: &N,
    acc: N::Digest,
    peaks: &[N::Digest],
    i: usize,
    end: usize,
) -> Option<N::Digest> {
    if i >= end {
        return Some(acc);
    }
    if i >= peaks.len() {
        return None;
    }
    let acc = nodes.fold(&acc, &peaks[i]);
    fold_from(nodes, acc, peaks, i + 1, end)
}

/// Bags `peaks[i..]`, which is not empty, from the newest to the oldest.
pub(crate) fn bag_back<N: Nodes>(nodes: &N, peaks: &[N::Digest], i: usize) -> N::Digest {
    if i + 1 >= peaks.len() {
        return peaks[i];
    }
    let rest = bag_back(nodes, peaks, i + 1);
    nodes.fold(&peaks[i], &rest)
}

/// Folds the peak list into one digest as `Hasher::root_with_folded_peaks` does: the first
/// `to_fold` entries oldest first, then the rest oldest first or, if `nodes.backward()`, bagged
/// from the newest to the oldest and folded in. Returns `None` if there are fewer than
/// `to_fold` entries or none.
pub(crate) fn fold_peaks<N: Nodes>(
    nodes: &N,
    to_fold: usize,
    peaks: &[N::Digest],
) -> Option<N::Digest> {
    if peaks.is_empty() {
        return None;
    }
    let prefix = if to_fold == 0 { 1 } else { to_fold };
    if prefix > peaks.len() {
        return None;
    }
    if !nodes.backward() {
        return fold_from(nodes, peaks[0], peaks, 1, peaks.len());
    }
    let acc = match fold_from(nodes, peaks[0], peaks, 1, prefix) {
        Some(acc) => acc,
        None => return None,
    };
    if prefix >= peaks.len() {
        return Some(acc);
    }
    let bag = bag_back(nodes, peaks, prefix);
    Some(nodes.fold(&acc, &bag))
}

