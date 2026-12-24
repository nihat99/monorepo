//! The claims about the MMR. Every function here returns `true` on every input; Lean proves it for each
//! function of this module, and fails if one is missing.

#[path = "claims/inputs.rs"]
pub(crate) mod inputs;
#[path = "claims/terms.rs"]
pub(crate) mod terms;

use super::super::Family;
use crate::merkle::{
    Family as _, Location, Position,
    formal::environment::model::family::{children_split, peaks_split},
};
use terms::splits;

/// **The peaks of production's MMR are nodes.** (Safety and liveness.) For every leaf count
/// `input.leaves` that `mmr::Family` allows, its `location_to_position` and `peaks` return, and the peak
/// at `input.index` is a leaf or has children that `children` finds. The claims about proofs assume it
/// of their family (`AssumedFamily::peaks_split`), so with it they hold for the MMR: a verifier that
/// computed the peaks of a leaf count of the adversary's choice could otherwise panic.
/// Link to production: calls `<Family as Family>::location_to_position`, `<Family as Family>::peaks`, `<mmr::Family as merkle::Family>::MAX_LEAVES`.
/// Depends 28% on formal code (statement 16%, assumptions 12%, plumbing 0%) of 75 lines.
pub(crate) fn peaks_split(input: &inputs::PeaksSplit) -> bool {
    peaks_split!(
        Family,
        Family::peaks,
        splits,
        Location::new(input.leaves),
        input.index
    )
}

/// **The children of a node of production's MMR are nodes.** (Safety and liveness.)
/// `mmr::Family::children` returns for every position `input.position` and height `input.height` of a
/// node that `splits` accepts, and it accepts the children too unless they are leaves. The claims
/// about proofs assume it of their family (`AssumedFamily::children_split`). With `peaks_split`, a
/// verifier that walks down from a peak never leaves the domain of `children`.
/// Link to production: calls `<Family as Family>::children`.
/// Depends 55% on formal code (statement 55%, assumptions 0%, plumbing 0%) of 11 lines.
pub(crate) fn children_split(input: &inputs::ChildrenSplit) -> bool {
    children_split!(Family, splits, Position::new(input.position), input.height)
}
