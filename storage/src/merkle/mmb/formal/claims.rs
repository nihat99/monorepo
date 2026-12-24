//! The claims about the MMB. Every function here returns `true` on every input; Lean proves it for each
//! function of this module, and fails if one is missing.

#[path = "claims/inputs.rs"]
pub(crate) mod inputs;
#[path = "claims/terms.rs"]
pub(crate) mod terms;

use super::{super::Family, environment::harness::peaks};
use crate::merkle::{
    Location, Position,
    formal::environment::model::family::{children_split, peaks_split},
};
use terms::splits;

/// **The peaks of production's MMB are nodes.** (Safety and liveness.) What the claim `peaks_split` of
/// the MMR says holds for `mmb::Family`. The peaks are those of `harness::peaks`, which repeats the line
/// of `mmb::Family::peaks` that converts the size.
/// Link to production: calls `<Family as Family>::location_to_position`, `<Family as Family>::position_to_location`, `<mmb::Family as merkle::Family>::MAX_LEAVES`, `<mmb::Family as merkle::Family>::MAX_NODES`.
/// Depends 29% on formal code (statement 17%, assumptions 7%, plumbing 5%) of 132 lines.
pub(crate) fn peaks_split(input: &inputs::PeaksSplit) -> bool {
    peaks_split!(
        Family,
        peaks,
        splits,
        Location::new(input.leaves),
        input.index
    )
}

/// **The children of a node of production's MMB are nodes.** (Safety and liveness.) What the claim
/// `children_split` of the MMR says holds for `mmb::Family`.
/// Link to production: calls `<Family as Family>::children`, `<Family as Family>::position_to_location`.
/// Depends 16% on formal code (statement 16%, assumptions 0%, plumbing 0%) of 98 lines.
pub(crate) fn children_split(input: &inputs::ChildrenSplit) -> bool {
    children_split!(Family, splits, Position::new(input.position), input.height)
}
