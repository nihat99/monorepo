//! Which positions and heights the claims are about.

use super::super::super::Family;
use crate::merkle::Position;

/// Whether `position` can be the last of the `2^(height + 1) - 1` nodes of a perfect tree.
pub(crate) fn splits(position: Position<Family>, height: u32) -> bool {
    height != 0 && height < 63 && *position >= (2u64 << height) - 2
}
