//! Which positions and heights the claims are about.

use super::super::super::Family;
use crate::merkle::{Family as _, Position};

/// Whether `position` follows the leaf that is appended `2^(height - 1) - 1` leaves after the last one
/// of `2^height` leaves that start at a multiple of `2^height`.
pub(crate) fn splits(position: Position<Family>, height: u32) -> bool {
    if height == 0 || height > 62 || *position == 0 || *position > 1 << 63 {
        return false;
    }
    match Family::position_to_location(Position::new(*position - 1)) {
        Some(birth) => {
            let birth = *birth + 2;
            let delay = 3u64 << (height - 1);
            birth >= delay && (birth - delay) % (1u64 << height) == 0
        }
        None => false,
    }
}
