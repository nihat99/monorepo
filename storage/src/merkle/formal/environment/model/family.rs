//! What the claims assume of a Merkle family: the two assumptions of [`AssumedFamily`].
//!
//! The functions of a [`Family`] panic outside their domain, such as `children` on a leaf, so that they
//! return on every input would be a false assumption. The assumptions say on which inputs they return.
//! The claims of `mmr::formal` and `mmb::formal` say that production's MMR and MMB meet them. Aeneas can not
//! translate the implementations of `Family`, whose `nodes_to_pin` returns a type that mentions itself, so
//! these claims call production's functions one by one: the macros state each assumption once for all.

use crate::merkle::{Family, Location, Position};

/// For every valid leaf count, `location_to_position` gives a size at which `peaks` yields its peaks
/// without a panic, and the one at `index` is a leaf or splits.
macro_rules! peaks_split {
    ($family:ty, $peaks:expr, $splits:expr, $leaves:expr, $index:expr) => {{
        let leaves: $crate::merkle::Location<$family> = $leaves;
        if *leaves > *<$family as $crate::merkle::Family>::MAX_LEAVES {
            return true;
        }
        let size = <$family as $crate::merkle::Family>::location_to_position(leaves);
        match $crate::merkle::formal::environment::model::family::nth($peaks(size), $index) {
            Some((position, height)) => height == 0 || $splits(position, height),
            None => true,
        }
    }};
}

/// `children` returns on a node that splits, and gives it two leaves or two nodes that split.
macro_rules! children_split {
    ($family:ty, $splits:expr, $position:expr, $height:expr) => {{
        let position: $crate::merkle::Position<$family> = $position;
        let height: u32 = $height;
        if height == 0 || !$splits(position, height) {
            return true;
        }
        let (left, right) = <$family as $crate::merkle::Family>::children(position, height);
        height == 1 || ($splits(left, height - 1) && $splits(right, height - 1))
    }};
}
pub(crate) use children_split;
pub(crate) use peaks_split;

/// A [`Family`] with the domain of its functions. The claims assume of an implementation only that
/// its provided methods return `true` on every input, and that its constants have a value.
pub trait AssumedFamily: Family {
    /// Whether the node at `position` with `height` has children that [`Family::children`] finds.
    fn splits(position: Position<Self>, height: u32) -> bool;

    /// The assumption about the leaf counts and peaks.
    fn peaks_split(leaves: Location<Self>, index: usize) -> bool {
        peaks_split!(Self, Self::peaks, Self::splits, leaves, index)
    }

    /// The assumption about the children.
    fn children_split(position: Position<Self>, height: u32) -> bool {
        children_split!(Self, Self::splits, position, height)
    }
}

/// The item of `items` at `index`.
pub(crate) fn nth<I: Iterator>(mut items: I, mut index: usize) -> Option<I::Item> {
    while index > 0 {
        if items.next().is_none() {
            return None;
        }
        index -= 1;
    }
    items.next()
}
