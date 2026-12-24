//! What the claims quantify over.

/// The input of `peaks_split`.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct PeaksSplit {
    /// A leaf count.
    pub leaves: u64,
    /// The index of a peak at that leaf count.
    pub index: usize,
}

/// The input of `children_split`.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
pub struct ChildrenSplit {
    /// The position of a node.
    pub position: u64,
    /// The height of that node.
    pub height: u32,
}
