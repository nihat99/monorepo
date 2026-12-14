//! The honest structure: the nodes a structure whose leaf at each location holds a given element
//! has. Production's `range_root` over every location computes the root and, collecting, every
//! node from all the leaves and no digest. The model only orders them: [`sort_nodes`] sorts the
//! nodes by position. `multi_completeness` in [`super::super::claims`] says that the multi-proof
//! code accepts them, so this definition is part of what the claim means and needs review.

use super::super::super::proof::multi::split;
use alloc::vec::Vec;

/// Appends to `out_positions` and `out_digests` the position and digest of each of `nodes[i..]`,
/// placed before the first position in `out_positions` that is not below it. If the positions are
/// distinct, `out_positions` ascends, and so does a list that the pairs were appended to if it
/// ascended before.
pub(crate) fn sort_nodes<D: Copy>(
    nodes: &[(u64, D)],
    i: usize,
    out_positions: &mut Vec<u64>,
    out_digests: &mut Vec<D>,
) {
    if i >= nodes.len() {
        return;
    }
    let (position, digest) = nodes[i];
    let at = split(out_positions, 0, out_positions.len(), position);
    if at >= out_positions.len() || at >= out_digests.len() {
        out_positions.push(position);
        out_digests.push(digest);
    } else {
        out_positions.insert(at, position);
        out_digests.insert(at, digest);
    }
    sort_nodes(nodes, i + 1, out_positions, out_digests);
}
