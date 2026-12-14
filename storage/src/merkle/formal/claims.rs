//! The claims about Merkle verification. Every function here returns `true` on every input, for
//! every implementation of its traits whose functions return; Lean proves it for each function of
//! this module, and fails if one is missing. Each claim takes its environment (a [`Hasher`], or
//! the [`Nodes`] of the reconstruction it checks) and one input of [`inputs`], which holds
//! everything else it quantifies over.

#[path = "claims/inputs.rs"]
pub(crate) mod inputs;
#[path = "claims/terms.rs"]
pub(crate) mod terms;

use super::{
    super::{
        Family, Location,
        hasher::Hasher,
        proof::{
            FamilyNodes,
            element::{Error, Nodes},
            multi::{Multi, multi_root},
            range::range_root,
        },
    },
    environment::{
        extract::{extract_multi, extract_range},
        model::sort_nodes,
    },
};
use crate::formal_hash::{bytes_eq, same};
use alloc::vec::Vec;
use terms::{descends, is_collision, merkle_preconditions, selects};

/// **Production's range verifier binds every location it opens, or collides.** (Safety.) Two range
/// proofs `input.a` and `input.b` whose ranges both hold `input.location`, that give different
/// elements there and that production's public `Proof::verify_range_inclusion` accepts against
/// the same `input.root` with the hasher `hasher` yield a collision in the hash, unless `D`'s
/// `==` accepts as `input.root` two reconstructed roots whose bytes differ. Both proofs are the
/// adversary's, including the ranges, the leaf counts, the inactive peaks and the root. A
/// single-element proof is a range proof of one element (`verify_element_inclusion` verifies it
/// as one), so this binds every element a client checks against a root it trusts. It rules out a
/// server that proves a range disagreeing with another proof under the same root. The ranges may
/// start and end anywhere, so the location may sit in different peaks of different layouts, and
/// a `range_root` that did not tie each element to its position would break it; so would a
/// verifier that skipped `range_root`, passed it other arguments than the leaf count, inactive
/// peaks, start and elements the caller gave, or ignored its error.
/// Depends 53% on trusted code (statement 11%, assumptions 0%, plumbing 42%) of 1297 lines.
pub(crate) fn verify_range_binding<F: Family, H: Hasher<F>, E: AsRef<[u8]>>(
    hasher: &H,
    input: &inputs::VerifyRangeBinding<F, H::Digest, E>,
) -> bool {
    let root = &input.root;
    let location = input.location;
    let pa = &input.a.proof;
    let sa: Location<F> = input.a.start;
    let ea: &[E] = &input.a.elements;
    let pb = &input.b.proof;
    let sb: Location<F> = input.b.start;
    let eb: &[E] = &input.b.elements;
    let (i, j) = match merkle_preconditions(input) {
        Some(indices) => indices,
        None => return true,
    };
    let (a, b) = (ea[i].as_ref(), eb[j].as_ref());
    if !pa.verify_range_inclusion(hasher, sa, ea, root)
        || !pb.verify_range_inclusion(hasher, sb, eb, root)
    {
        return true;
    }
    let nodes = FamilyNodes::new(hasher);
    let (na, ia, da): (u64, usize, &[H::Digest]) =
        (pa.leaves.as_u64(), pa.inactive_peaks, &pa.digests);
    let (nb, ib, db): (u64, usize, &[H::Digest]) =
        (pb.leaves.as_u64(), pb.inactive_peaks, &pb.digests);
    let mut unused = Vec::new();
    match (
        range_root(
            &nodes,
            na,
            ia,
            sa.as_u64(),
            ea.len() as u64,
            ea,
            da,
            false,
            &mut unused,
        ),
        range_root(
            &nodes,
            nb,
            ib,
            sb.as_u64(),
            eb.len() as u64,
            eb,
            db,
            false,
            &mut unused,
        ),
    ) {
        (Ok(ra), Ok(rb)) => {
            // Both equal `root` under `D`'s `==`, which need not be byte equality.
            if !same(&ra, &rb) {
                return true;
            }
            match extract_range(
                &nodes,
                location,
                a,
                b,
                na,
                ia,
                sa.as_u64(),
                ea,
                da,
                nb,
                ib,
                sb.as_u64(),
                eb,
                db,
            ) {
                None => false,
                Some(collision) => is_collision(&nodes, a, b, collision),
            }
        }
        _ => false,
    }
}

/// **Production's multi-proof verifier binds every location it selects, or collides.** (Safety.)
/// Two multi-proofs `input.a` and `input.b` that both select `input.location`, at the index
/// `input.index_a` of the elements of `input.a` and `input.index_b` of those of `input.b`, that
/// give different elements there and that production's public `Proof::verify_multi_inclusion`
/// accepts against the same `input.root` with the hasher `hasher` yield a collision in the hash,
/// unless `D`'s `==` accepts as `input.root` two reconstructed roots whose bytes differ. The
/// elements are compared as `E`'s `as_ref` reads them, which is what the verifier reads. Both
/// proofs are the adversary's, including the selected locations, the leaf counts, the inactive
/// peaks and the root, and so are the indices; the positions of the digests are those that
/// production's `multi_proof_positions` gives. The claim speaks of every family that keeps
/// `Family`'s promise of at most `MAX_PINNED_NODES` peaks at the leaf counts of the proofs, as
/// `FamilyNodes::peaks` checks; at other leaf counts `multi_proof_positions` may panic on a
/// family that breaks it.
/// It rules out a server that proves another element at a location through
/// `verify_multi_inclusion`. A `multi_root` that did not tie each element to its location would
/// break it, and so would a verifier that skipped `multi_root` or passed it other elements, leaf
/// count or inactive peaks than the caller gave.
/// Depends 48% on trusted code (statement 9%, assumptions 0%, plumbing 39%) of 1205 lines.
pub(crate) fn verify_multi_binding<F: Family, H: Hasher<F>, E: AsRef<[u8]>>(
    hasher: &H,
    input: &inputs::VerifyMultiBinding<F, H::Digest, E>,
) -> bool {
    let root = &input.root;
    let location = input.location;
    let pa = &input.a.proof;
    let ea: &[(Location<F>, E)] = &input.a.elements;
    let ka = input.index_a;
    let pb = &input.b.proof;
    let eb: &[(Location<F>, E)] = &input.b.elements;
    let kb = input.index_b;
    // Slices of `usize::MAX` entries cannot exist, and a multi-proof of `n` elements can read up
    // to `63 * n + 64` positions, which do not fit in memory for `n >= usize::MAX / 64`.
    if pa.digests.len() == usize::MAX
        || pb.digests.len() == usize::MAX
        || ea.len() >= usize::MAX / 64
        || eb.len() >= usize::MAX / 64
    {
        return true;
    }
    if ka >= ea.len() || kb >= eb.len() {
        return true;
    }
    if ea[ka].0.as_u64() != location || eb[kb].0.as_u64() != location {
        return true;
    }
    let nodes = FamilyNodes::new(hasher);
    // The family keeps its promise at both leaf counts, or one is not a valid leaf count.
    if nodes.peaks(pa.leaves.as_u64()).is_none() || nodes.peaks(pb.leaves.as_u64()).is_none() {
        return true;
    }
    if !pa.verify_multi_inclusion(hasher, ea, root) || !pb.verify_multi_inclusion(hasher, eb, root)
    {
        return true;
    }
    let (la, xa, qa) = match pa.multi_inputs(ea) {
        Some(inputs) => inputs,
        None => return false,
    };
    let (lb, xb, qb) = match pb.multi_inputs(eb) {
        Some(inputs) => inputs,
        None => return false,
    };
    let a = xa[ka];
    let b = xb[kb];
    if bytes_eq(a, b) {
        return true;
    }
    let (na, ia) = (pa.leaves.as_u64(), pa.inactive_peaks);
    let (nb, ib) = (pb.leaves.as_u64(), pb.inactive_peaks);
    let inputs_a = Multi {
        locations: &la,
        elements: &xa,
        positions: &qa,
        digests: &pa.digests,
    };
    let inputs_b = Multi {
        locations: &lb,
        elements: &xb,
        positions: &qb,
        digests: &pb.digests,
    };
    match (
        multi_root(&nodes, na, ia, &inputs_a),
        multi_root(&nodes, nb, ib, &inputs_b),
    ) {
        (Some(ra), Some(rb)) => {
            // Both equal `root` under `D`'s `==`, which need not be byte equality.
            if !same(&ra, &rb) {
                return true;
            }
            match extract_multi(&nodes, location, a, b, na, ia, &inputs_a, nb, ib, &inputs_b) {
                None => false,
                Some(collision) => is_collision(&nodes, a, b, collision),
            }
        }
        _ => false,
    }
}

/// **An honest multi-proof is accepted with the honest root.** (Safety and liveness.) For a
/// structure whose leaf at each location `i` holds `input.elements[i]`, every set of locations
/// `input.locations` that `input.chosen` holds the elements of, strictly ascending, is accepted by
/// production's `multi_root` with the honest root for `input.inactive` inactive peaks, when the
/// proof lists every node of the structure with its honest digest, by position, in ascending
/// order.
///
/// The honest root and nodes are those that production's `range_root` of `range.rs` gives from
/// all the leaves and no digest: the root it returns for the range of every location, and the
/// nodes it collects on the way, which are every node of every peak. So the claim says that
/// `multi_root` agrees with `range_root` on honest data.
///
/// The claim holds for every geometry, but speaks only of those whose nodes have distinct
/// positions: it sorts the honest nodes by position with `sort_nodes` and returns `true` without a
/// check if they do not ascend strictly then, or if `range_root` reports `InvalidSize` or
/// `InvalidProof`: the structure has no peaks for this size, more than 64 peaks or peaks that do
/// not tile the leaves, or there is no fold for `input.inactive`. Any other error of `range_root`
/// fails the claim, so the claim also says that `range_root` reports no other on all the leaves.
/// Listing every node, not only the witnesses that `multi_proof_positions` selects, shows that
/// `multi.rs` rejects no honest proof; that those witnesses suffice is not proved, and the fuzzer
/// checks it. The claim excludes structures of more than `usize::MAX / 4` leaves, which cannot
/// exist in memory.
///
/// Without it, a `multi_root` that rejects every proof would satisfy `verify_multi_binding`. The
/// hypotheses hold on production's MMR and MMB, which the fuzzer asserts with
/// `multi_completeness_applies`, and the claim pins the root to the one `range_root` gives.
///
/// Public entrypoint: `Proof::verify_multi_inclusion` (not called: it takes only the digests at
/// the positions `multi_proof_positions` selects, and that those witnesses are all that
/// `multi_root` reads is not proved; the proof the claim builds lists every node, which the
/// public verifier rejects for not holding one digest per position).
/// Depends 15% on trusted code (statement 12%, assumptions 3%, plumbing 0%) of 714 lines.
pub(crate) fn multi_completeness<N: Nodes, E: AsRef<[u8]>>(
    nodes: &N,
    input: &inputs::MultiCompleteness<E>,
) -> bool
where
    N::Digest: AsRef<[u8]>,
{
    let inactive = input.inactive;
    let elements: &[E] = &input.elements;
    let locations: &[u64] = &input.locations;
    let chosen: &[E] = &input.chosen;
    if elements.len() > usize::MAX / 4 {
        return true;
    }
    let leaves = elements.len() as u64;
    if locations.len() == 0
        || chosen.len() != locations.len()
        || descends(locations, 0)
        || !selects(chosen, locations, elements, 0)
    {
        return true;
    }
    let mut honest_nodes = Vec::new();
    let honest = match range_root(
        nodes,
        leaves,
        inactive,
        0,
        leaves,
        elements,
        &[],
        true,
        &mut honest_nodes,
    ) {
        Ok(honest) => honest,
        Err(Error::InvalidSize) | Err(Error::InvalidProof) => return true,
        Err(_) => return false,
    };
    let mut sorted_positions = Vec::new();
    let mut sorted_digests = Vec::new();
    sort_nodes(&honest_nodes, 0, &mut sorted_positions, &mut sorted_digests);
    if descends(&sorted_positions, 0) {
        return true;
    }
    let inputs = Multi {
        locations,
        elements: chosen,
        positions: &sorted_positions,
        digests: &sorted_digests,
    };
    match multi_root(nodes, leaves, inactive, &inputs) {
        None => false,
        Some(root) => same(&root, &honest),
    }
}
