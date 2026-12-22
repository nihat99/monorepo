//! The claims about exclusion proofs. Every function here returns `true` on every input; Lean
//! proves it for each function of this module, and fails if one is missing.
//!
//! Keys are `u64`; [`super`] argues why the claims carry over to production's keys.

#[path = "claims/inputs.rs"]
pub(crate) mod inputs;
#[path = "claims/terms.rs"]
pub(crate) mod terms;

use super::environment::harness::{Key64, excluding};
use crate::{
    merkle::Graftable,
    qmdb::{
        any::ordered::{Operation, Update},
        current::{ordered::proof::ExclusionProof, proof::operation::Proof as OperationProof},
        value::ValueEncoding,
    },
};
use commonware_codec::Encode;
use commonware_cryptography::{Digest, Hasher};
use terms::{active, linked};

/// **An accepted exclusion proves that the key is not active.** (Safety.) In a database whose
/// active updates are linked, an active update that production's public `ExclusionProof::verify`
/// accepts for `query` proves `query` is not active. This rules out a server denying that an active
/// key exists, for every `Graftable` family, value encoding, `Hasher`, operation proof, and root.
/// Every honest database is linked, and a verifier that omitted the `query == key` check, included
/// `next` in the span, or treated every span as wrapping would accept an active key.
/// Public entrypoint: `ExclusionProof::verify`.
/// Depends 69% on trusted code (statement 51%, assumptions 0%, plumbing 18%) of 121 lines.
pub(crate) fn exclusion_sound<F: Graftable, V: ValueEncoding, D: Digest, H: Hasher<Digest = D>>(
    op_proof: OperationProof<F, D, [u8; 1]>,
    root: &D,
    value: V::Value,
    input: &inputs::ExclusionSound,
) -> bool
where
    Operation<F, Key64, V>: Encode,
{
    let keys: &[u64] = &input.state.keys;
    let nexts: &[u64] = &input.state.nexts;
    let i = input.i;
    let query = input.query;
    if i >= keys.len() || !linked(keys, nexts) {
        return true;
    }
    let proof: ExclusionProof<F, Key64, V, D, [u8; 1]> = ExclusionProof::KeyValue(
        op_proof,
        Update {
            key: Key64(keys[i]),
            value,
            next_key: Key64(nexts[i]),
        },
    );
    if !proof.verify::<H>(&Key64(query), root) {
        return true;
    }
    !active(keys, query)
}

/// **Exactly one active update excludes each key that is not active.** (Safety and liveness.) In a
/// database whose active updates are linked and not empty, every key that is not active is excluded
/// by exactly one active update under production's public `ExclusionProof::verify` (when the
/// underlying `OperationProof` authenticates each active update against `root`), so an honest
/// prover can always prove it absent and no two updates disagree on whose span holds it. A verifier
/// that ignored the span wrapping past the largest key would leave keys below the smallest and
/// above the largest without a proof, and one that treated every span as wrapping would let several
/// updates claim the same key.
/// Public entrypoint: `<Update as Clone>::clone`, `ExclusionProof::verify`.
/// Depends 76% on trusted code (statement 38%, assumptions 0%, plumbing 38%) of 154 lines.
pub(crate) fn exclusion_complete<
    F: Graftable,
    V: ValueEncoding,
    D: Digest,
    H: Hasher<Digest = D>,
>(
    op_proof: OperationProof<F, D, [u8; 1]>,
    root: &D,
    value: &V::Value,
    input: &inputs::ExclusionComplete,
) -> bool
where
    Operation<F, Key64, V>: Encode,
{
    let keys: &[u64] = &input.state.keys;
    let nexts: &[u64] = &input.state.nexts;
    let query = input.query;
    if keys.len() == 0 || !linked(keys, nexts) || active(keys, query) {
        return true;
    }
    match excluding::<F, V, D, H>(op_proof, root, value, keys, nexts, query) {
        None => true,
        Some(count) => count == 1,
    }
}
