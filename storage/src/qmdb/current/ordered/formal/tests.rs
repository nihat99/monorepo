//! Runs the claims on production's `ExclusionProof::verify` and `find_next_key`.

use super::{
    claims::{
        self,
        inputs::{ExclusionComplete, ExclusionSound, Ordered},
    },
    environment::harness::Key64,
};
use crate::{
    merkle::{Location, Position, Proof as MerkleProof, Unused, hasher::Hasher as _, mmr},
    qmdb::{
        self,
        any::ordered::{Operation, Update},
        current::proof::{RangeProof, operation::Proof as OperationProof},
        value::VariableEncoding,
    },
};
use alloc::vec::Vec;
use commonware_codec::Encode;
use commonware_cryptography::{Sha256, sha256::Digest};

/// A real 1-leaf OperationProof and root that OperationProof::verify accepts for every
/// Update<Key64, VariableEncoding<u8>> with value == 0 (since Key64 encodes to 0 bytes).
fn accepted_proof() -> (OperationProof<mmr::Family, Digest, [u8; 1]>, Digest) {
    let chunk = [1u8];
    let ops_root = Digest::from([0u8; 32]);
    let hasher = qmdb::hasher::<Sha256>();
    let op: Operation<mmr::Family, Key64, VariableEncoding<u8>> = Operation::Update(Update {
        key: Key64(0),
        value: 0u8,
        next_key: Key64(0),
    });
    let leaf = hasher.leaf_digest(Position::<mmr::Family>::new(0), &op.encode());
    let grafted_root = hasher
        .root(Location::<mmr::Family>::new(1), 0, core::iter::once(&leaf))
        .unwrap();
    let partial_chunk_digest = hasher.digest(&chunk);
    let next_bit = 1u64.to_be_bytes();
    let root = hasher.hash(&[
        ops_root.as_ref(),
        grafted_root.as_ref(),
        next_bit.as_slice(),
        partial_chunk_digest.as_ref(),
    ]);
    let proof = OperationProof {
        loc: Location::new(0),
        chunk,
        range_proof: RangeProof {
            proof: MerkleProof {
                leaves: Location::new(1),
                inactive_peaks: 0,
                digests: alloc::vec::Vec::new(),
            },
            partial_chunk_digest: Some(partial_chunk_digest),
            ops_root,
            pending_chunk_digest: Unused,
        },
    };
    (proof, root)
}

/// The claims that Lean proves hold for every linked set of up to four active keys among six,
/// every query, and every update index, and on unlinked sets.
#[test]
fn claims_hold_on_small_databases() {
    let (proof, root) = accepted_proof();
    assert!(proof.verify::<Sha256, _>(
        Operation::<mmr::Family, Key64, VariableEncoding<u8>>::Update(Update {
            key: Key64(42),
            value: 0u8,
            next_key: Key64(99),
        }),
        &root,
    ));
    for mask in 0u32..1 << 6 {
        let picked: Vec<u64> = (0..6).filter(|k| mask >> k & 1 == 1).collect();
        if picked.len() > 4 {
            continue;
        }
        // The linked list, and one with its next keys rotated so it is not linked.
        for rotate in 1..3 {
            let next: Vec<u64> = (0..picked.len())
                .map(|i| picked[(i + rotate) % picked.len()])
                .collect();
            let state = || Ordered {
                keys: picked.clone(),
                nexts: next.clone(),
            };
            assert_eq!(
                claims::terms::linked(&state().keys, &state().nexts),
                rotate == 1 || picked.len() <= 1
            );
            for query in 0..7 {
                assert!(claims::exclusion_complete::<
                    mmr::Family,
                    VariableEncoding<u8>,
                    Digest,
                    Sha256,
                >(
                    proof.clone(),
                    &root,
                    &0u8,
                    &ExclusionComplete {
                        state: state(),
                        query,
                    },
                ));
                for i in 0..=picked.len() {
                    assert!(claims::exclusion_sound::<
                        mmr::Family,
                        VariableEncoding<u8>,
                        Digest,
                        Sha256,
                    >(
                        proof.clone(),
                        &root,
                        0u8,
                        &ExclusionSound {
                            state: state(),
                            i,
                            query,
                        },
                    ));
                }
            }
        }
    }
}
