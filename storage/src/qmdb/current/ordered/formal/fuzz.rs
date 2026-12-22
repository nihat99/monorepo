//! Runs the claims under a fuzzer, on production's `excludes` and `next_index`.

use super::claims::{self, inputs};
use crate::{
    merkle::{Location, Proof as MerkleProof, Unused, mmr},
    qmdb::{
        current::proof::{RangeProof, operation::Proof as OperationProof},
        value::VariableEncoding,
    },
};
use commonware_cryptography::{Sha256, sha256::Digest};

/// A claim about exclusion proofs and the input it runs on.
#[cfg_attr(feature = "arbitrary", derive(arbitrary::Arbitrary))]
#[derive(Debug)]
pub enum Claim {
    /// The input of `exclusion_sound`.
    ExclusionSound(inputs::ExclusionSound),
    /// The input of `exclusion_complete`.
    ExclusionComplete(inputs::ExclusionComplete),
}

fn dummy_proof() -> OperationProof<mmr::Family, Digest, [u8; 1]> {
    OperationProof {
        loc: Location::new(0),
        chunk: [0],
        range_proof: RangeProof {
            proof: MerkleProof {
                leaves: Location::new(0),
                inactive_peaks: 0,
                digests: alloc::vec::Vec::new(),
            },
            partial_chunk_digest: None,
            ops_root: Digest::from([0u8; 32]),
            pending_chunk_digest: Unused,
        },
    }
}

/// Whether `claim` holds on its input and on the input with its database replaced by the linked
/// database `linked` builds from the same keys.
pub fn check(claim: &Claim) -> bool {
    let root = Digest::from([0u8; 32]);
    match claim {
        Claim::ExclusionSound(input) => {
            claims::exclusion_sound::<mmr::Family, VariableEncoding<u8>, Digest, Sha256>(
                dummy_proof(),
                &root,
                0u8,
                input,
            ) && claims::exclusion_sound::<mmr::Family, VariableEncoding<u8>, Digest, Sha256>(
                dummy_proof(),
                &root,
                0u8,
                &inputs::ExclusionSound {
                    state: linked(&input.state),
                    i: input.i,
                    query: input.query,
                },
            )
        }
        Claim::ExclusionComplete(input) => {
            claims::exclusion_complete::<mmr::Family, VariableEncoding<u8>, Digest, Sha256>(
                dummy_proof(),
                &root,
                &0u8,
                input,
            ) && claims::exclusion_complete::<mmr::Family, VariableEncoding<u8>, Digest, Sha256>(
                dummy_proof(),
                &root,
                &0u8,
                &inputs::ExclusionComplete {
                    state: linked(&input.state),
                    query: input.query,
                },
            )
        }
    }
}

/// The database an honest ordered database holds for the keys of `state`: its distinct keys in
/// ascending order, each carrying the next key, the last carrying the first.
pub fn linked(state: &inputs::Ordered) -> inputs::Ordered {
    let mut keys = state.keys.clone();
    keys.sort_unstable();
    keys.dedup();
    let nexts = (0..keys.len())
        .map(|i| keys[(i + 1) % keys.len()])
        .collect();
    inputs::Ordered { keys, nexts }
}
