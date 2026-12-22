//! The claims about this crate's hashing. Every function here returns `true` on every input; Lean
//! proves it for each function of this module, and fails if one is missing. Each claim takes one
//! input of [`inputs`], which holds everything it quantifies over.

#[path = "claims/inputs.rs"]
pub(crate) mod inputs;

use super::environment::{
    harness::{concat, same, stream},
    model,
};
use crate::{Hasher, hash, keyed_hash};

/// **One-shot hashing is BLAKE3.** (Safety and liveness.) `hash` of `input.message` returns.
pub(crate) fn hash_is_blake3(input: &inputs::HashIsBlake3) -> bool {
    same(
        hash(&input.message).as_bytes(),
        &model::hash(&input.message),
    )
}

/// **Keyed hashing is BLAKE3.**
pub(crate) fn keyed_hash_is_blake3(input: &inputs::KeyedHashIsBlake3) -> bool {
    same(
        keyed_hash(&input.key, &input.message).as_bytes(),
        &model::keyed_hash(&input.key, &input.message),
    )
}

/// **Streaming hashes the concatenation of the updates.**
pub(crate) fn streaming_is_blake3(input: &inputs::StreamingIsBlake3) -> bool {
    let Some(message) = concat(&input.updates) else {
        return true;
    };
    same(
        stream(Hasher::new(), &input.updates).as_bytes(),
        &model::hash(&message),
    )
}
