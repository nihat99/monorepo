//! The inputs of the claims of [`super`]: one struct per claim, named for it, holding everything
//! the claim quantifies over.

use super::super::alloc::vec::Vec;

/// The input of [`super::hash_is_blake3`].
pub struct HashIsBlake3 {
    /// The message hashed.
    pub message: Vec<u8>,
}

/// The input of [`super::keyed_hash_is_blake3`].
pub struct KeyedHashIsBlake3 {
    /// The key.
    pub key: [u8; 32],
    /// The message authenticated.
    pub message: Vec<u8>,
}

/// The input of [`super::hash_parts_is_blake3`].
pub struct HashPartsIsBlake3 {
    /// The parts of the message, in order.
    pub parts: Vec<Vec<u8>>,
}

/// The input of [`super::streaming_is_blake3`].
pub struct StreamingIsBlake3 {
    /// The argument of each `update`, in order.
    pub updates: Vec<Vec<u8>>,
}

/// The input of [`super::hash_many_is_blake3`].
pub struct HashManyIsBlake3 {
    /// The messages of the batch, in order.
    pub messages: Vec<Vec<u8>>,
}
