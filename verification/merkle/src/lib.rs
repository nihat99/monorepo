//! Extracts production's Merkle verification, the encoding of keyless QMDB operations and their
//! formal statements to Lean.
//!
//! All are compiled unchanged from `storage`: `proof/{element,range,multi}.rs` and
//! `operation/frame.rs` are the code under proof and each `formal.rs` (with `formal/`) states, in
//! Rust, the claims that Lean proves. The library is named `commonware_storage` and its modules
//! sit at production's paths (`merkle::proof::range`, `merkle::formal`, `qmdb::formal`, ...),
//! so the files' relative paths resolve as they do in `storage` and the extracted Lean names are
//! those of `commonware-storage`. See the README for what an auditor reads.

#![allow(dead_code)]

extern crate alloc;

// The hash model, at the path production's crates re-export it.
#[path = "../../../cryptography/src/formal/environment.rs"]
mod formal_hash;

/// Mirrors `storage::merkle`.
#[path = "../../../storage/src/merkle"]
mod merkle {
    pub(crate) mod formal;

    /// Mirrors `storage::merkle::proof`: the files under proof, without `proof.rs`.
    pub(crate) mod proof {
        pub(crate) mod element;
        pub(crate) mod multi;
        pub(crate) mod range;
    }
}

/// Mirrors `storage::qmdb`.
#[path = "../../../storage/src/qmdb"]
mod qmdb {
    pub(crate) mod formal;

    pub(crate) mod operation {
        pub(crate) mod frame;
    }
}
