//! Extracts production's Merkle verification, the encoding of keyless QMDB operations and their
//! formal statements to Lean.
//!
//! All are compiled unchanged from `storage`: `proof/{element,range,multi}.rs` and
//! `operation/frame.rs` are the code under proof and each `formal.rs` (with `formal/`) states, in
//! Rust, the claims that Lean proves. The library is named `commonware_storage` and its modules
//! sit at production's paths (`merkle::proof::range`, `merkle::formal`, `qmdb::formal`, ...),
//! so the files' relative paths resolve as they do in `storage` and the extracted Lean names are
//! those of `commonware-storage`. See the README for what an auditor reads.
//!
//! `crate::merkle` is the trusted copy of what the claims call of production's `proof.rs`,
//! `merkle/formal/surface/trusted.rs`, which, compiled with `--cfg formal_stock` as
//! `extract.sh` does, mounts `merkle/formal.rs` and `merkle/proof/{element,range,multi}.rs`
//! itself.

#![allow(dead_code)]

#[cfg(not(formal_stock))]
compile_error!("build with RUSTFLAGS='--cfg formal_stock', as verification/extract.sh does");

extern crate alloc;

// The hash model, at the path production's crates re-export it.
#[path = "../../../cryptography/src/formal/environment.rs"]
mod formal_hash;

#[path = "../../../storage/src/merkle/formal/surface/trusted.rs"]
mod merkle;

/// Mirrors `storage::qmdb`.
#[path = "../../../storage/src/qmdb"]
mod qmdb {
    pub(crate) mod formal;

    pub(crate) mod operation {
        pub(crate) mod frame;
    }
}
