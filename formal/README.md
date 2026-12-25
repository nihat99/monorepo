# Formal verification

A claim is a Rust function in a `formal` module that returns `true` on every input, which
[cargo lawful](https://github.com/vicsn/cargo-lawful) extracts to Lean with Charon and Aeneas and
checks a proof of. Keep [aeneas-models](https://github.com/vicsn/aeneas-models), which holds the
proofs, beside this checkout.

```sh
cargo lawful check -p commonware-storage # the proofs of one package, or of all without -p
just check-formal                        # tests, fuzz targets, proofs and coverage
```

## Targets

- [Merkle](../storage/src/merkle/formal/README.md): range proofs and multi-proofs.
- [MMR](../storage/src/merkle/mmr/formal/README.md) and [MMB](../storage/src/merkle/mmb/formal/README.md): that
  they meet what the claims about proofs assume of a family.
- [QMDB](../storage/src/qmdb/formal/README.md): keyless operations, the floor walk, index chains and
  exclusion proofs.
- [SAKE](../cryptography/src/handshake/sake/formal/README.md): the handshake.
- [Reed-Solomon codec](../cryptography/src/reed_solomon/formal/README.md): the encoders and decoders.
- [Reed-Solomon scheme](../coding/src/reed_solomon/formal/README.md): commitments and decoding.
- [Fold](../parallel/src/formal/README.md): `Sequential`'s `fold`.
- [SIMD](../simd/src/formal/README.md): the emulated backends.
- [BLAKE3](../cryptography/blake3/src/formal/README.md): the standalone crate's hashing (not checked by the pinned release yet).
- [BLAKE3 trees](../cryptography/src/blake3/tree/formal/README.md): hashing across a strategy (not checked by the pinned release yet).
- [CRC-32C](../cryptography/crc/src/crc32c/formal/README.md): the emulated implementations.

## Files

- [`STYLE.md`](STYLE.md): the layout of a formal module, and how claims, doc comments and proofs are
  written.
- [`lawful.toml`](../lawful.toml): the pinned tools, the options of the extraction and what they assume.
- [`unproved.toml`](unproved.toml): the public functions that no claim covers, or only in part.
- [`public-refinements.txt`](public-refinements.txt): the claims that prove a model matches production.
- [`public-models.txt`](public-models.txt): the model functions that no claim links to production.
- [`public-exceptions.txt`](public-exceptions.txt): the claims without a proved link to production, and
  why.
