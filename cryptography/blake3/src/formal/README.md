# Hashing is BLAKE3, proved in Lean

The claims call this crate's public `hash`, `keyed_hash`, `Hasher` and `hazmat` functions in
[`lib.rs`](../lib.rs), and compare their results with a short definition of BLAKE3 in Rust. So they
cover the code behind these functions: the compressions and single-chunk paths of
[`compress.rs`](../compress.rs), the kernel for four chunks, the batched tree walk and the parents
of [`simd.rs`](../simd.rs), and the incremental chunk and output of [`tree.rs`](../tree.rs).
[`formal/README.md`](../../../../formal/README.md) describes the method.

## What an auditor reads

| File | Holds | Review |
| --- | --- | --- |
| [`formal/claims.rs`](claims.rs) | The claims. | All of it. |
| [`claims/inputs.rs`](claims/inputs.rs) | What each claim quantifies over. | All of it. |
| [`environment/model.rs`](environment/model.rs) | The definition of BLAKE3: the round, the compression of one block, a chunk as a loop over blocks, and the tree as a recursion. It shares no code or constant with production. | All of it, beside the [BLAKE3 paper](https://github.com/BLAKE3-team/BLAKE3-specs/blob/master/blake3.pdf). |
| [`environment/harness.rs`](environment/harness.rs) | The concatenation of the updates, the comparison of digests, and the conditions `fits` and `is_subtree`. | The two conditions. |
| [`formal/tests.rs`](tests.rs) | The claims on lengths around every boundary, and the definition against the official implementation. | As tests. |

## What is proved

| Property | Claims | Kind |
| --- | --- | --- |
| `hash` returns the digest of the message | `hash_is_blake3` | Safety and liveness |
| `keyed_hash` returns the tag of the message | `keyed_hash_is_blake3` | Safety and liveness |
| `Hasher` returns the digest of the concatenated updates | `streaming_is_blake3` | Safety and liveness |
| `hash_subtree_non_root` returns the chaining value of the subtree at its offset | `subtree_is_blake3` | Safety and liveness |
| `merge_subtrees_non_root` and `merge_subtrees_root` return the parent node | `merge_is_blake3` | Safety and liveness |

## The code that runs

An operation of this crate is generic in a SIMD backend. `commonware_simd::dispatch` picks the
backend at run time and calls the path of its instruction profile. In the extraction, `dispatch`
always runs `Operation::portable` on the scalar backend, as it does on a machine without a native
one, and that backend computes with arrays. The registers of four words are extracted as such:
the compression that keeps a state in four rows, with its shuffles and message permutation, and
the kernel that hashes four chunks at once are proved as they are.

Four places differ from the shipping build, each under `cfg(lawful)`:

- `dispatch` calls `Operation::portable` itself, not through `Simd::execute`.
- `u32x4_store_le` of the scalar backend stores its four words one after the other instead of
  zipping them with mutable chunks.
- `hash_chunks_in_portable` and `compress_parents_in_portable` take one chunk or parent at a time.
  Their loops over several lanes are left out.
- `FillXofBlocksOp` writes one output block at a time.

A slice of Rust has at most `isize::MAX` bytes. The model of a slice in Lean allows `usize::MAX`,
where the one-shot tree walk is wrong: with more than `2^64 - 1024` bytes, the values of the
`2^54 - 1` full chunks fill the 54 slots of its stack, and the last chunk has none. The conditions
of the one-shot claims leave out these lengths. The streaming hasher has no such limit, as it never
puts its last chunk on the stack.

## What is not proved

| Gap | Why |
| --- | --- |
| The paths of the instruction profiles: `x86_v4c`, `neon` and `arm_v9`, and `portable` on 256-bit registers. | These are what most machines run. Aeneas has no model of the native registers. The tests `all_profiles_agree_*` compare them with each other on emulated and native backends. |
| `hash_many`, `hash_many_equal`, `hash_pairs`, `hash_chains` and the other batch functions. | Aeneas rejects their arrays of slices, which are borrows inside of borrows. |
| `hash_parts` and `hash_pair_parts`. | For the same reason. |
| `finalize_xof` and `derive_key`. | No claim calls them. |
| The scheme `Blake3` of [`scheme.rs`](../scheme.rs). | It calls the functions above through the traits of `commonware-cryptography`, which has its own claims about splitting trees. |
| Secret independence and zeroization. | They are not properties of the values that a function returns. |
