# CRC-32C portable vs. emulated SIMD equivalence, proved in Lean

One claim compares the table-driven `portable` CRC-32C implementation in
[`crc32c.rs`](../../crc32c.rs) with `simd::full_words` in
[`crc32c/simd.rs`](../simd.rs) across all four non-scalar emulated SIMD backends
(`EmulatedX86V3`, `EmulatedX86V4C`, `EmulatedArmV9`, and `EmulatedNeon`).

## What an auditor reads

| File | Holds | Review |
| --- | --- | --- |
| [`formal/claims.rs`](claims.rs) | `crc32c_word_consistent`. | All of it. |
| [`claims/inputs.rs`](claims/inputs.rs) | `Crc32cWord`: initial CRC state and 8-byte word. | All of it. |
| [`formal/tests.rs`](tests.rs) | Sample tests exercising `crc32c_word_consistent`. | As tests. |

## What is proved

| Property | Claims | Kind |
| --- | --- | --- |
| Table-driven `portable` CRC-32C agrees with `simd::full_words` on every 8-byte word and initial CRC across `EmulatedX86V3`, `EmulatedX86V4C`, `EmulatedArmV9`, and `EmulatedNeon` | `crc32c_word_consistent` | Safety |

## What is not proved

| Gap | Why |
| --- | --- |
| Multi-stream carry-less multiply folding pipelines (`splat`, `fold`, `Layout`/`X86`/`Arm`, `narrow`, `short`, `Update`, `Parts`) and public entrypoints `checksum`, `checksum_parts`, `extend`. | Gated out under `cfg(not(lawful))` because `Simd` associated types drop `: Copy` under `cfg(lawful)` and `dispatch` uses `unsafe` CPU feature detection. |
| Native hardware `crc32c_u64` intrinsics (`NativeX86V3`, `NativeX86V4C`, `NativeArmV9`, `NativeNeon`). | Aeneas does not translate arch intrinsics; all four `Emulated*` impls share `commonware_simd::emulated::common::crc32c`. |
