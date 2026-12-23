# Cross-backend emulated SIMD equivalence, proved in Lean

One claim exercises `XorOne` across all five emulated SIMD backends in
[`simd/src/emulated/`](../emulated/) (`EmulatedScalar`, `EmulatedX86V3`,
`EmulatedX86V4C`, `EmulatedArmV9`, and `EmulatedNeon`), mirroring
`check_consistent` over the `portable`, `x86_v4c` (`u32_ternary::<0x96>`),
`arm_v9` (`u32_xor_rotate_right::<0>`), and `neon` paths.

## What an auditor reads

| File | Holds | Review |
| --- | --- | --- |
| [`formal/claims.rs`](claims.rs) | `xor_one_consistent`. | All of it. |
| [`claims/inputs.rs`](claims/inputs.rs) | `XorOneConsistent`: the `u32` lane value. | All of it. |
| [`claims/terms.rs`](claims/terms.rs) | `XorOne`, an `Operation<S>` exercising `portable`, `x86_v4c`, `arm_v9`, and `neon`. | All of it. |
| [`formal/tests.rs`](tests.rs) | Sample tests comparing `xor_one_consistent` with `check_consistent`. | As tests. |

## What is proved

| Property | Claims | Kind |
| --- | --- | --- |
| `XorOne` returns the same value across `EmulatedScalar`, `EmulatedX86V3`, `EmulatedX86V4C`, `EmulatedArmV9`, and `EmulatedNeon` for every `u32` | `xor_one_consistent` | Safety |

## What is not proved

| Gap | Why |
| --- | --- |
| Native hardware backends (`NativeX86V3`, `NativeX86V4C`, `NativeArmV9`, `NativeNeon`) and runtime `dispatch`. | They call `unsafe` arch intrinsics and CPU feature detection, which Aeneas does not translate. Differential tests compare `Native*` against `Emulated*`. |
| `EmulatedX86V4C::u32_compress`. | Marked opaque in `lawful.toml` because `xor_one_consistent` does not call it. |
