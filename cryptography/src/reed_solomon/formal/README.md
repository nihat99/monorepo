# Reed-Solomon codec, proved in Lean

The Reed-Solomon codec of [`cryptography/src/reed_solomon`](..) works over GF(2^16). The
claims run these production files, which cargo lawful extracts from `commonware-cryptography`:

- [`engine/tables.rs`](../engine/tables.rs): the table generation `new_exp_log`, the
  multiplication `mul` (public as `reed_solomon::engine::tables::mul`), the `Scalar` engine's
  nibble tables `mul16_entry` and chunk primitives `mul16_chunk` and `mul16_add_chunk`, the layout
  `element` of a chunk (element `i` has its low byte at byte `i` and its high byte at byte
  `i + 32`), and the generation `new_skew` of the butterfly coefficients of the additive FFT.
- [`engine/fwht.rs`](../engine/fwht.rs): the Walsh transform `convolve` and the
  generation `new_log_walsh` of its kernels, which the decoders' erasure locators run.
- [`engine/transform.rs`](../engine/transform.rs): the schedules of `fft`, `ifft` and
  `formal_derivative`, generic over the shards they act on.
- [`rate/schedule.rs`](../rate/schedule.rs): the schedules of the encoders and decoders of
  both rates (`encode_high`, `decode_high`, `encode_low`, `decode_low`, the erasure indicators and
  `locator_direct`), generic over the trait `Work`.

The claims prove that the public `tables::mul` is the product of the field
GF(2)[x] / (x^16 + x^5 + x^3 + x^2 + 1), that the `Scalar` engine's chunk primitives act on each
element of a chunk independently, and that the encoders of both rates evaluate the codeword
polynomial, are linear, and that the decoders restore every erased shard from any
`original_count` shards of a codeword (MDS), on shards of one field element. Every claim names the
public entrypoint of `commonware_cryptography::reed_solomon` it is about; only
`mul_is_polynomial_mul` calls it. [Public entrypoints](#public-entrypoints) says why the others do
not, and [what is not proved](#what-is-not-proved) lists the gaps.
[`formal/README.md`](../../../../formal/README.md) describes the method.

## What an auditor reads

Only Rust. Everything added to verify the codec lives in one module beside it,
[`reed_solomon/formal.rs`](../formal.rs), compiled only for tests and
under the `fuzz` feature:

- [`formal/claims.rs`](claims.rs): the claims. An auditor reads all of it.
  Each claim takes the struct of
  [`formal/claims/inputs.rs`](claims/inputs.rs) named for it, which holds
  what the claim quantifies over as owned values; an auditor reads all of it too. The claims
  take no environment: each builds production's tables itself.
- [`formal/environment/model/reference.rs`](environment/model/reference.rs): what the claims compare
  production with, so an auditor reads all of it. `times_x` multiplies a polynomial by `x` and
  `polynomial_mul` multiplies two polynomials over GF(2) modulo `GF_POLYNOMIAL` by shifting and
  reducing, without tables. `cantor_to_polynomial` gives the polynomial an element stands for:
  production stores an element as its coordinates in `CANTOR_BASIS`. `product` multiplies two
  elements with production's `mul`, and `novel_basis_eval` evaluates a polynomial given by its
  coefficients in the novel basis of the additive FFT, whose polynomial `j` is the product of
  `x >> i` over the set bits `i` of `j`. The supported counts, the chunk size, the encoder's work
  count and the transform size of each rate are not modelled: the claims compute them with
  production's `low_supports`, `high_supports`, `next_power_of_two` and the `*_work_count`
  functions of `rate/schedule.rs`, which `LowRate` and `HighRate` call.
  For the low-rate codec: `is_codeword_polynomial_low` checks that a list of `chunk_size` coefficients in the novel basis
  has the originals as its values at the points below `original_count` and zero up to
  `chunk_size`, and `received_count_low` counts the received shard positions.
  For the high-rate codec: `is_codeword_polynomial_high` checks that a list of `size - chunk_size`
  coefficients in the novel basis has original `j` as its value at the point `chunk_size + j`
  and zero at the points from the end of the originals up to `size`, and `received_count_high`
  counts the received shard positions.
- [`formal/environment/model/elements.rs`](environment/model/elements.rs) and
  [`formal/environment/model/rate.rs`](environment/model/rate.rs): shards of one field element each, on
  which the claims run production's schedules of `engine/transform.rs` and
  `rate/schedule.rs`. An auditor reads them to see what the model is.
- [`formal/environment/harness.rs`](environment/harness.rs): copies and places
  elements for the claims. For the low-rate decoder it puts the received shards where `DecoderWork` puts
  them (`place_received_low`) and computes the erasure locator by the path
  `rate_low::with_erasures` takes for the domain (`erasures_low`). For the high-rate decoder
  `place_received_high` puts the received shards where `DecoderWork` puts them, and
  `xor_elements_high` is the XOR of two lists. It needs little review.
- [`formal/fuzz.rs`](fuzz.rs): `Claim`, with one variant per input
  struct, and `check`, which runs the claim of a variant. `engine_claims` and `rate_claims`
  draw inputs of bounded size and build the codeword polynomials of the rate claims with
  production's IFFT (`high_coefficients`, `low_coefficients`). The fuzz targets
  `reed_solomon_engine` and `reed_solomon_rate` run them through `fuzz_engine_claims` and
  `fuzz_rate_claims`. It is read as tests.
- [`formal/tests.rs`](tests.rs): the tests described in
  [production's tables and engines](#productions-tables-and-engines), and `claims_hold_minifuzz`,
  which runs `fuzz.rs` on inputs `minifuzz` chooses.

## What is proved

| Property | Claims | Kind |
| --- | --- | --- |
| `mul(a, log_m)` is the product of the polynomials of `a` and of the element `exp[log_m]`, modulo `GF_POLYNOMIAL`, for every `a` and every `log_m` including the two encodings `0` and `65535` of one, on the tables that `new_exp_log` builds | `mul_is_polynomial_mul` | Safety |
| Position independence of the `Scalar` engine's two multiplying primitives: element `i` of `mul16_chunk` is `mul` of element `i`, and element `i` of `mul16_add_chunk` is element `i` of `x` plus `mul` of element `i` of `y`, whatever the other 31 elements of the chunk are | `chunk_mul_is_elementwise`, `chunk_mul_add_is_elementwise` | Safety |
| The high-rate encoder evaluates the codeword polynomial. For counts that `HighRate::supports` accepts (both at least one, and `chunk_size + original_count <= 65536` with `chunk_size` the power of two with `chunk_size / 2 < recovery_count <= chunk_size`), let `size` be `chunk_size + original_count` rounded up to a power of two. The codeword polynomial is the polynomial of degree below `size - chunk_size` whose value at the point `chunk_size + j` is original `j` and which is zero at the points from `chunk_size + original_count` up to `size`. For every list of `size - chunk_size` coefficients in the novel basis with those values, `encode_high` leaves in shard `i` below `recovery_count` the value of that polynomial at the point `i`, whatever the work buffer holds after the originals. There is exactly one such polynomial (Lean: `codeword_exists`, `codeword_unique` of `HighCodeword.lean`), so the claim is not vacuous and names one codeword | `encode_high_evaluates_codeword_polynomial` | Safety |
| The high-rate encoder is linear: the recovery elements of the XOR of two inputs are the XOR of their recovery elements | `encode_high_is_linear` | Safety |
| MDS recovery for the high rate, on one element per shard. Take the codeword of `encode_high_evaluates_codeword_polynomial` with the recovery elements `encode_high` computes, any set of received positions with at least `original_count` members, and any contents of the decoder's other work positions. With the erasure logarithms computed as `rate_high::eval_erasures` does (the indicator of the erased positions, which are the missing shards and the padding between `recovery_count` and `chunk_size`, and `convolve` with the kernel generated for `size` positions), `decode_high` leaves the original in every missing original position and, with `compute_recovery`, the recovery element in every missing recovery position. So the result does not depend on which sufficient set was received | `decode_high_restores_erasures` | Safety |
| The low-rate encoder evaluates the codeword polynomial. For counts that `LowRate::supports` accepts (both at least one, and `chunk_size + recovery_count <= 65536` with `chunk_size` the power of two with `chunk_size / 2 < original_count <= chunk_size`), the codeword polynomial is the polynomial of degree below `chunk_size` whose value at the point `j` is original `j` and which is zero at the points from `original_count` up to `chunk_size`. For every list of `chunk_size` coefficients in the novel basis with those values, `encode_low` leaves in shard `i` below `recovery_count` the value of that polynomial at the point `chunk_size + i`. There is exactly one such polynomial (Lean: `codeword_exists`, `codeword_unique`), so the claim is not vacuous and names one codeword | `encode_low_evaluates_codeword_polynomial` | Safety |
| The low-rate encoder is linear: the recovery elements of the XOR of two inputs are the XOR of their recovery elements | `encode_low_is_linear` | Safety |
| MDS recovery for the low rate, on one element per shard. Take the codeword of `encode_low_evaluates_codeword_polynomial` with the recovery elements `encode_low` computes, any set of received positions with at least `original_count` members, and any contents of the decoder's other work positions. With the erasure logarithms computed as `rate_low::with_erasures` does (`locator_direct` for a domain of at most 32 positions, else the indicator of the known positions, `convolve` with the generated kernel and `negate_logs`), `decode_low` leaves the original in every missing original position and, with `compute_recovery`, the recovery element in every missing recovery position. So the result does not depend on which sufficient set was received | `decode_low_restores_erasures` | Safety |

Every claim of this target is safety: `mul_is_polynomial_mul` and the chunk claims state values,
and so do the encoder and MDS claims. `decode_high_restores_erasures` and
`decode_low_restores_erasures` promise that the decoder's work buffer holds each erased shard
afterwards, but `decode_high` and `decode_low` return nothing and have no error path, so the
claims constrain values and promise no successful result.

## Public entrypoints

| Claim | Public entrypoint | Called |
| --- | --- | --- |
| `mul_is_polynomial_mul` | `reed_solomon::engine::tables::mul` | Yes: it is a re-export of `engine::field::mul`, which the claim calls. The claim builds the tables with `new_exp_log`, the initializer of the `LazyLock` behind the public `tables::get_exp_log`, which it does not call. |
| `chunk_mul_is_elementwise` | `<reed_solomon::engine::Scalar as Engine>::mul` | No: `Scalar::new` reads its nibble tables from a `LazyLock` static, and `Scalar` holds `&'static` tables, so a claim cannot build one from tables it computes. |
| `chunk_mul_add_is_elementwise` | `<reed_solomon::engine::Scalar as Engine>::fft` and `ifft` | No: as above, and Aeneas fails on the four-shard borrows of `ShardsRefMut::dist4_mut`. |
| `encode_high_evaluates_codeword_polynomial`, `encode_high_is_linear` | `reed_solomon::rate::HighRateEncoder::encode`; `reed_solomon::Encoder::encode` | No: see below. |
| `decode_high_restores_erasures` | `reed_solomon::rate::HighRateDecoder::decode`; `reed_solomon::Decoder::decode` | No: see below. |
| `encode_low_evaluates_codeword_polynomial`, `encode_low_is_linear` | `reed_solomon::rate::LowRateEncoder::encode`; `reed_solomon::Encoder::encode` | No: see below. |
| `decode_low_restores_erasures` | `reed_solomon::rate::LowRateDecoder::decode`; `reed_solomon::Decoder::decode` | No: see below. |

An extraction of `commonware-cryptography` itself, with the Charon and Aeneas of the merkle
target's fork (`build-5536084`), from a probe that calls `HighRateEncoder::<Naive>::new`,
`add_original_shard`, `encode` and `EncoderResult::recovery`, the same for
`HighRateDecoder`, and `Encoder` and `Decoder`, fails at these points:

- `Rate`, `RateEncoder` and `RateDecoder` name each other through associated types
  (`Rate::RateEncoder`, `RateEncoder::Rate`). Aeneas rejects the group ("Mixed declaration groups
  are not supported"), and with it every implementation of these traits, so no `new`, `encode`
  or `decode` of either rate translates, nor `DefaultRate`.
- `Naive::new` and `Scalar::new` read the tables from `LazyLock` statics (`OnceBox` without
  `std`) whose initializers are function pointers, and the Walsh kernels of the decoders come
  from `OnceLock` statics: "Arrow types are not supported", "Function pointers are not
  supported", and an `OnceLock` constant that Aeneas does not accept.
- `DefaultEngine`, which `Encoder` and `Decoder` use, is a `Box<dyn Engine>` chosen by runtime
  CPU detection among SIMD engines of unsafe intrinsics: "Dynamic trait types are not supported".
- `ShardsRefMut::zero` and the four-shard borrows of the `Scalar` butterflies stop Aeneas with
  an internal error.

Past the extraction, the proofs are about one element per shard. The public coders hand the engine
shards of 64-byte chunks, so they would also need a proof that `EngineWork` does to each element
of the chunks what `formal/environment/model/rate.rs` does to one element (of which the chunk
claims are the multiplying steps), and of the byte layout of `EncoderWork` and `DecoderWork`.

## Lemmas behind the claims

The claims' proofs rest on Lean lemmas about production's functions, which are not claims
because the claims above cover their logic:

- The tables: `fill_exp_log.spec` and `tables.spec` state that `new_exp_log` writes `TableSpec`:
  `exp` lists the powers of `x` as polynomials, `log` inverts it below 65535, `x` has order
  65535, and zero has the logarithm 65535. `mul.spec` states that `mul` multiplies by `x^log_m`,
  and `add_mod.spec` and `sub_mod.spec` that `add_mod` and `sub_mod` add and subtract modulo
  65535. No claim assumes that `GF_POLYNOMIAL` is irreducible or that `x` is primitive.
- The `Scalar` lookups: `mul16_entry.spec` and `mul16.spec`, that the nibble tables multiply like
  `mul`.
- The skew table and the novel basis: `W_eq_shift`, that the polynomial vanishing on the span of
  the first `m` basis elements is `x >> m`, and `new_skew.spec`, that the skew table holds the
  logarithms of those values at the offsets of the transform's blocks.
- The transforms: `fft.spec` and `ifft.spec`, that the schedules of `Scalar` evaluate and
  interpolate in the novel basis on one element per shard, and `formal_derivative.spec`, that the
  formal derivative schedule leaves the polynomial plus its derivative.
- The erasure locator: `convolve.spec` and `log_walsh.spec`, that `convolve` with the generated
  kernel leaves the sum of the logarithms of `i ^ j` over the erased `j`, and the lemmas of
  `LocatorLow.lean` and `DecodeHigh.lean` that turn it into the locator and its derivative.

## How the proofs go

The claims quantify over every input: 2^16 elements and logarithms, and every chunk of 64 bytes.
The tables have 2^16 entries, so the proofs do not evaluate them. Lean proves loop invariants of
the extracted generators against the algebraic definition:

- [`Clone.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Clone.lean): a claim copies a vector of its input with
  `clone` before handing it to production, which takes it by value; this file proves that the
  copy is the vector, so every proof starts from the claim's input as it is.
- [`Bits.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Bits.lean), pure mathematics on bit strings:
  multiplication by `x`, XOR-linear maps, the product of two polynomials, that
  `x^16 = x^5 + x^3 + x^2 + 1`, and that the order of `x` is 65535. The order needs `x^65535 = 1`
  and `x^(65535/p) != 1` for the primes `p` of `65535 = 3 * 5 * 17 * 257`; the kernel checks them
  on a list of 256 checkpoints `x^(257 j)`, each 257 steps from the last. Nothing uses
  `native_decide`.
- [`Reference.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Reference.lean) relates the Rust reference
  functions to those definitions.
- [`Tables.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Tables.lean) proves what `fill_exp_log` writes
  (`TableSpec`), for any initial contents of the tables.
- [`Field.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Field.lean) proves `mul.spec`, `add_mod.spec`,
  `sub_mod.spec` and `mul_is_polynomial_mul`. [`Scalar.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Scalar.lean)
  and [`Chunk.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Chunk.lean) prove the nibble lookups and the chunk
  claims.
- [`Algebra.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Algebra.lean) defines the product `gmul` of two
  elements in Cantor coordinates and proves the field laws, that production's `mul` is `gmul` by
  the element with the given logarithm, and that `y^2 + y` is `y >> 1`.
  [`GF.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/GF.lean) packages the laws as a Mathlib `Field`.
- [`Subspace.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Subspace.lean) proves `W_eq_shift` by induction on
  `m`: the span of `m + 1` basis elements is two cosets of the span of `m`, so
  `W_(m+1)(x) = W_m(x) W_m(x + b_m) = W_m(x)^2 + W_m(x)`.
- [`Skew.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Skew.lean) proves `new_skew.spec` from loop invariants
  of `fill_skew`: at layer `m` the generator's working array holds `1 << (i + 1 - m)` at index
  `i >= m`, and different layers write different entries.
- [`Transform.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Transform.lean) proves `fft.spec` and `ifft.spec`
  for the generic schedule of `engine/transform.rs` on the shards of
  `formal/environment/model/elements.rs`: [`Novel.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Novel.lean) gives
  the butterfly identities of the basis, `new_skew.spec` gives the coefficient of each block, and
  the loop invariant of a pass is that every block of the current size that starts below
  `truncated_size` holds the coefficients, on its own points, of the polynomial of the whole block
  (for `ifft`: of the polynomial with the block's input values, with blocks from `truncated_size`
  on still zero). [`TransformClaims.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/TransformClaims.lean) relates
  the reference `novel_basis_eval` to `novEval`.
- [`Fwht.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Fwht.lean) proves `convolve.spec` and `log_walsh.spec`.
  Loop invariants show that `fwht` on `2^k` entries, read modulo 65535, is the schedule of layers
  that [`Walsh.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Walsh.lean) proves equal to the Walsh-Hadamard
  transform when the entries from `m_truncated` on are zero, that `scale` multiplies entry by
  entry, and that `fill_log_walsh` writes `2^(16-k)` times the transform of the logarithm table
  with zero at zero (`rotate_right` by `k` divides by `2^k` modulo 65535).
  [`Locator.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Locator.lean) turns the pipeline into the
  XOR-convolution with the logarithms, and
  [`LocatorField.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/LocatorField.lean) turns a sum of logarithms
  into a product in the field.
- [`Derivative.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Derivative.lean) proves `formal_derivative.spec`
  for the generic schedule of `engine/transform.rs` on the shards of
  `formal/environment/model/elements.rs`. The invariant is the state after passes `1..=m` of the
  reference schedule: coefficient `k` has received the clear bits `b` with
  `k / 2^b < m / 2^b`. A leaf of four shards runs three passes at once, and `i & !(i - 1)` is the
  lowest set bit of `i`. With
  [`NovelDerivative.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/NovelDerivative.lean) the result is the
  polynomial plus its derivative (`nov_derivative_add`), and the derivative at a root
  (`novEval_derivative_at_root`). `formal_derivative.spec_from` covers a start at any multiple
  of four, given that the shards hold the state after the passes below it.
- [`LowBase.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/LowBase.lean) specifies the work buffer of
  `formal/environment/model/rate.rs` (zero, clear, multiply, copy and the transforms on one element
  per shard), the received flags and `next_power_of_two`.
  [`EncodeLow.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/EncodeLow.lean) proves
  `encode_low_evaluates_codeword_polynomial` and `encode_low_is_linear`: `encode_low.spec`
  follows the schedule (one IFFT at offset zero, copies of the coefficients, one FFT per chunk at
  the chunk's offset). Linearity follows from the uniqueness of interpolation.
- [`LocatorLow.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/LocatorLow.lean) proves that both paths of the
  low-rate erasure locator leave the logarithm of the product of `i ^ j` over the erased
  positions `j` other than `i`, where the erased positions are all those of the transform that
  are not known. Production sums the logarithms over the known positions and negates:
  the product of `i ^ j` over all other points `j` of a subspace is the derivative of its
  subspace polynomial, which is one (`locProd_range`, `locProd_compl`).
- [`DecodeLow.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/DecodeLow.lean) proves
  `decode_low_restores_erasures`. With `f` the codeword polynomial and `e` the locator of the
  erased positions, the scaled shards and the zeros are the values of `f e` at every point of the
  transform: the padding of the originals is known and `f` vanishes there, and every other zeroed
  position is erased. The degree of `f e` is below the transform size because at least
  `original_count` positions are received (`decode_degree`), so the IFFT returns its
  coefficients, the formal derivative and the FFT give `f e'` at the erased positions
  (`decode_transform`), and the last multiplication divides by `e'` (`decode_low.spec`).
- [`HighCodeword.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/HighCodeword.lean) is the mathematics of the
  high rate: the codeword polynomial exists and is unique (`IsCodeword`, `codeword_exists`,
  `codeword_unique`). On each chunk of `chunk_size` points a polynomial agrees with one of
  `chunk_size` coefficients, and the sum of these coefficients over all chunks is the top chunk
  of the polynomial's coefficients ([`HighRate.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/HighRate.lean)).
  The codeword polynomial has degree below the last chunk, so its coefficients on the recovery
  chunk are the XOR of its coefficients on the chunks of originals (`encode_math`).
  `decode_math` is the value the decoder's transforms leave at an erased point.
- [`EncodeHigh.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/EncodeHigh.lean) specifies the work buffer of
  `formal/environment/model/rate.rs` and `next_power_of_two`, and proves
  `encode_high_evaluates_codeword_polynomial` and `encode_high_is_linear`: `encode_high.spec`
  follows the schedule (one IFFT per chunk of originals at the chunk's points, XORed into the
  first chunk, and one FFT at the recovery points). Linearity follows from the uniqueness of
  the codeword polynomial.
- [`DecodeHigh.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/DecodeHigh.lean) proves
  `decode_high_restores_erasures`. `locator_high_sum` says that the decoder's pipeline leaves
  the logarithm of the product of `i ^ j` over the erased positions `j` other than `i`. With `f`
  the codeword polynomial and `e` the locator of the erased positions, the scaled shards and the
  zeros are the values of `f e` at every point of the transform: the padding of the recovery
  chunk is erased, and `f` vanishes from the end of the originals on. At most `chunk_size`
  positions are erased when `original_count` shards are received, so the degree of `f e` is
  below the transform size, the IFFT returns its coefficients, the formal derivative and the FFT
  give `f e'` at the erased positions (`decode_domain.spec`), and the last multiplication
  divides by `e'` (`decode_high.spec`).

## Production's tables and engines

The extraction covers `tables.rs`, not the glue around it. The tests in
[`formal/tests.rs`](tests.rs) run every claim on production's functions, on edge
values, random values and inputs chosen by `minifuzz`, and check that the public `Scalar` engine
multiplies chunks as `mul16_chunk` does. `skew_table_holds_shifted_offsets` checks every entry
of the lazily initialized skew table against what `new_skew.spec` proves of `new_skew`, the
function that fills it, and `walsh_kernels_are_generated` the Walsh kernels against
`new_log_walsh`. These are tests, not proofs. Existing tests tie the rest of production to the
proved functions:

- `reed_solomon::fuzz::tests::log_tables_match_independent_field_multiplication` compares the
  lazily initialized tables with an independent multiplication for every logarithm.
- `reed_solomon::fuzz::tests::engines_match_naive_on_field_and_log_edges`,
  `engines_match_naive_on_offset_truncated_and_skewed_transforms`,
  `rate_engines_match_naive_with_partial_chunks_and_mixed_erasures`, `minifuzz_rate_matches_naive`
  and the fuzz targets `reed_solomon_engine` and `reed_solomon_rate` compare every engine the
  host supports, including the SIMD engines, with `Naive`, whose multiplication is `mul` on each
  element.

## What is not proved

| Gap | Why |
| --- | --- |
| The public encoders and decoders: `Encoder`, `Decoder`, `HighRateEncoder`, `HighRateDecoder`, `LowRateEncoder`, `LowRateDecoder` and `DefaultRate` (`wrappers.rs`, `rate/rate_high.rs`, `rate/rate_low.rs`, `rate/rate_default.rs`, `plan.rs`). No claim calls them. | Aeneas rejects the rate traits, the engines' constructors and `DefaultEngine` ([public entrypoints](#public-entrypoints)). The encoder and MDS claims are proved for the schedules of `rate/schedule.rs` on one element per shard. Only tested (`rates_agree_on_elements_and_shards`, `rates_agree_on_the_whole_field`): that `EngineWork` does to each element of the chunks what the model does, the shard layout of `EncoderWork` and `DecoderWork` (last-chunk encoding, the reset of the buffers to the work counts that the claims take from the same functions of `rate/schedule.rs`, the early return when every original is received, the `NotEnoughShards` check), `with_erasures`, `eval_erasures` and `eval_locator` with the kernel statics, a `Plan` as the source of the logarithms, the choice of rate by `DefaultRate`, and position independence of the encoding on chunks. `decode_low_restores_erasures` puts no shard in the padding positions and lets the flags there be anything, as the schedule does not read them; `decode_high_restores_erasures` also holds when every original is received, where production returns early without decoding. The claims state the codeword through its polynomial: that every list of originals has one is a Lean theorem (`codeword_exists`), not a Rust claim. |
| The public engines' `Engine::mul`, `Engine::fft` and `Engine::ifft` (`Naive`, `Scalar`). No claim calls them. | `Naive::new` and `Scalar::new` read `LazyLock` statics, and `ShardsRefMut` stops Aeneas ([public entrypoints](#public-entrypoints)). `chunk_mul_is_elementwise` and `chunk_mul_add_is_elementwise` prove the per-chunk primitives of `Scalar`; that `Scalar::mul` runs `mul16_chunk` on each chunk is tested (`scalar_engine_uses_the_proved_chunk_multiplication`). `fft.spec` and `ifft.spec` are proved for the schedule of `Scalar` on one element per shard; that the chunks of `Scalar` and `Naive` do to each of their elements what that model does is tested (`transforms_agree_on_elements_and_chunks`). The radix-2 schedule of `Naive` (`fft_radix2`, `ifft_radix2`) is extracted and has no lemma. `Engine::fft` does not require `skew_delta` to be a multiple of `size`; `fft.spec` does. |
| The public `tables::get_exp_log`, `get_skew`, `get_mul16`, `get_log_walsh` and the other lazily initialized statics of `tables.rs`, and the loop of `initialize_mul16` over all multipliers. | Aeneas does not translate the statics, whose initializers are function pointers. They hold what the proved builders `new_exp_log`, `new_skew`, `new_log_walsh` and `mul16_entry` return; tested (`skew_table_holds_shifted_offsets`, `walsh_kernels_are_generated`, `log_tables_match_independent_field_multiplication`). |
| `engine::utils::eval_poly`, `Engine::eval_poly`, `utils::eval_poly_short` and `rate::eval_locator`. | Glue around `convolve`, whose `convolve.spec` the decoder claims use: `eval_locator` picks `eval_poly` for 65536 positions and `eval_poly_short` otherwise, and each calls `convolve` with a kernel behind a static. Tested by `walsh_kernels_are_generated` and `convolve_is_eval_poly`. |
| The `Mul128` and GFNI tables. | No claim. |
| `formal_derivative` on chunks and its AVX-512 leaf. | `formal_derivative.spec` is proved for the schedule of `engine/transform.rs` on one element per shard. That the engines' chunks do to each of their elements what that model does is tested by `formal_derivative_agrees_on_elements_and_chunks`. With AVX-512 a leaf of sixteen shards, not extracted, runs the first passes and the proved schedule starts after them: `reed_solomon::fuzz` compares it with the reference passes, and `formal_derivative.spec_from` states what the schedule needs from it. |
| `ShardsRefMut`, `utils::xor` and the engines' implementations of the traits of `engine/transform.rs` on chunks. | They iterate over slices of chunks through iterators and split borrows, which Aeneas does not translate as written. |
| The `Avx2`, `Avx512` and `Neon` engines, and the CPU detection of `DefaultEngine`. | Unsafe intrinsics and dynamic dispatch cannot be extracted. The differential tests above compare the SIMD engines with `Naive`. |
