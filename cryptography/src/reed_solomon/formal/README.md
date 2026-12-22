# Reed-Solomon codec, proved in Lean

The Reed-Solomon codec of [`cryptography/src/reed_solomon`](..) works over GF(2^16). The claims
prove that its public coders of each rate, `HighRateEncoder`, `HighRateDecoder`, `LowRateEncoder` and
`LowRateDecoder` with the `Scalar` engine, restore the original shards byte for byte from any
sufficient set of shards, and that the recovery shards are the values of the codeword polynomials.
They come in two layers:

- **Claims about production** call its public API: `mul_is_polynomial_mul` the field product
  `tables::mul` on the tables of `tables::get_exp_log`, `scalar_mul_is_elementwise` the engine's
  `Engine::mul`, and `high_rate_encoder_matches_schedule`, `low_rate_encoder_matches_schedule`,
  `high_rate_restores_originals` and `low_rate_restores_originals` the coders on shards of bytes.
- **Claims about a model** state the algebra on shards of one field element. The model is the
  schedules, table builders and Walsh convolution of
  [`formal/environment/model`](environment/model), written with loops over indices. Production does
  not run it. The two `*_matches_schedule` claims prove that production's encoders compute what the
  model's do on every element of their shards.

Production is extracted as it ships. Below the claims lie these files of `commonware-cryptography`:

- [`engine/tables.rs`](../engine/tables.rs): `mul`, the initializers of the tables, and the `LazyLock`
  and `OnceLock` statics that hold them.
- [`engine/engine_scalar.rs`](../engine/engine_scalar.rs): `Scalar` with its `fft`, `ifft` and `mul`.
- [`engine/fwht.rs`](../engine/fwht.rs) and [`engine/utils.rs`](../engine/utils.rs): the Walsh
  transform, `eval_poly`, `xor_within` and `formal_derivative`.
- [`engine/shards.rs`](../engine/shards.rs): `Shards` and the split borrows of `ShardsRefMut`.
- [`rate/rate_high.rs`](../rate/rate_high.rs), [`rate/rate_low.rs`](../rate/rate_low.rs),
  [`rate/encoder_work.rs`](../rate/encoder_work.rs) and
  [`rate/decoder_work.rs`](../rate/decoder_work.rs): the coders of both rates, their erasure locators
  and their work buffers.

`Encoder`, `Decoder` and the SIMD engines are not proved: see [what is not
proved](#what-is-not-proved). [`formal/README.md`](../../../../formal/README.md) describes the method.

## What an auditor reads

Only Rust. Everything added to verify the codec lives in one module beside it,
[`reed_solomon/formal.rs`](../formal.rs), compiled only for tests, the `fuzz` feature and
`cfg(lawful)`, which cargo lawful sets:

- [`formal/claims.rs`](claims.rs): the claims. An auditor reads all of it. Each claim takes the struct
  of [`formal/claims/inputs.rs`](claims/inputs.rs) named for it, which holds what the claim quantifies
  over as owned values; an auditor reads all of it too. The claims take no environment.
- [`formal/environment/model/reference.rs`](environment/model/reference.rs): the textbook definitions,
  so an auditor reads all of it. `times_x` multiplies a polynomial by `x` and `polynomial_mul`
  multiplies two polynomials over GF(2) modulo `GF_POLYNOMIAL` by shifting and reducing, without
  tables. `cantor_to_polynomial` gives the polynomial an element stands for: production stores an
  element as its coordinates in `CANTOR_BASIS`. `product` multiplies two elements with production's
  `mul`, and `novel_basis_eval` evaluates a polynomial given by its coefficients in the novel basis of
  the additive FFT, whose polynomial `j` is the product of `x >> i` over the set bits `i` of `j`.
  For the low rate, `is_codeword_polynomial_low` checks that a list of `chunk_size` coefficients in
  the novel basis has the originals as its values at the points below `original_count` and zero up to
  `chunk_size`, and `received_count_low` counts the received shard positions.
  For the high rate, `is_codeword_polynomial_high` checks that a list of `size - chunk_size`
  coefficients in the novel basis has original `j` as its value at the point `chunk_size + j` and zero
  at the points from the end of the originals up to `size`, and `received_count_high` counts the
  received shard positions.
- The model that the element-wise claims run. An auditor of `*_restores_originals`, whose statement
  names only shards of bytes, needs of it the supported counts and the work counts of
  `schedule.rs`. An auditor of the other claims reads all of it:
  - [`model/schedule.rs`](environment/model/schedule.rs): the supported counts and work counts, the
    schedules of the encoders and decoders of both rates (`encode_high`, `decode_high`, `encode_low`,
    `decode_low`), the erasure indicators and `locator_direct`, over the traits `Work` and
    `Received`.
  - [`model/transform.rs`](environment/model/transform.rs): the schedules of `fft`, `ifft` and
    `formal_derivative`.
  - [`model/tables.rs`](environment/model/tables.rs): the table builders `new_exp_log`, `new_skew` and
    `mul16_entry`, the chunk operations `mul16_chunk` and `mul16_add_chunk`, and the layout `element`
    of a chunk (element `i` has its low byte at byte `i` and its high byte at byte `i + 32`).
  - [`model/fwht.rs`](environment/model/fwht.rs): the convolution `convolve` of the erasure locators
    and the builder `new_log_walsh` of its kernels, on production's Walsh transform `fwht`.
  - [`model/elements.rs`](environment/model/elements.rs) and
    [`model/rate.rs`](environment/model/rate.rs): shards of one field element each, multiplied by
    production's `mul`, on which the claims run the schedules.
- [`formal/environment/codec.rs`](environment/codec.rs): runs the public coders on shards of bytes.
  Read `shard_element`, which says which two bytes of a shard are element `k`, and the hypotheses
  `all_of_size`, `shard_size_fits` and `count_received`. The rest needs little review: it creates a
  coder, adds the shards, and copies the result.
- [`formal/environment/harness.rs`](environment/harness.rs): copies and places elements for the claims
  about the model. For the low-rate decoder it puts the received shards at their positions
  (`place_received_low`) and computes the erasure locator by the path that the size of the domain
  selects (`erasures_low`). For the high-rate decoder `place_received_high` places the received
  shards. `xor_elements_high` and `xor_elements_low` are the XOR of two lists. It needs little review.
- [`formal/fuzz.rs`](fuzz.rs): `Claim`, with one variant per input struct, and `check`, which runs the
  claim of a variant. `engine_claims` and `rate_claims` draw inputs of bounded size and build the
  codeword polynomials of the claims about the model (`high_coefficients`, `low_coefficients`). The
  fuzz targets `reed_solomon_engine` and `reed_solomon_rate` run them through `fuzz_engine_claims` and
  `fuzz_rate_claims`. It is read as tests.
- [`formal/tests.rs`](tests.rs): the tests described in
  [tests against production](#tests-against-production), and `claims_hold_minifuzz`, which runs
  `fuzz.rs` on inputs `minifuzz` chooses.

## What is proved

### Claims about production

These claims call production's functions.

| Property | Claims | Kind |
| --- | --- | --- |
| Any sufficient set of shards gives back the original bytes. For every list of originals, recovery count and shard size that the encoder accepts and whose decoder's work buffer fits in an allocation, and every subset of the originals and of the recovery shards that the encoder of the rate computes: with at least as many shards as originals, the decoder of the rate succeeds and its result holds every missing original, byte for byte. With fewer it returns an error. It reports that there is nothing to restore only if every original was received | `high_rate_restores_originals`, `low_rate_restores_originals` | Safety and liveness |
| The encoder of each rate runs the model's schedule on every element. For supported counts and shards of one even, nonzero size whose work buffer fits in an allocation, creating the encoder, adding the originals and encoding succeeds, and element `k` of recovery shard `i` is what `encode_high` (`encode_low`) computes on element `k` of each original | `high_rate_encoder_matches_schedule`, `low_rate_encoder_matches_schedule` | Safety and liveness |
| `mul(a, log_m)` is the product of the polynomials of `a` and of the element `exp[log_m]`, modulo `GF_POLYNOMIAL`, for every `a` and every `log_m` including the two encodings `0` and `65535` of one, on the tables of `get_exp_log` | `mul_is_polynomial_mul` | Safety |
| `Engine::mul` of `Scalar` multiplies every element of its chunks: element `i` of chunk `c` becomes `mul` of that element, whatever the other elements are | `scalar_mul_is_elementwise` | Safety |

### Claims about the model's encoders, which production is proved to match

`high_rate_encoder_matches_schedule` and `low_rate_encoder_matches_schedule` carry these claims to
every element of the shards of `HighRateEncoder` and `LowRateEncoder`.

| Property | Claims | Kind |
| --- | --- | --- |
| The high-rate encoder evaluates the codeword polynomial. For counts that the model's `high_supports` accepts, written as `HighRate::supports` is (both at least one, and `chunk_size + original_count <= 65536` with `chunk_size` the power of two with `chunk_size / 2 < recovery_count <= chunk_size`), let `size` be `chunk_size + original_count` rounded up to a power of two. The codeword polynomial is the polynomial of degree below `size - chunk_size` whose value at the point `chunk_size + j` is original `j` and which is zero at the points from `chunk_size + original_count` up to `size`. For every list of `size - chunk_size` coefficients in the novel basis with those values, `encode_high` leaves in shard `i` below `recovery_count` the value of that polynomial at the point `i`, whatever the work buffer holds after the originals. There is exactly one such polynomial (Lean: `codeword_exists`, `codeword_unique` of `HighCodeword.lean`), so the claim is not vacuous and names one codeword | `encode_high_evaluates_codeword_polynomial` | Safety |
| The high-rate encoder is linear: the recovery elements of the XOR of two inputs are the XOR of their recovery elements | `encode_high_is_linear` | Safety |
| The low-rate encoder evaluates the codeword polynomial. For counts that the model's `low_supports` accepts, written as `LowRate::supports` is (both at least one, and `chunk_size + recovery_count <= 65536` with `chunk_size` the power of two with `chunk_size / 2 < original_count <= chunk_size`), the codeword polynomial is the polynomial of degree below `chunk_size` whose value at the point `j` is original `j` and which is zero at the points from `original_count` up to `chunk_size`. For every list of `chunk_size` coefficients in the novel basis with those values, `encode_low` leaves in shard `i` below `recovery_count` the value of that polynomial at the point `chunk_size + i`. There is exactly one such polynomial (Lean: `codeword_exists`, `codeword_unique`), so the claim is not vacuous and names one codeword | `encode_low_evaluates_codeword_polynomial` | Safety |
| The low-rate encoder is linear: the recovery elements of the XOR of two inputs are the XOR of their recovery elements | `encode_low_is_linear` | Safety |

### Claims that hold for the model only

No claim proves that production matches the model's decoders and chunk operations. For
production, `high_rate_restores_originals` and `low_rate_restores_originals` state that decoding
restores the originals, and `scalar_mul_is_elementwise` what `chunk_mul_is_elementwise` states, all
without the model. That restored recovery shards are right is only tested on production.
`mul16_add_chunk` stands for no public function: it is a step inside the butterflies of the engines.

| Property | Claims | Kind |
| --- | --- | --- |
| Position independence of the chunk operations. Element `i` of `mul16_chunk` is `mul` of element `i`, and element `i` of `mul16_add_chunk` is element `i` of `x` plus `mul` of element `i` of `y`, whatever the other 31 elements of the chunk are | `chunk_mul_is_elementwise`, `chunk_mul_add_is_elementwise` | Safety |
| MDS recovery for the high rate, on one element per shard. Take the codeword of `encode_high_evaluates_codeword_polynomial` with the recovery elements `encode_high` computes, any set of received positions with at least `original_count` members, and any contents of the decoder's other work positions. With the erasure logarithms of the model's locator (the indicator of the erased positions, which are the missing shards and the padding between `recovery_count` and `chunk_size`, and `convolve` with the kernel generated for `size` positions), `decode_high` leaves the original in every missing original position and, with `compute_recovery`, the recovery element in every missing recovery position. So the result does not depend on which sufficient set was received | `decode_high_restores_erasures` | Safety |
| MDS recovery for the low rate, on one element per shard. Take the codeword of `encode_low_evaluates_codeword_polynomial` with the recovery elements `encode_low` computes, any set of received positions with at least `original_count` members, and any contents of the decoder's other work positions. With the erasure logarithms of the model's locator (`locator_direct` for a domain of at most 32 positions, else the indicator of the known positions, `convolve` with the generated kernel and `negate_logs`), `decode_low` leaves the original in every missing original position and, with `compute_recovery`, the recovery element in every missing recovery position. So the result does not depend on which sufficient set was received | `decode_low_restores_erasures` | Safety |

The claims about the coders are also liveness because they promise that production succeeds.
`decode_high_restores_erasures` and `decode_low_restores_erasures` are safety: the model's schedules
return nothing and have no error path, so the claims constrain values and promise no successful
result.

`high_rate_encoder_matches_schedule` and `encode_high_evaluates_codeword_polynomial` together fix the
recovery shards of `HighRateEncoder`: element `k` of recovery shard `i` is the value at the point `i`
of the codeword polynomial of element `k` of the originals. The low rate is the same, at the point
`chunk_size + i`.

## What the proofs assume

Besides the trusted base of [the guide](../../../../formal/README.md), the claims about production rest
on these audited assumptions, which come from the options in
[`lawful.toml`](../../../../lawful.toml) and from the toolchain:

| Assumption | Where it enters |
| --- | --- |
| The crate `fixedbitset` behaves like its model in [aeneas-models](https://github.com/vicsn/aeneas-models/tree/main/models/fixedbitset), a vector of booleans. | The decoders record the received positions in a `FixedBitSet`. A differential test in `aeneas-models` compares the model with the crate. |
| The initializers of the `LazyLock` and `OnceLock` statics are deterministic and have no effect but their result, so reading a static is running its initializer. | Charon replaces a `LazyLock` by the value of its initializer, and Aeneas models a read of an empty `OnceLock` as computing the value again. The initializers in `tables.rs` read only constants and other tables. |
| The implementations of `zip` and `enumerate` that the standard library specializes behave like the generic ones, and an iterator that overrides a default method of `Iterator` does what the default does. | `--inline-mut` gives Charon the generic bodies in the loops over mutable chunks. |

`--dissolve-traits` turns the methods of `Rate`, `RateEncoder` and `RateDecoder` into plain functions,
because these traits name each other through associated types, which Aeneas rejects. Charon reports an
error if a function that is generic over one of them remains.

## Lemmas behind the claims

The claims' proofs rest on Lean lemmas, which are not claims because the claims above cover their
logic:

- The tables: `fill_exp_log.spec` and `tables.spec` state that `new_exp_log` writes `TableSpec`:
  `exp` lists the powers of `x` as polynomials, `log` inverts it below 65535, `x` has order 65535, and
  zero has the logarithm 65535. `ProdTables` states that production's getters return the tables of
  the model's builders. `mul.spec` states that `mul` multiplies by `x^log_m`, and `add_mod.spec` and
  `sub_mod.spec` that `add_mod` and `sub_mod` add and subtract modulo 65535. No claim assumes that
  `GF_POLYNOMIAL` is irreducible or that `x` is primitive.
- The nibble lookups: `mul16_entry.spec` and `mul16.spec`, that they multiply like `mul`.
- The skew table and the novel basis: `W_eq_shift`, that the polynomial vanishing on the span of
  the first `m` basis elements is `x >> m`, and `new_skew.spec`, that the skew table holds the
  logarithms of those values at the offsets of the transform's blocks.
- The transforms: `fft.spec` and `ifft.spec`, that the model's schedules evaluate and interpolate in
  the novel basis, and `formal_derivative.spec`, that the formal derivative leaves the polynomial plus
  its derivative. `fft.lanes`, `ifft.lanes` and `formal_derivative.lanes`, that production does this to
  every element of its chunks.
- The erasure locator: `convolve.spec` and `log_walsh.spec`, that `convolve` with the generated
  kernel leaves the sum of the logarithms of `i ^ j` over the erased `j`, and the lemmas of
  `LocatorLow.lean` and `DecodeHigh.lean` that turn it into the locator and its derivative.

## How the proofs go

The claims quantify over every input: 2^16 elements and logarithms, and every chunk of 64 bytes.
The tables have 2^16 entries, so the proofs do not evaluate them. Lean proves loop invariants of
the extracted builders against the algebraic definition:

- [`Clone.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Clone.lean): a claim copies a vector of its input with
  `clone` before running a schedule on it, which takes it by value; this file proves that the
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
  `sub_mod.spec` and the field product. [`Scalar.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Scalar.lean)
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
  for the schedules of `formal/environment/model/transform.rs` on the shards of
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
  for the schedules of `formal/environment/model/transform.rs` on the shards of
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

The files under [`Production`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Production) carry these results to
production's bytes:

- [`Lanes.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Production/Lanes.lean) reads `n` shards of `w` chunks as
  `32 * w` lanes: lane `k` is element `k` of every shard. The engine acts on every lane on its own.
- [`Tables.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Production/Tables.lean) collects what the table getters
  return, from `ExpLog.lean`, `Skew.lean`, `Mul16.lean` and `Walsh.lean`: the tables of the model's
  builders. `Walsh.lean` also proves that `eval_poly` and `eval_poly_short` are the model's
  `convolve`.
- [`EngineSpecs.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Production/EngineSpecs.lean) lists what every
  operation of `Scalar` and `ShardsRefMut` does to the lanes: what the model's operation of the same
  name does. The proofs are in `Chunks.lean`, `Views.lean`, `ViewOps.lean`, `XorWithin.lean`,
  `Butterflies.lean`, `Fft.lean`, `Ifft.lean` and `FormalDerivative.lean`.
- [`Layout.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Production/Layout.lean) turns the bytes of a shard into
  lanes and back, including a partial last chunk.
- [`EncHigh.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Production/EncHigh.lean) and
  [`EncLow.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Production/EncLow.lean) prove
  `high_rate_encoder_matches_schedule` and `low_rate_encoder_matches_schedule`, on `EncoderWork`
  (`EncWork.lean`).
- [`DecHigh.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Production/DecHigh.lean) and
  [`DecLow.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Production/DecLow.lean) prove
  `high_rate_restores_originals` and `low_rate_restores_originals`. They run the model's decoder on
  every lane of `DecoderWork` (`DecWork.lean`, `DecBits.lean`, `DecBegin.lean`, `DecLoops.lean`,
  `DecChain.lean`), with the erasure locators of production (`DecLocator.lean`), and apply the
  theorems about the model (`DecCore.lean`).
- [`ScalarMul.lean`](https://github.com/vicsn/aeneas-models/tree/main/proofs/CommonwareCryptography/ReedSolomon/Production/ScalarMul.lean) proves
  `mul_is_polynomial_mul` and `scalar_mul_is_elementwise`.

## Tests against production

The tests in [`formal/tests.rs`](tests.rs) run every claim on edge values, random values and inputs
chosen by `minifuzz`. These are tests, not proofs:

- `rates_agree_on_elements_and_shards` and `rates_agree_on_the_whole_field` compare the coders of both
  rates, restored recovery shards included, with the model on every element, for every engine the
  host supports.
- `transforms_agree_on_elements_and_chunks` and `formal_derivative_agrees_on_elements_and_chunks` do
  the same for the transforms of `Scalar` and `Naive` and for `formal_derivative`.
- `tables_are_generated`, `skew_table_holds_shifted_offsets`, `walsh_kernels_are_generated` and
  `convolve_is_eval_poly` compare production's tables and polynomial evaluation with the model's.

Tests outside the formal module cover what no claim reaches:

- `reed_solomon::fuzz::tests::engines_match_naive_on_field_and_log_edges`,
  `engines_match_naive_on_offset_truncated_and_skewed_transforms`,
  `rate_engines_match_naive_with_partial_chunks_and_mixed_erasures`, `minifuzz_rate_matches_naive`
  and the fuzz targets `reed_solomon_engine` and `reed_solomon_rate` compare every engine the
  host supports, including the SIMD engines, with `Naive`, whose multiplication is `mul` on each
  element.
- `reed_solomon::fuzz::tests::log_tables_match_independent_field_multiplication` compares the
  logarithm tables with an independent multiplication for every logarithm.

## What is not proved

| Gap | Why |
| --- | --- |
| The `Avx2`, `Avx512` and `Neon` engines and the GFNI tables. | Unsafe intrinsics are not extracted. Only tested, against `Naive`. |
| `DefaultEngine`, and so `Encoder`, `Decoder` and `DefaultRate` (`wrappers.rs`, `rate/rate_default.rs`). | `DefaultEngine` is a `Box<dyn Engine>` that CPU detection chooses among the SIMD engines. The choice of the rate is not extracted either. Only tested. |
| The `Naive` engine. | No claim. Only tested. |
| A decode with a precomputed `Plan` (`plan.rs`, the `plan` argument of `decode_impl`). | `decode_impl` is extracted with the argument, but the claims call `decode`, which passes none. `Plan::new` is not extracted. Only tested. |
| Restored recovery shards as bytes: what `decode` with `compute_recovery` and `RecoveryDecoderResult::recovery` return. | `high_rate_restores_originals` and `low_rate_restores_originals` hold for both values of `compute_recovery` but compare originals only. On one element per shard, `decode_high_restores_erasures` and `decode_low_restores_erasures` prove it for the model. On bytes it is only tested. |
| The AVX-512 leaf of `formal_derivative`, for every engine, `Scalar` included. | On a CPU with AVX-512F and GFNI, `formal_derivative` runs it on blocks of 16 shards of at least 512 bytes whose padded size is not a multiple of 4 KiB. It is not extracted, so there the claims about the decoders do not cover the code that runs. `reed_solomon::fuzz` compares it with the reference passes. |
| The `Mul128` table. | No claim. |
| Using a coder more than once: `reset`, `into_parts`, a work buffer passed to `new`, and a second round of shards. | The claims create a coder, add each shard once in ascending order and run it once. Only tested. |
| Calls the coders reject: unsupported counts, sizes that are zero, odd or too large, repeated or misplaced indices. | The claims say nothing there, apart from a decode with too few shards. Only tested. |
| The build without the feature `std`, whose statics are `OnceBox`. | Cargo lawful extracts the default features. |
| That every list of originals has a codeword polynomial. | It is a Lean theorem (`codeword_exists`), not a Rust claim. The claims about the model state the codeword through its polynomial. |
