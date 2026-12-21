//! The claims: each function returns `true` on every input.
//!
//! An element of the field is a `u16` of coordinates in the Cantor basis, and
//! [`cantor_to_polynomial`] gives the polynomial over GF(2) it stands for. Production multiplies
//! an element by the element with a given logarithm, so the claims quantify over logarithms:
//! every element but zero has one (`TableSpec` in Lean).
//!
//! Each claim names the public entrypoint of `commonware_cryptography::reed_solomon` it is about.
//! Only `mul_is_polynomial_mul` calls its entrypoint, `engine::tables::mul`: the others say
//! why theirs is not called, and the README lists those gaps under "What is not proved".
//!
//! Each claim takes the struct of [`inputs`] named for it, and its doc comment names the fields
//! of that struct in backticks.

#[path = "claims/inputs.rs"]
pub mod inputs;

use super::{
    super::{
        engine::{
            GfElement, SHARD_CHUNK_BYTES, element,
            engine_scalar::{mul16_add_chunk, mul16_chunk},
            tables::{mul, mul16_entry, new_exp_log, new_skew},
            fwht::{convolve, new_log_walsh},
        },
        rate::schedule::{
            Received as _, decode_high, decode_low, encode_high, encode_low,
            high_decoder_work_count, high_encoder_work_count, high_supports, indicator_high,
            low_decoder_work_count, low_encoder_work_count, low_supports, next_power_of_two,
        },
    },
    environment::{
        harness::{
            erasures_low, place_received_high, place_received_low, xor_elements_high,
            xor_elements_low,
        },
        model::{
            rate::{ElementWork, Flags},
            reference::{
                cantor_to_polynomial, is_codeword_polynomial_high, is_codeword_polynomial_low,
                novel_basis_eval, polynomial_mul, received_count_high, received_count_low,
            },
        },
    },
};

/// **`mul` is the field product.** (Safety.) For every element `a` and every logarithm `log_m`,
/// including `0` and `GF_MODULUS`, which both name one, the polynomial of `mul(a, log_m)` is the
/// product modulo `GF_POLYNOMIAL` of the polynomials of `a` and of `exp[log_m]`. Every engine
/// multiplies through `mul` or through lookups proved equal to it element by element
/// (`chunk_mul_is_elementwise`), so a wrong product here would corrupt recovery shards without
/// any error. It compares production with `polynomial_mul`, which uses no table, and covers zero,
/// which has no logarithm and which `mul` handles apart.
/// It calls `mul` on the tables that `new_exp_log` builds, rather than `engine::tables::get_exp_log`
/// (which keeps them in a `LazyLock` static whose initializer is a function pointer that Aeneas does
/// not translate).
/// Public entrypoint: `reed_solomon::engine::tables::mul`.
/// Depends 36% on trusted code (statement 8%, assumptions 28%, plumbing 0%) of 120 lines.
pub fn mul_is_polynomial_mul(input: &inputs::MulIsPolynomialMul) -> bool {
    let a = input.a;
    let log_m = input.log_m;
    let tables = new_exp_log();
    let m = tables.exp[log_m as usize];
    let product = mul(a, log_m, &tables.exp, &tables.log);
    cantor_to_polynomial(product)
        == polynomial_mul(cantor_to_polynomial(a), cantor_to_polynomial(m))
}

/// **The `Scalar` engine multiplies a chunk element by element.** (Safety.) For every `chunk`,
/// logarithm `log_m` and `i` below `SHARD_CHUNK_BYTES / 2`, element `i` of the result of
/// `mul16_chunk` is `mul` of element `i` of `chunk`, whatever the other elements are. An element is
/// split between byte `i` and byte `i + SHARD_CHUNK_BYTES / 2`, so a layout bug would mix
/// neighbouring elements. This is what lets results about one element per shard apply to this
/// primitive on chunks.
/// `<reed_solomon::engine::Scalar as Engine>::mul` runs `mul16_chunk` on each chunk with the
/// nibble tables of `log_m`, but is not called directly because `Scalar::new` reads those tables
/// from a `LazyLock` static (which Aeneas does not translate) and `Scalar` holds `&'static` tables.
/// Public entrypoint: `reed_solomon::engine::tables::mul`.
/// Depends 11% on trusted code (statement 11%, assumptions 0%, plumbing 0%) of 122 lines.
pub fn chunk_mul_is_elementwise(input: &inputs::ChunkMulIsElementwise) -> bool {
    let chunk = input.chunk;
    let log_m = input.log_m;
    let i = input.i;
    if i >= SHARD_CHUNK_BYTES / 2 {
        true
    } else {
        let tables = new_exp_log();
        let lut = mul16_entry(log_m, &tables.exp, &tables.log);
        let mut product = chunk;
        mul16_chunk(&lut, &mut product);
        element(&product, i) == mul(element(&chunk, i), log_m, &tables.exp, &tables.log)
    }
}

/// **The `Scalar` engine's multiply-and-add works element by element.** (Safety.) For all chunks
/// `x` and `y`, logarithm `log_m` and `i` below `SHARD_CHUNK_BYTES / 2`, element `i` of `x` after
/// `mul16_add_chunk` is element `i` of `x` plus `mul` of element `i` of `y`, whatever the other
/// elements are. It is the butterfly step of the `Scalar` transforms on chunks. As in
/// `chunk_mul_is_elementwise`, the split of each element across two bytes rules out a layout that
/// mixes neighbours.
/// `<reed_solomon::engine::Scalar as Engine>::fft` and `ifft` run `mul16_add_chunk` in their
/// butterflies, but are not called directly for the same `LazyLock`/`&'static` reasons as
/// `chunk_mul_is_elementwise` (and because Aeneas fails on the four-shard borrows of
/// `ShardsRefMut::dist4_mut`).
/// Public entrypoint: `reed_solomon::engine::tables::mul`.
/// Depends 13% on trusted code (statement 13%, assumptions 0%, plumbing 0%) of 128 lines.
pub fn chunk_mul_add_is_elementwise(input: &inputs::ChunkMulAddIsElementwise) -> bool {
    let x = input.x;
    let y = input.y;
    let log_m = input.log_m;
    let i = input.i;
    if i >= SHARD_CHUNK_BYTES / 2 {
        true
    } else {
        let tables = new_exp_log();
        let lut = mul16_entry(log_m, &tables.exp, &tables.log);
        let mut sum = x;
        mul16_add_chunk(&lut, &mut sum, &y);
        let product = mul(element(&y, i), log_m, &tables.exp, &tables.log);
        element(&sum, i) == element(&x, i) ^ product
    }
}

/// **The high-rate encoder evaluates the codeword polynomial.** (Safety.) For counts that
/// production's `high_supports` accepts, which is `HighRate::supports`, production gives the chunk
/// size `chunk_size` (`next_power_of_two` of `recovery_count`) and the number `size` of decoding
/// points (`high_decoder_work_count`). `work` is the encoder's work buffer of
/// `high_encoder_work_count` shards: the originals at `0..original_count`, then anything. For every
/// polynomial of degree below `size - chunk_size`, given by its `coefficients` in the novel basis,
/// whose value at the point `chunk_size + j` is original `j` and which is zero at the points from
/// `chunk_size + original_count` up to `size`: production's `encode_high` leaves in shard `i` below
/// `recovery_count` the value of that polynomial at the point `i`. Stated on one element per shard.
/// It rules out recovery shards that are not values of the codeword, such as a missed chunk of
/// originals or a wrong offset, and garbage after the originals cannot change them. Exactly one
/// such polynomial exists (`codeword_exists` and `codeword_unique` in Lean), so the hypothesis
/// holds for every input and the claim fixes each recovery shard.
/// Public entrypoint: `reed_solomon::rate::HighRateEncoder::encode`, which runs `encode_high` on
/// the shards of `add_original_shard`, and `reed_solomon::Encoder::encode` when `DefaultRate` picks
/// the high rate (not called: Aeneas rejects the rate traits `Rate`, `RateEncoder` and
/// `RateDecoder`, which name each other through associated types, and the engines' constructors,
/// which read `LazyLock` statics of function pointers; and the proofs are about one element per
/// shard, not the 64-byte chunks that `EngineWork` hands the engine).
/// Depends 33% on trusted code (statement 5%, assumptions 28%, plumbing 0%) of 678 lines.
pub fn encode_high_evaluates_codeword_polynomial(
    input: &inputs::EncodeHighEvaluatesCodewordPolynomial,
) -> bool {
    let work = &input.work;
    let original_count = input.original_count;
    let recovery_count = input.recovery_count;
    let coefficients = &input.coefficients;
    let i = input.i;
    let fits = high_supports(original_count, recovery_count)
        && work.len() == high_encoder_work_count(original_count, recovery_count)
        && i < recovery_count;
    if !fits {
        true
    } else {
        let chunk_size = next_power_of_two(recovery_count);
        let size = high_decoder_work_count(original_count, recovery_count);
        let tables = new_exp_log();
        let skew = new_skew(&tables.exp, &tables.log);
        if !is_codeword_polynomial_high(
            coefficients,
            work,
            original_count,
            chunk_size,
            size,
            &tables.exp,
            &tables.log,
        ) {
            true
        } else {
            let mut work = ElementWork::new(work.clone(), &tables, &skew);
            encode_high(&mut work, original_count, recovery_count);
            let x = i as GfElement;
            work.elements.data[i] == novel_basis_eval(coefficients, x, &tables.exp, &tables.log)
        }
    }
}

/// **The high-rate encoder is linear.** (Safety.) For counts that production's `high_supports`
/// accepts, recovery element `i` of the XOR of two work buffers `a` and `b` is the XOR of their
/// recovery elements `i`. Each buffer holds its originals at `0..original_count`, then anything
/// up to production's `high_encoder_work_count` shards. Recovery shards must be linear in the
/// originals for the code to be the linear code
/// that the decoders invert. `encode_high_evaluates_codeword_polynomial` implies it only together
/// with the existence of a codeword polynomial for every input, which is a Lean theorem and not a
/// claim; this claim states linearity on production's outputs with no codeword hypothesis, so an
/// encoder that added a constant or depended on its inputs in any nonlinear way would fail it.
/// Public entrypoint: `reed_solomon::rate::HighRateEncoder::encode` and
/// `reed_solomon::Encoder::encode` (not called: as for
/// `encode_high_evaluates_codeword_polynomial`).
/// Depends 27% on trusted code (statement 4%, assumptions 21%, plumbing 2%) of 614 lines.
pub fn encode_high_is_linear(input: &inputs::EncodeHighIsLinear) -> bool {
    let a = &input.a;
    let b = &input.b;
    let original_count = input.original_count;
    let recovery_count = input.recovery_count;
    let i = input.i;
    let fits = high_supports(original_count, recovery_count)
        && a.len() == high_encoder_work_count(original_count, recovery_count)
        && b.len() == a.len()
        && i < recovery_count;
    if !fits {
        true
    } else {
        let tables = new_exp_log();
        let skew = new_skew(&tables.exp, &tables.log);
        let sum = xor_elements_high(a, b);
        let mut work_a = ElementWork::new(a.clone(), &tables, &skew);
        encode_high(&mut work_a, original_count, recovery_count);
        let mut work_b = ElementWork::new(b.clone(), &tables, &skew);
        encode_high(&mut work_b, original_count, recovery_count);
        let mut work_sum = ElementWork::new(sum, &tables, &skew);
        encode_high(&mut work_sum, original_count, recovery_count);
        work_sum.elements.data[i] == work_a.elements.data[i] ^ work_b.elements.data[i]
    }
}

/// **The high-rate decoder restores every erased shard from any `original_count` shards of a
/// codeword.** (Safety.)
///
/// `work` is the encoder's work buffer as in `encode_high_evaluates_codeword_polynomial`, and the
/// codeword is its originals with the recovery elements that production's `encode_high` computes.
/// `received` marks the positions of the decoder's work buffer that hold a shard: recovery element
/// `i` goes to position `i` and original `j` to position `chunk_size + j`. `shards` is the
/// decoder's work buffer, of the `size` shards that production's `high_decoder_work_count` gives,
/// before the received shards are put in, so every other position holds anything. If at least
/// `original_count` shards are received, then after the erasure locator that the decoder computes
/// (`indicator_high` and `convolve` as `rate_high::eval_erasures` runs them, on the kernel
/// production generates for `size` positions) and production's `decode_high`, every position of
/// a missing original holds that original, and with `compute_recovery` every position of a
/// missing recovery shard holds that recovery element.
/// Stated on one element per shard, for position `i`.
///
/// This is the MDS property: no choice of `original_count` received shards, and no leftover
/// contents of the buffer, makes the decoder return a wrong original. Every honest run with enough
/// shards meets the hypothesis, and the claim fixes each restored value.
/// Public entrypoint: `reed_solomon::rate::HighRateDecoder::decode`, which runs `eval_erasures` and
/// `decode_high` on the shards of `add_original_shard` and `add_recovery_shard`, and
/// `reed_solomon::Decoder::decode` when `DefaultRate` picks the high rate (not called: Aeneas
/// rejects the rate traits `Rate`, `RateEncoder` and `RateDecoder`, which name each other through
/// associated types, and the engines' constructors, which read `LazyLock` statics of function
/// pointers, and `eval_erasures` reads its Walsh kernel from such a static; and the proofs are
/// about one element per shard, not the 64-byte chunks that `EngineWork` hands the engine).
/// Depends 26% on trusted code (statement 7%, assumptions 16%, plumbing 3%) of 942 lines.
pub fn decode_high_restores_erasures(input: &inputs::DecodeHighRestoresErasures) -> bool {
    let work = &input.work;
    let original_count = input.original_count;
    let recovery_count = input.recovery_count;
    let shards = &input.shards;
    let compute_recovery = input.compute_recovery;
    let i = input.i;
    let fits = high_supports(original_count, recovery_count)
        && work.len() == high_encoder_work_count(original_count, recovery_count)
        && shards.len() == high_decoder_work_count(original_count, recovery_count);
    if !fits {
        true
    } else {
        let chunk_size = next_power_of_two(recovery_count);
        let size = shards.len();
        let received = Flags {
            data: input.received.clone(),
        };
        let count = received_count_high(&received, original_count, recovery_count, chunk_size);
        if count < original_count || received.received(i) {
            true
        } else {
            let tables = new_exp_log();
            let skew = new_skew(&tables.exp, &tables.log);

            // The codeword.
            let mut encoder = ElementWork::new(work.clone(), &tables, &skew);
            encode_high(&mut encoder, original_count, recovery_count);

            // The decoder's work buffer and erasure locator.
            let shards = place_received_high(
                shards.clone(),
                work,
                &encoder.elements.data,
                &received,
                original_count,
                recovery_count,
                chunk_size,
            );
            let kernel = new_log_walsh(size, &tables.log);
            let mut erasures = vec![0; size];
            let end = indicator_high(&mut erasures, original_count, recovery_count, &received);
            convolve(&mut erasures, end, &kernel);

            let mut decoder = ElementWork::new(shards, &tables, &skew);
            decode_high(
                &mut decoder,
                original_count,
                recovery_count,
                &erasures,
                &received,
                compute_recovery,
            );
            if i < recovery_count {
                !compute_recovery || decoder.elements.data[i] == encoder.elements.data[i]
            } else if i < chunk_size || i >= chunk_size + original_count {
                true
            } else {
                decoder.elements.data[i] == work[i - chunk_size]
            }
        }
    }
}

/// **The low-rate encoder evaluates the codeword polynomial.** (Safety.) For counts that
/// production's `low_supports` accepts, which is `LowRate::supports`, production gives the chunk
/// size `chunk_size` (`next_power_of_two` of `original_count`). `work` is the encoder's work buffer
/// of `low_encoder_work_count` shards: the originals at `0..original_count`, then anything. For
/// every polynomial of degree below
/// `chunk_size`, given by its `coefficients` in the novel basis, whose value at the point `j` is
/// original `j` and which is zero at the points from `original_count` up to `chunk_size`:
/// production's `encode_low` leaves in shard `i` below `recovery_count` the value of that
/// polynomial at the point `chunk_size + i`. Stated on one element per shard. It rules out recovery
/// shards that are not values of the codeword, such as a wrong chunk offset or unzeroed padding.
/// Exactly one such polynomial exists (`codeword_exists` and `codeword_unique` in Lean), so the
/// hypothesis holds for every input and the claim fixes each recovery shard.
/// Public entrypoint: `reed_solomon::rate::LowRateEncoder::encode`, which runs `encode_low` on the
/// shards of `add_original_shard`, and `reed_solomon::Encoder::encode` when `DefaultRate` picks the
/// low rate (not called: Aeneas rejects the rate traits `Rate`, `RateEncoder` and `RateDecoder`,
/// which name each other through associated types, and the engines' constructors, which read
/// `LazyLock` statics of function pointers; and the proofs are about one element per shard, not the
/// 64-byte chunks that `EngineWork` hands the engine).
/// Depends 33% on trusted code (statement 5%, assumptions 28%, plumbing 0%) of 668 lines.
pub fn encode_low_evaluates_codeword_polynomial(
    input: &inputs::EncodeLowEvaluatesCodewordPolynomial,
) -> bool {
    let work = &input.work;
    let original_count = input.original_count;
    let recovery_count = input.recovery_count;
    let coefficients = &input.coefficients;
    let i = input.i;
    let fits = low_supports(original_count, recovery_count)
        && work.len() == low_encoder_work_count(original_count, recovery_count)
        && i < recovery_count;
    if !fits {
        true
    } else {
        let chunk_size = next_power_of_two(original_count);
        let tables = new_exp_log();
        let skew = new_skew(&tables.exp, &tables.log);
        if !is_codeword_polynomial_low(
            coefficients,
            work,
            original_count,
            chunk_size,
            &tables.exp,
            &tables.log,
        ) {
            true
        } else {
            let mut work = ElementWork::new(work.clone(), &tables, &skew);
            encode_low(&mut work, original_count, recovery_count);
            let x = (chunk_size + i) as GfElement;
            work.elements.data[i] == novel_basis_eval(coefficients, x, &tables.exp, &tables.log)
        }
    }
}

/// **The low-rate encoder is linear.** (Safety.) For counts that production's `low_supports`
/// accepts, recovery element `i` of the XOR of two work buffers `a` and `b` is the XOR of their
/// recovery elements `i`. Each buffer holds its originals at `0..original_count`, then anything
/// up to production's `low_encoder_work_count` shards. Recovery shards must be linear in the
/// originals for the code to be the linear code
/// that the decoders invert. `encode_low_evaluates_codeword_polynomial` implies it only together
/// with the existence of a codeword polynomial for every input, which is a Lean theorem and not a
/// claim; this claim states linearity on production's outputs with no codeword hypothesis, so an
/// encoder that added a constant or depended on its inputs in any nonlinear way would fail it.
/// Public entrypoint: `reed_solomon::rate::LowRateEncoder::encode` and
/// `reed_solomon::Encoder::encode` (not called: as for `encode_low_evaluates_codeword_polynomial`).
/// Depends 27% on trusted code (statement 4%, assumptions 21%, plumbing 2%) of 611 lines.
pub fn encode_low_is_linear(input: &inputs::EncodeLowIsLinear) -> bool {
    let a = &input.a;
    let b = &input.b;
    let original_count = input.original_count;
    let recovery_count = input.recovery_count;
    let i = input.i;
    let fits = low_supports(original_count, recovery_count)
        && a.len() == low_encoder_work_count(original_count, recovery_count)
        && b.len() == a.len()
        && i < recovery_count;
    if !fits {
        true
    } else {
        let tables = new_exp_log();
        let skew = new_skew(&tables.exp, &tables.log);
        let sum = xor_elements_low(a, b);
        let mut work_a = ElementWork::new(a.clone(), &tables, &skew);
        encode_low(&mut work_a, original_count, recovery_count);
        let mut work_b = ElementWork::new(b.clone(), &tables, &skew);
        encode_low(&mut work_b, original_count, recovery_count);
        let mut work_sum = ElementWork::new(sum, &tables, &skew);
        encode_low(&mut work_sum, original_count, recovery_count);
        work_sum.elements.data[i] == work_a.elements.data[i] ^ work_b.elements.data[i]
    }
}

/// **The low-rate decoder restores every erased shard from any `original_count` shards of a
/// codeword.** (Safety.)
///
/// `work` is the encoder's work buffer as in `encode_low_evaluates_codeword_polynomial`, and the
/// codeword is its originals with the recovery elements that production's `encode_low` computes.
/// `received` marks the positions of the decoder's work buffer that hold a shard: original `j` goes
/// to position `j` and recovery element `i` to position `chunk_size + i`. `shards` is the decoder's
/// work buffer, of the `size` shards that production's `low_decoder_work_count` gives, before the
/// received shards are put in, so every other position holds anything. If at
/// least `original_count` shards are received, then after the erasure locator that the decoder
/// computes (`erasures_low`: `locator_direct` for a domain of at most `DIRECT_EVALUATION_LIMIT`
/// positions, else `indicator_low`, `convolve` on the kernel production generates for `size`
/// positions and `negate_logs`) and
/// production's `decode_low`, every position of a missing original holds that original, and with
/// `compute_recovery` every position of a missing recovery shard holds that recovery element.
/// Stated on one element per shard, for position `i`.
///
/// This is the MDS property: no choice of `original_count` received shards, and no leftover
/// contents of the buffer, makes the decoder return a wrong original. Every honest run with enough
/// shards meets the hypothesis, it covers both paths of the erasure locator, and the claim fixes
/// each restored value.
/// Public entrypoint: `reed_solomon::rate::LowRateDecoder::decode`, which runs `with_erasures` and
/// `decode_low` on the shards of `add_original_shard` and `add_recovery_shard`, and
/// `reed_solomon::Decoder::decode` when `DefaultRate` picks the low rate (not called: Aeneas
/// rejects the rate traits `Rate`, `RateEncoder` and `RateDecoder`, which name each other through
/// associated types, and the engines' constructors, which read `LazyLock` statics of function
/// pointers, and `with_erasures` reads its Walsh kernel from such a static; and the proofs are
/// about one element per shard, not the 64-byte chunks that `EngineWork` hands the engine).
/// Depends 26% on trusted code (statement 7%, assumptions 15%, plumbing 4%) of 1019 lines.
pub fn decode_low_restores_erasures(input: &inputs::DecodeLowRestoresErasures) -> bool {
    let work = &input.work;
    let original_count = input.original_count;
    let recovery_count = input.recovery_count;
    let shards = &input.shards;
    let compute_recovery = input.compute_recovery;
    let i = input.i;
    let fits = low_supports(original_count, recovery_count)
        && work.len() == low_encoder_work_count(original_count, recovery_count)
        && shards.len() == low_decoder_work_count(original_count, recovery_count);
    if !fits {
        true
    } else {
        let chunk_size = next_power_of_two(original_count);
        let size = shards.len();
        let received = Flags {
            data: input.received.clone(),
        };
        let count = received_count_low(&received, original_count, recovery_count, chunk_size);
        if count < original_count || received.received(i) {
            true
        } else {
            let tables = new_exp_log();
            let skew = new_skew(&tables.exp, &tables.log);

            // The codeword.
            let mut encoder = ElementWork::new(work.clone(), &tables, &skew);
            encode_low(&mut encoder, original_count, recovery_count);

            // The decoder's work buffer and erasure locator.
            let shards = place_received_low(
                shards.clone(),
                work,
                &encoder.elements.data,
                &received,
                original_count,
                recovery_count,
                chunk_size,
            );
            let erasures = erasures_low(
                original_count,
                recovery_count,
                chunk_size,
                size,
                &received,
                &tables,
            );

            let mut decoder = ElementWork::new(shards, &tables, &skew);
            decode_low(
                &mut decoder,
                original_count,
                recovery_count,
                &erasures,
                &received,
                compute_recovery,
            );
            if i < original_count {
                decoder.elements.data[i] == work[i]
            } else if i < chunk_size || i >= chunk_size + recovery_count {
                true
            } else {
                !compute_recovery
                    || decoder.elements.data[i] == encoder.elements.data[i - chunk_size]
            }
        }
    }
}
