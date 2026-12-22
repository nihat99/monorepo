import LawfulCheck.Check
import CommonwareCryptography.ReedSolomon.Field
import CommonwareCryptography.ReedSolomon.Chunk
import CommonwareCryptography.ReedSolomon.EncodeLow
import CommonwareCryptography.ReedSolomon.DecodeLow
import CommonwareCryptography.ReedSolomon.DecodeHigh

/-! # The theorems that `#check_claims` requires

`<claim>.holds` for each claim of `formal::claims`, from the theorems `<claim>_true` of the proof
files. Checked; nothing here is trusted. Like `Check.lean`, which it imports, this file is not a
module.
-/

open Aeneas Aeneas.Std

namespace commonware_cryptography.reed_solomon.formal.claims
open commonware_cryptography.reed_solomon.field commonware_cryptography.reed_solomon.chunk

theorem mul_is_polynomial_mul.holds : claim% mul_is_polynomial_mul := by
  intros; apply mul_is_polynomial_mul_true

theorem chunk_mul_is_elementwise.holds : claim% chunk_mul_is_elementwise := by
  intros; apply chunk_mul_is_elementwise_true

theorem chunk_mul_add_is_elementwise.holds : claim% chunk_mul_add_is_elementwise := by
  intros; apply chunk_mul_add_is_elementwise_true

theorem encode_low_evaluates_codeword_polynomial.holds :
    claim% encode_low_evaluates_codeword_polynomial := by
  intros; apply low_encode.encode_low_evaluates_codeword_polynomial_true

theorem encode_low_is_linear.holds : claim% encode_low_is_linear := by
  intros; apply low_encode.encode_low_is_linear_true

theorem decode_low_restores_erasures.holds : claim% decode_low_restores_erasures := by
  intros; apply low_decode.decode_low_restores_erasures_true

theorem encode_high_evaluates_codeword_polynomial.holds :
    claim% encode_high_evaluates_codeword_polynomial := by
  intros; apply high_encode.encode_high_evaluates_codeword_polynomial_true

theorem encode_high_is_linear.holds : claim% encode_high_is_linear := by
  intros; apply high_encode.encode_high_is_linear_true

theorem decode_high_restores_erasures.holds : claim% decode_high_restores_erasures := by
  intros; apply high_decode.decode_high_restores_erasures_true

end commonware_cryptography.reed_solomon.formal.claims
