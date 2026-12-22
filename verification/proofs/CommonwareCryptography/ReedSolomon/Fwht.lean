module
public import CommonwareCryptography.ReedSolomon.Skew
public import CommonwareCryptography.ReedSolomon.LocatorField

/-! # The Walsh transform of production

What production's `fwht`, `mul_mod`, `scale`, `convolve` and `fill_log_walsh` compute, on slices
read as residues modulo 65535. Checked; nothing here is trusted. -/

namespace commonware_cryptography.reed_solomon.fwht
open Aeneas Aeneas.Std LawfulCheck
open commonware_cryptography.reed_solomon.reference
open commonware_cryptography.reed_solomon.tables commonware_cryptography.reed_solomon.field
open commonware_cryptography.reed_solomon.walsh commonware_cryptography.reed_solomon.locator
open commonware_cryptography.reed_solomon.locator_field
open commonware_cryptography.reed_solomon.algebra commonware_cryptography.reed_solomon.gf
open Finset
@[expose] public section

theorem ifp {α : Type} {c : Prop} [Decidable c] (h : c) {x y : α} :
    (if c then x else y) = x := by simp [h]

theorem ifn {α : Type} {c : Prop} [Decidable c] (h : ¬ c) {x y : α} :
    (if c then x else y) = y := by simp [h]

/-! ## Slices as functions -/

/-- Entry `j` of a slice, as a number. -/
def sget (s : Slice Std.U16) (j : Nat) : Nat := (s.val[j]!).val

/-- Entry `j` of a slice, as a residue modulo 65535. -/
def zf (s : Slice Std.U16) (j : Nat) : Z := (sget s j : Z)

theorem sget_lt (s : Slice Std.U16) (j : Nat) : sget s j < 65536 := by
  unfold sget; scalar_tac

theorem sget_index (s : Slice Std.U16) (i : Std.Usize) (h : i.val < s.val.length) :
    (s.val[i.val]).val = sget s i.val := by
  simp [sget, List.getElem?_eq_getElem h]

theorem length_set (s : Slice Std.U16) (i : Std.Usize) (x : Std.U16) :
    (s.set i x).val.length = s.val.length := by simp

theorem sget_set (s : Slice Std.U16) (i : Std.Usize) (x : Std.U16) (k : Nat)
    (hi : i.val < s.val.length) : sget (s.set i x) k = if k = i.val then x.val else sget s k := by
  unfold sget
  by_cases h : k = i.val
  · subst h; simp [hi]
  · simp [h]

theorem zf_set (s : Slice Std.U16) (i : Std.Usize) (x : Std.U16) (k : Nat)
    (hi : i.val < s.val.length) :
    zf (s.set i x) k = if k = i.val then (x.val : Z) else zf s k := by
  unfold zf
  rw [sget_set s i x k hi]
  split <;> rfl

/-! ## Butterflies -/

@[step] theorem fwht_2.spec (a b : Std.U16) :
    engine.fwht.fwht_2 a b ⦃ r =>
      (r.1.val : Z) = (a.val : Z) + (b.val : Z) ∧ (r.2.val : Z) = (a.val : Z) - (b.val : Z) ⦄ := by
  unfold engine.fwht.fwht_2
  step as ⟨sum, hs⟩
  step as ⟨dif, hd⟩
  exact ⟨add_cast _ _ _ hs, sub_cast _ _ _ hd⟩

@[step] theorem mul_mod.spec (a b : Std.U16) :
    engine.fwht.mul_mod a b ⦃ r => (r.val : Z) = (a.val : Z) * (b.val : Z) ⦄ := by
  unfold engine.fwht.mul_mod
  simp only [engine.GF_BITS]
  have ha := u16_lt a
  have hb := u16_lt b
  have hp : a.val * b.val < 65536 * 65536 := Nat.mul_lt_mul'' ha hb
  step*
  apply mul_cast
  rw [r_post, i2_post, i4_post, UScalar.cast_val_eq, UScalar.cast_val_eq, i3_post, product_post,
    i_post, i1_post, U16.cast_U32_val_eq, U16.cast_U32_val_eq, Nat.shiftRight_eq_div_pow]
  change (_ % 2 ^ 16 + _ % 2 ^ 16) % 65535 = _
  simp only [Nat.reducePow]
  rw [Nat.mod_eq_of_lt (mul_high_lt _ _ ha hb)]

@[step] theorem from_u16.spec (x : Std.U16) :
    lift (core.convert.num.FromUsizeU16.from x) ⦃ r => r.val = x.val ⦄ := by
  simp [lift, core.convert.num.FromUsizeU16.from_val_eq]

theorem fwht_4.spec (data : Slice Std.U16) (offset dist : Std.U16)
    (h : offset.val + 3 * dist.val < data.val.length) (hlen : data.val.length ≤ 65536)
    (hd : 0 < dist.val) :
    engine.fwht.fwht_4 data offset dist ⦃ r =>
      r.val.length = data.val.length ∧
      zf r offset.val = (zf data offset.val + zf data (offset.val + dist.val))
        + (zf data (offset.val + 2 * dist.val) + zf data (offset.val + 3 * dist.val)) ∧
      zf r (offset.val + dist.val) = (zf data offset.val - zf data (offset.val + dist.val))
        + (zf data (offset.val + 2 * dist.val) - zf data (offset.val + 3 * dist.val)) ∧
      zf r (offset.val + 2 * dist.val) = (zf data offset.val + zf data (offset.val + dist.val))
        - (zf data (offset.val + 2 * dist.val) + zf data (offset.val + 3 * dist.val)) ∧
      zf r (offset.val + 3 * dist.val) = (zf data offset.val - zf data (offset.val + dist.val))
        - (zf data (offset.val + 2 * dist.val) - zf data (offset.val + 3 * dist.val)) ∧
      ∀ j, j ≠ offset.val → j ≠ offset.val + dist.val → j ≠ offset.val + 2 * dist.val →
        j ≠ offset.val + 3 * dist.val → zf r j = zf data j ⦄ := by
  unfold engine.fwht.fwht_4
  have hnb := numBits_ge
  have ho := u16_lt offset
  step as ⟨i0, hi0⟩
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step as ⟨i21, hi21⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i31, hi31⟩
  have e0 : i0.val = offset.val := hi0
  have e1 : i1.val = offset.val + dist.val := by rw [hi1, hi]
  have e2 : i21.val = offset.val + 2 * dist.val := by
    rw [hi21, hi3, hi2]; omega
  have e3 : i31.val = offset.val + 3 * dist.val := by
    rw [hi31, hi5, hi4]; omega
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨s0, d0, hs0, hd0⟩
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  step as ⟨s1, d1, hs1, hd1⟩
  step as ⟨s2, d2, hs2, hd2⟩
  step as ⟨s3, d3, hs3, hd3⟩
  step as ⟨data1, hdata1⟩
  have l1 : data1.val.length = data.val.length := by rw [hdata1]; exact length_set _ _ _
  step as ⟨data2, hdata2⟩
  have l2 : data2.val.length = data.val.length := by rw [hdata2, length_set, l1]
  step as ⟨data3, hdata3⟩
  have l3 : data3.val.length = data.val.length := by rw [hdata3, length_set, l2]
  step as ⟨r, hr⟩
  have v6 : (i6.val : Z) = zf data offset.val := by
    rw [hi6, sget_index data i0 (by omega), e0]; rfl
  have v7 : (i7.val : Z) = zf data (offset.val + dist.val) := by
    rw [hi7, sget_index data i1 (by omega), e1]; rfl
  have v8 : (i8.val : Z) = zf data (offset.val + 2 * dist.val) := by
    rw [hi8, sget_index data i21 (by omega), e2]; rfl
  have v9 : (i9.val : Z) = zf data (offset.val + 3 * dist.val) := by
    rw [hi9, sget_index data i31 (by omega), e3]; rfl
  rw [hs0, hs1, v6, v7, v8, v9] at hs2
  rw [hs0, hs1, v6, v7, v8, v9] at hd2
  rw [hd0, hd1, v6, v7, v8, v9] at hs3
  rw [hd0, hd1, v6, v7, v8, v9] at hd3
  have key : ∀ j, zf r j = if j = offset.val + 3 * dist.val then (d3.val : Z)
      else if j = offset.val + 2 * dist.val then (d2.val : Z)
      else if j = offset.val + dist.val then (s3.val : Z)
      else if j = offset.val then (s2.val : Z) else zf data j := by
    intro j
    rw [hr, zf_set _ _ _ _ (by omega), hdata3, zf_set _ _ _ _ (by omega), hdata2,
      zf_set _ _ _ _ (by omega), hdata1, zf_set _ _ _ _ (by omega), e0, e1, e2, e3]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hr, length_set, l3]
  · rw [key]; split_ifs <;> omega
  · rw [key]; split_ifs <;> omega
  · rw [key]; split_ifs <;> omega
  · rw [key]; split_ifs <;> omega
  · intro j h0 h1 h2 h3
    rw [key, ifn h3, ifn h2, ifn h1, ifn h0]

/-! ## Blocks of positions -/

theorem mod_of_mod_mul (r c D : Nat) (h : r % (c * D) = 0) : r % D = 0 :=
  Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (Nat.dvd_mul_left D c) (Nat.dvd_of_mod_eq_zero h))

theorem add_mod_block (r t q D : Nat) (hr : r % D = 0) (ht : t < D) :
    (r + t + q * D) % D = t := by
  rw [Nat.add_mul_mod_self_right, Nat.add_mod, hr, Nat.zero_add, Nat.mod_mod,
    Nat.mod_eq_of_lt ht]

/-- A position of a block of `c * D` positions, by its remainder modulo `D`. -/
theorem block_cases (r t j c D : Nat) (hD : 0 < D) (hr : r % D = 0) (h1 : r ≤ j)
    (h2 : j < r + c * D) (ht : j % D = t) : ∃ q < c, j = r + t + q * D := by
  obtain ⟨q0, rfl⟩ := Nat.dvd_of_mod_eq_zero hr
  have hdm := Nat.div_add_mod j D
  rw [ht] at hdm
  have hq0 : q0 ≤ j / D := (Nat.le_div_iff_mul_le hD).2 (by rw [Nat.mul_comm]; exact h1)
  have hlt : D * (j / D) < D * (q0 + c) := by
    rw [Nat.mul_add, Nat.mul_comm D c]; omega
  have hq : j / D < q0 + c := Nat.lt_of_mul_lt_mul_left hlt
  refine ⟨j / D - q0, by omega, ?_⟩
  rw [Nat.sub_mul, Nat.mul_comm (j / D) D, Nat.mul_comm q0 D]
  have := Nat.mul_le_mul_left D hq0
  omega

/-- The start of the aligned block of `B` positions that holds `j`. -/
theorem block_start (r j B : Nat) (hr : r % B = 0) (h1 : r ≤ j) (h2 : j < r + B) :
    j / B * B = r := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hr
  have : j / B = q := by
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]; exact h1
    · rw [Nat.succ_mul, Nat.mul_comm]; exact h2
  rw [this, Nat.mul_comm]

theorem block_le (r j B : Nat) (hB : 0 < B) (hr : r % B = 0) (h1 : r ≤ j) : r ≤ j / B * B := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hr
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_right B ((Nat.le_div_iff_mul_le hB).2 (by rw [Nat.mul_comm]; exact h1))

theorem next_block_le (r B len : Nat) (hr : r % B = 0) (hl : len % B = 0) (h : r < len) :
    r + B ≤ len := by
  obtain ⟨q, rfl⟩ := Nat.dvd_of_mod_eq_zero hr
  obtain ⟨p, rfl⟩ := Nat.dvd_of_mod_eq_zero hl
  have : q < p := Nat.lt_of_mul_lt_mul_left h
  have := Nat.mul_le_mul_left B (show q + 1 ≤ p by omega)
  rw [Nat.mul_add, Nat.mul_one] at this
  exact this

theorem mod_block (r t B : Nat) (hr : r % B = 0) (ht : t < B) : (r + t) % B = t := by
  rw [Nat.add_mod, hr, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt ht]

theorem cast_u16 (x : Std.Usize) (h : x.val < 65536) : (UScalar.cast .U16 x).val = x.val := by
  rw [UScalar.cast_val_eq]
  change _ % 2 ^ 16 = _
  exact Nat.mod_eq_of_lt h

/-! ## The passes of two layers -/

theorem passes_inner.spec (b D : Nat) (hD : D = 2 ^ b) (a G : Nat → Z) (L : Nat)
    (iter : core.ops.range.Range Std.Usize) (data : Slice Std.U16) (dist : Std.Usize) (r : Nat)
    (hL : data.val.length = L) (hlen : L ≤ 65536) (hd : dist.val = D) (hr : r % (4 * D) = 0)
    (hrl : r + 4 * D ≤ L) (he : iter.«end».val = r + D)
    (ho1 : r ≤ iter.start.val) (ho2 : iter.start.val ≤ iter.«end».val)
    (hinv : ∀ j < L, zf data j = if j < r then G j else
      if j < r + 4 * D ∧ j % D < iter.start.val - r then layer (b + 1) (layer b a) j else a j) :
    engine.fwht.fwht_loop0_loop0_loop0 iter data dist ⦃ res =>
      res.val.length = L ∧
      ∀ j < L, zf res j = if j < r then G j else
        if j < r + 4 * D then layer (b + 1) (layer b a) j else a j ⦄ := by
  unfold engine.fwht.fwht_loop0_loop0_loop0
  have hDpos : 0 < D := by rw [hD]; exact Nat.two_pow_pos b
  have hrD : r % D = 0 := mod_of_mod_mul r 4 D hr
  by_cases hlt : iter.start.val < iter.«end».val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec iter hlt
      as ⟨o, iter1, ho, hs1, he1⟩
    subst ho
    have he1' : iter1.«end».val = iter.«end».val := by rw [he1]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have ei : i.val = iter.start.val := by rw [hi]; exact cast_u16 _ (by omega)
    have ei1 : i1.val = D := by rw [hi1, cast_u16 _ (by omega), hd]
    step with fwht_4.spec data i i1 (by omega) (by omega) (by omega)
      as ⟨data1, hl1, h0, h1, h2, h3, hrest⟩
    rw [ei, ei1] at h0 h1 h2 h3 hrest
    have hm : ∀ q, (iter.start.val + q * D) % D = iter.start.val - r := by
      intro q
      have := add_mod_block r (iter.start.val - r) q D hrD (by omega)
      rwa [show r + (iter.start.val - r) = iter.start.val by omega] at this
    have hpos : ∀ q < 4, zf data (iter.start.val + q * D) = a (iter.start.val + q * D) := by
      intro q hq
      have hm' := hm q
      have hlt : iter.start.val + q * D < r + 4 * D := by
        have := Nat.mul_le_mul_right D (show q ≤ 3 by omega)
        omega
      rw [hinv _ (by omega), ifn (by omega), ifn (by omega)]
    have m0 := hm 0
    have m1 := hm 1
    have m2 := hm 2
    have m3 := hm 3
    have p0 := hpos 0 (by omega)
    have p1 := hpos 1 (by omega)
    have p2 := hpos 2 (by omega)
    have p3 := hpos 3 (by omega)
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at m0 m1 p0 p1
    have LL := layer_layer b a iter.start.val (by
      rw [← hD, show iter.start.val = r + (iter.start.val - r) by omega,
        mod_block r _ (4 * D) hr (by omega)]
      omega)
    rw [← hD] at LL
    obtain ⟨L0, L1, L2, L3⟩ := LL
    refine passes_inner.spec b D hD a G L iter1 data1 dist r (by omega) hlen hd hr hrl
      (by omega) (by omega) (by omega) ?_
    intro j hj
    by_cases c0 : j = iter.start.val
    · rw [c0, h0, p0, p1, p2, p3, ← L0, ifn (by omega), ifp ⟨by omega, by omega⟩]
    by_cases c1 : j = iter.start.val + D
    · rw [c1, h1, p0, p1, p2, p3, ← L1, ifn (by omega), ifp ⟨by omega, by omega⟩]
    by_cases c2 : j = iter.start.val + 2 * D
    · rw [c2, h2, p0, p1, p2, p3, ← L2, ifn (by omega), ifp ⟨by omega, by omega⟩]
    by_cases c3 : j = iter.start.val + 3 * D
    · rw [c3, h3, p0, p1, p2, p3, ← L3, ifn (by omega), ifp ⟨by omega, by omega⟩]
    rw [hrest j c0 c1 c2 c3, hinv j hj]
    by_cases hjr : j < r
    · rw [ifp hjr, ifp hjr]
    rw [ifn hjr, ifn hjr]
    apply if_congr _ rfl rfl
    by_cases hb : j < r + 4 * D
    · have hne : j % D ≠ iter.start.val - r := by
        intro e
        obtain ⟨q, hq, hj'⟩ := block_cases r _ j 4 D hDpos hrD (by omega) hb e
        have hq4 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
        rcases hq4 with rfl | rfl | rfl | rfl <;> omega
      constructor <;> intro ⟨p, q⟩ <;> exact ⟨p, by omega⟩
    · constructor <;> intro ⟨p, q⟩ <;> exact absurd p hb
  · step with core.iter.range.IteratorRange.next_Usize_none_spec iter (by omega)
      as ⟨o, iter1, ho, hi1⟩
    subst ho
    simp only [WP.spec_ok]
    refine ⟨hL, ?_⟩
    intro j hj
    rw [hinv j hj]
    have := Nat.mod_lt j hDpos
    by_cases hjr : j < r
    · rw [ifp hjr, ifp hjr]
    rw [ifn hjr, ifn hjr]
    apply if_congr _ rfl rfl
    constructor
    · exact fun p => p.1
    · exact fun p => ⟨p, by omega⟩
termination_by iter.«end».val - iter.start.val
decreasing_by omega

theorem passes_middle.spec (b D : Nat) (hD : D = 2 ^ b) (a : Nat → Z) (L m P : Nat)
    (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
    (data : Slice Std.U16) (dist : Std.Usize)
    (hL : data.val.length = L) (hlen : L ≤ 65536) (hd : dist.val = D)
    (hstep : iter.step_by.val = 4 * D) (hend : iter.iter.«end».val = m)
    (hLm : L % (4 * D) = 0) (hm : m ≤ L) (hP : P % (4 * D) = 0) (hPL : P ≤ L)
    (hstart : iter.iter.start.val = min P m)
    (hinv : ∀ j < L, zf data j = if j < P then passT b m a j else a j) :
    engine.fwht.fwht_loop0_loop0 iter data dist ⦃ res =>
      res.val.length = L ∧ ∀ j < L, zf res j = passT b m a j ⦄ := by
  unfold engine.fwht.fwht_loop0_loop0
  have hDpos : 0 < D := by rw [hD]; exact Nat.two_pow_pos b
  have hB : 2 ^ (b + 2) = 4 * D := by rw [hD, pow_succ, pow_succ]; omega
  by_cases hlt : iter.iter.start.val < iter.iter.«end».val
  · have hPm : P < m := by omega
    have hs0 : iter.iter.start.val = P := by omega
    have hnext : P + 4 * D ≤ L := next_block_le P (4 * D) L hP hLm (by omega)
    step with core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_spec iter (by omega)
      as ⟨o, iter1, h1, he1, hst1⟩
    rw [ifp hlt] at h1
    obtain ⟨ho, hs1⟩ := h1
    subst ho
    have hst1' : iter1.step_by.val = iter.step_by.val := by rw [hst1]
    have he1' : iter1.iter.«end».val = iter.iter.«end».val := by rw [he1]
    step as ⟨e, he⟩
    step with passes_inner.spec b D hD a (passT b m a) L { start := iter.iter.start, «end» := e }
      data dist P hL hlen hd hP hnext (by simp only []; omega) (by simp only []; omega)
      (by simp only []; omega)
      (by
        intro j hj
        rw [hinv j hj]
        split
        · rfl
        · simp only []
          rw [ifn (by omega)]) as ⟨data1, hl1, hd1⟩
    refine passes_middle.spec b D hD a L m (P + 4 * D) iter1 data1 dist hl1 hlen hd
      (by omega) (by omega) hLm hm ?_ (by omega) (by omega) ?_
    · rw [Nat.add_mod_right]; exact hP
    · intro j hj
      rw [hd1 j hj]
      by_cases h1 : j < P
      · rw [ifp h1, ifp (by omega)]
      by_cases h2 : j < P + 4 * D
      · rw [ifn h1, ifp h2, ifp (by omega)]
        unfold passT
        rw [hB, block_start P j (4 * D) hP (by omega) h2, ifn (by omega)]
      · rw [ifn h1, ifn h2, ifn (by omega)]
  · have hPm : m ≤ P := by omega
    step with core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_spec iter (by omega)
      as ⟨o, iter1, h1, he1, hst1⟩
    rw [ifn hlt] at h1
    obtain ⟨ho, hs1⟩ := h1
    subst ho
    simp only [WP.spec_ok]
    refine ⟨hL, ?_⟩
    intro j hj
    rw [hinv j hj]
    split
    · rfl
    · unfold passT
      rw [hB, ifp]
      have := block_le P j (4 * D) (by omega) hP (by omega)
      omega
termination_by L - P
decreasing_by omega

theorem two_pow_le (b k : Nat) (h : b ≤ k) (hk : k ≤ 16) : 2 ^ b ≤ 2 ^ k ∧ 2 ^ k ≤ 65536 :=
  ⟨Nat.pow_le_pow_right (by decide) h, Nat.pow_le_pow_right (by decide) hk⟩

/-- The passes compute the schedule `fwhtFrom` up to its last one or zero layers. -/
theorem passes_outer.spec (k b : Nat) (data : Slice Std.U16) (m dist dist4 : Std.Usize)
    (hk : k ≤ 16) (hb : b ≤ k) (hL : data.val.length = 2 ^ k) (hm : m.val ≤ 2 ^ k)
    (hd : dist.val = 2 ^ b) (hd4 : dist4.val = 4 * 2 ^ b) :
    engine.fwht.fwht_loop0 data m dist dist4 ⦃ r =>
      ∃ b', b' ≤ k ∧ k ≤ b' + 1 ∧ r.2.val = 2 ^ b' ∧ r.1.val.length = 2 ^ k ∧
        ∀ j < 2 ^ k, fwhtFrom m.val (k - b') b' (zf r.1) j
          = fwhtFrom m.val (k - b) b (zf data) j ⦄ := by
  unfold engine.fwht.fwht_loop0
  have hnb := numBits_ge
  have h1 := two_pow_le b k hb hk
  have hB : 2 ^ (b + 2) = 4 * 2 ^ b := by rw [pow_succ, pow_succ]; omega
  simp only []
  split
  · rename_i hle
    have hle' : 4 * 2 ^ b ≤ 2 ^ k := by scalar_tac
    have hb2 : b + 2 ≤ k := by
      rw [← hB] at hle'
      exact (Nat.pow_le_pow_iff_right (by decide)).1 hle'
    have hdvd : 2 ^ k % (4 * 2 ^ b) = 0 := by
      rw [← hB]
      exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hb2)
    step with core.iter.traits.iterator.Iterator.step_by.trait_default.spec _
      ({ start := 0#usize, «end» := m } : core.ops.range.Range Std.Usize) dist4
      (by have := Nat.two_pow_pos b; omega) as ⟨iter, hit1, hit2⟩
    step with passes_middle.spec b (2 ^ b) rfl (zf data) (2 ^ k) m.val 0 iter data dist hL
      h1.2 hd (by rw [hit2, hd4]) (by rw [hit1]) hdvd hm (by simp) (by simp)
      (by rw [hit1]; simp) (by intro j hj; simp) as ⟨data1, hl1, hd1⟩
    step as ⟨dist41, h41⟩
    have e41 : dist41.val = 4 * 2 ^ (b + 2) := by
      have := usize_size_ge
      rw [h41, Nat.shiftLeft_eq, hd4, Nat.mod_eq_of_lt (by omega), hB]
      omega
    step with passes_outer.spec k (b + 2) data1 m dist4 dist41 hk hb2 hl1 hm (by rw [hd4, hB]) e41
      as ⟨r, b', hb1, hb2', hr1, hr2, hr3⟩
    refine ⟨b', hb1, hb2', hr1, hr2, ?_⟩
    intro j hj
    rw [hr3 j hj, show k - b = (k - (b + 2)) + 2 by omega]
    exact fwhtFrom_congr k m.val _ (b + 2) _ _ (by omega) hd1 j hj
  · rename_i hle
    have hle' : 2 ^ k < 4 * 2 ^ b := by scalar_tac
    have hb2 : k < b + 2 := by
      rw [← hB] at hle'
      exact (Nat.pow_lt_pow_iff_right (by decide)).1 hle'
    simp only [WP.spec_ok]
    exact ⟨b, hb, by omega, hd, hL, fun j _ => rfl⟩
termination_by k + 2 - b
decreasing_by omega

/-! ## The last layer -/

theorem last_inner.spec (b D : Nat) (hD : D = 2 ^ b) (a G : Nat → Z) (L : Nat)
    (iter : core.ops.range.Range Std.Usize) (data : Slice Std.U16) (dist : Std.Usize) (r : Nat)
    (hL : data.val.length = L) (hlen : L ≤ 65536) (hd : dist.val = D)
    (hr : r % (2 * D) = 0) (hrl : r + 2 * D ≤ L) (he : iter.«end».val = r + D)
    (ho1 : r ≤ iter.start.val) (ho2 : iter.start.val ≤ iter.«end».val)
    (hinv : ∀ j < L, zf data j = if j < r then G j else
      if j < r + 2 * D ∧ j % D < iter.start.val - r then layer b a j else a j) :
    engine.fwht.fwht_loop1_loop0 iter data dist ⦃ res =>
      res.val.length = L ∧
      ∀ j < L, zf res j = if j < r then G j else
        if j < r + 2 * D then layer b a j else a j ⦄ := by
  unfold engine.fwht.fwht_loop1_loop0
  have hDpos : 0 < D := by rw [hD]; exact Nat.two_pow_pos b
  have hrD : r % D = 0 := mod_of_mod_mul r 2 D hr
  by_cases hlt : iter.start.val < iter.«end».val
  · step with core.iter.range.IteratorRange.next_Usize_some_spec iter hlt
      as ⟨o, iter1, ho, hs1, he1⟩
    subst ho
    have he1' : iter1.«end».val = iter.«end».val := by rw [he1]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨sum, dif, hsum, hdif⟩
    step as ⟨data1, hdata1⟩
    have l1 : data1.val.length = L := by rw [hdata1, length_set, hL]
    step as ⟨s, hs⟩
    have hm : ∀ q, (iter.start.val + q * D) % D = iter.start.val - r := by
      intro q
      have := add_mod_block r (iter.start.val - r) q D hrD (by omega)
      rwa [show r + (iter.start.val - r) = iter.start.val by omega] at this
    have m0 := hm 0
    have m1 := hm 1
    simp only [Nat.zero_mul, Nat.add_zero, Nat.one_mul] at m0 m1
    have p0 : zf data iter.start.val = a iter.start.val := by
      rw [hinv _ (by omega), ifn (by omega), ifn (by omega)]
    have p1 : zf data (iter.start.val + D) = a (iter.start.val + D) := by
      rw [hinv _ (by omega), ifn (by omega), ifn (by omega)]
    have v2 : (i1.val : Z) = a iter.start.val := by
      rw [hi1, sget_index data iter.start (by omega), ← p0]; rfl
    have v4 : (i3.val : Z) = a (iter.start.val + D) := by
      rw [hi3, sget_index data i2 (by omega), hi2, hd, ← p1]; rfl
    have hlo : iter.start.val % (2 * 2 ^ b) < 2 ^ b := by
      rw [← hD, show iter.start.val = r + (iter.start.val - r) by omega,
        mod_block r _ (2 * D) hr (by omega)]
      omega
    have Llo := layer_lo b a iter.start.val hlo
    have Lhi := layer_hi b a iter.start.val hlo
    rw [← hD] at Llo Lhi
    have key : ∀ j, zf s j = if j = iter.start.val + D then (dif.val : Z)
        else if j = iter.start.val then (sum.val : Z) else zf data j := by
      intro j
      rw [hs, zf_set _ _ _ _ (by omega), hdata1, zf_set _ _ _ _ (by omega), hi2, hd]
    refine last_inner.spec b D hD a G L iter1 s dist r (by rw [hs, length_set, l1]) hlen hd hr hrl
      (by omega) (by omega) (by omega) ?_
    intro j hj
    rw [key]
    by_cases c1 : j = iter.start.val + D
    · rw [ifp c1, c1, hdif, v2, v4, ← Lhi, ifn (by omega), ifp ⟨by omega, by omega⟩]
    by_cases c0 : j = iter.start.val
    · rw [ifn c1, ifp c0, c0, hsum, v2, v4, ← Llo, ifn (by omega), ifp ⟨by omega, by omega⟩]
    rw [ifn c1, ifn c0, hinv j hj]
    by_cases hjr : j < r
    · rw [ifp hjr, ifp hjr]
    rw [ifn hjr, ifn hjr]
    apply if_congr _ rfl rfl
    by_cases hb : j < r + 2 * D
    · have hne : j % D ≠ iter.start.val - r := by
        intro e
        obtain ⟨q, hq, hj'⟩ := block_cases r _ j 2 D hDpos hrD (by omega) hb e
        have hq2 : q = 0 ∨ q = 1 := by omega
        rcases hq2 with rfl | rfl <;> omega
      constructor <;> intro ⟨p, q⟩ <;> exact ⟨p, by omega⟩
    · constructor <;> intro ⟨p, q⟩ <;> exact absurd p hb
  · step with core.iter.range.IteratorRange.next_Usize_none_spec iter (by omega)
      as ⟨o, iter1, ho, hi1⟩
    subst ho
    simp only [WP.spec_ok]
    refine ⟨hL, ?_⟩
    intro j hj
    rw [hinv j hj]
    have := Nat.mod_lt j hDpos
    by_cases hjr : j < r
    · rw [ifp hjr, ifp hjr]
    rw [ifn hjr, ifn hjr]
    apply if_congr _ rfl rfl
    constructor
    · exact fun p => p.1
    · exact fun p => ⟨p, by omega⟩
termination_by iter.«end».val - iter.start.val
decreasing_by omega

theorem last_middle.spec (b D : Nat) (hD : D = 2 ^ b) (a : Nat → Z) (L m P : Nat)
    (iter : core.iter.adapters.step_by.StepBy (core.ops.range.Range Std.Usize))
    (data : Slice Std.U16) (dist : Std.Usize)
    (hL : data.val.length = L) (hlen : L ≤ 65536) (hd : dist.val = D)
    (hstep : iter.step_by.val = 2 * D) (hend : iter.iter.«end».val = m)
    (hLm : L % (2 * D) = 0) (hm : m ≤ L) (hP : P % (2 * D) = 0) (hPL : P ≤ L)
    (hstart : iter.iter.start.val = min P m)
    (hinv : ∀ j < L, zf data j = if j < P then layerT b m a j else a j) :
    engine.fwht.fwht_loop1 iter data dist ⦃ res =>
      res.val.length = L ∧ ∀ j < L, zf res j = layerT b m a j ⦄ := by
  unfold engine.fwht.fwht_loop1
  have hDpos : 0 < D := by rw [hD]; exact Nat.two_pow_pos b
  have hB : 2 ^ (b + 1) = 2 * D := by rw [hD, pow_succ]; omega
  by_cases hlt : iter.iter.start.val < iter.iter.«end».val
  · have hPm : P < m := by omega
    have hs0 : iter.iter.start.val = P := by omega
    have hnext : P + 2 * D ≤ L := next_block_le P (2 * D) L hP hLm (by omega)
    step with core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_spec iter (by omega)
      as ⟨o, iter1, h1, he1, hst1⟩
    rw [ifp hlt] at h1
    obtain ⟨ho, hs1⟩ := h1
    subst ho
    have hst1' : iter1.step_by.val = iter.step_by.val := by rw [hst1]
    have he1' : iter1.iter.«end».val = iter.iter.«end».val := by rw [he1]
    step as ⟨e, he⟩
    step with last_inner.spec b D hD a (layerT b m a) L { start := iter.iter.start, «end» := e }
      data dist P hL hlen hd hP hnext (by simp only []; omega) (by simp only []; omega)
      (by simp only []; omega)
      (by
        intro j hj
        rw [hinv j hj]
        split
        · rfl
        · simp only []
          rw [ifn (by omega)]) as ⟨data1, hl1, hd1⟩
    refine last_middle.spec b D hD a L m (P + 2 * D) iter1 data1 dist hl1 hlen hd
      (by omega) (by omega) hLm hm ?_ (by omega) (by omega) ?_
    · rw [Nat.add_mod_right]; exact hP
    · intro j hj
      rw [hd1 j hj]
      by_cases h1 : j < P
      · rw [ifp h1, ifp (by omega)]
      by_cases h2 : j < P + 2 * D
      · rw [ifn h1, ifp h2, ifp (by omega)]
        unfold layerT
        rw [hB, block_start P j (2 * D) hP (by omega) h2, ifn (by omega)]
      · rw [ifn h1, ifn h2, ifn (by omega)]
  · have hPm : m ≤ P := by omega
    step with core.iter.adapters.step_by.IteratorStepBy.next_Range_Usize_spec iter (by omega)
      as ⟨o, iter1, h1, he1, hst1⟩
    rw [ifn hlt] at h1
    obtain ⟨ho, hs1⟩ := h1
    subst ho
    simp only [WP.spec_ok]
    refine ⟨hL, ?_⟩
    intro j hj
    rw [hinv j hj]
    split
    · rfl
    · unfold layerT
      rw [hB, ifp]
      have := block_le P j (2 * D) (by omega) hP (by omega)
      omega
termination_by L - P
decreasing_by omega

/-! ## The transform -/

theorem pow_isPowerOfTwo (k : Nat) : (2 ^ k).isPowerOfTwo :=
  (Nat.isPowerOfTwo'_iff _).1 (by simp [Nat.isPowerOfTwo', Nat.log2_two_pow])

/-- Production's `fwht` on `2^k` entries is the schedule `fwhtFrom`. -/
theorem transform.spec_schedule (k : Nat) (data : Slice Std.U16) (m : Std.Usize) (hk : k ≤ 16)
    (hL : data.val.length = 2 ^ k) (hm : m.val ≤ 2 ^ k) :
    engine.fwht.fwht data m ⦃ r =>
      r.val.length = 2 ^ k ∧ ∀ j < 2 ^ k, zf r j = fwhtFrom m.val k 0 (zf data) j ⦄ := by
  unfold engine.fwht.fwht
  simp only [engine.GF_ORDER]
  have h1 := two_pow_le k k (Nat.le_refl _) hk
  have hpow : (Slice.len data).val.isPowerOfTwo := by
    rw [Slice.len_val, show data.length = 2 ^ k from hL]
    exact pow_isPowerOfTwo k
  step*
  step with passes_outer.spec k 0 data m 1#usize 4#usize hk (by omega) hL hm (by simp) (by simp)
    as ⟨data1, dist, b', hb1, hb2, hr1, hr2, hr3⟩
  simp only [Nat.sub_zero] at hr3
  have hdb : dist.val ≤ 65536 := by rw [hr1]; have := two_pow_le b' k hb1 hk; omega
  split
  · rename_i hlt
    have hlt' : 2 ^ b' < 2 ^ k := by scalar_tac
    have hb3 : b' < k := (Nat.pow_lt_pow_iff_right (by decide)).1 hlt'
    have hdvd : 2 ^ k % (2 * 2 ^ b') = 0 := by
      rw [show 2 * 2 ^ b' = 2 ^ (b' + 1) by rw [pow_succ]; omega]
      exact Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))
    step as ⟨i4, hi4⟩
    step with core.iter.traits.iterator.Iterator.step_by.trait_default.spec _
      ({ start := 0#usize, «end» := m } : core.ops.range.Range Std.Usize) i4
      (by have := Nat.two_pow_pos b'; omega) as ⟨iter, hit1, hit2⟩
    step with last_middle.spec b' (2 ^ b') rfl (zf data1) (2 ^ k) m.val 0 iter data1 dist hr2 h1.2
      hr1 (by rw [hit2, hi4, hr1]) (by rw [hit1]) hdvd hm (by simp) (by simp)
      (by rw [hit1]; simp) (by intro j hj; simp) as ⟨res, hres1, hres2⟩
    refine ⟨hres1, ?_⟩
    intro j hj
    rw [hres2 j hj, ← hr3 j hj, show k - b' = 1 by omega]
    rfl
  · rename_i hlt
    have hlt' : 2 ^ k ≤ 2 ^ b' := by scalar_tac
    have hb3 : k ≤ b' := (Nat.pow_le_pow_iff_right (by decide)).1 hlt'
    simp only [WP.spec_ok]
    refine ⟨hr2, ?_⟩
    intro j hj
    rw [← hr3 j hj, show k - b' = 0 by omega]
    rfl

/-- Production's `fwht` is the Walsh-Hadamard transform modulo 65535, when the entries at and
after `m_truncated` are zero. -/
theorem transform.spec (k : Nat) (data : Slice Std.U16) (m : Std.Usize) (hk : k ≤ 16)
    (hL : data.val.length = 2 ^ k) (hm : m.val ≤ 2 ^ k)
    (hz : ∀ j, m.val ≤ j → j < 2 ^ k → zf data j = 0) :
    engine.fwht.fwht data m ⦃ r =>
      r.val.length = 2 ^ k ∧ ∀ j < 2 ^ k, zf r j = wht k (zf data) j ⦄ := by
  step with transform.spec_schedule k data m hk hL hm as ⟨r, hr1, hr2⟩
  refine ⟨hr1, ?_⟩
  intro j hj
  rw [hr2 j hj, fwhtFrom_eq_wht' k m.val (zf data) hz j hj]

/-! ## The convolution -/

theorem scale_loop.spec (L : Nat) (data0 data kernel : Slice Std.U16) (count i : Std.Usize)
    (hL : data.val.length = L) (hc1 : count.val ≤ L) (hc2 : count.val ≤ kernel.val.length)
    (hi : i.val ≤ count.val)
    (hinv : ∀ j < L, zf data j = if j < i.val then zf data0 j * zf kernel j else zf data0 j) :
    engine.fwht.scale_loop data kernel count i ⦃ res =>
      res.val.length = L ∧
      ∀ j < L, zf res j = if j < count.val then zf data0 j * zf kernel j else zf data0 j ⦄ := by
  unfold engine.fwht.scale_loop
  split
  · rename_i hlt
    have hlt' : i.val < count.val := by scalar_tac
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨s, hs⟩
    step as ⟨i4, hi4⟩
    refine scale_loop.spec L data0 s kernel count i4 (by rw [hs, length_set, hL]) hc1 hc2
      (by omega) ?_
    intro j hj
    rw [hs, zf_set _ _ _ _ (by omega)]
    by_cases c : j = i.val
    · rw [ifp c, ifp (by omega), hi3, hi1, hi2, sget_index data i (by omega),
        sget_index kernel i (by omega), c]
      have := hinv i.val (by omega)
      rw [ifn (by omega)] at this
      rw [← this]
      rfl
    · rw [ifn c, hinv j hj]
      by_cases c2 : j < i.val
      · rw [ifp c2, ifp (by omega)]
      · rw [ifn c2, ifn (by omega)]
  · rename_i hlt
    have hlt' : i.val = count.val := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨hL, ?_⟩
    intro j hj
    rw [hinv j hj, hlt']
termination_by count.val - i.val
decreasing_by scalar_decr_tac

/-- `scale` multiplies entry by entry modulo 65535, with a kernel at least as long as the
data. -/
@[step] theorem scale.spec (data kernel : Slice Std.U16)
    (hk : data.val.length ≤ kernel.val.length) :
    engine.fwht.scale data kernel ⦃ res =>
      res.val.length = data.val.length ∧
      ∀ j < data.val.length, zf res j = zf data j * zf kernel j ⦄ := by
  unfold engine.fwht.scale
  simp only []
  split
  · rename_i hlt
    step with scale_loop.spec data.val.length data data kernel (Slice.len data) 0#usize rfl
      (by simp) (by simp; omega) (by simp) (by intro j hj; simp) as ⟨res, h1, h2⟩
    refine ⟨h1, ?_⟩
    intro j hj
    rw [h2 j hj, ifp (by simpa using hj)]
  · rename_i hlt
    have hlt' : kernel.val.length ≤ data.val.length := by scalar_tac
    step with scale_loop.spec data.val.length data data kernel (Slice.len kernel) 0#usize rfl
      (by simp; omega) (by simp) (by simp) (by intro j hj; simp) as ⟨res, h1, h2⟩
    refine ⟨h1, ?_⟩
    intro j hj
    rw [h2 j hj, ifp (by simp; omega)]

/-- Production's `convolve` on `2^k` entries is the pipeline `locator.convolve`. -/
@[step] theorem convolve.spec (k : Nat) (data kernel : Slice Std.U16) (m : Std.Usize)
    (hk : k ≤ 16) (hL : data.val.length = 2 ^ k) (hK : kernel.val.length = 2 ^ k)
    (hm : m.val ≤ 2 ^ k) :
    engine.fwht.convolve data m kernel ⦃ r =>
      r.val.length = 2 ^ k ∧
      ∀ i < 2 ^ k, zf r i = locator.convolve k m.val (zf kernel) (zf data) i ⦄ := by
  unfold engine.fwht.convolve
  step with transform.spec_schedule k data m hk hL hm as ⟨data1, hl1, hd1⟩
  step with scale.spec data1 kernel (by omega) as ⟨data2, hl2, hd2⟩
  step with transform.spec_schedule k data2 (Slice.len data2) hk (by omega) (by simp; omega)
    as ⟨r, hr1, hr2⟩
  refine ⟨hr1, ?_⟩
  intro i hi
  rw [hr2 i hi]
  unfold locator.convolve
  have e : (Slice.len data2).val = 2 ^ k := by simp; omega
  rw [e]
  apply fwhtFrom_congr k (2 ^ k) k 0 _ _ (by omega) _ i hi
  intro j hj
  rw [hd2 j (by omega), hd1 j hj]

/-! ## The kernel -/

theorem log2_loop.spec (e : Nat) (shift : Std.U32) (rest : Std.Usize) (hr : rest.val = 2 ^ e)
    (hs : shift.val + e ≤ 64) :
    engine.fwht.log2_loop shift rest ⦃ r => r.val = shift.val + e ⦄ := by
  unfold engine.fwht.log2_loop
  split
  · rename_i hgt
    have hgt' : 1 < 2 ^ e := by scalar_tac
    have he : e ≠ 0 := by
      intro h
      rw [h] at hgt'
      omega
    have hp : 2 ^ e = 2 ^ (e - 1) * 2 := by
      rw [← pow_succ]
      congr 1
      omega
    have hnb := numBits_ge
    step as ⟨rest1, h1⟩
    step as ⟨shift1, h2⟩
    have hr1 : rest1.val = 2 ^ (e - 1) := by
      rw [h1, Nat.shiftRight_eq_div_pow, hr, hp]
      omega
    step with log2_loop.spec (e - 1) shift1 rest1 hr1 (by omega) as ⟨r, hr'⟩
    omega
  · rename_i hgt
    have hgt' : 2 ^ e ≤ 1 := by scalar_tac
    have he : e = 0 := by
      by_contra h
      have := Nat.one_lt_two_pow h
      omega
    simp only [WP.spec_ok]
    omega
termination_by e
decreasing_by omega

theorem copy_logarithms_loop.spec (L : Nat) (kernel : Slice Std.U16) (log : Table)
    (i : Std.Usize) (hL : kernel.val.length = L) (hlen : L ≤ 65536) (hi : i.val ≤ L)
    (hinv : ∀ j < i.val, sget kernel j = get log j) :
    engine.fwht.copy_logarithms_loop kernel log i ⦃ res =>
      res.val.length = L ∧ ∀ j < L, sget res j = get log j ⦄ := by
  unfold engine.fwht.copy_logarithms_loop
  simp only []
  split
  · rename_i hlt
    have hlt' : i.val < L := by scalar_tac
    step as ⟨i2, hi2⟩
    step as ⟨s, hs⟩
    step as ⟨i3, hi3⟩
    refine copy_logarithms_loop.spec L s log i3 (by rw [hs, length_set, hL]) hlen (by omega) ?_
    intro j hj
    rw [hs, sget_set _ _ _ _ (by omega)]
    by_cases c : j = i.val
    · rw [ifp c, hi2, get_index log i (by scalar_tac), c]
    · rw [ifn c]
      exact hinv j (by omega)
  · rename_i hlt
    have hlt' : L ≤ i.val := by scalar_tac
    simp only [WP.spec_ok]
    exact ⟨hL, fun j hj => hinv j (by omega)⟩
termination_by L - i.val
decreasing_by scalar_decr_tac

/-- `rotate_right` by `s` places divides by `2^s` modulo 65535. -/
theorem rotate_cast (x : Std.U16) (s : Std.U32) (hs : s.val < 16) :
    ((core.num.U16.rotate_right x s).val : Z) = 2 ^ (16 - s.val) * (x.val : Z) :=
  rotateRight_cast x.bv s.val hs

theorem rotate_entries_loop.spec (L : Nat) (kernel0 kernel : Slice Std.U16) (shift : Std.U32)
    (i : Std.Usize) (hs : shift.val < 16) (hL : kernel.val.length = L) (hi : i.val ≤ L)
    (hinv : ∀ j < L, zf kernel j
      = if j < i.val then 2 ^ (16 - shift.val) * zf kernel0 j else zf kernel0 j) :
    engine.fwht.rotate_entries_loop kernel shift i ⦃ res =>
      res.val.length = L ∧ ∀ j < L, zf res j = 2 ^ (16 - shift.val) * zf kernel0 j ⦄ := by
  unfold engine.fwht.rotate_entries_loop
  simp only []
  split
  · rename_i hlt
    have hlt' : i.val < L := by scalar_tac
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨s, hs'⟩
    step as ⟨i4, hi4⟩
    refine rotate_entries_loop.spec L kernel0 s shift i4 hs (by rw [hs', length_set, hL])
      (by omega) ?_
    intro j hj
    rw [hs', zf_set _ _ _ _ (by omega)]
    by_cases c : j = i.val
    · rw [ifp c, ifp (by omega), hi3, rotate_cast _ _ hs, hi2, sget_index kernel i (by omega), c]
      have := hinv i.val (by omega)
      rw [ifn (by omega)] at this
      rw [← this]
      rfl
    · rw [ifn c, hinv j hj]
      by_cases c2 : j < i.val
      · rw [ifp c2, ifp (by omega)]
      · rw [ifn c2, ifn (by omega)]
  · rename_i hlt
    have hlt' : L ≤ i.val := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨hL, ?_⟩
    intro j hj
    rw [hinv j hj, ifp (by omega)]
termination_by L - i.val
decreasing_by scalar_decr_tac

/-- The kernel production generates for `2^k` positions: the transform of the logarithm table
with zero at zero, divided by `2^k` modulo 65535. -/
@[step] theorem fill_log_walsh.spec (k : Nat) (kernel : Slice Std.U16) (log : Table)
    (hk : k ≤ 16) (hL : kernel.val.length = 2 ^ k) :
    engine.fwht.fill_log_walsh kernel log ⦃ r =>
      r.val.length = 2 ^ k ∧
      ∀ j < 2 ^ k, zf r j = 2 ^ (16 - k) * wht k (logZ log) j ⦄ := by
  unfold engine.fwht.fill_log_walsh
  simp only [engine.GF_BITS]
  have h1 := two_pow_le k k (Nat.le_refl _) hk
  have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
  step with copy_logarithms_loop.spec (2 ^ k) kernel log 0#usize hL h1.2 (by simp) (by simp)
    as ⟨kernel1, hl1, hk1⟩
  step as ⟨kernel2, hk2⟩
  have hl2 : kernel2.val.length = 2 ^ k := by rw [hk2, length_set, hl1]
  have hz2 : ∀ j < 2 ^ k, zf kernel2 j = logZ log j := by
    intro j hj
    rw [hk2, zf_set _ _ _ _ (by simp; omega)]
    unfold logZ
    by_cases c : j = 0
    · rw [ifp c, ifp (by simpa using c)]
      rfl
    · rw [ifn c, ifn (by simpa using c)]
      unfold zf
      rw [hk1 j hj]
  step with transform.spec k kernel2 (Slice.len kernel2) hk hl2 (by simp; omega)
    (by intro j h1 h2; simp at h1; omega) as ⟨kernel3, hl3, hk3⟩
  have hz3 : ∀ j < 2 ^ k, zf kernel3 j = wht k (logZ log) j := by
    intro j hj
    rw [hk3 j hj]
    exact wht_congr k _ _ hz2 j
  step with log2_loop.spec k 0#u32 (Slice.len kernel3) (by simp; omega) (by simp; omega)
    as ⟨shift, hshift⟩
  step as ⟨i2, hi2⟩
  have hi2' : i2.val = 16 := by
    rw [hi2, UScalar.cast_val_eq]
    rfl
  split
  · rename_i hlt
    have hlt' : k < 16 := by scalar_tac
    step with rotate_entries_loop.spec (2 ^ k) kernel3 kernel3 shift 0#usize (by omega) hl3
      (by simp) (by intro j hj; simp) as ⟨r, hr1, hr2⟩
    refine ⟨hr1, fun j hj => ?_⟩
    rw [hr2 j hj, hz3 j hj, hshift, Nat.zero_add]
  · rename_i hlt
    have hlt' : k = 16 := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨hl3, fun j hj => ?_⟩
    rw [hz3 j hj, hlt']
    simp

/-! ## The Walsh kernels -/

@[step] theorem log_walsh.spec (k : Nat) (n : Std.Usize) (log : Table)
    (hk : k ≤ 16) (hn : n.val = 2 ^ k) :
    engine.fwht.new_log_walsh n log ⦃ r =>
      r.val.length = 2 ^ k ∧
      ∀ j < 2 ^ k, zf r.slice j = 2 ^ (16 - k) * wht k (logZ log) j ⦄ := by
  unfold engine.fwht.new_log_walsh
  step as ⟨kernel, hv, hlen⟩
  simp only [alloc.vec.Vec.deref_mut, lift]
  step with fill_log_walsh.spec k kernel.slice log hk (by rw [← hn, ← hlen]; rfl)
    as ⟨s1, h1, h2⟩
  exact ⟨h1, h2⟩

theorem xor_lt (a b : Nat) (ha : a < 65536) (hb : b < 65536) : a ^^^ b < 65536 := by
  have ha' : a < 2 ^ 16 := by omega
  have hb' : b < 2 ^ 16 := by omega
  have := Nat.xor_lt_two_pow ha' hb'
  omega

/-- The sum of `logZ` over erased positions other than `i` is the sum of table entries. -/
theorem sum_logZ (log : Table) (E : Finset Nat) (i : Nat) :
    ∑ j ∈ E.erase i, logZ log (i ^^^ j) = ((∑ j ∈ E.erase i, get log (i ^^^ j) : Nat) : Z) := by
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro j hj
  have hne : i ^^^ j ≠ 0 := by
    rw [Ne, Nat.xor_eq_zero_iff]
    exact fun e => (mem_erase.1 hj).1 e.symm
  unfold logZ
  rw [ifn hne]

theorem deref_eq {α : Type} (v : alloc.vec.Vec α) : alloc.vec.Vec.deref v = v.slice := by
  rw [Slice.eq_iff]
  simp [alloc.vec.Vec.deref]
  rfl

end
end commonware_cryptography.reed_solomon.fwht
