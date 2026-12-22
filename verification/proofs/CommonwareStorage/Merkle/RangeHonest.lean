module

public import CommonwareStorage.Merkle.HonestProof

/-! # `range_root` accepts the honest range proof

Production's range verifier `range.range_root` (`storage/src/merkle/proof/range.rs`), without
collection, returns the honest root `honestRootN` when given the honest proof digests
`proofDigests` of the locations `[s, e)` of a structure, for any number of inactive peaks:
`range_list` rebuilds each overlapping peak from its sibling digests (`sibsN`) and lists the honest
peak digests re-cut around them (`recutN`), and `fold_peaks` folds that list as it folds the honest
peak digests. Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal.range_complete
open commonware_storage.merkle.proof
open commonware_storage.merkle.formal

variable {N D E : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N} (law : Lawful H A nodes) {AE : merkle.proof.LeafBytes E}
  (ae : ∀ e, ∃ s, ∀ scratch, ∃ scratch', AE.as_bytes e scratch = ok (s, scratch'))

/-! ## List facts -/

theorem rh_drop_cons {α : Type _} (l r : List α) (c : Nat) (x : α) (h : l.drop c = x :: r) :
    ∃ hc : c < l.length, l[c] = x := by
  have h1 := congrArg (fun l => l[0]?) h
  simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at h1
  exact List.getElem?_eq_some_iff.mp h1

theorem rh_drop_append {α : Type _} (l a b : List α) (c : Nat) (h : l.drop c = a ++ b) :
    l.drop (c + a.length) = b := by
  rw [show l.drop (c + a.length) = (l.drop c).drop a.length by simp [List.drop_drop], h]
  simp

theorem rh_take_join {α : Type _} (l : List α) (a b d : Nat) (h1 : a ≤ b) (h2 : b ≤ d) :
    (l.drop a).take (b - a) ++ (l.drop b).take (d - b) = (l.drop a).take (d - a) := by
  rw [show d - a = (b - a) + (d - b) by omega, List.take_add]
  simp only [List.drop_drop]
  rw [show a + (b - a) = b by omega]

theorem rh_filter {α : Type _} (p : α → Bool) :
    ∀ (l : List α) (a b : Nat), a ≤ b → b ≤ l.length →
    (∀ j (h : j < l.length), (p l[j] = true ↔ a ≤ j ∧ j < b)) →
    l.filter p = (l.drop a).take (b - a)
  | [], a, b, _, _, _ => by simp
  | x :: xs, a, b, hab, hb, h => by
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero] at h0
    have hs : ∀ j (hj : j < xs.length), (p xs[j] = true ↔ a - 1 ≤ j ∧ j < b - 1) := by
      intro j hj
      have := h (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rw [this]
      constructor <;> intro h' <;> omega
    have ih := rh_filter p xs (a - 1) (b - 1) (by omega) (by simp at hb; omega) hs
    rw [List.filter_cons]
    by_cases ha : a = 0
    · subst ha
      by_cases hb0 : b = 0
      · have : p x = false := by
          cases hpx : p x
          · rfl
          · exact absurd (h0.mp hpx).2 (by omega)
        subst hb0
        simp [this, ih]
      · have : p x = true := h0.mpr ⟨le_refl _, by omega⟩
        simp only [this, ite_true, ih]
        obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
        simp
    · have : p x = false := by
        cases hpx : p x
        · rfl
        · exact absurd (h0.mp hpx).1 (by omega)
      simp only [this, ih, Bool.false_eq_true, ite_false]
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      rw [List.drop_succ_cons, show b - (a' + 1) = b - 1 - (a' + 1 - 1) by omega]
      simp only [Nat.add_sub_cancel]

/-! ## Folding and bagging lists -/

theorem rh_foldFrom (l : List D) : ∀ m i c acc, c - i = m → i ≤ c → c ≤ l.length →
    foldFromN law l acc i c = some (((l.drop i).take (c - i)).foldl (foldF law) acc) := by
  intro m
  induction m with
  | zero =>
    intro i c acc hm h1 h2
    rw [foldFromN, if_pos (by omega)]
    simp [show c - i = 0 by omega]
  | succ m ih =>
    intro i c acc hm h1 h2
    rw [foldFromN, if_neg (by omega), dif_pos (by omega), ih (i + 1) c _ (by omega) (by omega) h2,
      List.drop_eq_getElem_cons (by omega : i < l.length),
      show c - i = (c - (i + 1)) + 1 by omega, List.take_succ_cons, List.foldl_cons]

theorem rh_foldList (l : List D) (c : Nat) (hc : 0 < c) (hl : c ≤ l.length) (h0 : 0 < l.length) :
    foldList law (l.take c) = foldFromN law l l[0] 1 c := by
  rw [rh_foldFrom law l _ 1 c _ rfl (by omega) hl]
  cases l with
  | nil => simp at h0
  | cons x xs =>
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    simp [foldList]

theorem rh_bagList (l : List D) : ∀ m i (h : i < l.length), l.length - i = m →
    bagList law (l.drop i) = some (bagBackN law l i h) := by
  intro m
  induction m with
  | zero => intro i h hm; omega
  | succ m ih =>
    intro i h hm
    rw [List.drop_eq_getElem_cons h, bagBackN]
    by_cases hn : i + 1 < l.length
    · rw [dif_pos hn, List.drop_eq_getElem_cons hn]
      simp only [bagList]
      rw [← List.drop_eq_getElem_cons hn, ih (i + 1) hn (by omega)]
      rfl
    · rw [dif_neg hn, List.drop_of_length_le (by omega)]
      rfl

theorem rh_foldList_len (l : List D) (c : Nat) (hc : c ≤ l.length) :
    (foldList law (l.take c)).toList.length = leadN c := by
  cases c with
  | zero => simp [foldList, leadN]
  | succ c =>
    cases l with
    | nil => simp at hc
    | cons x xs => simp [foldList, leadN]

theorem rh_bagList_len (l : List D) (t : Nat) :
    (bagList law (l.drop t)).toList.length = trailN t l.length := by
  by_cases h : t < l.length
  · rw [rh_bagList law l _ t h rfl]; simp [trailN, h]
  · rw [List.drop_of_length_le (by omega)]; simp [bagList, trailN, h]

/-! ## Rebuilding from the honest siblings -/

theorem rh_sibsN_inside (s e : Nat) (p : Std.U64) (n f : Nat) (h1 : s ≤ f)
    (h2 : f + 2 ^ n ≤ e) :
    sibsN law s e p n f = [] := by
  have := Nat.two_pow_pos n
  cases n with
  | zero => simp only [sibsN]; rw [if_neg (by simp only [Nat.pow_zero] at h2; omega)]
  | succ n => rw [sibsN, if_neg (by omega), if_pos ⟨h1, h2⟩]

include ae in
/-- `rebuildN` over the honest siblings of a subtree, from cursor `c`, is its honest digest. -/
theorem rh_rebuildN (s e : Nat) (els : List E) (sibs : List D) (el : Nat → Slice Std.U8)
    (hel : ∀ i, s ≤ i → i < e → ∃ h : i - s < els.length, elemF ae els[i - s] = el i) :
    ∀ n (p : Std.U64) (f c : Nat) (rest : List D), n < 64 → f + 2 ^ n ≤ U64.max →
      sibs.drop c = (sibsN law s e p n f).map (fun t => treeN law el t.1 t.2.1 t.2.2) ++ rest →
      rebuildN law ae s e els sibs p n f c =
        some (treeN law el p n f, c + (sibsN law s e p n f).length) := by
  intro n
  induction n with
  | zero =>
    intro p f c rest hn hf hs
    rw [rebuildN, if_neg (by omega)]
    by_cases hout : e ≤ f ∨ f + 1 ≤ s
    · rw [if_pos (by simp only [Nat.pow_zero]; omega)]
      have hsib : sibsN law s e p 0 f = [(p, 0, f)] := by simp only [sibsN]; rw [if_pos hout]
      rw [hsib] at hs ⊢
      obtain ⟨hc, hx⟩ := rh_drop_cons _ _ _ _ hs
      rw [dif_pos hc, hx]
      simp
    · rw [if_neg (by simp only [Nat.pow_zero]; omega), if_pos rfl]
      have hsib : sibsN law s e p 0 f = [] := by simp only [sibsN]; rw [if_neg hout]
      obtain ⟨h, he⟩ := hel f (by omega) (by omega)
      rw [dif_pos h, he, hsib]
      simp [treeN]
  | succ n ih =>
    intro p f c rest hn hf hs
    have hp := Nat.two_pow_pos n
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    rw [rebuildN, if_neg (by omega)]
    by_cases hout : e ≤ f ∨ f + 2 ^ (n + 1) ≤ s
    · rw [if_pos (by omega)]
      have hsib : sibsN law s e p (n + 1) f = [(p, n + 1, f)] := by rw [sibsN, if_pos hout]
      rw [hsib] at hs ⊢
      obtain ⟨hc, hx⟩ := rh_drop_cons _ _ _ _ hs
      rw [dif_pos hc, hx]
      simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by simp only [Nat.add_sub_cancel]; omega)]
      simp only [Nat.add_sub_cancel]
      by_cases hin : s ≤ f ∧ f + 2 ^ (n + 1) ≤ e
      · have hsib : sibsN law s e p (n + 1) f = [] := by rw [sibsN, if_neg hout, if_pos hin]
        rw [hsib] at hs ⊢
        have hl := rh_sibsN_inside law s e (childrenN law p (n + 1)).1 n f (by omega) (by omega)
        have hr := rh_sibsN_inside law s e (childrenN law p (n + 1)).2 n (f + 2 ^ n) (by omega)
          (by omega)
        rw [ih _ f c rest (by omega) (by omega) (by rw [hl]; simpa using hs)]
        simp only [hl, List.length_nil, Nat.add_zero]
        rw [ih _ (f + 2 ^ n) c rest (by omega) (by omega) (by rw [hr]; simpa using hs)]
        simp [treeN, hr]
      · have hsib : sibsN law s e p (n + 1) f =
            sibsN law s e (childrenN law p (n + 1)).1 n f ++
              sibsN law s e (childrenN law p (n + 1)).2 n (f + 2 ^ n) := by
          rw [sibsN, if_neg hout, if_neg hin]
        rw [hsib] at hs ⊢
        simp only [List.map_append, List.append_assoc] at hs
        rw [ih _ f c _ (by omega) (by omega) hs]
        simp only
        have hs2 := rh_drop_append _ _ _ _ hs
        simp only [List.length_map] at hs2
        rw [ih _ (f + 2 ^ n) _ rest (by omega) (by omega) hs2]
        simp [treeN, Nat.add_assoc]

include ae in
/-- `rebuildPeaksN` over the honest siblings of the peaks `[k, last)` gives their honest
digests. -/
theorem rh_rebuildPeaks (s e : Nat) (els : List E) (sibs : List D) (el : Nat → Slice Std.U8)
    (hel : ∀ i, s ≤ i → i < e → ∃ h : i - s < els.length, elemF ae els[i - s] = el i)
    (peaks : List element.Peak) (last : Nat) (hl : last ≤ peaks.length)
    (hpk : ∀ j (h : j < peaks.length), peaks[j].height.val < 64 ∧
      peaks[j].start.val + 2 ^ peaks[j].height.val ≤ U64.max) :
    ∀ m k c, last - k = m → k ≤ last →
      sibs.drop c = ((peaks.drop k).take (last - k)).flatMap (fun pk =>
        (sibsN law s e pk.position pk.height.val pk.start.val).map
          (fun t => treeN law el t.1 t.2.1 t.2.2)) →
      rebuildPeaksN law ae s e els sibs peaks k last c =
        some (((peaks.drop k).take (last - k)).map (peakDigestN law el),
          c + (((peaks.drop k).take (last - k)).flatMap (fun pk =>
            sibsN law s e pk.position pk.height.val pk.start.val)).length) := by
  intro m
  induction m with
  | zero =>
    intro k c hm hk hs
    rw [rebuildPeaksN, dif_pos (Or.inl (by omega))]
    simp [show last - k = 0 by omega]
  | succ m ih =>
    intro k c hm hk hs
    have hk' : k < peaks.length := by omega
    rw [rebuildPeaksN, dif_neg (by omega)]
    rw [List.drop_eq_getElem_cons hk', show last - k = (last - (k + 1)) + 1 by omega,
      List.take_succ_cons, List.flatMap_cons] at hs
    rw [rh_rebuildN law ae s e els sibs el hel _ _ _ c _ (hpk k hk').1 (hpk k hk').2 hs]
    simp only
    have hs2 := rh_drop_append _ _ _ _ hs
    simp only [List.length_map] at hs2
    rw [ih (k + 1) _ (by omega) (by omega) hs2]
    rw [List.drop_eq_getElem_cons hk', show last - k = (last - (k + 1)) + 1 by omega,
      List.take_succ_cons]
    simp [peakDigestN, Nat.add_assoc]

/-! ## Which peaks lie before, over and after the range -/

/-- Over valid peaks, the peak at `first`, the first that does not end before `s < n`, exists and
starts at or before `s`. -/
theorem rh_first_holds (peaks : List element.Peak) (n s : Nat) (v : ValidFrom peaks 0 n)
    (hsn : s < n) (first : Nat)
    (h4 : ∀ j (h : j < peaks.length), j < first → EndsBefore peaks[j] s)
    (h5 : ∀ h : first < peaks.length, ¬EndsBefore peaks[first] s) :
    ∃ h : first < peaks.length, peaks[first].start.val ≤ s := by
  obtain ⟨j, hj, hh⟩ := validFrom_cover peaks 0 n v s (by omega) hsn
  simp only [HoldsLoc] at hh
  have hjf : first ≤ j := by
    by_contra hc
    have := h4 j hj (by omega)
    simp only [EndsBefore] at this
    omega
  have hf : first < peaks.length := by omega
  refine ⟨hf, ?_⟩
  by_cases he : j = first
  · subst he; exact hh.2.1
  · have hm := validFrom_mono peaks 0 n v first j hf hj (by omega)
    have := hh.2.1
    have := Nat.two_pow_pos peaks[first].height.val
    omega

theorem rh_classify (peaks : List element.Peak) (n s e : Nat) (v : ValidFrom peaks 0 n)
    (first last : Nat) (hfl : first ≤ last) (hl : last ≤ peaks.length)
    (h4 : ∀ j (h : j < peaks.length), j < first → EndsBefore peaks[j] s)
    (h5 : ∀ h : first < peaks.length, ¬EndsBefore peaks[first] s)
    (h6 : ∀ j (h : j < peaks.length), first ≤ j → j < last → peaks[j].start.val < e)
    (h7 : ∀ h : last < peaks.length, e ≤ peaks[last].start.val) :
    peaks.filter (IsBefore s) = peaks.take first ∧
    peaks.filter (IsOver s e) = (peaks.drop first).take (last - first) ∧
    peaks.filter (IsAfter s e) = peaks.drop last := by
  have hb : ∀ j (h : j < peaks.length), (IsBefore s peaks[j] = true ↔ j < first) := by
    intro j h
    have := Nat.two_pow_pos peaks[j].height.val
    simp only [IsBefore, decide_eq_true_eq]
    constructor
    · intro hj
      by_contra hc
      have hf : first < peaks.length := by omega
      have h5' := h5 hf
      have g := validFrom_get peaks 0 n v first hf
      have := Nat.two_pow_pos peaks[first].height.val
      simp only [EndsBefore] at h5'
      by_cases hjf : j = first
      · subst hjf; exact h5' ⟨g.2.1, by omega, by omega⟩
      · have := validFrom_mono peaks 0 n v first j hf h (by omega)
        exact h5' ⟨g.2.1, by omega, by omega⟩
    · intro hj
      have := h4 j h hj
      simp only [EndsBefore] at this
      omega
  have ha : ∀ j (h : j < peaks.length), last ≤ j → e ≤ peaks[j].start.val := by
    intro j h hj
    have hl' : last < peaks.length := by omega
    have := h7 hl'
    by_cases hjl : j = last
    · subst hjl; exact this
    · have := validFrom_mono peaks 0 n v last j hl' h (by omega)
      have := Nat.two_pow_pos peaks[last].height.val
      omega
  refine ⟨?_, ?_, ?_⟩
  · have := rh_filter (IsBefore s) peaks 0 first (by omega) (by omega)
      (fun j h => by rw [hb j h]; omega)
    simpa using this
  · refine rh_filter _ peaks first last hfl hl (fun j h => ?_)
    have hbj := hb j h
    simp only [IsOver, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · by_contra hc
        have := hbj.mpr (by omega)
        rw [h1] at this
        cases this
      · by_contra hc
        have := ha j h (by omega)
        omega
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h6 j h h1 h2⟩
      cases hx : IsBefore s peaks[j]
      · rfl
      · exact absurd (hbj.mp hx) (by omega)
  · have := rh_filter (IsAfter s e) peaks last peaks.length hl (le_refl _) (fun j h => by
      have hbj := hb j h
      simp only [IsAfter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h⟩
        by_contra hc
        by_cases hjf : j < first
        · have := hbj.mpr hjf
          rw [h1] at this
          cases this
        · have := h6 j h (by omega) (by omega)
          omega
      · rintro ⟨h1, -⟩
        refine ⟨?_, ha j h h1⟩
        cases hx : IsBefore s peaks[j]
        · rfl
        · exact absurd (hbj.mp hx) (by omega))
    rw [this, List.take_of_length_le (by simp)]

/-- The honest proof digests, cut where `range_list` reads them. -/
theorem rh_digests (el : Nat → Slice Std.U8) (s e I : Nat) (peaks : List element.Peak)
    (first last c a : Nat)
    (hB : peaks.filter (IsBefore s) = peaks.take first)
    (hO : peaks.filter (IsOver s e) = (peaks.drop first).take (last - first))
    (hA : peaks.filter (IsAfter s e) = peaks.drop last)
    (hfl : first ≤ last) (hl : last ≤ peaks.length)
    (hc : c = if backwardF law then min I first else first)
    (ha : a = if backwardF law then min (I - last) (peaks.length - last)
      else peaks.length - last) :
    proofDigests law el s e I peaks =
      (foldList law ((peaks.map (peakDigestN law el)).take c)).toList ++
      ((peaks.map (peakDigestN law el)).drop c).take (first - c) ++
      ((peaks.map (peakDigestN law el)).drop last).take a ++
      (bagList law ((peaks.map (peakDigestN law el)).drop (last + a))).toList ++
      ((peaks.drop first).take (last - first)).flatMap (fun pk =>
        (sibsN law s e pk.position pk.height.val pk.start.val).map
          (fun t => treeN law el t.1 t.2.1 t.2.2)) := by
  have hlB : (peaks.take first).length = first := by simp; omega
  have hlO : ((peaks.drop first).take (last - first)).length = last - first := by simp; omega
  have hlA : (peaks.drop last).length = peaks.length - last := by simp
  have hcf : c ≤ first := by rw [hc]; split <;> omega
  simp only [proofDigests, hB, hO, hA, hlB, hlO, hlA, show first + (last - first) = last by omega,
    ← hc, ← ha]
  simp only [List.map_take, List.map_drop, List.take_take, List.drop_take, List.drop_drop,
    Nat.min_eq_left hcf]

/-! ## Counting the siblings -/

theorem rh_sibsN_split (s e : Nat) (p : Std.U64) (n f : Nat)
    (h : ¬(e ≤ f ∨ f + 2 ^ (n + 1) ≤ s)) :
    (sibsN law s e p (n + 1) f).length =
      (sibsN law s e (childrenN law p (n + 1)).1 n f).length +
        (sibsN law s e (childrenN law p (n + 1)).2 n (f + 2 ^ n)).length := by
  have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
  rw [sibsN, if_neg h]
  split_ifs with hin
  · rw [rh_sibsN_inside law s e _ n f (by omega) (by omega),
      rh_sibsN_inside law s e _ n (f + 2 ^ n) (by omega) (by omega)]
    rfl
  · simp

/-- `sibling_count` counts the honest siblings of a subtree. -/
theorem rh_sibling_count (s e : Std.U64) (n : Nat) : ∀ (height : Std.U32) (first p : Std.U64),
    height.val = n → n < 64 → first.val + 2 ^ n ≤ U64.max →
    (sibsN law s.val e.val p n first.val).length ≤ Usize.max →
    range.sibling_count height first s e ⦃ r =>
      r.val = (sibsN law s.val e.val p n first.val).length ⦄ := by
  induction n with
  | zero =>
    intro height first p hn hb hf hl
    unfold range.sibling_count
    simp only [sibsN]
    step*
  | succ n ih =>
    intro height first p hn hb hf hl
    unfold range.sibling_count
    have hpos := Nat.two_pow_pos n
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Nat.pow_succ]; omega
    have hsplit := rh_sibsN_split law s.val e.val p n first.val
    have hrec : ∀ (i2 : Std.U32) (f2 : Std.U64), i2.val = n →
        (f2.val = first.val ∨ f2.val = first.val + 2 ^ n) →
        ¬(e.val ≤ first.val ∨ first.val + 2 ^ (n + 1) ≤ s.val) →
        range.sibling_count i2 f2 s e ⦃ r =>
          r.val = (sibsN law s.val e.val (if f2.val = first.val then (childrenN law p (n + 1)).1
            else (childrenN law p (n + 1)).2) n f2.val).length ⦄ := by
      intro i2 f2 h1 hf2 h3
      have hl' := hsplit h3
      rcases hf2 with hf2 | hf2
      · rw [if_pos hf2]
        exact ih i2 f2 _ h1 (by omega) (by omega) (by rw [hf2]; omega)
      · rw [if_neg (by omega)]
        exact ih i2 f2 _ h1 (by omega) (by omega) (by rw [hf2]; omega)
    have hi2 : ∀ i2 : Std.U32, i2.val = height.val - 1 → i2.val = n := fun i2 h => by omega
    step*
    all_goals clear hrec ih hi2
    all_goals try rw [hn] at i1_post
    all_goals try (have hi2' : i2.val = n := by omega
                   rw [hi2'] at half_post)
    · rw [sibsN, if_pos (Or.inl (show e.val ≤ first.val from ‹first ≥ e›))]; simp
    · have hi : i1.val ≤ i.val := ‹i ≥ i1›
      rw [sibsN, if_pos (Or.inr (by omega))]; simp
    · rw [u64_max_val]; omega
    · exfalso
      have : i3.val < half.val := ‹half > i3›
      rw [u64_rmax] at i3_post
      omega
    all_goals try
      (have hne : ¬e.val ≤ first.val := fun h => ‹¬first ≥ e› h
       have hi4 : i4.val = first.val + 2 ^ n := by rw [i4_post, half_post]
       have hne2 : ¬first.val + 2 ^ n = first.val := by omega
       simp only [hi4, if_true, hne2, if_false] at left_post right_post)
    · have hi : i.val < i1.val := Nat.lt_of_not_le ‹¬i ≥ i1›
      have hs := hsplit (by omega)
      have : i5.val < left.val := ‹left > i5›
      exfalso
      omega
    · have hi : i.val < i1.val := Nat.lt_of_not_le ‹¬i ≥ i1›
      have hs := hsplit (by omega)
      rw [r_post, left_post, right_post, hs]
    · rw [u64_max_val]; omega
    · exfalso
      have : i3.val < half.val := ‹half > i3›
      rw [u64_rmax] at i3_post
      omega
    · have hi : s.val ≤ first.val := Nat.le_of_not_lt ‹¬first < s›
      have hs := hsplit (by omega)
      have : i5.val < left.val := ‹left > i5›
      exfalso
      omega
    · have hi : s.val ≤ first.val := Nat.le_of_not_lt ‹¬first < s›
      have hs := hsplit (by omega)
      rw [r_post, left_post, right_post, hs]

/-- `total_siblings` counts the honest siblings of the peaks `[k, last)`. -/
theorem rh_total (peaks : Slice element.Peak) (last : Std.Usize) (s e : Std.U64)
    (hl : last.val ≤ peaks.length)
    (hpk : ∀ j (h : j < peaks.val.length), peaks.val[j].height.val < 64 ∧
      peaks.val[j].start.val + 2 ^ peaks.val[j].height.val ≤ U64.max) (m : Nat) :
    ∀ (k : Std.Usize), last.val - k.val = m → k.val ≤ last.val →
      (((peaks.val.drop k.val).take (last.val - k.val)).flatMap (fun pk =>
        sibsN law s.val e.val pk.position pk.height.val pk.start.val)).length ≤ Usize.max →
      range.total_siblings peaks k last s e ⦃ r => ∃ v : Std.Usize, r = some v ∧
        v.val = (((peaks.val.drop k.val).take (last.val - k.val)).flatMap (fun pk =>
          sibsN law s.val e.val pk.position pk.height.val pk.start.val)).length ⦄ := by
  induction m with
  | zero =>
    intro k hm hk hlen
    unfold range.total_siblings
    step*
    all_goals exact ⟨_, rfl, by simp [show last.val - k.val = 0 by omega]⟩
  | succ m ih =>
    intro k hm hk hlen
    have hk' : k.val < peaks.val.length := by simp only [Slice.length] at hl; omega
    have hsc : ∀ q : element.Peak, q.height.val < 64 →
        q.start.val + 2 ^ q.height.val ≤ U64.max →
        (sibsN law s.val e.val q.position q.height.val q.start.val).length ≤ Usize.max →
        range.sibling_count q.height q.start s e ⦃ r =>
          r.val = (sibsN law s.val e.val q.position q.height.val q.start.val).length ⦄ :=
      fun q h1 h2 h3 =>
        rh_sibling_count law s e q.height.val q.height q.start q.position rfl h1 h2 h3
    have hdec : (peaks.val.drop k.val).take (last.val - k.val) = peaks.val[k.val] ::
        (peaks.val.drop (k.val + 1)).take (last.val - (k.val + 1)) := by
      rw [List.drop_eq_getElem_cons hk',
        show last.val - k.val = (last.val - (k.val + 1)) + 1 by omega,
        List.take_succ_cons]
    have hlen2 := hlen
    rw [hdec, List.flatMap_cons, List.length_append] at hlen2
    have hpk' := hpk k.val hk'
    unfold range.total_siblings
    step*
    all_goals try subst p_post
    all_goals try (have hi1 : i1.val = k.val + 1 := i1_post)
    all_goals try rw [hi1] at o_post1
    have hv : val = v := by
      rw [o_post, ‹cf = core.ops.control_flow.ControlFlow.Continue val›] at cf_post
      simpa using cf_post
    subst hv
    refine ⟨_, rfl, ?_⟩
    rw [hdec, List.flatMap_cons, List.length_append, i3_post, count_post, o_post1]

/-! ## The layout -/

theorem rh_spec_and {α : Type _} {m : Result α} {P Q : α → Prop} (h1 : m ⦃ x => P x ⦄)
    (h2 : m ⦃ x => Q x ⦄) : m ⦃ x => P x ∧ Q x ⦄ := by
  cases m <;> simp_all

/-- Over valid peaks, `range_layout` finds a peak overlapping a nonempty range inside the
structure. -/
theorem rh_layout_some (peaks : Slice element.Peak) (inactive : Std.Usize) (backward : Bool)
    (s e : Std.U64) (n : Nat) (v : ValidFrom peaks.val 0 n) (hse : s.val < e.val) (hsn : s.val < n)
    (hI : inactive.val ≤ peaks.length) :
    range.range_layout peaks inactive backward s e ⦃ o => o ≠ none ⦄ := by
  unfold range.range_layout
  step*
  · exfalso
    obtain ⟨hf, hst⟩ := rh_first_holds peaks.val n s.val v hsn first.val
      (fun j h hj => first_post2 j h (Nat.zero_le _) hj) first_post3
    subst_vars
    have := last_post3 hf
    omega
  all_goals (split <;> split <;> step*)

/-- The honest proof digests are the entries `range_list` reads before the siblings, then the
siblings of the overlapping peaks. -/
theorem rh_layout_digests (el : Nat → Slice Std.U8) (s e I n : Nat) (peaks : List element.Peak)
    (v : ValidFrom peaks 0 n) (first last folded la : Nat) (hl1 : first < last)
    (hl2 : last ≤ peaks.length)
    (h4 : ∀ j (h : j < peaks.length), j < first → EndsBefore peaks[j] s)
    (h5 : ∀ h : first < peaks.length, ¬EndsBefore peaks[first] s)
    (h6 : ∀ j (h : j < peaks.length), first ≤ j → j < last → peaks[j].start.val < e)
    (h7 : ∀ h : last < peaks.length, e ≤ peaks[last].start.val)
    (hl8 : folded = if backwardF law then min I first else first)
    (hl9 : la = if backwardF law then min (I - last) (peaks.length - last)
      else peaks.length - last) :
    ∃ P, proofDigests law el s e I peaks = P ++
        ((peaks.drop first).take (last - first)).flatMap (fun pk =>
          (sibsN law s e pk.position pk.height.val pk.start.val).map
            (fun t => treeN law el t.1 t.2.1 t.2.2)) ∧
      P.length = leadN folded + (first - folded) + la + trailN (last + la) peaks.length := by
  obtain ⟨hB, hO, hA⟩ := rh_classify peaks n s e v first last hl1.le hl2 h4 h5 h6 h7
  rw [rh_digests law el s e I peaks first last folded la hB hO hA hl1.le hl2 hl8 hl9]
  refine ⟨_, rfl, ?_⟩
  have hf : folded ≤ first := by rw [hl8]; split <;> omega
  have ha : la ≤ peaks.length - last := by rw [hl9]; split <;> omega
  simp only [List.length_append, List.length_take, List.length_drop, List.length_map]
  rw [rh_foldList_len law _ folded (by simp; omega), rh_bagList_len]
  simp only [List.length_map]
  omega

/-! ## `range_list` returns -/

omit law ae in
/-- A `?` on an `ok_or` that broke out: the option was `None`. -/
theorem ok_or_break_none {α ε : Type _} (o : Option α) (r : core.result.Result α ε)
    (cf : core.ops.control_flow.ControlFlow (core.result.Result Never ε) α)
    (res : core.result.Result Never ε)
    (post : match r with
      | .Ok v => cf = core.ops.control_flow.ControlFlow.Continue v
      | .Err e => cf = core.ops.control_flow.ControlFlow.Break (core.result.Result.Err e))
    (hp : ∀ v, r = .Ok v ↔ o = some v)
    (h : cf = core.ops.control_flow.ControlFlow.Break res) : o = none := by
  rcases r with v | e'
  · simp_all
  · rcases o with _ | w
    · rfl
    · have := (hp w).mpr rfl
      simp at this

omit law ae in
theorem branch_ok_eq {T E : Type _} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) =
      ok (.Continue v) := rfl

set_option maxHeartbeats 4000000 in
include law ae in
theorem rh_range_list_ok (n : Std.U64) (I : Std.Usize) (s count : Std.U64) (els : Slice E)
    (digests : Slice D) (el : Nat → Slice Std.U8) (peaks : alloc.vec.Vec element.Peak)
    (hpk : peaksF law n = some peaks) (small : peaks.length ≤ 64)
    (valid : ValidFrom peaks.val 0 n.val) (pos : 0 < count.val)
    (inside : s.val + count.val ≤ n.val) (hI : I.val ≤ peaks.length)
    (hels : els.length = count.val)
    (helem : ∀ i (h : i < els.val.length), elemF ae els.val[i] = el (s.val + i))
    (hd : digests.val = proofDigests law el s.val (s.val + count.val) I.val
      peaks.val) :
    range.range_list H AE nodes n I s count els digests false (alloc.vec.Vec.new (Std.U64 × D))
      ⦃ r => ∃ L, r.1 = .Ok L ⦄ := by
  have hpeaks : H.peaks nodes n = ok (some peaks) := by
    obtain ⟨x, hx, hxp⟩ := spec_exists (commonware_storage.merkle.formal.peaks.spec law n)
    rw [hx, hxp, hpk]
  have hnmax : n.val ≤ U64.max := by scalar_tac
  have hsmall : peaks.val.length ≤ 64 := small
  have hgeo : ∀ j (h : j < peaks.val.length), peaks.val[j].height.val < 64 ∧
      peaks.val[j].start.val + 2 ^ peaks.val[j].height.val ≤ U64.max := fun j h => by
    have := validFrom_get peaks.val 0 n.val valid j h
    omega
  have hel : ∀ i, s.val ≤ i → i < s.val + count.val →
      ∃ h : i - s.val < els.val.length, elemF ae els.val[i - s.val] = el i :=
    fun i h1 h2 => ⟨by simp only [Slice.length] at hels; omega,
      by rw [helem]; congr 1; omega⟩
  have hvalid : ValidFrom (alloc.vec.Vec.deref peaks).val 0 n.val := by
    simpa [deref_val] using valid
  have hlay := fun (b : Bool) (e : Std.U64) (he : e.val = s.val + count.val) =>
    rh_spec_and (rh_layout_some (alloc.vec.Vec.deref peaks) I b s e n.val hvalid (by omega)
      (by omega) (by simpa [Slice.length, deref_val] using hI))
      (range_layout.spec (alloc.vec.Vec.deref peaks) I b s e)
  have htot := fun (first last : Std.Usize) (e : Std.U64) (hfl : first.val ≤ last.val)
    (hl : last.val ≤ (alloc.vec.Vec.deref peaks).length) hlen =>
    rh_total law (alloc.vec.Vec.deref peaks) last s e hl (by simpa [deref_val] using hgeo)
      (last.val - first.val) first rfl hfl hlen
  unfold range.range_list
  simp only [hpeaks, core.option.Option.ok_or_some, branch_ok_eq, Std.bind_ok, bind_tc_ok]
  step*
  case h2 => exact absurd (b_post.mpr (by simpa using hvalid)) ‹¬b = true›
  obtain ⟨layout, hlay⟩ := Option.ne_none_iff_exists'.mp o1_post
  have hr1 := (r1_post layout).mpr hlay
  subst hr1
  rw [‹cf1 = core.ops.control_flow.ControlFlow.Continue val1›] at cf1_post
  simp only [core.ops.control_flow.ControlFlow.Continue.injEq] at cf1_post
  have e := cf1_post.symm
  subst e
  step*
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9⟩ := o1_post1 layout hlay
  simp only [Slice.length, deref_val, b1_post] at hl2 hl3 hl4 hl5 hl6 hl7 hl8 hl9
  simp only [end_post] at hl6 hl7
  have hla : layout.listed_after.val ≤ peaks.val.length - layout.last.val := by
    rw [hl9]; split <;> omega
  have hfo : layout.folded.val ≤ layout.first.val := by rw [hl8]; split <;> omega
  have hdlen : (alloc.vec.Vec.deref peaks).length = peaks.val.length := by
    simp [Slice.length, deref_val]
  have hU : 65536 ≤ Usize.max := by scalar_tac
  obtain ⟨P, hP, hPlen⟩ := rh_layout_digests law el s.val (s.val + count.val) I.val
    n.val peaks.val valid layout.first.val layout.last.val layout.folded.val
    layout.listed_after.val hl1 hl2 hl4 hl5 hl6 hl7 hl8 hl9
  rw [hP] at hd
  have hSlen : (((peaks.val.drop layout.first.val).take
      (layout.last.val - layout.first.val)).flatMap
      (fun pk => (sibsN law s.val (s.val + count.val) pk.position pk.height.val pk.start.val).map
        (fun t => treeN law el t.1 t.2.1 t.2.2))).length =
      (((peaks.val.drop layout.first.val).take (layout.last.val - layout.first.val)).flatMap
      (fun pk => sibsN law s.val (s.val + count.val) pk.position pk.height.val
        pk.start.val)).length := by
    simp [List.length_flatMap]
  have hdl := congrArg List.length hd
  simp only [List.length_append, hSlen, hPlen] at hdl
  have hdmax : digests.val.length ≤ Usize.max := digests.property
  have hrb := rh_rebuildPeaks law ae s.val (s.val + count.val) els.val (digests.val.drop P.length)
    (el) hel peaks.val layout.last.val hl2 hgeo (layout.last.val - layout.first.val)
    layout.first.val 0 rfl hl1.le (by rw [hd]; simp)
  clear hlay o1_post1 hpeaks hP o1_post
  split <;> step*
  all_goals try (split <;> step*)
  all_goals try (split <;> step*)
  all_goals try (exfalso; exact o1_post (ok_or_break_none o1 r1 cf1 _ cf1_post r1_post ‹_›))
  all_goals try (have ho2 := ok_or_break_none o2 r2 cf2 _ cf2_post r2_post ‹_›; rw [o2_post] at ho2; cases ho2)
  all_goals try (rename' val2 => siblings)
  all_goals try (rename' val3 => result)
  all_goals try (have key := try_cont r3 cf3 _ cf3_post ‹_›; subst key)
  all_goals try (have key := try_break r3 cf3 _ cf3_post ‹_›; obtain ⟨error, hr⟩ := key; subst hr)
  all_goals
    have hendv : «end».val = s.val + count.val := end_post
  -- The side conditions about the layout and the sibling count.
  all_goals try first
    | (simpa [Slice.length, deref_val] using hl2)
    | (simp only [hendv, deref_val]; omega)
  all_goals try
    (have hsv : siblings = v := by
       have h1 := (r2_post _).mp (try_cont r2 cf2 _ cf2_post ‹_›)
       rw [o2_post] at h1
       exact (Option.some.inj h1).symm
     have hsib : siblings.val = (((peaks.val.drop layout.first.val).take
         (layout.last.val - layout.first.val)).flatMap (fun pk =>
           sibsN law s.val (s.val + count.val) pk.position pk.height.val pk.start.val)).length := by
       rw [hsv, o2_post1, hendv, deref_val])
  all_goals try
    (have hhead : head.val = P.length := by
       clear hrb htot hgeo hel helem hd
       rw [hPlen]
       simp only [leadN, trailN]
       split_ifs <;> scalar_tac)
  all_goals try
    (have hdl' : digests.val.length = head.val + siblings.val := by
       rw [hd, List.length_append, hSlen, hhead, hsib])
  all_goals try
    (have hs3 : s3.val = digests.val.drop P.length := by rw [s3_post, hhead])
  all_goals try simp only at r3_post
  all_goals try (obtain ⟨ds, hds, hlist1⟩ := r3_post)
  all_goals try rw [hs3, hendv, deref_val] at hds
  all_goals try (have hds2 := hds.symm.trans hrb)
  all_goals try simp only [Option.some.injEq, Prod.mk.injEq] at hds2
  all_goals try (obtain ⟨hds1, hres⟩ := hds2)
  all_goals try
    (have hdsl : ds.length ≤ 64 := by
       rw [hds1]; simp only [List.length_map, List.length_take, List.length_drop]; omega)
  all_goals try
    (try simp only at r3_post
     rw [hs3, hendv, deref_val] at r3_post
     have h2 := r3_post.symm.trans hrb
     cases h2)
  all_goals try (have hcast : i11.val = count.val := by rw [i11_post, cast_len_u64]; exact hels)
  all_goals try (have hlist := congrArg List.length collected1_post1; simp at hlist)
  all_goals try (have hlist1' := congrArg List.length hlist1; simp at hlist1')
  all_goals try (have hlist2 := congrArg List.length collected3_post1; simp at hlist2)
  all_goals try simp only [vec_length]
  all_goals try clear htot hgeo hel helem hrb hd hl4 hl5 hl6 hl7 valid hvalid hdl
  all_goals try (have hdlv : digests.len.val = digests.val.length := Slice.len_val digests)
  all_goals try (have hpl := len_val peaks)
  all_goals try (have hpv := vec_length peaks)
  all_goals try simp only [Slice.length] at s3_post1
  all_goals first
    | (exfalso; have h := ‹digests.len < head›; rw [UScalar.lt_equiv] at h; omega)
    | (exfalso; have h := ‹i7 < siblings›; rw [UScalar.lt_equiv, i7_post] at h; omega)
    | (exfalso
       have h := ‹i9 > siblings›
       rw [gt_iff_lt, UScalar.lt_equiv, i9_post] at h
       omega)
    | (exfalso
       have h := ‹(result != s3.len) = true›
       simp only [bne_iff_ne, ne_eq] at h
       apply h
       apply UScalar.eq_of_val_eq
       rw [hres, Slice.len_val]
       simp only [Slice.length]
       omega)
    | (have h0 : (0#usize).val = 0 := by simp
       rw [h0]; omega)
    | omega
    | (simp only [vec_length, Slice.length, deref_val] at *; omega)
    | scalar_tac

/-! ## `range_root` returns the honest root -/

theorem rh_pieces {α : Type _} (A B C Dd S ds : List α) (a b c d : Nat) (ha : A.length = a)
    (hb : B.length = b) (hc : C.length = c) (hd : Dd.length = d) (hD : d ≤ 1) :
    (A ++ B ++ C ++ Dd ++ S).take (a + b) ++ ds ++
      ((A ++ B ++ C ++ Dd ++ S).drop (a + b)).take c ++
      ((A ++ B ++ C ++ Dd ++ S).drop (a + b + c + d - 1)).take d =
    A ++ B ++ ds ++ C ++ Dd := by
  subst ha hb hc hd
  match Dd, hD with
  | [], _ => simp [List.take_append, List.drop_append]
  | [x], _ =>
    have h1 : (A ++ B ++ C ++ [x] ++ S).take (A.length + B.length) = A ++ B := by
      rw [show A ++ B ++ C ++ [x] ++ S = (A ++ B) ++ (C ++ x :: S) by simp]
      exact List.take_left' (by simp)
    have h2 : (A ++ B ++ C ++ [x] ++ S).drop (A.length + B.length) = C ++ x :: S := by
      rw [show A ++ B ++ C ++ [x] ++ S = (A ++ B) ++ (C ++ x :: S) by simp]
      exact List.drop_left' (by simp)
    have h3 : (A ++ B ++ C ++ [x] ++ S).drop (A.length + B.length + C.length + [x].length - 1) =
        x :: S := by
      rw [show A ++ B ++ C ++ [x] ++ S = (A ++ B ++ C) ++ (x :: S) by simp]
      exact List.drop_left' (by simp; omega)
    rw [h1, h2, h3]
    simp

set_option maxHeartbeats 4000000 in
include law ae in
/-- Production's range verifier `range_root`, without collection, returns the honest root when
given the honest digests of a range proof of the locations `[s, s + count)`, for any number
`I` of inactive peaks. -/
theorem range_root_honest (n : Std.U64) (I : Std.Usize) (s count : Std.U64) (els : Slice E)
    (digests : Slice D) (el : Nat → Slice Std.U8) (peaks : alloc.vec.Vec element.Peak)
    (hpk : peaksF law n = some peaks) (small : peaks.length ≤ 64)
    (valid : ValidFrom peaks.val 0 n.val) (pos : 0 < count.val)
    (inside : s.val + count.val ≤ n.val) (hI : I.val ≤ peaks.length)
    (hels : els.length = count.val)
    (helem : ∀ i (h : i < els.val.length), elemF ae els.val[i] = el (s.val + i))
    (hd : digests.val = proofDigests law el s.val (s.val + count.val) I.val peaks.val)
    (root : D) (hroot : honestRootN law el n I peaks.val = some root) :
    range.range_root H AE nodes n I s count els digests false (alloc.vec.Vec.new (Std.U64 × D))
      ⦃ r => r.1 = .Ok root ⦄ := by
  obtain ⟨x, hx, ⟨L, hL⟩, -, hlisting⟩ := spec_exists (rh_spec_and
    (rh_range_list_ok law ae n I s count els digests el peaks hpk small valid pos inside hI hels
      helem hd)
    (range_list.spec law ae n I s count els digests (alloc.vec.Vec.new (Std.U64 × D))))
  obtain ⟨peaks', last, ds, hpk', -, -, -, -, -, -, hfl, hlast, h4, h5, h6, h7, hfold, htail,
    htofold, hhead, -, hrbp, hlist⟩ := hlisting L hL
  have hpp : peaks' = peaks := by rw [hpk] at hpk'; exact (Option.some.inj hpk').symm
  subst hpp
  have hsmall : peaks'.val.length ≤ 64 := small
  have hlast' : last ≤ peaks'.val.length := hlast
  have hI' : I.val ≤ peaks'.val.length := hI
  -- The fold the honest root commits.
  simp only [honestRootN] at hroot
  obtain ⟨fa, hfa, hcommit⟩ : ∃ fa,
      foldPeaksN law (peaks'.val.map (peakDigestN law el)) I.val = some fa ∧
        commitF law n I fa = root := by
    cases h : foldPeaksN law (peaks'.val.map (peakDigestN law el)) I.val with
    | none => rw [h] at hroot; cases hroot
    | some fa => rw [h] at hroot; exact ⟨fa, rfl, Option.some.inj hroot⟩
  simp only [vec_length] at hhead htail hfold hlist hI hlast h4 h5 h6 h7
  have hfo : L.folded.val ≤ L.first.val := by rw [hfold]; split <;> omega
  have hτ1 : last ≤ L.tail.val := by rw [htail]; split <;> omega
  have hτ2 : L.tail.val ≤ peaks'.val.length := by rw [htail]; split <;> omega
  have hlaeq : L.tail.val - last = (if backwardF law then min (I.val - last)
      (peaks'.val.length - last) else peaks'.val.length - last) := by
    rw [htail]; split <;> omega
  obtain ⟨hB, hO, hA⟩ := rh_classify peaks'.val n.val s.val (s.val + count.val) valid
    L.first.val last hfl.le hlast' h4 h5 h6 h7
  have hdig := rh_digests law el s.val (s.val + count.val) I.val peaks'.val L.first.val last
    L.folded.val (L.tail.val - last) hB hO hA hfl.le hlast' hfold hlaeq
  rw [hdig, show last + (L.tail.val - last) = L.tail.val by omega] at hd
  set l := peaks'.val.map (peakDigestN law el) with hl_def
  have hll : l.length = peaks'.val.length := by simp [hl_def]
  have hLead := rh_foldList_len law l L.folded.val (by omega)
  have hBd : ((l.drop L.folded.val).take (L.first.val - L.folded.val)).length =
      L.first.val - L.folded.val := by simp only [List.length_take, List.length_drop]; omega
  have hAl : ((l.drop last).take (L.tail.val - last)).length = L.tail.val - last := by
    simp only [List.length_take, List.length_drop]; omega
  have hBag := rh_bagList_len law l L.tail.val
  rw [hll] at hBag
  -- The digests of the overlapping peaks.
  have hel : ∀ i, s.val ≤ i → i < s.val + count.val →
      ∃ h : i - s.val < els.val.length, elemF ae els.val[i - s.val] = el i :=
    fun i h1 h2 => ⟨by simp only [Slice.length] at hels; omega,
      by rw [helem]; congr 1; omega⟩
  have hnmax : n.val ≤ U64.max := by scalar_tac
  have hgeo : ∀ j (h : j < peaks'.val.length), peaks'.val[j].height.val < 64 ∧
      peaks'.val[j].start.val + 2 ^ peaks'.val[j].height.val ≤ U64.max := fun j h => by
    have := validFrom_get peaks'.val 0 n.val valid j h
    omega
  have hdrop : digests.val.drop L.head.val = ((peaks'.val.drop L.first.val).take
      (last - L.first.val)).flatMap (fun pk =>
        (sibsN law s.val (s.val + count.val) pk.position pk.height.val pk.start.val).map
          (fun t => treeN law el t.1 t.2.1 t.2.2)) := by
    rw [hd, hhead]
    apply List.drop_left'
    simp only [List.length_append, hLead, hBd, hAl, hBag]
  have hrb := rh_rebuildPeaks law ae s.val (s.val + count.val) els.val
    (digests.val.drop L.head.val) el hel peaks'.val last hlast' hgeo (last - L.first.val)
    L.first.val 0 rfl hfl.le (by rw [List.drop_zero, hdrop])
  rw [hrb] at hrbp
  simp only [Option.some.injEq, Prod.mk.injEq] at hrbp
  have hds : ds = (l.drop L.first.val).take (last - L.first.val) := by
    rw [← hrbp.1, hl_def, List.map_take, List.map_drop]
  -- The listed peaks, as the honest peak digests re-cut.
  rw [hd, hhead, rh_pieces _ _ _ _ _ ds _ _ _ _ hLead hBd hAl hBag
    (by simp only [trailN]; split <;> omega)] at hlist
  have hlpos : 0 < l.length := by rw [hll]; omega
  have hmid : (l.drop L.folded.val).take (L.first.val - L.folded.val) ++ ds ++
      (l.drop last).take (L.tail.val - last) =
        (l.drop L.folded.val).take (L.tail.val - L.folded.val) := by
    rw [hds, rh_take_join l _ _ _ hfo hfl.le, rh_take_join l _ _ _ (by omega) hτ1]
  obtain ⟨acc, hLeadEq, hacc⟩ : ∃ acc, (foldList law (l.take L.folded.val)).toList =
      (if 0 < L.folded.val then [acc] else []) ∧
      (∀ h : 0 < l.length, 0 < L.folded.val →
        some acc = foldFromN law l (l[0]'h) 1 (L.folded.val - offN 0)) := by
    by_cases hc : 0 < L.folded.val
    · obtain ⟨a, ha⟩ := foldFromN_some law l _ 1 L.folded.val (l[0]'hlpos) rfl (by omega)
      refine ⟨a, ?_, fun _ _ => ?_⟩
      · rw [rh_foldList law l _ hc (by omega) hlpos, ha, if_pos hc]; rfl
      · simp [offN, ha]
    · refine ⟨root, ?_, fun _ h => absurd h hc⟩
      have h0 : L.folded.val = 0 := by omega
      rw [h0]; simp [foldList]
  have hBagEq : (bagList law (l.drop L.tail.val)).toList =
      (if h : L.tail.val - offN 0 < l.length then [bagBackN law l (L.tail.val - offN 0) h]
        else []) := by
    simp only [offN, Nat.lt_irrefl, ↓reduceIte, Nat.sub_zero]
    split
    · rename_i h; rw [rh_bagList law l _ _ h rfl]; rfl
    · rw [List.drop_of_length_le (by omega)]; rfl
  have hrec : L.list.val = recutN law l 0 L.folded.val L.tail.val acc := by
    rw [hlist, recutN, hLeadEq, ← hBagEq]
    simp only [offN, Nat.lt_irrefl, ↓reduceIte, Nat.sub_zero]
    have h1 : (if 0 < L.folded.val then L.folded.val else 0) = L.folded.val := by split <;> omega
    rw [h1, ← hmid]
    simp only [List.append_assoc]
  have hfold' := recut_fold law l 0 L.folded.val L.tail.val I.val acc fa
    (List.ne_nil_of_length_pos hlpos) (Nat.zero_le _) (by omega) (by simp only [offN]; omega) hacc
    (fun hb => by
      have h1 := hfold
      have h2 := htail
      simp only [hb, ↓reduceIte] at h1 h2
      simp only [offN, Nat.lt_irrefl, ↓reduceIte, Nat.sub_zero, hll]
      constructor <;> omega)
    (fun hb => by
      have h2 := htail
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at h2
      simp only [offN, Nat.lt_irrefl, ↓reduceIte, Nat.sub_zero, hll]
      omega)
    (by rw [show foldCountN 0 I.val = I.val by simp [foldCountN]]; exact hfa)
  rw [← hrec, ← htofold] at hfold'
  -- `range_root` folds and commits that list.
  unfold range.range_root
  rw [hx]
  rcases x with ⟨r, u⟩
  simp only at hL
  subst hL
  simp only [bind_tc_ok, Std.bind_tc_eq, Std.bind_ok, branch_ok_eq]
  step*
  all_goals
    have hv : val = L := by
      have := (‹cf = core.ops.control_flow.ControlFlow.Continue val›).symm.trans cf_post
      simpa using this
    have e := hv.symm
    subst e
    rw [deref_val, hfold'] at o_post
  all_goals first
    | (have ho1 : o = some val1 := (r1_post _).mp (try_cont r1 cf1 _ cf1_post ‹_›)
       rw [o_post] at ho1
       have e := Option.some.inj ho1
       subst e
       rw [t_post, hcommit])
    | (exfalso
       have ho := ok_or_break_none o r1 cf1 _ cf1_post r1_post ‹_›
       rw [o_post] at ho
       cases ho)

end commonware_storage.merkle.formal.range_complete
