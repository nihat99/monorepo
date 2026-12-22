module

public import CommonwareStorage.Merkle.MultiHonest
public import CommonwareStorage.Merkle.HonestNodes

/-! # The witnesses `multi_root` reads

`readsMN` and `peakReadsN` list the nodes whose digests `multi_root` reads from a multi-proof, each
with its honest digest, in the order in which production's `multi_proof_positions` walks to
them: every subtree that holds no selected element but whose sibling does, and every subtree
that holds selected elements and whose sibling does too. If the proof lists the honest digest of
each of them, at strictly ascending positions, `multi_root` rebuilds the honest peaks
(`multiPeaksN_reads`). They are honest nodes, each listed once (`peakReadsN_sublist`).
Checked; nothing here is trusted.
-/

set_option linter.unusedSimpArgs false

@[expose] public section

open Aeneas Aeneas.Std Result

namespace commonware_storage.merkle.formal
open commonware_cryptography.formal.environment (bytes_eq same)
open commonware_storage.merkle.proof
open claims.terms environment.model

variable {N D E : Type _} {H : element.Nodes N D} {A : core.convert.AsRef D (Slice Std.U8)}
  {nodes : N}

variable (law : Lawful H A nodes) {AE : merkle.proof.LeafBytes E}
  (ae : ∀ e, ∃ s, ∀ scratch, ∃ scratch', AE.as_bytes e scratch = ok (s, scratch'))

/-- The nodes below the subtree at `p` with `2 ^ n` leaves, the first at index `f`, whose digests
`rebuild_multi` reads from the proof when the subtree holds the selected locations `lo..hi` of
`L`, each with its honest digest, in the order of `collect_multi_siblings`. -/
noncomputable def readsMN (el : Nat → Slice Std.U8) (L : List Std.U64) :
    Std.U64 → Nat → Nat → Nat → Nat → List (Std.U64 × D)
  | _, 0, _, _, _ => []
  | p, n + 1, f, lo, hi =>
    (if lo < splitN L lo hi (f + 2 ^ n) then
      readsMN el L (childrenN law p (n + 1)).1 n f lo (splitN L lo hi (f + 2 ^ n)) else []) ++
    (if splitN L lo hi (f + 2 ^ n) < hi then
      ((childrenN law p (n + 1)).1, treeN law el (childrenN law p (n + 1)).1 n f) ::
        readsMN el L (childrenN law p (n + 1)).2 n (f + 2 ^ n) (splitN L lo hi (f + 2 ^ n)) hi
      else []) ++
    (if lo < splitN L lo hi (f + 2 ^ n) then
      [((childrenN law p (n + 1)).2, treeN law el (childrenN law p (n + 1)).2 n (f + 2 ^ n))]
      else [])

/-- The nodes whose digests `multi_peaks` reads from the proof for the peaks `peaks`, the selected
locations of `L` from `lo` on going to the peaks that hold them, in the order of
`multi_proof_positions`: below each peak that holds selected locations, the nodes `readsMN`
lists, and then the peak itself unless it holds every selected location. -/
noncomputable def peakReadsN (el : Nat → Slice Std.U8) (L : List Std.U64) :
    List element.Peak → Nat → List (Std.U64 × D)
  | [], _ => []
  | pk :: rest, lo =>
    (if lo < splitN L lo L.length (pk.start.val + 2 ^ pk.height.val) then
      readsMN law el L pk.position pk.height.val pk.start.val lo
        (splitN L lo L.length (pk.start.val + 2 ^ pk.height.val)) else []) ++
    (if splitN L lo L.length (pk.start.val + 2 ^ pk.height.val) - lo ≠ L.length then
      [(pk.position, peakDigestN law el pk)] else []) ++
    peakReadsN el L rest (splitN L lo L.length (pk.start.val + 2 ^ pk.height.val))

/-! ## The reads are honest nodes, each listed once -/

/-- The nodes `readsMN` lists, followed by the subtree's root, are a sublist of the subtree's
nodes. -/
theorem readsMN_sublist (el : Nat → Slice Std.U8) (L : List Std.U64) (n : Nat) :
    ∀ (p : Std.U64) (f lo hi : Nat),
      (readsMN law el L p n f lo hi ++ [(p, treeN law el p n f)]).Sublist
        (entriesN law el p n f) := by
  induction n with
  | zero => intro p f lo hi; simp [readsMN, entriesN]
  | succ n ih =>
    intro p f lo hi
    rw [readsMN, entriesN]
    apply List.Sublist.append _ (List.Sublist.refl _)
    generalize splitN L lo hi (f + 2 ^ n) = m
    have r1 := ih (childrenN law p (n + 1)).1 f lo m
    have r2 := ih (childrenN law p (n + 1)).2 (f + 2 ^ n) m hi
    have m1 := List.singleton_sublist.2 (entriesN_mem_root law el (childrenN law p (n + 1)).1 n f)
    have m2 := List.singleton_sublist.2
      (entriesN_mem_root law el (childrenN law p (n + 1)).2 n (f + 2 ^ n))
    by_cases h1 : lo < m <;> by_cases h2 : m < hi <;> simp only [h1, h2, ite_true, ite_false]
    · have := List.Sublist.append r1 r2
      simpa [List.append_assoc] using this
    · simpa using List.Sublist.append ((List.sublist_append_left _ _).trans r1) m2
    · simpa using List.Sublist.append m1 ((List.sublist_append_left _ _).trans r2)
    · simp

/-- The nodes `peakReadsN` lists are a sublist of the nodes of the peaks. -/
theorem peakReadsN_sublist (el : Nat → Slice Std.U8) (L : List Std.U64) (peaks : List element.Peak) :
    ∀ lo, (peakReadsN law el L peaks lo).Sublist (peakEntriesN law el peaks) := by
  induction peaks with
  | nil => intro lo; simp [peakReadsN, peakEntriesN]
  | cons pk rest ih =>
    intro lo
    rw [peakReadsN, peakEntriesN]
    apply List.Sublist.append _ (ih _)
    generalize splitN L lo L.length (pk.start.val + 2 ^ pk.height.val) = hi
    have r := readsMN_sublist law el L pk.height.val pk.position pk.start.val lo hi
    have m := List.singleton_sublist.2
      (entriesN_mem_root law el pk.position pk.height.val pk.start.val)
    by_cases h1 : lo < hi <;> by_cases h2 : hi - lo = L.length <;>
      simp only [h1, h2, ite_true, ite_false, peakDigestN, ne_eq, not_false_eq_true,
        not_true_eq_false]
    · simpa using (List.sublist_append_left _ _).trans r
    · simpa using r
    · simp
    · simpa using m

/-- `readsMN` lists at most `n` nodes per selected location. -/
theorem readsMN_length (el : Nat → Slice Std.U8) (L : List Std.U64) (n : Nat) :
    ∀ (p : Std.U64) (f lo hi : Nat), lo < hi →
      (readsMN law el L p n f lo hi).length ≤ n * (hi - lo) := by
  induction n with
  | zero => intro p f lo hi _; simp [readsMN]
  | succ n ih =>
    intro p f lo hi hlh
    rw [readsMN]
    have bd := splitN_bounds L lo hi (f + 2 ^ n) (by omega)
    generalize splitN L lo hi (f + 2 ^ n) = m at bd ⊢
    have k1 : n * (m - lo) + n * (hi - m) = n * (hi - lo) := by
      rw [← Nat.mul_add]; congr 1; omega
    have k2 : (n + 1) * (hi - lo) = n * (hi - lo) + (hi - lo) := by ring
    have k3 : n * (m - lo) ≤ n * (hi - lo) := Nat.mul_le_mul_left _ (by omega)
    have k4 : n * (hi - m) ≤ n * (hi - lo) := Nat.mul_le_mul_left _ (by omega)
    by_cases h1 : lo < m <;> by_cases h2 : m < hi <;>
      simp only [h1, h2, ite_true, ite_false, List.length_append, List.length_cons,
        List.length_nil, List.length_singleton]
    · have := ih (childrenN law p (n + 1)).1 f lo m h1
      have := ih (childrenN law p (n + 1)).2 (f + 2 ^ n) m hi h2
      omega
    · have := ih (childrenN law p (n + 1)).1 f lo m h1
      omega
    · have := ih (childrenN law p (n + 1)).2 (f + 2 ^ n) m hi h2
      omega
    · omega

/-- The nodes of a subtree are those below it and its root. -/
theorem entriesN_perm (el : Nat → Slice Std.U8) (n : Nat) :
    ∀ (p : Std.U64) (f : Nat),
      (entriesN law el p n f).Perm (belowN law el p n f ++ [(p, treeN law el p n f)]) := by
  induction n with
  | zero => intro p f; simp [entriesN, belowN]
  | succ n ih =>
    intro p f
    rw [entriesN, belowN]
    refine List.Perm.append_right _ ?_
    refine ((ih _ _).append (ih _ _)).trans ?_
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    simp only [List.singleton_append, List.cons_append, List.nil_append]
    exact List.perm_middle.symm

/-- The nodes of the peaks are those that `rebuild_peaks` collects. -/
theorem peakEntriesN_perm (el : Nat → Slice Std.U8) (peaks : List element.Peak) :
    (peakEntriesN law el peaks).Perm (peakBelowN law el peaks) := by
  induction peaks with
  | nil => simp [peakEntriesN, peakBelowN]
  | cons pk rest ih =>
    rw [peakEntriesN, peakBelowN]
    exact ((entriesN_perm law el _ _ _).append ih).trans (by simp [peakDigestN])

/-! ## `multi_root` from the reads -/

omit ae in
/-- A subtree whose honest digest is listed where `child` reads it, and is rebuilt unless it is
empty, is picked. -/
theorem pickN_read (inputs : multi.Multi E D) (q : Std.U64) (empty : Bool)
    (rebuilt : Option D) (sib : Bool) (t : D)
    (hw : (empty = true ∨ sib = true) → witnessN inputs q.val = some t)
    (hr : empty = false → rebuilt = some t) :
    pickN law inputs q empty rebuilt sib = some t := by
  unfold pickN
  cases empty with
  | true => simp [hw (Or.inl rfl)]
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [hr rfl]
    cases sib with
    | false => simp
    | true => simp [hw (Or.inr rfl)]

include law ae in
/-- `rebuildMN` of a subtree that holds the selected elements `lo..hi` is its honest digest, when
the proof lists the honest digest of every node it reads. -/
theorem rebuildMN_reads (els : List E) (inputs : multi.Multi E D)
    (entries : List (Std.U64 × D)) (hl : Lists inputs entries) (hc : Chosen ae els inputs)
    (hels : els.length ≤ U64.max) (n : Nat) :
    ∀ (p : Std.U64) (f lo hi : Nat), n < 64 → f + 2 ^ n ≤ els.length → lo < hi →
      hi ≤ inputs.locations.length →
      (∀ j (hj : j < inputs.locations.length), lo ≤ j → j < hi →
        f ≤ inputs.locations.val[j].val ∧ inputs.locations.val[j].val < f + 2 ^ n) →
      (∀ e ∈ readsMN law (elemOf ae els) inputs.locations.val p n f lo hi, e ∈ entries) →
      rebuildMN law ae inputs p n f lo hi = some (treeN law (elemOf ae els) p n f) := by
  have hlen := hc.len
  have hL : inputs.locations.length = inputs.locations.val.length := rfl
  have hE : inputs.elements.length = inputs.elements.val.length := rfl
  have s := sorted_of_asc _ hc.asc
  induction n with
  | zero =>
    intro p f lo hi hn hf hlh hhi hloc hent
    have h1 : hi - lo = 1 := by
      by_contra hne
      have a := hloc lo (by omega) (le_refl _) hlh
      have b := hloc (lo + 1) (by omega) (by omega) (by omega)
      have := s lo (lo + 1) (by omega) (by omega)
      simp only [pow_zero] at a b
      omega
    rw [rebuildMN, dif_neg (by intro h; rcases h with h | h | h <;> omega)]
    simp only [ite_true, h1, ne_eq, not_true_eq_false, ite_false]
    have a := hloc lo (by omega) (le_refl _) hlh
    simp only [pow_zero] at a
    have hj := hc.sel lo (by omega) (by omega)
    have e : (inputs.locations.val[lo]'(by omega)).val = f := by omega
    rw [e] at hj
    simp only [treeN, hj]
  | succ n ih =>
    intro p f lo hi hn hf hlh hhi hloc hent
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ]; omega
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have bd := splitN_bounds inputs.locations.val lo hi (f + 2 ^ n) (by omega)
    have P := splitN_part inputs.locations.val s lo hi (f + 2 ^ n) (by omega) (by omega)
    rw [readsMN] at hent
    rw [rebuildMN, dif_neg (by intro h; rcases h with h | h | h <;> omega),
      if_neg (by omega), if_neg (by simp only [Nat.add_sub_cancel]; omega)]
    simp only [Nat.add_sub_cancel]
    generalize hm : splitN inputs.locations.val lo hi (f + 2 ^ n) = m at bd P hent ⊢
    have WL : (decide (m ≤ lo) = true ∨ decide (m < hi) = true) →
        witnessN inputs (childrenN law p (n + 1)).1.val =
          some (treeN law (elemOf ae els) (childrenN law p (n + 1)).1 n f) := by
      intro h
      have hmh : m < hi := by
        rcases h with h | h <;> simp only [decide_eq_true_eq] at h <;> omega
      exact witnessN_entry inputs entries hl _ _ (hent _ (by simp [hmh]))
    have RL : decide (m ≤ lo) = false →
        rebuildMN law ae inputs (childrenN law p (n + 1)).1 n f lo m =
          some (treeN law (elemOf ae els) (childrenN law p (n + 1)).1 n f) := by
      intro hne
      have hne' : lo < m := by simpa using hne
      refine ih _ _ _ _ (by omega) (by omega) hne' (by omega) ?_ ?_
      · intro j hj h1 h2
        have a := P.1 j hj h1 h2
        have b := hloc j hj h1 (by omega)
        omega
      · intro e he
        exact hent e (by simp [hne', he])
    have WR : (decide (hi ≤ m) = true ∨ decide (lo < m) = true) →
        witnessN inputs (childrenN law p (n + 1)).2.val =
          some (treeN law (elemOf ae els) (childrenN law p (n + 1)).2 n (f + 2 ^ n)) := by
      intro h
      have hlm : lo < m := by
        rcases h with h | h <;> simp only [decide_eq_true_eq] at h <;> omega
      exact witnessN_entry inputs entries hl _ _ (hent _ (by simp [hlm]))
    have RR : decide (hi ≤ m) = false →
        rebuildMN law ae inputs (childrenN law p (n + 1)).2 n (f + 2 ^ n) m hi =
          some (treeN law (elemOf ae els) (childrenN law p (n + 1)).2 n (f + 2 ^ n)) := by
      intro hne
      have hne' : m < hi := by simpa using hne
      refine ih _ _ _ _ (by omega) (by omega) hne' hhi ?_ ?_
      · intro j hj h1 h2
        have a := P.2 j hj h1 h2
        have b := hloc j hj (by omega) h2
        omega
      · intro e he
        exact hent e (by simp [hne', he])
    rw [pickN_read law inputs _ _ _ _ _ WL RL, pickN_read law inputs _ _ _ _ _ WR RR]
    simp only [treeN]


include law ae in
/-- `multiPeaksN` over valid peaks gives the honest digests of the peaks, when the proof lists
the honest digest of every node it reads. -/
theorem multiPeaksN_reads (els : List E) (inputs : multi.Multi E D)
    (entries : List (Std.U64 × D)) (hl : Lists inputs entries) (hc : Chosen ae els inputs)
    (hels : els.length ≤ U64.max) (hne : inputs.locations.length ≠ 0)
    (peaks : List element.Peak) :
    ∀ (k lo x n : Nat), ValidFrom (peaks.drop k) x n → n ≤ els.length →
      lo ≤ inputs.locations.length →
      (∀ j (hj : j < inputs.locations.length), lo ≤ j → x ≤ inputs.locations.val[j].val ∧
        inputs.locations.val[j].val < n) →
      (∀ e ∈ peakReadsN law (elemOf ae els) inputs.locations.val (peaks.drop k) lo,
        e ∈ entries) →
      multiPeaksN law ae inputs peaks k lo =
        some ((peaks.drop k).map (peakDigestN law (elemOf ae els))) := by
  intro k
  induction hd : peaks.length - k using Nat.strong_induction_on generalizing k with
  | _ d ih =>
  intro lo x n hv hn hlo hlocs hent
  by_cases hk : peaks.length ≤ k
  · rw [multiPeaksN_nil law ae inputs peaks k lo hk]
    have hdrop : peaks.drop k = [] := List.drop_eq_nil_of_le hk
    rw [hdrop] at hv
    simp only [ValidFrom] at hv
    have : lo = inputs.locations.length := by
      by_contra hne
      have := hlocs lo (by omega) (Nat.le_refl _)
      omega
    simp [hdrop, this]
  · have hk' : k < peaks.length := by omega
    obtain ⟨hstart, hh, hmax, hv'⟩ := validFrom_head peaks k x n hk' hv
    set pk := peaks[k] with hpk
    have hle := validFrom_le _ _ _ hv'
    have hbd := multiPeaks_splitN_bounds inputs.locations.val lo inputs.locations.length
      (pk.start.val + 2 ^ pk.height.val) hlo
    have hP := splitN_part inputs.locations.val (sorted_of_asc _ hc.asc) lo inputs.locations.length
      (pk.start.val + 2 ^ pk.height.val) hlo (by simp [Slice.length])
    have hdrop : peaks.drop k = pk :: peaks.drop (k + 1) := List.drop_eq_getElem_cons hk'
    rw [hdrop] at hent
    simp only [peakReadsN] at hent
    set hi := splitN inputs.locations.val lo inputs.locations.length
      (pk.start.val + 2 ^ pk.height.val) with hhi
    have hentr : ∀ e ∈ peakReadsN law (elemOf ae els) inputs.locations.val (peaks.drop (k + 1)) hi,
        e ∈ entries :=
      fun e he => hent e (by simp [he])
    have W : (decide (hi ≤ lo) = true ∨
        decide (hi - lo ≠ inputs.locations.length) = true) →
        witnessN inputs pk.position.val =
          some (treeN law (elemOf ae els) pk.position pk.height.val pk.start.val) := by
      intro h
      have hs : hi - lo ≠ inputs.locations.val.length := by
        rcases h with h | h <;> simp only [decide_eq_true_eq] at h <;> simp only [Slice.length] at * <;> omega
      exact witnessN_entry inputs entries hl _ _ (hent _ (by simp [hs, peakDigestN]))
    have R : decide (hi ≤ lo) = false →
        rebuildMN law ae inputs pk.position pk.height.val pk.start.val lo hi =
          some (treeN law (elemOf ae els) pk.position pk.height.val pk.start.val) := by
      intro he
      have hlt : lo < hi := by simpa using he
      exact rebuildMN_reads law ae els inputs entries hl hc hels pk.height.val
        pk.position pk.start.val lo hi hh (by omega) hlt hbd.2
        (fun j hj h1 h2 => by
          refine ⟨?_, ?_⟩
          · have := hlocs j hj h1; omega
          · exact hP.1 j hj h1 h2 |> fun h => by omega)
        (fun e he => hent e (by simp [hlt, he]))
    have hch : childMN law ae inputs pk.position pk.height.val pk.start.val lo hi
        (decide (hi - lo ≠ inputs.locations.length)) =
        some (treeN law (elemOf ae els) pk.position pk.height.val pk.start.val) := by
      unfold childMN
      exact pickN_read law inputs _ _ _ _ _ W R
    rw [multiPeaksN_succ law ae inputs peaks k lo hk' pk rfl hi hhi
      (decide (hi - lo ≠ inputs.locations.length)) (by simp), hch]
    simp only
    have hnext := ih (peaks.length - (k + 1)) (by omega) (k + 1) rfl hi
      (x + 2 ^ pk.height.val) n hv' hn hbd.2 (fun j hj h1 => by
        have := hP.2 j hj h1 hj
        have h2 := hlocs j hj (by omega)
        omega) hentr
    rw [hnext, hdrop]
    simp [peakDigestN]

include law ae in
/-- From a proof that lists the honest digest of every node it reads, the peak list of
`multi_root` is the list of honest peak digests. -/
theorem multiListN_reads (els : List E) (leaves : Std.U64)
    (inputs : multi.Multi E D) (peaks : alloc.vec.Vec element.Peak)
    (hpk : peaksF law leaves = some peaks) (small : peaks.length ≤ 64)
    (valid : ValidFrom peaks.val 0 leaves.val) (hleaves : leaves.val = els.length)
    (hels : els.length ≤ U64.max) (entries : List (Std.U64 × D)) (hl : Lists inputs entries)
    (hent : ∀ e ∈ peakReadsN law (elemOf ae els) inputs.locations.val peaks.val 0, e ∈ entries)
    (hc : Chosen ae els inputs) (hne : inputs.locations.length ≠ 0)
    (hlocs : ∀ j (hj : j < inputs.locations.length), inputs.locations.val[j].val < els.length) :
    multiListN law ae leaves inputs = some (peaks.val.map (peakDigestN law (elemOf ae els))) := by
  have hpl : inputs.positions.length = inputs.digests.length := by
    have h1 := congrArg List.length hl.pos
    have h2 := congrArg List.length hl.dig
    simp only [Slice.length, List.length_map] at h1 h2 ⊢
    omega
  rw [multiListN, if_neg (by
    intro h
    rcases h with h | h | h | h | h
    · exact hne h
    · exact h hc.len
    · exact h hpl
    · exact h hc.asc
    · exact h hl.asc), hpk]
  simp only
  rw [if_pos ⟨small, valid⟩]
  have := multiPeaksN_reads law ae els inputs entries hl hc hels hne peaks.val 0 0 0 leaves.val
    (by simpa using valid) (by omega) (by omega)
    (fun j hj _ => ⟨by omega, by have := hlocs j hj; omega⟩) (by simpa using hent)
  simpa using this

end commonware_storage.merkle.formal
