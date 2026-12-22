module

public import CommonwareStorage.Gen.Funs
import all Aeneas.Std.Scalar.SaturatingOps

/-! # The floor walk's methods

What each method of production's floor walk (`floor.rs`) guarantees from any walk state,
which `WalkFloor.lean` composes into the claim of `floor/formal/claims.rs`. Checked; nothing here
is trusted.
-/

@[expose] public section

open Aeneas Aeneas.Std Result

set_option linter.dupNamespace false

namespace commonware_storage.qmdb.floor.formal

theorem sat_add_val (x y : Std.U64) :
    (core.num.U64.saturating_add x y).val = min U64.max (x.val + y.val) := by
  simp only [core.num.U64.saturating_add, UScalar.saturating_add]
  show (BitVec.ofNat _ _).toNat = _
  rw [BitVec.toNat_ofNat]
  rw [← UScalar.max_UScalarTy_U64_eq]
  apply Nat.mod_eq_of_lt
  have : UScalar.max UScalarTy.U64 < 2 ^ UScalarTy.U64.numBits := by
    rw [UScalar.max_UScalarTy_U64_eq]; scalar_tac
  omega

section
variable {F : Type _} {Clause0_peaks_ty : Type _} {Clause0_nodes_to_pin_ty : Type _}
  {Clause0_parent_heights_ty : Type _}
  (merkleFamilyInst : merkle.Family F Clause0_peaks_ty Clause0_nodes_to_pin_ty
    Clause0_parent_heights_ty)

def mkLoc (F : Type _) (loc : Std.U64) : merkle.location.Location F := (loc, ())

@[simp]
theorem mkLoc_fst (loc : Std.U64) : (mkLoc F loc).1 = loc := rfl

theorem location_new_eq (loc : Std.U64) :
    merkle.location.Location.new merkleFamilyInst loc = ok (mkLoc F loc) := rfl

theorem location_deref_eq (self : merkle.location.Location F) :
    merkle.location.Location.Insts.CoreOpsDerefDerefU64.deref merkleFamilyInst self =
      ok self.1 := rfl

@[step]
theorem location_new_spec (loc : Std.U64) :
    merkle.location.Location.new merkleFamilyInst loc ⦃ r => r.1 = loc ⦄ := by
  change ok ((loc, ()) : merkle.location.Location F) ⦃ r => r.1 = loc ⦄
  simp only [WP.spec_ok]

@[step]
theorem location_deref_spec (self : merkle.location.Location F) :
    merkle.location.Location.Insts.CoreOpsDerefDerefU64.deref merkleFamilyInst self ⦃ r =>
      r = self.1 ⦄ := by
  rw [location_deref_eq]; step*

@[step]
theorem location_add_assign_spec (self : merkle.location.Location F) (rhs : Std.U64)
    (h : self.1.val + rhs.val ≤ U64.max) :
    merkle.location.Location.Insts.CoreOpsArithAddAssignU64.add_assign merkleFamilyInst self rhs
      ⦃ r => r.1.val = self.1.val + rhs.val ⦄ := by
  obtain ⟨i, pd⟩ := self
  unfold merkle.location.Location.Insts.CoreOpsArithAddAssignU64.add_assign
  step*

theorem location_lt_eq (x y : merkle.location.Location F) :
    (merkle.location.Location.Insts.CoreCmpOrd merkleFamilyInst).partialOrdInst.lt x y =
      ok (decide (x.1.val < y.1.val)) := by
  obtain ⟨xv, _⟩ := x; obtain ⟨yv, _⟩ := y
  simp [core.cmp.PartialOrd.lt.default,
    merkle.location.Location.Insts.CoreCmpPartialOrdLocation.partial_cmp,
    merkle.location.Location.Insts.CoreCmpOrd.cmp, core.cmp.PartialOrd.lt_body]
  exact compare_lt_iff_lt

@[step]
theorem location_min_spec (x y : merkle.location.Location F) :
    core.cmp.Ord.min.trait_default
      (merkle.location.Location.Insts.CoreCmpOrd merkleFamilyInst) x y ⦃ r =>
      r.1.val = min x.1.val y.1.val ⦄ := by
  unfold core.cmp.Ord.min.trait_default core.cmp.Ord.min.default core.cmp.Ord.min_body
  rw [location_lt_eq]
  simp only [bind_ok]
  split_ifs <;> simp only [WP.spec_ok] <;> scalar_tac

@[step]
theorem walk_new_spec (floor tip : merkle.location.Location F) (entries : Std.Usize)
    (skips : Std.U64) (h : floor.1 ≤ tip.1) :
    Walk.new merkleFamilyInst floor tip entries skips ⦃ w =>
      w.floor = floor ∧ floor.1 ≤ w.«end».1 ∧ w.«end».1 ≤ tip.1 ∧
      w.entries = entries ∧ w.skips = skips ⦄ := by
  unfold Walk.new Usize.Insts.Commonware_utilsWidenU64.widen
  simp only [Std.lift]
  step*
  have h1 := sat_add_val floor.1 skips
  have h2 := sat_add_val (core.num.U64.saturating_add floor.1 skips)
    (UScalar.cast UScalarTy.U64 entries)
  rw [l_post, i_post] at l1_post
  scalar_tac

@[step]
theorem walk_reach_spec (w : Walk F) (loc : merkle.location.Location F) (h : w.floor.1 ≤ loc.1) :
    Walk.reach merkleFamilyInst w loc ⦃ r =>
      r.2.«end» = w.«end» ∧ r.2.entries = w.entries ∧
      (r.1 = true → r.2.floor = loc) ∧
      (r.1 = false → w.floor.1 ≤ r.2.floor.1 ∧ r.2.floor.1 < loc.1) ⦄ := by
  unfold Walk.reach
  step*
  all_goals simp
  all_goals scalar_tac

@[step]
theorem walk_exhaust_spec (w : Walk F) (h : w.floor.1 ≤ w.«end».1) :
    Walk.exhaust merkleFamilyInst w ⦃ r =>
      r.«end» = w.«end» ∧ r.entries = w.entries ∧ w.floor.1 ≤ r.floor.1 ∧
      r.floor.1 ≤ w.«end».1 ⦄ := by
  unfold Walk.exhaust
  step*
  have hmin : gap.val = min i2.val w.skips.val := by
    rw [gap_post, core.cmp.impls.OrdU64.min_val]
  scalar_tac

@[step]
theorem walk_decide_spec (w : Walk F) (h : 0 < w.entries.val) (h2 : w.floor.1.val < U64.max) :
    Walk.decide merkleFamilyInst w ⦃ r =>
      r.floor.1.val = w.floor.1.val + 1 ∧ r.«end» = w.«end» ∧
      r.entries.val = w.entries.val - 1 ⦄ := by
  unfold Walk.decide
  step*

end

end commonware_storage.qmdb.floor.formal
