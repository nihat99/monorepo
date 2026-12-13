import CommonwareVerification.Check

/-! # Tests of `#check_claims`

A claim whose trait implementation requires another gets the hypotheses of both, and a `holds`
theorem that assumes more than that fails the check.
-/

open Aeneas Aeneas.Std Result

namespace CheckTest

structure Parent (α : Type) where
  get : α → Result Bool

structure Child (α : Type) where
  parentInst : Parent α
  put : α → Result Unit

namespace good

def claim {α : Type} (C : Child α) (x : α) : Result Bool := do
  let _ ← C.parentInst.get x
  C.put x
  ok true

/-- The statement grants that the parent's `get` returns, then the child's `put`. -/
example : (claim% claim) = ∀ {α : Type} (C : Child α) (x : α),
    (∀ a, ∃ v, C.parentInst.get a = ok v) → (∀ a, ∃ v, C.put a = ok v) →
      claim C x = ok true := rfl

theorem claim.holds : claim% claim := by
  intro α C x get put
  obtain ⟨b, hb⟩ := get x
  obtain ⟨u, hu⟩ := put x
  simp [claim, hb, hu]

end good

/--
info: checked the claims [claim]
of CheckTest.good
-/
#guard_msgs in
#check_claims CheckTest.good

namespace bogus

/-- Returns what the parent's `get` returns, which may be `false`. -/
def claim {α : Type} (C : Child α) (x : α) : Result Bool :=
  C.parentInst.get x

/-- Proved only under the extra hypothesis that `get` returns `true`. -/
theorem claim.holds : ∀ {α : Type} (C : Child α) (x : α),
    (∀ a, C.parentInst.get a = ok true) → (∀ a, ∃ v, C.put a = ok v) →
      claim C x = ok true := by
  intro α C x get _
  exact get x

end bogus

/-- error: CheckTest.bogus.claim.holds does not state `claim% CheckTest.bogus.claim` -/
#guard_msgs in
#check_claims CheckTest.bogus

end CheckTest
