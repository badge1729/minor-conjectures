module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! Basic definitions for the weak sum-free problem. -/

@[expose] public section

namespace WeakSum

variable {G : Type*} [AddCommGroup G]

/-- No sum of distinct elements of A belongs to A. -/
def Weak (A : Finset G) : Prop :=
  ∀ ⦃a b : G⦄, a ∈ A → b ∈ A → a + b ∈ A → a = b

/-- The ordinary sum-free condition forbids equal summands as well. -/
def Strong (A : Finset G) : Prop :=
  ∀ ⦃a b : G⦄, a ∈ A → b ∈ A → a + b ∉ A

theorem Strong.weak {A : Finset G} (h : Strong A) : Weak A :=
  fun _ _ ha hb hab => (h ha hb hab).elim

theorem Weak.has_double {A : Finset G} (h : Weak A) (hn : ¬ Strong A) :
    ∃ x ∈ A, x + x ∈ A := by
  classical
  by_contra! h'
  apply hn
  intro a b ha hb hab
  obtain rfl := h ha hb hab
  exact h' a ha hab

end WeakSum
