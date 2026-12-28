module

public import WeakSum.Descent
public import WeakSum.Lower
public import WeakSum.Parameters
public import WeakSum.Section
public import WeakSum.Structure
public import WeakSum.Tiling

/-!
# Exact maxima in type II

The only way the type II bound can gain one is through a double in a
set of size n / 3 + 1. In that case every double has order three. Its
transversal gives a quotient of small index, which characterizes precisely
the groups admitting the extra element.
-/

@[expose] public section

namespace WeakSum

variable {G : Type*} [AddCommGroup G] [Fintype G] {A : Finset G}

/-- A double at the upper bound induces a covering by three translates. -/
theorem Weak.large_cover (h : Weak A) (hn : ¬ Strong A) (ho : Odd (Fintype.card G))
    (hc : Fintype.card G + 3 ≤ 3 * A.card) : ∃ x, Cover A x := by
  obtain ⟨x, hx, hd⟩ := h.has_double hn
  obtain ⟨hne, ht, he, hs⟩ := h.tile ho hc hx hd
  exact ⟨x, h, hx, hne, ht, hs, he, fun _ ha hd' => (h.tile ho hc ha hd').2.1⟩

theorem Strong.third (ha : Strong A) (hn : ¬ TypeI (Fintype.card G)) :
    A.card ≤ Fintype.card G / 3 := by
  by_contra! hc
  obtain ⟨d, hd, hm, _⟩ := ha.density (by omega)
  obtain ⟨p, hp, _⟩ := special_factor_of_dvd hd hm
  exact hn ⟨p, hp⟩

/-- The type II obstruction. -/
theorem Weak.index_bound (h : Weak A) (ht : TypeII (Fintype.card G))
    (hc : Fintype.card G / 3 < A.card) : Fintype.card G ≤ 3 * AddMonoid.exponent G := by
  have hn : ¬ Strong A := fun ha => hc.not_ge (ha.third ht.1)
  have ho := odd_of_not_typeI ht.1
  have h3 := ht.2
  obtain ⟨x, C⟩ := h.large_cover hn ho (by omega)
  exact C.index_bound ho

theorem typeII_strong (G : Type*) [AddCommGroup G] [Fintype G]
    (ht : TypeII (Fintype.card G)) :
    Maximum (Strong (G := G)) (Fintype.card G / 3) := by
  refine ⟨?_, fun _ h => h.third ht.1⟩
  obtain ⟨φ, hs⟩ := exists_surjective_prime G Nat.prime_three ht.2
  rw [← Nat.card_eq_fintype_card]
  exact lower_typeII φ hs rfl

/-- Exact characterization of the type II groups where an extra point fits. -/
theorem typeII_extra_iff (G : Type*) [AddCommGroup G] [Fintype G]
    (ht : TypeII (Fintype.card G)) :
    (∃ A : Finset G, Weak A ∧ A.card = Fintype.card G / 3 + 1) ↔
      Fintype.card G ≤ 3 * AddMonoid.exponent G := by
  constructor
  · rintro ⟨A, ha, hc⟩
    exact ha.index_bound ht (by omega)
  intro h
  rcases small_index_classification G ht.2 (odd_of_not_typeI ht.1) h with
    ⟨k, hk, hd, ⟨e⟩⟩ | ⟨k, hk, hd, ⟨e⟩⟩
  · let _ : NeZero k := ⟨hk.ne'⟩
    rw [Fintype.card_congr e.toEquiv, ZMod.card]
    exact lower_cyclic e hd
  · let _ : NeZero k := ⟨hk.ne'⟩
    rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, ZMod.card, ZMod.card,
        Nat.mul_div_cancel_left k (by decide : 0 < 3)]
    exact lower_product e hd

/-- The weak type II maximum, with both the construction and the converse. -/
theorem typeII_weak (G : Type*) [AddCommGroup G] [Fintype G]
    (ht : TypeII (Fintype.card G)) :
    Maximum (Weak (G := G)) (Fintype.card G / 3 +
      if Fintype.card G ≤ 3 * AddMonoid.exponent G then 1 else 0) := by
  split
  · rename_i hi
    refine ⟨(typeII_extra_iff G ht).mpr hi, fun A h => ?_⟩
    by_cases ha : Strong A
    · exact (ha.third ht.1).trans (Nat.le_succ _)
    · have := h.card_bound ha
      omega
  · rename_i hi
    rw [add_zero]
    obtain ⟨A, ha, hc⟩ := (typeII_strong G ht).1
    exact ⟨⟨A, ha.weak, hc⟩, fun _ h => le_of_not_gt (fun hl => hi (h.index_bound ht hl))⟩

end WeakSum
