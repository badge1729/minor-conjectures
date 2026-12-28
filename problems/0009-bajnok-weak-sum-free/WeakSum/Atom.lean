module

public import WeakSum.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic

@[expose] public section

/-!
# Isoperimetric subgroup for a small sumset

Choose a nonempty finite set X with A + X proper, minimizing the growth
in cardinality. Among the minimizers choose one of least cardinality and
translate it to contain zero. A complement argument and submodularity show
that every translate meeting X equals X. Thus X is a subgroup.
-/

open scoped Pointwise

namespace WeakSum

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- All the elements of a subgroup, as a finset of ambient elements. -/
noncomputable def subgroupFinset (H : AddSubgroup G) : Finset G := by
  classical
  exact (H : Set G).toFinset

@[simp] theorem mem_subgroupFinset {H : AddSubgroup G} {a : G} :
    a ∈ subgroupFinset H ↔ a ∈ H := by
  classical
  exact Set.mem_toFinset

@[simp] theorem card_subgroupFinset (H : AddSubgroup G) :
    (subgroupFinset H).card = Nat.card H := by
  classical
  unfold subgroupFinset
  rw [Set.toFinset_card]
  exact (Nat.card_eq_fintype_card (α := ↥(H : Set G))).symm

variable [DecidableEq G] {A B X : Finset G} {t : ℕ}

/-- A normalized smallest minimizer of the growth under addition of A. -/
private structure IsAtom (A X : Finset G) (t : ℕ) : Prop where
  zero : (0 : G) ∈ X
  proper : (A + X).card < Fintype.card G
  cost : (A + X).card = X.card + t
  minCost : ∀ Y : Finset G, Y.Nonempty → (A + Y).card < Fintype.card G →
    Y.card + t ≤ (A + Y).card
  minSize : ∀ Y : Finset G, Y.Nonempty → (A + Y).card < Fintype.card G →
    (A + Y).card = Y.card + t → X.card ≤ Y.card

private theorem choose_atom (ha : A.Nonempty) (hb : B.Nonempty)
    (hne : (A + B).card < Fintype.card G) :
    ∃ t X, IsAtom A X t := by
  classical
  let P : ℕ → Prop := fun r => ∃ Y : Finset G, Y.Nonempty ∧
    (A + Y).card < Fintype.card G ∧ (A + Y).card = Y.card + r
  have hp : ∃ r, P r := by
    refine ⟨(A + B).card - B.card, B, hb, hne, ?_⟩
    exact (Nat.add_sub_of_le (Finset.card_le_card_add_left ha)).symm
  let t := Nat.find hp
  have ht : P t := Nat.find_spec hp
  let Q : ℕ → Prop := fun m => ∃ Y : Finset G, Y.Nonempty ∧
    (A + Y).card < Fintype.card G ∧ (A + Y).card = Y.card + t ∧ Y.card = m
  have hq : ∃ m, Q m := by
    obtain ⟨Y, hy, hy', he⟩ := ht
    exact ⟨Y.card, Y, hy, hy', he, rfl⟩
  obtain ⟨Y, hy, hy', he, hm⟩ := Nat.find_spec hq
  obtain ⟨y, hyY⟩ := hy
  refine ⟨t, Y + {-y}, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_add.mpr ⟨y, hyY, -y, Finset.mem_singleton_self _, add_neg_cancel y⟩
  · rw [← add_assoc, Finset.card_add_singleton]
    exact hy'
  · rw [← add_assoc, Finset.card_add_singleton, Finset.card_add_singleton]
    exact he
  · intro Z hz hz'
    have hle : Z.card ≤ (A + Z).card := Finset.card_le_card_add_left ha
    have hmin : t ≤ (A + Z).card - Z.card :=
      Nat.find_min' hp ⟨Z, hz, hz', (Nat.add_sub_of_le hle).symm⟩
    omega
  · intro Z hz hz' he'
    rw [Finset.card_add_singleton, hm]
    exact Nat.find_min' hq ⟨Z, hz, hz', he', rfl⟩

/-- The negative complement is also a minimizer, so it cannot be smaller. -/
private theorem IsAtom.room (h : IsAtom A X t) :
    X.card + (A + X).card ≤ Fintype.card G := by
  let Y := -((A + X)ᶜ)
  have hcard : Y.card = Fintype.card G - (A + X).card := by
    unfold Y
    rw [Finset.card_neg, Finset.card_compl]
  have hY : Y.Nonempty := Finset.card_pos.mp (hcard.symm ▸ Nat.sub_pos_of_lt h.proper)
  have hsub : A + Y ⊆ (-X)ᶜ := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨c, hc, rfl⟩ := Finset.mem_neg.mp hb
    apply Finset.mem_compl.mpr
    intro he
    obtain ⟨x, hx, e⟩ := Finset.mem_neg.mp he
    apply (Finset.mem_compl.mp hc)
    refine Finset.mem_add.mpr ⟨a, ha, x, hx, ?_⟩
    calc
      a + x = (a + -c) + c + x := by abel
      _ = -x + c + x := by rw [← e]
      _ = c := by abel
  have hle := Finset.card_le_card hsub
  rw [Finset.card_compl, Finset.card_neg] at hle
  have hx : 0 < X.card := Finset.card_pos.mpr ⟨0, h.zero⟩
  have hy' : (A + Y).card < Fintype.card G := by
    have := h.proper
    omega
  have hlo := h.minCost Y hY hy'
  have hc := h.cost
  have hp := h.proper
  have heq : (A + Y).card = Y.card + t := by omega
  have := h.minSize Y hY hy' heq
  omega

/-- A translate that meets the atom has the same elements as the atom. -/
private theorem IsAtom.translate (h : IsAtom A X t) {g : G} (hg : g ∈ X) :
    X + {g} = X := by
  let Y := X + {g}
  have hy : Y.card = X.card := Finset.card_add_singleton _ _
  have hcost : (A + Y).card = (A + X).card := by
    unfold Y
    rw [← add_assoc, Finset.card_add_singleton]
  have hi : (X ∩ Y).Nonempty := by
    refine ⟨g, Finset.mem_inter.mpr ⟨hg, ?_⟩⟩
    exact Finset.mem_add.mpr ⟨0, h.zero, g, Finset.mem_singleton_self g, zero_add g⟩
  have hip : (A + (X ∩ Y)).card < Fintype.card G :=
    lt_of_le_of_lt (Finset.card_le_card (Finset.add_subset_add_left
      Finset.inter_subset_left)) h.proper
  have hmin := h.minCost _ hi hip
  have hsub : (A + (X ∩ Y)).card + (A + (X ∪ Y)).card ≤
      (A + X).card + (A + Y).card := by
    rw [Finset.add_union, ← Finset.card_inter_add_card_union (A + X) (A + Y)]
    exact Nat.add_le_add_right (Finset.card_le_card Finset.add_inter_subset) _
  have hr := h.room
  have ht := h.cost
  have hi' := Finset.card_pos.mpr hi
  have hup : (A + (X ∪ Y)).card < Fintype.card G := by omega
  have hmin' := h.minCost _ ⟨0, Finset.mem_union.mpr (.inl h.zero)⟩ hup
  have hu := Finset.card_inter_add_card_union X Y
  have heq : (A + (X ∩ Y)).card = (X ∩ Y).card + t := by omega
  have hs := h.minSize _ hi hip heq
  have hx : X ∩ Y = X := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hs
  have hy' : X ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    (hy.trans_le hs)
  exact hy'.symm.trans hx

/-- Some subgroup grows no more under addition of A than B does. -/
theorem growth_subgroup (ha : A.Nonempty) (hb : B.Nonempty)
    (hne : (A + B).card < Fintype.card G) :
    ∃ H : AddSubgroup G,
      (A + subgroupFinset H).card < Fintype.card G ∧
      (A + subgroupFinset H).card + B.card ≤ (A + B).card + Nat.card H := by
  obtain ⟨t, X, h⟩ := choose_atom ha hb hne
  let H : AddSubgroup G :=
    { carrier := (X : Set G)
      zero_mem' := h.zero
      add_mem' := by
        intro a b h₁ h₂
        change a + b ∈ X
        rw [← h.translate h₂]
        exact Finset.add_mem_add h₁ (Finset.mem_singleton_self b)
      neg_mem' := by
        intro a h₁
        have hz : (0 : G) ∈ X + {a} := by rw [h.translate h₁]; exact h.zero
        obtain ⟨b, hb, c, hc, he⟩ := Finset.mem_add.mp hz
        rw [Finset.mem_singleton.mp hc] at he
        change -a ∈ X
        rw [← eq_neg_of_add_eq_zero_left he]
        exact hb }
  have hs : subgroupFinset H = X := by
    ext a
    exact mem_subgroupFinset
  have hc : Nat.card H = X.card := by rw [← card_subgroupFinset, hs]
  refine ⟨H, ?_⟩
  rw [hc, hs]
  have hm := h.minCost B hb hne
  have ht := h.cost
  exact ⟨h.proper, by omega⟩

/-- If doubling is small and does not cover G, some nontrivial subgroup has
growth under addition of A no larger than the growth of A itself. -/
theorem exists_atom (ha : A.Nonempty) (hne : (A + A).card < Fintype.card G)
    (hsmall : (A + A).card + 1 < 2 * A.card) :
    ∃ H : AddSubgroup G, 1 < Nat.card H ∧
      (A + subgroupFinset H).card < Fintype.card G ∧
      (A + subgroupFinset H).card + A.card ≤ (A + A).card + Nat.card H := by
  obtain ⟨H, hp, hc⟩ := growth_subgroup ha ha hne
  have hH : (subgroupFinset H).Nonempty := ⟨0, mem_subgroupFinset.mpr H.zero_mem⟩
  have hle : A.card ≤ (A + subgroupFinset H).card := Finset.card_le_card_add_right hH
  exact ⟨H, by omega, hp, hc⟩

end WeakSum
