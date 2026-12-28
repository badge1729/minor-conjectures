module

public import WeakSum.Atom

/-!
# Ordinary sum-free sets of density greater than one third

A small-growth subgroup permits descent to the quotient.  Fewer than one
coset's worth of points are missing from the occupied cosets.  A sum in
the quotient with a nonzero summand would force a full coset's worth of
missing points, by pairing elements of the two distinct cosets.
-/

@[expose] public section

open scoped Pointwise
open Finset
namespace WeakSum

universe u
variable {G : Type u} [AddCommGroup G] {A : Finset G}

/-- Even a single translate supplies the elementary half bound. -/
theorem Strong.half [Fintype G] (ha : Strong A) : 2 * A.card ≤ Fintype.card G := by
  classical
  by_cases h : A.Nonempty
  · obtain ⟨a, h⟩ := h
    let B := A.image (a + ·)
    have hd : Disjoint A B := by
      apply disjoint_left.mpr
      intro y hy hy'
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy'
      exact ha h hb hy
    have hb : B.card = A.card := card_image_of_injective _ (fun _ _ he => add_left_cancel he)
    have hc := card_le_univ (A ∪ B)
    rwa [card_union_of_disjoint hd, hb, ← two_mul] at hc
  · simp [not_nonempty_iff_eq_empty.mp h]

namespace Strong

private theorem lift_count [Finite G] (H : AddSubgroup G) [DecidableEq (G ⧸ H)] :
    A.card ≤ (A.image (QuotientAddGroup.mk' H)).card * Nat.card H := by
  classical
  let π := QuotientAddGroup.mk' H
  let C := A.image π
  have hr : ∀ c : ↥C, ∃ g : G, π g = (c : G ⧸ H) := fun c =>
    QuotientAddGroup.mk'_surjective H c
  choose r hr using hr
  let c : ↥A → ↥C := fun a => ⟨π a, mem_image_of_mem π a.property⟩
  have hd (a : ↥A) : (a : G) - r (c a) ∈ H := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change π ((a : G) - r (c a)) = 0
    rw [map_sub, hr]
    exact sub_self _
  let e : ↥A → ↥C × H := fun a => (c a, ⟨(a : G) - r (c a), hd a⟩)
  have hi : Function.Injective e := by
    intro a b he
    have hp : c a = c b := congrArg Prod.fst he
    have hq : (a : G) - r (c a) = (b : G) - r (c b) :=
      congrArg (fun p : ↥C × H => (p.2 : G)) he
    rw [hp] at hq
    exact Subtype.ext (sub_left_inj.mp hq)
  have h := Nat.card_le_card_of_injective e hi
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ↥A),
    Nat.card_eq_fintype_card (α := ↥C), Fintype.card_coe, Fintype.card_coe] at h
  exact h

variable [Fintype G] [DecidableEq G]

private theorem outside (ha : Strong A) (H : AddSubgroup G)
    (hs : Fintype.card G < 3 * A.card)
    (hp : (A + subgroupFinset H).card < Fintype.card G) :
    ∃ x ∈ A, x ∉ H := by
  by_contra! hin
  obtain ⟨a, ha'⟩ := card_pos.mp (show A.card > 0 by omega)
  let B := A.image (a + ·)
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy'
    exact ha ha' hb hy
  have hb : B.card = A.card := card_image_of_injective _ (fun _ _ he => add_left_cancel he)
  have hsub : A ∪ B ⊆ subgroupFinset H := by
    intro y hy
    rw [mem_subgroupFinset]
    rcases mem_union.mp hy with h | h
    · exact hin y h
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp h
      exact H.add_mem (hin a ha') (hin b hb)
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hd, hb, card_subgroupFinset] at hle
  have hlt : Nat.card H < Fintype.card G := by
    rw [← card_subgroupFinset]
    exact lt_of_le_of_lt (card_le_card_add_left ⟨a, ha'⟩) hp
  have hdiv : Nat.card H ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, H.card_eq_card_quotient_mul_card_addSubgroup]
    exact dvd_mul_left _ _
  obtain ⟨m, hm⟩ := hdiv
  have htwo : 2 ≤ m := by
    by_contra! he
    rcases (show m = 0 ∨ m = 1 by omega) with h | h <;>
      simp [h] at hm
    all_goals omega
  have hbound := Nat.mul_le_mul_left (Nat.card H) htwo
  omega

private theorem quotient_no_hit (ha : Strong A) (H : AddSubgroup G)
    (hgap : (A + subgroupFinset H).card < A.card + Nat.card H)
    {a b c : G} (ha' : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hne : a ∉ H)
    (he : QuotientAddGroup.mk' H a + QuotientAddGroup.mk' H b =
      QuotientAddGroup.mk' H c) : False := by
  classical
  let π := QuotientAddGroup.mk' H
  have hπ : π a ≠ 0 := mt (QuotientAddGroup.eq_zero_iff a).mp hne
  let S := (A + subgroupFinset H) \ A
  let y (u : H) := b + (u : G)
  let f (u : H) := if y u ∈ A then a + y u else y u
  have py (u : H) : π (y u) = π b := by
    have hu : π (u : G) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr u.property
    change π (b + (u : G)) = π b
    rw [map_add, hu, add_zero]
  have sep (u v : H) : a + y u ≠ y v := by
    intro h
    have e := congrArg π h
    rw [map_add, py, py] at e
    exact hπ (add_right_cancel (e.trans (zero_add _).symm))
  have yi : Function.Injective y := by
    intro u v h
    exact Subtype.ext (add_left_cancel h)
  have hi : Function.Injective f := by
    intro u v huv
    unfold f at huv
    split_ifs at huv
    · exact yi (add_left_cancel huv)
    · exact (sep u v huv).elim
    · exact (sep v u huv.symm).elim
    · exact yi huv
  have hm (u : H) : f u ∈ S := by
    unfold f
    split
    · rename_i h
      apply mem_sdiff.mpr
      refine ⟨?_, ha ha' h⟩
      have ht : π (a + y u - c) = 0 := by
        rw [map_sub, map_add, py]
        exact sub_eq_zero.mpr he
      have ht' : a + y u - c ∈ H := (QuotientAddGroup.eq_zero_iff _).mp ht
      exact mem_add.mpr ⟨c, hc, _, mem_subgroupFinset.mpr ht', by abel⟩
    · rename_i h
      exact mem_sdiff.mpr
        ⟨mem_add.mpr ⟨b, hb, u, mem_subgroupFinset.mpr u.property, rfl⟩, h⟩
  let e : H → ↥S := fun u => ⟨f u, hm u⟩
  have hle : Nat.card H ≤ Nat.card ↥S :=
    Nat.card_le_card_of_injective e (fun _ _ h => hi (congrArg Subtype.val h))
  have hsub : A ⊆ A + subgroupFinset H := by
    intro d hd
    exact mem_add.mpr ⟨d, hd, 0, mem_subgroupFinset.mpr H.zero_mem, add_zero d⟩
  rw [Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe] at hle
  unfold S at hle
  rw [card_sdiff_of_subset hsub] at hle
  have := card_le_card hsub
  omega

private theorem quotient_strong (ha : Strong A) (H : AddSubgroup G)
    [DecidableEq (G ⧸ H)] (hs : Fintype.card G < 3 * A.card)
    (hp : (A + subgroupFinset H).card < Fintype.card G)
    (hg : (A + subgroupFinset H).card < A.card + Nat.card H) :
    Strong (A.image (QuotientAddGroup.mk' H)) := by
  intro i j hi hj hij
  obtain ⟨a, ha', rfl⟩ := mem_image.mp hi
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
  obtain ⟨c,hc,he⟩ := mem_image.mp hij
  by_cases h : a ∈ H
  · obtain ⟨x, hx, hnx⟩ := ha.outside H hs hp
    exact ha.quotient_no_hit H hg hx ha' hx hnx
      (by rw [show QuotientAddGroup.mk' H a = 0 from
        (QuotientAddGroup.eq_zero_iff _).mpr h, add_zero])
  · exact ha.quotient_no_hit H hg ha' hb hc h he.symm

/-- Any ordinary density strictly exceeding one third is explained by a
divisor congruent to two modulo three. -/
theorem density {X : Type u} [AddCommGroup X] [Fintype X] {S : Finset X}
    (hS : Strong S) (hlarge : Fintype.card X < 3 * S.card) :
    ∃ d : ℕ, d ∣ Fintype.card X ∧ d % 3 = 2 ∧
      3 * S.card * d ≤ (d + 1) * Fintype.card X := by
  classical
  suffices main : ∀ n : ℕ, ∀ {Y : Type u} [AddCommGroup Y] [Fintype Y] {B : Finset Y},
      Fintype.card Y = n → Strong B → Fintype.card Y < 3 * B.card →
      ∃ d : ℕ, d ∣ Fintype.card Y ∧ d % 3 = 2 ∧
        3 * B.card * d ≤ (d + 1) * Fintype.card Y from main _ rfl hS hlarge
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y instG instF B hn ha hs
    by_cases he : 3 * B.card ≤ Fintype.card Y + 1
    · exact ⟨Fintype.card Y, dvd_refl _, by omega, Nat.mul_le_mul_right _ he⟩
    have hne : B.Nonempty := card_pos.mp (by omega)
    have hd : Disjoint (B+B) B := by
      apply disjoint_left.mpr
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
      exact ha hx hy
    have hsum := card_le_univ ((B+B) ∪ B)
    rw [card_union_of_disjoint hd] at hsum
    obtain ⟨H, hH, hp, hg⟩ := exists_atom hne
      (show (B+B).card < Fintype.card Y by omega) (by omega)
    let _ : Fintype (Y ⧸ H) := Fintype.ofFinite _
    let C := B.image (QuotientAddGroup.mk' H)
    have hc : Strong C := ha.quotient_strong H hs hp (by omega)
    have hl : B.card ≤ C.card * Nat.card H := lift_count H
    have hq : Fintype.card Y = Fintype.card (Y ⧸ H) * Nat.card H := by
      simpa only [Nat.card_eq_fintype_card (α := Y), Nat.card_eq_fintype_card (α := Y ⧸ H)]
        using H.card_eq_card_quotient_mul_card_addSubgroup
    have hlt : Fintype.card (Y ⧸ H) < n := by
      rw [← hn, hq]
      simpa using Nat.mul_lt_mul_of_pos_left hH (Fintype.card_pos (α := Y ⧸ H))
    have hmore : Fintype.card (Y ⧸ H) < 3 * C.card := by
      apply Nat.lt_of_mul_lt_mul_right (a := Nat.card H)
      rw [← hq, Nat.mul_assoc]
      exact hs.trans_le (Nat.mul_le_mul_left 3 hl)
    obtain ⟨d, hdv, hm, hub⟩ := ih _ hlt rfl hc hmore
    refine ⟨d, hq.symm ▸ dvd_mul_of_dvd_left hdv _, hm, ?_⟩
    calc
      _ ≤ 3 * (C.card * Nat.card H) * d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)
      _ = 3 * C.card * d * Nat.card H := by ring
      _ ≤ (d + 1) * Fintype.card (Y ⧸ H) * Nat.card H :=
        Nat.mul_le_mul_right _ hub
      _ = _ := by rw [Nat.mul_assoc, ← hq]

end Strong
end WeakSum
