module

public import WeakSum.Basic

@[expose] public section

/-!
The closed middle third of a cyclic group of order 3q is weakly sum-free.
On taking the product with a group of order three, remove the zero entry
from both endpoint fibres. The only sums returning to the middle third
have identical endpoints as summands. On those fibres, distinct nonzero
entries sum to the missing zero.
-/

namespace WeakSum

section Lower
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable {k : ℕ} [NeZero k]

private theorem lower_transfer (e : G ≃+ H) {m : ℕ} (A : Finset H)
    (hw : Weak A) (hc : A.card = m) :
    ∃ B : Finset G, Weak B ∧ B.card = m := by
  refine ⟨A.map e.symm.toEquiv.toEmbedding, ?_, by rw [Finset.card_map, hc]⟩
  intro x y hx hy hxy
  rw [Finset.mem_map_equiv] at hx hy hxy
  change e x ∈ A at hx
  change e y ∈ A at hy
  change e (x + y) ∈ A at hxy
  rw [map_add] at hxy
  exact e.injective (hw hx hy hxy)

private def modBand (k start len : ℕ) : Finset (ZMod k) :=
  (Finset.range len).image fun i => ((start + i : ℕ) : ZMod k)

omit [NeZero k] in
private theorem modBand_card {start len : ℕ} (hb : start + len ≤ k) :
    (modBand k start len).card = len := by
  unfold modBand
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have hi' : i < len := Finset.mem_range.mp hi
  have hj' : j < len := Finset.mem_range.mp hj
  have h1 : start + i < k := by omega
  have h2 : start + j < k := by omega
  have hv := congrArg ZMod.val hij
  change ((start + i : ℕ) : ZMod k).val = ((start + j : ℕ) : ZMod k).val at hv
  rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  omega

private theorem mem_modBand {start len : ℕ} (hb : start + len ≤ k) (x : ZMod k) :
    x ∈ modBand k start len ↔ start ≤ x.val ∧ x.val < start + len := by
  simp only [modBand, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [ZMod.val_natCast_of_lt (show start + i < k by omega)]
    omega
  · intro hx
    refine ⟨x.val - start, by omega, ?_⟩
    rw [Nat.add_sub_of_le hx.1, ZMod.natCast_zmod_val]

private def middleThird (k : ℕ) : Finset (ZMod k) :=
  modBand k (k / 3) (k / 3 + 1)

private theorem middleThird_card :
    (middleThird k).card = k / 3 + 1 := by
  have hpos := NeZero.pos k
  exact modBand_card (by omega)

private theorem mem_middleThird (x : ZMod k) :
    x ∈ middleThird k ↔ k / 3 ≤ x.val ∧ x.val ≤ 2 * (k / 3) := by
  have hpos := NeZero.pos k
  unfold middleThird
  rw [mem_modBand (k := k) (start := k / 3) (len := k / 3 + 1) (by omega)]
  omega

private theorem middleThird_sum (hk : 3 ∣ k) {x y : ZMod k}
    (hx : x ∈ middleThird k) (hy : y ∈ middleThird k)
    (hxy : x + y ∈ middleThird k) :
    x = y ∧ (x.val = k / 3 ∨ x.val = 2 * (k / 3)) ∧
      ((x + y).val = k / 3 ∨ (x + y).val = 2 * (k / 3)) := by
  rw [mem_middleThird] at hx hy hxy
  have hmul : 3 * (k / 3) = k := Nat.mul_div_cancel' hk
  have hint : x.val + y.val = (x + y).val ∨ x.val + y.val = (x + y).val + k := by
    rcases lt_or_ge (x.val + y.val) k with h | h
    · exact .inl (ZMod.val_add_of_lt h).symm
    · exact .inr (ZMod.val_add_val_of_le h)
  exact ⟨ZMod.val_injective k (by omega), by omega, by omega⟩

/-- The cyclic construction has one point beyond the ordinary middle third. -/
theorem lower_cyclic (e : G ≃+ ZMod k) (hk : 3 ∣ k) :
    ∃ A : Finset G, Weak A ∧ A.card = k / 3 + 1 := by
  refine lower_transfer e (middleThird k) ?_ (middleThird_card (k := k))
  intro x y hx hy hxy
  exact (middleThird_sum hk hx hy hxy).1

/-- All three copies of the strict interior, and two copies of each endpoint. -/
theorem lower_product (e : G ≃+ ZMod 3 × ZMod k) (hk : 3 ∣ k) :
    ∃ A : Finset G, Weak A ∧ A.card = k + 1 := by
  have hpos := NeZero.pos k
  have hmul : 3 * (k / 3) = k := Nat.mul_div_cancel' hk
  let l : ZMod k := ↑(k / 3)
  let u : ZMod k := ↑(2 * (k / 3))
  have hl : l.val = k / 3 := ZMod.val_natCast_of_lt (by omega)
  have hu : u.val = 2 * (k / 3) := ZMod.val_natCast_of_lt (by omega)
  let P := (Finset.univ : Finset (ZMod 3)) ×ˢ middleThird k
  let A := (P.erase (0, l)).erase (0, u)
  refine lower_transfer e A ?_ ?_
  · have parts (x : ZMod 3 × ZMod k) (hx : x ∈ A) :
        x.2 ∈ middleThird k ∧ (x.2.val = k / 3 ∨ x.2.val = 2 * (k / 3) → x.1 ≠ 0) := by
      obtain ⟨hxu, hx⟩ := Finset.mem_erase.mp hx
      obtain ⟨hxl, hx⟩ := Finset.mem_erase.mp hx
      refine ⟨(Finset.mem_product.mp hx).2, ?_⟩
      intro hx hzero
      rcases hx with he | he
      · exact hxl (Prod.ext hzero (ZMod.val_injective k (he.trans hl.symm)))
      · exact hxu (Prod.ext hzero (ZMod.val_injective k (he.trans hu.symm)))
    intro x y hx hy hxy
    obtain ⟨hx, nx⟩ := parts x hx
    obtain ⟨hy, ny⟩ := parts y hy
    obtain ⟨hxy, nxy⟩ := parts (x + y) hxy
    obtain ⟨eq, a, b⟩ := middleThird_sum hk hx hy hxy
    have h3 : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → a = b := by decide
    exact Prod.ext (h3 x.1 y.1 (nx a) (ny (by rwa [← eq])) (nxy b)) eq
  · have hlP : (0, l) ∈ P :=
      Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_middleThird l).mpr (by omega)⟩
    have huP : (0, u) ∈ P.erase (0, l) := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_product.mpr
        ⟨Finset.mem_univ _, (mem_middleThird u).mpr (by omega)⟩⟩
      intro h
      have he : u = l := congrArg Prod.snd h
      rw [he] at hu
      omega
    have hp : P.card = 3 * (k / 3 + 1) := by
      unfold P
      rw [Finset.card_product, Finset.card_univ, ZMod.card, middleThird_card]
    unfold A
    rw [Finset.card_erase_of_mem huP, Finset.card_erase_of_mem hlP, hp]
    omega

omit [NeZero k] in
private theorem lower_fibre_equiv (f : G →+ ZMod k) (hf : Function.Surjective f) :
    ∃ e : G ≃ f.ker × ZMod k, ∀ x, (e x).2 = f x := by
  classical
  let g := Function.surjInv hf
  have hg (y : ZMod k) : f (g y) = y := Function.surjInv_eq hf y
  let e : G ≃ f.ker × ZMod k :=
    { toFun := fun x => (⟨x - g (f x), by
        rw [AddMonoidHom.mem_ker, map_sub, hg, sub_self]⟩, f x)
      invFun := fun p => p.1.val + g p.2
      left_inv := fun x => sub_add_cancel x (g (f x))
      right_inv := by
        rintro ⟨a, y⟩
        have ha : f a.val = 0 := a.property
        have h : f (a.val + g y) = y := by rw [map_add, ha, hg, zero_add]
        apply Prod.ext
        · apply Subtype.ext
          change a.val + g y - g (f (a.val + g y)) = a.val
          rw [h, add_sub_cancel_right]
        · exact h }
  exact ⟨e, fun x => rfl⟩

omit [NeZero k] in
private theorem lower_card_eq (f : G →+ ZMod k) (hf : Function.Surjective f) :
    Nat.card G = Nat.card f.ker * k := by
  obtain ⟨e, _⟩ := lower_fibre_equiv f hf
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod]

/-- A set of entire fibres in a finite group has product cardinality. -/
private theorem fullFibres [Finite G] (f : G →+ ZMod k) (hf : Function.Surjective f)
    (I : Finset (ZMod k)) :
    ∃ B : Finset G, (∀ x, x ∈ B ↔ f x ∈ I) ∧ B.card = Nat.card G / k * I.card := by
  classical
  obtain ⟨e, he⟩ := lower_fibre_equiv f hf
  let _ := Fintype.ofFinite f.ker
  have hc : Nat.card G / k = Fintype.card f.ker := by
    rw [lower_card_eq f hf, Nat.mul_div_cancel _ (NeZero.pos k), Nat.card_eq_fintype_card]
  refine ⟨((Finset.univ : Finset f.ker) ×ˢ I).map e.symm.toEmbedding, ?_, ?_⟩
  · intro x
    rw [Finset.mem_map_equiv, Finset.mem_product, and_iff_right (Finset.mem_univ _)]
    change (e x).2 ∈ I ↔ f x ∈ I
    rw [he]
  · rw [Finset.card_map, Finset.card_product, Finset.card_univ, hc]

/-- Lift the open middle third of a cyclic quotient. This lower bound works
for any positive quotient order, with no primality assumption. -/
theorem lower_strong [Finite G] (f : G →+ ZMod k) (hf : Function.Surjective f) :
    ∃ A : Finset G, Strong A ∧ A.card = Nat.card G / k * ((k + 1) / 3) := by
  let a := k / 3 + 1
  let b := (k + 1) / 3
  have hpos := NeZero.pos k
  have hb : a + b ≤ k := by unfold a b; omega
  obtain ⟨A, hA, hc⟩ := fullFibres f hf (modBand k a b)
  refine ⟨A, ?_, by rw [hc, modBand_card hb]⟩
  intro x y hx hy hxy
  have hx' := (mem_modBand hb _).mp ((hA _).mp hx)
  have hy' := (mem_modBand hb _).mp ((hA _).mp hy)
  have hz := (mem_modBand hb _).mp ((hA _).mp hxy)
  rw [map_add] at hz
  unfold a b at hx' hy' hz
  rcases lt_or_ge ((f x).val + (f y).val) k with h | h
  · rw [ZMod.val_add_of_lt h] at hz
    omega
  · have := ZMod.val_add_val_of_le h
    omega

theorem lower_typeII [Finite G] (f : G →+ ZMod k) (hf : Function.Surjective f)
    (hk : k % 3 = 0) :
    ∃ A : Finset G, Strong A ∧ A.card = Nat.card G / 3 := by
  obtain ⟨A, hA, hc⟩ := lower_strong f hf
  have hd : k ∣ Nat.card G := ⟨Nat.card f.ker, by rw [lower_card_eq f hf, Nat.mul_comm]⟩
  refine ⟨A, hA, ?_⟩
  have h : (Nat.card G / k * ((k + 1) / 3)) * 3 = Nat.card G := by
    rw [Nat.mul_assoc, show (k + 1) / 3 * 3 = k by omega, Nat.div_mul_cancel hd]
  omega

end Lower

end WeakSum
