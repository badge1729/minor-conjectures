import WeakSum.Bounds
import WeakSum.Obstructions

/-!
# Exact weak and ordinary sum-free maxima in type II

The final statements use additive equivalences, so no choice of invariant
factor presentation or coordinates is part of the hypothesis.
-/

namespace WeakSum

variable (G : Type*) [AddCommGroup G] [Fintype G]

/-- The two positive families. The first is cyclic of any allowed order. -/
def PositiveFamily : Prop :=
  IsAddCyclic G ∨ ∃ w : ℕ, 0 < w ∧ Nonempty (G ≃+ ZMod 3 × ZMod (3 * w))

theorem family_iff_index (ht : TypeII (Fintype.card G)) :
    PositiveFamily G ↔ Fintype.card G ≤ 3 * AddMonoid.exponent G := by
  constructor
  · intro h
    apply (typeII_extra_iff G ht).mp
    rcases h with cyc | ⟨w, hw, ⟨e⟩⟩
    · have hn : 0 < Nat.card G := Nat.card_pos
      let _ : NeZero (Nat.card G) := ⟨hn.ne'⟩
      rw [← Nat.card_eq_fintype_card]
      exact lower_cyclic (zmodAddCyclicAddEquiv cyc).symm
        (by rw [Nat.card_eq_fintype_card]; exact ht.2)
    · let _ : NeZero (3*w) := ⟨by omega⟩
      rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, ZMod.card, ZMod.card,
          Nat.mul_div_cancel_left (3*w) (by decide : 0 < 3)]
      exact lower_product e (dvd_mul_right _ _)
  · intro h
    rcases small_index_classification G ht.2 (odd_of_not_typeI ht.1) h with
      ⟨k,hk,_,⟨e⟩⟩ | ⟨k,hk,⟨w,rfl⟩,he⟩
    · left
      let _ : NeZero k := ⟨hk.ne'⟩
      exact isAddCyclic_of_surjective e.symm.toAddMonoidHom e.symm.surjective
    · exact Or.inr ⟨w,by omega,he⟩

/-- The extra point exists exactly for the two listed families. -/
theorem typeII_criterion (ht : TypeII (Fintype.card G)) :
    (∃ A : Finset G, Weak A ∧ A.card = Fintype.card G / 3 + 1) ↔ PositiveFamily G :=
  (typeII_extra_iff G ht).trans (family_iff_index G ht).symm

/-- Both numerical maxima, with attainment, for every finite abelian group
whose order is a multiple of 3 and has no prime factor 2 modulo 3. -/
theorem typeII_classification (h3 : 3 ∣ Fintype.card G)
    (hp : ∀ p : ℕ, p.Prime → p ∣ Fintype.card G → p % 3 ≠ 2) :
    Maximum (Strong (G := G)) (Fintype.card G / 3) ∧
    (PositiveFamily G ↔ Maximum (Weak (G := G)) (Fintype.card G / 3 + 1)) ∧
    (¬ PositiveFamily G ↔ Maximum (Weak (G := G)) (Fintype.card G / 3)) := by
  have ht : TypeII (Fintype.card G) :=
    ⟨fun ⟨p,h,d,r⟩ => hp p h d r, h3⟩
  have h := typeII_weak G ht
  refine ⟨typeII_strong G ht, ?_⟩
  by_cases hi : Fintype.card G ≤ 3 * AddMonoid.exponent G
  · rw [ite_eq_left hi] at h
    have good := (family_iff_index G ht).mpr hi
    exact ⟨iff_of_true good h, iff_of_false (not_not.mpr good)
      (fun hv => by have := h.unique hv; omega)⟩
  · rw [ite_eq_right hi, add_zero] at h
    have bad := mt (family_iff_index G ht).mp hi
    exact ⟨iff_of_false bad (fun hv => by have := h.unique hv; omega),
      iff_of_true bad h⟩

/-- On a product of cyclic groups the index of the exponent is the gcd.
This corollary only treats the type II branch. -/
theorem typeII_rank_two {r s : ℕ} [NeZero r] [NeZero s] (ht : TypeII (r*s)) :
    Maximum (Strong (G := ZMod r × ZMod s)) (r*s/3) ∧
    Maximum (Weak (G := ZMod r × ZMod s))
      (r*s/3 + if Nat.gcd r s ≤ 3 then 1 else 0) := by
  let H := ZMod r × ZMod s
  have card : Fintype.card H = r*s := by simp [H, Fintype.card_prod, ZMod.card]
  have ex : AddMonoid.exponent H = Nat.lcm r s := by
    unfold H
    rw [AddMonoid.exponent_prod, ← ringChar_eq_addMonoidExponent,
      ← ringChar_eq_addMonoidExponent, ZMod.ringChar_zmod_n, ZMod.ringChar_zmod_n]
    rfl
  have hl := Nat.lcm_pos (NeZero.pos r) (NeZero.pos s)
  have hi : r*s ≤ 3 * Nat.lcm r s ↔ Nat.gcd r s ≤ 3 := by
    calc
      _ ↔ Nat.gcd r s * Nat.lcm r s ≤ 3 * Nat.lcm r s := by rw [Nat.gcd_mul_lcm]
      _ ↔ _ := ⟨fun h => Nat.le_of_mul_le_mul_right h hl, fun h => Nat.mul_le_mul_right _ h⟩
  have h : TypeII (Fintype.card H) := by rwa [card]
  have a := typeII_strong H h
  have b := typeII_weak H h
  rw [card] at a b
  rw [ex] at b
  exact ⟨a, by simpa only [hi] using b⟩

/-- The smallest rank-two obstruction of 3-power order. -/
theorem nine_square :
    Maximum (Strong (G := ZMod 9 × ZMod 9)) 27 ∧
    Maximum (Weak (G := ZMod 9 × ZMod 9)) 27 := by
  let G := ZMod 9 × ZMod 9
  have card : Fintype.card G = 81 := by simp [G, Fintype.card_prod, ZMod.card]
  have ht : TypeII (Fintype.card G) := by
    rw [card]
    refine ⟨?_, by decide⟩
    rintro ⟨p,hp,d,r⟩
    have d' : p ∣ 3^4 := d
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow d')
    omega
  have hs := typeII_strong G ht
  have hw := typeII_weak G ht
  have e : AddMonoid.exponent G = 9 := by
    unfold G
    rw [AddMonoid.exponent_prod, ← ringChar_eq_addMonoidExponent, ZMod.ringChar_zmod_n]
    rfl
  rw [card] at hs hw
  rw [e, ite_eq_right (by decide)] at hw
  exact ⟨hs,hw⟩

theorem elementary_cube :
    Maximum (Strong (G := ZMod 3 × ZMod 3 × ZMod 3)) 9 ∧
    Maximum (Weak (G := ZMod 3 × ZMod 3 × ZMod 3)) 9 := by
  let G := ZMod 3 × ZMod 3 × ZMod 3
  have card : Fintype.card G = 27 := by simp [G, Fintype.card_prod, ZMod.card]
  have ht : TypeII (Fintype.card G) := by
    rw [card]
    refine ⟨?_, by decide⟩
    rintro ⟨p,hp,d,r⟩
    have d' : p ∣ 3^3 := d
    have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow d')
    omega
  have hs := typeII_strong G ht
  have hw := typeII_weak G ht
  have e : AddMonoid.exponent G = 3 := by
    unfold G
    rw [AddMonoid.exponent_prod, AddMonoid.exponent_prod,
        ← ringChar_eq_addMonoidExponent, ZMod.ringChar_zmod_n]
    rfl
  rw [card] at hs hw
  rw [e, ite_eq_right (by decide)] at hw
  exact ⟨hs,hw⟩

end WeakSum
