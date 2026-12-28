module

public import WeakSum.Normalize
public import WeakSum.Character

/-!
# From an extremal set to a cyclic quotient

The tiling first yields a colouring with no additive triples away from
3-torsion. A separate argument in the 3-torsion subgroup bounds its size.
-/

@[expose] public section

namespace WeakSum

variable {G : Type*} [AddCommGroup G] {A : Finset G} {x : G}

/-- The consequences of equality in the three-translate argument. -/
structure Cover (A : Finset G) (x : G) : Prop where
  weak : Weak A
  first : x ∈ A
  nx : x ≠ 0
  tx : Tors x
  symm : ∀ a ∈ A, -a ∈ A
  cover : ∀ g : G, g ∈ A ∨ g + x ∈ A ∨ g - x ∈ A
  doubles : ∀ a ∈ A, a + a ∈ A → Tors a

namespace Cover

private theorem hom_of_tors (h : Tors x) :
    ∃ ι : ZMod 3 →+ G, ι 1 = x := by
  let z : ℤ →+ G := {
    toFun := fun n => n • x
    map_zero' := zero_smul _ _
    map_add' := fun a b => add_smul a b x }
  have hz : z (↑(3 : ℕ)) = 0 := by
    change ((3 : ℕ) : ℤ) • x = 0
    rw [natCast_zsmul]
    exact h
  let φ := ZMod.lift 3 ⟨z, hz⟩
  have he : φ (↑(1 : ℤ)) = z 1 := ZMod.lift_coe 3 ⟨z, hz⟩ 1
  rw [Int.cast_one] at he
  exact ⟨φ, he.trans (one_smul ℤ x)⟩

theorem colouring (C : Cover A x) : ∃ f : G → ZMod 3, Avoid f := by
  obtain ⟨ι, hi⟩ := hom_of_tors C.tx
  have trich : ∀ r : ZMod 3, r = 0 ∨ r = 1 ∨ r = -1 := by decide
  have lift (g : G) : ∃ r, g + ι r ∈ A := by
    rcases C.cover g with h | h | h
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by rwa [hi]⟩
    · exact ⟨-1, by rwa [map_neg, hi, ← sub_eq_add_neg]⟩
  choose f hf using lift
  have avoid (a : G) (ha : ¬ Tors a) (b : G) :
      a + ι (f a) + (b + ι (f b)) ∉ A := by
    intro h
    have he := C.weak (hf a) (hf b) h
    rw [← he] at h
    have ht := C.doubles _ (hf a) h
    have ht' : Tors (ι (f a)) := by
      rcases trich (f a) with h | h | h
      · rw [h, map_zero]; exact tors_zero
      · rw [h, hi]; exact C.tx
      · rw [h, map_neg, hi]; exact C.tx.neg
    exact ha ((tors_add_right_iff ht' a).mp ht)
  refine ⟨f, ?_, ?_⟩
  · intro a ha b e
    apply avoid a ha b
    rw [add_add_add_comm, ← map_add, ← e]
    exact hf _
  · intro a ha
    have hz : f (-a) + f a = 0 := by
      have hd : ι (f (-a) + f a) ∉ A := by
        intro hh
        apply avoid a ha (-a)
        rwa [add_add_add_comm, add_neg_cancel, zero_add, ← map_add, add_comm (f a)]
      rcases trich (f (-a) + f a) with h | h | h
      · exact h
      · rw [h, hi] at hd; exact (hd C.first).elim
      · rw [h, map_neg, hi] at hd; exact (hd (C.symm _ C.first)).elim
    exact eq_neg_of_add_eq_zero_left hz

/-- Two 3-torsion representatives off the line of x agree up to sign. -/
private theorem parallel (C : Cover A x) {y z : G}
    (hy : y ∈ A) (hz : z ∈ A) (ty : Tors y) (tz : Tors z)
    (hyx : y ≠ x) (hyn : y ≠ -x) (hzx : z ≠ x) (hzn : z ≠ -x) :
    z = y ∨ z = -y := by
  by_contra! ne
  have alt (g : G) (hg : g ∉ A) : ∃ p, (p = x ∨ p = -x) ∧ g + p ∈ A := by
    rcases (C.cover g).resolve_left hg with h | h
    · exact ⟨x, Or.inl rfl, h⟩
    · exact ⟨-x, Or.inr rfl, by simpa [sub_eq_add_neg] using h⟩
  obtain ⟨p, hp, hm⟩ := alt (y+z) (fun h => ne.1 (C.weak hy hz h).symm)
  obtain ⟨q, hq, hn⟩ := alt (y-z) (by
    intro h
    rw [sub_eq_add_neg] at h
    exact ne.2 (by rw [C.weak hy (C.symm _ hz) h, neg_neg]))
  have cases : q = p ∨ q = -p := by
    rcases hp with h | h <;> rcases hq with h' | h' <;> simp [h, h']
  have cancel (a b : G) (ha : Tors a) (hb : Tors b)
      (he : a + a = b + b) : a = b := by
    rw [ha.double, hb.double] at he
    exact neg_injective he
  have tp : Tors p := by
    rcases hp with h | h
    · rw [h]; exact C.tx
    · rw [h]; exact C.tx.neg
  rcases cases with h | h
  · subst q
    have hsum : (y + z + p) + -(y - z + p) ∈ A := by
      rw [show y + z + p + -(y - z + p) = z + z by abel, tz.double]
      exact C.symm _ hz
    have he := C.weak hm (C.symm _ hn) hsum
    have ey : y = -p := cancel y (-p) ty tp.neg (by
      rw [show y + y = (y + z + p) + (y - z + p) + (-p + -p) by abel, he]
      abel)
    rcases hp with h | h
    · rw [h] at ey; exact hyn ey
    · rw [h, neg_neg] at ey; exact hyx ey
  · subst q
    have hsum : y + z + p + (y - z + -p) ∈ A := by
      rw [show y + z + p + (y - z + -p) = y + y by abel, ty.double]
      exact C.symm _ hy
    have he := C.weak hm hn hsum
    have ez : z = -p := cancel z (-p) tz tp.neg (by
      rw [show z + z = (y + z + p) - (y - z + -p) + (-p + -p) by abel, he]
      abel)
    rcases hp with h | h
    · rw [h] at ez; exact hzn ez
    · rw [h, neg_neg] at ez; exact hzx ez

/-- At most two opposite pairs in the set can have order three. -/
private theorem pairs (C : Cover A x) :
    ∃ y : G, ∀ z ∈ A, Tors z → z = x ∨ z = -x ∨ z = y ∨ z = -y := by
  by_cases h : ∃ y ∈ A, Tors y ∧ y ≠ x ∧ y ≠ -x
  · obtain ⟨y, hy, ty, hyx, hyn⟩ := h
    refine ⟨y, fun z hz tz => ?_⟩
    by_cases hzx : z = x
    · exact Or.inl hzx
    by_cases hzn : z = -x
    · exact Or.inr (.inl hzn)
    exact Or.inr (.inr (C.parallel hy hz ty tz hyx hyn hzx hzn))
  · refine ⟨x, fun z hz tz => ?_⟩
    by_cases hzx : z = x
    · exact Or.inl hzx
    exact Or.inr (.inl (Classical.byContradiction fun hzn => h ⟨z, hz, tz, hzx, hzn⟩))

theorem small (C : Cover A x) : SmallTors G := by
  classical
  obtain ⟨y, hy⟩ := C.pairs
  let line (a : G) : Finset G := {0, a, -a}
  have bound (a : G) : (line a).card ≤ 3 := by
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) 1)
  let S := ((line x) ×ˢ (line y)).image (fun p => p.1 + p.2)
  refine ⟨S, Finset.card_image_le.trans ?_, ?_⟩
  · rw [Finset.card_product]
    exact Nat.mul_le_mul (bound x) (bound y)
  intro g tg
  have introS (u v : G) (hu : u ∈ line x) (hv : v ∈ line y) (e : u + v = g) :
      g ∈ S := Finset.mem_image.mpr ⟨(u,v), Finset.mem_product.mpr ⟨hu,hv⟩, e⟩
  have pack (a b : G) (ha : a ∈ A) (ta : Tors a) (hb : b ∈ line x)
      (he : a + b = g) : g ∈ S := by
    have hax (ha' : a ∈ line x) : g ∈ S := by
      apply introS (a + b) 0 _ (by simp [line]) (by simpa using he)
      simp only [line, Finset.mem_insert, Finset.mem_singleton] at ha' hb ⊢
      have hn : -x + -x = x := by rw [← neg_add, C.tx.double, neg_neg]
      rcases ha' with h | h | h <;> rcases hb with h' | h' | h' <;>
        simp [h, h', C.tx.double, hn]
    rcases hy a ha ta with h | h | h | h
    · apply hax; simp [line, h]
    · apply hax; simp [line, h]
    · exact introS b a hb (by simp [line, h]) ((add_comm _ _).trans he)
    · exact introS b a hb (by simp [line, h]) ((add_comm _ _).trans he)
  rcases C.cover g with h | h | h
  · exact pack g 0 h tg (by simp [line]) (add_zero _)
  · exact pack (g+x) (-x) h (tg.add C.tx) (by simp [line]) (by abel)
  · exact pack (g-x) x h (tg.sub C.tx) (by simp [line]) (by abel)

/-- The only possible exponents have index at most three. -/
theorem index_bound [Fintype G] (C : Cover A x) (ho : Odd (Fintype.card G)) :
    Fintype.card G ≤ 3 * AddMonoid.exponent G := by
  have h3 : 3 ∣ AddMonoid.exponent G := by
    have he : addOrderOf x = 3 := addOrderOf_eq_prime C.tx C.nx
    exact he ▸ AddMonoid.addOrder_dvd_exponent x
  obtain ⟨k, hk⟩ := h3
  have hpos : 0 < k := by
    have hn := AddMonoid.exponent_ne_zero_of_finite (G := G)
    omega
  have hann (a : G) : Tors (k • a) := by
    rw [Tors, ← mul_nsmul, Nat.mul_comm k 3, ← hk]
    exact AddMonoid.exponent_nsmul_eq_zero a
  obtain ⟨f, hf⟩ := C.colouring
  obtain ⟨g, hg⟩ := hf.normalize
  have := hg.cardinal ho C.small k hpos hann
  omega

end Cover
end WeakSum
