module

public import WeakSum.Defect

/-!
# Normalizing the three-colouring

The original colouring chooses one of three translates meeting the weakly
sum-free set. On each line parallel to a 3-torsion element it has a constant
increment outside the 3-torsion subgroup. The increment is independent of
the line, so we can use it in place of the original colour on the subgroup.
-/

@[expose] public section

namespace WeakSum

variable {G : Type*} [AddCommGroup G]

/-- Away from the 3-torsion subgroup the section is odd, and no additive
equality is possible if the first argument is outside that subgroup. -/
structure Avoid (f : G → ZMod 3) : Prop where
  ne : ∀ ⦃a : G⦄, ¬ Tors a → ∀ b : G, f (a + b) ≠ f a + f b
  odd : ∀ ⦃a : G⦄, ¬ Tors a → f (-a) = - f a

theorem Tors.double {t : G} (h : Tors t) : t + t = -t := by
  apply eq_neg_of_add_eq_zero_left
  change (3 : ℕ) • t = 0 at h
  rw [show (3 : ℕ) = 2 + 1 by decide, add_nsmul, two_nsmul, one_nsmul] at h
  exact h

namespace Avoid

variable {f : G → ZMod 3}

private theorem line_arithmetic : ∀ r s u z : ZMod 3,
    r ≠ z → s ≠ z → u ≠ z → r + s + u = 0 → r = u := by decide

/-- Along a line of length three, the forward and backward increments agree. -/
theorem line (hf : Avoid f) {a t : G} (ha : ¬ Tors a) (ht : Tors t) :
    f (a + t) - f a = f a - f (a - t) := by
  have hap : ¬ Tors (a + t) := mt (tors_add_right_iff ht a).mp ha
  have ham : ¬ Tors (a - t) := by
    rw [sub_eq_add_neg, tors_add_right_iff ht.neg]
    exact ha
  refine line_arithmetic _ (f (a - t) - f (a + t)) _ (f t) ?_ ?_ ?_ (by abel)
  · intro h
    apply hf.ne ha t
    rw [sub_eq_iff_eq_add.mp h, add_comm]
  · intro h
    apply hf.ne hap t
    rw [add_assoc, ht.double, ← sub_eq_add_neg, sub_eq_iff_eq_add.mp h, add_comm (f t)]
  · intro h
    apply hf.ne ham t
    rw [sub_add_cancel]
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

private theorem pair_arithmetic : ∀ r s z : ZMod 3,
    z ≠ 0 → z ≠ r - s → z ≠ s - r → r = s := by decide

/-- The slopes on any two such lines coincide. -/
theorem slopes (hf : Avoid f) {a b t : G} (ha : ¬ Tors a) (hb : ¬ Tors b)
    (ht : Tors t) : f (a + t) - f a = f (b + t) - f b := by
  apply pair_arithmetic _ _ (f (a+b) - (f a + f b))
  · exact sub_ne_zero.mpr (hf.ne ha b)
  · intro h
    have hp : ¬ Tors (a + t) := mt (tors_add_right_iff ht a).mp ha
    apply hf.ne hp (b-t)
    rw [show a + t + (b - t) = a + b by abel]
    rw [hf.line hb ht] at h
    rw [sub_eq_iff_eq_add.mp h]
    abel
  · intro h
    have hp : ¬ Tors (b + t) := mt (tors_add_right_iff ht b).mp hb
    apply hf.ne hp (a-t)
    rw [show b + t + (a - t) = a + b by abel]
    rw [hf.line ha ht] at h
    rw [sub_eq_iff_eq_add.mp h]
    abel

/-- The zero pattern can be made exact by changing only 3-torsion colours. -/
theorem normalize (hf : Avoid f) : ∃ g : G → ZMod 3, Regular g := by
  classical
  by_cases h : ∀ a : G, Tors a
  · exact ⟨fun _ => 0, fun a b => by simp [h a]⟩
  push Not at h
  obtain ⟨p, hp⟩ := h
  let g : G → ZMod 3 := fun a => if Tors a then f (p+a) - f p else f a
  have off (a : G) (ha : ¬ Tors a) : g a = f a := ite_eq_right ha
  have onT (t : G) (ht : Tors t) (a : G) (ha : ¬ Tors a) :
      g t = f (a+t) - f a := (ite_eq_left ht).trans (hf.slopes hp ha ht)
  have addT (a t : G) (ht : Tors t) : g (a+t) = g a + g t := by
    by_cases ha : Tors a
    · have hpa : ¬ Tors (p+a) := mt (tors_add_right_iff ha p).mp hp
      rw [onT _ (ha.add ht) p hp, onT a ha p hp, onT t ht _ hpa, add_assoc p a t]
      abel
    · have hat : ¬ Tors (a+t) := mt (tors_add_right_iff ht a).mp ha
      rw [off _ hat, off _ ha, onT _ ht a ha]
      abel
  refine ⟨g, fun a b => ?_⟩
  by_cases hb : Tors b
  · exact iff_of_true (addT a b hb) (.inr (.inl hb))
  by_cases ha : Tors a
  · exact iff_of_true (by rw [add_comm a b, addT b a ha, add_comm]) (.inl ha)
  by_cases hab : Tors (a+b)
  · have hna : ¬ Tors (-a) := mt (tors_neg_iff a).mp ha
    refine iff_of_true ?_ (.inr (.inr hab))
    rw [onT _ hab _ hna, off a ha, off b hb, hf.odd ha,
        show -a + (a+b) = b by abel]
    abel
  · rw [off _ hab, off _ ha, off _ hb]
    exact iff_of_false (hf.ne ha b) (by simp [ha, hb, hab])

end Avoid
end WeakSum
