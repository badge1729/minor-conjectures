module

public import WeakSum.Basic

/-!
# The integral defect of a colouring

For a colouring by three colours, a nonzero additive defect has a unique
representative in {-1, 1}. If the defect vanishes exactly on triples meeting
a subgroup, the representative is a genuine integer cocycle. The key is
parity. The cocycle discrepancy is even, divisible by three and at most four
in absolute value.
-/

@[expose] public section

namespace WeakSum

variable {G : Type*} [AddCommGroup G]

/-- The 3-torsion subgroup, written as a predicate so that case splits
keep the ambient type unchanged. -/
def Tors (a : G) : Prop := (3 : ℕ) • a = 0

theorem tors_zero : Tors (0 : G) := by simp [Tors]

theorem Tors.add {a b : G} (ha : Tors a) (hb : Tors b) : Tors (a + b) := by
  simp [Tors, smul_add, show (3 : ℕ) • a = 0 from ha, show (3 : ℕ) • b = 0 from hb]

theorem Tors.neg {a : G} (ha : Tors a) : Tors (-a) := by
  simp [Tors, show (3 : ℕ) • a = 0 from ha]

theorem Tors.sub {a b : G} (ha : Tors a) (hb : Tors b) : Tors (a - b) := by
  rw [sub_eq_add_neg]
  exact ha.add hb.neg

theorem tors_add_right_iff {b : G} (hb : Tors b) (a : G) : Tors (a + b) ↔ Tors a :=
  ⟨fun h => by simpa using h.sub hb, fun h => h.add hb⟩

theorem tors_add_left_iff {a : G} (ha : Tors a) (b : G) : Tors (a + b) ↔ Tors b := by
  rw [add_comm]; exact tors_add_right_iff ha _

theorem tors_neg_iff (a : G) : Tors (-a) ↔ Tors a :=
  ⟨fun h => by simpa using h.neg, Tors.neg⟩

theorem double_cancel_odd [Fintype G] (ho : Odd (Fintype.card G))
    {a : G} (h : a + a = 0) : a = 0 := by
  have hc : Fintype.card G • a = 0 := card_nsmul_eq_zero
  obtain ⟨k, hk⟩ := ho
  rw [hk, add_nsmul, one_nsmul, Nat.mul_comm, mul_nsmul, two_nsmul, ← smul_add, h,
    smul_zero, zero_add] at hc
  exact hc

theorem tors_double_iff [Fintype G] (ho : Odd (Fintype.card G)) (a : G) :
    Tors (a + a) ↔ Tors a := by
  refine ⟨fun h => ?_, fun h => h.add h⟩
  apply double_cancel_odd ho
  rwa [← smul_add]

/-- A colouring with exactly the specified vanishing set of its defect. -/
def Regular (f : G → ZMod 3) : Prop :=
  ∀ a b : G, f (a + b) = f a + f b ↔ Tors a ∨ Tors b ∨ Tors (a + b)

namespace Regular

def centered (i : ZMod 3) : ℤ :=
  if i = 0 then 0 else if i = 1 then 1 else -1

private theorem cast_centered (i : ZMod 3) : (centered i : ZMod 3) = i := by
  exact (show ∀ j : ZMod 3, (centered j : ZMod 3) = j by decide) i

/-- An integer lift of the defect. -/
def defect (f : G → ZMod 3) (a b : G) : ℤ :=
  centered (f a + f b - f (a + b))

variable {f : G → ZMod 3}

theorem cast_defect (a b : G) :
    (defect f a b : ZMod 3) = f a + f b - f (a + b) := cast_centered _

theorem defect_zero (hf : Regular f) (a b : G) :
    defect f a b = 0 ↔ Tors a ∨ Tors b ∨ Tors (a + b) := by
  rw [← hf]
  constructor
  · intro h
    have hh := cast_defect (f := f) a b
    rw [h, Int.cast_zero] at hh
    exact (sub_eq_zero.mp hh.symm).symm
  · intro h
    simp [defect, h, centered]

theorem defect_bound (f : G → ZMod 3) (a b : G) :
    -1 ≤ defect f a b ∧ defect f a b ≤ 1 := by
  unfold defect centered
  split_ifs <;> decide

open Classical in
private noncomputable def bit (a : G) : ℤ := if Tors a then 0 else 1

private theorem defect_parity (hf : Regular f) (a b : G) :
    2 ∣ defect f a b - (bit a + bit b + bit (a + b)) := by
  classical
  have hz := hf.defect_zero a b
  obtain ⟨l, u⟩ := defect_bound f a b
  unfold bit
  by_cases ha : Tors a
  · rw [ite_eq_left ha, (tors_add_left_iff ha b), hz.mpr (.inl ha)]
    split <;> decide
  by_cases hb : Tors b
  · rw [ite_eq_left hb, (tors_add_right_iff hb a), hz.mpr (.inr (.inl hb))]
    split <;> decide
  rw [ite_eq_right ha, ite_eq_right hb]
  split
  · rename_i hab
    rw [hz.mpr (.inr (.inr hab))]
    decide
  · rename_i hab
    have hn : defect f a b ≠ 0 := by simp [hz, ha, hb, hab]
    omega

/-- The integer cocycle identity, with no wraparound. -/
theorem cocycle (hf : Regular f) (a b c : G) :
    defect f a b + defect f (a + b) c = defect f a (b + c) + defect f b c := by
  have h₁ := hf.defect_parity a b
  have h₂ := hf.defect_parity (a + b) c
  have h₃ := hf.defect_parity a (b + c)
  have h₄ := hf.defect_parity b c
  rw [add_assoc a b c] at h₂
  have hm : (3 : ℤ) ∣ (defect f a b + defect f (a + b) c) -
      (defect f a (b + c) + defect f b c) := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    simp only [Int.cast_sub, Int.cast_add, cast_defect, add_assoc a b c]
    abel
  have hb₁ := defect_bound f a b
  have hb₂ := defect_bound f (a + b) c
  have hb₃ := defect_bound f a (b + c)
  have hb₄ := defect_bound f b c
  omega

end Regular
end WeakSum
