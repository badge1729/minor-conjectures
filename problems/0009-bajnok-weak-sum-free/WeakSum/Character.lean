module

public import WeakSum.Defect

/-!
# A cyclic quotient from a lifted cocycle

Accumulate the defect along a string of k equal elements, where 3k kills G.
The result is additive modulo k, and its vanishing forces 3-torsion.
-/

@[expose] public section

namespace WeakSum

variable {G : Type*} [AddCommGroup G]

/-- The 3-torsion subgroup can be covered by a set of at most nine points. -/
def SmallTors (G : Type*) [AddCommGroup G] : Prop :=
  ∃ S : Finset G, S.card ≤ 9 ∧ ∀ a : G, Tors a → a ∈ S

namespace Regular

variable {f : G → ZMod 3}

theorem defect_comm (f : G → ZMod 3) (a b : G) :
    defect f a b = defect f b a := by
  unfold defect
  rw [add_comm a b, add_comm (f a) (f b)]

private theorem four (hf : Regular f) (a b c d : G) :
    defect f a b + defect f c d + defect f (a + b) (c + d) =
    defect f a c + defect f b d + defect f (a + c) (b + d) := by
  have h₁ := hf.cocycle a b (c+d)
  have h₂ := hf.cocycle a c (b+d)
  have h₃ := hf.cocycle b c d
  have h₄ := hf.cocycle c b d
  rw [add_left_comm b c d] at h₁
  rw [add_comm c b, defect_comm f c b] at h₄
  omega

/-- The sum of the k defects of successively adding a to zero. -/
def charge (f : G → ZMod 3) (a : G) : ℕ → ℤ
  | 0 => 0
  | k + 1 => charge f a k + defect f (k • a) a

private theorem charge_bound (hf : Regular f) (a : G) (k : ℕ) (hk : 0 < k) :
    -(k : ℤ) < charge f a k ∧ charge f a k < k := by
  cases k with
  | zero => omega
  | succ k =>
    clear hk
    induction k with
    | zero =>
      simp [charge, (hf.defect_zero 0 a).mpr (.inl tors_zero)]
    | succ k ih =>
      rw [charge]
      have h := defect_bound f ((k + 1) • a) a
      omega

theorem charge_add (hf : Regular f) (a b : G) (k : ℕ) :
    charge f a k + charge f b k - charge f (a + b) k + defect f (k • a) (k • b) =
      k * defect f a b := by
  induction k with
  | zero =>
    simp [charge, (hf.defect_zero 0 0).mpr (.inl tors_zero)]
  | succ k ih =>
    simp only [charge, succ_nsmul, smul_add, Nat.cast_succ, add_mul, one_mul]
    have h := hf.four (k • a) (k • b) a b
    omega

private theorem multiple_eq_zero {k : ℕ} {z : ℤ}
    (h : (z : ZMod k) = 0) (hl : -(k : ℤ) < z) (hu : z < k) : z = 0 := by
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z k).mp h
  rcases lt_trichotomy q 0 with hn | he | hp
  · have hq' : q ≤ -1 := by omega
    have hm := mul_le_mul_of_nonneg_left hq' (Int.natCast_nonneg k)
    omega
  · simp [hq, he]
  · have hq' : 1 ≤ q := by omega
    have hm := mul_le_mul_of_nonneg_left hq' (Int.natCast_nonneg k)
    omega

/-- In odd order, a regular colouring identifies G/G[3] with a subgroup
of the cyclic group of any positive order k for which 3k kills G. -/
theorem character [Fintype G] (hf : Regular f) (ho : Odd (Fintype.card G))
    (k : ℕ) (hk : 0 < k) (hann : ∀ a : G, Tors (k • a)) :
    ∃ Φ : G →+ ZMod k, ∀ a, Φ a = 0 ↔ Tors a := by
  have key (a b : G) : charge f a k + charge f b k - charge f (a + b) k =
      (k : ℤ) * defect f a b := by
    simpa only [(hf.defect_zero _ _).mpr (Or.inl (hann a)), add_zero]
      using hf.charge_add a b k
  have hadd (a b : G) : (charge f (a + b) k : ZMod k) =
      (charge f a k : ZMod k) + (charge f b k : ZMod k) := by
    have h := congrArg (fun t : ℤ => (t : ZMod k)) (key a b)
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, sub_eq_zero] at h
    exact h.symm
  have hz (a : G) (ha : Tors a) : charge f a k = 0 := by
    suffices h : ∀ m, charge f a m = 0 from h k
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [charge, ih, (hf.defect_zero _ a).mpr (.inr (.inl ha)), zero_add]
  refine ⟨⟨⟨fun a => (charge f a k : ZMod k), by simp [hz 0 tors_zero]⟩, hadd⟩, ?_⟩
  intro a
  change (charge f a k : ZMod k) = 0 ↔ Tors a
  refine ⟨fun h => ?_, fun ha => by simp [hz a ha]⟩
  obtain ⟨ha, hb⟩ := hf.charge_bound a k hk
  have he := multiple_eq_zero h ha hb
  obtain ⟨hl, hu⟩ := hf.charge_bound (a+a) k hk
  have ht := key a a
  have hc : (charge f (a+a) k : ZMod k) = 0 := by rw [hadd, h, zero_add]
  have he' := multiple_eq_zero hc hl hu
  rw [he, he', add_zero, sub_zero] at ht
  have hzero := (mul_eq_zero.mp ht.symm).resolve_left (by omega)
  rcases (hf.defect_zero a a).mp hzero with h' | h' | h'
  · exact h'
  · exact h'
  · exact (tors_double_iff ho a).mp h'

theorem cardinal [Fintype G] (hf : Regular f) (ho : Odd (Fintype.card G))
    (ht : SmallTors G) (k : ℕ) (hk : 0 < k) (hann : ∀ a : G, Tors (k • a)) :
    Fintype.card G ≤ k * 9 := by
  classical
  let _ : NeZero k := ⟨hk.ne'⟩
  obtain ⟨Φ, hΦ⟩ := hf.character ho k hk hann
  obtain ⟨S, hs, hc⟩ := ht
  have rep (z : ZMod k) : ∃ t : G, ∀ a : G, Φ a = z → Φ t = z := by
    by_cases h : ∃ a, Φ a = z
    · obtain ⟨a, ha⟩ := h
      exact ⟨a, fun _ _ => ha⟩
    · exact ⟨0, fun a ha => (h ⟨a, ha⟩).elim⟩
  choose r hr using rep
  have mem (a : G) : a - r (Φ a) ∈ S := by
    apply hc
    rw [← hΦ, map_sub, hr (Φ a) a rfl, sub_self]
  let e : G → ZMod k × ↥S := fun a => (Φ a, ⟨a - r (Φ a), mem a⟩)
  have hinj : Function.Injective e := by
    intro a b hab
    have hp : Φ a = Φ b := congrArg Prod.fst hab
    have hq : a - r (Φ a) = b - r (Φ b) :=
      congrArg (fun p : ZMod k × ↥S => p.2.val) hab
    rw [hp] at hq
    exact sub_left_inj.mp hq
  calc
    _ ≤ Fintype.card (ZMod k × ↥S) := Fintype.card_le_of_injective e hinj
    _ = k * S.card := by simp [Fintype.card_prod, ZMod.card]
    _ ≤ _ := Nat.mul_le_mul_left k hs

end Regular
end WeakSum
