module
public import Init
public section

/-! Jian Liu, Proof of a double inequality in triangles, Conjecture 1 (71).
The median and the angle bisectors enter via their squared-length identities.
Proof.lean instantiates this result using the real square root. -/

def liuP {R : Type} [Lean.Grind.Field R] (x y z : R) : R :=
  let a := y+z
  let b := x+z
  let c := x+y
  let s := x+y+z
  let A := x+2*y+z
  let B := x+3*y
  let C := 2*a
  let g := (a+b)^2
  let M := 4*x*s + (y-z)^2
  9*(a*b+b*c+c*a)*A^2*B*g -
    (A+B+C)*(M*A*B*g + 16*a*c*y*s*g + 8*b*z*s*A^2*B)

theorem liu_cauchy {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    (m u v A B C : R) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    (m+u+v)^2 * (A*B*C) ≤ (A+B+C) * (m^2*B*C + u^2*A*C + v^2*A*B) := by
  apply Lean.Grind.OrderedAdd.sub_nonneg_iff.mp
  rw [show (A+B+C) * (m^2*B*C + u^2*A*C + v^2*A*B) - (m+u+v)^2 * (A*B*C) =
      C*(B*m-A*u)^2 + B*(C*m-A*v)^2 + A*(C*u-B*v)^2 by grind only]
  have hh : ∀ (s t : R), 0 < s → 0 ≤ s*t^2 :=
    fun _ _ hs => Lean.Grind.OrderedRing.mul_nonneg (Std.le_of_lt hs) Lean.Grind.OrderedRing.sq_nonneg
  have hh' := Lean.Grind.OrderedAdd.add_le_add
    (Lean.Grind.OrderedAdd.add_le_add (hh C (B*m-A*u) hC) (hh B (C*m-A*v) hB))
    (hh A (C*u-B*v) hA)
  simpa only [Lean.Grind.AddCommMonoid.zero_add] using hh'

theorem liu_weighted_cancel {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {a b c : R} (hc : 0 < c) (h : a * c ≤ b * c) : a ≤ b := by
  apply Classical.byContradiction
  intro hn
  exact Std.not_le_of_gt
    (Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right (Lean.Grind.LinearOrder.lt_of_not_le hn) hc) h

theorem liu_scaled {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    (m u v A B C g M U V T : R)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hg : 0 < g)
    (hM : 4*m^2 = M) (hU : 4*(A^2*u^2) = U) (hV : 4*(g*v^2) = C*V)
    (hP : 0 ≤ 9*T*A^2*B*g - (A+B+C)*(M*A*B*g + U*g + V*A^2*B)) :
    4*(m+u+v)^2 ≤ 9*T ∧
    (4*(m+u+v)^2 = 9*T → 9*T*A^2*B*g - (A+B+C)*(M*A*B*g + U*g + V*A^2*B) = 0) := by
  have hq : 0 < A^2 := by
    rw [Lean.Grind.Semiring.pow_two]
    exact Lean.Grind.OrderedRing.mul_pos hA hA
  have hd := Lean.Grind.OrderedRing.mul_pos
    (Lean.Grind.OrderedRing.mul_pos (Lean.Grind.OrderedRing.mul_pos hq hB) hg) hC
  have hw : 0 ≤ 4*A*g := Lean.Grind.OrderedRing.mul_nonneg
    (Lean.Grind.OrderedRing.mul_nonneg (Lean.Grind.OrderedRing.ofNat_nonneg 4) (Std.le_of_lt hA))
    (Std.le_of_lt hg)
  have bound : 4*(m+u+v)^2 * (A^2*B*g*C) ≤
      (A+B+C)*(M*A*B*g + U*g + V*A^2*B)*C := by
    calc
      _ = 4*A*g * ((m+u+v)^2 * (A*B*C)) := by grind only
      _ ≤ 4*A*g * ((A+B+C) * (m^2*B*C + u^2*A*C + v^2*A*B)) :=
        Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_left (liu_cauchy m u v A B C hA hB hC) hw
      _ = (A+B+C)*((4*m^2)*A*B*g*C + (4*(A^2*u^2))*g*C + (4*(g*v^2))*A^2*B) := by grind only
      _ = (A+B+C)*(M*A*B*g + U*g + V*A^2*B)*C := by rw [hM, hU, hV]; grind only
  constructor
  · apply liu_weighted_cancel hd
    calc
      _ ≤ _ := bound
      _ ≤ (9*T*A^2*B*g)*C := Lean.Grind.OrderedRing.mul_le_mul_of_nonneg_right
        (Lean.Grind.OrderedAdd.sub_nonneg_iff.mp hP) (Std.le_of_lt hC)
      _ = _ := by grind only
  · intro he
    rw [he, show 9*T * (A^2*B*g*C) = 9*T*A^2*B*g*C by grind only] at bound
    have rev := liu_weighted_cancel hC bound
    have fwd := Lean.Grind.OrderedAdd.sub_nonneg_iff.mp hP
    rw [Std.le_antisymm rev fwd]
    grind only

theorem liu_weighted {R : Type} [Lean.Grind.Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    (x y z m u v : R) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hm : 4*m^2 = 4*x*(x+y+z) + (y-z)^2)
    (hu : (x+2*y+z)^2*u^2 = 4*(y+z)*(x+y)*y*(x+y+z))
    (hv : (x+y+2*z)^2*v^2 = 4*(y+z)*(x+z)*z*(x+y+z))
    (hp : 0 ≤ liuP x y z) :
    4*(m+u+v)^2 ≤ 9*((y+z)*(x+z)+(x+z)*(x+y)+(x+y)*(y+z)) ∧
    (4*(m+u+v)^2 = 9*((y+z)*(x+z)+(x+z)*(x+y)+(x+y)*(y+z)) → liuP x y z = 0) := by
  have hA : 0 < x+2*y+z := by grind only
  have hB : 0 < x+3*y := by grind only
  have hC : 0 < 2*(y+z) := by grind only
  have hg : 0 < (y+z+(x+z))^2 := by
    rw [Lean.Grind.Semiring.pow_two]
    have hs : 0 < y+z+(x+z) := by grind only
    exact Lean.Grind.OrderedRing.mul_pos hs hs
  refine liu_scaled m u v (x+2*y+z) (x+3*y) (2*(y+z)) ((y+z+(x+z))^2)
    _ (16*(y+z)*(x+y)*y*(x+y+z)) (8*(x+z)*z*(x+y+z)) _
    hA hB hC hg hm ?_ ?_ hp
  · rw [hu]
    grind only
  · rw [show y+z+(x+z) = x+y+2*z by grind only, hv]
    grind only

-- Set z = y + q and collect the terms in the two differences x - y
-- and q. Each square has a coefficient nonnegative throughout this half.
theorem liu_poly_identity {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R] (x y q : R) :
    4 * liuP x y (y + q) =
      (2 * (x - y) - q)^2 *
        (855*y^5 + 1281*x*y^4 + 722*x^2*y^3 + 190*x^3*y^2 + 23*x^4*y + x^5) +
      q * (3 * (x - y) - q)^2 *
        (610*y^4 + 712*x*y^3 + 280*x^2*y^2 + 30*x^3*y) +
      q^2 * (4 * (x - y) - q)^2 *
        (140*y^3 + 70*x*y^2 + x^2*y) +
      q * (x - y)^2 *
        (1734*y^4 + 1688*x*y^3 + 600*x^2*y^2 + 210*x^3*y + 24*x^4 +
         q * (4869*y^3 + 4541*x*y^2 + 1283*x^2*y + 87*x^3) +
         q^2 * (3348*y^2 + 1786*x*y + 224*x^2) +
         q^3 * (967*y + 248*x) + 96*q^4) +
      q^3 * (666*y^4 + 6*x*y^3) +
      q^4 * (149*y^3 + 24*x*y^2) := by
  unfold liuP
  grind only

theorem liu_cert_add {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  grind only

theorem liu_cert_pow {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {a : R} {n : Nat} (ha : 0 ≤ a) : 0 ≤ a ^ n := by
  induction n with
  | zero =>
      rw [Lean.Grind.Semiring.pow_zero]
      exact Lean.Grind.OrderedRing.zero_le_one
  | succ n ih =>
      rw [Lean.Grind.Semiring.pow_succ]
      exact Lean.Grind.OrderedRing.mul_nonneg ih ha

theorem liu_cert_cancel {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {a : R} (h : 0 ≤ 4 * a) : 0 ≤ a := by
  grind only

theorem liu_poly {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    (x y z : R) (hx : 0 < x) (hy : 0 < y) (_hz : 0 < z)
    (hyz : y ≤ z) : 0 ≤ liuP x y z := by
  have hq : 0 ≤ z - y := Lean.Grind.OrderedAdd.sub_nonneg_iff.mpr hyz
  have hx' := Lean.Grind.Preorder.le_of_lt hx
  have hy' := Lean.Grind.Preorder.le_of_lt hy
  have h := liu_poly_identity x y (z - y)
  rw [show y + (z - y) = z by grind only] at h
  apply liu_cert_cancel
  rw [h]
  repeat' first
    | apply liu_cert_add
    | apply Lean.Grind.OrderedRing.mul_nonneg
    | apply Lean.Grind.OrderedRing.sq_nonneg
    | apply liu_cert_pow
    | assumption
    | apply Lean.Grind.OrderedRing.ofNat_nonneg

-- Equality in the certificate forces the first and fifth summands to vanish.
theorem liu_positive_power {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {t : R} (ht : 0 < t) (n : Nat) : 0 < t^n := by
  induction n with
  | zero => rw [Lean.Grind.Semiring.pow_zero]; grind only
  | succ n ih => rw [Lean.Grind.Semiring.pow_succ]; exact Lean.Grind.OrderedRing.mul_pos ih ht

theorem liu_vanish {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    {d q A B C D E F : R}
    (h : (2*d-q)^2*A + B + C + D + q^3*E + F = 0)
    (hq : 0 ≤ q) (ha : 0 < A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hd : 0 ≤ D) (he : 0 < E) (hf : 0 ≤ F) : d = 0 ∧ q = 0 := by
  have h1 := Lean.Grind.OrderedRing.mul_nonneg
    (Lean.Grind.OrderedRing.sq_nonneg (a := 2*d-q)) (Std.le_of_lt ha)
  have hq0 : q = 0 := by
    apply Classical.byContradiction
    intro hn
    have hp : 0 < q := by grind only
    have := Lean.Grind.OrderedRing.mul_pos (liu_positive_power hp 3) he
    grind only
  refine ⟨?_, hq0⟩
  apply Classical.byContradiction
  intro hn
  have hp : 2*d-q ≠ 0 := by grind only
  have := Lean.Grind.OrderedRing.mul_pos (Lean.Grind.OrderedRing.sq_pos hp) ha
  subst q
  grind only

theorem liu_poly_zero {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    (x y z : R) (hx : 0 < x) (hy : 0 < y) (hyz : y ≤ z)
    (hp : liuP x y z = 0) : x-y = 0 ∧ z-y = 0 := by
  have hq : 0 ≤ z - y := Lean.Grind.OrderedAdd.sub_nonneg_iff.mpr hyz
  have hx' := Std.le_of_lt hx
  have hy' := Std.le_of_lt hy
  have h := liu_poly_identity x y (z-y)
  rw [show y+(z-y) = z by grind only, hp, Lean.Grind.Semiring.mul_zero] at h
  refine liu_vanish (d := x-y) (q := z-y) h.symm hq ?_ ?_ ?_ ?_ ?_ ?_
  · have hpos := liu_positive_power hx 5
    have hn : 0 ≤ 855*y^5 + 1281*x*y^4 + 722*x^2*y^3 + 190*x^3*y^2 + 23*x^4*y := by
      repeat' first | apply liu_cert_add | apply Lean.Grind.OrderedRing.mul_nonneg
                    | apply liu_cert_pow | assumption | apply Lean.Grind.OrderedRing.ofNat_nonneg
    grind only
  all_goals
    first
    | exact (show 0 < 666*y^4 + 6*x*y^3 from by
        have hpos := Lean.Grind.OrderedRing.mul_pos (show (0:R) < 666 by grind only) (liu_positive_power hy 4)
        have hpos' := Lean.Grind.OrderedRing.mul_pos
          (Lean.Grind.OrderedRing.mul_pos (show (0:R) < 6 by grind only) hx) (liu_positive_power hy 3)
        grind only)
    | repeat' first
        | apply liu_cert_add
        | apply Lean.Grind.OrderedRing.mul_nonneg
        | apply Lean.Grind.OrderedRing.sq_nonneg
        | apply liu_cert_pow
        | assumption
        | apply Lean.Grind.OrderedRing.ofNat_nonneg

theorem liu_half {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R] (a : R) :
    ∃ x : R, 2*x = a := by
  have h : (2 : R) ≠ 0 := by grind only
  have hi := Lean.Grind.Field.mul_inv_cancel h
  exact ⟨(2 : R)⁻¹ * a, by rw [← Lean.Grind.Semiring.mul_assoc, hi, Lean.Grind.Semiring.one_mul]⟩

theorem liu_coordinates {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R] (a b c : R)
    (hA : a < b+c) (hB : b < c+a) (hC : c < a+b) :
    ∃ x y z : R, 0 < x ∧ 0 < y ∧ 0 < z ∧ a = y+z ∧ b = x+z ∧ c = x+y := by
  obtain ⟨x,hx⟩ := liu_half (b+c-a)
  obtain ⟨y,hy⟩ := liu_half (c+a-b)
  obtain ⟨z,hz⟩ := liu_half (a+b-c)
  exact ⟨x,y,z, by grind only, by grind only, by grind only, by grind only, by grind only, by grind only⟩

theorem liu_unsquare {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R] (t r : R) (hr : 0 ≤ r)
    (hh : 4*t^2 ≤ 9*r^2) : 2*t ≤ 3*r := by
  apply Classical.byContradiction
  intro hn
  have ha : 0 < 2*t - 3*r := by grind only
  have hb : 0 < 2*t + 3*r := by grind only
  have h := Lean.Grind.OrderedRing.mul_pos ha hb
  rw [show (2*t - 3*r) * (2*t + 3*r) = 4*t^2-9*r^2 by grind only] at h
  grind only

theorem liu_ordered {R : Type} [Lean.Grind.Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
    (a b c m u v r : R)
    (hA : a < b+c) (hB : b < c+a) (hC : c < a+b)
    (hm : 4*m^2 = 2*b^2 + 2*c^2 - a^2)
    (hu : (a+c)^2*u^2 = a*c*((a+c)^2-b^2))
    (hv : (a+b)^2*v^2 = a*b*((a+b)^2-c^2))
    (hr : 0 ≤ r) (hs : r^2 = b*c + c*a + a*b) (hcb : c ≤ b) :
    2*(m+u+v) ≤ 3*r ∧ (2*(m+u+v) = 3*r → a = b ∧ b = c) := by
  obtain ⟨x,y,z,hx,hy,hz,ea,eb,ec⟩ := liu_coordinates a b c hA hB hC
  subst a
  subst b
  subst c
  have hyz : y ≤ z := by grind only
  have hp := liu_poly x y z hx hy hz hyz
  have hw := liu_weighted x y z m u v hx hy hz
    (by rw [hm]; grind only)
    (by rw [show x+2*y+z = (y+z)+(x+y) by grind only, hu]; grind only)
    (by rw [show x+y+2*z = (y+z)+(x+z) by grind only, hv]; grind only) hp
  have ht : r^2 = ((y+z)*(x+z)+(x+z)*(x+y)+(x+y)*(y+z)) := by rw [hs]; grind only
  constructor
  · apply liu_unsquare _ _ hr
    rw [ht]
    exact hw.1
  · intro he
    have he2 := congrArg (fun t : R => t^2) he
    have hzero := hw.2 (by rw [← ht]; grind only)
    obtain ⟨hd,hq⟩ := liu_poly_zero x y z hx hy hyz hzero
    grind only

theorem liu_conjecture : ∀ (R : Type) [Lean.Grind.Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [Lean.Grind.OrderedRing R]
  (a b c m u v r : R), 0 < a → 0 < b → 0 < c → a < b+c → b < c+a → c < a+b →
  4*m^2 = 2*b^2 + 2*c^2 - a^2 →
  (a+c)^2*u^2 = a*c*((a+c)^2-b^2) →
  (a+b)^2*v^2 = a*b*((a+b)^2-c^2) →
  0 ≤ r → r^2 = b*c + c*a + a*b → 2*(m+u+v) ≤ 3*r ∧ (2*(m+u+v) = 3*r → a = b ∧ b = c) := by
  intro R fld le lt law lin ord a b c m u v r ha hb hc hA hB hC hm hu hv hr hs
  rcases (Std.le_total (a := c) (b := b)) with hcb | hbc
  exact @liu_ordered R fld le lt law lin ord a b c m u v r hA hB hC hm hu hv hr hs hcb
  have hA' : a < c+b := by rw [Lean.Grind.AddCommMonoid.add_comm]; exact hA
  have hC' : c < b+a := by rw [Lean.Grind.AddCommMonoid.add_comm]; exact hC
  have hB' : b < a+c := by rw [Lean.Grind.AddCommMonoid.add_comm]; exact hB
  have hs' : r^2 = c*b + b*a + a*c := by rw [hs]; grind only
  have hm' : 4*m^2 = 2*c^2 + 2*b^2 - a^2 := by rw [hm]; grind only
  rw [show m+u+v = m+v+u by grind only]
  have h := liu_ordered a c b m v u r hA' hC' hB' hm' hv hu hr hs' hbc
  exact ⟨h.1, fun he => ⟨(h.2 he).1.trans (h.2 he).2, (h.2 he).2.symm⟩⟩

#print axioms liu_conjecture
