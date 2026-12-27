module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Liu

public section

noncomputable def liuMedian (a b c : ℝ) : ℝ :=
  Real.sqrt (2*b^2 + 2*c^2 - a^2) / 2

noncomputable def liuBisector (a b c : ℝ) : ℝ :=
  Real.sqrt (b*c*((b+c)^2-a^2)) / (b+c)

theorem liu_real_median_sq (a b c : ℝ) (ha : 0 < a) (ht : a < b+c) :
    4*(liuMedian a b c)^2 = 2*b^2 + 2*c^2 - a^2 := by
  have hs : 0 ≤ 2*b^2 + 2*c^2 - a^2 := by
    apply sub_nonneg.mpr
    calc
      a^2 ≤ (b+c)^2 := pow_le_pow_left₀ ha.le ht.le 2
      _ ≤ 2*b^2 + 2*c^2 := by
        apply sub_nonneg.mp
        rw [show 2*b^2 + 2*c^2 - (b+c)^2 = (b-c)^2 by grind only]
        exact sq_nonneg _
  unfold liuMedian
  rw [div_pow, Real.sq_sqrt hs, show (4:ℝ) = 2^2 by grind only,
    mul_div_cancel₀ _ (pow_ne_zero 2 two_ne_zero)]

theorem liu_real_bisector_sq (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : a < b+c) : (b+c)^2*(liuBisector a b c)^2 = b*c*((b+c)^2-a^2) := by
  have hs := mul_nonneg (mul_nonneg hb.le hc.le)
    (sub_nonneg.mpr (pow_le_pow_left₀ ha.le ht.le 2))
  unfold liuBisector
  rw [div_pow, Real.sq_sqrt hs, mul_div_cancel₀ _ (pow_ne_zero 2 (add_pos hb hc).ne')]


/-- On equal sides, each of the three segments is half the common radical. -/
theorem liu_equilateral (a : ℝ) (ha : 0 < a) :
    liuMedian a a a + liuBisector a a a + liuBisector a a a =
      3 / 2 * Real.sqrt (a*a+a*a+a*a) := by
  have ht : a < a+a := by linarith
  have hs := Real.sq_sqrt (show 0 ≤ a*a+a*a+a*a by positivity)
  have hm : liuMedian a a a = Real.sqrt (a*a+a*a+a*a) / 2 := by
    apply (sq_eq_sq₀ (by unfold liuMedian; positivity) (by positivity)).mp
    linarith only [liu_real_median_sq a a a ha ht, hs]
  have hw : liuBisector a a a = Real.sqrt (a*a+a*a+a*a) / 2 := by
    apply (sq_eq_sq₀ (by unfold liuBisector; positivity) (by positivity)).mp
    apply mul_left_cancel₀ (show (a+a)^2 ≠ 0 by positivity)
    rw [div_pow, hs]
    linarith only [liu_real_bisector_sq a a a ha ha ha ht]
  rw [hm, hw]
  ring

/- The radius bound for (74). If z is the smallest tangent length,
   the differences x-z and y-z are nonnegative. -/
private def radiusGap (x y z : ℝ) :=
  ((y+z)*(x+z)*(x+y)+4*x*y*z)^2 -
    4*(x+y+z)*x*y*z*((x+z)*(x+y)+(x+y)*(y+z)+(y+z)*(x+z))

private theorem gap_min (x y z : ℝ) (hz : 0 < z) (hx : z ≤ x) (hy : z ≤ y) :
    0 ≤ radiusGap x y z := by
  let u := x-z
  let v := y-z
  have hu : 0 ≤ u := sub_nonneg.mpr hx
  have hv : 0 ≤ v := sub_nonneg.mpr hy
  rw [show radiusGap x y z =
      (u*v)^2 * ((u+v+4*z)^2 + 8*z^2) +
      8*u*v*(u+v)*z^3 + 4*z^4*((u-v)^2 + u*v) by
        unfold radiusGap u v
        ring]
  positivity

private theorem gap_nonneg (x y z : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 ≤ radiusGap x y z := by
  rcases le_total x y with h | h
  · rcases le_total x z with k | k
    · rw [show radiusGap x y z = radiusGap y z x by unfold radiusGap; ring]
      exact gap_min y z x hx h k
    · exact gap_min x y z hz k (k.trans h)
  · rcases le_total y z with k | k
    · rw [show radiusGap x y z = radiusGap x z y by unfold radiusGap; ring]
      exact gap_min x z y hy h k
    · exact gap_min x y z hz (k.trans h) k

/-- Area by Heron's formula, with semiperimeter (a+b+c)/2. -/
noncomputable def liuArea (a b c : ℝ) : ℝ :=
  let s := (a+b+c)/2
  Real.sqrt (s*(s-a)*(s-b)*(s-c))

noncomputable def liuCircumradius (a b c : ℝ) : ℝ :=
  a*b*c/(4*liuArea a b c)

noncomputable def liuInradius (a b c : ℝ) : ℝ :=
  liuArea a b c / ((a+b+c)/2)

private theorem radius_bound (a b c : ℝ)
    (hta : a < b+c) (htb : b < c+a) (htc : c < a+b) :
    Real.sqrt (b*c+c*a+a*b) ≤ 2*(liuCircumradius a b c + liuInradius a b c) := by
  obtain ⟨x,y,z,hx,hy,hz,rfl,rfl,rfl⟩ := liu_coordinates a b c hta htb htc
  let S := x+y+z
  let K := liuArea (y+z) (x+z) (x+y)
  have hs : (y+z+(x+z)+(x+y))/2 = S := by unfold S; ring
  have ht : 0 < S := by unfold S; positivity
  have ha : K = Real.sqrt (S*x*y*z) := by
    simp only [K, liuArea, hs, show S-(y+z) = x by unfold S; ring,
      show S-(x+z) = y by unfold S; ring,
      show S-(x+y) = z by unfold S; ring]
  have hk : 0 < K := by rw [ha]; positivity
  have hk2 : K^2 = S*x*y*z := by rw [ha, Real.sq_sqrt (by positivity)]
  unfold liuCircumradius liuInradius
  rw [hs]
  change _ ≤ 2 * ((y+z)*(x+z)*(x+y)/(4*K) + K/S)
  have hid : 2 * ((y+z)*(x+z)*(x+y)/(4*K) + K/S) =
      ((y+z)*(x+z)*(x+y)+4*x*y*z)/(2*K) := by
    field_simp
    linarith only [hk2]
  rw [hid, le_div_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, hk2]
  have hp := gap_nonneg x y z hx hy hz
  unfold radiusGap at hp
  unfold S
  linarith only [hp]

section
variable (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
  (hta : a < b+c) (htb : b < c+a) (htc : c < a+b)
include ha hb hc hta htb htc

/-- Liu (71), including both directions of the equality characterization. -/
theorem liu_conjecture_real :
    liuMedian a b c + liuBisector b a c + liuBisector c a b ≤
      3 / 2 * Real.sqrt (b*c + c*a + a*b) ∧
    (liuMedian a b c + liuBisector b a c + liuBisector c a b =
      3 / 2 * Real.sqrt (b*c + c*a + a*b) ↔ a = b ∧ b = c) := by
  have h := liu_conjecture ℝ a b c _ _ _ _ ha hb hc hta htb htc
    (liu_real_median_sq a b c ha hta)
    (liu_real_bisector_sq b a c hb ha hc (by rw [add_comm]; exact htb))
    (liu_real_bisector_sq c a b hc ha hb htc)
    (Real.sqrt_nonneg _) (Real.sq_sqrt (show 0 ≤ b*c+c*a+a*b by positivity))
  refine ⟨by linarith only [h.1], ?_, ?_⟩
  · intro he
    exact h.2 (by linarith only [he])
  · intro he
    rw [← he.2, ← he.1]
    exact liu_equilateral _ ha

/-- Liu (72), using the subtriangle circumradius bound (6). -/
theorem liu_72 (Ra Rb Rc : ℝ) (h6 : Real.sqrt (b*c+c*a+a*b) ≤ Ra+Rb+Rc) :
    2/3 * (liuMedian a b c + liuBisector b a c + liuBisector c a b) ≤ Ra+Rb+Rc := by
  linarith only [h6, (liu_conjecture_real a b c ha hb hc hta htb htc).1]

/-- Liu (73), directly in the three side lengths. -/
theorem liu_73 :
    liuMedian a b c + liuBisector b a c + liuBisector c a b ≤
      Real.sqrt 3 * ((a+b+c)/2) := by
  apply (liu_conjecture_real a b c ha hb hc hta htb htc).1.trans
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  linarith only [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]

/-- Liu (74) with both radii defined directly by the side lengths. -/
theorem liu_74 :
    liuMedian a b c + liuBisector b a c + liuBisector c a b ≤
      3*(liuCircumradius a b c + liuInradius a b c) := by
  linarith only [(liu_conjecture_real a b c ha hb hc hta htb htc).1,
    radius_bound a b c hta htb htc]

/-- Liu (75), using the upper half of Liu's double inequality (10). -/
theorem liu_75 (ra rb rc : ℝ)
    (h10 : 3*Real.sqrt (b*c+c*a+a*b) ≤
      liuBisector a b c + liuBisector b a c + liuBisector c a b + ra+rb+rc) :
    2*liuMedian a b c + liuBisector b a c + liuBisector c a b ≤
      liuBisector a b c + ra+rb+rc := by
  linarith only [h10, (liu_conjecture_real a b c ha hb hc hta htb htc).1]

end

#print axioms liu_conjecture_real
#print axioms liu_72
#print axioms liu_73
#print axioms liu_74
#print axioms liu_75
