import ABC
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Passage from the integer certificate to the real ABC matrix. -/

namespace ABC
open scoped BigOperators

noncomputable def abcEntry (g : Nat → List Nat) (x y : Nat) : ℝ :=
  Real.sqrt (((deg g x + deg g y - 2 : Nat) : ℝ) / ((deg g x : ℝ) * (deg g y : ℝ)))

def Rayleigh (V : List Nat) (g : Nat → List Nat) : Prop :=
  ∀ z : Nat → ℝ, (∑ x ∈ V.toFinset, ∑ y ∈ (g x).toFinset, abcEntry g x y * z x * z y)
    ≤ Real.sqrt 2 * ∑ x ∈ V.toFinset, (z x)^2

noncomputable def charge (g : Nat → List Nat) (z : Nat → ℝ) (x y : Nat) : ℝ :=
  (priceRate g x y : ℝ) * (z x)^2 / (deg g x : ℝ)

theorem radical_floor (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g)
    (w : Nat → Nat) (x y : Nat) (hy : y ∈ g x) :
    (abcTerm g w x y : ℝ) ≤ Real.sqrt 2 * (abcEntry g x y *
      Real.sqrt ((deg g x : ℝ) * w x) * Real.sqrt ((deg g y : ℝ) * w y)) := by
  have dx : (0 : ℝ) < deg g x := by
    exact_mod_cast (show 0 < deg g x from load_pos V g ok y x (ok.2.2 x y hy).2.1)
  have dy : (0 : ℝ) < deg g y := by
    exact_mod_cast (show 0 < deg g y from load_pos V g ok x y hy)
  have floorBound : abcTerm g w x y * abcTerm g w x y ≤
      2 * (deg g x + deg g y - 2) * w x * w y := Nat.sqrt_le _
  have castBound : ((abcTerm g w x y * abcTerm g w x y : Nat) : ℝ) ≤
      ((2 * (deg g x + deg g y - 2) * w x * w y : Nat) : ℝ) :=
    Nat.cast_le.mpr floorBound
  unfold abcEntry
  apply le_of_sq_le_sq _ (by positivity)
  calc
    (abcTerm g w x y : ℝ)^2 ≤
        ((2 * (deg g x + deg g y - 2) * w x * w y : Nat) : ℝ) := by
      rw [sq, ← Nat.cast_mul]
      exact castBound
    _ = _ := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, mul_pow]
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp

private theorem price_cross_real (r a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : r^2 ≤ a*b) : 2*r ≤ a+b := by
  apply le_of_sq_le_sq _ (add_nonneg ha hb)
  nlinarith [sq_nonneg (a-b)]

theorem charge_pair (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g)
    (hs : SmallShape g) (z : Nat → ℝ) (x y : Nat) (hy : y ∈ g x) :
    2 * (Real.sqrt 2 * (abcEntry g x y * z x * z y)) ≤
      charge g z x y + charge g z y x := by
  let k := deg g x + deg g y - 2
  have hp : (2 : ℝ) * k ≤ (priceRate g x y : ℝ) * priceRate g y x := by
    exact_mod_cast price_product V g ok hs x y hy
  have hsquare : (abcEntry g x y)^2 = (k : ℝ) / ((deg g x : ℝ) * deg g y) := by
    unfold abcEntry
    exact Real.sq_sqrt (by positivity)
  apply price_cross_real _ _ _ (by unfold charge; positivity) (by unfold charge; positivity)
  calc
    _ = (2 * (k : ℝ) * (z x)^2 * (z y)^2) / ((deg g x : ℝ) * deg g y) := by
      simp only [mul_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by positivity), hsquare]
      ring
    _ ≤ ((priceRate g x y : ℝ) * priceRate g y x * (z x)^2 * (z y)^2) /
          ((deg g x : ℝ) * deg g y) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (sq_nonneg _))
          (sq_nonneg _)) (by positivity)
    _ = _ := by
      unfold charge
      rw [div_mul_div_comm]
      ring

theorem sum_reverse_real (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g)
    (p : Nat → Nat → ℝ) :
    (∑ x ∈ V.toFinset, ∑ y ∈ (g x).toFinset, p y x) =
      ∑ x ∈ V.toFinset, ∑ y ∈ (g x).toFinset, p x y := by
  have pad (f : Nat → Nat → ℝ) :
      (∑ x ∈ V.toFinset, ∑ y ∈ (g x).toFinset, f x y) =
        ∑ x ∈ V.toFinset, ∑ y ∈ V.toFinset, if y ∈ g x then f x y else 0 := by
    refine Finset.sum_congr rfl ?_
    intro x _
    have neighbors : V.toFinset.filter (fun y => y ∈ g x) = (g x).toFinset := by
      apply Finset.ext
      intro y
      simp only [Finset.mem_filter, List.mem_toFinset]
      exact ⟨fun h => h.2, fun h => ⟨(ok.2.2 x y h).1, h⟩⟩
    rw [← Finset.sum_filter, neighbors]
  refine (pad (fun x y => p y x)).trans (Eq.trans ?_ (pad p).symm)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro x _
  refine Finset.sum_congr rfl ?_
  intro y _
  have adj : x ∈ g y ↔ y ∈ g x :=
    ⟨fun h => (ok.2.2 y x h).2.1, fun h => (ok.2.2 x y h).2.1⟩
  simp only [adj]

theorem cast_total (l : List Nat) (hl : l.Nodup) (f : Nat → Nat) :
    (tot l f : ℝ) = ∑ i ∈ l.toFinset, (f i : ℝ) := by
  induction l with
  | nil => simp [tot]
  | cons a l ih =>
    obtain ⟨ha,h⟩ := List.nodup_cons.mp hl
    have he : tot (a::l) f = f a + tot l f := by simp [tot]
    rw [he, Nat.cast_add, ih h, List.toFinset_cons, Finset.sum_insert (by simpa using ha)]

theorem rayleigh_lower (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g)
    (hr : Rayleigh V g) : AtMostRootTwo V g := by
  intro w
  let z (x : Nat) : ℝ := Real.sqrt ((deg g x : ℝ) * w x)
  have hz (x : Nat) : (z x)^2 = (deg g x : ℝ) * w x := Real.sq_sqrt (by positivity)
  apply (Nat.cast_le (α := ℝ)).mp
  rw [cast_total V ok.1, cast_total V ok.1]
  calc
    _ ≤ Real.sqrt 2 * (∑ x ∈ V.toFinset, ∑ y ∈ (g x).toFinset, abcEntry g x y * z x * z y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum ?_
      intro x _
      unfold abcRow
      rw [cast_total _ (ok.2.1 x), Finset.mul_sum]
      exact Finset.sum_le_sum fun y hy => radical_floor V g ok w x y (List.mem_toFinset.mp hy)
    _ ≤ Real.sqrt 2 * (Real.sqrt 2 * ∑ x ∈ V.toFinset, (z x)^2) :=
      mul_le_mul_of_nonneg_left (hr z) (by positivity)
    _ = _ := by
      rw [← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro x _
      rw [hz]
      simp only [budget, Nat.cast_mul, Nat.cast_ofNat]
      ring

theorem charge_budget (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g)
    (hs : SmallShape g) (z : Nat → ℝ) (x : Nat) :
    (∑ y ∈ (g x).toFinset, charge g z x y) ≤ 2 * (z x)^2 := by
  have h : tot (g x) (priceRate g x) ≤ 2 * deg g x := by
    simpa [budget] using price_budget V g ok hs (fun _ => 1) x
  have hc := (Nat.cast_le (α := ℝ)).mpr h
  rw [cast_total _ (ok.2.1 x), Nat.cast_mul, Nat.cast_ofNat] at hc
  unfold charge
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← div_eq_mul_inv]
  by_cases hd : deg g x = 0
  · rw [hd, Nat.cast_zero, div_zero]
    positivity
  · have hp : (0 : ℝ) < deg g x := by exact_mod_cast Nat.pos_of_ne_zero hd
    apply (div_le_iff₀ hp).mpr
    exact (mul_le_mul_of_nonneg_right hc (sq_nonneg (z x))).trans_eq (by ring)

theorem rayleigh_upper (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g)
    (hs : SmallShape g) : Rayleigh V g := by
  intro z
  have counted :
      2 * (Real.sqrt 2 * (∑ x ∈ V.toFinset, ∑ y ∈ (g x).toFinset,
        abcEntry g x y * z x * z y)) ≤
        (∑ x ∈ V.toFinset, ∑ y ∈ (g x).toFinset, charge g z x y) +
        (∑ x ∈ V.toFinset, ∑ y ∈ (g x).toFinset, charge g z y x) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y hy => ?_))
    exact charge_pair V g ok hs z x y (List.mem_toFinset.mp hy)
  rw [sum_reverse_real V g ok (charge g z)] at counted
  have paid : (∑ x ∈ V.toFinset, ∑ y ∈ (g x).toFinset, charge g z x y) ≤
      2 * ∑ x ∈ V.toFinset, (z x)^2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => charge_budget V g ok hs z x
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < Real.sqrt 2)
  rw [← mul_assoc (Real.sqrt 2) (Real.sqrt 2), Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [counted, paid]

/-- The ABC matrix has Rayleigh quotient at most √2 exactly on graphs
    whose branching vertices have degree three and only short arms. -/
theorem abc_classification (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g) :
    Rayleigh V g ↔ SmallShape g :=
  ⟨fun h => threshold_rigidity V g ok (rayleigh_lower V g ok h), rayleigh_upper V g ok⟩

noncomputable def energy (V : List Nat) (z : Nat → ℝ) : ℝ :=
  ∑ x ∈ V.toFinset, (z x)^2

noncomputable def abcForm (V : List Nat) (g : Nat → List Nat) (z : Nat → ℝ) : ℝ :=
  ∑ x ∈ V.toFinset, ∑ y ∈ (g x).toFinset, abcEntry g x y * z x * z y

/-- Spectral radius in the absolute Rayleigh quotient formulation for a real
    symmetric matrix. The zero vector contributes zero by Lean's division convention. -/
noncomputable def abcRadius (V : List Nat) (g : Nat → List Nat) : ℝ :=
  ⨆ z : Nat → ℝ, |abcForm V g z| / energy V z

theorem abs_form_le (V : List Nat) (g : Nat → List Nat) (z : Nat → ℝ) :
    |abcForm V g z| ≤ abcForm V g (fun x => |z x|) := by
  unfold abcForm
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum (fun x _ => ?_)
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  refine Finset.sum_le_sum (fun y _ => ?_)
  have ha : 0 ≤ abcEntry g x y := Real.sqrt_nonneg _
  rw [abs_mul, abs_mul, abs_of_nonneg ha]

theorem form_uniform (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g)
    (z : Nat → ℝ) :
    |abcForm V g z| ≤ (∑ x ∈ V.toFinset, ∑ y ∈ (g x).toFinset, abcEntry g x y) * energy V z := by
  apply le_trans (abs_form_le V g z)
  unfold abcForm
  simp only [Finset.sum_mul]
  refine Finset.sum_le_sum (fun x hx => Finset.sum_le_sum (fun y hy => ?_))
  have hy' : y ∈ V.toFinset := List.mem_toFinset.mpr (ok.2.2 x y (List.mem_toFinset.mp hy)).1
  have part (i : Nat) (hi : i ∈ V.toFinset) : (z i)^2 ≤ energy V z :=
    Finset.single_le_sum (f := fun j => (z j)^2) (fun j _ => sq_nonneg _) hi
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  have h := sq_nonneg (|z x| - |z y|)
  nlinarith only [part x hx, part y hy', h, sq_abs (z x), sq_abs (z y)]

theorem quotient_bounded (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g) :
    BddAbove (Set.range (fun z : Nat → ℝ => |abcForm V g z| / energy V z)) := by
  have nonneg (z : Nat → ℝ) : 0 ≤ energy V z :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have bounded : BddAbove (Set.range (fun z : Nat → ℝ => |abcForm V g z| / energy V z)) := by
    refine ⟨∑ x ∈ V.toFinset, ∑ y ∈ (g x).toFinset, abcEntry g x y, ?_⟩
    rintro _ ⟨z,rfl⟩
    change |abcForm V g z| / energy V z ≤ _
    rcases (nonneg z).eq_or_lt with hz | hz
    · rw [← hz, div_zero]
      exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => Real.sqrt_nonneg _
    · exact (div_le_iff₀ hz).mpr (form_uniform V g ok z)
  exact bounded

theorem radius_test (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g) :
    abcRadius V g ≤ Real.sqrt 2 ↔ Rayleigh V g := by
  have nonneg (z : Nat → ℝ) : 0 ≤ energy V z :=
    Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have bounded := quotient_bounded V g ok
  constructor
  · intro hr z
    change abcForm V g z ≤ Real.sqrt 2 * energy V z
    apply le_trans (le_abs_self _)
    rcases (nonneg z).eq_or_lt with hz | hz
    · have t := form_uniform V g ok z
      rw [← hz, mul_zero] at t ⊢
      exact t
    · exact (div_le_iff₀ hz).mp ((le_ciSup bounded z).trans hr)
  · intro hr
    apply ciSup_le
    intro z
    rcases (nonneg z).eq_or_lt with hz | hz
    · rw [← hz, div_zero]
      exact Real.sqrt_nonneg _
    · apply (div_le_iff₀ hz).mpr
      apply le_trans (abs_form_le V g z)
      simpa only [abcForm, energy, sq_abs] using hr (fun x => |z x|)

theorem abc_spectral_radius_classification (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g) :
    abcRadius V g ≤ Real.sqrt 2 ↔ SmallShape g :=
  (radius_test V g ok).trans (abc_classification V g ok)

end ABC
