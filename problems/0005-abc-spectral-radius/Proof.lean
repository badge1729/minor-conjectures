import Rayleigh

/-!
# The three regimes of the ABC spectral radius

For connected graphs the names below use intrinsic degree descriptions.
Connectedness is expressed by closure under taking neighbors. No choice of a
vertex ordering along a path, cycle or arm is needed.
-/

namespace ABC

def Connected (V : List Nat) (g : Nat → List Nat) : Prop :=
  (∃ x, x ∈ V) ∧
  ∀ P : Nat → Prop, (∃ x ∈ V, P x) →
    (∀ x ∈ V, P x → ∀ y ∈ g x, P y) → ∀ x ∈ V, P x

def IsPath (V : List Nat) (g : Nat → List Nat) : Prop :=
  (∀ x ∈ V, deg g x ≤ 2) ∧ ∃ x ∈ V, deg g x < 2

def IsCycle (V : List Nat) (g : Nat → List Nat) : Prop :=
  ∀ x ∈ V, deg g x = 2

/-- A centre with three neighbors. Each is a leaf or leads to a leaf,
and the centre, neighbors and terminal leaves exhaust the vertex set. -/
def IsShortClaw (V : List Nat) (g : Nat → List Nat) : Prop :=
  ∃ c ∈ V, deg g c = 3 ∧ (∀ u ∈ g c, ShortArm g c u) ∧
    ∀ v ∈ V, v = c ∨ v ∈ g c ∨ (deg g v = 1 ∧ ∃ u ∈ g c, v ∈ g u)

variable {V : List Nat} {g : Nat → List Nat}

private theorem sole_neighbor {g : Nat → List Nat} {x a b : Nat}
    (hx : deg g x = 1) (ha : a ∈ g x) (hb : b ∈ g x) : a = b := by
  have len : (g x).length = 1 := hx
  obtain ⟨t,ht⟩ := List.length_eq_one_iff.mp len
  rw [ht] at ha hb
  exact (List.mem_singleton.mp ha).trans (List.mem_singleton.mp hb).symm

theorem claw_iff (ok : GraphOK V g) (conn : Connected V g) :
    IsShortClaw V g ↔ SmallShape g ∧ ∃ x ∈ V, 3 ≤ deg g x := by
  constructor
  · rintro ⟨c,hc,dc,arms,cover⟩
    refine ⟨?_, c,hc,dc.ge⟩
    intro x dx
    have ne : g x ≠ [] := by intro e; simp [deg, e] at dx
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ ne
    have hx := (ok.2.2 y x (ok.2.2 x y hy).2.1).1
    rcases cover x hx with rfl|h|⟨h,_⟩
    · exact ⟨dc,arms⟩
    · rcases arms x h with h1|⟨h2,_⟩ <;> omega
    · omega
  · rintro ⟨hs,c,hc,dc⟩
    obtain ⟨three,arms⟩ := hs c dc
    refine ⟨c,hc,three,arms,?_⟩
    let P (v : Nat) := v = c ∨ v ∈ g c ∨ (deg g v = 1 ∧ ∃ u ∈ g c, v ∈ g u)
    apply conn.2 P ⟨c,hc,Or.inl rfl⟩
    rintro x _ (rfl|h|⟨d,u,hu,hx⟩) y hy
    · exact Or.inr (Or.inl hy)
    · rcases arms x h with leaf|⟨_,last⟩
      · exact Or.inl (sole_neighbor leaf hy (ok.2.2 c x h).2.1)
      · by_cases eq : y = c
        · exact Or.inl eq
        · exact Or.inr (Or.inr ⟨last y hy eq,x,h,hy⟩)
    · have eq := sole_neighbor d hy (ok.2.2 u x hx).2.1
      exact Or.inr (Or.inl (eq.symm ▸ hu))

/-! ## Lower bounds at the boundary -/

/-- Any nonzero test with sufficient total integer contribution gives √2 as
a lower bound. The floor in the certificate only weakens this estimate. -/
private theorem witness_lower (ok : GraphOK V g) (w : Nat → Nat)
    (nz : ∃ x ∈ V, 0 < deg g x ∧ 0 < w x)
    (rows : ∀ x ∈ V, budget g w x ≤ abcRow g w x) :
    Real.sqrt 2 ≤ abcRadius V g := by
  let z (x : Nat) : ℝ := Real.sqrt ((deg g x : ℝ) * w x)
  have hz (x : Nat) : (z x)^2 = (deg g x : ℝ) * w x := Real.sq_sqrt (by positivity)
  have pos : 0 < energy V z := by
    obtain ⟨x,hx,hd,hw⟩ := nz
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun i => (z i)^2)
      (fun i _ => sq_nonneg _) (List.mem_toFinset.mpr hx))
    rw [hz]
    positivity
  have lb : 2 * energy V z ≤ Real.sqrt 2 * abcForm V g z := by
    unfold energy abcForm
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [hz, Finset.mul_sum]
    calc
      _ = (budget g w x : ℝ) := by simp [budget, mul_assoc]
      _ ≤ (abcRow g w x : ℝ) := Nat.cast_le.mpr (rows x (List.mem_toFinset.mp hx))
      _ ≤ _ := by
        unfold abcRow
        rw [cast_total _ (ok.2.1 x)]
        exact Finset.sum_le_sum fun y hy => radical_floor V g ok w x y (List.mem_toFinset.mp hy)
  apply le_trans _ (le_ciSup (quotient_bounded V g ok) z)
  apply (le_div_iff₀ pos).mpr
  apply le_trans _ (le_abs_self _)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.sqrt 2)
  rw [← mul_assoc, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact lb

theorem branch_lower (ok : GraphOK V g) (branch : ∃ x ∈ V, 3 ≤ deg g x) :
    Real.sqrt 2 ≤ abcRadius V g := by
  obtain ⟨x,hx,h⟩ := branch
  exact witness_lower ok (weight g) ⟨x,hx,by omega,by simp [weight,h]⟩
    (fun i _ => row_lower V g ok i)

theorem cycle_lower (ok : GraphOK V g) (ne : ∃ x, x ∈ V) (hc : IsCycle V g) :
    Real.sqrt 2 ≤ abcRadius V g := by
  obtain ⟨x,hx⟩ := ne
  apply witness_lower ok (fun _ => 1) ⟨x,hx,by rw [hc x hx]; decide,by decide⟩
  intro i hi
  have h := load_const (g i) (abcTerm g (fun _ => 1) i) 2 (by
    intro j hj
    unfold abcTerm
    rw [hc i hi, hc j (ok.2.2 i j hj).1]
    change 2 ≤ Nat.sqrt 4
    exact sqrt_floor 4 2 (by decide))
  change deg g i * 2 ≤ abcRow g (fun _ => 1) i at h
  simpa [budget, Nat.mul_comm] using h

/-! ## Quantitative strictness when there is an endpoint -/

private noncomputable def deficit (V : List Nat) (g : Nat → List Nat) (z : Nat → ℝ) :=
  4 * energy V z - 2 * Real.sqrt 2 * abcForm V g z

private noncomputable def edgeLoss (g : Nat → List Nat) (z : Nat → ℝ) (x y : Nat) :=
  (z x)^2 + (z y)^2 - 2 * Real.sqrt 2 * (abcEntry g x y * z x * z y)

private noncomputable def localLoss (g : Nat → List Nat) (z : Nat → ℝ) (x : Nat) :=
  (4 - 2 * (deg g x : ℝ)) * (z x)^2 + ∑ y ∈ (g x).toFinset, edgeLoss g z x y

private theorem deficit_sum (ok : GraphOK V g) (z : Nat → ℝ) :
    deficit V g z = ∑ x ∈ V.toFinset, localLoss g z x := by
  have flip := sum_reverse_real V g ok (fun i _ => (z i)^2)
  have count (x : Nat) : (∑ _y ∈ (g x).toFinset, (z x)^2) = (deg g x : ℝ) * (z x)^2 := by
    simp [Finset.sum_const, List.toFinset_card_of_nodup (ok.2.1 x), deg]
  unfold localLoss edgeLoss
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [flip]
  unfold deficit energy abcForm
  simp only [count, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem edge_bound (ok : GraphOK V g) (path : IsPath V g) (z : Nat → ℝ)
    (hz : ∀ i, 0 ≤ z i) (x : Nat) (hx : x ∈ V) (y : Nat) (hy : y ∈ g x) :
    (z x - z y)^2 ≤ edgeLoss g z x y := by
  have dx := path.1 x hx
  have dy := path.1 y (ok.2.2 x y hy).1
  have px := load_pos V g ok y x (ok.2.2 x y hy).2.1
  have py := load_pos V g ok x y hy
  have hw : Real.sqrt 2 * abcEntry g x y ≤ 1 := by
    apply le_of_sq_le_sq _ (by norm_num : (0 : ℝ) ≤ 1)
    unfold abcEntry
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt (by positivity)]
    rcases (show deg g x = 1 ∨ deg g x = 2 by omega) with a|a <;>
      rcases (show deg g y = 1 ∨ deg g y = 2 by omega) with b|b <;> norm_num [a,b]
  have bound := mul_le_mul_of_nonneg_right hw (mul_nonneg (hz x) (hz y))
  unfold edgeLoss
  linarith only [bound]

private theorem loss_bounds (ok : GraphOK V g) (path : IsPath V g) (z : Nat → ℝ)
    (hz : ∀ i, 0 ≤ z i) (x : Nat) (hx : x ∈ V) :
    0 ≤ deficit V g z ∧
    (deg g x < 2 → (z x)^2 ≤ deficit V g z) ∧
    ∀ y ∈ g x, (z x - z y)^2 ≤ deficit V g z := by
  have part (i : Nat) (hi : i ∈ V) : 0 ≤ (4 - 2 * (deg g i : ℝ)) * (z i)^2 := by
    have hd : (deg g i : ℝ) ≤ 2 := by exact_mod_cast path.1 i hi
    exact mul_nonneg (by linarith only [hd]) (sq_nonneg _)
  have edge (i : Nat) (hi : i ∈ V) (j : Nat) (hj : j ∈ (g i).toFinset) :
      0 ≤ edgeLoss g z i j :=
    (sq_nonneg _).trans (edge_bound ok path z hz i hi j (List.mem_toFinset.mp hj))
  have local_nn (i : Nat) (hi : i ∈ V.toFinset) : 0 ≤ localLoss g z i := by
    have h := List.mem_toFinset.mp hi
    exact add_nonneg (part i h) (Finset.sum_nonneg (edge i h))
  have le : localLoss g z x ≤ deficit V g z := by
    rw [deficit_sum ok]
    exact Finset.single_le_sum local_nn (List.mem_toFinset.mpr hx)
  refine ⟨(local_nn x (List.mem_toFinset.mpr hx)).trans le, ?_, ?_⟩
  · intro h
    have hd : (deg g x : ℝ) ≤ 1 := by exact_mod_cast (show deg g x ≤ 1 by omega)
    apply le_trans _ le
    apply le_add_of_le_of_nonneg _ (Finset.sum_nonneg (edge x hx))
    exact le_mul_of_one_le_left (sq_nonneg _) (by linarith only [hd])
  · intro y hy
    apply le_trans (edge_bound ok path z hz x hx y hy) (le_trans _ le)
    exact le_add_of_nonneg_of_le (part x hx)
      (Finset.single_le_sum (edge x hx) (List.mem_toFinset.mpr hy))

/-- Control at the endpoint propagates along every edge. A single constant
then works for all nonnegative vectors, even before taking a supremum. -/
private theorem uniform_gap (ok : GraphOK V g) (conn : Connected V g) (path : IsPath V g) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ z : Nat → ℝ, (∀ i, 0 ≤ z i) →
      energy V z ≤ C * deficit V g z := by
  let P (x : Nat) := ∃ c : ℝ, 0 ≤ c ∧ ∀ z : Nat → ℝ, (∀ i, 0 ≤ z i) →
    (z x)^2 ≤ c * deficit V g z
  obtain ⟨a,ha,hd⟩ := path.2
  have start : P a := by
    refine ⟨1,by norm_num,fun z hz => ?_⟩
    rw [one_mul]
    exact (loss_bounds ok path z hz a ha).2.1 hd
  have step : ∀ x ∈ V, P x → ∀ y ∈ g x, P y := by
    rintro x hx ⟨c,hc,control⟩ y hy
    refine ⟨2*c+2, by positivity, fun z hz => ?_⟩
    have diff := (loss_bounds ok path z hz x hx).2.2 y hy
    linarith only [sq_nonneg (2*z x - z y), control z hz, diff]
  have all := conn.2 P ⟨a,ha,start⟩ step
  have sum (s : Finset Nat) (sub : ∀ i ∈ s, i ∈ V) :
      ∃ c : ℝ, 1 ≤ c ∧ ∀ z : Nat → ℝ, (∀ i, 0 ≤ z i) →
        (∑ i ∈ s, (z i)^2) ≤ c * deficit V g z := by
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨1, le_rfl, fun z hz => ?_⟩
      rw [Finset.sum_empty, one_mul]
      exact (loss_bounds ok path z hz a ha).1
    | @insert i s hi ih =>
      obtain ⟨c,hc,h⟩ := all i (sub i (Finset.mem_insert_self ..))
      obtain ⟨d,hd',h'⟩ := ih (fun j hj => sub j (Finset.mem_insert_of_mem hj))
      refine ⟨c+d, by linarith, fun z hz => ?_⟩
      rw [Finset.sum_insert hi, add_mul]
      exact add_le_add (h z hz) (h' z hz)
  exact sum V.toFinset (fun _ hi => List.mem_toFinset.mp hi)

theorem path_strict (ok : GraphOK V g) (conn : Connected V g) (path : IsPath V g) :
    abcRadius V g < Real.sqrt 2 := by
  obtain ⟨C,hC,gap⟩ := uniform_gap ok conn path
  have cp : 0 < C := by linarith
  have sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have sp : 0 < Real.sqrt 2 := by positivity
  let b := (4*C-1) / (2*C*Real.sqrt 2)
  have bp : 0 ≤ b := div_nonneg (by linarith) (by positivity)
  have bl : b < Real.sqrt 2 := by
    apply (div_lt_iff₀ (by positivity : 0 < 2*C*Real.sqrt 2)).mpr
    rw [mul_comm (Real.sqrt 2), mul_assoc, sq]
    linarith
  apply lt_of_le_of_lt _ bl
  apply ciSup_le
  intro z
  have nonneg : 0 ≤ energy V z := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rcases nonneg.eq_or_lt with h|h
  · rw [← h, div_zero]
    exact bp
  apply (div_le_iff₀ h).mpr
  apply le_trans (abs_form_le V g z)
  have bound := gap (fun x => |z x|) (fun _ => abs_nonneg _)
  have en : energy V (fun x => |z x|) = energy V z := by simp only [energy, sq_abs]
  unfold deficit at bound
  rw [en] at bound
  unfold b
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity : 0 < 2*C*Real.sqrt 2)).mpr
  linarith only [bound]

/-! ## Classification -/

theorem shape_cases (ok : GraphOK V g) (conn : Connected V g) :
    SmallShape g ↔ IsPath V g ∨ IsCycle V g ∨ IsShortClaw V g := by
  rw [claw_iff ok conn]
  have inside (x : Nat) (h : 3 ≤ deg g x) : x ∈ V := by
    have ne : g x ≠ [] := by intro e; simp [deg, e] at h
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ ne
    exact (ok.2.2 y x (ok.2.2 x y hy).2.1).1
  constructor
  · intro hs
    by_cases b : ∃ x ∈ V, 3 ≤ deg g x
    · exact Or.inr (Or.inr ⟨hs,b⟩)
    have low : ∀ x ∈ V, deg g x ≤ 2 := by
      intro x hx
      exact Nat.le_of_not_gt (fun h => b ⟨x,hx,h⟩)
    by_cases leaf : ∃ x ∈ V, deg g x < 2
    · exact Or.inl ⟨low,leaf⟩
    exact Or.inr (Or.inl fun x hx =>
      le_antisymm (low x hx) (Nat.le_of_not_lt fun h => leaf ⟨x,hx,h⟩))
  · rintro (p|c|t) x h
    · have := p.1 x (inside x h)
      omega
    · have := c x (inside x h)
      omega
    · exact t.1 x h

/-- The complete trichotomy, expressed by degree tests on connected graphs.
The path predicate includes the connected one- and two-vertex cases. -/
theorem classification (V : List Nat) (g : Nat → List Nat)
    (ok : GraphOK V g) (conn : Connected V g) :
    (abcRadius V g < Real.sqrt 2 ↔ IsPath V g) ∧
    (abcRadius V g = Real.sqrt 2 ↔ IsCycle V g ∨ IsShortClaw V g) ∧
    (Real.sqrt 2 < abcRadius V g ↔ ¬ (IsPath V g ∨ IsCycle V g ∨ IsShortClaw V g)) := by
  have cutoff := (abc_spectral_radius_classification V g ok).trans (shape_cases ok conn)
  have eq : IsCycle V g ∨ IsShortClaw V g → abcRadius V g = Real.sqrt 2 := by
    intro h
    apply le_antisymm (cutoff.mpr (Or.inr h))
    rcases h with c|t
    · exact cycle_lower ok conn.1 c
    · exact branch_lower ok ((claw_iff ok conn).mp t).2
  refine ⟨⟨?_,path_strict ok conn⟩, ⟨?_,eq⟩, ?_⟩
  · intro h
    exact (cutoff.mp h.le).resolve_right (fun hc => h.ne (eq hc))
  · intro h
    exact (cutoff.mp h.le).resolve_left (fun p => (path_strict ok conn p).ne h)
  · exact lt_iff_not_ge.trans (not_congr cutoff)

end ABC

#print axioms ABC.integer_classification
#print axioms ABC.abc_spectral_radius_classification
#print axioms ABC.classification
