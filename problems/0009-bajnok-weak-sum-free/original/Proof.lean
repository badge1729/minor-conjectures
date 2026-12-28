import Init

/-!
Béla Bajnok's rank-two weak sum-free conjecture, as printed in
P. Francis, *The Maximum Size of Weak (k,l)-Sum-Free Sets* (2019), Conjecture 12.
A finite subset is presented by a list without repetitions, with cardinality
given by the length of that list. Addition on each coordinate of `Fin n`
is addition modulo `n`.

`Family.Large.strong` gives the density obstruction, `family` proves the
counterexamples for all allowed parameters, and `infinite_counterexamples`
uses powers of seven. The last section verifies the exact value at n = 7.
-/

namespace Bajnok

abbrev Group (n m : Nat) := Fin n × Fin m

def add {n m : Nat} (x y : Group n m) : Group n m :=
  (x.1 + y.1, x.2 + y.2)

/-- Ordinary (2,1)-sum-freeness. -/
def Strong {n m : Nat} (A : List (Group n m)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, add x y ∉ A

/-- Weak (2,1)-sum-freeness allows a repeated summand. -/
def Weak {n m : Nat} (A : List (Group n m)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → add x y ∉ A

/-- An attained upper bound on the size of a subset satisfying `P`. -/
def Maximum {α : Type} (P : List α → Prop) (k : Nat) : Prop :=
  (∃ A, A.Nodup ∧ P A ∧ A.length = k) ∧
  (∀ A, A.Nodup → P A → A.length ≤ k)

def Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

def HasPrimeTwoModThree (r : Nat) : Prop :=
  ∃ p, Prime p ∧ p ∣ r ∧ p % 3 = 2

/-- The proposed relation between the ordinary and weak maxima. -/
def Prediction (n m : Nat) : Prop :=
  ∃ u v : Nat, Maximum (@Strong n m) u ∧ Maximum (@Weak n m) v ∧
    ((HasPrimeTwoModThree (n * m) ∧ v = u) ∨
     (¬ HasPrimeTwoModThree (n * m) ∧ v = u + 1))

def Conjecture12 : Prop :=
  ∀ n m : Nat, 0 < n → n ≤ m → Prediction n m

/-- The order obstruction needs only that n > 1 and n is coprime to 6. -/
class Admissible (n : Nat) : Prop where
  big : 1 < n
  rem : n % 6 = 1 ∨ n % 6 = 5

local instance {n : Nat} [Admissible n] : NeZero n :=
  ⟨Nat.ne_of_gt (Nat.lt_trans (by decide) (Admissible.big (n := n)))⟩

namespace Family
variable {n : Nat} [Admissible n]
local notation "G" => Group n (3 * n)
local infixl:65 " ⊞ " => add

def sub (a b : G) : G := (a.1 - b.1, a.2 - b.2)
local infixl:65 " ⊟ " => sub
def origin : G := (0,0)
def opp (a : G) : G := origin ⊟ a

theorem cancel (a : G) {b c : G} (h : a ⊞ b = a ⊞ c) : b = c := by
  simp only [add, Prod.ext_iff] at h ⊢
  grind

theorem assoc (a b c : G) : a ⊞ b ⊞ c = a ⊞ (b ⊞ c) := by
  simp only [add, Prod.ext_iff]
  grind

theorem comm (a b : G) : a ⊞ b = b ⊞ a := by
  simp only [add, Prod.ext_iff]
  grind

theorem sub_add (a b : G) : a ⊟ b ⊞ b = a := by
  simp only [add, sub, Prod.ext_iff]
  grind

theorem add_sub (a b : G) : a ⊞ b ⊟ b = a := by
  simp only [add, sub, Prod.ext_iff]
  grind

theorem sub_self (a : G) : a ⊟ a = origin := by
  simp [sub, origin]

theorem sub_ne {a b : G} (hne : a ≠ b) : a ⊟ b ≠ origin := by
  simp only [Ne, sub, origin, Prod.ext_iff] at hne ⊢
  grind

theorem sub_opp (a b : G) : opp (a ⊟ b) = b ⊟ a := by
  simp only [opp, origin, sub, Prod.ext_iff]
  grind

theorem opp_opp (a : G) : opp (opp a) = a := by
  simp only [opp, origin, sub, Prod.ext_iff]
  grind

/-- Unwrap a single modular addition without assuming a constant modulus. -/
theorem wrap {m : Nat} (a b : Fin m) :
    (a + b).val = if a.val + b.val < m then a.val + b.val else a.val + b.val - m := by
  rw [Fin.val_add]
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem double_cancel {m : Nat} (odd : m % 2 = 1) {a b : Fin m}
    (h : a + a = b + b) : a = b := by
  simp only [Fin.ext_iff, wrap] at h ⊢
  split at h <;> split at h <;> omega

theorem double_injective {x y : G} (h : x ⊞ x = y ⊞ y) : x = y := by
  have r := Admissible.rem (n := n)
  exact Prod.ext (double_cancel (by omega) (congrArg Prod.fst h))
    (double_cancel (by omega) (congrArg Prod.snd h))

theorem add_origin (a : G) : a ⊞ origin = a := by
  simp [add, origin]

theorem double_ne {a : G} (ha : a ≠ origin) : a ⊞ a ≠ a := by
  intro h
  exact ha (cancel a (h.trans (add_origin a).symm))

def points : List G := (List.finRange n).flatMap fun i =>
  (List.finRange (3*n)).map fun j => (i, j)

omit [Admissible n] in
theorem count_grid {m : Nat} (f : Fin n → Fin m → G) :
    ((List.finRange n).flatMap fun i => (List.finRange m).map (f i)).length = n * m := by
  have aux (l : List (Fin n)) :
      (l.flatMap fun i => (List.finRange m).map (f i)).length = l.length * m := by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, Nat.succ_mul, Nat.add_comm]
  rw [aux, List.length_finRange]

omit [Admissible n] in
theorem size_bound {A : List G} (h : A.Nodup) : A.length ≤ 3 * (n * n) := by
  have hs : A ⊆ points := by
    intro z _
    exact List.mem_flatMap.mpr ⟨z.1, List.mem_finRange _, List.mem_map.mpr
      ⟨z.2, List.mem_finRange _, rfl⟩⟩
  have count : (points (n := n)).length = 3 * (n * n) := by
    rw [points, count_grid (fun i j => (i,j)), Nat.mul_left_comm]
  exact Nat.le_trans (h.length_le_of_subset hs) (Nat.le_of_eq count)

def liftOne (j : Fin n) : Fin (3*n) := ⟨3*j.val+1, by omega⟩

def residueOne : List G := (List.finRange n).flatMap fun i =>
  (List.finRange n).map fun j => (i, liftOne j)

omit [Admissible n] in
theorem lower_bound : (residueOne (n := n)).Nodup ∧ Strong (residueOne (n := n)) ∧
    (residueOne (n := n)).length = n * n := by
  have residue (x : G) (h : x ∈ residueOne) : x.2.val % 3 = 1 := by
    obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    change (3*j.val+1) % 3 = 1
    omega
  refine ⟨?_, ?_, count_grid (fun i j => (i, liftOne j))⟩
  · apply List.pairwise_flatMap.mpr
    constructor
    · intro i _
      apply List.pairwise_map.mpr
      apply List.Pairwise.imp (R := (· ≠ ·))
      · intro u v huv eq
        have e : liftOne u = liftOne v := congrArg Prod.snd eq
        simp only [Fin.ext_iff, liftOne] at e
        exact huv (Fin.ext (by omega))
      · exact List.nodup_finRange _
    · apply List.Pairwise.imp (R := (· ≠ ·))
      · intro i j hij x hx y hy eq
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
        exact hij (congrArg Prod.fst eq)
      · exact List.nodup_finRange _
  · intro x hx y hy hxy
    have h₁ := residue x hx
    have h₂ := residue y hy
    have h₃ := residue _ hxy
    simp only [add, wrap] at h₃
    split at h₃ <;> omega

theorem translate_nodup (a : G) {A : List G} (nd : A.Nodup) :
    (A.map (add a)).Nodup :=
  List.pairwise_map.mpr (List.Pairwise.imp (fun h eq => h (cancel a eq)) nd)

structure Large (A : List G) : Prop where
  nodup : A.Nodup
  weak : Weak A
  large : n*n + 1 ≤ A.length

theorem Large.no_zero {A : List G} (L : Large A) : origin ∉ A := by
  intro hzero
  have hs : A ⊆ [origin] := by
    intro a ha
    apply List.mem_singleton.mpr
    by_cases he : a = origin
    · exact he
    · exact False.elim (L.weak a ha origin hzero he ((add_origin a).symm ▸ ha))
  have h := L.nodup.length_le_of_subset hs
  have hsize := L.large
  have hn := Admissible.big (n := n)
  have pos := Nat.mul_pos (show 0 < n by omega) (show 0 < n by omega)
  simp only [List.length_cons, List.length_nil] at h
  omega

/-- Francis's three translates exhaust the group above density one third. -/
theorem Large.cover {A : List G} (L : Large A) {x : G}
    (hx : x ∈ A) (hxx : x ⊞ x ∈ A) (z : G) :
    z ∈ A ∨ (∃ b ∈ A, x ⊞ b = z) ∨
    (∃ b ∈ A, x ⊞ x ⊞ b = z ∧ b ≠ x ⊞ x) := by
  let y := x ⊞ x
  let B := A.erase x
  let C := B.erase y
  have ny : y ≠ x := double_ne (fun h => L.no_zero (h ▸ hx))
  have hy : y ∈ B := L.nodup.mem_erase_iff.mpr ⟨ny, hxx⟩
  have nb : B.Nodup := L.nodup.erase x
  have nc : C.Nodup := nb.erase y
  have mb {b : G} (h : b ∈ B) : b ≠ x ∧ b ∈ A :=
    L.nodup.mem_erase_iff.mp h
  have mc {c : G} (h : c ∈ C) : c ≠ y ∧ c ≠ x ∧ c ∈ A := by
    obtain ⟨ne, h'⟩ := nb.mem_erase_iff.mp h
    exact ⟨ne, mb h'⟩
  let T := A ++ (B.map (add x) ++ C.map (add y))
  have nt : T.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨L.nodup, List.nodup_append.mpr ⟨translate_nodup x nb, translate_nodup y nc, ?_⟩, ?_⟩
    · intro a ha b hb e
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      have h : p = x ⊞ q := cancel x (e.trans (assoc x x q))
      exact L.weak x hx q (mc hq).2.2 (mc hq).2.1.symm (h ▸ (mb hp).2)
    · intro a ha b hb e
      rcases List.mem_append.mp hb with hb | hb
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
        exact L.weak x hx p (mb hp).2 (mb hp).1.symm (e ▸ ha)
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
        exact L.weak y hxx p (mc hp).2.2 (mc hp).1.symm (e ▸ ha)
  have hz : z ∈ T := by
    by_cases hz : z ∈ T
    · exact hz
    have bound := size_bound (List.nodup_cons.mpr ⟨hz, nt⟩)
    have lb : B.length = A.length - 1 := List.length_erase_of_mem hx
    have lc : C.length = B.length - 1 := List.length_erase_of_mem hy
    have big := L.large
    simp only [T, List.length_cons, List.length_append, List.length_map] at bound
    omega
  rcases List.mem_append.mp hz with hz | hz
  · exact Or.inl hz
  rcases List.mem_append.mp hz with hz | hz
  · obtain ⟨b, hb, e⟩ := List.mem_map.mp hz
    exact Or.inr (Or.inl ⟨b, (mb hb).2, e⟩)
  · obtain ⟨b, hb, e⟩ := List.mem_map.mp hz
    exact Or.inr (Or.inr ⟨b, (mc hb).2.2, e, (mc hb).1⟩)

theorem Large.four {A : List G} (L : Large A) {x : G}
    (hx : x ∈ A) (hxx : x ⊞ x ∈ A) : (x ⊞ x) ⊞ (x ⊞ x) ∈ A := by
  rcases L.cover hx hxx ((x ⊞ x) ⊞ (x ⊞ x)) with h | ⟨b,hb,e⟩ | ⟨b,_,e,ne⟩
  · exact h
  · have ny := double_ne (show x ≠ origin from fun h => L.no_zero (h ▸ hx))
    have eb : b = x ⊞ (x ⊞ x) := cancel x (e.trans (assoc x x _))
    exact False.elim (L.weak x hx _ hxx ny.symm (eb ▸ hb))
  · exact False.elim (ne (cancel (x ⊞ x) e))

theorem swap (a b c : G) : a ⊞ (b ⊞ c) = b ⊞ (a ⊞ c) := by
  rw [← assoc, comm a b, assoc]

/-- A doubled pair forces the element to have order three. -/
theorem Large.three {A : List G} (L : Large A) {x : G}
    (hx : x ∈ A) (hxx : x ⊞ x ∈ A) : x ⊞ (x ⊞ x) = origin := by
  let y := x ⊞ x
  let z := y ⊞ y
  have hz : z ∈ A := L.four hx hxx
  have hzz : z ⊞ z ∈ A := L.four hxx hz
  by_cases h : x = z
  · have e : x ⊞ (x ⊞ y) = x := (assoc x x y).symm.trans h.symm
    exact cancel x (e.trans (add_origin x).symm)
  have hyz : z ≠ y := double_ne (fun h => L.no_zero (h ▸ hxx))
  have seven : x ⊞ (y ⊞ z) ∈ A := by
    rcases L.cover hx hxx (x ⊞ (y ⊞ z)) with t | ⟨b,hb,e⟩ | ⟨b,hb,e,_⟩
    · exact t
    · exact False.elim (L.weak y hxx z hz hyz.symm ((cancel x e) ▸ hb))
    · have eb : b = x ⊞ z := cancel y (e.trans (swap x y z))
      exact False.elim (L.weak x hx z hz h (eb ▸ hb))
  have eight : x ⊞ (x ⊞ (y ⊞ z)) = z ⊞ z :=
    (assoc x x _).symm.trans (assoc y y z).symm
  have same : x = x ⊞ (y ⊞ z) := by
    by_cases ne : x = x ⊞ (y ⊞ z)
    · exact ne
    · exact False.elim (L.weak x hx _ seven ne (eight.symm ▸ hzz))
  have six : y ⊞ z = origin := cancel x (same.symm.trans (add_origin x).symm)
  apply double_injective
  calc
    (x ⊞ y) ⊞ (x ⊞ y) = x ⊞ (y ⊞ (x ⊞ y)) := assoc _ _ _
    _ = x ⊞ (x ⊞ (y ⊞ y)) := by rw [swap y x y]
    _ = y ⊞ z := (assoc x x _).symm
    _ = origin := six
    _ = origin ⊞ origin := (add_origin _).symm

theorem opp_of_three {x : G} (h : x ⊞ (x ⊞ x) = origin) : opp x = x ⊞ x := by
  apply cancel x
  rw [comm x (opp x), h]
  exact sub_add _ _

theorem opp_add (x y : G) : opp (x ⊞ y) = opp x ⊞ opp y := by
  simp only [opp, origin, add, sub, Prod.ext_iff]
  grind

theorem pivot {x b y : G} (h : x ⊞ b = opp y) : y ⊞ b = opp x := by
  apply cancel x
  rw [swap, h, comm y (opp y), comm x (opp x)]
  exact (sub_add _ _).trans (sub_add _ _).symm

theorem Large.symmetric {A : List G} (L : Large A) {x : G}
    (hx : x ∈ A) (hxx : x ⊞ x ∈ A) {y : G} (hy : y ∈ A) : opp y ∈ A := by
  have ox := opp_of_three (L.three hx hxx)
  have oxx := opp_of_three (L.three hxx (L.four hx hxx))
  rcases L.cover hx hxx (opp y) with h | ⟨b,hb,e⟩ | ⟨b,hb,e,_⟩
  · exact h
  · have h : y ⊞ b = x ⊞ x := (pivot e).trans ox
    by_cases he : y = b
    · subst b
      rw [double_injective h, ox]
      exact hxx
    · exact False.elim (L.weak y hy b hb he (h.symm ▸ hxx))
  · have h : y ⊞ b = (x ⊞ x) ⊞ (x ⊞ x) := (pivot e).trans oxx
    by_cases he : y = b
    · subst b
      rw [double_injective h, oxx]
      exact L.four hx hxx
    · exact False.elim (L.weak y hy b hb he (h.symm ▸ L.four hx hxx))

/-- The index-three subgroup. -/
def Plane (h : G) : Prop := h.2.val % 3 = 0

omit [Admissible n] in
theorem Plane.add {a b : G} (ha : Plane a) (hb : Plane b) : Plane (a ⊞ b) := by
  simp only [Plane, Bajnok.add, wrap] at ha hb ⊢
  split <;> omega

omit [Admissible n] in
theorem Plane.sub {a b : G} (ha : Plane a) (hb : Plane b) : Plane (a ⊟ b) := by
  simp only [Plane, Family.sub, Fin.val_sub] at ha hb ⊢
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right 3 n)]
  omega

theorem Plane.opp {a : G} (ha : Plane a) : Plane (opp a) := Plane.sub (by rfl) ha

theorem Plane.no_three {a : G} (ha : Plane a) (h : a ⊞ (a ⊞ a) = origin) : a = origin := by
  have r := Admissible.rem (n := n)
  simp only [Plane, Bajnok.add, origin, Prod.ext_iff, Fin.ext_iff, wrap, Fin.val_zero] at ha h ⊢
  rcases h with ⟨h₁,h₂⟩
  constructor
  · split at h₁ <;> split at h₁ <;> omega
  · split at h₂ <;> split at h₂ <;> omega

/-- Fix a doubled pair, hence a nonzero generator of the 3-subgroup. -/
structure Pair (A : List G) (x : G) : Prop extends Large A where
  first : x ∈ A
  second : x ⊞ x ∈ A

variable {A : List (Group n (3*n))} {x : Group n (3*n)}

theorem Pair.three (P : Pair A x) : x ⊞ (x ⊞ x) = origin :=
  P.toLarge.three P.first P.second

theorem Pair.opp_mem (P : Pair A x) {a : G} (ha : a ∈ A) : opp a ∈ A :=
  P.toLarge.symmetric P.first P.second ha

theorem Pair.not_plane (P : Pair A x) : ¬ Plane x :=
  fun h => P.no_zero ((h.no_three P.three) ▸ P.first)

def Positive (A : List G) (x a : G) : Prop :=
  Plane a ∧ a ≠ origin ∧ x ⊞ a ∈ A

/-- Every nonzero plane element has a representative in one of three slices. -/
theorem Pair.slices (P : Pair A x) {a : G} (ha : Plane a) (ne : a ≠ origin) :
    a ∈ A ∨ Positive A x a ∨ Positive A x (opp a) := by
  rcases P.cover P.first P.second a with h | ⟨b,hb,e⟩ | ⟨b,hb,e,_⟩
  · exact Or.inl h
  · right; right
    have one : opp a ≠ origin := sub_ne ne.symm
    refine ⟨ha.opp, one, ?_⟩
    have h : x ⊞ opp a = opp b := by
      rw [← e, opp_add, ← assoc, opp_of_three P.three, P.three, comm, add_origin]
    exact h.symm ▸ P.opp_mem hb
  · right; left
    refine ⟨ha, ne, ?_⟩
    rwa [← e, ← assoc, P.three, comm, add_origin]

/-- Every plane direction is hit, up to sign and doubling. -/
theorem Pair.directions (P : Pair A x) {a : G} (ha : Plane a) (ne : a ≠ origin) :
    Positive A x a ∨ Positive A x (opp a) ∨
    Positive A x (a ⊞ a) ∨ Positive A x (opp (a ⊞ a)) := by
  rcases P.slices ha ne with h | h | h
  · have dn : a ⊞ a ≠ origin :=
      fun e => ne (double_injective (e.trans (add_origin _).symm))
    rcases P.slices (ha.add ha) dn with hd | hd
    · exact False.elim (ne (ha.no_three (P.toLarge.three h hd)))
    · exact Or.inr (Or.inr hd)
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

theorem Pair.compare (P : Pair A x) {a b : G}
    (ha : Positive A x a) (hb : Positive A x b) (ne : a ≠ b) :
    Positive A x (b ⊟ a) ∨ Positive A x (a ⊟ b) := by
  have hd := hb.1.sub ha.1
  rcases P.slices hd (sub_ne ne.symm) with h | h
  · have distinct : x ⊞ a ≠ b ⊟ a := by
      intro e
      have h' : Plane (x ⊞ a) := e.symm ▸ hd
      exact P.not_plane ((add_sub x a) ▸ h'.sub ha.1)
    have he : x ⊞ a ⊞ (b ⊟ a) = x ⊞ b := by
      rw [assoc, comm a (b ⊟ a), sub_add]
    exact False.elim (P.weak _ ha.2.2 _ h distinct (he.symm ▸ hb.2.2))
  · rwa [sub_opp] at h

theorem collect (x a b : G) : x ⊞ a ⊞ (x ⊞ b) = x ⊞ x ⊞ (a ⊞ b) := by
  rw [assoc, swap a x b, ← assoc]

theorem Pair.not_opposite (P : Pair A x) {d : G} (hd : Positive A x d)
    (he : Positive A x (opp d)) : False := by
  have sum : x ⊞ d ⊞ (x ⊞ opp d) = x ⊞ x := by
    rw [collect (n := n), comm d (opp d), show opp d ⊞ d = origin from sub_add _ _, add_origin]
  have ne : x ⊞ d ≠ x ⊞ opp d := by
    intro e
    have dd : d ⊞ d = origin := by
      conv => lhs; lhs; rw [cancel x e]
      exact sub_add _ _
    exact hd.2.1 (double_injective (dd.trans (add_origin _).symm))
  exact P.weak _ hd.2.2 _ he.2.2 ne (sum.symm ▸ P.second)

theorem Pair.cycle_eq (P : Pair A x) {d e f : G}
    (hd : Positive A x d) (he : Positive A x e) (hf : Positive A x f)
    (hs : d ⊞ e ⊞ f = origin) : d = e := by
  have eq : d ⊞ e = opp f := by
    apply cancel f
    rw [comm f (d ⊞ e), hs, comm f (opp f)]
    exact (sub_add _ _).symm
  have total : x ⊞ d ⊞ (x ⊞ e) = opp (x ⊞ f) := by
    rw [collect (n := n), opp_add (n := n), opp_of_three P.three, eq]
  by_cases h : d = e
  · exact h
  · have ne : x ⊞ d ≠ x ⊞ e := fun t => h (cancel x t)
    exact False.elim (P.weak _ hd.2.2 _ he.2.2 ne (total.symm ▸ P.opp_mem hf.2.2))

/-- Positive differences orient a tournament. A triangle would supply three
positive steps with sum zero. All three would have to coincide. -/
theorem Pair.no_cycle (P : Pair A x) {d e f : G}
    (hd : Positive A x d) (he : Positive A x e) (hf : Positive A x f)
    (hs : d ⊞ e ⊞ f = origin) : False := by
  have de := P.cycle_eq hd he hf hs
  have ef := P.cycle_eq he hf hd (by rw [comm (e ⊞ f) d, ← assoc, hs])
  rw [← ef, ← de, assoc] at hs
  exact hd.2.1 (hd.1.no_three hs)

theorem Pair.trans (P : Pair A x) {a b c : G}
    (ha : Positive A x a) (hc : Positive A x c)
    (hab : Positive A x (b ⊟ a)) (hbc : Positive A x (c ⊟ b)) :
    Positive A x (c ⊟ a) := by
  have ne : a ≠ c := by
    intro e
    subst c
    rw [← sub_opp b a] at hbc
    exact P.not_opposite hab hbc
  rcases P.compare ha hc ne with good | bad
  · exact good
  · apply False.elim
    apply Pair.no_cycle (n := n) P hab hbc bad
    simp only [add, sub, origin, Prod.ext_iff]
    clear hab hbc bad ha hc ne P
    grind

/-- Every nonempty part of the positive slice has a least element. -/
theorem Pair.least (P : Pair A x) (test : G → Prop)
    (incl : ∀ a, test a → Positive A x a) (ex : ∃ a, test a) :
    ∃ a, test a ∧ ∀ b, test b → a ≠ b → Positive A x (b ⊟ a) := by
  have aux (l : List G) :
      (∀ a ∈ l, ¬ test a) ∨
      (∃ a, test a ∧ ∀ b ∈ l, test b → a ≠ b → Positive A x (b ⊟ a)) := by
    induction l with
    | nil => exact Or.inl (by simp)
    | cons v vs ih =>
      by_cases hv : test v
      · right
        rcases ih with none | ⟨u, hu, least⟩
        · refine ⟨v,hv,?_⟩
          intro b hb ht ne
          rcases List.mem_cons.mp hb with rfl | hb
          · exact False.elim (ne rfl)
          · exact False.elim (none b hb ht)
        · by_cases vu : Positive A x (v ⊟ u)
          · refine ⟨u,hu,?_⟩
            intro b hb ht ne
            rcases List.mem_cons.mp hb with rfl | hb
            · exact vu
            · exact least b hb ht ne
          · refine ⟨v,hv,?_⟩
            intro b hb ht ne
            rcases List.mem_cons.mp hb with rfl | hb
            · exact False.elim (ne rfl)
            by_cases eq : u = v
            · subst u
              exact least b hb ht ne
            have uv := (P.compare (incl u hu) (incl v hv) eq).resolve_left vu
            by_cases ub : u = b
            · exact ub ▸ uv
            · exact P.trans (incl v hv) (incl b ht) uv (least b hb ht ub)
      · rcases ih with none | ⟨u,hu,least⟩
        · left
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hv
          · exact none b hb
        · right
          refine ⟨u,hu,?_⟩
          intro b hb ht ne
          rcases List.mem_cons.mp hb with rfl | hb
          · exact False.elim (hv ht)
          · exact least b hb ht ne
  have all (z : G) : z ∈ points := List.mem_flatMap.mpr
    ⟨z.1, List.mem_finRange _, List.mem_map.mpr ⟨z.2, List.mem_finRange _, rfl⟩⟩
  rcases aux (points (n := n)) with empty | ⟨a, ha, least⟩
  · obtain ⟨a, ha⟩ := ex
    exact False.elim (empty a (all a) ha)
  · exact ⟨a, ha, fun b hb => least b (all b) hb⟩

/-- On the plane, reduction modulo n identifies the second axis with Z/n. -/
def proj (a : G) : Fin n := ⟨a.2.val % n, Nat.mod_lt _ (by have := Admissible.big (n := n); omega)⟩

theorem proj_add (a b : G) : proj (a ⊞ b) = proj a + proj b := by
  simp only [Fin.ext_iff, proj, add, Fin.val_add]
  rw [Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left n 3), ← Nat.add_mod]

theorem proj_kernel {a : G} (ha : Plane a) (h : proj a = 0) : a.2 = 0 := by
  have r := Admissible.rem (n := n)
  simp only [Fin.ext_iff, proj, Fin.val_zero] at h ⊢
  unfold Plane at ha
  by_cases lt : a.2.val < n
  · rwa [Nat.mod_eq_of_lt lt] at h
  rw [Nat.mod_eq_sub_mod (by omega)] at h
  by_cases lt' : a.2.val - n < n
  · rw [Nat.mod_eq_of_lt lt'] at h
    omega
  rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
  omega

/-- Determinants work over the residue ring, even for composite n. -/
def det (v a : G) : Fin n := v.1 * proj a - a.1 * proj v

theorem det_add (v a b : G) : det v (a ⊞ b) = det v a + det v b := by
  unfold det
  rw [proj_add]
  simp only [add]
  grind

theorem det_opp {v a : G} (h : det v (opp a) = 0) : det v a = 0 := by
  have e := det_add v (opp a) a
  rw [show opp a ⊞ a = origin from sub_add _ _, h] at e
  have z : proj (origin (n := n)) = 0 := Fin.ext (Nat.zero_mod n)
  have f : det v origin = 0 := by
    rw [det, z]
    simp only [origin]
    grind
  grind

def Aligned (v a : G) : Prop := det v a = 0

theorem self_aligned (v : G) : Aligned v v := by
  simp [Aligned, det]

theorem Aligned.plus {v a : G} (ha : Aligned v a) : Aligned v (v ⊞ a) := by
  have h := self_aligned v
  unfold Aligned at *
  rw [det_add, h, ha]
  simp

theorem axis_one : ∃ a : G, Plane a ∧ a.1 = 1 ∧ proj a = 0 ∧ a ≠ origin := by
  have hn := Admissible.big (n := n)
  refine ⟨(⟨1,hn⟩, 0), rfl, ?_, Fin.ext (Nat.zero_mod n), ?_⟩
  · apply Fin.ext
    change 1 = 1 % n
    exact (Nat.mod_eq_of_lt hn).symm
  · intro he
    have bad : (1 : Nat) = 0 := congrArg (fun a : G => a.1.val) he
    contradiction

theorem axis_two : ∃ a : G, Plane a ∧ a.1 = 0 ∧ proj a = 1 ∧ a ≠ origin := by
  have hn := Admissible.big (n := n)
  have r := Admissible.rem (n := n)
  let k := if n % 6 = 1 then 2*n+1 else n+1
  have hk : k < 3*n ∧ k % 3 = 0 ∧ k % n = 1 % n ∧ 0 < k := by
    unfold k
    split
    · exact ⟨by omega, by omega, by rw [Nat.mul_comm 2, Nat.mul_add_mod], by omega⟩
    · exact ⟨by omega, by omega, by rw [Nat.add_mod_left], by omega⟩
  refine ⟨(0,⟨k,hk.1⟩), hk.2.1, rfl, Fin.ext hk.2.2.1, ?_⟩
  intro he
  have bad : k = 0 := congrArg (fun a : G => a.2.val) he
  exact (Nat.ne_of_gt hk.2.2.2) bad

theorem Pair.nonempty (P : Pair A x) : ∃ a, Positive A x a := by
  obtain ⟨a,ha,_,_,ne⟩ := axis_one (n := n)
  rcases P.directions ha ne with h | h | h | h <;> exact ⟨_,h⟩

/-- Subtracting the least positive step descends the order. The least
counterexample to alignment therefore cannot exist. -/
theorem Pair.one_line (P : Pair A x) :
    ∃ v, Positive A x v ∧ ∀ a, Positive A x a → Aligned v a := by
  obtain ⟨v,hv,least⟩ := P.least (Positive A x) (fun _ h => h) P.nonempty
  refine ⟨v,hv,?_⟩
  intro a ha
  by_cases aligned : Aligned v a
  · exact aligned
  obtain ⟨u, ⟨hu, not_aligned⟩, minimal⟩ :=
    P.least (fun y => Positive A x y ∧ ¬ Aligned v y) (fun _ h => h.1) ⟨a,ha,aligned⟩
  have ne : v ≠ u := by
    intro e
    subst u
    exact not_aligned (self_aligned _)
  have hd := least u hu ne
  have off : ¬ Aligned v (u ⊟ v) := by
    intro h
    have q := h.plus
    rw [comm, sub_add] at q
    exact not_aligned q
  have lower : u ⊟ v ⊟ u = opp v := by
    simp only [opp, origin, sub, Prod.ext_iff]
    clear minimal hd off least not_aligned ne hv hu P ha aligned
    grind
  have distinct : u ≠ u ⊟ v := by
    intro h
    have e : u ⊞ v = u := by
      conv => lhs; lhs; rw [h]
      exact sub_add _ _
    exact hv.2.1 (cancel u (e.trans (add_origin _).symm))
  have back := minimal _ ⟨hd,off⟩ distinct
  rw [lower] at back
  exact False.elim (P.not_opposite hv back)

/-- Oddness lets us cancel the signs and factors of two in the directions lemma. -/
theorem Pair.all_aligned (P : Pair A x) {v : G} (all : ∀ a, Positive A x a → Aligned v a)
    {a : G} (ha : Plane a) (ne : a ≠ origin) : det v a = 0 := by
  have half (h : det v (a ⊞ a) = 0) : det v a = 0 := by
    have r := Admissible.rem (n := n)
    rw [det_add] at h
    exact double_cancel (by omega) (h.trans (by simp))
  rcases P.directions ha ne with h | h | h | h
  · exact all _ h
  · exact det_opp (all _ h)
  · exact half (all _ h)
  · exact half (det_opp (all _ h))

theorem Pair.impossible (P : Pair A x) : False := by
  obtain ⟨v,hv,all⟩ := P.one_line
  obtain ⟨a,ha,h₁,h₂,na⟩ := axis_one (n := n)
  obtain ⟨b,hb,h₃,h₄,nb⟩ := axis_two (n := n)
  have da := P.all_aligned all ha na
  have db := P.all_aligned all hb nb
  rw [det, h₁, h₂, Fin.one_mul] at da
  rw [det, h₃, h₄, Fin.mul_one] at db
  apply hv.2.1
  exact Prod.ext (show v.1 = 0 by grind) (proj_kernel hv.1 (by grind))

/-- Weak sum-freeness above density one third forces ordinary sum-freeness. -/
theorem Large.strong (L : Large A) : Strong A := by
  intro x hx y hy hxy
  by_cases e : x = y
  · subst y
    exact (Pair.impossible (x := x) ⟨L,hx,hxy⟩)
  · exact L.weak x hx y hy e hxy

omit [Admissible n] in
theorem weak_of_strong {A : List G} (s : Strong A) : Weak A :=
  fun a ha b hb _ => s a ha b hb

/-- Any nonempty collection of allowable cardinalities with a finite
upper bound has an attained maximum. -/
private theorem attain {α : Type} (P : List α → Prop)
    (ex : ∃ a, a.Nodup ∧ P a) (cap : Nat)
    (bound : ∀ a, a.Nodup → P a → a.length ≤ cap) : ∃ k, Maximum P k := by
  induction cap with
  | zero =>
    obtain ⟨a,nd,h⟩ := ex
    exact ⟨0, ⟨a,nd,h,Nat.eq_zero_of_le_zero (bound a nd h)⟩, bound⟩
  | succ k ih =>
    by_cases hit : ∃ a, a.Nodup ∧ P a ∧ a.length = k + 1
    · exact ⟨_,hit,bound⟩
    apply ih
    intro a nd h
    have le := bound a nd h
    have ne : a.length ≠ k + 1 := fun e => hit ⟨a,nd,h,e⟩
    omega

/-- A common attained maximum, obtained without the ordinary sum-free theorem. -/
theorem common_maximum :
    ∃ k, Maximum (@Strong n (3*n)) k ∧ Maximum (@Weak n (3*n)) k := by
  obtain ⟨C,nd,s,len⟩ : ∃ C : List G, C.Nodup ∧ Strong C ∧ C.length = n*n :=
    ⟨residueOne,lower_bound⟩
  obtain ⟨k, h⟩ := attain (@Strong n (3*n)) ⟨C,nd,s⟩ (3*(n*n)) (fun _ ha _ => size_bound ha)
  have lo := h.2 C nd s
  refine ⟨k,h,?_,?_⟩
  · obtain ⟨a,na,sa,e⟩ := h.1
    exact ⟨a,na,weak_of_strong sa,e⟩
  · intro a na wa
    by_cases small : a.length ≤ n*n
    · omega
    have L : Large a := ⟨na,wa,by omega⟩
    exact h.2 a na L.strong

end Family

theorem unique_maximum {α : Type} {P : List α → Prop} {m n : Nat}
    (hm : Maximum P m) (hn : Maximum P n) : m = n := by
  obtain ⟨a, na, pa, e⟩ := hm.1
  obtain ⟨b, nb, pb, f⟩ := hn.1
  have hab := hn.2 a na pa
  have hba := hm.2 b nb pb
  omega

/-- All primes dividing the parameter are 1 modulo 3. -/
def Allowed (n : Nat) : Prop := ∀ p, Prime p → p ∣ n → p % 3 = 1

theorem Prime.divides_product {p a b : Nat} (hp : Prime p) (h : p ∣ a*b) :
    p ∣ a ∨ p ∣ b := by
  rcases hp.2 _ (Nat.gcd_dvd_left p a) with e | e
  · right
    have g := Nat.dvd_gcd_mul_iff_dvd_mul.mpr h
    rwa [e, Nat.one_mul] at g
  · exact Or.inl (Nat.gcd_eq_left_iff_dvd.mp e)

theorem Allowed.product {a b : Nat} (ha : Allowed a) (hb : Allowed b) : Allowed (a*b) := by
  intro p hp h
  exact (hp.divides_product h).elim (ha p hp) (hb p hp)

theorem Allowed.no_prime {n : Nat} (h : Allowed n) :
    ¬ HasPrimeTwoModThree (n * (3*n)) := by
  rintro ⟨p,hp,d,r⟩
  have bad (dv : p ∣ n) := h p hp dv
  rcases hp.divides_product d with f | f
  · exact absurd (bad f) (by omega)
  rcases hp.divides_product f with f | f
  · have le := Nat.le_of_dvd (by decide : 0 < 3) f
    have eq : p = 2 := by omega
    subst p
    exact (by decide : ¬ 2 ∣ 3) f
  · exact absurd (bad f) (by omega)

theorem Allowed.residue {n : Nat} (h : Allowed n) (pos : 0 < n) : n % 6 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases one : n = 1
    · rw [one]
    by_cases prime : Prime n
    · have r := h n prime (Nat.dvd_refl n)
      have odd : ¬ 2 ∣ n := by
        intro e
        have bad := h 2 ⟨by decide, fun d hd => by
          have := Nat.le_of_dvd (by decide : 0 < 2) hd
          have := Nat.pos_of_dvd_of_pos hd (by decide : 0 < 2)
          omega⟩ e
        omega
      omega
    have exists_factor : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
      apply Classical.byContradiction
      intro none
      apply prime
      refine ⟨by omega,?_⟩
      intro d hd
      by_cases e : d = 1
      · exact Or.inl e
      · exact Or.inr (Classical.byContradiction (fun f => none ⟨d,hd,e,f⟩))
    obtain ⟨d,hd,ne,ne'⟩ := exists_factor
    have dp := Nat.pos_of_dvd_of_pos hd pos
    have dl := Nat.le_of_dvd pos hd
    have rd := ih d (by omega) (fun p hp dv => h p hp (Nat.dvd_trans dv hd)) dp
    obtain ⟨k,eq⟩ := hd
    have dk : k ∣ n := ⟨d, eq.trans (Nat.mul_comm d k)⟩
    have kp := Nat.pos_of_dvd_of_pos dk pos
    have kl : k < n := by
      rw [eq]
      have lt := Nat.mul_lt_mul_of_pos_right (show 1 < d by omega) kp
      rwa [Nat.one_mul] at lt
    have rk := ih k kl (fun p hp dv => h p hp (Nat.dvd_trans dv dk)) kp
    rw [eq, Nat.mul_mod, rd, rk]

/-- Counterexamples in every admissible parameter of the second branch. -/
theorem family {n : Nat} (big : 1 < n) (h : Allowed n) :
    (∃ k, Maximum (@Strong n (3*n)) k ∧ Maximum (@Weak n (3*n)) k) ∧
    ¬ Prediction n (3*n) := by
  letI : Admissible n := ⟨big, Or.inl (h.residue (by omega))⟩
  refine ⟨Family.common_maximum, ?_⟩
  obtain ⟨k,hk,wk⟩ := Family.common_maximum (n := n)
  rintro ⟨u,v,hu,hv,eq⟩
  have eu := unique_maximum hu hk
  have ev := unique_maximum hv wk
  rcases eq with ⟨bad,_⟩ | ⟨_,e⟩
  · exact h.no_prime bad
  · omega

theorem prime_family {p : Nat} (hp : Prime p) (r : p % 3 = 1) : ¬ Prediction p (3*p) := by
  apply (family hp.1 ?_).2
  intro q hq dv
  have := hq.1
  rcases hp.2 _ dv with e | e
  · omega
  · rwa [e]

theorem seven_allowed : Allowed 7 := by
  intro p hp dv
  have le := Nat.le_of_dvd (by decide : 0 < 7) dv
  have lo := hp.1
  have small : ∀ d : Fin 8, 2 ≤ d.val → d.val ∣ 7 → d.val % 3 = 1 := by decide
  exact small ⟨p,by omega⟩ lo dv

theorem powers (r : Nat) : r + 1 < 7^(r+1) ∧ Allowed (7^(r+1)) := by
  induction r with
  | zero => exact ⟨by decide,seven_allowed⟩
  | succ r ih =>
    rw [Nat.pow_succ]
    exact ⟨by omega, ih.2.product seven_allowed⟩

/-- Unbounded first factors give infinitely many distinct rank-two groups. -/
theorem infinite_counterexamples (bound : Nat) :
    ∃ n, bound < n ∧ 1 < n ∧ Allowed n ∧ ¬ Prediction n (3*n) := by
  obtain ⟨big,h⟩ := powers bound
  exact ⟨7^(bound+1), by omega, by omega, h, (family (by omega) h).2⟩

theorem refutation : ¬ Conjecture12 := by
  intro h
  exact (family (by decide : 1 < 7) seven_allowed).2 (h 7 21 (by decide) (by decide))

namespace Family
section Seven
local instance : Admissible 7 := ⟨by decide, by decide⟩
local notation "G" => Group 7 21
local infixl:65 " ⊞ " => add
variable {A : List (Group 7 21)}

/-!
A separate exact bound on the ordinary sum-free maximum. An oversized
ordinary sum-free set cannot contain both a and −2a, by three disjoint
translates. Count its hits among the twelve signed doubles ±2^i x for
0 ≤ i < 6. Adjacent pairs of signs cannot both contribute. Among the
alternating positions, 1 + 4 + 16 = 21 rules out five hits.
-/

def twice (a : G) : G := a ⊞ a

theorem Large.no_negative_double (L : Large A) {a : G} (ha : a ∈ A) : opp (twice a) ∉ A := by
  intro hm
  have S := L.strong
  have nd : (A ++ (A.map (add a) ++ A.map (add (twice a)))).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨L.nodup, List.nodup_append.mpr ⟨translate_nodup a L.nodup,
      translate_nodup _ L.nodup, ?_⟩, ?_⟩
    · intro x hx y hy h
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
      have e : u = a ⊞ v := cancel a (h.trans (assoc a a v))
      exact S a ha v hv (e ▸ hu)
    · intro x hx y hy h
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
        exact S a ha u hu (h ▸ hx)
      · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hy
        apply S _ hm x hx
        rw [h, ← assoc, show opp (twice a) ⊞ twice a = origin from sub_add _ _, comm, add_origin]
        exact hv
  have cap := size_bound nd
  have large := L.large
  simp only [List.length_append, List.length_map] at cap
  omega

def hit (A : List G) (a : G) : Nat := if a ∈ A then 1 else 0
def weight (A : List G) (a : G) : Nat := hit A a + hit A (opp a)

theorem weight_le (A : List G) (a : G) : weight A a ≤ 2 := by
  unfold weight hit
  split <;> split <;> omega

theorem weight_two {a : G} (h : weight A a = 2) : a ∈ A ∧ opp a ∈ A := by
  unfold weight hit at h
  split at h <;> split at h <;> first | omega | exact ⟨by assumption,by assumption⟩

theorem weight_zero {a : G} (ha : a ∉ A) (hn : opp a ∉ A) : weight A a = 0 := by
  simp [weight, hit, ha, hn]

theorem Large.adjacent (L : Large A) (a : G) :
    weight A a = 0 ∨ weight A (twice a) = 0 := by
  by_cases ha : a ∈ A
  · right
    exact weight_zero (L.strong _ ha _ ha) (L.no_negative_double ha)
  by_cases hn : opp a ∈ A
  · right
    have e : twice (opp a) = opp (twice a) := (opp_add a a).symm
    have n := L.no_negative_double hn
    rw [e,opp_opp] at n
    exact weight_zero n (e ▸ show twice (opp a) ∉ A from L.strong _ hn _ hn)
  · exact Or.inl (weight_zero ha hn)

theorem Large.two_full (L : Large A) {a b c : G} (h : a ⊞ b ⊞ c = origin)
    (ha : weight A a = 2) (hb : weight A b = 2) : weight A c = 0 := by
  have eq : a ⊞ b = opp c := by
    apply cancel c
    rw [comm c (a ⊞ b), h, comm c (opp c)]
    exact (sub_add _ _).symm
  have he : opp a ⊞ opp b = c := by rw [← opp_add, eq, opp_opp]
  exact weight_zero
    (he ▸ L.strong _ (weight_two ha).2 _ (weight_two hb).2)
    (eq ▸ L.strong _ (weight_two ha).1 _ (weight_two hb).1)

theorem Large.alternating (L : Large A) {a b c : G} (h : a ⊞ b ⊞ c = origin) :
    weight A a + weight A b + weight A c ≤ 4 := by
  have ha := weight_le A a
  have hb := weight_le A b
  have hc := weight_le A c
  have h₁ := L.two_full h
  have h₂ := L.two_full (a := b) (b := c) (c := a) (by rw [comm (b ⊞ c) a, ← assoc, h])
  have h₃ := L.two_full (a := c) (b := a) (c := b) (by rw [assoc, comm c (a ⊞ b), h])
  by_cases ac : weight A a = 2
  · by_cases bc : weight A b = 2
    · have := h₁ ac bc
      omega
    · by_cases cc : weight A c = 2
      · have := h₃ cc ac
        omega
      · omega
  · by_cases bc : weight A b = 2
    · by_cases cc : weight A c = 2
      · have := h₂ bc cc
        omega
      · omega
    · omega

/-- Powers 1, 4, 16 total 21, the exponent of the group. -/
theorem twenty_one (a : G) : a ⊞ twice (twice a) ⊞ twice (twice (twice (twice a))) = origin := by
  simp only [twice, add, origin, Prod.ext_iff]
  omega

theorem period (a : G) : twice (twice (twice (twice (twice (twice a))))) = a := by
  apply cancel (twice (twice a) ⊞ twice (twice (twice (twice a))))
  rw [twenty_one (twice (twice a)), comm _ a, ← assoc, twenty_one]

def tally (A : List G) : Nat → G → Nat
  | 0, _ => 0
  | n+1, x => weight A x + tally A n (twice x)

theorem Large.tally_max (L : Large A) (a : G) : tally A 6 a ≤ 4 := by
  have h0 := L.adjacent a
  have h1 := L.adjacent (twice a)
  have h2 := L.adjacent (twice (twice a))
  have h3 := L.adjacent (twice (twice (twice a)))
  have h4 := L.adjacent (twice (twice (twice (twice a))))
  have h5 := L.adjacent (twice (twice (twice (twice (twice a)))))
  rw [period] at h5
  have even := L.alternating (twenty_one a)
  have odd := L.alternating (twenty_one (twice a))
  have b0 := weight_le A a
  have b1 := weight_le A (twice a)
  have b2 := weight_le A (twice (twice a))
  have b3 := weight_le A (twice (twice (twice a)))
  have b4 := weight_le A (twice (twice (twice (twice a))))
  have b5 := weight_le A (twice (twice (twice (twice (twice a)))))
  simp only [tally]
  omega

/-- Sum a natural-valued function over all group elements. -/
def mass (f : G → Nat) : Nat := ((points (n := 7)).map f).sum

theorem mass_add (f g : G → Nat) :
    mass (fun z => f z + g z) = mass f + mass g := by
  have h (l : List G) :
      (l.map (fun z => f z + g z)).sum = (l.map f).sum + (l.map g).sum := by
    induction l with
    | nil => rfl
    | cons z zs ih =>
      simp only [List.map_cons, List.sum_cons]
      omega
  exact h points

set_option maxRecDepth 4096 in
theorem mass_bound (f : G → Nat) (hf : ∀ z, f z ≤ 4) : mass f ≤ 4 * 147 := by
  have h (l : List G) : (l.map f).sum ≤ 4 * l.length := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons z zs ih =>
      have h' := hf z
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have count : (points (n := 7)).length = 147 := by decide
  exact Nat.le_trans (h (points (n := 7))) (Nat.le_of_eq (congrArg (4 * ·) count))

def Onto (g : G → G) : Prop := ∀ y, ∃ z, g z = y

theorem mass_hit (nd : A.Nodup) (g : G → G) (surj : Onto g) :
    A.length ≤ mass (fun z => hit A (g z)) := by
  let keep : G → Bool := fun z => decide (z ∈ A)
  have count (l : List G) : (l.map (hit A)).sum = (l.filter keep).length := by
    induction l with
    | nil => rfl
    | cons z zs ih =>
      by_cases mem : z ∈ A
      · simp only [List.map_cons, List.sum_cons, ih, List.filter_cons, keep, hit, mem,
          ite_true, decide_true, List.length_cons]
        omega
      · simp only [List.map_cons, List.sum_cons, ih, List.filter_cons, keep, hit, mem,
          ite_false, decide_false, Bool.false_eq_true, Nat.zero_add]
  have incl : A ⊆ ((points (n := 7)).map g).filter keep := by
    intro z hz
    obtain ⟨w, hw⟩ := surj z
    have all : w ∈ points := List.mem_flatMap.mpr
      ⟨w.1, List.mem_finRange _, List.mem_map.mpr ⟨w.2, List.mem_finRange _, rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨w,all,hw⟩, decide_eq_true hz⟩
  have h := nd.length_le_of_subset incl
  rw [← count, List.map_map] at h
  exact h

/-- Each of the signed doubling maps is onto. Every member contributes
at least once per map, so the twelve maps contribute at least 12|A|. -/
theorem mass_tally (nd : A.Nodup) (n : Nat) (g : G → G) (surj : Onto g) :
    n * (A.length + A.length) ≤ mass (fun z => tally A n (g z)) := by
  induction n generalizing g with
  | zero => rw [Nat.zero_mul]; exact Nat.zero_le _
  | succ n ih =>
    have op : Onto (fun z => opp (g z)) := by
      intro y
      obtain ⟨w,hw⟩ := surj (opp y)
      exact ⟨w, (congrArg opp hw).trans (opp_opp _)⟩
    have db : Onto (fun z => twice (g z)) := by
      intro y
      obtain ⟨w,hw⟩ := surj (twice (twice (twice (twice (twice y)))))
      exact ⟨w, (congrArg twice hw).trans (period _)⟩
    have left := mass_hit nd _ surj
    have right := mass_hit nd _ op
    have rest := ih _ db
    simp only [tally, weight, mass_add, Nat.succ_mul]
    omega

theorem weak_bound (A : List G) (nd : A.Nodup) (w : Weak A) : A.length ≤ 49 := by
  by_cases small : A.length ≤ 49
  · exact small
  have L : Large A := ⟨nd,w,by omega⟩
  have up := mass_bound _ L.tally_max
  have lo : 6 * (A.length + A.length) ≤ mass (tally A 6) :=
    mass_tally nd 6 (fun z => z) (fun z => ⟨z,rfl⟩)
  omega

/-- The counterexample has equal ordinary and weak maxima, both exactly 49. -/
theorem exact_maxima : Maximum (@Strong 7 21) 49 ∧ Maximum (@Weak 7 21) 49 :=
  ⟨⟨⟨residueOne, lower_bound⟩, fun B nd h => weak_bound B nd (weak_of_strong h)⟩,
   ⟨⟨residueOne, (lower_bound (n := 7)).1, weak_of_strong (lower_bound (n := 7)).2.1,
      (lower_bound (n := 7)).2.2⟩,
      weak_bound⟩⟩

end Seven
end Family

/-- The catalog audit covers the full family, unboundedness and the exact
numerical counterexample requested in Francis's discussion. -/
theorem mc0009 :
    (¬ Conjecture12) ∧
    (∀ n, 1 < n → Allowed n →
      (∃ k, Maximum (@Strong n (3*n)) k ∧ Maximum (@Weak n (3*n)) k) ∧
      ¬ Prediction n (3*n)) ∧
    (∀ bound, ∃ n, bound < n ∧ 1 < n ∧ Allowed n ∧ ¬ Prediction n (3*n)) ∧
    Maximum (@Strong 7 21) 49 ∧ Maximum (@Weak 7 21) 49 :=
  ⟨refutation, fun _ big h => family big h, infinite_counterexamples, Family.exact_maxima⟩

end Bajnok
