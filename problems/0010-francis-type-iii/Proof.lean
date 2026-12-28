module
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Find
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
section


end
section


@[expose] public section

/- Basic -/
section
/-! Basic definitions for the weak sum-free problem. -/


namespace WeakSum

variable {G : Type*} [AddCommGroup G]

/-- No sum of distinct elements of A belongs to A. -/
def Weak (A : Finset G) : Prop :=
  ∀ ⦃a b : G⦄, a ∈ A → b ∈ A → a + b ∈ A → a = b

/-- The ordinary sum-free condition forbids equal summands as well. -/
def Strong (A : Finset G) : Prop :=
  ∀ ⦃a b : G⦄, a ∈ A → b ∈ A → a + b ∉ A

theorem Strong.weak {A : Finset G} (h : Strong A) : Weak A :=
  fun _ _ ha hb hab => (h ha hb hab).elim

theorem Weak.has_double {A : Finset G} (h : Weak A) (hn : ¬ Strong A) :
    ∃ x ∈ A, x + x ∈ A := by
  classical
  by_contra! h'
  apply hn
  intro a b ha hb hab
  obtain rfl := h ha hb hab
  exact h' a ha hab

end WeakSum
end

/- Parameters -/
section
/-! Numerical parameters for the two maxima. -/


namespace WeakSum

/-- The cardinality is attained and is an upper bound for all admissible sets. -/
def Maximum {G : Type*} (P : Finset G → Prop) (u : ℕ) : Prop :=
  (∃ A : Finset G, P A ∧ A.card = u) ∧ ∀ A, P A → A.card ≤ u

theorem Maximum.unique {G : Type*} {P : Finset G → Prop} {u v : ℕ}
    (hu : Maximum P u) (hv : Maximum P v) : u = v := by
  obtain ⟨A, ha, ea⟩ := hu.1
  obtain ⟨B, hb, eb⟩ := hv.1
  exact le_antisymm (ea ▸ hv.2 _ ha) (eb ▸ hu.2 _ hb)

/-- A prime factor of n in the progression 2 modulo 3. -/
def SpecialPrime (n p : ℕ) : Prop := p.Prime ∧ p ∣ n ∧ p % 3 = 2

/-- Type I in the classical terminology. -/
def TypeI (n : ℕ) : Prop := ∃ p, SpecialPrime n p

/-- Type II in the classical terminology. -/
def TypeII (n : ℕ) : Prop := ¬ TypeI n ∧ 3 ∣ n

/-- Type III includes the trivial group. -/
def TypeIII (n : ℕ) : Prop := ¬ TypeI n ∧ ¬ 3 ∣ n

open scoped Classical

/-- The ordinary sum-free maximum as a function of order n and exponent m. -/
noncomputable def ordinarySize (n m : ℕ) : ℕ :=
  if h : TypeI n then n / Nat.find h * ((Nat.find h + 1) / 3)
  else if 3 ∣ n then n / 3 else n / m * (m / 3)

/-- The extra element permitted by the weak condition. -/
noncomputable def extra (n m : ℕ) : ℕ :=
  if TypeI n ∨ (3 ∣ n ∧ 3 * m < n) then 0 else 1

private theorem special_factor (n : ℕ) (hn : n % 3 = 2) : TypeI n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
    by_cases h2 : p % 3 = 2
    · exact ⟨p, hp, hd, h2⟩
    obtain ⟨q, he⟩ := hd
    have hq : q % 3 = 2 := by
      rw [he, Nat.mul_mod] at hn
      rcases (show p % 3 = 0 ∨ p % 3 = 1 by omega) with h | h <;>
        rw [h] at hn <;> omega
    have hlt : q < n := by
      rw [he]
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt (show 0 < q by omega)
    obtain ⟨r, hr, hdr, hmr⟩ := ih q hlt hq
    exact ⟨r, hr, hdr.trans (by rw [he]; exact dvd_mul_left _ _), hmr⟩

theorem special_factor_of_dvd {n d : ℕ} (hd : d ∣ n) (hm : d % 3 = 2) :
    ∃ p, SpecialPrime n p ∧ p ≤ d := by
  obtain ⟨p, hp, hpd, hmp⟩ := special_factor d hm
  exact ⟨p, ⟨hp, hpd.trans hd, hmp⟩, Nat.le_of_dvd (by omega) hpd⟩

theorem odd_of_not_typeI {n : ℕ} (h : ¬ TypeI n) : Odd n := by
  have h2 : ¬ 2 ∣ n := fun hd => h ⟨2, Nat.prime_two, hd, rfl⟩
  exact ⟨n / 2, by omega⟩

theorem TypeIII.divisors {n : ℕ} (h : TypeIII n) (d : ℕ) (hd : d ∣ n) :
    d % 6 = 1 := by
  have h2 : ¬ 2 ∣ d := fun h2 => h.1 ⟨2, Nat.prime_two, h2.trans hd, rfl⟩
  have h3 : ¬ 3 ∣ d := fun h3 => h.2 (h3.trans hd)
  have hne : d % 3 ≠ 2 := by
    intro hm
    obtain ⟨p, hp, _⟩ := special_factor_of_dvd hd hm
    exact h.1 ⟨p, hp⟩
  omega

theorem TypeIII.rem {n : ℕ} (h : TypeIII n) {d : ℕ} (hd : d ∣ n) :
    d % 3 = 1 := by
  have := h.divisors _ hd
  omega

theorem typeI_count {n p : ℕ} (hp : SpecialPrime n p) :
    3 * (n / p * ((p + 1) / 3)) = n + n / p := by
  have hm := hp.2.2
  calc
    _ = n / p * (3 * ((p + 1) / 3)) := by rw [mul_left_comm]
    _ = n / p * (p + 1) := by rw [show 3 * ((p + 1) / 3) = p + 1 by omega]
    _ = _ := by rw [mul_add, Nat.div_mul_cancel hp.2.1, mul_one]

theorem typeI_numerical_bound {n p a d : ℕ} (hp : SpecialPrime n p) (hle : p ≤ d)
    (hd : 3 * a * d ≤ (d + 1) * n) :
    a ≤ n / p * ((p + 1) / 3) := by
  have h : 3 * a ≤ n + n / p := by
    by_cases ha : 3 * a ≤ n
    · exact ha.trans (Nat.le_add_right _ _)
    have hb : (3 * a - n) * d ≤ n := by
      rw [Nat.sub_mul]
      rw [add_mul, one_mul, mul_comm d n] at hd
      omega
    have ha' := (Nat.le_div_iff_mul_le hp.1.pos).mpr
      ((Nat.mul_le_mul_left (3 * a - n) hle).trans hb)
    omega
  rw [← typeI_count hp] at h
  omega

/-- Enlarging a cyclic quotient (in divisibility order) can only improve
the rounded-down middle-third bound. -/
theorem quotient_bound {q m n : ℕ} (hq : q ∣ m) (hm : m ∣ n) :
    n / q * (q / 3) ≤ n / m * (m / 3) := by
  by_cases hz : m = 0
  · simp [hz] at hm
    simp [hm]
  have hp : 0 < q := Nat.pos_of_dvd_of_pos hq (Nat.pos_of_ne_zero hz)
  have hnq : n / q = n / m * (m / q) := by
    apply Nat.eq_of_mul_eq_mul_right hp
    rw [Nat.div_mul_cancel (hq.trans hm), mul_assoc, Nat.div_mul_cancel hq,
        Nat.div_mul_cancel hm]
  rw [hnq, mul_assoc]
  apply Nat.mul_le_mul_left
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ (Nat.div_mul_le_self q 3)).trans_eq (Nat.div_mul_cancel hq)

end WeakSum
end

/- TypeIII -/
section
/-!
# Bound for weakly sum-free sets containing a double

If both `x` and `x + x` belong to the set, remove only `x + x`. In each
coset of the subgroup generated by `x`, the remaining points and their
translates by `x` and `x + x` are pairwise disjoint. Round down *before*
adding the bounds for the different cosets.
-/

namespace WeakSum

variable {G : Type*} [AddCommGroup G] [Fintype G] {A : Finset G}

/-- Three translates of one slice fit inside its original coset. -/
private theorem Weak.slice_bound (h : Weak A) {x : G} (hx : x ∈ A) (hxx : x + x ∈ A)
    (H : AddSubgroup G) (hX : x ∈ H) (g : G) (S : Finset G)
    (hS : ∀ a ∈ S, a ∈ A ∧ a ≠ x + x) (hg : ∀ a ∈ S, -g + a ∈ H) :
    3 * S.card ≤ Nat.card H := by
  classical
  let T := S.image (fun a => a + x)
  let U := S.image (fun a => a + (x + x))
  have sep (a : G) (ha : a ∈ S) (hb : a + x ∈ S) : False :=
    (hS _ hb).2 (congrArg (· + x) (h (hS a ha).1 hx (hS _ hb).1))
  have hST : Disjoint S T := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha ht
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
    exact sep b hb ha
  have hU : Disjoint (S ∪ T) U := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
    rcases Finset.mem_union.mp ha with hs | ht
    · exact (hS b hb).2 (h (hS b hb).1 hxx (hS _ hs).1)
    · obtain ⟨c, hc, he⟩ := Finset.mem_image.mp ht
      rw [← add_assoc] at he
      exact sep b hb ((add_right_cancel he) ▸ hc)
  have hsub : ∀ a ∈ S ∪ T ∪ U, -g + a ∈ H := by
    intro a ha
    rcases Finset.mem_union.mp ha with hst | hu
    · rcases Finset.mem_union.mp hst with hs | ht
      · exact hg a hs
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht
        rw [← add_assoc]
        exact H.add_mem (hg b hb) hX
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hu
      rw [← add_assoc]
      exact H.add_mem (hg b hb) (H.add_mem hX hX)
  let f : ↥(S ∪ T ∪ U : Finset G) → H := fun a => ⟨-g + a.val, hsub _ a.property⟩
  have hf : Function.Injective f := by
    intro a b e
    exact Subtype.ext (add_left_cancel (congrArg (fun y : H => y.val) e))
  have hsize : (S ∪ T ∪ U).card ≤ Nat.card H := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using Fintype.card_le_of_injective f hf
  have hTcard : T.card = S.card := Finset.card_image_of_injective _ (fun _ _ => add_right_cancel)
  have hUcard : U.card = S.card := Finset.card_image_of_injective _ (fun _ _ => add_right_cancel)
  rw [Finset.card_union_of_disjoint hU, Finset.card_union_of_disjoint hST, hTcard, hUcard] at hsize
  omega

/-- After deleting 2x, each coset of ⟨x⟩ contains exactly t points. -/
def Balanced (A : Finset G) (x : G) (t : ℕ) : Prop :=
  ∀ q : G ⧸ AddSubgroup.zmultiples x, ∃ S : Finset G,
    (∀ a, a ∈ S ↔ a ∈ A ∧ a ≠ x + x ∧ QuotientAddGroup.mk' (AddSubgroup.zmultiples x) a = q) ∧
    S.card = t

/-- Round in each coset before summing. Equality requires every coset
to attain the individual bound. -/
theorem Weak.packing (h : Weak A) {x : G} (hx : x ∈ A) (hxx : x + x ∈ A) :
    A.card ≤ (Fintype.card G / addOrderOf x) * (addOrderOf x / 3) + 1 ∧
    (A.card = (Fintype.card G / addOrderOf x) * (addOrderOf x / 3) + 1 →
      Balanced A x (addOrderOf x / 3)) := by
  classical
  let B := A.erase (x + x)
  let H := AddSubgroup.zmultiples x
  let d := addOrderOf x
  have hH : Nat.card H = d := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_zmultiples
  have hX : x ∈ H := AddSubgroup.mem_zmultiples x
  let p : G → G ⧸ H := QuotientAddGroup.mk
  let C (q : G ⧸ H) := B.filter fun a => p a = q
  have hsize : ∀ q ∈ (Finset.univ : Finset (G ⧸ H)), (C q).card ≤ d / 3 := by
    intro q _
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective q
    let S := C (g : G ⧸ H)
    have hS (a : G) (ha : a ∈ S) : a ∈ A ∧ a ≠ x + x :=
      (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).symm
    have hg (a : G) (ha : a ∈ S) : -g + a ∈ H :=
      QuotientAddGroup.eq.mp (Finset.mem_filter.mp ha).2.symm
    have hc := h.slice_bound hx hxx H hX g S hS hg
    rw [hH] at hc
    change S.card ≤ d / 3
    omega
  have hQ : Fintype.card (G ⧸ H) = Fintype.card G / d := by
    have hh := H.card_eq_card_quotient_mul_card_addSubgroup
    rw [hH, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hh
    rw [hh, Nat.mul_div_cancel _ (show 0 < d from addOrderOf_pos x)]
  have hl : ∑ q : G ⧸ H, (C q).card = A.card - 1 := by
    have hs : B.card = ∑ q : G ⧸ H, (B.filter fun a => p a = q).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    exact hs.symm.trans (Finset.card_erase_of_mem hxx)
  have hr : (∑ _q : G ⧸ H, d / 3) = Fintype.card G / d * (d / 3) := by
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hQ]
  constructor
  · have hb := Finset.sum_le_sum hsize
    rw [hl, hr] at hb
    change A.card ≤ (Fintype.card G / d) * (d / 3) + 1
    omega
  · intro he q
    change A.card = Fintype.card G / d * (d / 3) + 1 at he
    have eq := (Finset.sum_eq_sum_iff_of_le hsize).mp
      (by rw [hl, hr, he, Nat.add_sub_cancel])
    refine ⟨C q, ?_, eq q (Finset.mem_univ _)⟩
    intro a
    change a ∈ B.filter (fun a => p a = q) ↔ a ∈ A ∧ a ≠ x + x ∧ p a = q
    rw [Finset.mem_filter, show B = A.erase (x + x) from rfl, Finset.mem_erase]
    exact ⟨fun h => ⟨h.1.2, h.1.1, h.2⟩, fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩⟩

theorem Weak.order_bound (h : Weak A) {x : G} (hx : x ∈ A) (hxx : x + x ∈ A) :
    A.card ≤ (Fintype.card G / addOrderOf x) * (addOrderOf x / 3) + 1 :=
  (h.packing hx hxx).1

/-- The exponent bound holds for every finite abelian group whenever the set
is weakly sum-free but fails to be sum-free. -/
theorem Weak.nonStrong_bound (h : Weak A) (hn : ¬ Strong A) :
    A.card ≤ (Fintype.card G / AddMonoid.exponent G) * (AddMonoid.exponent G / 3) + 1 := by
  obtain ⟨x, hx, hxx⟩ := h.has_double hn
  exact (h.order_bound hx hxx).trans (Nat.add_le_add_right
    (quotient_bound (AddMonoid.addOrder_dvd_exponent x) AddGroup.exponent_dvd_card) 1)

end WeakSum
end

/- Structure -/
section
/-!
# Splitting off a cyclic factor of order equal to the exponent

Let C be generated by an element of maximal order. Enlarge a subgroup H
disjoint from C as far as possible. If H + C misses a point y, subtracting
a suitable multiple of the generator of C from y gives a new direction
along which H can be enlarged without meeting C. This yields the splitting,
a quotient of the required order, and the small-index classification.
-/

namespace WeakSum

open AddSubgroup

section Splitting

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- In a finite group every integral multiple is a natural multiple. -/
private theorem natural_multiple {g x : G} (hx : x ∈ zmultiples g) :
    ∃ i : ℕ, i • g = x := by
  exact mem_multiples_iff_mem_zmultiples.mpr hx

/-- If a subgroup of a finite group is maximal among those disjoint
from C, enlarging it strictly forces a nonzero intersection. -/
private theorem maximal_avoiding (C : AddSubgroup G) :
    ∃ H : AddSubgroup G, Disjoint H C ∧
      ∀ K : AddSubgroup G, H ≤ K → Disjoint K C → K ≤ H := by
  classical
  let : Finite (AddSubgroup G) := Finite.of_injective
    (fun H : AddSubgroup G => (H : Set G)) SetLike.coe_injective
  let : Fintype (AddSubgroup G) := Fintype.ofFinite _
  let T := Finset.univ.filter (fun K : AddSubgroup G => Disjoint K C)
  have hT : T.Nonempty := ⟨⊥, by simp [T]⟩
  obtain ⟨H, hH, best⟩ := T.exists_max_image (fun K => Nat.card K) hT
  refine ⟨H, (Finset.mem_filter.mp hH).2, ?_⟩
  intro K hle hdis
  have hK : K ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdis⟩
  exact (AddSubgroup.eq_of_le_of_card_ge hle (best K hK)).ge

omit [Finite G] in
/-- The order of the class modulo L detects exactly the multiples lying in L. -/
private theorem multiple_mem_iff (L : AddSubgroup G) (y : G) (t : ℕ) :
    t • y ∈ L ↔ addOrderOf (QuotientAddGroup.mk' L y) ∣ t := by
  rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff]

/-- For m the order modulo H + C, the C-coordinate of m y is divisible by m.
Subtract the corresponding multiple of g from y. -/
private theorem adjust_generator (g y : G) (hg : addOrderOf g = AddMonoid.exponent G)
    (H : AddSubgroup G) (hd : Disjoint H (zmultiples g)) :
    let L := H ⊔ zmultiples g
    ∃ z : G, y - z ∈ zmultiples g ∧ addOrderOf (QuotientAddGroup.mk' L y) • z ∈ H := by
  intro L
  let m := addOrderOf (QuotientAddGroup.mk' L y)
  have hmy : m • y ∈ L := (multiple_mem_iff L y m).mpr (dvd_refl m)
  obtain ⟨b, hb, c, hc, hbc⟩ := AddSubgroup.mem_sup.mp hmy
  obtain ⟨a, rfl⟩ := natural_multiple hc
  have hdiv : m ∣ addOrderOf g := by
    apply (multiple_mem_iff L y _).mp
    rw [hg, AddMonoid.exponent_nsmul_eq_zero]
    exact L.zero_mem
  obtain ⟨s, hs⟩ := hdiv
  have hspos : 0 < s := Nat.pos_of_ne_zero fun h => by
    have hn := addOrderOf_pos g
    rw [hs, h, Nat.mul_zero] at hn
    exact (lt_irrefl _) hn
  have hann : s • b + (s*a) • g = 0 := by
    rw [Nat.mul_comm s a, mul_nsmul, ← nsmul_add, hbc, ← mul_nsmul, ← hs,
      hg, AddMonoid.exponent_nsmul_eq_zero]
  have hh : (s*a) • g ∈ H := by
    have hneg : (s*a) • g = -(s • b) := eq_neg_of_add_eq_zero_right hann
    rw [hneg]
    exact H.neg_mem (H.nsmul_mem hb _)
  have hzero := AddSubgroup.disjoint_def.mp hd hh
    ((zmultiples g).nsmul_mem (mem_zmultiples g) (s*a))
  have hma : m ∣ a := by
    have hsa := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hzero
    rw [hs, Nat.mul_comm m s] at hsa
    exact (Nat.mul_dvd_mul_iff_left hspos).mp hsa
  obtain ⟨k, hk⟩ := hma
  refine ⟨y - k • g, ?_, ?_⟩
  · rw [sub_sub_cancel]
    exact (zmultiples g).nsmul_mem (mem_zmultiples g) k
  · change m • (y - k • g) ∈ H
    rw [nsmul_sub, ← mul_nsmul, Nat.mul_comm k m, ← hk, ← hbc, add_sub_cancel_right]
    exact hb

/-- The maximal disjoint subgroup is a complement of the cyclic subgroup. -/
private theorem maximal_order_complement (g : G) (hg : addOrderOf g = AddMonoid.exponent G) :
    ∃ H : AddSubgroup G, Disjoint H (zmultiples g) ∧ H ⊔ zmultiples g = ⊤ := by
  obtain ⟨H, hd, hmax⟩ := maximal_avoiding (zmultiples g)
  refine ⟨H, hd, top_unique ?_⟩
  intro y _
  let L := H ⊔ zmultiples g
  have hH : H ≤ L := le_sup_left
  have hC : zmultiples g ≤ L := le_sup_right
  obtain ⟨z, hyz, hmz⟩ := adjust_generator g y hg H hd
  have enlarged : Disjoint (H ⊔ zmultiples z) (zmultiples g) := by
    refine AddSubgroup.disjoint_def.mpr ?_
    intro x hx hxc
    obtain ⟨b, hb, d, hdz, hbd⟩ := AddSubgroup.mem_sup.mp hx
    obtain ⟨a, rfl⟩ := natural_multiple hdz
    have haz : a • z ∈ L := by
      have hin := L.sub_mem (hC hxc) (hH hb)
      rw [← hbd, add_sub_cancel_left] at hin
      exact hin
    have hay : a • y ∈ L := by
      have hin := L.add_mem (L.nsmul_mem (hC hyz) a) haz
      rw [nsmul_sub, sub_add_cancel] at hin
      exact hin
    obtain ⟨k, hk⟩ := (multiple_mem_iff L y a).mp hay
    have haz' : a • z ∈ H := by
      rw [hk, mul_nsmul]
      exact H.nsmul_mem hmz k
    exact AddSubgroup.disjoint_def.mp hd (hbd ▸ H.add_mem hb haz') hxc
  have hz : z ∈ H := hmax _ le_sup_left enlarged
    (AddSubgroup.mem_sup_right (mem_zmultiples z))
  have hy := L.add_mem (hC hyz) (hH hz)
  rwa [sub_add_cancel] at hy

omit [Finite G] in
/-- Addition identifies complementary subgroups with the original group. -/
private theorem sum_equiv (H C : AddSubgroup G) (hd : Disjoint H C) (hs : H ⊔ C = ⊤) :
    Nonempty (G ≃+ H × C) := by
  let f : H × C →+ G :=
    { toFun := fun p => (p.1 : G) + (p.2 : G)
      map_zero' := by simp
      map_add' := by
        intro p q
        change ((p.1 : G) + q.1) + ((p.2 : G) + q.2) =
          ((p.1 : G) + p.2) + ((q.1 : G) + q.2)
        abel }
  have hi : Function.Injective f := by
    intro p q hpq
    change (p.1 : G) + p.2 = (q.1 : G) + q.2 at hpq
    have diff : (p.1 : G) - q.1 = (q.2 : G) - p.2 := by
      calc
        _ = ((p.1 : G) + p.2) - ((q.1 : G) + p.2) := by abel
        _ = _ := by rw [hpq]; abel
    have hc : (p.1 : G) - q.1 ∈ C := by rw [diff]; exact C.sub_mem q.2.property p.2.property
    have eq := AddSubgroup.disjoint_def.mp hd (H.sub_mem p.1.property q.1.property) hc
    refine Prod.ext (Subtype.ext (sub_eq_zero.mp eq)) (Subtype.ext ?_)
    exact (sub_eq_zero.mp (diff.symm.trans eq)).symm
  have hsur : Function.Surjective f := by
    intro y
    have hy : y ∈ H ⊔ C := by rw [hs]; exact AddSubgroup.mem_top _
    obtain ⟨x, hx, z, hz, h⟩ := AddSubgroup.mem_sup.mp hy
    exact ⟨(⟨x, hx⟩, ⟨z, hz⟩), h⟩
  exact ⟨(AddEquiv.ofBijective f ⟨hi, hsur⟩).symm⟩

end Splitting

/-- A finite abelian group splits off a cyclic direct factor of order its exponent. -/
theorem exists_exponent_factor (G : Type*) [AddCommGroup G] [Finite G] :
    ∃ H : AddSubgroup G, Nonempty (G ≃+ H × ZMod (AddMonoid.exponent G)) := by
  obtain ⟨g, hg⟩ := AddMonoid.exists_addOrderOf_eq_exponent
    (AddMonoid.ExponentExists.of_finite (G := G))
  obtain ⟨H, hd, hs⟩ := maximal_order_complement g hg
  obtain ⟨e⟩ := sum_equiv H _ hd hs
  have he : Nat.card (zmultiples g) = AddMonoid.exponent G := by
    rw [Nat.card_zmultiples, hg]
  have eC : Nonempty (zmultiples g ≃+ ZMod (AddMonoid.exponent G)) := by
    rw [← he]
    exact ⟨(zmodAddCyclicAddEquiv inferInstance).symm⟩
  obtain ⟨c⟩ := eC
  exact ⟨H, ⟨e.trans ((AddEquiv.refl H).prodCongr c)⟩⟩

/-- The exponent occurs as the order of a cyclic quotient. -/
theorem exists_surjective_exponent (G : Type*) [AddCommGroup G] [Fintype G] :
    ∃ f : G →+ ZMod (AddMonoid.exponent G), Function.Surjective f := by
  obtain ⟨H, ⟨e⟩⟩ := exists_exponent_factor G
  refine ⟨(AddMonoidHom.snd H _).comp e.toAddMonoidHom, ?_⟩
  intro x
  refine ⟨e.symm (0, x), ?_⟩
  change (e (e.symm (0, x))).2 = x
  rw [e.apply_symm_apply]

/-- A cyclic quotient exists for every divisor of the exponent. -/
theorem exists_surjective_dvd_exponent (G : Type*) [AddCommGroup G] [Fintype G]
    {d : ℕ} (hd : d ∣ AddMonoid.exponent G) :
    ∃ f : G →+ ZMod d, Function.Surjective f := by
  obtain ⟨φ, hφ⟩ := exists_surjective_exponent G
  exact ⟨(ZMod.castHom hd (ZMod d)).toAddMonoidHom.comp φ,
    (ZMod.castHom_surjective hd).comp hφ⟩

/-- Cauchy's theorem transfers every prime divisor of the group order
to a prime divisor of its exponent. -/
theorem prime_dvd_exponent (G : Type*) [AddCommGroup G] [Fintype G]
    {p : ℕ} (hp : p.Prime) (hd : p ∣ Fintype.card G) :
    p ∣ AddMonoid.exponent G := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := exists_prime_addOrderOf_dvd_card p hd
  exact hg ▸ AddMonoid.addOrder_dvd_exponent g

/-- Every prime divisor of the order occurs as a cyclic quotient order. -/
theorem exists_surjective_prime (G : Type*) [AddCommGroup G] [Fintype G]
    {p : ℕ} (hp : p.Prime) (hd : p ∣ Fintype.card G) :
    ∃ f : G →+ ZMod p, Function.Surjective f :=
  exists_surjective_dvd_exponent G (prime_dvd_exponent G hp hd)

/-- In an odd-order group of order at most three times its exponent, the complement
has order one or three. In the latter case the exponent must be a multiple of three. -/
theorem small_index_classification (G : Type*) [AddCommGroup G] [Fintype G]
    (h3 : 3 ∣ Fintype.card G) (ho : Odd (Fintype.card G))
    (hi : Fintype.card G ≤ 3 * AddMonoid.exponent G) :
    (∃ k : ℕ, 0 < k ∧ 3 ∣ k ∧ Nonempty (G ≃+ ZMod k)) ∨
      ∃ k : ℕ, 0 < k ∧ 3 ∣ k ∧ Nonempty (G ≃+ ZMod 3 × ZMod k) := by
  obtain ⟨H, ⟨e⟩⟩ := exists_exponent_factor G
  let n := AddMonoid.exponent G
  have hn : 0 < n := Nat.pos_of_ne_zero AddMonoid.exponent_ne_zero_of_finite
  have hc : Fintype.card G = Nat.card H * n := by
    have h : Nat.card G = Nat.card (H × ZMod n) := Nat.card_congr e.toEquiv
    rw [Nat.card_eq_fintype_card (α := G), Nat.card_prod, Nat.card_zmod] at h
    exact h
  have hh : Nat.card H ≤ 3 :=
    Nat.le_of_mul_le_mul_right (hc.symm.le.trans hi) hn
  have casesH : Nat.card H = 1 ∨ Nat.card H = 3 := by
    have hp : 0 < Nat.card H := Nat.card_pos
    have heven : Nat.card H ≠ 2 := by
      intro h2
      rw [h2] at hc
      obtain ⟨t, ht⟩ := ho
      omega
    omega
  rcases casesH with h1 | hthree
  · rw [h1, one_mul] at hc
    have he : AddMonoid.exponent G = Nat.card G :=
      hc.symm.trans Nat.card_eq_fintype_card.symm
    have hcyc := IsAddCyclic.of_exponent_eq_card he
    exact Or.inl ⟨Fintype.card G, Fintype.card_pos, h3,
      by rw [← Nat.card_eq_fintype_card]; exact ⟨(zmodAddCyclicAddEquiv hcyc).symm⟩⟩
  · have eH : Nonempty (H ≃+ ZMod 3) := by
      have hcyc := isAddCyclic_of_prime_card hthree
      rw [← hthree]
      exact ⟨(zmodAddCyclicAddEquiv hcyc).symm⟩
    obtain ⟨f⟩ := eH
    let F : G ≃+ ZMod 3 × ZMod n := e.trans (f.prodCongr (AddEquiv.refl _))
    have hdiv : 3 ∣ n := prime_dvd_exponent G Nat.prime_three h3
    exact Or.inr ⟨n, hn, hdiv, ⟨F⟩⟩

end WeakSum
end

/- Lower -/
section
/-!
The closed middle third of a cyclic group of order 3q is weakly sum-free.
On taking the product with a group of order three, remove the zero entry
from both endpoint fibres. The only sums returning to the middle third
have identical endpoints as summands. On those fibres, distinct nonzero
entries sum to the missing zero.
-/

namespace WeakSum

section Lower
variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
variable {k : ℕ} [NeZero k]

private theorem lower_transfer (e : G ≃+ H) {m : ℕ} (A : Finset H)
    (hw : Weak A) (hc : A.card = m) :
    ∃ B : Finset G, Weak B ∧ B.card = m := by
  refine ⟨A.map e.symm.toEquiv.toEmbedding, ?_, by rw [Finset.card_map, hc]⟩
  intro x y hx hy hxy
  rw [Finset.mem_map_equiv] at hx hy hxy
  change e x ∈ A at hx
  change e y ∈ A at hy
  change e (x + y) ∈ A at hxy
  rw [map_add] at hxy
  exact e.injective (hw hx hy hxy)

private def modBand (k start len : ℕ) : Finset (ZMod k) :=
  (Finset.range len).image fun i => ((start + i : ℕ) : ZMod k)

omit [NeZero k] in
private theorem modBand_card {start len : ℕ} (hb : start + len ≤ k) :
    (modBand k start len).card = len := by
  unfold modBand
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro i hi j hj hij
  have hi' : i < len := Finset.mem_range.mp hi
  have hj' : j < len := Finset.mem_range.mp hj
  have h1 : start + i < k := by omega
  have h2 : start + j < k := by omega
  have hv := congrArg ZMod.val hij
  change ((start + i : ℕ) : ZMod k).val = ((start + j : ℕ) : ZMod k).val at hv
  rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv
  omega

private theorem mem_modBand {start len : ℕ} (hb : start + len ≤ k) (x : ZMod k) :
    x ∈ modBand k start len ↔ start ≤ x.val ∧ x.val < start + len := by
  simp only [modBand, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [ZMod.val_natCast_of_lt (show start + i < k by omega)]
    omega
  · intro hx
    refine ⟨x.val - start, by omega, ?_⟩
    rw [Nat.add_sub_of_le hx.1, ZMod.natCast_zmod_val]

private def middleThird (k : ℕ) : Finset (ZMod k) :=
  modBand k (k / 3) (k / 3 + 1)

private theorem middleThird_card :
    (middleThird k).card = k / 3 + 1 := by
  have hpos := NeZero.pos k
  exact modBand_card (by omega)

private theorem mem_middleThird (x : ZMod k) :
    x ∈ middleThird k ↔ k / 3 ≤ x.val ∧ x.val ≤ 2 * (k / 3) := by
  have hpos := NeZero.pos k
  unfold middleThird
  rw [mem_modBand (k := k) (start := k / 3) (len := k / 3 + 1) (by omega)]
  omega

private theorem middleThird_sum (hk : 3 ∣ k) {x y : ZMod k}
    (hx : x ∈ middleThird k) (hy : y ∈ middleThird k)
    (hxy : x + y ∈ middleThird k) :
    x = y ∧ (x.val = k / 3 ∨ x.val = 2 * (k / 3)) ∧
      ((x + y).val = k / 3 ∨ (x + y).val = 2 * (k / 3)) := by
  rw [mem_middleThird] at hx hy hxy
  have hmul : 3 * (k / 3) = k := Nat.mul_div_cancel' hk
  have hint : x.val + y.val = (x + y).val ∨ x.val + y.val = (x + y).val + k := by
    rcases lt_or_ge (x.val + y.val) k with h | h
    · exact .inl (ZMod.val_add_of_lt h).symm
    · exact .inr (ZMod.val_add_val_of_le h)
  exact ⟨ZMod.val_injective k (by omega), by omega, by omega⟩

/-- The cyclic construction has one point beyond the ordinary middle third. -/
theorem lower_cyclic (e : G ≃+ ZMod k) (hk : 3 ∣ k) :
    ∃ A : Finset G, Weak A ∧ A.card = k / 3 + 1 := by
  refine lower_transfer e (middleThird k) ?_ (middleThird_card (k := k))
  intro x y hx hy hxy
  exact (middleThird_sum hk hx hy hxy).1

/-- All three copies of the strict interior, and two copies of each endpoint. -/
theorem lower_product (e : G ≃+ ZMod 3 × ZMod k) (hk : 3 ∣ k) :
    ∃ A : Finset G, Weak A ∧ A.card = k + 1 := by
  have hpos := NeZero.pos k
  have hmul : 3 * (k / 3) = k := Nat.mul_div_cancel' hk
  let l : ZMod k := ↑(k / 3)
  let u : ZMod k := ↑(2 * (k / 3))
  have hl : l.val = k / 3 := ZMod.val_natCast_of_lt (by omega)
  have hu : u.val = 2 * (k / 3) := ZMod.val_natCast_of_lt (by omega)
  let P := (Finset.univ : Finset (ZMod 3)) ×ˢ middleThird k
  let A := (P.erase (0, l)).erase (0, u)
  refine lower_transfer e A ?_ ?_
  · have parts (x : ZMod 3 × ZMod k) (hx : x ∈ A) :
        x.2 ∈ middleThird k ∧ (x.2.val = k / 3 ∨ x.2.val = 2 * (k / 3) → x.1 ≠ 0) := by
      obtain ⟨hxu, hx⟩ := Finset.mem_erase.mp hx
      obtain ⟨hxl, hx⟩ := Finset.mem_erase.mp hx
      refine ⟨(Finset.mem_product.mp hx).2, ?_⟩
      intro hx hzero
      rcases hx with he | he
      · exact hxl (Prod.ext hzero (ZMod.val_injective k (he.trans hl.symm)))
      · exact hxu (Prod.ext hzero (ZMod.val_injective k (he.trans hu.symm)))
    intro x y hx hy hxy
    obtain ⟨hx, nx⟩ := parts x hx
    obtain ⟨hy, ny⟩ := parts y hy
    obtain ⟨hxy, nxy⟩ := parts (x + y) hxy
    obtain ⟨eq, a, b⟩ := middleThird_sum hk hx hy hxy
    have h3 : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 → a + b ≠ 0 → a = b := by decide
    exact Prod.ext (h3 x.1 y.1 (nx a) (ny (by rwa [← eq])) (nxy b)) eq
  · have hlP : (0, l) ∈ P :=
      Finset.mem_product.mpr ⟨Finset.mem_univ _, (mem_middleThird l).mpr (by omega)⟩
    have huP : (0, u) ∈ P.erase (0, l) := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_product.mpr
        ⟨Finset.mem_univ _, (mem_middleThird u).mpr (by omega)⟩⟩
      intro h
      have he : u = l := congrArg Prod.snd h
      rw [he] at hu
      omega
    have hp : P.card = 3 * (k / 3 + 1) := by
      unfold P
      rw [Finset.card_product, Finset.card_univ, ZMod.card, middleThird_card]
    unfold A
    rw [Finset.card_erase_of_mem huP, Finset.card_erase_of_mem hlP, hp]
    omega

omit [NeZero k] in
private theorem lower_fibre_equiv (f : G →+ ZMod k) (hf : Function.Surjective f) :
    ∃ e : G ≃ f.ker × ZMod k, ∀ x, (e x).2 = f x := by
  classical
  let g := Function.surjInv hf
  have hg (y : ZMod k) : f (g y) = y := Function.surjInv_eq hf y
  let e : G ≃ f.ker × ZMod k :=
    { toFun := fun x => (⟨x - g (f x), by
        rw [AddMonoidHom.mem_ker, map_sub, hg, sub_self]⟩, f x)
      invFun := fun p => p.1.val + g p.2
      left_inv := fun x => sub_add_cancel x (g (f x))
      right_inv := by
        rintro ⟨a, y⟩
        have ha : f a.val = 0 := a.property
        have h : f (a.val + g y) = y := by rw [map_add, ha, hg, zero_add]
        apply Prod.ext
        · apply Subtype.ext
          change a.val + g y - g (f (a.val + g y)) = a.val
          rw [h, add_sub_cancel_right]
        · exact h }
  exact ⟨e, fun x => rfl⟩

omit [NeZero k] in
private theorem lower_card_eq (f : G →+ ZMod k) (hf : Function.Surjective f) :
    Nat.card G = Nat.card f.ker * k := by
  obtain ⟨e, _⟩ := lower_fibre_equiv f hf
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod]

/-- A set of entire fibres in a finite group has product cardinality. -/
private theorem fullFibres [Finite G] (f : G →+ ZMod k) (hf : Function.Surjective f)
    (I : Finset (ZMod k)) :
    ∃ B : Finset G, (∀ x, x ∈ B ↔ f x ∈ I) ∧ B.card = Nat.card G / k * I.card := by
  classical
  obtain ⟨e, he⟩ := lower_fibre_equiv f hf
  let _ := Fintype.ofFinite f.ker
  have hc : Nat.card G / k = Fintype.card f.ker := by
    rw [lower_card_eq f hf, Nat.mul_div_cancel _ (NeZero.pos k), Nat.card_eq_fintype_card]
  refine ⟨((Finset.univ : Finset f.ker) ×ˢ I).map e.symm.toEmbedding, ?_, ?_⟩
  · intro x
    rw [Finset.mem_map_equiv, Finset.mem_product, and_iff_right (Finset.mem_univ _)]
    change (e x).2 ∈ I ↔ f x ∈ I
    rw [he]
  · rw [Finset.card_map, Finset.card_product, Finset.card_univ, hc]

/-- Lift the open middle third of a cyclic quotient. This lower bound works
for any positive quotient order, with no primality assumption. -/
theorem lower_strong [Finite G] (f : G →+ ZMod k) (hf : Function.Surjective f) :
    ∃ A : Finset G, Strong A ∧ A.card = Nat.card G / k * ((k + 1) / 3) := by
  let a := k / 3 + 1
  let b := (k + 1) / 3
  have hpos := NeZero.pos k
  have hb : a + b ≤ k := by unfold a b; omega
  obtain ⟨A, hA, hc⟩ := fullFibres f hf (modBand k a b)
  refine ⟨A, ?_, by rw [hc, modBand_card hb]⟩
  intro x y hx hy hxy
  have hx' := (mem_modBand hb _).mp ((hA _).mp hx)
  have hy' := (mem_modBand hb _).mp ((hA _).mp hy)
  have hz := (mem_modBand hb _).mp ((hA _).mp hxy)
  rw [map_add] at hz
  unfold a b at hx' hy' hz
  rcases lt_or_ge ((f x).val + (f y).val) k with h | h
  · rw [ZMod.val_add_of_lt h] at hz
    omega
  · have := ZMod.val_add_val_of_le h
    omega

theorem lower_typeII [Finite G] (f : G →+ ZMod k) (hf : Function.Surjective f)
    (hk : k % 3 = 0) :
    ∃ A : Finset G, Strong A ∧ A.card = Nat.card G / 3 := by
  obtain ⟨A, hA, hc⟩ := lower_strong f hf
  have hd : k ∣ Nat.card G := ⟨Nat.card f.ker, by rw [lower_card_eq f hf, Nat.mul_comm]⟩
  refine ⟨A, hA, ?_⟩
  have h : (Nat.card G / k * ((k + 1) / 3)) * 3 = Nat.card G := by
    rw [Nat.mul_assoc, show (k + 1) / 3 * 3 = k by omega, Nat.div_mul_cancel hd]
  omega

/-- For a quotient of order 3q+1 take the complete fibres indexed q+1,…,2q,
together with one element above q. Only a sum over q and q can return. -/
theorem lower_typeIII [Finite G] (f : G →+ ZMod k) (hf : Function.Surjective f)
    (hk : k % 3 = 1) :
    ∃ A : Finset G, Weak A ∧ A.card = Nat.card G / k * (k / 3) + 1 := by
  classical
  let l : ZMod k := ↑(k / 3)
  have hl : l.val = k / 3 := ZMod.val_natCast_of_lt (by omega)
  have hlm : l ∈ middleThird k := (mem_middleThird l).mpr (by omega)
  obtain ⟨a, ha⟩ := hf l
  obtain ⟨B, hB, hc⟩ := fullFibres f hf ((middleThird k).erase l)
  have han : a ∉ B := by
    rw [hB, ha]
    exact Finset.notMem_erase _ _
  refine ⟨insert a B, ?_, ?_⟩
  · have parts (x : G) (hx : x ∈ insert a B) :
        (k / 3 ≤ (f x).val ∧ (f x).val ≤ 2 * (k / 3)) ∧ ((f x).val = k / 3 → x = a) := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨by rw [ha]; exact (mem_middleThird _).mp hlm, fun _ => rfl⟩
      · obtain ⟨hneq, hmem⟩ := Finset.mem_erase.mp ((hB _).mp hx)
        exact ⟨(mem_middleThird _).mp hmem,
          fun h => (hneq (ZMod.val_injective k (h.trans hl.symm))).elim⟩
    intro x y hx hy hxy
    obtain ⟨hx', ex⟩ := parts x hx
    obtain ⟨hy', ey⟩ := parts y hy
    have hz := (parts _ hxy).1
    rw [map_add] at hz
    rcases lt_or_ge ((f x).val + (f y).val) k with h | h
    · rw [ZMod.val_add_of_lt h] at hz
      exact (ex (by omega)).trans (ey (by omega)).symm
    · have := ZMod.val_add_val_of_le h
      omega
  · rw [Finset.card_insert_of_notMem han, hc, Finset.card_erase_of_mem hlm,
      middleThird_card, Nat.add_sub_cancel]

end Lower

end WeakSum
end

/- Atom -/
section
/-!
# Isoperimetric subgroup for a small sumset

Choose a nonempty finite set X with A + X proper, minimizing the growth
in cardinality. Among the minimizers choose one of least cardinality and
translate it to contain zero. A complement argument and submodularity show
that every translate meeting X equals X. Thus X is a subgroup.
-/

open scoped Pointwise

namespace WeakSum

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- All the elements of a subgroup, as a finset of ambient elements. -/
noncomputable def subgroupFinset (H : AddSubgroup G) : Finset G := by
  classical
  exact (H : Set G).toFinset

@[simp] theorem mem_subgroupFinset {H : AddSubgroup G} {a : G} :
    a ∈ subgroupFinset H ↔ a ∈ H := by
  classical
  exact Set.mem_toFinset

@[simp] theorem card_subgroupFinset (H : AddSubgroup G) :
    (subgroupFinset H).card = Nat.card H := by
  classical
  unfold subgroupFinset
  rw [Set.toFinset_card]
  exact (Nat.card_eq_fintype_card (α := ↥(H : Set G))).symm

variable [DecidableEq G] {A B X : Finset G} {t : ℕ}

/-- A normalized smallest minimizer of the growth under addition of A. -/
private structure IsAtom (A X : Finset G) (t : ℕ) : Prop where
  zero : (0 : G) ∈ X
  proper : (A + X).card < Fintype.card G
  cost : (A + X).card = X.card + t
  minCost : ∀ Y : Finset G, Y.Nonempty → (A + Y).card < Fintype.card G →
    Y.card + t ≤ (A + Y).card
  minSize : ∀ Y : Finset G, Y.Nonempty → (A + Y).card < Fintype.card G →
    (A + Y).card = Y.card + t → X.card ≤ Y.card

private theorem choose_atom (ha : A.Nonempty) (hb : B.Nonempty)
    (hne : (A + B).card < Fintype.card G) :
    ∃ t X, IsAtom A X t := by
  classical
  let P : ℕ → Prop := fun r => ∃ Y : Finset G, Y.Nonempty ∧
    (A + Y).card < Fintype.card G ∧ (A + Y).card = Y.card + r
  have hp : ∃ r, P r := by
    refine ⟨(A + B).card - B.card, B, hb, hne, ?_⟩
    exact (Nat.add_sub_of_le (Finset.card_le_card_add_left ha)).symm
  let t := Nat.find hp
  have ht : P t := Nat.find_spec hp
  let Q : ℕ → Prop := fun m => ∃ Y : Finset G, Y.Nonempty ∧
    (A + Y).card < Fintype.card G ∧ (A + Y).card = Y.card + t ∧ Y.card = m
  have hq : ∃ m, Q m := by
    obtain ⟨Y, hy, hy', he⟩ := ht
    exact ⟨Y.card, Y, hy, hy', he, rfl⟩
  obtain ⟨Y, hy, hy', he, hm⟩ := Nat.find_spec hq
  obtain ⟨y, hyY⟩ := hy
  refine ⟨t, Y + {-y}, ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.mem_add.mpr ⟨y, hyY, -y, Finset.mem_singleton_self _, add_neg_cancel y⟩
  · rw [← add_assoc, Finset.card_add_singleton]
    exact hy'
  · rw [← add_assoc, Finset.card_add_singleton, Finset.card_add_singleton]
    exact he
  · intro Z hz hz'
    have hle : Z.card ≤ (A + Z).card := Finset.card_le_card_add_left ha
    have hmin : t ≤ (A + Z).card - Z.card :=
      Nat.find_min' hp ⟨Z, hz, hz', (Nat.add_sub_of_le hle).symm⟩
    omega
  · intro Z hz hz' he'
    rw [Finset.card_add_singleton, hm]
    exact Nat.find_min' hq ⟨Z, hz, hz', he', rfl⟩

/-- The negative complement is also a minimizer, so it cannot be smaller. -/
private theorem IsAtom.room (h : IsAtom A X t) :
    X.card + (A + X).card ≤ Fintype.card G := by
  let Y := -((A + X)ᶜ)
  have hcard : Y.card = Fintype.card G - (A + X).card := by
    unfold Y
    rw [Finset.card_neg, Finset.card_compl]
  have hY : Y.Nonempty := Finset.card_pos.mp (hcard.symm ▸ Nat.sub_pos_of_lt h.proper)
  have hsub : A + Y ⊆ (-X)ᶜ := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨c, hc, rfl⟩ := Finset.mem_neg.mp hb
    apply Finset.mem_compl.mpr
    intro he
    obtain ⟨x, hx, e⟩ := Finset.mem_neg.mp he
    apply (Finset.mem_compl.mp hc)
    refine Finset.mem_add.mpr ⟨a, ha, x, hx, ?_⟩
    calc
      a + x = (a + -c) + c + x := by abel
      _ = -x + c + x := by rw [← e]
      _ = c := by abel
  have hle := Finset.card_le_card hsub
  rw [Finset.card_compl, Finset.card_neg] at hle
  have hx : 0 < X.card := Finset.card_pos.mpr ⟨0, h.zero⟩
  have hy' : (A + Y).card < Fintype.card G := by
    have := h.proper
    omega
  have hlo := h.minCost Y hY hy'
  have hc := h.cost
  have hp := h.proper
  have heq : (A + Y).card = Y.card + t := by omega
  have := h.minSize Y hY hy' heq
  omega

/-- A translate that meets the atom has the same elements as the atom. -/
private theorem IsAtom.translate (h : IsAtom A X t) {g : G} (hg : g ∈ X) :
    X + {g} = X := by
  let Y := X + {g}
  have hy : Y.card = X.card := Finset.card_add_singleton _ _
  have hcost : (A + Y).card = (A + X).card := by
    unfold Y
    rw [← add_assoc, Finset.card_add_singleton]
  have hi : (X ∩ Y).Nonempty := by
    refine ⟨g, Finset.mem_inter.mpr ⟨hg, ?_⟩⟩
    exact Finset.mem_add.mpr ⟨0, h.zero, g, Finset.mem_singleton_self g, zero_add g⟩
  have hip : (A + (X ∩ Y)).card < Fintype.card G :=
    lt_of_le_of_lt (Finset.card_le_card (Finset.add_subset_add_left
      Finset.inter_subset_left)) h.proper
  have hmin := h.minCost _ hi hip
  have hsub : (A + (X ∩ Y)).card + (A + (X ∪ Y)).card ≤
      (A + X).card + (A + Y).card := by
    rw [Finset.add_union, ← Finset.card_inter_add_card_union (A + X) (A + Y)]
    exact Nat.add_le_add_right (Finset.card_le_card Finset.add_inter_subset) _
  have hr := h.room
  have ht := h.cost
  have hi' := Finset.card_pos.mpr hi
  have hup : (A + (X ∪ Y)).card < Fintype.card G := by omega
  have hmin' := h.minCost _ ⟨0, Finset.mem_union.mpr (.inl h.zero)⟩ hup
  have hu := Finset.card_inter_add_card_union X Y
  have heq : (A + (X ∩ Y)).card = (X ∩ Y).card + t := by omega
  have hs := h.minSize _ hi hip heq
  have hx : X ∩ Y = X := Finset.eq_of_subset_of_card_le Finset.inter_subset_left hs
  have hy' : X ∩ Y = Y := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
    (hy.trans_le hs)
  exact hy'.symm.trans hx

/-- Some subgroup grows no more under addition of A than B does. -/
theorem growth_subgroup (ha : A.Nonempty) (hb : B.Nonempty)
    (hne : (A + B).card < Fintype.card G) :
    ∃ H : AddSubgroup G,
      (A + subgroupFinset H).card < Fintype.card G ∧
      (A + subgroupFinset H).card + B.card ≤ (A + B).card + Nat.card H := by
  obtain ⟨t, X, h⟩ := choose_atom ha hb hne
  let H : AddSubgroup G :=
    { carrier := (X : Set G)
      zero_mem' := h.zero
      add_mem' := by
        intro a b h₁ h₂
        change a + b ∈ X
        rw [← h.translate h₂]
        exact Finset.add_mem_add h₁ (Finset.mem_singleton_self b)
      neg_mem' := by
        intro a h₁
        have hz : (0 : G) ∈ X + {a} := by rw [h.translate h₁]; exact h.zero
        obtain ⟨b, hb, c, hc, he⟩ := Finset.mem_add.mp hz
        rw [Finset.mem_singleton.mp hc] at he
        change -a ∈ X
        rw [← eq_neg_of_add_eq_zero_left he]
        exact hb }
  have hs : subgroupFinset H = X := by
    ext a
    exact mem_subgroupFinset
  have hc : Nat.card H = X.card := by rw [← card_subgroupFinset, hs]
  refine ⟨H, ?_⟩
  rw [hc, hs]
  have hm := h.minCost B hb hne
  have ht := h.cost
  exact ⟨h.proper, by omega⟩

/-- If doubling is small and does not cover G, some nontrivial subgroup has
growth under addition of A no larger than the growth of A itself. -/
theorem exists_atom (ha : A.Nonempty) (hne : (A + A).card < Fintype.card G)
    (hsmall : (A + A).card + 1 < 2 * A.card) :
    ∃ H : AddSubgroup G, 1 < Nat.card H ∧
      (A + subgroupFinset H).card < Fintype.card G ∧
      (A + subgroupFinset H).card + A.card ≤ (A + A).card + Nat.card H := by
  obtain ⟨H, hp, hc⟩ := growth_subgroup ha ha hne
  have hH : (subgroupFinset H).Nonempty := ⟨0, mem_subgroupFinset.mpr H.zero_mem⟩
  have hle : A.card ≤ (A + subgroupFinset H).card := Finset.card_le_card_add_right hH
  exact ⟨H, by omega, hp, hc⟩

end WeakSum
end

/- Descent -/
section
/-!
# Ordinary sum-free sets of density greater than one third

A small-growth subgroup permits descent to the quotient.  Fewer than one
coset's worth of points are missing from the occupied cosets.  A sum in
the quotient with a nonzero summand would force a full coset's worth of
missing points, by pairing elements of the two distinct cosets.
-/


open scoped Pointwise
open Finset
namespace WeakSum

universe u
variable {G : Type u} [AddCommGroup G] {A : Finset G}

/-- Even a single translate supplies the elementary half bound. -/
theorem Strong.half [Fintype G] (ha : Strong A) : 2 * A.card ≤ Fintype.card G := by
  classical
  by_cases h : A.Nonempty
  · obtain ⟨a, h⟩ := h
    let B := A.image (a + ·)
    have hd : Disjoint A B := by
      apply disjoint_left.mpr
      intro y hy hy'
      obtain ⟨b, hb, rfl⟩ := mem_image.mp hy'
      exact ha h hb hy
    have hb : B.card = A.card := card_image_of_injective _ (fun _ _ he => add_left_cancel he)
    have hc := card_le_univ (A ∪ B)
    rwa [card_union_of_disjoint hd, hb, ← two_mul] at hc
  · simp [not_nonempty_iff_eq_empty.mp h]

namespace Strong

private theorem lift_count [Finite G] (H : AddSubgroup G) [DecidableEq (G ⧸ H)] :
    A.card ≤ (A.image (QuotientAddGroup.mk' H)).card * Nat.card H := by
  classical
  let π := QuotientAddGroup.mk' H
  let C := A.image π
  have hr : ∀ c : ↥C, ∃ g : G, π g = (c : G ⧸ H) := fun c =>
    QuotientAddGroup.mk'_surjective H c
  choose r hr using hr
  let c : ↥A → ↥C := fun a => ⟨π a, mem_image_of_mem π a.property⟩
  have hd (a : ↥A) : (a : G) - r (c a) ∈ H := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change π ((a : G) - r (c a)) = 0
    rw [map_sub, hr]
    exact sub_self _
  let e : ↥A → ↥C × H := fun a => (c a, ⟨(a : G) - r (c a), hd a⟩)
  have hi : Function.Injective e := by
    intro a b he
    have hp : c a = c b := congrArg Prod.fst he
    have hq : (a : G) - r (c a) = (b : G) - r (c b) :=
      congrArg (fun p : ↥C × H => (p.2 : G)) he
    rw [hp] at hq
    exact Subtype.ext (sub_left_inj.mp hq)
  have h := Nat.card_le_card_of_injective e hi
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := ↥A),
    Nat.card_eq_fintype_card (α := ↥C), Fintype.card_coe, Fintype.card_coe] at h
  exact h

variable [Fintype G] [DecidableEq G]

private theorem outside (ha : Strong A) (H : AddSubgroup G)
    (hs : Fintype.card G < 3 * A.card)
    (hp : (A + subgroupFinset H).card < Fintype.card G) :
    ∃ x ∈ A, x ∉ H := by
  by_contra! hin
  obtain ⟨a, ha'⟩ := card_pos.mp (show A.card > 0 by omega)
  let B := A.image (a + ·)
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro y hy hy'
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hy'
    exact ha ha' hb hy
  have hb : B.card = A.card := card_image_of_injective _ (fun _ _ he => add_left_cancel he)
  have hsub : A ∪ B ⊆ subgroupFinset H := by
    intro y hy
    rw [mem_subgroupFinset]
    rcases mem_union.mp hy with h | h
    · exact hin y h
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp h
      exact H.add_mem (hin a ha') (hin b hb)
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hd, hb, card_subgroupFinset] at hle
  have hlt : Nat.card H < Fintype.card G := by
    rw [← card_subgroupFinset]
    exact lt_of_le_of_lt (card_le_card_add_left ⟨a, ha'⟩) hp
  have hdiv : Nat.card H ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, H.card_eq_card_quotient_mul_card_addSubgroup]
    exact dvd_mul_left _ _
  obtain ⟨m, hm⟩ := hdiv
  have htwo : 2 ≤ m := by
    by_contra! he
    rcases (show m = 0 ∨ m = 1 by omega) with h | h <;>
      simp [h] at hm
    all_goals omega
  have hbound := Nat.mul_le_mul_left (Nat.card H) htwo
  omega

private theorem quotient_no_hit (ha : Strong A) (H : AddSubgroup G)
    (hgap : (A + subgroupFinset H).card < A.card + Nat.card H)
    {a b c : G} (ha' : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hne : a ∉ H)
    (he : QuotientAddGroup.mk' H a + QuotientAddGroup.mk' H b =
      QuotientAddGroup.mk' H c) : False := by
  classical
  let π := QuotientAddGroup.mk' H
  have hπ : π a ≠ 0 := mt (QuotientAddGroup.eq_zero_iff a).mp hne
  let S := (A + subgroupFinset H) \ A
  let y (u : H) := b + (u : G)
  let f (u : H) := if y u ∈ A then a + y u else y u
  have py (u : H) : π (y u) = π b := by
    have hu : π (u : G) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr u.property
    change π (b + (u : G)) = π b
    rw [map_add, hu, add_zero]
  have sep (u v : H) : a + y u ≠ y v := by
    intro h
    have e := congrArg π h
    rw [map_add, py, py] at e
    exact hπ (add_right_cancel (e.trans (zero_add _).symm))
  have yi : Function.Injective y := by
    intro u v h
    exact Subtype.ext (add_left_cancel h)
  have hi : Function.Injective f := by
    intro u v huv
    unfold f at huv
    split_ifs at huv
    · exact yi (add_left_cancel huv)
    · exact (sep u v huv).elim
    · exact (sep v u huv.symm).elim
    · exact yi huv
  have hm (u : H) : f u ∈ S := by
    unfold f
    split
    · rename_i h
      apply mem_sdiff.mpr
      refine ⟨?_, ha ha' h⟩
      have ht : π (a + y u - c) = 0 := by
        rw [map_sub, map_add, py]
        exact sub_eq_zero.mpr he
      have ht' : a + y u - c ∈ H := (QuotientAddGroup.eq_zero_iff _).mp ht
      exact mem_add.mpr ⟨c, hc, _, mem_subgroupFinset.mpr ht', by abel⟩
    · rename_i h
      exact mem_sdiff.mpr
        ⟨mem_add.mpr ⟨b, hb, u, mem_subgroupFinset.mpr u.property, rfl⟩, h⟩
  let e : H → ↥S := fun u => ⟨f u, hm u⟩
  have hle : Nat.card H ≤ Nat.card ↥S :=
    Nat.card_le_card_of_injective e (fun _ _ h => hi (congrArg Subtype.val h))
  have hsub : A ⊆ A + subgroupFinset H := by
    intro d hd
    exact mem_add.mpr ⟨d, hd, 0, mem_subgroupFinset.mpr H.zero_mem, add_zero d⟩
  rw [Nat.card_eq_fintype_card (α := ↥S), Fintype.card_coe] at hle
  unfold S at hle
  rw [card_sdiff_of_subset hsub] at hle
  have := card_le_card hsub
  omega

private theorem quotient_strong (ha : Strong A) (H : AddSubgroup G)
    [DecidableEq (G ⧸ H)] (hs : Fintype.card G < 3 * A.card)
    (hp : (A + subgroupFinset H).card < Fintype.card G)
    (hg : (A + subgroupFinset H).card < A.card + Nat.card H) :
    Strong (A.image (QuotientAddGroup.mk' H)) := by
  intro i j hi hj hij
  obtain ⟨a, ha', rfl⟩ := mem_image.mp hi
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hj
  obtain ⟨c,hc,he⟩ := mem_image.mp hij
  by_cases h : a ∈ H
  · obtain ⟨x, hx, hnx⟩ := ha.outside H hs hp
    exact ha.quotient_no_hit H hg hx ha' hx hnx
      (by rw [show QuotientAddGroup.mk' H a = 0 from
        (QuotientAddGroup.eq_zero_iff _).mpr h, add_zero])
  · exact ha.quotient_no_hit H hg ha' hb hc h he.symm

/-- Any ordinary density strictly exceeding one third is explained by a
divisor congruent to two modulo three. -/
theorem density {X : Type u} [AddCommGroup X] [Fintype X] {S : Finset X}
    (hS : Strong S) (hlarge : Fintype.card X < 3 * S.card) :
    ∃ d : ℕ, d ∣ Fintype.card X ∧ d % 3 = 2 ∧
      3 * S.card * d ≤ (d + 1) * Fintype.card X := by
  classical
  suffices main : ∀ n : ℕ, ∀ {Y : Type u} [AddCommGroup Y] [Fintype Y] {B : Finset Y},
      Fintype.card Y = n → Strong B → Fintype.card Y < 3 * B.card →
      ∃ d : ℕ, d ∣ Fintype.card Y ∧ d % 3 = 2 ∧
        3 * B.card * d ≤ (d + 1) * Fintype.card Y from main _ rfl hS hlarge
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro Y instG instF B hn ha hs
    by_cases he : 3 * B.card ≤ Fintype.card Y + 1
    · exact ⟨Fintype.card Y, dvd_refl _, by omega, Nat.mul_le_mul_right _ he⟩
    have hne : B.Nonempty := card_pos.mp (by omega)
    have hd : Disjoint (B+B) B := by
      apply disjoint_left.mpr
      intro z hz
      obtain ⟨x, hx, y, hy, rfl⟩ := mem_add.mp hz
      exact ha hx hy
    have hsum := card_le_univ ((B+B) ∪ B)
    rw [card_union_of_disjoint hd] at hsum
    obtain ⟨H, hH, hp, hg⟩ := exists_atom hne
      (show (B+B).card < Fintype.card Y by omega) (by omega)
    let _ : Fintype (Y ⧸ H) := Fintype.ofFinite _
    let C := B.image (QuotientAddGroup.mk' H)
    have hc : Strong C := ha.quotient_strong H hs hp (by omega)
    have hl : B.card ≤ C.card * Nat.card H := lift_count H
    have hq : Fintype.card Y = Fintype.card (Y ⧸ H) * Nat.card H := by
      simpa only [Nat.card_eq_fintype_card (α := Y), Nat.card_eq_fintype_card (α := Y ⧸ H)]
        using H.card_eq_card_quotient_mul_card_addSubgroup
    have hlt : Fintype.card (Y ⧸ H) < n := by
      rw [← hn, hq]
      simpa using Nat.mul_lt_mul_of_pos_left hH (Fintype.card_pos (α := Y ⧸ H))
    have hmore : Fintype.card (Y ⧸ H) < 3 * C.card := by
      apply Nat.lt_of_mul_lt_mul_right (a := Nat.card H)
      rw [← hq, Nat.mul_assoc]
      exact hs.trans_le (Nat.mul_le_mul_left 3 hl)
    obtain ⟨d, hdv, hm, hub⟩ := ih _ hlt rfl hc hmore
    refine ⟨d, hq.symm ▸ dvd_mul_of_dvd_left hdv _, hm, ?_⟩
    calc
      _ ≤ 3 * (C.card * Nat.card H) * d :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)
      _ = 3 * C.card * d * Nat.card H := by ring
      _ ≤ (d + 1) * Fintype.card (Y ⧸ H) * Nat.card H :=
        Nat.mul_le_mul_right _ hub
      _ = _ := by rw [Nat.mul_assoc, ← hq]

end Strong
end WeakSum
end

/- Defect -/
section
/-!
# The integral defect of a colouring

For a colouring by three colours, a nonzero additive defect has a unique
representative in {-1, 1}. If the defect vanishes exactly on triples meeting
a subgroup, the representative is a genuine integer cocycle. The key is
parity. The cocycle discrepancy is even, divisible by three and at most four
in absolute value.
-/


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
end

/- Normalize -/
section
/-!
# Normalizing the three-colouring

The original colouring chooses one of three translates meeting the weakly
sum-free set. On each line parallel to a 3-torsion element it has a constant
increment outside the 3-torsion subgroup. The increment is independent of
the line, so we can use it in place of the original colour on the subgroup.
-/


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
end

/- Character -/
section
/-!
# A cyclic quotient from a lifted cocycle

Accumulate the defect along a string of k equal elements, where 3k kills G.
The result is additive modulo k, and its vanishing forces 3-torsion.
-/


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
end

/- Section -/
section
/-!
# From an extremal set to a cyclic quotient

The tiling first yields a colouring with no additive triples away from
3-torsion. A separate argument in the 3-torsion subgroup bounds its size.
-/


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
end

/- Tiling -/
section
/-!
# The sharp three-translate bound

We use the translate bound of Peter Francis, *Maximal Sizes of Weak
(2,1)-Sum-Free Sets in Finite Abelian Groups*, Theorem 11, in a symmetric
form. If `x, 2x ∈ A`, the three translates `A-x, A, A+x` have pairwise
intersections of size at most one. Equality forces coverage, and the
overlap of the two outer translates gives `4x ∈ A`. In odd order these
consequences force `3x = 0` and invariance of `A` under negation.
-/

namespace WeakSum

open scoped Classical

variable {G : Type*} [AddCommGroup G] {A : Finset G} {x : G}

private noncomputable def translate (A : Finset G) (u : G) : Finset G :=
  A.image (· + u)

private theorem mem_translate {y u : G} :
    y ∈ translate A u ↔ y - u ∈ A := by
  rw [translate, Finset.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨y - u, h, sub_add_cancel _ _⟩

private theorem card_translate (A : Finset G) (u : G) :
    (translate A u).card = A.card :=
  Finset.card_image_of_injective A (fun _ _ he => add_right_cancel he)

/-- An overlap can occur only at the double of the displacement, translated by u. -/
private theorem overlap (h : Weak A) {u v y : G} (huv : v - u ∈ A)
    (hy : y ∈ translate A u ∩ translate A v) : y - v = v - u := by
  obtain ⟨hl, hr⟩ := Finset.mem_inter.mp hy
  apply h (mem_translate.mp hr) huv
  rw [show y - v + (v - u) = y - u by abel]
  exact mem_translate.mp hl

private theorem overlap_card (h : Weak A) {u v : G} (huv : v - u ∈ A) :
    (translate A u ∩ translate A v).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro y hy z hz
  exact sub_left_inj.mp ((overlap h huv hy).trans (overlap h huv hz).symm)

variable [Fintype G]

private theorem three_translates (h : Weak A) (hx : x ∈ A) (hd : x + x ∈ A) :
    3 * A.card ≤ Fintype.card G + 3 ∧
    (Fintype.card G + 3 ≤ 3 * A.card →
      (x + x) + (x + x) ∈ A ∧ ∀ g : G, g ∈ A ∨ g + x ∈ A ∨ g - x ∈ A) := by
  let L := translate A (-x)
  let M := translate A 0
  let R := translate A x
  have eL : L.card = A.card := card_translate _ _
  have eM : M.card = A.card := card_translate _ _
  have eR : R.card = A.card := card_translate _ _
  have hLM : (L ∩ M).card ≤ 1 := overlap_card h (by simpa using hx)
  have hMR : (M ∩ R).card ≤ 1 := overlap_card h (by simpa using hx)
  have hx2 : x - -x ∈ A := by simpa using hd
  have hLR : (L ∩ R).card ≤ 1 := overlap_card h hx2
  have hsub : (L ∪ M) ∩ R ⊆ (L ∩ R) ∪ (M ∩ R) := by
    intro a ha
    obtain ⟨ham, har⟩ := Finset.mem_inter.mp ha
    apply Finset.mem_union.mpr
    exact (Finset.mem_union.mp ham).imp
      (fun hal => Finset.mem_inter.mpr ⟨hal, har⟩)
      (fun ham' => Finset.mem_inter.mpr ⟨ham', har⟩)
  have hi := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h₁ := Finset.card_union_add_card_inter L M
  have h₂ := Finset.card_union_add_card_inter (L ∪ M) R
  have hu := Finset.card_le_univ (L ∪ M ∪ R)
  refine ⟨by omega, fun hc => ?_⟩
  have hfull : (L ∪ M ∪ R).card = Fintype.card G := by omega
  have hpos : 0 < (L ∩ R).card := by omega
  constructor
  · obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
    have hey : y - x = x - -x := overlap h hx2 hy
    have hey' : y - -x = (x + x) + (x + x) := by
      rw [sub_eq_iff_eq_add.mp hey]
      abel
    rw [← hey']
    exact mem_translate.mp (Finset.mem_inter.mp hy).1
  · intro g
    have hg : g ∈ L ∪ M ∪ R := by
      rw [Finset.eq_univ_of_card _ hfull]
      exact Finset.mem_univ _
    rcases Finset.mem_union.mp hg with hlm | hr
    · rcases Finset.mem_union.mp hlm with hl | hm
      · exact Or.inr (Or.inl (by simpa using mem_translate.mp hl))
      · exact Or.inl (by simpa using mem_translate.mp hm)
    · exact Or.inr (Or.inr (mem_translate.mp hr))

theorem Weak.card_bound (h : Weak A) (hn : ¬ Strong A) :
    3 * A.card ≤ Fintype.card G + 3 := by
  obtain ⟨x, hx, hd⟩ := h.has_double hn
  exact (three_translates h hx hd).1

private theorem odd_cancel_double (ho : Odd (Fintype.card G)) {y : G}
    (h₂ : y + y = 0) : y = 0 := by
  obtain ⟨k, hk⟩ := ho
  have he : Fintype.card G • y = 0 := card_nsmul_eq_zero
  rw [hk, two_mul, add_nsmul, add_nsmul, ← smul_add, h₂, smul_zero, one_nsmul,
    zero_add] at he
  exact he

/-- At equality, the three translates cover `6x`. The three possible
memberships give respectively `2x = 4x`, `x = 7x`, or `x = 4x`. -/
private theorem triple (h : Weak A) (ho : Odd (Fintype.card G))
    (hc : Fintype.card G + 3 ≤ 3 * A.card) (hx : x ∈ A) (hd : x + x ∈ A) :
    x ≠ 0 ∧ (3 : ℕ) • x = 0 := by
  have hx0 : x ≠ 0 := by
    intro he
    have hsing : ∀ a ∈ A, x = a := fun a ha => h hx ha (by simpa [he] using ha)
    have hsize : A.card ≤ 1 :=
      Finset.card_le_one.mpr (fun a ha b hb => (hsing a ha).symm.trans (hsing b hb))
    have hpos : 0 < Fintype.card G := Fintype.card_pos
    omega
  refine ⟨hx0, ?_⟩
  obtain ⟨h₄, hcover⟩ := (three_translates h hx hd).2 hc
  have h₈ := ((three_translates h hd h₄).2 hc).1
  let d := x + x
  let q := d + d
  let w := d + q
  rcases hcover w with h₆ | h₇ | h₅
  · have hdq : d = d + d := h hd h₄ h₆
    have hd0 : d = 0 := add_left_cancel (hdq.symm.trans (add_zero d).symm)
    exact (hx0 (odd_cancel_double ho hd0)).elim
  · have he : x = w + x := h hx h₇ (by
      rw [show x + (w + x) = q + q by dsimp [w, q, d]; abel]
      exact h₈)
    have hw : w = 0 := add_right_cancel (he.symm.trans (zero_add x).symm)
    apply odd_cancel_double ho
    rw [show (3 : ℕ) • x + (3 : ℕ) • x = w by dsimp [w, q, d]; abel]
    exact hw
  · have he : x = q := h hx h₄ (by
      rw [show x + ((x + x) + (x + x)) = w - x by dsimp [w, q, d]; abel]
      exact h₅)
    have he' : (3 : ℕ) • x + x = q := by dsimp [q, d]; abel
    exact add_right_cancel (he'.trans (he.symm.trans (zero_add x).symm))

theorem Weak.tile (h : Weak A) (ho : Odd (Fintype.card G))
    (hc : Fintype.card G + 3 ≤ 3 * A.card) (hx : x ∈ A) (hd : x + x ∈ A) :
    x ≠ 0 ∧ (3 : ℕ) • x = 0 ∧
      (∀ g : G, g ∈ A ∨ g + x ∈ A ∨ g - x ∈ A) ∧ (∀ a ∈ A, -a ∈ A) := by
  obtain ⟨hx0, hx3⟩ := triple h ho hc hx hd
  have hcover := ((three_translates h hx hd).2 hc).2
  have hneg : ∀ {a b : G}, a ∈ A → b ∈ A → a + b ∈ A → -a ∈ A := by
    intro a b ha hb hab
    have heq := h ha hb hab
    subst b
    have ha3 := (triple h ho hc ha hab).2
    have he : a + a = -a := eq_neg_iff_add_eq_zero.mpr
      ((show a + a + a = (3 : ℕ) • a by abel).trans ha3)
    rw [← he]
    exact hab
  have hnx : -x ∈ A := hneg hx hx hd
  refine ⟨hx0, hx3, hcover, ?_⟩
  intro a ha
  rcases hcover (-a) with hn | hp | hm
  · exact hn
  · exact hneg ha hp (by rw [show a + (-a + x) = x by abel]; exact hx)
  · exact hneg ha hm (by rw [show a + (-a - x) = -x by abel]; exact hnx)

end WeakSum
end

/- Bounds -/
section
/-!
# Exact maxima in types I and II

The only way the type II bound can gain one is through a double in a
set of size n / 3 + 1. In that case every double has order three. Its
transversal gives a quotient of small index, which characterizes precisely
the groups admitting the extra element.
-/


namespace WeakSum

variable {G : Type*} [AddCommGroup G] [Fintype G] {A : Finset G}

/-- A double at the upper bound induces a covering by three translates. -/
theorem Weak.large_cover (h : Weak A) (hn : ¬ Strong A) (ho : Odd (Fintype.card G))
    (hc : Fintype.card G + 3 ≤ 3 * A.card) : ∃ x, Cover A x := by
  obtain ⟨x, hx, hd⟩ := h.has_double hn
  obtain ⟨hne, ht, he, hs⟩ := h.tile ho hc hx hd
  exact ⟨x, h, hx, hne, ht, hs, he, fun _ ha hd' => (h.tile ho hc ha hd').2.1⟩

theorem Strong.third (ha : Strong A) (hn : ¬ TypeI (Fintype.card G)) :
    A.card ≤ Fintype.card G / 3 := by
  by_contra! hc
  obtain ⟨d, hd, hm, _⟩ := ha.density (by omega)
  obtain ⟨p, hp, _⟩ := special_factor_of_dvd hd hm
  exact hn ⟨p, hp⟩

theorem Weak.typeI_bound (h : Weak A) {p : ℕ} (hp : SpecialPrime (Fintype.card G) p)
    (hmin : ∀ r, SpecialPrime (Fintype.card G) r → p ≤ r) :
    A.card ≤ Fintype.card G / p * ((p + 1) / 3) := by
  have he := typeI_count hp
  have hp' := Nat.div_pos (Nat.le_of_dvd Fintype.card_pos hp.2.1) hp.1.pos
  by_cases ha : Strong A
  · by_cases hl : Fintype.card G < 3 * A.card
    · obtain ⟨d, hd, hm, hub⟩ := ha.density hl
      obtain ⟨r, hr, hr'⟩ := special_factor_of_dvd hd hm
      exact typeI_numerical_bound hp ((hmin r hr).trans hr') hub
    · omega
  · have := h.card_bound ha
    omega

/-- For type I, the same construction witnesses both maxima. -/
theorem typeI_maxima (G : Type*) [AddCommGroup G] [Fintype G] {p : ℕ}
    (hp : SpecialPrime (Fintype.card G) p)
    (hmin : ∀ r, SpecialPrime (Fintype.card G) r → p ≤ r) :
    Maximum (Strong (G := G)) (Fintype.card G / p * ((p + 1) / 3)) ∧
    Maximum (Weak (G := G)) (Fintype.card G / p * ((p + 1) / 3)) := by
  obtain ⟨φ, hs⟩ := exists_surjective_prime G hp.1 hp.2.1
  let _ : NeZero p := ⟨hp.1.ne_zero⟩
  obtain ⟨A, ha, hc⟩ := lower_strong φ hs
  rw [Nat.card_eq_fintype_card] at hc
  exact ⟨⟨⟨A, ha, hc⟩, fun _ h => h.weak.typeI_bound hp hmin⟩,
         ⟨⟨A, ha.weak, hc⟩, fun _ h => h.typeI_bound hp hmin⟩⟩

/-- The type II obstruction. -/
theorem Weak.index_bound (h : Weak A) (ht : TypeII (Fintype.card G))
    (hc : Fintype.card G / 3 < A.card) : Fintype.card G ≤ 3 * AddMonoid.exponent G := by
  have hn : ¬ Strong A := fun ha => hc.not_ge (ha.third ht.1)
  have ho := odd_of_not_typeI ht.1
  have h3 := ht.2
  obtain ⟨x, C⟩ := h.large_cover hn ho (by omega)
  exact C.index_bound ho

theorem typeII_strong (G : Type*) [AddCommGroup G] [Fintype G]
    (ht : TypeII (Fintype.card G)) :
    Maximum (Strong (G := G)) (Fintype.card G / 3) := by
  refine ⟨?_, fun _ h => h.third ht.1⟩
  obtain ⟨φ, hs⟩ := exists_surjective_prime G Nat.prime_three ht.2
  rw [← Nat.card_eq_fintype_card]
  exact lower_typeII φ hs rfl

/-- Exact characterization of the type II groups where an extra point fits. -/
theorem typeII_extra_iff (G : Type*) [AddCommGroup G] [Fintype G]
    (ht : TypeII (Fintype.card G)) :
    (∃ A : Finset G, Weak A ∧ A.card = Fintype.card G / 3 + 1) ↔
      Fintype.card G ≤ 3 * AddMonoid.exponent G := by
  constructor
  · rintro ⟨A, ha, hc⟩
    exact ha.index_bound ht (by omega)
  intro h
  rcases small_index_classification G ht.2 (odd_of_not_typeI ht.1) h with
    ⟨k, hk, hd, ⟨e⟩⟩ | ⟨k, hk, hd, ⟨e⟩⟩
  · let _ : NeZero k := ⟨hk.ne'⟩
    rw [Fintype.card_congr e.toEquiv, ZMod.card]
    exact lower_cyclic e hd
  · let _ : NeZero k := ⟨hk.ne'⟩
    rw [Fintype.card_congr e.toEquiv, Fintype.card_prod, ZMod.card, ZMod.card,
        Nat.mul_div_cancel_left k (by decide : 0 < 3)]
    exact lower_product e hd

/-- The weak type II maximum, with both the construction and the converse. -/
theorem typeII_weak (G : Type*) [AddCommGroup G] [Fintype G]
    (ht : TypeII (Fintype.card G)) :
    Maximum (Weak (G := G)) (Fintype.card G / 3 +
      if Fintype.card G ≤ 3 * AddMonoid.exponent G then 1 else 0) := by
  split
  · rename_i hi
    refine ⟨(typeII_extra_iff G ht).mpr hi, fun A h => ?_⟩
    by_cases ha : Strong A
    · exact (ha.third ht.1).trans (Nat.le_succ _)
    · have := h.card_bound ha
      omega
  · rename_i hi
    rw [add_zero]
    obtain ⟨A, ha, hc⟩ := (typeII_strong G ht).1
    exact ⟨⟨A, ha.weak, hc⟩, fun _ h => le_of_not_gt (fun hl => hi (h.index_bound ht hl))⟩

end WeakSum
end

/- Prime -/
section
/-!
# Ordinary sum-free sets in groups of exponent p = 3m + 1

If a sum-free set has density above m/p, a line H through zero contains
m of its points. A plane containing H can contribute at most m(p−1)
further points. The lines of the quotient by H index these planes,
partitioning everything outside H.

The key step is the plane estimate. In a plane the total shortfall of
the radial lines from m would be less than m. Cauchy–Davenport bounds
the number and size of the parallel slices with more than m points.
Summed over all directions, these bounds give a second moment strictly
smaller than the one obtained by counting ordered pairs of points.

All counts are natural numbers. The geometric objects are additive
subgroups and their cosets, so no vector space structure is needed.
-/


open scoped Pointwise
open Finset

namespace WeakSum
namespace PrimeBound

variable {G : Type*} [AddCommGroup G] [Fintype G] {A : Finset G}
variable {p m : ℕ}

private theorem small_growth [DecidableEq G] {B C : Finset G}
    (ha : A.Nonempty) (hb : B.Nonempty) (hc : C.Nonempty)
    (hd : Disjoint (A + B) C) :
    ∃ d : ℕ, d ∣ Fintype.card G ∧ d < Fintype.card G ∧
      A.card + B.card + C.card ≤ Fintype.card G + d := by
  have hp := card_le_univ ((A + B) ∪ C)
  rw [card_union_of_disjoint hd] at hp
  have hc' := card_pos.mpr hc
  obtain ⟨H, hh, hcost⟩ := growth_subgroup ha hb (by omega : (A + B).card < Fintype.card G)
  have hH : (subgroupFinset H).Nonempty := ⟨0, mem_subgroupFinset.mpr H.zero_mem⟩
  have h₁ : A.card ≤ (A + subgroupFinset H).card := card_le_card_add_right hH
  have h₂ : (subgroupFinset H).card ≤ (A + subgroupFinset H).card := card_le_card_add_left ha
  rw [card_subgroupFinset] at h₂
  have hdiv : Nat.card H ∣ Fintype.card G := by
    rw [← Nat.card_eq_fintype_card]
    exact H.card_addSubgroup_dvd_card
  exact ⟨Nat.card H, hdiv, by omega, by omega⟩

/-- The ordinary sum-free bound in a group of order p. -/
theorem prime_card (h : Strong A) (hp : p.Prime) (hn : Fintype.card G = p)
    (hm : p = 3 * m + 1) : A.card ≤ m := by
  classical
  rcases A.eq_empty_or_nonempty with he | ha
  · simp [he]
  have hd : Disjoint (A + A) A := by
    apply disjoint_left.mpr
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hx
    exact h ha hb
  obtain ⟨d, hd, hlt, hsize⟩ := small_growth ha ha ha hd
  rw [hn] at hd hlt hsize
  have : d = 1 := ((Nat.dvd_prime hp).mp hd).resolve_right hlt.ne
  omega

/-- The elements of A lying in the coset q of H. -/
noncomputable def fiber (A : Finset G) (H : AddSubgroup G) (q : G ⧸ H) : Finset G := by
  classical
  exact A.filter fun x => (x : G ⧸ H) = q

open Classical

omit [Fintype G] in
@[simp] theorem mem_fiber (H : AddSubgroup G) (q : G ⧸ H) (x : G) :
    x ∈ fiber A H q ↔ x ∈ A ∧ (x : G ⧸ H) = q := by
  classical
  exact mem_filter

theorem sum_fiber (A : Finset G) (H : AddSubgroup G) :
    ∑ q : G ⧸ H, (fiber A H q).card = A.card := by
  classical
  symm
  exact card_eq_sum_card_fiberwise (f := fun x : G => (x : G ⧸ H))
    (fun _ _ => mem_univ _)

private noncomputable def sectionAt (A : Finset G) (H : AddSubgroup G) (a : G) : Finset H := by
  classical
  exact univ.filter fun x : H => a + (x : G) ∈ A

@[simp] private theorem mem_sectionAt (H : AddSubgroup G) (a : G) (x : H) :
    x ∈ sectionAt A H a ↔ a + (x : G) ∈ A := by
  classical
  simp [sectionAt]

private theorem card_sectionAt (H : AddSubgroup G) (a : G) :
    (sectionAt A H a).card = (fiber A H (a : G ⧸ H)).card := by
  classical
  apply card_bij (fun (x : H) _ => a + (x : G))
  · intro x hx
    refine (mem_fiber _ _ _).mpr ⟨(mem_sectionAt _ _ _).mp hx, ?_⟩
    symm
    rw [QuotientAddGroup.eq, ← add_assoc, neg_add_cancel, zero_add]
    exact x.property
  · intro x _ y _ h
    exact Subtype.ext (add_left_cancel h)
  · intro b hb
    obtain ⟨hb, he⟩ := (mem_fiber _ _ _).mp hb
    let x : H := ⟨-a + b, QuotientAddGroup.eq.mp he.symm⟩
    have hx : a + (x : G) = b := by
      change a + (-a + b) = b
      rw [← add_assoc, add_neg_cancel, zero_add]
    exact ⟨x, (mem_sectionAt _ _ _).mpr (by rw [hx]; exact hb), hx⟩

/-- A Cauchy–Davenport bound with a proper divisor as error term, for
three nonempty fibers whose indices form an additive triple. -/
theorem triple_fiber (h : Strong A) (H : AddSubgroup G)
    (i j : G ⧸ H) (hi : 0 < (fiber A H i).card)
    (hj : 0 < (fiber A H j).card) (hk : 0 < (fiber A H (i+j)).card) :
    ∃ d : ℕ, d ∣ Nat.card H ∧ d < Nat.card H ∧
      (fiber A H i).card + (fiber A H j).card + (fiber A H (i+j)).card ≤ Nat.card H + d := by
  classical
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective i
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk_surjective j
  change 0 < (fiber A H ((a+b : G) : G ⧸ H)).card at hk
  rw [← card_sectionAt] at hi hj hk
  have hd : Disjoint (sectionAt A H a + sectionAt A H b) (sectionAt A H (a+b)) := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨y, hy, z, hz, rfl⟩ := mem_add.mp hx
    apply h ((mem_sectionAt _ _ _).mp hy) ((mem_sectionAt _ _ _).mp hz)
    rw [add_add_add_comm]
    exact (mem_sectionAt _ _ _).mp hx'
  obtain ⟨d, hd, hlt, hsize⟩ :=
    small_growth (card_pos.mp hi) (card_pos.mp hj) (card_pos.mp hk) hd
  simp only [card_sectionAt] at hsize
  rw [Nat.card_eq_fintype_card]
  exact ⟨d, hd, hlt, hsize⟩

private theorem triple_prime (h : Strong A) (H : AddSubgroup G)
    (hp : p.Prime) (hH : Nat.card H = p)
    {i j : G ⧸ H} (hi : 0 < (fiber A H i).card)
    (hj : 0 < (fiber A H j).card) (hk : 0 < (fiber A H (i+j)).card) :
    (fiber A H i).card + (fiber A H j).card + (fiber A H (i+j)).card ≤ p + 1 := by
  obtain ⟨d, hd, hlt, hs⟩ := triple_fiber h H i j hi hj hk
  rw [hH] at hd hlt hs
  have : d = 1 := ((Nat.dvd_prime hp).mp hd).resolve_right hlt.ne
  omega

/-- The lines are the subgroups generated by single nonzero vectors. -/
noncomputable def lines (G : Type*) [AddCommGroup G] [Fintype G] :
    Finset (AddSubgroup G) := (univ.erase (0 : G)).image AddSubgroup.zmultiples

private theorem in_lines {x : G} (hx : x ≠ 0) : AddSubgroup.zmultiples x ∈ lines G :=
  mem_image.mpr ⟨x, mem_erase.mpr ⟨hx, mem_univ _⟩, rfl⟩

private theorem line_card (hp : p.Prime) (he : ∀ x : G, p • x = 0)
    {H : AddSubgroup G} (hH : H ∈ lines G) : Nat.card H = p := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hH
  have hx' := (mem_erase.mp hx).1
  rw [Nat.card_eq_fintype_card, Fintype.card_zmultiples]
  have hd : addOrderOf x ∣ p := addOrderOf_dvd_iff_nsmul_eq_zero.mpr (he x)
  exact ((Nat.dvd_prime hp).mp hd).resolve_left (by simpa using hx')

private theorem unique_line (hp : p.Prime) (he : ∀ x : G, p • x = 0)
    {x : G} (hx : x ≠ 0) {H : AddSubgroup G} (hH : H ∈ lines G)
    (hxH : x ∈ H) : H = AddSubgroup.zmultiples x := by
  have hsub : AddSubgroup.zmultiples x ≤ H := AddSubgroup.zmultiples_le.mpr hxH
  have hsub' : subgroupFinset (AddSubgroup.zmultiples x) ⊆ subgroupFinset H := by
    intro a ha
    exact mem_subgroupFinset.mpr (hsub (mem_subgroupFinset.mp ha))
  have hf : subgroupFinset (AddSubgroup.zmultiples x) = subgroupFinset H := by
    apply eq_of_subset_of_card_le hsub'
    rw [card_subgroupFinset, card_subgroupFinset, line_card hp he hH,
      line_card hp he (in_lines hx)]
  ext y
  rw [← mem_subgroupFinset, ← mem_subgroupFinset, hf]

private theorem count_lines (hp : p.Prime) (he : ∀ x : G, p • x = 0)
    {x : G} (hx : x ≠ 0) :
    ∑ H ∈ lines G, (if x ∈ H then 1 else 0 : ℕ) = 1 := by
  rw [sum_eq_single_of_mem (AddSubgroup.zmultiples x) (in_lines hx)]
  · exact ite_eq_left (AddSubgroup.mem_zmultiples x)
  · intro H hH hne
    exact ite_eq_right (fun hxH => hne (unique_line hp he hx hH hxH))

private theorem sum_zero_fiber (hp : p.Prime) (he : ∀ x : G, p • x = 0) (h0 : 0 ∉ A) :
    ∑ H ∈ lines G, (fiber A H 0).card = A.card := by
  unfold fiber
  simp_rw [card_filter]
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ A, (1 : ℕ) := by
      refine sum_congr rfl ?_
      intro x hx
      have hx' : x ≠ 0 := fun heq => h0 (heq ▸ hx)
      simpa only [QuotientAddGroup.eq_zero_iff] using count_lines hp he hx'
    _ = _ := by simp

private theorem lines_card (hp : p.Prime) (he : ∀ x : G, p • x = 0) :
    (lines G).card * (p - 1) = Fintype.card G - 1 := by
  let B := univ.erase (0 : G)
  have h0 : 0 ∉ B := notMem_erase _ _
  have hs := sum_zero_fiber hp he h0
  have hz (H : AddSubgroup G) : fiber B H 0 = (subgroupFinset H).erase 0 := by
    ext a
    simp [B, QuotientAddGroup.eq_zero_iff]
  calc
    _ = ∑ _H ∈ lines G, (p - 1) := by simp
    _ = ∑ H ∈ lines G, (fiber B H 0).card := by
      apply sum_congr rfl
      intro H hH
      rw [hz, card_erase_of_mem (mem_subgroupFinset.mpr H.zero_mem),
        card_subgroupFinset, line_card hp he hH]
    _ = _ := by rw [hs]; simp [B]

/-- Every ordered pair of distinct points lies on one affine line.
Each diagonal pair lies on p+1 lines, giving p extra incidences. -/
private theorem second_moment (A : Finset G) (hp : p.Prime)
    (he : ∀ x : G, p • x = 0) (hl : (lines G).card = p + 1) :
    ∑ H ∈ lines G, ∑ q : G ⧸ H, (fiber A H q).card * (fiber A H q).card =
      A.card * (A.card + p) := by
  have hr (H : AddSubgroup G) : ∑ q : G ⧸ H, (fiber A H q).card * (fiber A H q).card =
      ∑ a ∈ A, (fiber A H (a : G ⧸ H)).card := by
    simpa only [fiber, sum_const, smul_eq_mul] using
      sum_fiberwise' A (fun a : G => (a : G ⧸ H)) (fun q => (fiber A H q).card)
  simp_rw [hr]
  rw [sum_comm]
  calc
    _ = ∑ _a ∈ A, (A.card + p) := by
      apply sum_congr rfl
      intro a ha
      unfold fiber
      simp_rw [card_filter]
      rw [sum_comm]
      calc
        _ = ∑ b ∈ A, ((1 : ℕ) + if b = a then p else 0) := by
          apply sum_congr rfl
          intro b _
          by_cases hb : b = a
          · subst b
            simp [hl, add_comm]
          · have hx : -b + a ≠ 0 := by
              intro hz
              exact hb (neg_add_eq_zero.mp hz)
            simp only [hb, ite_false, add_zero, QuotientAddGroup.eq]
            exact count_lines hp he hx
        _ = _ := by rw [sum_add_distrib]; simp [ha]
    _ = _ := by simp

/-- In a fixed direction, few slices are larger than m, and the radial
slice bounds the excess of every slice. -/
private theorem direction_bound (h : Strong A) (hp : p.Prime) (hm : p = 3 * m + 1)
    (H : AddSubgroup G) (hH : Nat.card H = p) (hq : Fintype.card (G ⧸ H) = p)
    (hz : 0 < (fiber A H 0).card) {d : ℕ} (hd : (fiber A H 0).card + d = m) :
    ∑ q : G ⧸ H, (fiber A H q).card * (fiber A H q).card ≤
      m * A.card + m * ((1 + d) * (m + 1 + d)) := by
  let w := fun q : G ⧸ H => (fiber A H q).card
  let T := univ.filter fun q : G ⧸ H => m < w q
  have ht : Strong T := by
    intro i j hi hj hk
    have hi' : m < (fiber A H i).card := (mem_filter.mp hi).2
    have hj' : m < (fiber A H j).card := (mem_filter.mp hj).2
    have hk' : m < (fiber A H (i+j)).card := (mem_filter.mp hk).2
    have := triple_prime h H hp hH (Nat.zero_le m |>.trans_lt hi')
      (Nat.zero_le m |>.trans_lt hj') (Nat.zero_le m |>.trans_lt hk')
    omega
  have htcard := prime_card ht hp hq hm
  have hbound (i : G ⧸ H) : w i ≤ m + 1 + d := by
    by_cases hi : 0 < (fiber A H i).card
    · have h0i : 0 < (fiber A H (0+i)).card := by simpa only [zero_add] using hi
      have hb := triple_prime h H hp hH hz hi h0i
      rw [zero_add] at hb
      unfold w
      omega
    · unfold w
      omega
  let C := (1 + d) * (m + 1 + d)
  calc
    _ ≤ ∑ i : G ⧸ H, (m * w i + if m < w i then C else 0) := by
      apply sum_le_sum
      intro i _
      change w i * w i ≤ _
      split
      · have hi := hbound i
        unfold C
        nlinarith [Nat.mul_le_mul_left (w i) hi, Nat.mul_le_mul_left (1 + d) hi]
      · rename_i hi
        simpa using Nat.mul_le_mul_right (w i) (le_of_not_gt hi)
    _ = m * A.card + T.card * C := by
      rw [sum_add_distrib, ← mul_sum, ← sum_filter]
      simp only [w, T, sum_fiber, sum_const, smul_eq_mul]
    _ ≤ _ := Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ htcard)

private theorem zero_strong (h : Strong A) (H : AddSubgroup G) :
    Strong (sectionAt A H 0) := by
  intro a b ha hb hab
  have ha' : (a : G) ∈ A := by simpa using ha
  have hb' : (b : G) ∈ A := by simpa using hb
  apply h ha' hb'
  simpa using hab

private theorem zero_bound (h : Strong A) (hp : p.Prime) (hm : p = 3*m+1)
    {H : AddSubgroup G} (hH : Nat.card H = p) : (fiber A H 0).card ≤ m := by
  rw [Nat.card_eq_fintype_card] at hH
  have hs := prime_card (zero_strong h H) hp hH hm
  rw [card_sectionAt] at hs
  exact hs

omit [Fintype G] in
private theorem zero_notMem (h : Strong A) : (0 : G) ∉ A :=
  fun h0 => h h0 h0 (by simpa using h0)

/-- An elementary abelian plane of order p² contains at most mp points
of an ordinary sum-free set. -/
theorem plane_bound (h : Strong A) (hp : p.Prime) (hm : p = 3 * m + 1)
    (he : ∀ x : G, p • x = 0) (hn : Fintype.card G = p * p) :
    A.card ≤ m * p := by
  by_contra! hlarge
  have hpp := hp.one_lt
  have hmp : 0 < m := by omega
  have hl : (lines G).card = p + 1 := by
    have hc := lines_card hp he
    rw [hn] at hc
    apply Nat.eq_of_mul_eq_mul_right (by omega : 0 < p - 1)
    rw [hc]
    have hsub : p-1+1=p := by omega
    have hs : p*p - 1 + 1 = p*p := Nat.sub_add_cancel (Nat.mul_pos hp.pos hp.pos)
    linarith only [hs, congrArg (fun t : ℕ => (p + 1) * t) hsub]
  let d := fun H : AddSubgroup G => m - (fiber A H 0).card
  have hd (H : AddSubgroup G) (hH : H ∈ lines G) :
      (fiber A H 0).card + d H = m :=
    Nat.add_sub_of_le (zero_bound h hp hm (line_card hp he hH))
  have hdsum : (∑ H ∈ lines G, d H) + 1 ≤ m := by
    have hs : ∑ H ∈ lines G, ((fiber A H 0).card + d H) = ∑ _H ∈ lines G, m :=
      sum_congr rfl hd
    rw [sum_add_distrib, sum_zero_fiber hp he (zero_notMem h), sum_const,
      smul_eq_mul, hl] at hs
    nlinarith
  have hb (H : AddSubgroup G) (hH : H ∈ lines G) :
      ∑ q : G ⧸ H, (fiber A H q).card * (fiber A H q).card ≤
        (m * A.card + m * (m + 1)) + m * (2 * m + 1) * d H := by
    have hcard := line_card hp he hH
    have hq : Fintype.card (G ⧸ H) = p := by
      apply Nat.eq_of_mul_eq_mul_right hp.pos
      have hc := H.card_eq_card_quotient_mul_card_addSubgroup
      rw [hcard, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hn] at hc
      exact hc.symm
    have hdle : d H ≤ ∑ K ∈ lines G, d K := single_le_sum (fun _ _ => Nat.zero_le _) hH
    have hrad := hd H hH
    have hz : 0 < (fiber A H 0).card := by omega
    apply (direction_bound h hp hm H hcard hq hz hrad).trans
    have hu : 1 + d H ≤ m := by omega
    nlinarith only [Nat.mul_le_mul_left (m * d H) hu]
  have hsum := sum_le_sum hb
  rw [second_moment A hp he hl, sum_add_distrib, sum_const, smul_eq_mul, hl,
    ← mul_sum] at hsum
  have hlow : m * p * (2 * m + 1) + (p + 1) * (m * A.card) ≤ A.card * (A.card + p) := by
    have hmul := congrArg (fun t : ℕ => t * A.card) hm
    nlinarith only [hmul, Nat.mul_le_mul_left A.card hlarge.le,
      Nat.mul_le_mul_right (2*m+1) hlarge.le]
  rw [hm] at hlow hsum
  have hpos : 0 < m * m * m := Nat.mul_pos (Nat.mul_pos hmp hmp) hmp
  nlinarith only [hlow, hsum, hpos, Nat.zero_le (m*m),
    Nat.mul_le_mul_left (m*(2*m+1)) hdsum]

/-- Summing weights over the lines counts zero once per line and every
other element once. The formula includes the trivial quotient. -/
private theorem line_sum (hp : p.Prime) (he : ∀ x : G, p • x = 0) (f : G → ℕ) :
    (∑ H ∈ lines G, ∑ x ∈ subgroupFinset H, f x) + f 0 =
      (∑ x : G, f x) + (lines G).card * f 0 := by
  have ha (H : AddSubgroup G) : ∑ x ∈ subgroupFinset H, f x =
      ∑ x : G, if x ∈ H then f x else 0 := by
    have hEq : subgroupFinset H = univ.filter (fun x => x ∈ H) := by
      ext x
      simp
    rw [hEq, sum_filter]
  simp_rw [ha]
  rw [sum_comm]
  have hb (x : G) (_ : x ∈ univ) :
      (∑ H ∈ lines G, if x ∈ H then f x else 0) + (if x = 0 then f 0 else 0) =
        f x + if x = 0 then (lines G).card * f 0 else 0 := by
    by_cases hx : x = 0
    · subst x
      simp [add_comm]
    · simp only [hx, ite_false, add_zero]
      rw [sum_eq_single_of_mem (AddSubgroup.zmultiples x) (in_lines hx)]
      · exact ite_eq_left (AddSubgroup.mem_zmultiples x)
      · intro H hH hne
        exact ite_eq_right (fun hxH => hne (unique_line hp he hx hH hxH))
  have hs := sum_congr rfl hb
  rw [sum_add_distrib, sum_add_distrib] at hs
  simpa using hs

/-- The sum of the fiber sizes over a subgroup in the quotient is the
size of the intersection with its full preimage. -/
private theorem sum_on_preimage (A : Finset G) (H : AddSubgroup G)
    (J : AddSubgroup (G ⧸ H)) :
    (∑ q ∈ subgroupFinset J, (fiber A H q).card) =
      (fiber A (J.comap (QuotientAddGroup.mk' H)) 0).card := by
  have hs := sum_card_fiberwise_eq_card_filter A (subgroupFinset J)
    (fun x : G => (x : G ⧸ H))
  refine hs.trans ?_
  apply congrArg Finset.card
  ext x
  simp only [mem_fiber, mem_filter, mem_subgroupFinset, QuotientAddGroup.eq_zero_iff]
  rfl

private theorem full_fiber_card (H : AddSubgroup G) (q : G ⧸ H) :
    (fiber univ H q).card = Nat.card H := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [← card_sectionAt]
  have hs : sectionAt univ H a = univ := by ext; simp
  rw [hs, card_univ, Nat.card_eq_fintype_card]

/-- The inverse image of a line modulo a line has order p². -/
private theorem plane_card {H : AddSubgroup G} (hH : Nat.card H = p)
    {J : AddSubgroup (G ⧸ H)} (hJ : Nat.card J = p) :
    Fintype.card (J.comap (QuotientAddGroup.mk' H)) = p * p := by
  have hs := sum_on_preimage univ H J
  simp_rw [full_fiber_card] at hs
  rw [sum_const, smul_eq_mul, card_subgroupFinset, hJ, hH, Nat.card_eq_fintype_card] at hs
  exact hs.symm

/-- The planes containing H partition G away from H. If H already has m
points, the plane bound gives at most m points per coset on average. -/
private theorem through_full_line (h : Strong A) (hp : p.Prime) (hm : p = 3*m+1)
    (he : ∀ x : G, p • x = 0) {H : AddSubgroup G} (hH : Nat.card H = p)
    (haH : (fiber A H 0).card = m) :
    A.card ≤ Fintype.card (G ⧸ H) * m := by
  have heQ (x : G ⧸ H) : p • x = 0 := by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective x
    change p • QuotientAddGroup.mk' H y = 0
    rw [← map_nsmul, he, map_zero]
  have hJ (J : AddSubgroup (G ⧸ H)) (hj : J ∈ lines (G ⧸ H)) :
      (∑ q ∈ subgroupFinset J, (fiber A H q).card) ≤ m * p := by
    let K := J.comap (QuotientAddGroup.mk' H)
    have heK (x : K) : p • x = 0 := by
      apply Subtype.ext
      exact he x
    have hplane := plane_bound (zero_strong h K) hp hm heK
      (plane_card hH (line_card hp heQ hj))
    rw [card_sectionAt] at hplane
    rw [sum_on_preimage]
    exact hplane
  have hs := sum_le_sum hJ
  rw [sum_const, smul_eq_mul] at hs
  have ht := line_sum hp heQ (fun q => (fiber A H q).card)
  rw [sum_fiber, haH] at ht
  have hl := lines_card hp heQ
  rw [Nat.mul_sub, Nat.mul_one] at hl
  have hQ : 0 < Fintype.card (G ⧸ H) := Fintype.card_pos
  have hpos := Nat.le_mul_of_pos_right (lines (G ⧸ H)).card hp.pos
  have hl' : (lines (G ⧸ H)).card * p + 1 = Fintype.card (G ⧸ H) + (lines (G ⧸ H)).card := by
    omega
  nlinarith only [hs, ht, congrArg (fun t : ℕ => t * m) hl']

/-- When the density exceeds m/p, some line through zero contains m points.
Otherwise all lines contain at most m−1. -/
private theorem full_line (h : Strong A) (hp : p.Prime) (hm : p = 3*m+1)
    (he : ∀ x : G, p • x = 0) {k : ℕ} (hn : Fintype.card G = k*p)
    (hlarge : k*m < A.card) :
    ∃ H : AddSubgroup G, Nat.card H = p ∧ (fiber A H 0).card = m := by
  by_contra! hsmall
  have hpoint (H : AddSubgroup G) (hH : H ∈ lines G) : (fiber A H 0).card + 1 ≤ m := by
    have hcard := line_card hp he hH
    exact Nat.lt_of_le_of_ne (zero_bound h hp hm hcard) (hsmall H hcard)
  have hs := sum_le_sum hpoint
  rw [sum_add_distrib, sum_zero_fiber hp he (zero_notMem h), sum_const, smul_eq_mul,
    mul_one, sum_const, smul_eq_mul] at hs
  have hl := lines_card hp he
  rw [Nat.mul_sub, Nat.mul_one] at hl
  have hg : 0 < Fintype.card G := Fintype.card_pos
  have hpos := Nat.le_mul_of_pos_right (lines G).card hp.pos
  have hl' : (lines G).card * p + 1 = k*p + (lines G).card := by omega
  nlinarith only [Nat.mul_le_mul_right p hs, Nat.mul_lt_mul_of_pos_right hlarge hp.pos,
    Nat.mul_le_mul_left (lines G).card (show m ≤ p by omega),
    congrArg (fun t : ℕ => t * m) hl', Nat.zero_le m]

end PrimeBound

open PrimeBound

/-- The ordinary sum-free bound for every elementary abelian group of
prime exponent congruent to 1 modulo 3. -/
theorem Strong.prime_exponent {G : Type*} [AddCommGroup G] [Fintype G] {A : Finset G}
    (h : Strong A) {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1)
    (he : AddMonoid.exponent G = p) : A.card ≤ Fintype.card G / p * (p / 3) := by
  classical
  have hm : p = 3 * (p / 3) + 1 := by omega
  have hex (x : G) : p • x = 0 := by
    rw [← he]
    exact AddMonoid.exponent_nsmul_eq_zero x
  have hdiv : p ∣ Fintype.card G := by
    rw [← he]
    exact AddGroup.exponent_dvd_card
  have hn := (Nat.div_mul_cancel hdiv).symm
  by_contra! hlarge
  obtain ⟨H, hH, haH⟩ := full_line h hp hm hex hn hlarge
  have hb := through_full_line h hp hm hex hH haH
  have hq : Fintype.card (G ⧸ H) = Fintype.card G / p := by
    apply Nat.eq_of_mul_eq_mul_right hp.pos
    have hc := H.card_eq_card_quotient_mul_card_addSubgroup
    rw [hH, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
    exact hc.symm.trans hn
  rw [hq] at hb
  exact hlarge.not_ge hb

end WeakSum
end

/- FourierBase -/
section
/-! Characters and the unnormalized Fourier sums used for the ordinary bound. -/

open scoped ComplexConjugate
open Finset

namespace WeakSum

variable {G : Type*} [AddCommGroup G]

/-- An additive character with values on the complex unit circle. -/
structure UnitChar (χ : G → ℂ) : Prop where
  zero : χ 0 = 1
  add : ∀ x y, χ (x+y) = χ x * χ y
  neg : ∀ x, χ (-x) = conj (χ x)

/-- A symmetric nondegenerate pairing gives a complete set of characters. -/
structure Pairing (P : G → G → ℂ) : Prop where
  char : ∀ i, UnitChar (P i)
  symm : ∀ i j, P i j = P j i
  separates : ∀ i, i ≠ 0 → ∃ j, P i j ≠ 1

noncomputable def fourier (A : Finset G) (χ : G → ℂ) : ℂ := ∑ a ∈ A, χ a

noncomputable def twiceFourier (A : Finset G) (χ : G → ℂ) : ℂ := ∑ a ∈ A, χ (a+a)

/-- The bound to be summed over nontrivial characters. -/
noncomputable def spectralTerm (b : ℝ) (z w : ℂ) : ℝ :=
  b ^ 2 * Complex.normSq w + 47 * b ^ 2 * Complex.normSq z +
  10 * b ^ 2 * (w * conj z).re + 110 * b * Complex.normSq z * z.re

end WeakSum
end

/- Angles -/
section
/-!
# Indexing the fibres of a character

Write a character as a surjective map to a cyclic group followed by the
standard embedding into the unit circle. The arc of real part less than
one half is the middle interval of residues when the order is 1 modulo 6.
-/


open scoped ComplexConjugate
open Real

namespace WeakSum.UnitChar

variable {G : Type*} [AddCommGroup G] {χ : G → ℂ}

private theorem pow_smul (hc : UnitChar χ) (a : G) (r : ℕ) :
    χ (r • a) = χ a ^ r := by
  induction r with
  | zero => rw [zero_smul, hc.zero, pow_zero]
  | succ r ih => rw [succ_nsmul, hc.add, ih, pow_succ]

private theorem lift_roots (hc : UnitChar χ) {q : ℕ} [NeZero q]
    {ζ : ℂ} (hz : IsPrimitiveRoot ζ q) (ha : ∀ a, χ a ^ q = 1) :
    ∃ φ : G →+ ZMod q, ∀ a, ζ ^ (φ a).val = χ a := by
  have ex (a : G) : ∃ j : ZMod q, ζ ^ j.val = χ a := by
    obtain ⟨i, hi, he⟩ := hz.eq_pow_of_pow_eq_one (ha a)
    exact ⟨i, by rwa [ZMod.val_natCast_of_lt hi]⟩
  choose f hf using ex
  have inj {a b : ZMod q} (he : ζ ^ a.val = ζ ^ b.val) : a = b :=
    ZMod.val_injective q (hz.pow_inj a.val_lt b.val_lt he)
  have h0 : f 0 = 0 := by
    apply inj
    rw [hf, hc.zero, ZMod.val_zero, pow_zero]
  have hadd (a b : G) : f (a + b) = f a + f b := by
    apply inj
    have hmod (n : ℕ) : ζ ^ (n % q) = ζ ^ n := by
      rw [hz.eq_orderOf, pow_mod_orderOf]
    rw [hf, hc.add, ZMod.val_add, hmod, pow_add, hf, hf]
  exact ⟨⟨⟨f, h0⟩, hadd⟩, hf⟩

private theorem cyclic_image [Fintype G] (hc : UnitChar χ) :
    ∃ q : ℕ, 0 < q ∧ q ∣ AddMonoid.exponent G ∧
      ∃ φ : G →+ ZMod q, Function.Surjective φ ∧
        ∀ a, Complex.exp (2 * π * Complex.I / q) ^ (φ a).val = χ a := by
  classical
  let H : AddSubgroup G :=
    { carrier := {a | χ a = 1}
      zero_mem' := hc.zero
      add_mem' := by
        intro a b ha hb
        change χ a = 1 at ha
        change χ b = 1 at hb
        change χ (a + b) = 1
        rw [hc.add, ha, hb, one_mul]
      neg_mem' := by
        intro a ha
        change χ a = 1 at ha
        change χ (-a) = 1
        rw [hc.neg, ha, map_one] }
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  let q := Fintype.card (G ⧸ H)
  have hq : 0 < q := Fintype.card_pos
  let _ : NeZero q := ⟨hq.ne'⟩
  have ha (a : G) : χ a ^ q = 1 := by
    rw [← hc.pow_smul]
    have hm : q • a ∈ H := by
      rw [← QuotientAddGroup.eq_zero_iff]
      change QuotientAddGroup.mk' H (q • a) = 0
      rw [map_nsmul]
      exact card_nsmul_eq_zero
    exact hm
  let ζ := Complex.exp (2 * π * Complex.I / q)
  have hz : IsPrimitiveRoot ζ q := Complex.isPrimitiveRoot_exp q hq.ne'
  obtain ⟨φ, hφ⟩ := hc.lift_roots hz ha
  have hk (a : G) : a ∈ H ↔ φ a = 0 := by
    change χ a = 1 ↔ _
    rw [← hφ]
    constructor
    · intro he
      apply ZMod.val_injective q
      apply hz.pow_inj (φ a).val_lt (ZMod.val_lt _)
      rw [he, ZMod.val_zero, pow_zero]
    · intro he
      rw [he, ZMod.val_zero, pow_zero]
  let ψ : G ⧸ H →+ ZMod q :=
    QuotientAddGroup.lift H φ (fun a ha' => (hk a).mp ha')
  have hi : Function.Injective ψ := by
    intro x y he
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective H x
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective H y
    change φ a = φ b at he
    rw [← sub_eq_zero, ← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr
      ((hk _).mpr (by rw [map_sub, he, sub_self]))
  have hb : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hi, by rw [ZMod.card]⟩
  have hs : Function.Surjective φ := by
    intro i
    obtain ⟨j, hj⟩ := hb.2 i
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective H j
    exact ⟨a, hj⟩
  refine ⟨q, hq, ?_, φ, hs, hφ⟩
  obtain ⟨a, ha'⟩ := hs 1
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [← nsmul_one, ← ha', ← map_nsmul, AddMonoid.exponent_nsmul_eq_zero, map_zero]

private theorem cos_lower {q j : ℕ} (hq : 0 < q) (hj : 6 * j ≤ q) :
    (1 : ℝ) / 2 ≤ cos (2 * π * j / q) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hj' : 6 * (j : ℝ) ≤ q := by exact_mod_cast hj
  rw [← cos_pi_div_three]
  apply cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos])
  apply (div_le_iff₀ hq').mpr
  linarith only [mul_le_mul_of_nonneg_left hj' pi_pos.le]

private theorem middle_arc {q j : ℕ} (hq : q % 6 = 1) (hj : j < q)
    (hm : (Complex.exp (2 * π * Complex.I / q) ^ j).re < (1 : ℝ) / 2) :
    q / 6 < j ∧ j ≤ 5 * (q / 6) := by
  have hp : 0 < q := by omega
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hp
  have ha : (j : ℂ) * (2 * π * Complex.I / q) =
      ((2 * π * j / q : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [← Complex.exp_nat_mul, ha, Complex.exp_ofReal_mul_I_re] at hm
  constructor
  · by_contra! hs
    exact (cos_lower hp (show 6 * j ≤ q by omega)).not_gt hm
  · by_contra! hs
    have h := cos_lower hp (show 6 * (q - j) ≤ q by omega)
    have he : 2 * π * ((q - j : ℕ) : ℝ) / q = 2 * π - 2 * π * j / q := by
      rw [Nat.cast_sub hj.le]
      field_simp
    rw [he, cos_two_pi_sub] at h
    exact h.not_gt hm

/-- The arc of real part below one half consists of the middle residues. -/
theorem middle [Fintype G] {A : Finset G} (hc : UnitChar χ)
    (ht : ∀ d : ℕ, d ∣ Fintype.card G → d % 6 = 1)
    (ha : ∀ a ∈ A, (χ a).re < 1 / 2) :
    ∃ q : ℕ, 0 < q ∧ q ∣ AddMonoid.exponent G ∧ q % 6 = 1 ∧
      ∃ φ : G →+ ZMod q, Function.Surjective φ ∧
        ∀ a ∈ A, q / 6 < (φ a).val ∧ (φ a).val ≤ 5 * (q / 6) := by
  obtain ⟨q, hp, hd, φ, hs, hφ⟩ := hc.cyclic_image
  have hq := ht q (hd.trans AddGroup.exponent_dvd_card)
  refine ⟨q, hp, hd, hq, φ, hs, ?_⟩
  let _ : NeZero q := ⟨hp.ne'⟩
  intro a ha'
  exact middle_arc hq (φ a).val_lt (by rw [hφ]; exact ha a ha')

end WeakSum.UnitChar
end

/- Middle -/
section
/-!
# Pairing fibres in the middle of a cyclic quotient

For `q = 6s + 1`, the intervals `(s, 2s]` and `(4s, 5s]` double to the
even and odd indices of `(2s, 4s]` respectively. The fibres over one
index and its double can together hold at most one full fibre of a
sum-free set.
-/


namespace WeakSum

open scoped Classical

variable {G : Type*} [AddCommGroup G] [Fintype G] {A : Finset G} {q : ℕ} [NeZero q]

/-- Translating by a lift of each residue embeds `S × ZMod q` into `G`. -/
private theorem middle_fibre (φ : G →+ ZMod q) (hs : Function.Surjective φ)
    (j : ZMod q) (S : Finset G) (hj : ∀ x ∈ S, φ x = j) :
    S.card ≤ Fintype.card G / q := by
  let r := Function.surjInv hs
  have hr (u : ZMod q) : φ (r u) = u := Function.surjInv_eq hs u
  let f : ↥S × ZMod q → G := fun p => p.1.val + r p.2
  have hf : Function.Injective f := by
    rintro ⟨a, u⟩ ⟨b, v⟩ he
    change a.val + r u = b.val + r v at he
    have hv := congrArg φ he
    rw [map_add, map_add, hj _ a.property, hj _ b.property, hr, hr] at hv
    have huv : u = v := add_left_cancel hv
    subst v
    exact Prod.ext (Subtype.ext (add_right_cancel he)) rfl
  apply (Nat.le_div_iff_mul_le (NeZero.pos q)).mpr
  simpa only [Fintype.card_prod, Fintype.card_coe, ZMod.card] using
    Fintype.card_le_of_injective f hf

private theorem middle_pair (ha : Strong A) (φ : G →+ ZMod q)
    (hs : Function.Surjective φ) (j : ZMod q) :
    ((A.filter fun x => φ x = j) ∪ (A.filter fun x => φ x = j + j)).card ≤
      Fintype.card G / q := by
  let B := A.filter fun x => φ x = j
  let C := A.filter fun x => φ x = j + j
  change (B ∪ C).card ≤ Fintype.card G / q
  by_cases hB : B.Nonempty
  · obtain ⟨x, hx⟩ := hB
    obtain ⟨hxa, hxj⟩ := Finset.mem_filter.mp hx
    let D := B.image (x + ·)
    have hd : Disjoint D C := by
      apply Finset.disjoint_left.mpr
      intro y hy hc
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
      exact ha hxa (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hc).1
    have hD : D.card = B.card :=
      Finset.card_image_of_injective _ (fun _ _ => add_left_cancel)
    have hub : (D ∪ C).card ≤ Fintype.card G / q := by
      apply middle_fibre φ hs (j + j)
      intro y hy
      rcases Finset.mem_union.mp hy with h | h
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h
        rw [map_add, hxj, (Finset.mem_filter.mp hb).2]
      · exact (Finset.mem_filter.mp h).2
    rw [Finset.card_union_of_disjoint hd, hD] at hub
    exact (Finset.card_union_le _ _).trans hub
  · rw [Finset.not_nonempty_iff_eq_empty.mp hB, Finset.empty_union]
    exact middle_fibre φ hs (j + j) C (fun _ h => (Finset.mem_filter.mp h).2)

private theorem middle_index (hq : q % 6 = 1) (z : ZMod q)
    (hz : q / 6 < z.val ∧ z.val ≤ 5 * (q / 6)) :
    ∃ j : ℕ, ((q / 6 < j ∧ j ≤ 2 * (q / 6)) ∨
      (4 * (q / 6) < j ∧ j ≤ 5 * (q / 6))) ∧ (z = ↑j ∨ z = ↑j + ↑j) := by
  by_cases h : z.val ≤ 2 * (q / 6) ∨ 4 * (q / 6) < z.val
  · exact ⟨z.val, by omega, Or.inl (ZMod.natCast_zmod_val z).symm⟩
  by_cases he : z.val % 2 = 0
  · refine ⟨z.val / 2, Or.inl (by omega), Or.inr ?_⟩
    rw [← Nat.cast_add, show z.val / 2 + z.val / 2 = z.val by omega,
      ZMod.natCast_zmod_val]
  · refine ⟨(z.val + q) / 2, Or.inr (by omega), Or.inr ?_⟩
    rw [← Nat.cast_add, show (z.val + q) / 2 + (z.val + q) / 2 = z.val + q by omega,
      Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]

/-- If the projection of an ordinary sum-free set to a cyclic quotient lies
in the middle four sixths, the set occupies at most two sixths of the fibres. -/
theorem Strong.middle (ha : Strong A) {q : ℕ} [NeZero q]
    (hq : q % 6 = 1) (φ : G →+ ZMod q)
    (hs : Function.Surjective φ)
    (hm : ∀ a ∈ A, q / 6 < (φ a).val ∧ (φ a).val ≤ 5 * (q / 6)) :
    A.card ≤ Fintype.card G / q * (q / 3) := by
  let s := q / 6
  let L := (Finset.range s).image fun i => i + (s + 1)
  let R := (Finset.range s).image fun i => i + (4 * s + 1)
  let I := L ∪ R
  have hL : L.card ≤ s := Finset.card_image_le.trans_eq (Finset.card_range s)
  have hR : R.card ≤ s := Finset.card_image_le.trans_eq (Finset.card_range s)
  have hI : I.card ≤ q / 3 := by
    have hi : I.card ≤ L.card + R.card := Finset.card_union_le _ _
    have he : s + s = q / 3 := by unfold s; omega
    exact hi.trans ((Nat.add_le_add hL hR).trans_eq he)
  let P := fun j : ℕ =>
    (A.filter fun a => φ a = ↑j) ∪ (A.filter fun a => φ a = ↑j + ↑j)
  have hsub : A ⊆ I.biUnion P := by
    intro a ha'
    obtain ⟨j, hj, he⟩ := middle_index hq (φ a) (hm a ha')
    apply Finset.mem_biUnion.mpr
    refine ⟨j, Finset.mem_union.mpr ?_, Finset.mem_union.mpr ?_⟩
    · rcases hj with hl | hr
      · refine Or.inl (Finset.mem_image.mpr ⟨j - (s + 1), Finset.mem_range.mpr ?_, ?_⟩)
        all_goals
          unfold s
          omega
      · refine Or.inr (Finset.mem_image.mpr ⟨j - (4 * s + 1), Finset.mem_range.mpr ?_, ?_⟩)
        all_goals
          unfold s
          omega
    · exact he.imp (fun h => Finset.mem_filter.mpr ⟨ha', h⟩)
        (fun h => Finset.mem_filter.mpr ⟨ha', h⟩)
  calc
    A.card ≤ (I.biUnion P).card := Finset.card_le_card hsub
    _ ≤ I.card * (Fintype.card G / q) :=
      Finset.card_biUnion_le_card_mul I P _ (fun j _ => middle_pair ha φ hs ↑j)
    _ ≤ q / 3 * (Fintype.card G / q) := Nat.mul_le_mul_right _ hI
    _ = _ := Nat.mul_comm _ _

end WeakSum
end

/- Pairing -/
section
/-!
# A symmetric nondegenerate pairing on every finite abelian group

The pairing on a cyclic group is obtained by taking powers of a primitive
root of unity. Products multiply the two pairings. Iterating the cyclic
splitting from Structure gives an elementary proof of existence.
-/


open scoped ComplexConjugate
open Real

namespace WeakSum

/-- The basic cyclic character has trivial kernel. -/
theorem standard_character (n : ℕ) [NeZero n] :
    UnitChar (fun x : ZMod n => Complex.exp (2 * π * Complex.I / n) ^ x.val) ∧
    ∀ x : ZMod n, x ≠ 0 → Complex.exp (2 * π * Complex.I / n) ^ x.val ≠ 1 := by
  let ζ := Complex.exp (2 * π * Complex.I / n)
  have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  let χ : ZMod n → ℂ := fun x => ζ ^ x.val
  have hzero : χ 0 = 1 := by simp [χ]
  have hadd (x y : ZMod n) : χ (x + y) = χ x * χ y := by
    have hm (k : ℕ) : ζ ^ (k % n) = ζ ^ k := by
      rw [hζ.eq_orderOf, pow_mod_orderOf]
    change ζ ^ (x + y).val = ζ ^ x.val * ζ ^ y.val
    rw [ZMod.val_add, hm, pow_add]
  change UnitChar χ ∧ ∀ x, x ≠ 0 → χ x ≠ 1
  refine ⟨⟨hzero, hadd, ?_⟩, ?_⟩
  · intro x
    have hn : ‖χ x‖ = 1 := by
      change ‖ζ ^ x.val‖ = 1
      rw [norm_pow, hζ.norm'_eq_one (NeZero.ne n), one_pow]
    have hc : χ x * conj (χ x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
      simp
    calc
      χ (-x) = χ (-x) * (χ x * conj (χ x)) := by rw [hc, mul_one]
      _ = conj (χ x) := by rw [← mul_assoc, ← hadd, neg_add_cancel, hzero, one_mul]
  · intro x hx he
    have hpos : 0 < x.val := Nat.pos_of_ne_zero ((ZMod.val_eq_zero x).not.mpr hx)
    have hd : n ∣ x.val := (hζ.pow_eq_one_iff_dvd x.val).mp he
    exact (not_le_of_gt (ZMod.val_lt x)) (Nat.le_of_dvd hpos hd)

private theorem cyclic_pairing (n : ℕ) [NeZero n] :
    ∃ P : ZMod n → ZMod n → ℂ, Pairing P := by
  let χ : ZMod n → ℂ := fun x => Complex.exp (2 * π * Complex.I / n) ^ x.val
  have hχ : UnitChar χ := (standard_character n).1
  have hsep : ∀ x, x ≠ 0 → χ x ≠ 1 := (standard_character n).2
  refine ⟨fun i j => χ (i * j), ⟨fun i => ⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · change χ (i * 0) = 1
    rw [mul_zero, hχ.zero]
  · intro x y
    change χ (i * (x+y)) = χ (i*x) * χ (i*y)
    rw [mul_add, hχ.add]
  · intro x
    rw [mul_neg, hχ.neg]
  · intro i j
    rw [mul_comm]
  · intro i hi
    refine ⟨1, ?_⟩
    rw [mul_one]
    exact hsep i hi

section Transport

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

private theorem product_pairing {P : G → G → ℂ} {Q : H → H → ℂ}
    (hp : Pairing P) (hq : Pairing Q) :
    Pairing (fun i j : G × H => P i.1 j.1 * Q i.2 j.2) := by
  refine ⟨fun i => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · change P i.1 0 * Q i.2 0 = 1
    rw [(hp.char _).zero, (hq.char _).zero, one_mul]
  · intro x y
    change P i.1 (x.1 + y.1) * Q i.2 (x.2 + y.2) =
      P i.1 x.1 * Q i.2 x.2 * (P i.1 y.1 * Q i.2 y.2)
    rw [(hp.char _).add, (hq.char _).add, mul_mul_mul_comm]
  · intro x
    change P i.1 (-x.1) * Q i.2 (-x.2) = conj (P i.1 x.1 * Q i.2 x.2)
    rw [(hp.char _).neg, (hq.char _).neg, map_mul]
  · intro i j
    rw [hp.symm i.1 j.1, hq.symm i.2 j.2]
  · intro i hi
    by_cases h : i.1 = 0
    · obtain ⟨j, hj⟩ := hq.separates i.2 (fun he => hi (Prod.ext h he))
      refine ⟨(0, j), ?_⟩
      change P i.1 0 * Q i.2 j ≠ 1
      rwa [(hp.char _).zero, one_mul]
    · obtain ⟨j, hj⟩ := hp.separates i.1 h
      refine ⟨(j, 0), ?_⟩
      change P i.1 j * Q i.2 0 ≠ 1
      rwa [(hq.char _).zero, mul_one]

private theorem pullback_pairing (e : G ≃+ H) {P : H → H → ℂ} (hp : Pairing P) :
    Pairing (fun i j => P (e i) (e j)) := by
  refine ⟨fun i => ⟨?_, ?_, ?_⟩, fun i j => hp.symm _ _, ?_⟩
  · rw [map_zero, (hp.char _).zero]
  · intro x y
    rw [map_add, (hp.char _).add]
  · intro x
    rw [map_neg, (hp.char _).neg]
  · intro i hi
    obtain ⟨j, hj⟩ := hp.separates (e i) (fun h => hi (e.injective (h.trans (map_zero e).symm)))
    refine ⟨e.symm j, ?_⟩
    rwa [e.apply_symm_apply]

end Transport

private theorem pairing_of_order (n : ℕ) :
    ∀ (G : Type*) [AddCommGroup G] [Finite G], Nat.card G = n →
      ∃ P : G → G → ℂ, Pairing P := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G inst fG hc
    rcases subsingleton_or_nontrivial G with hs | hs
    · exact ⟨fun _ _ => 1, ⟨fun _ => ⟨rfl, by simp, by simp⟩, fun _ _ => rfl,
        fun i hi => (hi (hs.elim i 0)).elim⟩⟩
    obtain ⟨H, ⟨e⟩⟩ := exists_exponent_factor G
    have hlt : Nat.card H < n := by
      rw [← hc, Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_zmod]
      have h₁ : 1 < AddMonoid.exponent G := AddMonoid.one_lt_exponent
      simpa only [Nat.mul_one] using Nat.mul_lt_mul_of_pos_left h₁ (Nat.card_pos (α := H))
    obtain ⟨P, hp⟩ := ih _ hlt H rfl
    obtain ⟨Q, hq⟩ := cyclic_pairing (AddMonoid.exponent G)
    exact ⟨_, pullback_pairing e (product_pairing hp hq)⟩

/-- Every finite abelian group has a symmetric pairing separating its elements. -/
theorem exists_pairing (G : Type*) [AddCommGroup G] [Fintype G] :
    ∃ P : G → G → ℂ, Pairing P :=
  pairing_of_order _ G rfl

end WeakSum
end

/- Parseval -/
section
/-!
# Orthogonality and the global spectral inequality

All sums are unnormalized. The mixed second and third moments vanish
because the respective equations 2a = b and a+b = c have no solutions
in the ordinary sum-free set. Removing the trivial character makes the
total of the spectral terms strictly negative.
-/


open scoped ComplexConjugate
open Finset

namespace WeakSum

variable {G : Type*} [AddCommGroup G] [Fintype G] {P : G → G → ℂ} {A : Finset G}

theorem Pairing.sum_zero (hp : Pairing P) {i : G} (hi : i ≠ 0) :
    ∑ a : G, P i a = 0 := by
  obtain ⟨j, hj⟩ := hp.separates i hi
  have he : P i j * ∑ a : G, P i a = ∑ a : G, P i a := by
    rw [mul_sum]
    simp_rw [← (hp.char i).add]
    exact Equiv.sum_comp (Equiv.addLeft j) (P i)
  have hz : (P i j - 1) * ∑ a : G, P i a = 0 := by
    rw [sub_mul, one_mul, he, sub_self]
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hj)

private theorem double_injective (ho : Odd (Fintype.card G)) :
    Function.Injective (fun x : G => x + x) := by
  intro x y h
  change x + x = y + y at h
  obtain ⟨k, hk⟩ := ho
  have hcard (z : G) : Fintype.card G • z = 0 := by simp
  have he := (hcard x).trans (hcard y).symm
  rw [hk, add_smul, add_smul, one_smul, one_smul,
    Nat.mul_comm 2 k, mul_smul, mul_smul, two_smul, two_smul, h] at he
  exact add_left_cancel he

theorem Pairing.sum_double_zero (hp : Pairing P) (ho : Odd (Fintype.card G))
    {i : G} (hi : i ≠ 0) : ∑ a : G, P i (a + a) = 0 := by
  let e : G ≃ G := Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (double_injective ho))
  exact (Equiv.sum_comp e (P i)).trans (hp.sum_zero hi)

private theorem Pairing.sum_left (hp : Pairing P) [DecidableEq G] (a : G) :
    ∑ i : G, P i a = if a = 0 then (Fintype.card G : ℂ) else 0 := by
  simp_rw [hp.symm _ a]
  split
  · subst a
    have h0 (i : G) : P 0 i = 1 := (hp.symm 0 i).trans (hp.char i).zero
    simp [h0]
  · rename_i ha
    exact hp.sum_zero ha

/-- Character orthogonality counts coincidences of two maps on A. -/
private theorem Pairing.cross_sum (hp : Pairing P) [DecidableEq G]
    (A : Finset G) (u v : G → G) :
    ∑ i : G, (∑ a ∈ A, P i (u a)) * conj (∑ b ∈ A, P i (v b)) =
      ∑ a ∈ A, ∑ b ∈ A, if u a = v b then (Fintype.card G : ℂ) else 0 := by
  simp only [map_sum, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro a _
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro b _
  have he (i : G) : P i (u a) * conj (P i (v b)) = P i (u a - v b) := by
    rw [sub_eq_add_neg, (hp.char i).add, (hp.char i).neg]
  simp_rw [he, hp.sum_left, sub_eq_zero]

private theorem Pairing.sum_squares (hp : Pairing P) (A : Finset G)
    {u : G → G} (hu : Function.Injective u) :
    ∑ i : G, Complex.normSq (∑ a ∈ A, P i (u a)) = (A.card : ℝ) * Fintype.card G := by
  classical
  have hs := hp.cross_sum A u u
  have hr : ∑ i : G, (∑ a ∈ A, P i (u a)) * conj (∑ b ∈ A, P i (u b)) =
      (A.card : ℂ) * Fintype.card G := by
    rw [hs]
    calc
      _ = ∑ _a ∈ A, (Fintype.card G : ℂ) := by
        refine sum_congr rfl ?_
        intro a ha
        simp [hu.eq_iff, ha]
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hre := congrArg Complex.re hr
  -- Keep conjugation outside each Fourier sum until applying mul_conj.
  simp only [Complex.re_sum, Complex.mul_conj, Complex.ofReal_re] at hre
  simpa only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] using hre

private theorem Strong.mixed_sum (ha : Strong A) (hp : Pairing P) :
    ∑ i : G, (twiceFourier A (P i) * conj (fourier A (P i))).re = 0 := by
  classical
  have hs : ∑ i : G, twiceFourier A (P i) * conj (fourier A (P i)) = 0 := by
    unfold twiceFourier fourier
    rw [hp.cross_sum A (fun a => a + a) (fun b => b)]
    refine sum_eq_zero fun a h₁ => sum_eq_zero fun b h₂ => ?_
    have hne : a + a ≠ b := fun he => ha h₁ h₁ (he.symm ▸ h₂)
    exact ite_eq_right hne
  simpa only [Complex.re_sum, Complex.zero_re] using congrArg Complex.re hs

private theorem Strong.third_sum (ha : Strong A) (hp : Pairing P) :
    ∑ i : G, Complex.normSq (fourier A (P i)) * (fourier A (P i)).re = 0 := by
  classical
  have hs : ∑ i : G, fourier A (P i) * fourier A (P i) * conj (fourier A (P i)) = 0 := by
    have hexp (i : G) :
        fourier A (P i) * fourier A (P i) * conj (fourier A (P i)) =
          ∑ a ∈ A, ∑ b ∈ A, ∑ c ∈ A, P i a * P i b * conj (P i c) := by
      unfold fourier
      rw [map_sum, sum_mul_sum, sum_mul]
      exact sum_congr rfl (fun _ _ => sum_mul_sum _ _ _ _)
    simp_rw [hexp]
    rw [sum_comm]
    apply sum_eq_zero
    intro a h₁
    rw [sum_comm]
    apply sum_eq_zero
    intro b h₂
    rw [sum_comm]
    apply sum_eq_zero
    intro c h₃
    have hne : a + b - c ≠ 0 := sub_ne_zero.mpr (fun he => ha h₁ h₂ (he.symm ▸ h₃))
    have he (i : G) : P i a * P i b * conj (P i c) = P i (a + b - c) := by
      rw [sub_eq_add_neg, (hp.char i).add, (hp.char i).add, (hp.char i).neg]
    simp_rw [he, hp.sum_left, ite_eq_right hne]
  have hr (z : ℂ) : (z * z * conj z).re = Complex.normSq z * z.re := by
    rw [mul_assoc, Complex.mul_conj, mul_comm]
    simp [Complex.mul_re]
  simpa only [Complex.re_sum, hr, Complex.zero_re] using congrArg Complex.re hs

private theorem Strong.spectral_sum (ha : Strong A) (ho : Odd (Fintype.card G))
    (hp : Pairing P) (b : ℝ) :
    ∑ i : G, spectralTerm b (fourier A (P i)) (twiceFourier A (P i)) =
      48 * b^2 * (A.card : ℝ) * Fintype.card G := by
  have hz : ∑ i : G, Complex.normSq (fourier A (P i)) =
      (A.card : ℝ) * Fintype.card G := hp.sum_squares A Function.injective_id
  have hw : ∑ i : G, Complex.normSq (twiceFourier A (P i)) =
      (A.card : ℝ) * Fintype.card G := hp.sum_squares A (double_injective ho)
  have he (i : G) : 110 * b * Complex.normSq (fourier A (P i)) * (fourier A (P i)).re =
      110 * b * (Complex.normSq (fourier A (P i)) * (fourier A (P i)).re) := by
    rw [mul_assoc (110*b)]
  simp only [spectralTerm, he, sum_add_distrib, ← mul_sum, hz, hw,
    ha.mixed_sum hp, ha.third_sum hp]
  ring

private theorem Strong.lt_half (ha : Strong A) (ho : Odd (Fintype.card G)) :
    2 * A.card < Fintype.card G := by
  classical
  rcases A.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
  · simpa [h0] using (Fintype.card_pos : 0 < Fintype.card G)
  let B := A.image (fun a => x+a)
  have hb : B.card = A.card := card_image_of_injective _ (fun _ _ h => add_left_cancel h)
  have hd : Disjoint B A := by
    refine disjoint_left.mpr ?_
    intro a h
    obtain ⟨b, h', rfl⟩ := mem_image.mp h
    exact ha hx h'
  have hs := card_le_univ (B ∪ A)
  rw [card_union_of_disjoint hd, hb] at hs
  obtain ⟨k, hk⟩ := ho
  omega

private theorem spectral_arithmetic {a n : ℝ}
    (hn : 0 < n) (hl : 6 * n ≤ 19 * a) (hh : 2 * a < n) :
    48 * (n - 2 * a)^2 * a * n <
      (n - 2 * a)^2 * (a * a) + 47 * (n - 2 * a)^2 * (a * a) +
      10 * (n - 2 * a)^2 * (a * a) + 110 * (n - 2 * a) * (a * a) * a := by
  have ha : 0 < a := by linarith
  have hq : 48*n^2 - 154*n*a + 6*a^2 < 0 := by
    have hu : 0 ≤ 2890*n - 114*a := by linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) hu, sq_pos_of_pos hn]
  nlinarith only [mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hh) ha) hq]

/-- At density at least 6/19, one nontrivial character has negative
spectral term. -/
theorem Strong.spectral (ha : Strong A) (ho : Odd (Fintype.card G))
    (hlarge : 6 * Fintype.card G ≤ 19 * A.card) (hp : Pairing P) :
    ∃ i, i ≠ 0 ∧ spectralTerm ((Fintype.card G : ℝ) - 2 * A.card)
      (fourier A (P i)) (twiceFourier A (P i)) < 0 := by
  classical
  let b := (Fintype.card G : ℝ) - 2 * A.card
  let f := fun i : G => spectralTerm b (fourier A (P i)) (twiceFourier A (P i))
  have h0 (x : G) : P 0 x = 1 := (hp.symm 0 x).trans (hp.char x).zero
  have hz : fourier A (P 0) = (A.card : ℂ) := by simp [fourier, h0]
  have hw : twiceFourier A (P 0) = (A.card : ℂ) := by simp [twiceFourier, h0]
  have hsum : ∑ i : G, f i < f 0 := by
    have hn : (0 : ℝ) < Fintype.card G := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card G)
    have hl : 6 * (Fintype.card G : ℝ) ≤ 19 * A.card := by exact_mod_cast hlarge
    have hh : 2 * (A.card : ℝ) < Fintype.card G := by exact_mod_cast ha.lt_half ho
    unfold f
    rw [ha.spectral_sum ho hp, hz, hw]
    simp only [spectralTerm, Complex.normSq_natCast, Complex.mul_conj,
      Complex.ofReal_re, Complex.natCast_re]
    exact spectral_arithmetic hn hl hh
  by_contra! h
  have hrest : 0 ≤ ∑ i ∈ univ.erase (0 : G), f i := by
    exact sum_nonneg fun i hi => h i (mem_erase.mp hi).1
  rw [← sum_erase_add _ _ (mem_univ (0 : G))] at hsum
  exact (not_lt_of_ge (le_add_of_nonneg_left hrest)) hsum

end WeakSum
end

/- Moment -/
section
/-!
The two Fourier moments of the complement of A ∪ (x+A) control a mixed
cubic term. A square in the two Fourier coefficients then gives a bound
that can be summed by character orthogonality.
-/


open scoped ComplexConjugate
open Finset

namespace WeakSum

variable {G : Type*} [AddCommGroup G] {A : Finset G}
variable {χ : G → ℂ}

private theorem unit_normSq (hc : UnitChar χ) (y : G) :
    Complex.normSq (χ y) = 1 := by
  have h : χ y * conj (χ y) = 1 := by
    rw [← hc.neg, ← hc.add, add_neg_cancel, hc.zero]
  rw [Complex.mul_conj] at h
  simpa using congrArg Complex.re h

private theorem cut_sums [Fintype G] (ha : Strong A) (hc : UnitChar χ)
    (hs : ∑ a : G, χ a = 0) (hs₂ : ∑ a : G, χ (a+a) = 0) {x : G} (hx : x ∈ A) :
    ∃ C : Finset G,
      (C.card : ℝ) = (Fintype.card G : ℝ) - 2 * A.card ∧
      ∑ a ∈ C, χ a = -((1 + χ x) * fourier A χ) ∧
      ∑ a ∈ C, (χ a)^2 = -((1 + (χ x)^2) * twiceFourier A χ) := by
  classical
  let T := A.image (fun y => x + y)
  have hinj : Set.InjOn (fun y => x + y) (↑A : Set G) :=
    fun _ _ _ _ h => add_left_cancel h
  have hd : Disjoint A T := by
    refine Finset.disjoint_left.mpr ?_
    intro y hy ht
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ht
    exact ha hx hz hy
  have cut (f : G → ℂ) (h : ∑ a : G, f a = 0)
      (hf : ∀ y, f (x+y) = f x * f y) :
      ∑ a ∈ (A ∪ T)ᶜ, f a = -((1 + f x) * ∑ a ∈ A, f a) := by
    have ht : ∑ a ∈ T, f a = f x * ∑ a ∈ A, f a := by
      unfold T
      rw [Finset.sum_image hinj, Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => hf y
    have he := Finset.sum_add_sum_compl (A ∪ T) f
    rw [h, Finset.sum_union hd, ht, ← one_add_mul] at he
    exact eq_neg_of_add_eq_zero_right he
  refine ⟨(A ∪ T)ᶜ, ?_, cut χ hs (hc.add x), ?_⟩
  · have hT : T.card = A.card := Finset.card_image_of_injOn hinj
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ (A ∪ T)),
      Finset.card_union_of_disjoint hd, hT, Nat.cast_add, two_mul]
  · have hh := cut (fun a => χ (a+a)) hs₂ (fun y => by
      rw [add_add_add_comm, hc.add (x+x)])
    unfold twiceFourier
    simpa only [hc.add, pow_two] using hh

private theorem normSq_one_add {p : ℂ} (hp : Complex.normSq p = 1) :
    Complex.normSq (1 + p) = 2 * (1 + p.re) := by
  rw [Complex.normSq_add, hp, Complex.normSq_one, one_mul, Complex.conj_re]
  ring

private theorem phase_identity {p : ℂ} (hp : Complex.normSq p = 1) :
    (1 + p^2) * (1 + conj p)^2 = ((4 * p.re * (1 + p.re) : ℝ) : ℂ) := by
  have h₁ : 1 + p^2 = p * (p + conj p) := by
    rw [mul_add, Complex.mul_conj, hp, Complex.ofReal_one, pow_two, add_comm]
  have h₂ : p * (1 + conj p) = 1 + p := by
    rw [mul_add, Complex.mul_conj, hp, Complex.ofReal_one, mul_one, add_comm]
  have h₃ : (1 + p) * (1 + conj p) = ((2 * (1 + p.re) : ℝ) : ℂ) := by
    rw [← normSq_one_add hp, ← Complex.mul_conj, map_add, map_one]
  rw [h₁, Complex.add_conj]
  calc
    _ = ((2 * p.re : ℝ) : ℂ) * ((p * (1 + conj p)) * (1 + conj p)) := by ring
    _ = _ := by rw [h₂, h₃, ← Complex.ofReal_mul]; congr 1; ring

private theorem point_square (v : ℂ) (hc : UnitChar χ) (y : G) :
    2 * (χ y * conj v).re^2 =
      Complex.normSq v + ((χ y)^2 * (conj v)^2).re := by
  have h (a : ℂ) : 2 * a.re^2 = Complex.normSq a + (a^2).re := by
    rw [Complex.normSq_apply, pow_two a, Complex.mul_re]
    ring
  rw [h, Complex.normSq_mul, unit_normSq hc, Complex.normSq_conj, one_mul, mul_pow]

private theorem mixed_phase {p : ℂ} (hp : Complex.normSq p = 1) (z w : ℂ) :
    (-((1 + p^2)*w) * conj ((1+p)*z)^2).re =
      -(4 * p.re * (1+p.re)) * (w * (conj z)^2).re := by
  have h : -((1 + p^2)*w) * conj ((1+p)*z)^2 =
      -((1+p^2) * (1 + conj p)^2) * (w * (conj z)^2) := by
    rw [map_mul, map_add, map_one]
    ring
  rw [h, phase_identity hp, ← Complex.ofReal_neg, Complex.mul_re,
    Complex.ofReal_im, Complex.ofReal_re, zero_mul, sub_zero]

/-- The first two moments of the real projection along (1+p)z.
The first inequality is Cauchy–Schwarz, the second bounds the projection
by the length of its direction vector. -/
private theorem cut_moment (hc : UnitChar χ) (C : Finset G) (b : ℝ) (p z w : ℂ)
    (hp : Complex.normSq p = 1) (hb : (C.card : ℝ) = b)
    (hs : ∑ a ∈ C, χ a = -((1 + p) * z))
    (hs₂ : ∑ a ∈ C, (χ a)^2 = -((1 + p^2) * w)) :
    ∃ R : ℝ, (2 * (1 + p.re) * Complex.normSq z)^2 ≤ b * R ∧
      R ≤ b * (2 * (1 + p.re) * Complex.normSq z) ∧
      2 * R = b * (2 * (1 + p.re) * Complex.normSq z) -
        4 * p.re * (1+p.re) * (w * (conj z)^2).re := by
  let v := (1+p)*z
  let r := fun a => (χ a * conj v).re
  have hv : Complex.normSq v = 2 * (1 + p.re) * Complex.normSq z := by
    unfold v
    rw [Complex.normSq_mul, normSq_one_add hp]
  have hsum : ∑ a ∈ C, r a = -Complex.normSq v := by
    unfold r
    rw [← Complex.re_sum, ← Finset.sum_mul, hs]
    change (-v * conj v).re = _
    rw [neg_mul, Complex.mul_conj, Complex.neg_re, Complex.ofReal_re]
  rw [← hv]
  refine ⟨∑ a ∈ C, (r a)^2, ?_, ?_, ?_⟩
  · have h := Finset.sum_mul_sq_le_sq_mul_sq C (fun _ => (1 : ℝ)) r
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      hb, hsum, neg_sq] at h
    exact h
  · calc
      _ ≤ ∑ _a ∈ C, Complex.normSq v := by
        apply Finset.sum_le_sum
        intro a _
        have h := Complex.re_sq_le_normSq (χ a * conj v)
        rw [Complex.normSq_mul, unit_normSq hc, Complex.normSq_conj, one_mul] at h
        exact (pow_two _).le.trans h
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hb]
  · unfold r
    rw [Finset.mul_sum]
    simp_rw [point_square v hc]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hb,
      ← Complex.re_sum, ← Finset.sum_mul, hs₂]
    unfold v
    rw [mixed_phase hp, neg_mul, sub_eq_add_neg]

private theorem real_moment {b t X Y R : ℝ} (hb : 0 < b)
    (ht : 1 / 2 ≤ t) (ht' : t ≤ 1) (hX : 0 ≤ X)
    (hs : (2 * (1+t) * X)^2 ≤ b * R)
    (hr : R ≤ b * (2 * (1+t) * X))
    (he : 2 * R = b * (2 * (1+t) * X) - 4 * t * (1+t) * Y) :
    2 * b * Y ≤ (2 * b^2 - 11 * X) * X := by
  have ht₀ : 0 < t := by linarith
  have hu : 2 * (1+t) * X ≤ b^2 := by
    by_contra! h
    have hu₀ : 0 < 2 * (1+t) * X := lt_of_le_of_lt (sq_nonneg _) h
    have hh := mul_lt_mul_of_pos_right h hu₀
    linarith only [hh, hs, mul_le_mul_of_nonneg_left hr hb.le]
  have h₃ : 3 * X ≤ b^2 := by
    linarith only [hu, mul_le_mul_of_nonneg_right ht hX]
  -- (1-2t)(b²-3X) + (t-1)X gives a uniform slope for all t in [1/2,1].
  have hbnd : (1-2*t)*b^2 + (7*t-4)*X ≤ 0 := by
    have h₁ := mul_nonpos_of_nonpos_of_nonneg
      (show 1-2*t ≤ 0 by linarith) (sub_nonneg.mpr h₃)
    have h₂ := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht') hX
    linarith only [h₁, h₂]
  have hmain : 2*t*b*Y ≤ (b^2 - 4*(1+t)*X)*X := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(1+t) by linarith)
    have he' := congrArg (fun a : ℝ => b * a) he
    linarith only [hs, he']
  apply le_of_mul_le_mul_left _ ht₀
  linarith only [hmain, mul_nonpos_of_nonpos_of_nonneg hbnd hX]

private theorem square_expansion (b c d : ℝ) (z w : ℂ) :
    Complex.normSq ((b : ℂ)*w + ((c*b : ℝ) : ℂ)*z + (d : ℂ)*z^2) =
      b^2 * Complex.normSq w + (c*b)^2 * Complex.normSq z +
      d^2 * (Complex.normSq z)^2 + 2*c*b^2 * (w * conj z).re +
      2*d*b * (w * (conj z)^2).re + 2*c*d*b * Complex.normSq z * z.re := by
  simp only [pow_two, Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- If A meets the near arc of a nontrivial character, a weighted combination
of its first and second Fourier coefficients has nonnegative sign. -/
theorem Strong.moment [Fintype G] (ha : Strong A) (hc : UnitChar χ)
    (hs : ∑ a : G, χ a = 0) (hs₂ : ∑ a : G, χ (a+a) = 0)
    (hb : 0 < (Fintype.card G : ℝ) - 2 * A.card)
    (hp : ∃ x ∈ A, (1 : ℝ) / 2 ≤ (χ x).re) :
    0 ≤ spectralTerm ((Fintype.card G : ℝ) - 2 * A.card) (fourier A χ)
      (twiceFourier A χ) := by
  obtain ⟨x, hx, ht⟩ := hp
  let b : ℝ := (Fintype.card G : ℝ) - 2 * A.card
  let z := fourier A χ
  let w := twiceFourier A χ
  have ht' : (χ x).re ≤ 1 := by
    have h := Complex.re_sq_le_normSq (χ x)
    rw [unit_normSq hc] at h
    nlinarith
  obtain ⟨C, hC, h₁, h₂⟩ := cut_sums ha hc hs hs₂ hx
  obtain ⟨R, hcs, hr, he⟩ := cut_moment hc C b (χ x) z w (unit_normSq hc x) hC h₁ h₂
  have hm := real_moment hb ht ht' (Complex.normSq_nonneg z) hcs hr he
  -- The coefficient 11 cancels the fourth power of the first moment.
  have hsq := (Complex.normSq_nonneg _).trans_eq (square_expansion b 5 11 z w)
  change 0 ≤ spectralTerm b z w
  unfold spectralTerm
  change 2 * b * (w * (conj z)^2).re ≤ (2*b^2 - 11*Complex.normSq z) * Complex.normSq z at hm
  linarith only [hsq, hm]

end WeakSum
end

/- Ordinary -/
section
/-!
# The ordinary type III bound

Use the two Fourier moments at density at least 6/19. In type III the
only smaller exponents are 1, 7, 13. The latter two are covered by the
elementary prime-exponent argument.
-/


namespace WeakSum

variable {G : Type*} [AddCommGroup G] [Fintype G] {A : Finset G}

/-- A nontrivial character maps the set strictly inside the arc whose
real part is less than 1/2. -/
theorem Strong.character_arc (ha : Strong A) (ho : Odd (Fintype.card G))
    (hl : 6 * Fintype.card G ≤ 19 * A.card) :
    ∃ χ : G → ℂ, UnitChar χ ∧ (∃ a, χ a ≠ 1) ∧ ∀ a ∈ A, (χ a).re < 1 / 2 := by
  obtain ⟨P, hp⟩ := exists_pairing G
  obtain ⟨i, hi, he⟩ := ha.spectral ho hl hp
  refine ⟨P i, hp.char i, hp.separates i hi, ?_⟩
  have hb : 0 < (Fintype.card G : ℝ) - 2 * A.card := by
    apply sub_pos.mpr
    have hh := ha.half
    obtain ⟨k, hk⟩ := ho
    exact_mod_cast (show 2 * A.card < Fintype.card G by omega)
  intro a ha'
  by_contra! h
  exact he.not_ge (ha.moment (hp.char i) (hp.sum_zero hi) (hp.sum_double_zero ho hi)
    hb ⟨a, ha', h⟩)

private theorem threshold {n m : ℕ} (hd : m ∣ n) (hr : m % 3 = 1) (hm : 19 ≤ m) :
    6 * n ≤ 19 * (n / m * (m / 3)) := by
  have hs : 6 * m ≤ 19 * (m / 3) := by omega
  calc
    _ = n / m * (6 * m) := by rw [mul_left_comm, Nat.div_mul_cancel hd]
    _ ≤ n / m * (19 * (m / 3)) := Nat.mul_le_mul_left _ hs
    _ = _ := by rw [mul_left_comm]

/-- A proof of the type III upper bound of Green and Ruzsa. -/
theorem Strong.typeIII_bound (ha : Strong A) (ht : TypeIII (Fintype.card G)) :
    A.card ≤ Fintype.card G / AddMonoid.exponent G * (AddMonoid.exponent G / 3) := by
  have hd : AddMonoid.exponent G ∣ Fintype.card G := AddGroup.exponent_dvd_card
  have hm := ht.divisors _ hd
  by_cases hlarge : 19 ≤ AddMonoid.exponent G
  · by_contra! h
    have hl := (threshold hd (ht.rem hd) hlarge).trans (Nat.mul_le_mul_left 19 h.le)
    obtain ⟨χ, hc, _, he⟩ := ha.character_arc (odd_of_not_typeI ht.1) hl
    obtain ⟨q, hq, hdq, hr, φ, hs, hφ⟩ := hc.middle ht.divisors he
    let _ : NeZero q := ⟨hq.ne'⟩
    exact h.not_ge ((ha.middle hr φ hs hφ).trans (quotient_bound hdq hd))
  rcases (show AddMonoid.exponent G = 1 ∨ AddMonoid.exponent G = 7 ∨
    AddMonoid.exponent G = 13 by omega) with h | h | h
  · have he (a : G) : a = 0 := by
      simpa only [h, one_smul] using AddMonoid.exponent_nsmul_eq_zero a
    have hz : A = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro a hx
      exact ha hx hx (by rw [he (a + a), ← he a]; exact hx)
    simp [hz]
  · exact ha.prime_exponent (p := 7) (by decide) rfl h |>.trans_eq (by rw [h])
  · exact ha.prime_exponent (p := 13) (by decide) rfl h |>.trans_eq (by rw [h])

end WeakSum
end

/- Classification -/
section
/-!
# Exact weak and ordinary sum-free maxima

The theorem `classification` treats all finite abelian groups. The
equivalent relation between the two maxima is given by `gap`.
-/


namespace WeakSum

/-- Exact maxima for groups all of whose prime factors are 1 modulo 3. -/
theorem typeIII_maxima (G : Type*) [AddCommGroup G] [Fintype G]
    (ht : TypeIII (Fintype.card G)) :
    Maximum (Strong (G := G))
      (Fintype.card G / AddMonoid.exponent G * (AddMonoid.exponent G / 3)) ∧
    Maximum (Weak (G := G))
      (Fintype.card G / AddMonoid.exponent G * (AddMonoid.exponent G / 3) + 1) := by
  obtain ⟨φ, hs⟩ := exists_surjective_exponent G
  have hd : AddMonoid.exponent G ∣ Fintype.card G := AddGroup.exponent_dvd_card
  have hm := ht.rem hd
  let _ : NeZero (AddMonoid.exponent G) := ⟨by omega⟩
  obtain ⟨A, ha, ha'⟩ := lower_strong φ hs
  obtain ⟨B, hb, hb'⟩ := lower_typeIII φ hs hm
  rw [Nat.card_eq_fintype_card, show (AddMonoid.exponent G + 1) / 3 =
    AddMonoid.exponent G / 3 by omega] at ha'
  rw [Nat.card_eq_fintype_card] at hb'
  refine ⟨⟨⟨A, ha, ha'⟩, fun _ h => h.typeIII_bound ht⟩, ⟨⟨B, hb, hb'⟩, ?_⟩⟩
  intro S h
  by_cases h' : Strong S
  · exact (h'.typeIII_bound ht).trans (Nat.le_succ _)
  · exact h.nonStrong_bound h'

/-- The two exact maxima for all finite abelian groups, including the trivial group. -/
theorem classification (G : Type*) [AddCommGroup G] [Fintype G] :
    Maximum (Strong (G := G)) (ordinarySize (Fintype.card G) (AddMonoid.exponent G)) ∧
    Maximum (Weak (G := G)) (ordinarySize (Fintype.card G) (AddMonoid.exponent G) +
      extra (Fintype.card G) (AddMonoid.exponent G)) := by
  classical
  by_cases hi : TypeI (Fintype.card G)
  · rw [ordinarySize, dite_eq_left hi, extra, ite_eq_left (Or.inl hi), add_zero]
    exact typeI_maxima G (Nat.find_spec hi) (fun _ hp => Nat.find_min' hi hp)
  rw [ordinarySize, dite_eq_right hi, extra]
  by_cases h3 : 3 ∣ Fintype.card G
  · have ht : TypeII (Fintype.card G) := ⟨hi, h3⟩
    rw [ite_eq_left h3]
    refine ⟨typeII_strong G ht, ?_⟩
    have h := typeII_weak G ht
    by_cases he : Fintype.card G ≤ 3 * AddMonoid.exponent G
    · simpa [hi, h3, he, not_lt.mpr he] using h
    · simpa [hi, h3, he, lt_of_not_ge he] using h
  · rw [ite_eq_right h3, ite_eq_right (by simp [hi, h3])]
    exact typeIII_maxima G ⟨hi, h3⟩

/-- A relation-only version independent of the formula for the ordinary maximum. -/
theorem gap {G : Type*} [AddCommGroup G] [Fintype G] {u v : ℕ}
    (hu : Maximum (Strong (G := G)) u) (hv : Maximum (Weak (G := G)) v) :
    v = u + extra (Fintype.card G) (AddMonoid.exponent G) := by
  obtain ⟨h₁, h₂⟩ := classification G
  rw [hu.unique h₁, hv.unique h₂]

end WeakSum
end

/- Result -/
section
/-!
# Peter Francis's type III question

In *Maximal Sizes of Weak (2,1)-Sum-Free Sets in Finite Abelian Groups*
(2020), §4 asks for equality in Theorem 14. In the statements below the
divisor condition is exactly the definition in §3.3. All divisors of 1
are included, so the one-element group is covered as well.
-/


namespace WeakSum

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem typeIII_iff {n : ℕ} :
    TypeIII n ↔ ∀ d : ℕ, d ∣ n → d % 3 = 1 := by
  refine ⟨fun ht _ hd => ht.rem hd, fun h => ?_⟩
  constructor
  · rintro ⟨p, _, hp, hm⟩
    have := h p hp
    omega
  · intro h3
    have := h 3 h3
    omega

/-- Exact numerical solution. The maxima include existence of the extremizers. -/
theorem francis_typeIII (G : Type*) [AddCommGroup G] [Fintype G]
    (ht : ∀ d : ℕ, d ∣ Fintype.card G → d % 3 = 1) :
    Maximum (Strong (G := G))
      (Fintype.card G / AddMonoid.exponent G * (AddMonoid.exponent G / 3)) ∧
    Maximum (Weak (G := G))
      (Fintype.card G / AddMonoid.exponent G * (AddMonoid.exponent G / 3) + 1) :=
  typeIII_maxima G (typeIII_iff.mpr ht)

/-- Francis's question, stated without reference to the group exponent. -/
theorem francis (G : Type*) [AddCommGroup G] [Fintype G]
    (ht : ∀ d : ℕ, d ∣ Fintype.card G → d % 3 = 1) :
    ∃ u : ℕ, Maximum (Strong (G := G)) u ∧ Maximum (Weak (G := G)) (u + 1) :=
  ⟨_, francis_typeIII G ht⟩

/-- The complete comparison for all finite abelian groups, given the two
attained maxima. It applies even when the order is divisible by 2 or 3. -/
theorem weak_vs_ordinary {u v : ℕ}
    (hu : Maximum (Strong (G := G)) u) (hv : Maximum (Weak (G := G)) v) :
    (v = u ∨ v = u + 1) ∧
    (v = u + 1 ↔
      (∀ p : ℕ, p.Prime → p ∣ Fintype.card G → p % 3 ≠ 2) ∧
      (3 ∣ Fintype.card G → Fintype.card G ≤ 3 * AddMonoid.exponent G)) := by
  classical
  have he := gap hu hv
  have hi : (∀ p : ℕ, p.Prime → p ∣ Fintype.card G → p % 3 ≠ 2) ↔
      ¬ TypeI (Fintype.card G) := by
    constructor
    · rintro h ⟨p,hp,hd,hm⟩
      exact h p hp hd hm
    · exact fun h p hp hd hm => h ⟨p,hp,hd,hm⟩
  rw [hi, he, extra]
  split
  · rename_i hx
    refine ⟨.inl (add_zero _), iff_of_false (by omega) ?_⟩
    rintro ⟨hn, h3⟩
    exact hx.elim hn (fun h => h.2.not_ge (h3 h.1))
  · rename_i hx
    exact ⟨.inr rfl, iff_of_true rfl ⟨fun h => hx (.inl h),
      fun h3 => le_of_not_gt (fun h => hx (.inr ⟨h3, h⟩))⟩⟩

/-- The precise correction to Bajnok's rank-two prediction. The extra
condition on the gcd is only needed when the order is divisible by three. -/
theorem rank_two_gap {r s : ℕ} [NeZero r] [NeZero s] {u v : ℕ}
    (hu : Maximum (Strong (G := ZMod r × ZMod s)) u)
    (hv : Maximum (Weak (G := ZMod r × ZMod s)) v) :
    (v = u ∨ v = u + 1) ∧
    (v = u + 1 ↔
      (∀ p : ℕ, p.Prime → p ∣ r*s → p % 3 ≠ 2) ∧ (3 ∣ r*s → Nat.gcd r s ≤ 3)) := by
  have hc : Fintype.card (ZMod r × ZMod s) = r*s := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
  have he : AddMonoid.exponent (ZMod r × ZMod s) = Nat.lcm r s := by
    rw [AddMonoid.exponent_prod, ← ringChar_eq_addMonoidExponent,
      ← ringChar_eq_addMonoidExponent, ZMod.ringChar_zmod_n, ZMod.ringChar_zmod_n]
    rfl
  have hl := Nat.lcm_pos (NeZero.pos r) (NeZero.pos s)
  have hi : r*s ≤ 3 * Nat.lcm r s ↔ Nat.gcd r s ≤ 3 := by
    calc
      _ ↔ Nat.gcd r s * Nat.lcm r s ≤ 3 * Nat.lcm r s := by rw [Nat.gcd_mul_lcm]
      _ ↔ _ := ⟨fun h => Nat.le_of_mul_le_mul_right h hl, fun h => Nat.mul_le_mul_right _ h⟩
  simpa only [hc, he, hi] using weak_vs_ordinary hu hv

private theorem rounded_formula {n d : ℕ} (hd : d ∣ n) (hm : d % 3 = 1) :
    3 * (n / d * (d / 3)) + n / d = n := by
  calc
    _ = n / d * (3 * (d / 3) + 1) := by ring
    _ = _ := by rw [show 3 * (d / 3) + 1 = d by omega, Nat.div_mul_cancel hd]

/-- Every doubled pair in a type III weak extremizer starts at a point
of largest possible order. -/
theorem extremal_double {A : Finset G} (ht : TypeIII (Fintype.card G))
    (h : Weak A) (hmax : Maximum (Weak (G := G)) A.card)
    {x : G} (hx : x ∈ A) (hxx : x + x ∈ A) :
    addOrderOf x = AddMonoid.exponent G := by
  have hk : AddMonoid.exponent G ∣ Fintype.card G := AddGroup.exponent_dvd_card
  have hd := (AddMonoid.addOrder_dvd_exponent x).trans hk
  have he := hmax.unique (typeIII_maxima G ht).2
  have hb := h.order_bound hx hxx
  have hf := rounded_formula hk (ht.rem hk)
  have hg := rounded_formula hd (ht.rem hd)
  have hle : Fintype.card G / addOrderOf x ≤ Fintype.card G / AddMonoid.exponent G :=
    by omega
  have hp : 0 < Fintype.card G / addOrderOf x :=
    Nat.div_pos (Nat.le_of_dvd Fintype.card_pos hd) (addOrderOf_pos x)
  apply le_antisymm (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hk Fintype.card_pos)
    (AddMonoid.addOrder_dvd_exponent x))
  by_contra! hlt
  have hbad := (Nat.mul_lt_mul_of_pos_left hlt hp).trans_le
    (Nat.mul_le_mul_right (AddMonoid.exponent G) hle)
  rw [Nat.div_mul_cancel hd, Nat.div_mul_cancel hk] at hbad
  exact (lt_irrefl _ hbad)

/-- In a maximum weak set there is a doubled pair, and every such pair
gives the same exact number of remaining points in every coset. -/
theorem extremal_cosets {A : Finset G} (ht : TypeIII (Fintype.card G))
    (h : Weak A) (hmax : Maximum (Weak (G := G)) A.card) :
    (∃ x ∈ A, x + x ∈ A) ∧
    ∀ x ∈ A, x + x ∈ A →
      addOrderOf x = AddMonoid.exponent G ∧ Balanced A x (AddMonoid.exponent G / 3) := by
  have he := hmax.unique (typeIII_maxima G ht).2
  constructor
  · apply h.has_double
    intro ha
    have := ha.typeIII_bound ht
    omega
  intro x hx hxx
  have ho := extremal_double ht h hmax hx hxx
  exact ⟨ho, by rw [← ho]; exact (h.packing hx hxx).2 (by rw [ho]; exact he)⟩

end WeakSum
end

#print axioms WeakSum.Weak.nonStrong_bound
#print axioms WeakSum.typeI_maxima
#print axioms WeakSum.typeII_weak
#print axioms WeakSum.lower_typeIII
#print axioms WeakSum.Strong.prime_exponent
#print axioms WeakSum.Strong.character_arc
#print axioms WeakSum.Strong.typeIII_bound
#print axioms WeakSum.typeIII_maxima
#print axioms WeakSum.classification
#print axioms WeakSum.francis_typeIII
#print axioms WeakSum.francis
#print axioms WeakSum.weak_vs_ordinary
#print axioms WeakSum.rank_two_gap
#print axioms WeakSum.extremal_cosets

end
end
public section
set_option autoImplicit false in
theorem FrancisTypeIII : (
∀ (G : Type*) [AddCommGroup G] [Fintype G],
  (∀ d : ℕ, d ∣ Fintype.card G → d % 3 = 1) →
  let maximum := fun (P : Finset G → Prop) (u : ℕ) =>
    (∃ A : Finset G, P A ∧ A.card = u) ∧ (∀ A, P A → A.card ≤ u)
  let ordinary := fun (A : Finset G) =>
    ∀ ⦃a b : G⦄, a ∈ A → b ∈ A → a + b ∉ A
  let weak := fun (A : Finset G) =>
    ∀ ⦃a b : G⦄, a ∈ A → b ∈ A → a + b ∈ A → a = b
  ∃ u : ℕ, maximum ordinary u ∧ maximum weak (u + 1)
) := by
  intro G instG instF ht
  exact WeakSum.francis G ht