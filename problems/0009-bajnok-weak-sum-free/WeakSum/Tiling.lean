module

public import WeakSum.Basic

@[expose] public section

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
