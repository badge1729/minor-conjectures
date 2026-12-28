module

public import WeakSum.Bounds

/-!
# A separate short obstruction inside the subgroup killed by nine

For a doubled pair starting at x, suppose x = 3u. A second independent
triple 3v leads to a progression a-d, a, a+d in the weak set with 3d = x.
The next three doublings force both 4(a+d) and 8(a+d) into the set,
contradicting the order-three rule. No search over subsets is needed.
-/

@[expose] public section
namespace WeakSum.Cover
variable {G : Type*} [AddCommGroup G] {A : Finset G} {x : G}

private def Line (x y : G) : Prop := y = 0 ∨ y = x ∨ y = -x

private theorem Line.plus {a b : G} (tx : Tors x) (ha : Line x a) (hb : Line x b) :
    Line x (a+b) := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp [Line, tx.double, ← neg_add]

private theorem liftX (C : Cover A x) (u : G) : ∃ p, Line x p ∧ u + p ∈ A := by
  rcases C.cover u with h | h | h
  · exact ⟨0, .inl rfl, by simpa⟩
  · exact ⟨x, .inr (.inl rfl), h⟩
  · exact ⟨-x, .inr (.inr rfl), by simpa [sub_eq_add_neg] using h⟩

private theorem Line.tors {a : G} (tx : Tors x) (ha : Line x a) : Tors a := by
  rcases ha with rfl | rfl | rfl
  · exact tors_zero
  · exact tx
  · exact tx.neg

private theorem forbid (C : Cover A x) {a b : G} (ha : a ∈ A) (hb : b ∈ A)
    (na : ¬ Tors a) : a+b ∉ A := by
  intro h
  rw [← C.weak ha hb h] at h
  exact na (C.doubles a ha h)

/-- For either orientation of the axis, a point with both neighbours
excluded must belong to the set. -/
private theorem forced (C : Cover A x) {p : G} (hp : p = x ∨ p = -x) {z : G}
    (hn : z+p ∉ A) (hm : z-p ∉ A) : z ∈ A := by
  rcases hp with rfl | rfl
  · exact ((C.cover z).resolve_right (not_or.mpr ⟨hn, hm⟩))
  · rw [sub_neg_eq_add] at hm
    rw [← sub_eq_add_neg] at hn
    exact (C.cover z).resolve_right (not_or.mpr ⟨hm, hn⟩)

variable [Fintype G]

/-- The progression is written as c,a,b, with b+c=2a. Orient it so
that 2a+p is present, where p is three times the step. -/
private theorem forward (C : Cover A x) (ho : Odd (Fintype.card G))
    {a b c p : G} (hp : p = x ∨ p = -x)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (na : ¬ Tors a) (nb : ¬ Tors b) (nc : ¬ Tors c)
    (nine : Tors ((3 : ℕ) • b)) (step : (3 : ℕ) • b = (3 : ℕ) • a + p)
    (ap : b+c = a+a) (two : a+a+p ∈ A) : False := by
  have tp : Tors p := by
    rcases hp with e | e
    · rw [e]; exact C.tx
    · rw [e]; exact C.tx.neg
  have ep : p = (3 : ℕ) • b - (3 : ℕ) • a := by rw [step]; abel
  have ec : c = a+a-b := by rw [← ap]; abel
  have U : a+b+p ∈ A := by
    apply C.forced hp
    · rw [add_assoc, tp.double, ← sub_eq_add_neg,
        show a+b-p = c+c by rw [ec, ep]; abel]
      exact C.forbid hc hc nc
    · rw [show a+b+p-p = a+b by abel]
      exact C.forbid ha hb na
  have V : a+c-p ∈ A := by
    apply C.forced hp
    · rw [sub_add_cancel]
      exact C.forbid ha hc na
    · rw [show a+c-p-p = a+c-(p+p) by abel, tp.double, sub_neg_eq_add,
        show a+c+p = b+b by rw [ec, ep]; abel]
      exact C.forbid hb hb nb
  have nU : ¬ Tors (a+a+p) := by
    rwa [tors_add_right_iff tp, tors_double_iff ho]
  have nV : ¬ Tors (a+c-p) := by
    rw [show a+c-p = b+b-(p+p) by rw [ec,ep]; abel, sub_eq_add_neg,
        tors_add_right_iff (tp.add tp).neg, tors_double_iff ho]
    exact nb
  let z := b+b+(b+b)
  have zmem : z ∈ A := by
    apply C.forced hp
    · rw [show z+p = a+a+p+(a+b+p) by unfold z; rw [ep]; abel]
      exact C.forbid two U nU
    · have eq : z-p = (a+c-p)+(a+c-p) := by
        calc
          z-p = (a+c-p)+(a+c-p)+(p+p+p) := by unfold z; rw [ec,ep]; abel
          _ = _ := by rw [tp.double, neg_add_cancel, add_zero]
      rw [eq]
      exact C.forbid V V nV
  have nz : ¬ Tors z := by
    unfold z
    rwa [tors_double_iff ho, tors_double_iff ho]
  apply C.forbid zmem zmem nz
  have ez : z+z = -b := by
    apply eq_neg_of_add_eq_zero_left
    rw [show z+z+b = (3 : ℕ) • ((3 : ℕ) • b) by unfold z; abel]
    exact nine
  rw [ez]
  exact C.symm _ hb

private theorem progression (C : Cover A x) (ho : Odd (Fintype.card G))
    {a b c : G} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (na : ¬ Tors a) (nb : ¬ Tors b) (nc : ¬ Tors c)
    (nine : Tors ((3 : ℕ) • a)) (step : (3 : ℕ) • b = (3 : ℕ) • a + x)
    (sum : a+b+c = (3 : ℕ) • a) : False := by
  have ap : b+c = a+a := by
    apply add_left_cancel (a := a)
    rw [← add_assoc, sum]
    abel
  have rev : (3 : ℕ) • c = (3 : ℕ) • a + -x := by
    rw [show c = a+a-b by rw [← ap]; abel, smul_sub, smul_add, step]
    abel
  rcases (C.cover (a+a)).resolve_left (C.forbid ha ha na) with e | e
  · exact C.forward ho (.inl rfl) ha hb hc na nb nc
      (by rw [step]; exact nine.add C.tx) step ap e
  · rw [sub_eq_add_neg] at e
    exact C.forward ho (.inr rfl) ha hc hb na nc nb
      (by rw [rev]; exact nine.add C.tx.neg) rev ((add_comm c b).trans ap) e

/-- If x is divisible by three, every triple killed by three lies on its
line. In particular two independent lifts of order nine are impossible. -/
theorem triples_on_line (C : Cover A x) (ho : Odd (Fintype.card G))
    (u v : G) (hu : (3 : ℕ) • u = x) (hv : Tors ((3 : ℕ) • v)) :
    (3 : ℕ) • v = 0 ∨ (3 : ℕ) • v = x ∨ (3 : ℕ) • v = -x := by
  by_contra h
  obtain ⟨p,hp,ha⟩ := C.liftX v
  obtain ⟨q,hq,hb⟩ := C.liftX (v+u)
  obtain ⟨r,hr,hc⟩ := C.liftX (v-u)
  let a := v+p
  let b := v+u+q
  let c := v-u+r
  let t := (3 : ℕ) • v
  have ei : (3 : ℕ) • a = t := by
    unfold a t
    rw [smul_add, show (3 : ℕ) • p = 0 from hp.tors C.tx, add_zero]
  have ej : (3 : ℕ) • b = t+x := by
    unfold b t
    rw [smul_add, smul_add, show (3 : ℕ) • q = 0 from hq.tors C.tx, add_zero, hu]
  have ek : (3 : ℕ) • c = t-x := by
    unfold c t
    rw [smul_add, smul_sub, show (3 : ℕ) • r = 0 from hr.tors C.tx, add_zero, hu]
  have na : ¬ Tors a := fun e => h (.inl (ei.symm.trans e))
  have nb : ¬ Tors b := fun e => h (.inr (.inr (eq_neg_of_add_eq_zero_left (ej.symm.trans e))))
  have nc : ¬ Tors c := fun e => h (.inr (.inl (sub_eq_zero.mp (ek.symm.trans e))))
  have sum : a+b+c = t+(p+q+r) := by unfold a b c t; abel
  have line := (hp.plus C.tx hq).plus C.tx hr
  rcases line with E | E | E
  · exact C.progression ho ha hb hc na nb nc (by rw [ei]; exact hv)
      (by rw [ej,ei]) (by rw [sum,E,add_zero,ei])
  · exact C.progression ho hb hc ha nb nc na (by rw [ej]; exact hv.add C.tx)
      (by rw [ek,ej,add_assoc,C.tx.double, sub_eq_add_neg])
      (by rw [show b+c+a = a+b+c by abel, sum, E, ej])
  · exact C.progression ho hc ha hb nc na nb (by rw [ek]; exact hv.sub C.tx)
      (by rw [ei,ek,sub_add_cancel])
      (by rw [show c+a+b = a+b+c by abel, sum,E,ek,sub_eq_add_neg])


omit [Fintype G] in
/-- The equality case persists under restriction to any embedded finite
subgroup containing x, including an isomorphic copy in other coordinates. -/
theorem pullback {H : Type*} [AddCommGroup H] [Fintype H]
    (C : Cover A x) (f : H →+ G) (inj : Function.Injective f) {y : H} (e : f y = x) :
    ∃ B : Finset H, (∀ a, a ∈ B ↔ f a ∈ A) ∧ Cover B y := by
  classical
  subst x
  let B := Finset.univ.filter (fun a => f a ∈ A)
  have mem (a : H) : a ∈ B ↔ f a ∈ A := by simp [B]
  have tors {a : H} (h : Tors (f a)) : Tors a := by
    unfold Tors
    apply inj
    rw [map_nsmul, map_zero]
    exact h
  refine ⟨B,mem,?_,(mem _).mpr C.first,?_,tors C.tx,?_,?_,?_⟩
  · intro a b ha hb hab
    exact inj (C.weak ((mem _).mp ha) ((mem _).mp hb)
      (by rw [← map_add]; exact (mem _).mp hab))
  · intro h
    exact C.nx (by rw [h, map_zero])
  · intro a ha
    rw [mem, map_neg]
    exact C.symm _ ((mem _).mp ha)
  · intro a
    rw [mem, mem, mem, map_add, map_sub]
    exact C.cover (f a)
  · intro a ha h
    apply tors
    exact C.doubles _ ((mem _).mp ha) (by rw [← map_add]; exact (mem _).mp h)

theorem card_exact (C : Cover A x) :
    3 * A.card = Fintype.card G + 3 := by
  classical
  have hx := C.first
  have hy := C.symm _ hx
  have hd : x+x ∈ A := by rw [C.tx.double]; exact hy
  have hi := C.weak.card_bound (fun s => s hx hx hd)
  let L := A.image (· + x)
  let R := A.image (· - x)
  have hl : L.card = A.card := Finset.card_image_of_injective A
    (fun _ _ e => add_right_cancel e)
  have hr : R.card = A.card := Finset.card_image_of_injective A
    (fun _ _ e => sub_left_inj.mp e)
  have i : -x ∈ L ∩ A :=
    Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨x,hx,C.tx.double⟩,hy⟩
  have j : ({0, x} : Finset G) ⊆ (L ∪ A) ∩ R := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz <;> subst z
    · exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (.inl
        (Finset.mem_image.mpr ⟨-x,hy,neg_add_cancel _⟩)),
        Finset.mem_image.mpr ⟨x,hx,sub_self _⟩⟩
    · exact Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (.inr hx),
        Finset.mem_image.mpr ⟨x+x,hd,by abel⟩⟩
  have full : L ∪ A ∪ R = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro z
    rcases C.cover z with h | h | h
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inr h)))
    · exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨z+x,h,by abel⟩))
    · exact Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl
        (Finset.mem_image.mpr ⟨z-x,h,by abel⟩))))
  have hj := Finset.card_le_card j
  rw [Finset.card_pair C.nx.symm] at hj
  have hi' := Finset.card_pos.mpr (show (L ∩ A).Nonempty from ⟨_,i⟩)
  have h₁ := Finset.card_union_add_card_inter L A
  have h₂ := Finset.card_union_add_card_inter (L ∪ A) R
  rw [full, Finset.card_univ] at h₂
  omega

/-- Direct contradiction for the elementary cube using only the torsion bound. -/
theorem no_cube {B : Finset (ZMod 3 × ZMod 3 × ZMod 3)} {y} (C : Cover B y) : False := by
  obtain ⟨S,hS,all⟩ := C.small
  have kill : ∀ z : ZMod 3, (3 : ℕ) • z = 0 := by decide
  have eq : S = Finset.univ := by
    apply Finset.eq_univ_of_forall
    rintro ⟨a,b,c⟩
    exact all _ (Prod.ext (kill a) (Prod.ext (kill b) (kill c)))
  rw [eq, Finset.card_univ] at hS
  simp [Fintype.card_prod, ZMod.card] at hS

/-- Direct contradiction for C9 × C9, independent of the exponent bound.
Only arithmetic on individual coordinates uses finite evaluation. -/
theorem no_nine_square {B : Finset (ZMod 9 × ZMod 9)} {y} (C : Cover B y) : False := by
  have root : ∀ z : ZMod 9, (3 : ℕ) • z = 0 → ∃ t, (3 : ℕ) • t = z := by decide
  obtain ⟨u,hu⟩ := root y.1 (congrArg Prod.fst C.tx)
  obtain ⟨v,hv⟩ := root y.2 (congrArg Prod.snd C.tx)
  have ho : Odd (Fintype.card (ZMod 9 × ZMod 9)) := by
    rw [Fintype.card_prod, ZMod.card]
    exact ⟨40,rfl⟩
  have bound := C.triples_on_line ho (u,v)
  have lift : (3 : ℕ) • (u,v) = y := Prod.ext hu hv
  have left : ((3,0) : ZMod 9 × ZMod 9) = 0 ∨ (3,0) = y ∨ (3,0) = -y :=
    bound (1,0) lift (by unfold Tors; decide)
  have right : ((0,3) : ZMod 9 × ZMod 9) = 0 ∨ (0,3) = y ∨ (0,3) = -y :=
    bound (0,1) lift (by unfold Tors; decide)
  have bad : ∀ t : ZMod 9, (3 = t ∨ 3 = -t) → (0 = t ∨ 0 = -t) → False := by decide
  apply bad y.1
  · rcases left with h | h | h
    · exact False.elim ((by decide : ((3,0) : ZMod 9 × ZMod 9) ≠ 0) h)
    · exact .inl (congrArg Prod.fst h)
    · exact .inr (congrArg Prod.fst h)
  · rcases right with h | h | h
    · exact False.elim ((by decide : ((0,3) : ZMod 9 × ZMod 9) ≠ 0) h)
    · exact .inl (congrArg Prod.fst h)
    · exact .inr (congrArg Prod.fst h)


/-- Every embedded subgroup with trivial 3-torsion is cyclic.
This uses the normalized character instead of an ordering argument. -/
theorem cyclic_off_three (C : Cover A x) (ho : Odd (Fintype.card G))
    {H : Type*} [AddCommGroup H] (f : H →+ G) (hinj : Function.Injective f)
    (ht : ∀ a : H, (3 : ℕ) • a = 0 → a = 0) : IsAddCyclic H := by
  obtain ⟨c,hc⟩ := C.colouring
  obtain ⟨g,hg⟩ := hc.normalize
  have kill (a : G) : Tors (Fintype.card G • a) := by
    rw [card_nsmul_eq_zero]
    exact tors_zero
  obtain ⟨φ,hφ⟩ := hg.character ho (Fintype.card G) Fintype.card_pos kill
  let _ : NeZero (Fintype.card G) := ⟨Fintype.card_pos.ne'⟩
  apply isAddCyclic_of_injective (φ.comp f)
  intro a b e
  have he : φ (f (a-b)) = 0 := by
    rw [map_sub, map_sub]
    exact sub_eq_zero.mpr e
  apply sub_eq_zero.mp
  apply ht
  apply hinj
  rw [map_zero, map_nsmul]
  exact (hφ _).mp he

omit [Fintype G] in
/-- The subgroup count in a form that includes the actual restriction. -/
theorem subgroup_count (C : Cover A x) (K : AddSubgroup G) (hx : x ∈ K) [Fintype K] :
    ∃ B : Finset K, (∀ a : K, a ∈ B ↔ (a : G) ∈ A) ∧
      B.card = Fintype.card K / 3 + 1 := by
  obtain ⟨B,hB,D⟩ := C.pullback K.subtype K.subtype_injective (y := ⟨x,hx⟩) rfl
  have := D.card_exact
  exact ⟨B,hB,by omega⟩

end WeakSum.Cover
