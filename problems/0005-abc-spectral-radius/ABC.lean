import Init

/-! Integer certificate for the ABC threshold. Adjacency lists represent a finite
simple graph. The local predicate SmallShape makes sense without connectedness.
All sums here use ordered edges, so each undirected edge occurs twice. -/

namespace ABC

def deg (g : Nat → List Nat) (x : Nat) : Nat := (g x).length

def GraphOK (V : List Nat) (g : Nat → List Nat) : Prop :=
  V.Nodup ∧ (∀ x, (g x).Nodup) ∧
  ∀ x y, y ∈ g x → y ∈ V ∧ x ∈ g y ∧ y ≠ x

def ShortArm (g : Nat → List Nat) (x y : Nat) : Prop :=
  deg g y = 1 ∨ (deg g y = 2 ∧ ∀ z ∈ g y, z ≠ x → deg g z = 1)

def SmallShape (g : Nat → List Nat) : Prop :=
  ∀ x, 3 ≤ deg g x → deg g x = 3 ∧ ∀ y ∈ g x, ShortArm g x y

def tot (l : List Nat) (f : Nat → Nat) : Nat := (l.map f).sum

def abcTerm (g : Nat → List Nat) (w : Nat → Nat) (x y : Nat) : Nat :=
  Nat.sqrt (2 * (deg g x + deg g y - 2) * w x * w y)

def abcRow (g : Nat → List Nat) (w : Nat → Nat) (x : Nat) : Nat :=
  tot (g x) (abcTerm g w x)

def budget (g : Nat → List Nat) (w : Nat → Nat) (x : Nat) : Nat :=
  2 * deg g x * w x

def AtMostRootTwo (V : List Nat) (g : Nat → List Nat) : Prop :=
  ∀ w : Nat → Nat, tot V (abcRow g w) ≤ tot V (budget g w)

/-! ## Test weights and the upper bound by edge charges -/

def nearBranch (g : Nat → List Nat) (x : Nat) : Bool :=
  (g x).any (fun y => decide (3 ≤ deg g y))

def middle (g : Nat → List Nat) (x : Nat) : Bool :=
  decide (deg g x = 2) && nearBranch g x

def nearMiddle (g : Nat → List Nat) (x : Nat) : Bool :=
  (g x).any (middle g)

def rim (g : Nat → List Nat) (x : Nat) : Bool :=
  decide (deg g x = 2) && !nearBranch g x && nearMiddle g x

def nearRim (g : Nat → List Nat) (x : Nat) : Bool :=
  (g x).any (rim g)

def weight (g : Nat → List Nat) (x : Nat) : Nat :=
  if 3 ≤ deg g x then 24
  else if nearBranch g x then (if deg g x = 2 then 16 else 24)
  else if nearMiddle g x then (if deg g x = 2 then 4 else 8)
  else if nearRim g x then 1 else 0

def priceRate (g : Nat → List Nat) (x y : Nat) : Nat :=
  if deg g x = 2 then deg g y else 2

theorem price_square (u v : Nat) : 4 * (u*v) ≤ (u+v)*(u+v) := by
  rcases Nat.le_total u v with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have he : (u+(u+k))*(u+(u+k)) = 4 * (u*(u+k)) + k*k := by grind
    omega
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have he : ((v+k)+v)*((v+k)+v) = 4 * ((v+k)*v) + k*k := by grind
    omega

theorem price_amgm (m u v : Nat) (hm : m ≤ u*v) : 2 * Nat.sqrt m ≤ u+v := by
  apply Nat.mul_self_le_mul_self_iff.mp
  calc
    _ = 4 * (Nat.sqrt m * Nat.sqrt m) := by grind
    _ ≤ 4 * (u*v) := Nat.mul_le_mul_left _ (Nat.le_trans (Nat.sqrt_le m) hm)
    _ ≤ _ := price_square u v

theorem price_product (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g)
    (hs : SmallShape g) (x y : Nat) (h : y ∈ g x) :
    2 * (deg g x + deg g y - 2) ≤ priceRate g x y * priceRate g y x := by
  by_cases hx2 : deg g x = 2
  · simp [priceRate,hx2]
    omega
  by_cases hy2 : deg g y = 2
  · simp [priceRate,hx2,hy2]
  have bound : deg g x + deg g y ≤ 4 := by
    by_cases hx : 3 ≤ deg g x
    · obtain ⟨he,ha⟩ := hs x hx
      rcases ha y h with h1|⟨h2,_⟩
      · omega
      · omega
    · by_cases hy : 3 ≤ deg g y
      · obtain ⟨he,ha⟩ := hs y hy
        rcases ha x (ok.2.2 x y h).2.1 with h1|⟨h2,_⟩ <;> omega
      · omega
  simp [priceRate,hx2,hy2]
  omega

theorem price_two (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g)
    (hs : SmallShape g) (x y z : Nat) (hy : y ∈ g x) (hz : z ∈ g x) (hne : y ≠ z) (hd : deg g x = 2) :
    deg g y + deg g z ≤ 4 := by
  by_cases byh : 3 ≤ deg g y
  · obtain ⟨h,ha⟩ := hs y byh
    rcases ha x (ok.2.2 x y hy).2.1 with hx|⟨_,ha'⟩
    · omega
    · have := ha' z hz (Ne.symm hne)
      omega
  · by_cases bzh : 3 ≤ deg g z
    · obtain ⟨h,ha⟩ := hs z bzh
      rcases ha x (ok.2.2 x z hz).2.1 with hx|⟨_,ha'⟩
      · omega
      · have := ha' y hy hne
        omega
    · omega

theorem price_flat (l : List Nat) (b : Nat) :
    tot l (fun _ => 2*b) = 2*l.length*b := by
  unfold tot
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,List.length_cons,ih]; grind

theorem price_budget (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g)
    (hs : SmallShape g) (w : Nat → Nat) (x : Nat) :
    tot (g x) (fun y => priceRate g x y * w x) ≤ budget g w x := by
  by_cases hx : deg g x = 2
  · have hl : (g x).length = 2 := hx
    obtain ⟨y,z,hg⟩ : ∃ y z, g x = [y,z] := by
      cases h : g x with
      | nil => simp [h] at hl
      | cons y l =>
        cases l with
        | nil => simp [h] at hl
        | cons z l =>
          simp [h] at hl
          exact ⟨y,z,by simp [hl]⟩
    have hne : y ≠ z := by simpa [hg] using ok.2.1 x
    have h := price_two V g ok hs x y z (by simp [hg]) (by simp [hg]) hne hx
    simpa [tot,priceRate,hx,hg,budget,Nat.add_mul] using Nat.mul_le_mul_right (w x) h
  · simp only [priceRate,ite_eq_right hx,budget]
    exact Nat.le_of_eq (price_flat (g x) (w x))

theorem price_certificate (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g)
    (hs : SmallShape g) (w : Nat → Nat) :
    ∃ p : Nat → Nat → Nat, (∀ x, tot (g x) (p x) ≤ budget g w x) ∧
    (∀ x y, y ∈ g x → 2 * abcTerm g w x y ≤ p x y + p y x) := by
  refine ⟨fun x y => priceRate g x y * w x, price_budget V g ok hs w, ?_⟩
  intro x y h
  apply price_amgm
  have h' := Nat.mul_le_mul_right (w y) (Nat.mul_le_mul_right (w x) (price_product V g ok hs x y h))
  exact Nat.le_trans h' (Nat.le_of_eq (by simp only; ac_rfl))

theorem net_add (l : List Nat) (f h : Nat → Nat) :
    tot l (fun x => f x + h x) = tot l f + tot l h := by
  unfold tot
  induction l with
  | nil => simp
  | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih]; omega
/-! ## The weight function gives each vertex at least its budget -/

theorem sqrt_floor (n a : Nat) (h : a * a ≤ n) : a ≤ Nat.sqrt n := by
  apply Classical.byContradiction
  intro hn
  have h' : (Nat.sqrt n).succ ≤ a := by omega
  have := Nat.mul_le_mul h' h'
  have := Nat.lt_succ_sqrt n
  omega

theorem load_pos (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g)
    (x y : Nat) (hy : y ∈ g x) : 1 ≤ deg g y := by
  have hm := (ok.2.2 x y hy).2.1
  unfold deg
  cases he : g y with
  | nil => rw [he] at hm; simp at hm
  | cons => simp

theorem middle_floor (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g)
    (x y : Nat) (hx : middle g x = true) (hy : y ∈ g x) :
    16 ≤ abcTerm g (weight g) x y := by
  have hp := load_pos V g ok x y hy
  have hn : nearMiddle g y = true := by
    apply List.any_eq_true.mpr
    exact ⟨x, (ok.2.2 x y hy).2.1, hx⟩
  simp [middle] at hx
  have hw : weight g x = 16 := by simp [weight, hx.1, hx.2]
  apply sqrt_floor
  rw [hw]
  simp only [weight, hn, ite_true]
  split
  · omega
  · split <;> split <;> omega

theorem rim_floor (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g)
    (x y : Nat) (hx : rim g x = true) (hy : y ∈ g x) :
    (if deg g y = 1 then 2 else 4) ≤ abcTerm g (weight g) x y := by
  have hp := load_pos V g ok x y hy
  have hn : nearRim g y = true := by
    apply List.any_eq_true.mpr
    exact ⟨x, (ok.2.2 x y hy).2.1, hx⟩
  simp [rim] at hx
  have hw : weight g x = 4 := by simp [weight, hx.1.1, hx.1.2, hx.2]
  apply sqrt_floor
  rw [hw]
  have hw' : 1 ≤ weight g y := by
    simp only [weight, hn, ite_true]
    split
    · omega
    · split
      · split <;> omega
      · split
        · split <;> omega
        · omega
  have lower := Nat.mul_le_mul_left (2 * (deg g x + deg g y - 2) * 4) hw'
  split <;> omega

theorem branch_floor (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g)
    (x y : Nat) (hx : 3 ≤ deg g x) (hy : y ∈ g x) :
    48 ≤ abcTerm g (weight g) x y := by
  have hp := load_pos V g ok x y hy
  have hn : nearBranch g y = true := by
    apply List.any_eq_true.mpr
    exact ⟨x, (ok.2.2 x y hy).2.1, by simp [hx]⟩
  apply sqrt_floor
  simp only [weight, ite_eq_left hx, hn, ite_true]
  split <;> try split
  all_goals omega

theorem load_flip (g : Nat → List Nat) (w : Nat → Nat) (x y : Nat) :
    abcTerm g w x y = abcTerm g w y x := by
  unfold abcTerm
  rw [Nat.add_comm (deg g x), Nat.mul_right_comm _ (w x) (w y)]

theorem load_const (l : List Nat) (f : Nat → Nat) (a : Nat)
    (h : ∀ y ∈ l, a ≤ f y) : l.length * a ≤ tot l f := by
  induction l with
  | nil => simp [tot]
  | cons y l ih =>
    have hy := h y (by simp)
    have hl := ih (fun z hz => h z (by simp [hz]))
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul, tot, List.map_cons, List.sum_cons] at *
    omega

theorem load_single (l : List Nat) (f : Nat → Nat) (y : Nat) (h : y ∈ l) : f y ≤ tot l f := by
  induction l with
  | nil => simp at h
  | cons z l ih =>
    simp only [tot, List.map_cons, List.sum_cons] at *
    rcases List.mem_cons.mp h with he|hy
    · rw [he]; omega
    · have hl := ih hy; omega

theorem load_pair (l : List Nat) (f : Nat → Nat) (y : Nat) (h : y ∈ l)
    (hlen : l.length = 2) (nd : l.Nodup) :
    ∃ z ∈ l, z ≠ y ∧ tot l f = f y + f z := by
  match l with
  | [] => simp at h
  | [a] => simp at hlen
  | [a,b] =>
    simp at nd h
    rcases h with rfl|rfl
    · exact ⟨b, by simp, Ne.symm nd, by simp [tot]⟩
    · exact ⟨a, by simp, nd, by simp [tot, Nat.add_comm]⟩
  | a::b::c::xs => simp at hlen

theorem row_lower (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g)
    (x : Nat) : budget g (weight g) x ≤ abcRow g (weight g) x := by
  by_cases hb : 3 ≤ deg g x
  · have hp := load_const (g x) (abcTerm g (weight g) x) 48
      (fun y hy => branch_floor V g ok x y hb hy)
    have hw : weight g x = 24 := by simp [weight, hb]
    unfold budget abcRow
    rw [hw]
    unfold deg
    omega
  have single (y : Nat) (hy : y ∈ g x) :
      abcTerm g (weight g) x y ≤ abcRow g (weight g) x :=
    load_single (g x) (abcTerm g (weight g) x) y hy
  unfold budget
  by_cases hn : nearBranch g x = true
  · obtain ⟨y, hy, hd⟩ := List.any_eq_true.mp hn
    have hp := branch_floor V g ok y x (of_decide_eq_true hd) (ok.2.2 x y hy).2.1
    rw [load_flip] at hp
    by_cases hx : deg g x = 2
    · have hm : middle g x = true := by simp [middle, hx, hn]
      have hw : weight g x = 16 := by simp [weight, hn, hx]
      obtain ⟨z, hz, _, he⟩ := load_pair (g x) (abcTerm g (weight g) x) y hy hx (ok.2.1 x)
      have hq := middle_floor V g ok x z hm hz
      unfold abcRow
      rw [he, hx, hw]
      omega
    · have hw : weight g x = 24 := by simp [weight, hb, hn, hx]
      have hq := single y hy
      rw [hw]
      omega
  by_cases hm : nearMiddle g x = true
  · obtain ⟨y, hy, hd⟩ := List.any_eq_true.mp hm
    have hp := middle_floor V g ok y x hd (ok.2.2 x y hy).2.1
    rw [load_flip] at hp
    have hq := single y hy
    have hw : weight g x = (if deg g x = 2 then 4 else 8) := by simp [weight, hb, hn, hm]
    rw [hw]
    split <;> omega
  by_cases hr : nearRim g x = true
  · obtain ⟨y, hy, hd⟩ := List.any_eq_true.mp hr
    have hp := rim_floor V g ok y x hd (ok.2.2 x y hy).2.1
    rw [load_flip] at hp
    have hq := single y hy
    have hw : weight g x = 1 := by simp [weight, hb, hn, hm, hr]
    rw [hw]
    split at hp <;> omega
  · simp [weight, hb, hn, hm, hr]

theorem net_mono (l : List Nat) (f h : Nat → Nat) (hfh : ∀ x ∈ l, f x ≤ h x) :
    tot l f ≤ tot l h := by
  unfold tot
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (hfh a (by simp)) (ih (fun x hx => hfh x (by simp [hx])))
/-! ## Reversing the sum over directed edges -/

theorem sweep_cons (x : Nat) (xs : List Nat) (f : Nat → Nat) :
    tot (x::xs) f = f x + tot xs f := by simp [tot]

theorem sweep_point (xs : List Nat) (p q : Nat → Nat) (h : ∀ x ∈ xs, p x = q x) :
    tot xs p = tot xs q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sweep_cons, sweep_cons, h x (by simp), ih (fun y hy => h y (by simp [hy]))]

theorem sweep_zero (xs : List Nat) : tot xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [sweep_cons, ih]

theorem sweep_sum (xs : List Nat) (p q : Nat → Nat) :
    tot xs (fun x => p x + q x) = tot xs p + tot xs q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sweep_cons, sweep_cons, sweep_cons, ih]
    omega

theorem sweep_swap (xs ys : List Nat) (p : Nat → Nat → Nat) :
    tot xs (fun x => tot ys (p x)) = tot ys (fun y => tot xs (fun x => p x y)) := by
  induction xs with
  | nil =>
    change 0 = tot ys (fun _ => 0)
    exact (sweep_zero ys).symm
  | cons x xs ih =>
    simp only [sweep_cons, ih]
    exact (sweep_sum ys (p x) (fun y => tot xs (fun z => p z y))).symm

theorem sweep_delta (ys : List Nat) (v a : Nat) (nd : ys.Nodup) :
    tot ys (fun y => if y = v then a else 0) = if v ∈ ys then a else 0 := by
  induction ys with
  | nil => simp [tot]
  | cons y ys ih =>
    have ht := List.nodup_cons.mp nd
    rw [sweep_cons, ih ht.2]
    by_cases h : y = v
    · subst v; simp [ht.1]
    · simp [h, Ne.symm h]

theorem sweep_extend (xs ys : List Nat) (nx : xs.Nodup) (ny : ys.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) (p : Nat → Nat) :
    tot xs p = tot ys (fun y => if y ∈ xs then p y else 0) := by
  let f := fun x y : Nat => if y = x then p x else 0
  calc
    tot xs p = tot xs (fun x => tot ys (f x)) := by
      apply sweep_point
      intro x hx
      rw [show tot ys (f x) = _ from sweep_delta ys x (p x) ny, ite_eq_left (sub x hx)]
    _ = tot ys (fun y => tot xs (fun x => f x y)) := sweep_swap xs ys f
    _ = _ := by
      apply sweep_point
      intro y hy
      rw [← sweep_delta xs y (p y) nx]
      apply sweep_point
      intro x hx
      by_cases h : x = y
      · subst x; simp [f]
      · simp [f, h, Ne.symm h]

theorem net_reverse (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g)
    (p : Nat → Nat → Nat) :
    tot V (fun x => tot (g x) (fun y => p y x)) = tot V (fun x => tot (g x) (p x)) := by
  let f := fun x y => if y ∈ g x then p y x else 0
  calc
    _ = tot V (fun x => tot V (f x)) := by
      apply sweep_point
      intro x hx
      exact sweep_extend (g x) V (ok.2.1 x) ok.1 (fun y hy => (ok.2.2 x y hy).1) (fun y => p y x)
    _ = tot V (fun y => tot V (fun x => f x y)) := sweep_swap V V f
    _ = _ := by
      apply sweep_point
      intro y hy
      rw [sweep_extend (g y) V (ok.2.1 y) ok.1 (fun x hx => (ok.2.2 y x hx).1) (p y)]
      apply sweep_point
      intro x hx
      have hs : y ∈ g x ↔ x ∈ g y :=
        ⟨fun h => (ok.2.2 x y h).2.1, fun h => (ok.2.2 y x h).2.1⟩
      simp only [f, hs]

theorem prices_bound (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g)
    (w : Nat → Nat) (p : Nat → Nat → Nat)
    (rows : ∀ x, tot (g x) (p x) ≤ budget g w x)
    (edges : ∀ x y, y ∈ g x → 2 * abcTerm g w x y ≤ p x y + p y x) :
    tot V (abcRow g w) ≤ tot V (budget g w) := by
  have localPrice (x : Nat) (_ : x ∈ V) :
      abcRow g w x + abcRow g w x ≤ tot (g x) (p x) + tot (g x) (fun y => p y x) := by
    unfold abcRow
    rw [← net_add, ← net_add]
    apply net_mono
    intro y hy
    have h := edges x y hy
    omega
  have whole := net_mono V _ _ localPrice
  rw [net_add, net_add, net_reverse V g ok p] at whole
  have paid := net_mono V (fun x => tot (g x) (p x)) (budget g w) (fun x _ => rows x)
  omega

theorem shape_bound (V : List Nat) (g : Nat → List Nat)
    (ok : GraphOK V g) (hs : SmallShape g) : AtMostRootTwo V g := by
  intro w
  obtain ⟨p,rows,edges⟩ := price_certificate V g ok hs w
  exact prices_bound V g ok w p rows edges
/-! ## Equality forces degree three with only short arms -/

theorem net_tight (l : List Nat) (f h : Nat → Nat) (hfh : ∀ x ∈ l, f x ≤ h x)
    (hnet : tot l h ≤ tot l f) : ∀ x ∈ l, h x = f x := by
  unfold tot at hnet
  induction l with
  | nil => simp
  | cons a l ih =>
    have hl : ∀ x ∈ l, f x ≤ h x := fun x hx => hfh x (by simp [hx])
    have H := net_mono l f h hl
    unfold tot at H
    have ha := hfh a (by simp)
    simp only [List.map_cons, List.sum_cons] at hnet
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact ih hl (by omega) x hx

theorem rigid_branch_edge (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g)
    (x y : Nat) (hx : 3 ≤ deg g x) (hy : y ∈ g x)
    (he : abcTerm g (weight g) x y = 48) :
    deg g x = 3 ∧ deg g y ≤ 2 := by
  have hpos := load_pos V g ok x y hy
  have hb : nearBranch g y = true :=
    List.any_eq_true.mpr ⟨x, (ok.2.2 x y hy).2.1, decide_eq_true hx⟩
  have wx : weight g x = 24 := by simp [weight, hx]
  have bound : 2 * (deg g x + deg g y - 2) * weight g x * weight g y < 49 * 49 := by
    apply Nat.lt_of_not_ge
    intro h
    have hh : 49 ≤ abcTerm g (weight g) x y := sqrt_floor _ 49 h
    omega
  rw [wx] at bound
  by_cases h : 3 ≤ deg g y
  · have wy : weight g y = 24 := by simp [weight, h]
    rw [wy] at bound
    omega
  by_cases k : deg g y = 2
  · have wy : weight g y = 16 := by simp [weight, hb, k]
    rw [wy] at bound
    omega
  · have wy : weight g y = 24 := by simp [weight, h, hb, k]
    rw [wy] at bound
    omega

theorem rigid_budget_pair (V : List Nat) (g : Nat → List Nat)
    (tight : ∀ x ∈ V, abcRow g (weight g) x = budget g (weight g) x)
    (x y z : Nat) (hy : y ∈ V) (dy : deg g y = 2)
    (hx : x ∈ g y) (hz : z ∈ g y) (hne : z ≠ x) :
    abcTerm g (weight g) y x + abcTerm g (weight g) y z = 4 * weight g y := by
  have ht := tight y hy
  unfold abcRow budget at ht
  rw [dy] at ht
  change (g y).length = 2 at dy
  generalize g y = l at dy hx hz ht
  match l with
  | [] => simp at dy
  | [_] => simp at dy
  | [a,b] =>
    simp at hx hz
    rcases hx with rfl|rfl <;> rcases hz with rfl|rfl <;>
      first | contradiction | (simpa [tot,Nat.add_comm] using ht)
  | _::_::_::_ => simp at dy

theorem rigid_rim_impossible (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g)
    (tight : ∀ x ∈ V, abcRow g (weight g) x = budget g (weight g) x)
    (y z : Nat) (hy : middle g y = true) (hz : z ∈ g y)
    (ht : abcTerm g (weight g) y z = 16) : deg g z = 1 := by
  have dz := load_pos V g ok y z hz
  have back := (ok.2.2 y z hz).2.1
  have hs : deg g y = 2 ∧ nearBranch g y = true := by simpa [middle] using hy
  obtain ⟨dy,hby⟩ := hs
  have wy : weight g y = 16 := by simp [weight, dy, hby]
  have bound : 2 * (deg g y + deg g z - 2) * weight g y * weight g z < 17 * 17 := by
    apply Nat.lt_of_not_ge
    intro h
    have hh : 17 ≤ abcTerm g (weight g) y z := sqrt_floor _ 17 h
    omega
  rw [wy,dy] at bound
  by_cases k : 3 ≤ deg g z
  · have wz : weight g z = 24 := by simp [weight,k]
    rw [wz] at bound
    omega
  by_cases l : deg g z = 1
  · exact l
  have dz2 : deg g z = 2 := by omega
  have nb : nearBranch g z = false := by
    cases e : nearBranch g z with
    | false => rfl
    | true =>
      have wz : weight g z = 16 := by simp [weight,dz2,e]
      rw [wz] at bound
      omega
  have nm : nearMiddle g z = true := List.any_eq_true.mpr ⟨y,back,hy⟩
  have hr : rim g z = true := by simp [rim,dz2,nb,nm]
  have wz : weight g z = 4 := by simp [weight,dz2,nb,nm]
  obtain ⟨t,htz,hne,hpair⟩ :=
    load_pair (g z) (abcTerm g (weight g) z) y back dz2 (ok.2.1 z)
  have he := tight z (ok.2.2 y z hz).1
  unfold abcRow budget at he
  rw [hpair,load_flip g (weight g) z y,ht,dz2,wz] at he
  have lower := rim_floor V g ok z t hr htz
  split at lower <;> omega

theorem rigid_small (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g)
    (tight : ∀ x ∈ V, abcRow g (weight g) x = budget g (weight g) x)
    (x y : Nat) (hx : 3 ≤ deg g x) (hy : y ∈ g x)
    (he : abcTerm g (weight g) x y = 48) : ShortArm g x y := by
  have hpos := load_pos V g ok x y hy
  have dy := (rigid_branch_edge V g ok x y hx hy he).2
  by_cases h : deg g y = 1
  · exact Or.inl h
  have dy2 : deg g y = 2 := by omega
  refine Or.inr ⟨dy2, ?_⟩
  intro z hz hne
  have hxy := ok.2.2 x y hy
  have hb : nearBranch g y = true :=
    List.any_eq_true.mpr ⟨x, hxy.2.1, decide_eq_true hx⟩
  have hm : middle g y = true := by simp [middle,dy2,hb]
  have wy : weight g y = 16 := by simp [weight,dy2,hb]
  have hp := rigid_budget_pair V g tight x y z hxy.1 dy2 hxy.2.1 hz hne
  rw [load_flip g (weight g) y x, he, wy] at hp
  exact rigid_rim_impossible V g ok tight y z hm hz (by omega)

theorem rigid_load (l : List Nat) (f : Nat → Nat) (a : Nat)
    (lo : ∀ y ∈ l, a ≤ f y) (hi : tot l f ≤ l.length * a) :
    ∀ y ∈ l, f y = a := by
  induction l with
  | nil => simp
  | cons t l ih =>
    have ht := lo t (by simp)
    have ll : ∀ y ∈ l, a ≤ f y := fun y h => lo y (List.mem_cons_of_mem _ h)
    have hl := load_const l f a ll
    change f t + tot l f ≤ (l.length + 1) * a at hi
    rw [Nat.add_mul, Nat.one_mul] at hi
    intro y hy
    rcases List.mem_cons.mp hy with h|h
    · rw [h]; omega
    · exact ih ll (by omega) y h

theorem equality_shape (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g)
    (tight : ∀ x ∈ V, abcRow g (weight g) x = budget g (weight g) x) :
    SmallShape g := by
  intro x hx
  have hne : g x ≠ [] := by
    intro he
    simp [deg,he] at hx
  obtain ⟨t,ht⟩ := List.exists_mem_of_ne_nil _ hne
  have hxV := (ok.2.2 t x (ok.2.2 x t ht).2.1).1
  have wx : weight g x = 24 := by simp [weight,hx]
  have hi := tight x hxV
  unfold abcRow budget at hi
  rw [wx] at hi
  have he := rigid_load (g x) (abcTerm g (weight g) x) 48
    (fun y hy => branch_floor V g ok x y hx hy)
    (by rw [hi]; unfold deg; omega)
  exact ⟨(rigid_branch_edge V g ok x t hx ht (he t ht)).1,
    fun y hy => rigid_small V g ok tight x y hx hy (he y hy)⟩

theorem threshold_rigidity (V : List Nat) (g : Nat → List Nat)
    (ok : GraphOK V g) (bound : AtMostRootTwo V g) : SmallShape g := by
  apply equality_shape V g ok
  exact net_tight V (budget g (weight g)) (abcRow g (weight g))
    (fun x _ => row_lower V g ok x) (bound (weight g))

/-- The threshold test using only natural numbers. -/
theorem integer_classification (V : List Nat) (g : Nat → List Nat) (ok : GraphOK V g) :
    AtMostRootTwo V g ↔ SmallShape g :=
  ⟨threshold_rigidity V g ok, shape_bound V g ok⟩

end ABC
