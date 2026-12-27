import Init

/-!
# Signs of two Rogers–Ramanujan products
Karan Sharma's observations in OEIS A403837 and A403838, 19 December 2026.
https://oeis.org/A403837 and https://oeis.org/A403838

For r = 1 (G) or 2 (H), take the reciprocal of
  ∏_{k≥1} (1 + x^k) · ∏_{k≥1, k ≡ ±r (mod 5)} (1 - x^k).
RROriginal r f means that multiplying f by this denominator gives 1.
At degree n only factors with k ≤ n matter. RRDen acts by shifts on
integer coefficients. The theorems sharmaG and sharmaH are the sign predictions.
Existence and uniqueness are proved below as well.

RRProduct r a is the reduced expansion through each cutoff m.
RRKind 1 means multiply by (1 - x^m), 2 means divide by it, 0 means skip.
For an odd numerator or an even denominator, changing x to -x makes
the coefficient update nonnegative. Small seeds then give strictness.
The second half justifies the reduction for the original quotient.
-/

namespace RogersRamanujan

/- Two products · signed coefficients -/
def RRKind (r m : Nat) : Nat :=
  if m % 5 = r ∨ m % 5 = 5 - r then
    if m % 2 = 0 then 2 else 0
  else if m % 2 = 0 then 0 else 1

def RRProduct (r : Nat) (a : Nat → Nat → Int) : Prop :=
  (∀ n, a 0 n = if n = 0 then 1 else 0) ∧
  ∀ m n, 0 < m → a m n = a (m-1) n +
    (if m ≤ n then
       if RRKind r m = 2 then a m (n-m)
       else if RRKind r m = 1 then -a (m-1) (n-m) else 0
     else 0)

def RRMag (a : Nat → Nat → Int) (m n : Nat) : Int :=
  (-1 : Int)^n * a m n

/- Expansion exists -/
def rr_expand (r m n : Nat) : Int :=
  if _hm : m = 0 then
    if n = 0 then 1 else 0
  else rr_expand r (m-1) n +
    (if m ≤ n then
       if RRKind r m = 2 then rr_expand r m (n-m)
       else if RRKind r m = 1 then -rr_expand r (m-1) (n-m) else 0
     else 0)
termination_by m + n
decreasing_by all_goals omega

theorem rr_exists (r : Nat) : ∃ a, RRProduct r a := by
  refine ⟨rr_expand r, ?_, ?_⟩
  · intro n
    rw [rr_expand, dite_eq_left rfl]
  · intro m n hm
    rw [rr_expand, dite_eq_right (Nat.ne_of_gt hm)]

/- Signed recurrence -/
theorem rr_step {r : Nat} {a : Nat → Nat → Int} (h : RRProduct r a) (m n : Nat) (hm : 0 < m) :
    RRMag a m n = RRMag a (m-1) n +
      (if m ≤ n then
         if RRKind r m = 2 then RRMag a m (n-m)
         else if RRKind r m = 1 then RRMag a (m-1) (n-m) else 0
       else 0) := by
  unfold RRMag
  rw [h.2 m n hm, Int.mul_add]
  by_cases hmn : m ≤ n
  · rw [ite_eq_left hmn, ite_eq_left hmn]
    have hp : (-1 : Int)^n = (-1 : Int)^(n-m) * (-1 : Int)^m := by
      rw [← Int.pow_add, Nat.sub_add_cancel hmn]
    by_cases he : m % 2 = 0
    · have hs : (-1 : Int)^m = 1 := by rw [Int.neg_pow, he, Int.pow_zero, Int.one_pow, Int.mul_one]
      have hne : RRKind r m ≠ 1 := by unfold RRKind; split <;> simp
      simp only [hp, hs, Int.mul_one, ite_eq_right hne]
      split <;> simp
    · have ho : m % 2 = 1 := by omega
      have hs : (-1 : Int)^m = -1 := by rw [Int.neg_pow, ho, Int.pow_one, Int.one_pow, Int.mul_one]
      have hne : RRKind r m ≠ 2 := by unfold RRKind; split <;> simp
      simp only [hp, hs, Int.mul_neg_one, ite_eq_right hne]
      split <;> simp [Int.neg_mul_neg]
  · simp [hmn]

/- Uniqueness and stabilization -/
theorem rr_unique {r : Nat} {a b : Nat → Nat → Int}
    (ha : RRProduct r a) (hb : RRProduct r b) : a = b := by
  have eq : ∀ t m n : Nat, m + n = t → a m n = b m n := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t ih =>
      intro m n ht
      by_cases hm : m = 0
      · subst m
        rw [ha.1, hb.1]
      · have pos : 0 < m := by omega
        rw [ha.2 _ _ pos, hb.2 _ _ pos,
          ih (m - 1 + n) (by omega) (m-1) n rfl]
        by_cases hmn : m ≤ n
        · rw [ite_eq_left hmn, ite_eq_left hmn,
            ih (m + (n-m)) (by omega) m (n-m) rfl,
            ih (m-1 + (n-m)) (by omega) (m-1) (n-m) rfl]
        · rw [ite_eq_right hmn, ite_eq_right hmn]
  exact funext fun m => funext fun n => eq _ m n rfl

theorem rr_stable {r : Nat} {a : Nat → Nat → Int}
    (h : RRProduct r a) {m n : Nat} (hm : n ≤ m) : a m n = a n n := by
  induction hm with
  | refl => rfl
  | @step m le ih =>
    rw [h.2 (m+1) n (by omega), ite_eq_right (Nat.not_le_of_lt (Nat.lt_succ_of_le le))]
    simpa using ih

/- The two zeros and first positive terms -/
theorem rr_g_one {a : Nat → Nat → Int} (h : RRProduct 1 a) : RRMag a 1 1 = 0 := by
  simp [RRMag, RRKind, h.1, (fun j => h.2 1 j (by decide))]

theorem rr_g_two {a : Nat → Nat → Int} (h : RRProduct 1 a) : RRMag a 2 2 = 0 := by
  simp [RRMag, RRKind, h.1, (fun j => h.2 1 j (by decide)), (fun j => h.2 2 j (by decide))]

theorem rr_g_three {a : Nat → Nat → Int} (h : RRProduct 1 a) : 0 < RRMag a 3 3 := by
  simp [RRMag, RRKind, h.1, (fun j => h.2 1 j (by decide)), (fun j => h.2 2 j (by decide)), (fun j => h.2 3 j (by decide))]

theorem rr_g_five {a : Nat → Nat → Int} (h : RRProduct 1 a) : 0 < RRMag a 5 5 := by
  simp [RRMag, RRKind, h.1, (fun j => h.2 1 j (by decide)), (fun j => h.2 2 j (by decide)), (fun j => h.2 3 j (by decide)), (fun j => h.2 4 j (by decide)), (fun j => h.2 5 j (by decide))]

theorem rr_h_one {a : Nat → Nat → Int} (h : RRProduct 2 a) : 0 < RRMag a 1 1 := by
  simp [RRMag, RRKind, h.1, (fun j => h.2 1 j (by decide))]

/- No cancellation after the sign change -/
theorem rr_nonneg {r : Nat} {a : Nat → Nat → Int} (h : RRProduct r a)
    (m n : Nat) : 0 ≤ RRMag a m n := by
  induction m generalizing n with
  | zero =>
    simp only [RRMag, h.1]
    split
    · subst n; decide
    · simp
  | succ m ih =>
    induction n using Nat.strongRecOn with
    | ind n smaller =>
      rw [rr_step h _ _ (by omega)]
      apply Int.add_nonneg (ih n)
      split
      · split
        · apply smaller
          omega
        · split
          · apply ih
          · exact Int.le_refl _
      · exact Int.le_refl _

theorem rr_constant {r : Nat} {a : Nat → Nat → Int} (h : RRProduct r a)
    (m : Nat) : RRMag a m 0 = 1 := by
  induction m with
  | zero => simp [RRMag,h.1]
  | succ m ih => rw [rr_step h _ _ (by omega)]; simp [ih]

/- Propagation · prefix, shift, limit -/
theorem rr_up {r : Nat} {a : Nat → Nat → Int} (h : RRProduct r a)
    (m n : Nat) : RRMag a m n ≤ RRMag a (m+1) n := by
  rw [rr_step h (m+1) n (by omega)]
  have ha := rr_nonneg h (m+1) (n-(m+1))
  have hb := rr_nonneg h m (n-(m+1))
  simp only [Nat.add_sub_cancel]
  split
  · split
    · omega
    · split <;> omega
  · omega

theorem rr_grow {r : Nat} {a : Nat → Nat → Int} (h : RRProduct r a)
    {d m n : Nat} (hd : d ≤ m) (pos : 0 < RRMag a d n) : 0 < RRMag a m n := by
  induction m with
  | zero => have he : d = 0 := by omega
            subst d
            exact pos
  | succ k hk =>
    by_cases he : d = k + 1
    · subst d; exact pos
    · exact Int.lt_of_lt_of_le (hk (by omega)) (rr_up h k n)

theorem rr_shift {r : Nat} {a : Nat → Nat → Int} (h : RRProduct r a)
    {m n : Nat} (hm : 0 < m) (den : RRKind r m = 2)
    (pos : 0 < RRMag a m n) : 0 < RRMag a m (n + m) := by
  rw [rr_step h _ _ hm, ite_eq_left (by omega), ite_eq_left den, Nat.add_sub_cancel]
  have hx := rr_nonneg h (m-1) (n+m)
  omega

theorem rr_finish {r : Nat} {a : Nat → Nat → Int} (h : RRProduct r a)
    {m n : Nat} (pos : 0 < RRMag a m n) : 0 < RRMag a n n := by
  rcases Nat.le_total m n with hle | hle
  · exact rr_grow h hle pos
  · unfold RRMag at *
    rw [rr_stable h hle] at pos
    exact pos

/- H · every coefficient is strict -/
theorem rr_h_positive {a : Nat → Nat → Int} (h : RRProduct 2 a)
    (n : Nat) : 0 < RRMag a n n := by
  suffices ht : 0 < RRMag a 2 n from rr_finish h ht
  induction n using Nat.strongRecOn with
  | ind n smaller =>
    match n with
    | 0 => rw [rr_constant h]; decide
    | 1 => exact rr_grow h (by decide) (rr_h_one h)
    | j+2 => exact rr_shift h (by decide) (by decide) (smaller j (by omega))

/- G · propagation from six consecutive degrees -/
theorem rr_g_positive {a : Nat → Nat → Int} (h : RRProduct 1 a)
    (n : Nat) (hn : 3 ≤ n) : 0 < RRMag a n n := by
  have c4 : 0 < RRMag a 4 0 := by rw [rr_constant h]; decide
  have p3 : 0 < RRMag a 4 3 := rr_grow h (by decide) (rr_g_three h)
  have p4 : 0 < RRMag a 4 4 := rr_shift h (by decide) (by decide) c4
  have p7 : 0 < RRMag a 4 7 := rr_shift h (by decide) (by decide) p3
  have p8 : 0 < RRMag a 4 8 := rr_shift h (by decide) (by decide) p4
  have c6 : 0 < RRMag a 6 0 := by rw [rr_constant h]; decide
  suffices ht : 0 < RRMag a 6 n from rr_finish h ht
  induction n using Nat.strongRecOn with
  | ind n smaller =>
    match n with
    | 0 | 1 | 2 => omega
    | 3 => exact rr_grow h (by decide) p3
    | 4 => exact rr_grow h (by decide) p4
    | 5 => exact rr_grow h (by decide) (rr_g_five h)
    | 6 => exact rr_shift h (by decide) (by decide) c6
    | 7 => exact rr_grow h (by decide) p7
    | 8 => exact rr_grow h (by decide) p8
    | j+9 => exact rr_shift h (by decide) (by decide) (smaller (j+3) (by omega) (by omega))

/- Original workspace goal and replayed proof steps -/
theorem rr_signs :
  ∀ (r : Nat) (a : Nat → Nat → Int) (n : Nat), (r = 1 ∨ r = 2) → RRProduct r a →
    ((r = 1 ∧ (n = 1 ∨ n = 2)) ∧ RRMag a n n = 0) ∨
    ((r = 2 ∨ n = 0 ∨ 3 ≤ n) ∧ 0 < RRMag a n n) := by
  intro r a n hr h
  rcases hr with rfl | rfl
  by_cases h3 : 3 ≤ n
  suffices qcResidual : (0 < RRMag a n n) by (first | assumption | grind only | omega)
  exact @rr_g_positive a h n h3
  · have ht : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases ht with rfl | rfl | rfl
    · right
      refine ⟨Or.inr (Or.inl rfl), ?_⟩
      rw [rr_constant h]
      decide
    · exact Or.inl ⟨⟨rfl, Or.inl rfl⟩, rr_g_one h⟩
    · exact Or.inl ⟨⟨rfl, Or.inr rfl⟩, rr_g_two h⟩
  right
  refine ⟨Or.inl rfl, ?_⟩
  exact @rr_h_positive a h n

/- Original quotients · coefficient operators -/
def RRMinus (m : Nat) (f : Nat → Int) (n : Nat) : Int :=
  f n - if m ≤ n then f (n-m) else 0

def RRPlus (m : Nat) (f : Nat → Int) (n : Nat) : Int :=
  f n + if m ≤ n then f (n-m) else 0

def RRDen (r : Nat) : Nat → (Nat → Int) → (Nat → Int)
  | 0, f => f
  | k+1, f => RRPlus (k+1)
      (if (k+1)%5 = r ∨ (k+1)%5 = 5-r then RRMinus (k+1) (RRDen r k f)
       else RRDen r k f)

def RRPair : Nat → (Nat → Int) → (Nat → Int)
  | 0, f => f
  | k+1, f => RRPlus (k+1)
      (if (k+1)%2 = 0 then RRPair k f else RRMinus (k+1) (RRPair k f))

def RROriginal (r : Nat) (f : Nat → Int) : Prop :=
  ∀ n, RRDen r n f n = if n = 0 then 1 else 0

/- Unit constant term · uniqueness of the quotient -/
theorem rr_den_head (r m : Nat) (f g : Nat → Int) (n : Nat)
    (h : ∀ i, i < n → f i = g i) :
    RRDen r m f n - RRDen r m g n = f n - g n := by
  induction m generalizing n with
  | zero => rfl
  | succ k ih =>
    have top := ih n h
    have low (i : Nat) (hi : i < n) : RRDen r k f i = RRDen r k g i := by
      have e := ih i (fun j hj => h j (Nat.lt_trans hj hi))
      rw [h i hi] at e
      omega
    rw [RRDen, RRDen]
    by_cases hn : k+1 ≤ n
    · have u := low (n-(k+1)) (by omega)
      have v := low (n-(k+1)-(k+1)) (by omega)
      split <;> simp only [RRPlus, RRMinus, ite_eq_left hn, u, v] <;> omega
    · split <;> simp only [RRPlus, RRMinus, ite_eq_right hn] <;> omega

theorem rr_original_unique {r : Nat} {f g : Nat → Int}
    (hf : RROriginal r f) (hg : RROriginal r g) : f = g := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have head := rr_den_head r n f g n ih
    rw [hf n, hg n] at head
    omega

/- Commuting the denominator with a factor -/
theorem rr_den_comm_minus (m d : Nat) (f : Nat → Int) :
    RRMinus m (RRMinus d f) = RRMinus d (RRMinus m f) := by
  funext n
  simp only [RRMinus, Nat.sub_sub, Nat.add_comm m d]
  (repeat' split) <;> omega

theorem rr_den_comm_plus (m d : Nat) (f : Nat → Int) :
    RRPlus m (RRMinus d f) = RRMinus d (RRPlus m f) := by
  funext n
  simp only [RRPlus, RRMinus, Nat.sub_sub, Nat.add_comm m d]
  (repeat' split) <;> omega

theorem rr_den_minus (r m d : Nat) (f : Nat → Int) :
    RRDen r m (RRMinus d f) = RRMinus d (RRDen r m f) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [RRDen, RRDen, ih]
    split
    · rw [rr_den_comm_minus (k+1) d, rr_den_comm_plus]
    · rw [rr_den_comm_plus]

/- Odd factors · Euler cancellation -/
theorem rr_pair_comm (i j : Nat) (f : Nat → Int) :
    RRMinus i (RRMinus j f) = RRMinus j (RRMinus i f) := by
  funext n
  unfold RRMinus
  simp only [show n - i - j = n - j - i by omega]
  repeat' split
  all_goals omega

theorem rr_pair_join (i : Nat) (f : Nat → Int) :
    RRPlus i (RRMinus i f) = RRMinus (2*i) f := by
  funext n
  unfold RRPlus RRMinus
  simp only [show n - i - i = n - 2*i by omega]
  repeat' split
  all_goals omega

def rr_pair_tail (lo : Nat) : Nat → (Nat → Int) → (Nat → Int)
  | 0, f => f
  | k+1, f => if lo < k+1 then RRMinus (2*(k+1)) (rr_pair_tail lo k f) else f

theorem rr_pair_push (lo k : Nat) (f : Nat → Int) (h : lo < k+1) :
    rr_pair_tail lo (k+1) f = RRMinus (2*(k+1)) (rr_pair_tail lo k f) := by
  rw [rr_pair_tail, ite_eq_left h]

theorem rr_pair_empty (lo hi : Nat) (f : Nat → Int) (hle : hi ≤ lo) :
    rr_pair_tail lo hi f = f := by
  cases hi with
  | zero => rfl
  | succ k => rw [rr_pair_tail, ite_eq_right (by omega)]

theorem rr_pair_peel (lo hi : Nat) (f : Nat → Int) (hlt : lo < hi) :
    rr_pair_tail lo hi f = RRMinus (2*(lo+1)) (rr_pair_tail (lo+1) hi f) := by
  induction hi with
  | zero => omega
  | succ k ih =>
    rw [rr_pair_tail, ite_eq_left hlt]
    by_cases h : lo < k
    · rw [ih h, rr_pair_push (lo+1) k f (by omega), rr_pair_comm]
    · rw [rr_pair_empty lo k f (by omega), rr_pair_empty (lo+1) (k+1) f (by omega),
        show k = lo by omega]

theorem rr_pair_cancel (m : Nat) (f : Nat → Int) :
    RRPair m f = rr_pair_tail (m/2) m f := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [RRPair, ih, rr_pair_push ((k+1)/2) k f (by omega)]
    by_cases he : (k+1)%2 = 0
    · rw [ite_eq_left he, rr_pair_peel (k/2) k f (by omega),
        show k/2+1 = (k+1)/2 by omega, show 2*((k+1)/2) = k+1 by omega, rr_pair_join]
    · rw [ite_eq_right he, show k/2 = (k+1)/2 by omega, rr_pair_join]

theorem rr_pair_small (lo hi : Nat) (f : Nat → Int) (n : Nat) (hn : n < 2*(lo+1)) :
    rr_pair_tail lo hi f n = f n := by
  induction hi with
  | zero => rfl
  | succ k ih =>
    rw [rr_pair_tail]
    split
    · rw [RRMinus, ite_eq_right (by omega), Int.sub_zero, ih]
    · rfl

theorem rr_pair_low (m : Nat) (f : Nat → Int) (n : Nat) (hn : n ≤ m) :
    RRPair m f n = f n := by
  rw [rr_pair_cancel, rr_pair_small _ _ _ _ (by omega)]

/- Individual factors · multiply, divide, skip -/
theorem rr_num {r : Nat} {a : Nat → Nat → Int} (h : RRProduct r a)
    (k : Nat) (kind : RRKind r (k+1) = 1) : a (k+1) = RRMinus (k+1) (a k) := by
  funext n
  rw [h.2 _ _ (Nat.succ_pos k)]
  simp only [kind, RRMinus]
  split <;> simp [Int.sub_eq_add_neg]

theorem rr_div {r : Nat} {a : Nat → Nat → Int} (h : RRProduct r a)
    (k : Nat) (kind : RRKind r (k+1) = 2) : RRMinus (k+1) (a (k+1)) = a k := by
  funext n
  have he := h.2 _ n (Nat.succ_pos k)
  unfold RRMinus
  by_cases hn : k+1 ≤ n <;> simp [kind, hn] at he ⊢ <;> omega

theorem rr_skip {r : Nat} {a : Nat → Nat → Int} (h : RRProduct r a)
    (k : Nat) (kind : RRKind r (k+1) = 0) : a (k+1) = a k := by
  funext n
  rw [h.2 _ _ (Nat.succ_pos k)]
  simp [kind]

/- Euler cancellation · back to the original quotient -/
theorem rr_prefix {r : Nat} {a : Nat → Nat → Int} (h : RRProduct r a)
    (m : Nat) : RRDen r m (a m) = RRPair m (a 0) := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [RRDen, RRPair, ← ih]
    by_cases hr : (k+1)%5 = r ∨ (k+1)%5 = 5-r
    · rw [ite_eq_left hr]
      by_cases he : (k+1)%2 = 0
      · rw [ite_eq_left he, ← rr_den_minus, rr_div h k (by simp [RRKind,hr,he])]
      · rw [ite_eq_right he, rr_skip h k (by simp [RRKind,hr,he])]
    · rw [ite_eq_right hr]
      by_cases he : (k+1)%2 = 0
      · rw [ite_eq_left he, rr_skip h k (by simp [RRKind,hr,he])]
      · rw [ite_eq_right he, rr_num h k (by simp [RRKind,hr,he]), rr_den_minus]

theorem rr_original {r : Nat} {a : Nat → Nat → Int} (h : RRProduct r a) :
    RROriginal r (fun i => a i i) := by
  intro n
  have he := rr_den_head r n (fun i => a i i) (a n) n
    (fun i hi => (rr_stable h (Nat.le_of_lt hi)).symm)
  change RRDen r n (fun i => a i i) n - RRDen r n (a n) n = a n n - a n n at he
  rw [rr_prefix h, rr_pair_low n _ n (Nat.le_refl n), h.1] at he
  omega

/- The quotient determines exactly one sequence -/
theorem rr_original_exists (r : Nat) : ∃ f, RROriginal r f := by
  obtain ⟨a,h⟩ := rr_exists r
  exact ⟨_,rr_original h⟩

theorem rr_original_lift {r : Nat} {f : Nat → Int} (hf : RROriginal r f) :
    ∃ a, RRProduct r a ∧ ∀ n, a n n = f n := by
  obtain ⟨a,h⟩ := rr_exists r
  have he := rr_original_unique (rr_original h) hf
  exact ⟨a,h, fun n => congrFun he n⟩

/-- OEIS A403837. The two exceptions are precisely degrees one and two. -/
theorem sharmaG {f : Nat → Int} (hf : RROriginal 1 f) (n : Nat) :
    0 ≤ (-1 : Int)^n * f n ∧ ((-1 : Int)^n * f n = 0 ↔ n = 1 ∨ n = 2) := by
  obtain ⟨a, ha, he⟩ := rr_original_lift hf
  have hs := rr_signs 1 a n (Or.inl rfl) ha
  unfold RRMag at hs
  rw [he n] at hs
  omega

/-- OEIS A403838. Strict alternation starts at the constant term. -/
theorem sharmaH {f : Nat → Int} (hf : RROriginal 2 f) (n : Nat) :
    0 < (-1 : Int)^n * f n := by
  obtain ⟨a, ha, he⟩ := rr_original_lift hf
  have hs := rr_signs 2 a n (Or.inr rfl) ha
  unfold RRMag at hs
  rw [he n] at hs
  omega

/-- Both sign laws for the uniquely determined quotient sequences. -/
theorem quotientSigns :
    (∃ f, RROriginal 1 f ∧ (∀ g, RROriginal 1 g → g = f) ∧
      ∀ n, 0 ≤ (-1 : Int)^n * f n ∧ ((-1 : Int)^n * f n = 0 ↔ n = 1 ∨ n = 2)) ∧
    (∃ f, RROriginal 2 f ∧ (∀ g, RROriginal 2 g → g = f) ∧
      ∀ n, 0 < (-1 : Int)^n * f n) := by
  obtain ⟨f, hf⟩ := rr_original_exists 1
  obtain ⟨g, hg⟩ := rr_original_exists 2
  exact ⟨⟨f, hf, fun _ h => rr_original_unique h hf, sharmaG hf⟩,
         ⟨g, hg, fun _ h => rr_original_unique h hg, sharmaH hg⟩⟩

#print axioms quotientSigns
#print axioms rr_original_exists
#print axioms rr_original_unique
#print axioms sharmaG
#print axioms sharmaH

end RogersRamanujan
