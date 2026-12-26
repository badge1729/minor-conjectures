import Init

/-!
# The distance-four greedy sequence (A399049)

Start at 1. Take the next integer unless it is the sum of two already
accepted terms four indices apart. Index 0 is a sentinel and cannot
occur in a forbidden pair. At step n every skipped x must be a forbidden
sum and a n must be free. This is the equivalence in greedyExists.

The main theorem greedyFour proves existence, the discrepancy bounds
and a uniform estimate for the counting function. The last two theorems
correct the residue assertion for n = 7. Lean 4.34.1, core library only.
-/

-- Existence by least free extension and well-founded recursion.
theorem greedyLeast (P : Nat → Prop) (h : ∃ x, P x) :
    ∃ u, P u ∧ ∀ x, x < u → ¬ P x := by
  obtain ⟨t, ht⟩ := h
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases s : ∃ y, y < t ∧ P y
    · obtain ⟨y, hy, hpy⟩ := s
      exact ih y hy hpy
    · exact ⟨t, ht, fun x hx hp => s ⟨x, hx, hp⟩⟩

theorem greedyBound (f : Nat → Nat) (n : Nat) :
    ∃ b, ∀ k, k ≤ n → f k < b := by
  induction n with
  | zero =>
    refine ⟨f 0 + 1, ?_⟩
    intro k hk
    have : k = 0 := by omega
    subst k
    omega
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c + f (n+1) + 1, ?_⟩
    intro k hk
    by_cases h : k = n+1
    · subst k; omega
    · have := hc k (by omega)
      omega

theorem greedyNext (n : Nat) (f : Nat → Nat) :
    ∃ u : Nat, (n = 0 → u = 0) ∧
      (1 ≤ n → f (n-1) < u ∧ ∀ x : Nat, f (n-1) < x → x ≤ u →
       ((∃ k : Nat, 1 ≤ k ∧ k+4 < n ∧ f k + f (k+4) = x) ↔ x < u)) := by
  by_cases hn : n = 0
  · exact ⟨0, fun _ => rfl, fun hp => by omega⟩
  let banned : Nat → Prop := fun x => ∃ k : Nat, 1 ≤ k ∧ k+4 < n ∧ f k + f (k+4) = x
  let free : Nat → Prop := fun x => f (n-1) < x ∧ ¬banned x
  have avail : ∃ x, free x := by
    obtain ⟨b, hb⟩ := greedyBound f n
    refine ⟨b+b, ?_, ?_⟩
    · have := hb (n-1) (by omega)
      omega
    · rintro ⟨k, hk, h4, heq⟩
      have hL := hb k (by omega)
      have hR := hb (k+4) (by omega)
      omega
  obtain ⟨u, ⟨hu, en⟩, low⟩ := greedyLeast free avail
  refine ⟨u, fun x => (hn x).elim, fun _ => ⟨hu, ?_⟩⟩
  intro x hx hxu
  change banned x ↔ x < u
  constructor
  · intro h
    have : x ≠ u := by intro eq; subst x; exact en h
    omega
  · intro lt
    exact Classical.byContradiction fun hf => low x lt ⟨hx, hf⟩

theorem greedyExists : ∃ a : Nat → Nat, a 0 = 0 ∧ (∀ n : Nat, a n < a (n+1)) ∧
    (∀ n : Nat, 1 ≤ n → ∀ x : Nat, a (n-1) < x → x ≤ a n →
    ((∃ k : Nat, 1 ≤ k ∧ k+4 < n ∧ a k + a (k+4) = x) ↔ x < a n)) := by
  let step : ∀ n : Nat, (∀ i : Nat, i < n → Nat) → Nat := fun n r =>
    Classical.choose (greedyNext n (fun i => if hi : i < n then r i hi else 0))
  let a : Nat → Nat := Nat.lt_wfRel.wf.fix (C := fun _ => Nat) step
  let pre : Nat → Nat → Nat := fun n i => if i < n then a i else 0
  have equation (n : Nat) : a n = Classical.choose (greedyNext n (pre n)) := by
    have eq : a n = step n (fun i _ => a i) := WellFounded.fix_eq Nat.lt_wfRel.wf step n
    rw [eq]
  have spec (n : Nat) : (n = 0 → a n = 0) ∧ (1 ≤ n → pre n (n-1) < a n ∧
      ∀ x : Nat, pre n (n-1) < x → x ≤ a n →
      ((∃ k : Nat, 1 ≤ k ∧ k+4 < n ∧ pre n k + pre n (k+4) = x) ↔ x < a n)) := by
    rw [equation n]
    exact Classical.choose_spec (greedyNext n (pre n))
  refine ⟨a, (spec 0).1 rfl, ?_, ?_⟩
  · intro n
    simpa [pre] using ((spec (n+1)).2 (by omega)).1
  · intro n hn x hx hxn
    have hx' : pre n (n-1) < x := by simpa [pre, show n-1 < n by omega] using hx
    rw [← ((spec n).2 hn).2 x hx' hxn]
    constructor
    · rintro ⟨k, hk, h4, heq⟩
      exact ⟨k, hk, h4, by simpa [pre, h4, show k < n by omega] using heq⟩
    · rintro ⟨k, hk, h4, heq⟩
      exact ⟨k, hk, h4, by simpa [pre, h4, show k < n by omega] using heq⟩

-- The i-th omitted value is a i + a (i+4). Exactly i values are missing below a n = n+i.
theorem greedyGaps (a : Nat → Nat) (z : a 0 = 0) (inc : ∀ n : Nat, a n < a (n+1))
    (greedy : (∀ n : Nat, 1 ≤ n → ∀ x : Nat, a (n-1) < x → x ≤ a n →
    ((∃ k : Nat, 1 ≤ k ∧ k+4 < n ∧ a k + a (k+4) = x) ↔ x < a n))) :
    a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 3 ∧ a 4 = 4 ∧ a 5 = 5 ∧ a 6 = 7 ∧
    (∀ n : Nat, 7 ≤ n → ∃ i : Nat, 1 ≤ i ∧ i+5 < n ∧ a n = n+i ∧
       a i + a (i+4) < a n ∧ a n < a (i+1) + a (i+5)) := by
  have mono : ∀ u v : Nat, u ≤ v → a u ≤ a v := by
    intro u v huv
    induction huv with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (inc _))
  have gapHit : ∀ n i x : Nat, a n < x → x ≤ a (n+1) →
      a i + a (i+4) < x → x < a (i+1) + a (i+5) → a (n+1) = x := by
    intro n i x hx hx' hlt hgt
    by_cases h : x < a (n+1)
    · obtain ⟨k, _, _, hsum⟩ := (greedy (n+1) (by omega) x hx hx').mpr h
      by_cases hk : k ≤ i
      · have := mono k i hk
        have := mono (k+4) (i+4) (by omega)
        omega
      · have := mono (i+1) k (by omega)
        have := mono (i+5) (k+4) (by omega)
        omega
    · omega
  have small : ∀ n : Nat, n ≤ 5 → a n = n := by
    intro n
    induction n with
    | zero => intro; exact z
    | succ n ih =>
      intro hn
      have hp := ih (by omega)
      have hinc := inc n
      by_cases h : n+1 < a (n+1)
      · obtain ⟨k, hk, hu, _⟩ := (greedy (n+1) (by omega) (n+1)
          (show a n < n+1 by omega) (by omega)).mpr h
        omega
      · omega
  have a1 := small 1 (by decide)
  have a2 := small 2 (by decide)
  have a5 := small 5 (by decide)
  have a6 : a 6 = 7 := by
    have hinc : a 5 < a 6 := inc 5
    have h6 := (greedy 6 (by decide) 6 (show a 5 < 6 by omega)
      (show 6 ≤ a 6 by omega)).mp ⟨1, by decide, by decide, show a 1 + a 5 = 6 by omega⟩
    exact gapHit 5 1 7 (by omega) (show 7 ≤ a 6 by omega) (show a 1 + a 5 < 7 by omega)
      (show 7 < a 2 + a 6 by omega)
  refine ⟨a1, a2, small 3 (by decide), small 4 (by decide), a5, a6, ?_⟩
  intro n
  induction n with
  | zero => intro; omega
  | succ n ih =>
    intro hn
    have hs := inc n
    by_cases he : n = 6
    · subst n
      have h7 : a 7 = 8 := gapHit 6 1 8 (by omega) (by omega)
        (show a 1 + a 5 < 8 by omega) (show 8 < a 2 + a 6 by omega)
      exact ⟨1, by decide, by decide, h7, show a 1 + a 5 < a 7 by omega,
        show a 7 < a 2 + a 6 by omega⟩
    obtain ⟨i, hi, hb, hv, hlo, hhi⟩ := ih (by omega)
    by_cases hit : a (i+1) + a (i+5) = a n + 1
    · have hskip := (greedy (n+1) (by omega) (a n + 1)
        (show a n < a n + 1 by omega) (by omega)).mp ⟨i+1, by omega, by omega, hit⟩
      have h1 := inc (i+1)
      have h2 := inc (i+5)
      have hnext : a n + 2 < a ((i+1)+1) + a ((i+5)+1) := by omega
      have heq := gapHit n (i+1) (a n + 2) (by omega) (by omega)
        (show a (i+1) + a (i+5) < a n + 2 by omega) hnext
      exact ⟨i+1, by omega, by omega, by omega, show a (i+1)+a (i+5) < a (n+1) by omega,
        show a (n+1) < a ((i+1)+1) + a ((i+5)+1) by omega⟩
    · have heq := gapHit n i (a n + 1) (by omega) (by omega) (by omega) (by omega)
      exact ⟨i, hi, by omega, by omega, by omega, by omega⟩

-- Offsets 0, 1 and 2 all occur.
theorem greedyAttained (a : Nat → Nat) (z : a 0 = 0) (inc : ∀ n : Nat, a n < a (n+1))
    (greedy : (∀ n : Nat, 1 ≤ n → ∀ x : Nat, a (n-1) < x → x ≤ a n →
    ((∃ k : Nat, 1 ≤ k ∧ k+4 < n ∧ a k + a (k+4) = x) ↔ x < a n))) :
    (3*1-1)/2 - a 1 = 0 ∧ (3*3-1)/2 - a 3 = 1 ∧ (3*5-1)/2 - a 5 = 2 := by
  obtain ⟨h1, _, h3, _, h5, _⟩ := greedyGaps a z inc greedy
  rw [h1,h3,h5]
  decide

-- Simultaneous induction on the error and the residue classes of its two extremes.
theorem greedyInvariantSharp (r : Nat → Int)
    (h1 : r 1 = 1) (h2 : r 2 = 2) (h3 : r 3 = 3) (h4 : r 4 = 4) (h5 : r 5 = 5) (h6 : r 6 = 4)
    (par : ∀ n : Nat, r n % 2 = (n : Int) % 2)
    (gap : ∀ n : Nat, 7 ≤ n → ∃ i : Nat, 1 ≤ i ∧ i+5 < n ∧
      r n = (n : Int) - 2*i ∧
      14 ≤ 2*r n + r i + r (i+4) ∧ 2*r n + r (i+1) + r (i+5) ≤ 16) :
    ∀ n : Nat, 2 ≤ n → (2 ≤ r n ∧ r n ≤ 5) ∧
      (r n = 2 → n = 2 ∨ n%8 = 4) ∧ (r n = 5 → (n=7 ∨ n%8 ≠ 7) ∧ n ≠ 11) := by
  have lower (n i : Nat) (u v w : Int)
      (eq : u = (n : Int) - 2*i) (lo : 14 ≤ 2*u + v+w) (hv : v ≤ 5) (hw : w ≤ 5)
      (pv : v%2 = (i : Int)%2) (three : i=3 → v=3)
      (ev : v=5 → i=7 ∨ i%8 ≠ 7)
      (ew : w=5 → (i+4=7 ∨ (i+4)%8 ≠ 7) ∧ i+4 ≠ 11) :
      2 ≤ u ∧ (u=2 → n=2 ∨ n%8 = 4) := by
    refine ⟨by omega, ?_⟩
    intro h
    have a := ev (by omega)
    have b := ew (by omega)
    omega
  have upper (n i : Nat) (u v w : Int)
      (eq : u = (n : Int) - 2*i) (hi : 2*u + v+w ≤ 16) (hv : 2 ≤ v) (hw : 2 ≤ w)
      (pv : v%2 = ((i+1 : Nat) : Int)%2) (pw : w%2 = ((i+5 : Nat) : Int)%2)
      (four : i+1=4 → v=4)
      (ev : v=2 → i+1=2 ∨ (i+1)%8 = 4)
      (ew : w=2 → i+5=2 ∨ (i+5)%8 = 4) :
      u ≤ 5 ∧ (u=5 → (n=7 ∨ n%8 ≠ 7) ∧ n ≠ 11) := by
    have h : 6 ≤ v+w := by omega
    refine ⟨by omega, ?_⟩
    intro ha
    omega
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hs : n < 7
    · have cases : n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 := by omega
      rcases cases with h|h|h|h|h <;> subst n <;> omega
    obtain ⟨i,hi,hn',eq,lo,up⟩ := gap n (by omega)
    have a := ih (i+1) (by omega) (by omega)
    have b := ih (i+4) (by omega) (by omega)
    have c := ih (i+5) (by omega) (by omega)
    have d : r i ≤ 5 ∧ (r i = 5 → i=7 ∨ i%8 ≠ 7) := by
      by_cases h : i=1
      · rw [h, h1]; omega
      have e := ih i (by omega) (by omega)
      exact ⟨e.1.2, fun h5' => (e.2.2 h5').1⟩
    have l := lower n i _ _ _ eq lo d.1 b.1.2 (par i)
      (fun h => h ▸ h3) d.2 b.2.2
    have u := upper n i _ _ _ eq up a.1.1 c.1.1 (par (i+1)) (par (i+5))
      (fun h => h ▸ h4) a.2.1 c.2.1
    exact ⟨⟨l.1, u.1⟩, l.2, u.2⟩

-- Translate the strict gap inequalities into integer inequalities for e n = 3n - 2a(n).
theorem greedyError (a : Nat → Nat) (z : a 0 = 0) (inc : ∀ n : Nat, a n < a (n+1))
    (greedy : (∀ n : Nat, 1 ≤ n → ∀ x : Nat, a (n-1) < x → x ≤ a n →
    ((∃ k : Nat, 1 ≤ k ∧ k+4 < n ∧ a k + a (k+4) = x) ↔ x < a n))) :
    ∀ n : Nat, 2 ≤ n →
      let e := 3 * (n : Int) - 2 * a n
      (2 ≤ e ∧ e ≤ 5) ∧ (e = 2 → n = 2 ∨ n%8 = 4) ∧
      (e = 5 → (n=7 ∨ n%8 ≠ 7) ∧ n ≠ 11) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, gaps⟩ := greedyGaps a z inc greedy
  let r : Nat → Int := fun n => 3 * (n : Int) - 2 * a n
  have h1 : r 1 = 1 := by dsimp [r]; omega
  have h2 : r 2 = 2 := by dsimp [r]; omega
  have h3 : r 3 = 3 := by dsimp [r]; omega
  have h4 : r 4 = 4 := by dsimp [r]; omega
  have h5 : r 5 = 5 := by dsimp [r]; omega
  have h6 : r 6 = 4 := by dsimp [r]; omega
  have par : ∀ n : Nat, r n % 2 = (n : Int) % 2 := by
    intro n
    dsimp [r]
    omega
  have gap : ∀ n : Nat, 7 ≤ n → ∃ i : Nat, 1 ≤ i ∧ i+5 < n ∧
      r n = (n : Int) - 2*i ∧
      14 ≤ 2*r n + r i + r (i+4) ∧ 2*r n + r (i+1) + r (i+5) ≤ 16 := by
    intro n hn
    obtain ⟨i, pos, lt, eq, l, u⟩ := gaps n hn
    refine ⟨i, pos, lt, ?_, ?_, ?_⟩ <;> dsimp [r] <;> omega
  exact greedyInvariantSharp r h1 h2 h3 h4 h5 h6 par gap

-- In the interval a n ≤ x < a (n+1), precisely n positive terms have been accepted.
theorem greedyCount (a : Nat → Nat) (z : a 0 = 0) (one : a 1 = 1)
    (inc : ∀ n : Nat, a n < a (n+1))
    (tight : ∀ n : Nat, 2 ≤ n → 2*a n+2 ≤ 3*n ∧ 3*n ≤ 2*a n+5) :
    ∀ x : Nat, 1 ≤ x → ∃ n : Nat, a n ≤ x ∧ x < a (n+1) ∧ 2*x ≤ 3*n ∧ 3*n ≤ 2*x+5 := by
  have locate : ∀ x : Nat, ∃ n : Nat, a n ≤ x ∧ x < a (n+1) := by
    intro x
    induction x with
    | zero => exact ⟨0, by omega, by change 0 < a 1; omega⟩
    | succ x ih =>
      obtain ⟨n, lo, hi⟩ := ih
      by_cases h : x+1 < a (n+1)
      · exact ⟨n, by omega, h⟩
      · have more := inc (n+1)
        exact ⟨n+1, by omega, by omega⟩
  intro x hx
  obtain ⟨n, lo, hi⟩ := locate x
  have hn : 1 ≤ n := by
    by_cases h : n = 0
    · subst n
      change x < a 1 at hi
      omega
    · omega
  have up := (tight (n+1) (by omega)).1
  refine ⟨n, lo, hi, by omega, ?_⟩
  by_cases h : n = 1
  · omega
  · have low := (tight n (by omega)).2
    omega

theorem greedyFour :
(∃ a : Nat → Nat, a 0 = 0 ∧ (∀ n : Nat, a n < a (n+1)) ∧
  (∀ n : Nat, 1 ≤ n → ∀ x : Nat, a (n-1) < x → x ≤ a n →
    ((∃ k : Nat, 1 ≤ k ∧ k+4 < n ∧ a k + a (k+4) = x) ↔ x < a n))) ∧
(∀ a : Nat → Nat, a 0 = 0 → (∀ n : Nat, a n < a (n+1)) →
  (∀ n : Nat, 1 ≤ n → ∀ x : Nat, a (n-1) < x → x ≤ a n →
    ((∃ k : Nat, 1 ≤ k ∧ k+4 < n ∧ a k + a (k+4) = x) ↔ x < a n)) →
  (∀ n : Nat, 1 ≤ n → a n ≤ (3*n-1)/2 ∧ (3*n-1)/2 ≤ a n+2) ∧
  (∀ n : Nat, 2 ≤ n → 2*a n+2 ≤ 3*n ∧ 3*n ≤ 2*a n+5) ∧
  (∀ x : Nat, 1 ≤ x → ∃ n : Nat, a n ≤ x ∧ x < a (n+1) ∧ 2*x ≤ 3*n ∧ 3*n ≤ 2*x+5)) := by
  constructor
  · exact greedyExists
  intro a z inc greedy
  have a1 := (greedyGaps a z inc greedy).1
  have tight : ∀ n : Nat, 2 ≤ n → 2*a n+2 ≤ 3*n ∧ 3*n ≤ 2*a n+5 := by
    intro n hn
    have cert := (greedyError a z inc greedy n hn).1
    omega
  refine ⟨?_, tight, greedyCount a z a1 inc tight⟩
  intro n hn
  by_cases first : n = 1
  · subst n
    omega
  · have est := tight n (by omega)
    omega

theorem correctedResidues (a : Nat → Nat) (z : a 0 = 0) (inc : ∀ n : Nat, a n < a (n+1))
    (greedy : (∀ n : Nat, 1 ≤ n → ∀ x : Nat, a (n-1) < x → x ≤ a n →
    ((∃ k : Nat, 1 ≤ k ∧ k+4 < n ∧ a k + a (k+4) = x) ↔ x < a n))) :
    a 7 = 8 ∧ (3*7-1)/2 - a 7 = 2 ∧
    (∀ n : Nat, 2 < n → n ≠ 7 →
      (n%8 = 0 ∨ n%8 = 2 ∨ n%8 = 6 ∨ n%8 = 7) →
      a n + 1 = (3*n-1)/2) := by
  have gaps := (greedyGaps a z inc greedy).2.2.2.2.2.2
  have sharp := greedyError a z inc greedy
  have seven : a 7 = 8 := by
    obtain ⟨i, hi, lt, eq, _⟩ := gaps 7 (by decide)
    omega
  refine ⟨seven, by omega, ?_⟩
  intro n big ne classes
  obtain ⟨both, low, high⟩ := sharp n (by omega)
  omega

theorem onlyException (a : Nat → Nat) (z : a 0 = 0) (inc : ∀ n : Nat, a n < a (n+1))
    (greedy : (∀ n : Nat, 1 ≤ n → ∀ x : Nat, a (n-1) < x → x ≤ a n →
    ((∃ k : Nat, 1 ≤ k ∧ k+4 < n ∧ a k + a (k+4) = x) ↔ x < a n)))
    (n : Nat) (big : 2 < n)
    (classes : n%8 = 0 ∨ n%8 = 2 ∨ n%8 = 6 ∨ n%8 = 7)
    (bad : a n + 1 ≠ (3*n-1)/2) : n = 7 := by
  apply Classical.byContradiction
  intro ne
  exact bad ((correctedResidues a z inc greedy).2.2 n big ne classes)

#print axioms greedyFour
#print axioms greedyAttained
#print axioms correctedResidues
#print axioms onlyException
