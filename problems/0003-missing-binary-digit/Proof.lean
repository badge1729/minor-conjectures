/-
MathOverflow 434911 | A closed form for a(2^m (2^n - 2^p - 1))
https://mathoverflow.net/questions/434911/closed-form-for-a2m2n-2p-1

Lean 4.34.1, using only the default prelude. Run with lean Proof.lean.

Main theorem     mo434911            original recurrence and full proposed sum
Simplification   mo434911_compact    no division or alternating inner sum
Well-posedness   source_exists       explicit trailing-zero function
                 source_unique       all such sequences agree

For each integer z, consider the function m ↦ a(2^m z).
Appending a zero shifts m by one. Appending a one advances a signed
factorial-weighted power sum by the Stirling recurrence. The one missing
digit therefore multiplies just one row by the column index. Expanding
the remaining advances by finite differences recovers the proposed sum.
-/

namespace MissingDigit

-- sumN t f sums over 0 ≤ k < t. The outer series runs from 1 through n.
def sumN : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n+1, f => sumN n f + f n

def fact : Nat → Int
  | 0 => 1
  | n+1 => (n+1 : Nat) * fact n

def binom : Nat → Nat → Int
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n k + binom n (k+1)

def stir : Nat → Nat → Int
  | 0, 0 => 1
  | 0, _+1 => 0
  | _+1, 0 => 0
  | n+1, i+1 => stir n i + (i+1 : Nat) * stir n (i+1)

def dif : Nat → Nat → Nat → Int
  | 0, 0, _ => 1
  | 0, _+1, _ => 0
  | p+1, 0, i => (i : Int) * dif p 0 i
  | p+1, j+1, i => (i : Int) * dif p (j+1) i + dif p j (i-1)

def alt (p j i : Nat) : Int :=
  sumN (j+1) (fun k => ((i : Int) - k)^p * binom j k * (-1)^k)

def seqLaw (a : Nat → Int) : Prop :=
  a 0 = 1 ∧ (∀ z, a (2*z+1) = a z) ∧
  (∀ m z : Nat, a (2^(m+1)*(2*z+1)) =
    a (2^m*(2*z+1)) + a (2^(m+1)*z) + a (2^m*(4*z+1)))

def upSeq : Nat → (Nat → Int) → Int
  | 0, g => g 0
  | m+1, g => upSeq m g + g (m+1) + upSeq m (fun k => g (k+1))

def series (n : Nat) (c : Nat → Int) (m : Nat) : Int :=
  sumN n (fun k => c (k+1) * ((k+1 : Nat) : Int)^m)

def stepRow (c : Nat → Int) (i : Nat) : Int :=
  (i : Int) * (c (i-1) - c i)

def signedF (n i : Nat) : Int := (-1)^(n-i) * fact i

def advance (f : Nat → Int) (i : Nat) : Int :=
  f (i-1) + (i : Int) * f i

def evolve : Nat → (Nat → Int) → Nat → Int
  | 0, f => f
  | p+1, f => advance (evolve p f)

def spread (p : Nat) (f : Nat → Int) (i : Nat) : Int :=
  sumN (p+1) (fun j => f (i-j) * dif p j i)

-- The proposed sum. For r = n-p > 0 we have stir r 0 = 0, so truncated
-- subtraction implements the zero convention for negative Stirling indices.
-- The lemma dif_weighted below proves that the integer divisions are exact.
def conjectured (n m p : Nat) : Int :=
  series n (fun i => signedF n i *
    (((i : Int) - p + 1) * stir n i - stir (n-p) (i-p) +
      sumN (p-1) (fun j =>
        (((p : Int) - j - 1) * stir (n-p) (i-j) * alt p j i) / fact j))) m

def weighted (r : Nat) (i : Nat) : Int := (i : Int) * stir r i

def spectral (n : Nat) (f : Nat → Int) (m : Nat) : Int :=
  series n (fun i => signedF n i * f i) m

def block (a : Nat → Int) (z : Nat) (m : Nat) : Int := a (2^m * z)

def finiteRow (n : Nat) (f : Nat → Int) : Prop := f 0 = 0 ∧ ∀ i, n < i → f i = 0

-- The two even clauses apply to positive inputs, as q(0) is immaterial.
def sourceLaw (q : Nat → Nat) (a : Nat → Int) : Prop :=
  (∀ z, q (2*z+1) = 0) ∧
  (∀ t, 0 < t → q (2*t) = q t + 1) ∧
  a 0 = 1 ∧
  (∀ z, a (2*z+1) = a z) ∧
  (∀ t, 0 < t → a (2*t) = a t + a (t - 2^(q t)) + a (2*t - 2^(q t)))

theorem source_seq (q : Nat → Nat) (a : Nat → Int) (h : sourceLaw q a) : seqLaw a := by
  obtain ⟨qo, qe, a0, ao, ae⟩ := h
  refine ⟨a0, ao, ?_⟩
  intro m z
  have hp (d : Nat) : 0 < 2^d * (2*z+1) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
  have hd (d : Nat) : 2^(d+1) * (2*z+1) = 2 * (2^d * (2*z+1)) := by
    rw [Nat.pow_succ, Nat.mul_comm (2^d) 2, Nat.mul_assoc]
  have hq (d : Nat) : q (2^d * (2*z+1)) = d := by
    induction d with
    | zero => simpa using qo z
    | succ d ih => rw [hd, qe _ (hp d), ih]
  have hs : 2^m * (2*z+1) - 2^m = 2^(m+1) * z := by
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
  have ht : 2 * (2^m * (2*z+1)) - 2^m = 2^m * (4*z+1) := by
    have he : 2 * (2^m * (2*z+1)) = 2^m * (4*z+1) + 2^m := by
      clear qo qe a0 ao ae hp hd hq hs
      grind
    rw [he, Nat.add_sub_cancel]
  rw [hd, ae _ (hp m), hq, hs, ht]

-- Construct the sequence directly, without assuming a formula for any index.
def encodeSeq (z : Nat) : Nat → Int :=
  if z = 0 then fun _ => 1
  else if z % 2 = 0 then fun m => encodeSeq (z/2) (m+1)
  else fun m => upSeq m (encodeSeq (z/2))
termination_by z
decreasing_by all_goals omega

theorem encodeSeq_zero (m : Nat) : encodeSeq 0 m = 1 := by
  rw [encodeSeq]
  simp

theorem encodeSeq_even (z m : Nat) : encodeSeq (2*z) m = encodeSeq z (m+1) := by
  by_cases hz : z = 0
  · simp [hz, encodeSeq_zero]
  · rw [encodeSeq, ite_eq_right (by omega), ite_eq_left (by omega),
      show 2*z/2 = z by omega]

theorem encodeSeq_odd (z m : Nat) : encodeSeq (2*z+1) m = upSeq m (encodeSeq z) := by
  rw [encodeSeq, ite_eq_right (by omega), ite_eq_right (by omega),
    show (2*z+1)/2 = z by omega]

theorem encodeSeq_pow (z m : Nat) : encodeSeq (2^m*z) 0 = encodeSeq z m := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ, Nat.mul_assoc, ih, encodeSeq_even]

theorem seqLaw_exists : ∃ a : Nat → Int, seqLaw a := by
  refine ⟨fun z => encodeSeq z 0, encodeSeq_zero 0, ?_, ?_⟩
  · intro z
    simp only [encodeSeq_odd, upSeq]
  · intro m z
    simp only [encodeSeq_pow, show 4*z+1 = 2*(2*z)+1 by omega, encodeSeq_odd, upSeq]
    have he : encodeSeq (2*z) = fun k => encodeSeq z (k+1) := funext (encodeSeq_even z)
    rw [he]

theorem seqLaw_factor (n : Nat) (hn : 0 < n) : ∃ m z : Nat, n = 2^m * (2*z+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n % 2 = 0
    · obtain ⟨m, z, he⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨m+1, z, ?_⟩
      rw [Nat.pow_succ, Nat.mul_comm (2^m), Nat.mul_assoc, ← he]
      omega
    · refine ⟨0, n/2, ?_⟩
      rw [Nat.pow_zero, Nat.one_mul]
      omega

theorem seqLaw_unique (a b : Nat → Int) (ha : seqLaw a) (hb : seqLaw b) : a = b := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hz : n = 0
    · rw [hz, ha.1, hb.1]
    obtain ⟨m, z, he⟩ := seqLaw_factor n (by omega)
    subst n
    cases m with
    | zero =>
      rw [Nat.pow_zero, Nat.one_mul] at ih ⊢
      rw [ha.2.1, hb.2.1, ih z (by omega)]
    | succ m =>
      have hlt (k : Nat) (hk : k < 2*(2*z+1)) :
          2^m*k < 2^(m+1)*(2*z+1) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
        exact Nat.mul_lt_mul_of_pos_left hk (Nat.pow_pos (by decide))
      have hmid : 2^(m+1)*z < 2^(m+1)*(2*z+1) :=
        Nat.mul_lt_mul_of_pos_left (by omega) (Nat.pow_pos (by decide))
      rw [ha.2.2, hb.2.2, ih _ (hlt (2*z+1) (by omega)), ih _ hmid,
        ih _ (hlt (4*z+1) (by omega))]

-- The alternating sum divided by j! is a finite difference coefficient.
theorem dif_above (p j i : Nat) (h : p < j) : dif p j i = 0 := by
  induction p generalizing j i with
  | zero =>
    cases j with
    | zero => omega
    | succ k => rfl
  | succ p ih =>
    cases j with
    | zero => omega
    | succ k =>
      rw [dif, ih (k+1) i (by omega), ih k (i-1) (by omega)]
      simp

theorem dif_diag (p i : Nat) : dif p p i = 1 := by
  induction p generalizing i with
  | zero => rfl
  | succ p ih =>
    rw [dif, dif_above p (p+1) i (by omega), ih]
    simp

theorem dif_back (p j i : Nat) (hji : j ≤ i) :
    ((j+1 : Nat) : Int) * dif p (j+1) (i+1) = dif p j (i+1) - dif p j i := by
  induction p generalizing j i with
  | zero => cases j <;> simp [dif]
  | succ p ih =>
    have h := ih j i hji
    cases j with
    | zero =>
      simp only [dif, Nat.add_sub_cancel, Int.natCast_add, Int.natCast_one] at h ⊢
      clear ih
      grind
    | succ j =>
      cases i with
      | zero => omega
      | succ i =>
        have k := ih j i (by omega)
        simp only [dif, Nat.add_sub_cancel, Int.natCast_add, Int.natCast_one] at k h ⊢
        clear ih
        grind

theorem binom_off (j k : Nat) (h : j < k) : binom j k = 0 := by
  induction j generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k => rw [binom, ih k (by omega), ih (k+1) (by omega), Int.zero_add]

theorem alt_partial (p j i t : Nat) :
    sumN (t+1) (fun k => (((i+1 : Nat) : Int) - k)^p * binom (j+1) k * (-1)^k) =
      sumN (t+1) (fun k => (((i+1 : Nat) : Int) - k)^p * binom j k * (-1)^k) -
      sumN t (fun k => ((i : Int) - k)^p * binom j k * (-1)^k) := by
  induction t with
  | zero => simp [sumN, binom]
  | succ t ih =>
    rw [sumN, ih]
    conv => rhs; lhs; rw [sumN]
    conv => rhs; rhs; rw [sumN]
    have h : ((i+1 : Nat) : Int) - ((t+1 : Nat) : Int) = (i : Int) - t := by omega
    rw [h, binom, Int.pow_succ (-1) t]
    clear ih
    grind

theorem alt_back (p j i : Nat) :
    alt p (j+1) (i+1) = alt p j (i+1) - alt p j i := by
  unfold alt
  rw [alt_partial, sumN, binom_off j (j+1) (by omega)]
  simp

theorem dif_first (p i : Nat) : dif p 0 i = (i : Int)^p := by
  induction p with
  | zero => simp [dif]
  | succ p ih => rw [dif, ih, Int.pow_succ, Int.mul_comm]

theorem dif_alt (p j i : Nat) (h : j ≤ i) : fact j * dif p j i = alt p j i := by
  induction j generalizing i with
  | zero => simp [dif_first, alt, sumN, binom, fact]
  | succ j ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [fact, alt_back, ← ih (i+1) (by omega), ← ih i (by omega),
          ← Int.mul_sub, ← dif_back p j i (by omega)]
      rw [Int.mul_comm _ (fact j), Int.mul_assoc]

theorem fact_pos (j : Nat) : 0 < fact j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [fact]
    exact Int.mul_pos (by omega) ih

theorem dif_quot (p j i : Nat) (h : j ≤ i) (c : Int) :
    c * alt p j i / fact j = c * dif p j i := by
  have hn : fact j ≠ 0 := by have := fact_pos j; omega
  rw [← dif_alt p j i h, Int.mul_comm (fact j), ← Int.mul_assoc]
  exact Int.mul_ediv_cancel _ hn

theorem dif_weighted (p j i r : Nat) (hr : 0 < r) (c : Int) :
    c * stir r (i-j) * alt p j i / fact j = c * stir r (i-j) * dif p j i := by
  by_cases h : j ≤ i
  · exact dif_quot p j i h _
  · have hi : i-j = 0 := by omega
    cases r with
    | zero => omega
    | succ r => simp [hi, stir]

theorem spread_partial (p n i : Nat) (f : Nat → Int) :
    sumN (n+1) (fun j => f (i-j) * dif (p+1) j i) =
      sumN n (fun j => f (i-1-j) * dif p j (i-1)) +
      (i : Int) * sumN (n+1) (fun j => f (i-j) * dif p j i) := by
  induction n with
  | zero =>
    simp [sumN, dif]
    grind
  | succ n ih =>
    rw [sumN, ih, sumN.eq_2 (fun j => f (i-1-j) * dif p j (i-1)) n,
        sumN.eq_2 _ (n+1), dif]
    have h : i-(n+1) = i-1-n := by omega
    rw [h]
    grind

theorem evolve_spread (p : Nat) (f : Nat → Int) (_hf : f 0 = 0) (i : Nat) :
    evolve p f i = spread p f i := by
  induction p generalizing i with
  | zero => simp [evolve, spread, sumN, dif]
  | succ p ih =>
    rw [evolve, advance, ih, ih]
    unfold spread
    rw [spread_partial, sumN.eq_2 _ (p+1), dif_above p (p+1) i (by omega)]
    simp

theorem evolve_stir (p r : Nat) (hr : 0 < r) :
    evolve p (stir r) = stir (r+p) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [evolve, ih, Nat.add_succ]
    funext i
    cases i with
    | zero =>
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show r+p ≠ 0 by omega)
      rw [hn]
      simp [advance, stir]
    | succ i =>
      simp [advance, stir]

-- How a binary digit changes a finite sum of exponential sequences.
theorem series_snoc (n : Nat) (c : Nat → Int) (m : Nat) :
    series (n+1) c m = series n c m + c (n+1) * ((n+1 : Nat) : Int)^m := by
  unfold series
  rw [sumN]

theorem shift_series (n : Nat) (c : Nat → Int) (m : Nat) :
    series n c (m+1) = series n (fun i => (i : Int) * c i) m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [series_snoc, series_snoc, ih, Int.pow_succ]
    grind

theorem step_series_zero (n : Nat) (c : Nat → Int) :
    series (n+1) (stepRow c) 0 =
      series n c 0 + c 0 - ((n+1 : Nat) : Int) * c (n+1) := by
  induction n with
  | zero => simp [series, stepRow, sumN]
  | succ n ih =>
    rw [series_snoc, series_snoc n c, ih]
    simp only [stepRow, Nat.add_sub_cancel, Int.pow_zero, Int.mul_one, Int.natCast_add,
      Int.natCast_one]
    grind

theorem step_series_succ (n : Nat) (c : Nat → Int) (m : Nat) :
    series n (stepRow c) (m+1) =
      series n (stepRow c) m + series n c (m+1) +
        series n (stepRow (fun i => (i : Int) * c i)) m := by
  induction n with
  | zero => simp [series, sumN]
  | succ n ih =>
    rw [series_snoc, series_snoc, series_snoc, series_snoc, ih]
    simp only [stepRow, Nat.add_sub_cancel, Int.pow_succ, Int.natCast_add, Int.natCast_one]
    grind

theorem up_series (n : Nat) (c : Nat → Int) (hc : c 0 = 0) (ht : c (n+1) = 0) (m : Nat) :
    upSeq m (series n c) = series (n+1) (stepRow c) m := by
  induction m generalizing c with
  | zero =>
    rw [upSeq, step_series_zero]
    simp [hc, ht]
  | succ m ih =>
    have hs : (fun k => series n c (k+1)) = series n (fun i => (i : Int) * c i) :=
      funext (shift_series n c)
    have ht' : series (n+1) c (m+1) = series n c (m+1) := by
      rw [series_snoc]
      simp [ht]
    rw [upSeq, hs, ih c hc ht, ih _ (by simp) (by simp [ht]), step_series_succ, ht']

theorem block_even (a : Nat → Int) (z m : Nat) :
    block a (2*z) m = block a z (m+1) := by
  simp only [block, Nat.pow_succ, Nat.mul_assoc]

theorem block_odd (a : Nat → Int) (ha : seqLaw a) (z m : Nat) :
    block a (2*z+1) m = upSeq m (block a z) := by
  induction m generalizing z with
  | zero => simpa [block, upSeq] using ha.2.1 z
  | succ m ih =>
    have hs : (fun k => block a z (k+1)) = block a (2*z) :=
      funext fun k => (block_even a z k).symm
    rw [upSeq, hs, ← ih z, ← ih (2*z), show 2*(2*z)+1 = 4*z+1 by omega]
    exact ha.2.2 m z

theorem bit_bound (r p : Nat) (hr : 0 < r) :
    2^p < (2 : Nat)^(r+p) := by
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem append_one (r p : Nat) (hr : 0 < r) :
    2^(r+(p+1)) - 2^(p+1) - 1 = 2*(2^(r+p)-2^p-1) + 1 := by
  have := bit_bound r p hr
  rw [← Nat.add_assoc, Nat.pow_succ, Nat.pow_succ 2 p]
  omega

theorem advance_row (n : Nat) (f : Nat → Int) (hf : finiteRow n f) :
    finiteRow (n+1) (advance f) := by
  constructor
  · simp [advance, hf.1]
  · intro i hi
    simp [advance, hf.2 (i-1) (by omega), hf.2 i (by omega)]

theorem step_signed (n : Nat) (f : Nat → Int) (hf : finiteRow n f) :
    stepRow (fun i => signedF n i * f i) =
      fun i => signedF (n+1) i * advance f i := by
  funext i
  cases i with
  | zero => simp [stepRow, advance, hf.1]
  | succ k =>
    simp only [stepRow, signedF, advance, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
    simp only [fact]
    by_cases hk : k < n
    · rw [show n - k = n - (k+1) + 1 by omega, Int.pow_succ]
      grind
    · rw [hf.2 (k+1) (by omega)]
      grind

theorem lift_spectral (n : Nat) (f : Nat → Int) (hf : finiteRow n f) (m : Nat) :
    upSeq m (spectral n f) = spectral (n+1) (advance f) m := by
  unfold spectral
  rw [up_series n _ (by simp [hf.1]) (by simp [hf.2 (n+1) (by omega)]), step_signed n f hf]

theorem stir_bound (n i : Nat) (h : n < i) : stir n i = 0 := by
  induction n generalizing i with
  | zero => cases i with
    | zero => omega
    | succ i => rfl
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i => rw [stir, ih i (by omega), ih (i+1) (by omega)]; simp

theorem stir_row (r : Nat) (hr : 0 < r) : finiteRow r (stir r) := by
  refine ⟨?_, stir_bound r⟩
  cases r with
  | zero => omega
  | succ r => rfl

theorem block_ones (a : Nat → Int) (ha : seqLaw a) (t : Nat) :
    block a (2^t - 1) = spectral (t+1) (stir (t+1)) := by
  induction t with
  | zero =>
    funext m
    simp [block, ha.1, spectral, series, sumN, signedF, fact, stir, Int.one_pow]
  | succ t ih =>
    have hz : 2^(t+1)-1 = 2*(2^t-1)+1 := by
      have : 0 < (2 : Nat)^t := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]
      omega
    have hs : advance (stir (t+1)) = stir (t+1+1) := by
      funext i
      cases i with
      | zero => simp [advance, stir]
      | succ i => simp [advance, stir]
    funext m
    rw [hz, block_odd a ha, ih, lift_spectral _ _ (stir_row _ (by omega)), hs]

theorem weighted_row (r : Nat) (hr : 0 < r) : finiteRow r (weighted r) := by
  refine ⟨by simp [weighted], ?_⟩
  intro i hi
  simp [weighted, (stir_row r hr).2 i hi]

theorem evolved_row (r p : Nat) (hr : 0 < r) :
    finiteRow (r+p) (evolve p (weighted r)) := by
  induction p with
  | zero => exact weighted_row r hr
  | succ p ih => exact advance_row _ _ ih

theorem missing_digit (a : Nat → Int) (ha : seqLaw a) (r p : Nat) (hr : 0 < r) :
    block a (2^(r+p) - 2^p - 1) = spectral (r+p) (evolve p (weighted r)) := by
  induction p with
  | zero =>
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    have hz : 2^(t+1) - 1 - 1 = 2*(2^t-1) := by
      have : 0 < (2 : Nat)^t := Nat.pow_pos (by decide)
      rw [Nat.pow_succ]
      omega
    funext m
    rw [Nat.add_zero, Nat.pow_zero, hz, block_even, block_ones a ha]
    unfold spectral
    rw [shift_series]
    simp only [evolve, weighted]
    apply congrArg (fun c => series (t+1) c m)
    funext i
    grind
  | succ p ih =>
    funext m
    rw [append_one r p hr, block_odd a ha, ih, lift_spectral _ _ (evolved_row r p hr)]
    rfl

theorem binary_spectral (a : Nat → Int) (ha : seqLaw a) (n m p : Nat) (hpn : p < n-1) :
    a (2^m * (2^n - 2^p - 1)) = spectral n (evolve p (weighted (n-p))) m := by
  have hw := congrFun (missing_digit a ha (n-p) p (by omega)) m
  rw [show n-p+p = n by omega] at hw
  exact hw

-- Split the coefficient i-j into i-p+1 and p-j-1 to obtain the stated formula.
theorem weighted_split (p r i k : Nat) (hr : 0 < r) :
    sumN k (fun j => weighted r (i-j) * dif p j i) =
      ((i : Int) - p + 1) * sumN k (fun j => stir r (i-j) * dif p j i) +
      sumN k (fun j => ((p : Int) - j - 1) * stir r (i-j) * dif p j i) := by
  induction k with
  | zero => simp [sumN]
  | succ k ih =>
    rw [sumN, ih, sumN.eq_2 _ k, sumN.eq_2 _ k, weighted]
    by_cases h : k ≤ i
    · rw [Int.ofNat_sub h]
      grind
    · have hz : stir r (i-k) = 0 := by
        rw [show i-k = 0 by omega]
        cases r with
        | zero => omega
        | succ r => rfl
      simp [hz]

theorem weighted_correction (p r i : Nat) (hp : 0 < p) (hr : 0 < r) :
    evolve p (weighted r) i =
      ((i : Int) - p + 1) * stir (r+p) i - stir r (i-p) +
      sumN (p-1) (fun j => ((p : Int) - j - 1) * stir r (i-j) * dif p j i) := by
  have hz : stir r 0 = 0 := by
    cases r with
    | zero => omega
    | succ r => rfl
  have hd : stir (r+p) i = spread p (stir r) i := by
    rw [← evolve_stir p r hr, evolve_spread _ _ hz]
  rw [evolve_spread _ _ (by simp [weighted]), hd]
  unfold spread
  rw [weighted_split p r i _ hr]
  cases p with
  | zero => omega
  | succ p =>
    let g := fun j : Nat => (((p+1 : Nat) : Int) - j - 1) * stir r (i-j) * dif (p+1) j i
    rw [sumN.eq_2 g (p+1), sumN.eq_2 g p]
    dsimp [g]
    rw [dif_diag]
    grind

theorem spectral_closed (n m p : Nat) (hp : 0 < p) (hpn : p < n-1) :
    spectral n (evolve p (weighted (n-p))) m = conjectured n m p := by
  have hr : 0 < n-p := by omega
  unfold spectral conjectured
  apply congrArg (fun c => series n c m)
  funext i
  rw [weighted_correction p (n-p) i hp hr, show n-p+p = n by omega]
  simp only [dif_weighted p _ i (n-p) hr]

theorem missing_digit_formula (a : Nat → Int) (ha : seqLaw a)
    (n m p : Nat) (_hn : 2 < n) (hp : 0 < p) (hpn : p < n-1) :
    a (2^m * (2^n - 2^p - 1)) = conjectured n m p := by
  exact (binary_spectral a ha n m p hpn).trans (spectral_closed n m p hp hpn)

theorem mo434911 (q : Nat → Nat) (a : Nat → Int) (h : sourceLaw q a)
    (n m p : Nat) (hn : 2 < n) (hp : 0 < p) (hpn : p < n-1) :
    a (2^m * (2^n - 2^p - 1)) = conjectured n m p :=
  missing_digit_formula a (source_seq q a h) n m p hn hp hpn

def trailing (t : Nat) : Nat :=
  if t = 0 then 0 else if t % 2 = 0 then trailing (t/2) + 1 else 0
termination_by t
decreasing_by omega

theorem trailing_odd (z : Nat) : trailing (2*z+1) = 0 := by
  rw [trailing, ite_eq_right (by omega), ite_eq_right (by omega)]

theorem trailing_even (t : Nat) (h : 0 < t) : trailing (2*t) = trailing t + 1 := by
  rw [trailing, ite_eq_right (by omega), ite_eq_left (by omega), show 2*t/2 = t by omega]

theorem source_exists : ∃ a : Nat → Int, sourceLaw trailing a := by
  obtain ⟨a, ha⟩ := seqLaw_exists
  refine ⟨a, trailing_odd, trailing_even, ha.1, ha.2.1, ?_⟩
  intro t ht
  obtain ⟨m,z,rfl⟩ := seqLaw_factor t ht
  have hq (d : Nat) : trailing (2^d * (2*z+1)) = d := by
    induction d with
    | zero => simpa using trailing_odd z
    | succ d ih =>
      rw [Nat.pow_succ, Nat.mul_comm (2^d), Nat.mul_assoc,
        trailing_even _ (Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)), ih]
  have hs : 2^m * (2*z+1) - 2^m = 2^(m+1) * z := by
    rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
  have hd : 2 * (2^m * (2*z+1)) = 2^(m+1) * (2*z+1) := by
    rw [Nat.pow_succ, Nat.mul_comm (2^m) 2, Nat.mul_assoc]
  have hb : 2 * (2^m * (2*z+1)) = 2^m * (4*z+1) + 2^m := by
    clear hq hs hd ht ha
    grind
  have he : 2 * (2^m * (2*z+1)) - 2^m = 2^m * (4*z+1) := by
    rw [hb, Nat.add_sub_cancel]
  rw [hq, hs, he, hd, ha.2.2]

theorem mo434911_compact (q : Nat → Nat) (a : Nat → Int) (h : sourceLaw q a)
    (n m p : Nat) (hpn : p < n-1) :
    a (2^m * (2^n - 2^p - 1)) = spectral n (evolve p (weighted (n-p))) m :=
  binary_spectral a (source_seq q a h) n m p hpn

theorem source_unique (q q' : Nat → Nat) (a b : Nat → Int)
    (ha : sourceLaw q a) (hb : sourceLaw q' b) : a = b :=
  seqLaw_unique a b (source_seq q a ha) (source_seq q' b hb)

#print axioms mo434911
#print axioms mo434911_compact
#print axioms source_exists
#print axioms source_unique

end MissingDigit
