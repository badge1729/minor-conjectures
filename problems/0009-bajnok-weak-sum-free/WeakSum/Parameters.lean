module

public import WeakSum.Basic
public import Mathlib.Data.Nat.Find

/-! Numerical parameters for the two maxima. -/

@[expose] public section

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

end WeakSum
