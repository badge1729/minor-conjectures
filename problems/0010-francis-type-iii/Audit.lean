module
public import Proof

public section

#check FrancisTypeIII
#check WeakSum.francis_typeIII
#check WeakSum.classification
#check WeakSum.weak_vs_ordinary
#check WeakSum.extremal_cosets

#print axioms FrancisTypeIII
#print axioms WeakSum.francis_typeIII
#print axioms WeakSum.Weak.packing
#print axioms WeakSum.Weak.nonStrong_bound
#print axioms WeakSum.Strong.prime_exponent
#print axioms WeakSum.Strong.character_arc
#print axioms WeakSum.Strong.typeIII_bound
#print axioms WeakSum.typeIII_maxima
#print axioms WeakSum.classification
#print axioms WeakSum.weak_vs_ordinary
#print axioms WeakSum.rank_two_gap
#print axioms WeakSum.extremal_cosets

/- Independent applications of the exported classification. -/
namespace WeakSum

/-- The exact failure locus of Bajnok's Conjecture 12 in Francis (2019). -/
theorem bajnok_failure_iff {r s : ℕ} [NeZero r] [NeZero s] {u v : ℕ}
    (hu : Maximum (Strong (G := ZMod r × ZMod s)) u)
    (hv : Maximum (Weak (G := ZMod r × ZMod s)) v) :
    (¬ ((TypeI (r*s) → v = u) ∧ (¬ TypeI (r*s) → v = u+1))) ↔
    TypeII (r*s) ∧ 3 < Nat.gcd r s := by
  obtain ⟨h, hi⟩ := rank_two_gap hu hv
  have he : (∀ p : ℕ, p.Prime → p ∣ r*s → p % 3 ≠ 2) ↔ ¬ TypeI (r*s) := by
    constructor
    · rintro h' ⟨p, hp, hd, hm⟩
      exact h' p hp hd hm
    · exact fun h' p hp hd hm => h' ⟨p,hp,hd,hm⟩
  rw [he] at hi
  constructor
  · intro hn
    have hni : ¬TypeI (r*s) := by
      intro ht
      apply hn
      exact ⟨fun _ => h.resolve_right (fun hv' => (hi.mp hv').1 ht),
        fun hnt => (hnt ht).elim⟩
    have hbad : ¬ (3 ∣ r*s → Nat.gcd r s ≤ 3) := by
      intro hall
      exact hn ⟨fun ht => (hni ht).elim, fun _ => hi.mpr ⟨hni, hall⟩⟩
    push Not at hbad
    exact ⟨⟨hni, hbad.1⟩, hbad.2⟩
  · rintro ⟨⟨hni,h3⟩,hg⟩ hpred
    exact hg.not_ge ((hi.mp (hpred.2 hni)).2 h3)

/-- The example singled out on page 11 of Francis (2019). -/
theorem seven_by_twenty_one :
    Maximum (Strong (G := ZMod 7 × ZMod 21)) 49 ∧
    Maximum (Weak (G := ZMod 7 × ZMod 21)) 49 := by
  have hc : Fintype.card (ZMod 7 × ZMod 21) = 147 := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card]
  have ht : TypeII (Fintype.card (ZMod 7 × ZMod 21)) := by
    rw [hc]
    refine ⟨?_, by decide⟩
    rintro ⟨p,hp,hd,hm⟩
    change p ∣ 3 * (7 * 7) at hd
    have h7 : Nat.Prime 7 := by decide
    rcases hp.dvd_mul.mp hd with h3 | h77
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
      omega
    · have := (Nat.prime_dvd_prime_iff_eq hp h7).mp ((hp.dvd_mul.mp h77).elim id id)
      omega
  have hu := typeII_strong _ ht
  rw [hc] at hu
  obtain ⟨_, hv⟩ := classification (ZMod 7 × ZMod 21)
  obtain ⟨h, hi⟩ := rank_two_gap hu hv
  have he := h.resolve_right (fun h' =>
    (show ¬Nat.gcd 7 21 ≤ 3 by decide) ((hi.mp h').2 (by decide)))
  rw [he] at hv
  exact ⟨hu,hv⟩

end WeakSum

#print axioms WeakSum.bajnok_failure_iff
#print axioms WeakSum.seven_by_twenty_one
