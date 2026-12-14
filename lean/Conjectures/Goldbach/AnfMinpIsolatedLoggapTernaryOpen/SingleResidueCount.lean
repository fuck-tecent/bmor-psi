import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Ring

namespace Goldbach.IsolatedLoggap

open Finset


theorem affine_dvd_iff_modEq {d : ℕ} {r s : ℤ} (hd : 0 < d)
    (hcop : Int.gcd r d = 1) :
    ∃ a : ℕ, a < d ∧ ∀ q : ℕ, ((d : ℤ) ∣ (q : ℤ) * r + s) ↔ Nat.ModEq d q a := by
  have hdZ : 0 < (d : ℤ) := by exact_mod_cast hd
  have hbez : r * Int.gcdA r d + (d : ℤ) * Int.gcdB r d = 1 := by
    simpa only [hcop, Nat.cast_one] using (Int.gcd_eq_gcd_ab r d).symm
  let b := -s * Int.gcdA r d
  let a := (b % (d : ℤ)).toNat
  have ha : (a : ℤ) = b % (d : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hdZ.ne')
  have hab : (a : ℤ) ≡ b [ZMOD d] := by
    rw [ha]
    exact Int.mod_modEq _ _
  have hb : (d : ℤ) ∣ b * r + s := by
    refine ⟨s * Int.gcdB r d, ?_⟩
    calc
      b * r + s = s * (1 - r * Int.gcdA r d) := by
        dsimp [b]
        ring
      _ = (d : ℤ) * (s * Int.gcdB r d) := by
        rw [← hbez]
        ring
  have hadvd := ((hab.mul_right r).add_right s).dvd_iff.mpr hb
  refine ⟨a, ?_, ?_⟩
  · exact_mod_cast (show (a : ℤ) < (d : ℤ) by rw [ha]; exact Int.emod_lt_of_pos _ hdZ)
  · intro q
    constructor
    · intro hq
      have hmul := (hq.modEq_zero_int.trans hadvd.zero_modEq_int).add_right_cancel' s
      have hqEq := hmul.cancel_right_div_gcd hdZ
      rw [Int.gcd_comm, hcop, Nat.cast_one, Int.ediv_one] at hqEq
      exact Int.natCast_modEq_iff.mp hqEq
    · intro hq
      have hqZ := Int.natCast_modEq_iff.mpr hq
      exact ((hqZ.mul_right r).add_right s).dvd_iff.mpr hadvd


theorem card_filter_modEq_le {Q : Finset ℕ} {d a Y : ℕ}
    (hQ : ∀ q ∈ Q, q ≤ Y) :
    (Q.filter (fun q => Nat.ModEq d q a)).card ≤ Y / d + 1 := by
  rw [← Finset.card_range (Y / d + 1)]
  apply Finset.card_le_card_of_injOn (fun q : ℕ => q / d)
  · intro q hq
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (hQ q (Finset.mem_filter.mp hq).1)))
  · intro q hq q' hq' hquot
    change q / d = q' / d at hquot
    have hmod : q % d = q' % d :=
      (Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hq').2.symm
    calc
      q = q % d + d * (q / d) := (Nat.mod_add_div q d).symm
      _ = q' % d + d * (q' / d) := by rw [hmod, hquot]
      _ = q' := Nat.mod_add_div q' d


theorem card_filter_affine_dvd_le {Q : Finset ℕ} {d Y : ℕ} {r s : ℤ}
    (hQ : ∀ q ∈ Q, q ≤ Y) (hd : 0 < d) (hcop : Int.gcd r d = 1) :
    (Q.filter (fun q : ℕ => (d : ℤ) ∣ (q : ℤ) * r + s)).card ≤ Y / d + 1 := by
  obtain ⟨a, _, ha⟩ := affine_dvd_iff_modEq (s := s) hd hcop
  simpa only [ha] using (card_filter_modEq_le (d := d) (a := a) hQ)


theorem card_filter_affine_dvd_le_large {Q : Finset ℕ} {d Y D : ℕ} {r s : ℤ}
    (hQ : ∀ q ∈ Q, q ≤ Y) (hY : Y ≤ D ^ 2) (hd : D < d) (hcop : Int.gcd r d = 1) :
    (Q.filter (fun q : ℕ => (d : ℤ) ∣ (q : ℤ) * r + s)).card ≤ D + 1 := by
  apply (card_filter_affine_dvd_le hQ (Nat.zero_lt_of_lt hd) hcop).trans
  apply Nat.add_le_add_right
  apply Nat.div_le_of_le_mul
  exact hY.trans (by simpa only [pow_two] using Nat.mul_le_mul_right D hd.le)


theorem card_filter_prime_nonreduced_modEq_le_one {Q : Finset ℕ} {d a : ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) (ha : ¬ Nat.Coprime a d) :
    (Q.filter (fun q => Nat.ModEq d q a)).card ≤ 1 := by
  rw [Nat.coprime_iff_gcd_eq_one] at ha
  rw [← Finset.card_singleton (Nat.gcd a d)]
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hqQ, hqEq⟩ := Finset.mem_filter.mp hq
  have hdiv := (hqEq.dvd_iff (Nat.gcd_dvd_right a d)).mpr (Nat.gcd_dvd_left a d)
  exact Finset.mem_singleton.mpr (((Nat.dvd_prime (hQ q hqQ)).mp hdiv).resolve_left ha).symm

end Goldbach.IsolatedLoggap
