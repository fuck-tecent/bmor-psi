import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith

/- A shorter bound for the prime introduction argument of T. Haver and P. Graham.
See https://doi.org/10.5281/zenodo.23129632 and https://doi.org/10.5281/zenodo.24382514 .
Sieve both intervals modulo six. Only prime inputs below 256 need a finite check. -/
namespace EKG.PatternCount
open Finset

lemma interval_six (a b : ℕ) (ha : 3 ≤ a) (hb : a ≤ b) :
    Nat.primeCounting b ≤ Nat.primeCounting a + 2 * ((b-a) / 6 + 1) := by
  let C := (Ico (a+1) (a+1+(b-a))).filter (fun k => Nat.Coprime 6 k)
  have hc : C.card ≤ 2 * ((b-a) / 6 + 1) := by
    simpa only [show Nat.totient 6 = 2 by decide] using
      Nat.Ico_filter_coprime_le (a := 6) (a+1) (b-a) (by decide)
  unfold Nat.primeCounting Nat.primeCounting'
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  refine le_trans (card_le_card ?_) ((card_union_le _ C).trans (Nat.add_le_add_left hc _))
  intro p h
  obtain ⟨hp, hprime⟩ := mem_filter.mp h
  rw [mem_range] at hp
  by_cases e : p ≤ a
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hprime⟩)
  · apply mem_union_right
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
    refine (hprime.coprime_iff_not_dvd.mpr ?_).symm
    intro hd
    obtain h | h := hprime.dvd_mul.mp (show p ∣ 2 * 3 from hd)
    · have := Nat.le_of_dvd (by decide) h
      omega
    · have := Nat.le_of_dvd (by decide) h
      omega

lemma large (p : ℕ) (hp : 256 ≤ p) :
    Nat.primeCounting (Nat.sqrt (2*p)) +
      (Nat.primeCounting (p-1) - Nat.primeCounting (2*p/3)) <
    (p-1)/2 - p/3 + 1 := by
  have sm : 11 * Nat.sqrt (2*p) ≤ p := by
    by_contra! h
    have hsq := Nat.mul_self_lt_mul_self h
    have hlarge : 256 * p ≤ p*p := Nat.mul_le_mul_right p hp
    have := Nat.sqrt_le (2*p)
    nlinarith
  have hs : 3 ≤ Nat.sqrt (2*p) := Nat.le_sqrt.mpr (by omega)
  have h₁ := interval_six 3 _ (by decide) hs
  have h₂ := interval_six (2*p/3) (p-1) (by omega) (by omega)
  have h₃ : Nat.primeCounting 3 = 2 := by decide
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private theorem short : ∀ p : Fin 256, 43 < p.val → p.val.Prime →
    Nat.primeCounting (Nat.sqrt (2*p.val)) +
      (Nat.primeCounting (p.val-1) - Nat.primeCounting (2*p.val/3)) <
    (p.val-1)/2 - p.val/3 + 1 := by
  decide +kernel

theorem finite_inequality {p : ℕ} (hp : p.Prime) (hlo : 43 < p) :
    Nat.primeCounting (Nat.sqrt (2*p)) +
      (Nat.primeCounting (p-1) - Nat.primeCounting (2*p/3)) <
    (p-1)/2 - p/3 + 1 := by
  by_cases h : p < 256
  · exact short ⟨p,h⟩ hlo hp
  · exact large p (by omega)

end EKG.PatternCount
