import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.Terminal
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.EulerLimit

open Finset Real
namespace IwaniecShift

theorem terminal_nonneg (n : ℕ) (b : Bool) (y : ℝ) (z : ℕ) : 0 ≤ terminalMass n b y z := by
  induction n generalizing b y z with
  | zero => cases b <;> rfl
  | succ n ih =>
    have hd {p : ℕ} (hp : p ∈ inertPrimes z) : 0 ≤ (p:ℝ)-1 := by
      exact sub_nonneg.mpr (by exact_mod_cast (mem_filter.mp hp).2.1.one_le)
    cases b with
    | false => exact sum_nonneg fun p hp => div_nonneg (ih true _ _) (hd hp)
    | true =>
      apply sum_nonneg
      intro p hp
      apply div_nonneg _ (hd hp)
      split_ifs
      · apply ih
      · exact (sieveEuler_pos _).le

/-- The first upper terminal row telescopes exactly at the integer square-root cutoff. -/
theorem first_upper_terminal (y : ℝ) (z : ℕ) :
    terminalMass 1 true y z = sieveEuler (min z ⌈Real.sqrt y⌉₊) - sieveEuler z := by
  let w := ⌈Real.sqrt y⌉₊
  have test (p : ℕ) : (p:ℝ)^2 < y ↔ p < w := by
    rw [show p < w ↔ (p:ℝ) < Real.sqrt y from Nat.lt_ceil]
    exact (Real.lt_sqrt (by positivity)).symm
  induction z with
  | zero => simp [terminalMass,inertPrimes]
  | succ p ih =>
    by_cases h : p.Prime ∧ p % 4 = 3
    · have hs : inertPrimes (p+1) = insert p (inertPrimes p) := by
        simp [inertPrimes,range_add_one,filter_insert,h]
      have hE : sieveEuler (p+1) = (1-1/((p:ℝ)-1))*sieveEuler p := by
        simp [sieveEuler,inertPrimes,range_add_one,filter_insert,h]
      rw [terminalMass,hs,sum_insert (by simp [inertPrimes])]
      change _ + terminalMass 1 true y p = _
      rw [ih,hE]
      by_cases hp : p < w
      · have h1 : p+1 ≤ w := hp
        rw [ite_eq_left ((test p).mpr hp),min_eq_left h1,min_eq_left hp.le]
        simp [terminalMass,hE]
      · have h1 := le_of_not_gt hp
        rw [ite_eq_right (fun H => hp ((test p).mp H)),min_eq_right h1,
          min_eq_right (h1.trans (Nat.le_succ p))]
        ring
    · have hs : inertPrimes (p+1) = inertPrimes p := by
        simp [inertPrimes,range_add_one,filter_insert,h]
      have hE : sieveEuler (p+1) = sieveEuler p := by simp [sieveEuler,hs]
      have H : sieveEuler (min (p+1) w) = sieveEuler (min p w) := by
        by_cases hp : p < w
        · rw [min_eq_left (show p+1 ≤ w from hp),min_eq_left hp.le,hE]
        · rw [min_eq_right (le_of_not_gt hp),min_eq_right ((le_of_not_gt hp).trans (Nat.le_succ p))]
      change terminalMass 1 true y (p+1) = sieveEuler (min (p+1) w) - _
      simpa only [terminalMass,hs,H,hE] using ih

end IwaniecShift
