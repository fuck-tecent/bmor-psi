import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.DualBuchstab
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.UpperMean

open Finset Filter
namespace IwaniecShift

private theorem euler_succ {p : ℕ} (h : p.Prime ∧ p % 4 = 3) :
    sieveEuler (p+1) = (1-1/((p:ℝ)-1))*sieveEuler p := by
  simp [sieveEuler,inertPrimes,range_add_one,filter_insert,h]

private theorem euler_skip {p : ℕ} (h : ¬(p.Prime ∧ p % 4 = 3)) :
    sieveEuler (p+1) = sieveEuler p := by
  simp [sieveEuler,inertPrimes,range_add_one,filter_insert,h]

theorem lower_defect (y : ℝ) (z : ℕ) :
    sieveEuler z - lowerReal y z =
      ∑ p ∈ inertPrimes z, (upperMain (y/p) p - sieveEuler p) / ((p:ℝ)-1) := by
  induction z with
  | zero => simp [sieveEuler,lowerReal,modulus,inertPrimes,Rosser.betaSieveLower]
  | succ p ih =>
    by_cases h : p.Prime ∧ p % 4 = 3
    · rw [lower_real_step y h.1 h.2,euler_succ h]
      have H : inertPrimes (p+1) = insert p (inertPrimes p) := by
        simp [inertPrimes,range_add_one,filter_insert,h]
      rw [H,sum_insert (by simp [inertPrimes]),← ih]
      ring
    · simpa only [lowerReal,modulus_step_skip h,euler_skip h,
        show inertPrimes (p+1) = inertPrimes p by simp [inertPrimes,range_add_one,filter_insert,h]] using ih

theorem upper_defect (y : ℝ) (z : ℕ) :
    upperMain y z - sieveEuler z = ∑ p ∈ inertPrimes z,
      (if (p:ℝ)^2 < y then sieveEuler p - lowerReal (y/p) p else sieveEuler p) /
        ((p:ℝ)-1) := by
  induction z with
  | zero => simp [sieveEuler,upperMain,modulus,inertPrimes,Rosser.betaSieveUpper]
  | succ p ih =>
    by_cases h : p.Prime ∧ p % 4 = 3
    · rw [upper_buchstab_step h.1 h.2,euler_succ h]
      have H : inertPrimes (p+1) = insert p (inertPrimes p) := by
        simp [inertPrimes,range_add_one,filter_insert,h]
      rw [H,sum_insert (by simp [inertPrimes]),← ih]
      split_ifs <;> ring
    · simpa only [upperMain,modulus_step_skip h,euler_skip h,
        show inertPrimes (p+1) = inertPrimes p by simp [inertPrimes,range_add_one,filter_insert,h]] using ih

/-- Terminal Euler mass up to a fixed depth, starting from the lower or upper recursion. -/
noncomputable def terminalMass : ℕ → Bool → ℝ → ℕ → ℝ
  | 0, _, _, _ => 0
  | n+1, false, y, z => ∑ p ∈ inertPrimes z, terminalMass n true (y/p) p / ((p:ℝ)-1)
  | n+1, true, y, z => ∑ p ∈ inertPrimes z,
      (if (p:ℝ)^2 < y then terminalMass n false (y/p) p else sieveEuler p) / ((p:ℝ)-1)

theorem terminal_exact (n z : ℕ) (hz : z ≤ n) (y : ℝ) :
    terminalMass n false y z = sieveEuler z - lowerReal y z ∧
    terminalMass n true y z = upperMain y z - sieveEuler z := by
  induction n generalizing z y with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hz
    simp [terminalMass,sieveEuler,upperMain,lowerReal,modulus,inertPrimes,Rosser.betaSieveLower,Rosser.betaSieveUpper]
  | succ n ih =>
    rw [lower_defect,upper_defect,terminalMass,terminalMass]
    have H (p : ℕ) (hp : p ∈ inertPrimes z) := ih p
      (by have := mem_range.mp (mem_filter.mp hp).1; omega) (y/p)
    exact ⟨sum_congr rfl (fun p hp => by rw [(H p hp).2]),
      sum_congr rfl (fun p hp => by rw [(H p hp).1])⟩

/-- The diagonal bound is equivalent to an upper estimate for positive terminal masses. -/
theorem diagonal_iff_terminal (D : ℕ) (hD : 1 < D) (a : ℝ) :
    -a ≤ lowerMain D D ↔ terminalMass D false D D ≤ sieveEuler D + a := by
  rw [lower_eq_lowerReal hD le_rfl,(terminal_exact D D le_rfl D).1]
  constructor <;> intro h <;> linarith

end IwaniecShift
