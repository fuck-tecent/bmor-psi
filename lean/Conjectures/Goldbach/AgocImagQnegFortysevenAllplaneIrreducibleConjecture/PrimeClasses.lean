import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Distribution
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.ClassPrimes
import Mathlib

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.PrimeClasses.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
noncomputable section
namespace Disc47

open NumberField
open scoped Classical nonZeroDivisors

open Real SumEstimate

theorem density_pos : 0 < density := by
  unfold density
  exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (classNumber_ne_zero K)))

theorem density_le : density ≤ 1/4 := by
  rw [density,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by rw [class_five];norm_num)

theorem total_density : (∑ _C : Cl, density) = 1 := by
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (classNumber_ne_zero K))

theorem total_by_class (s : Finset Idl) (f : Idl → ℝ) :
    (∑ C : Cl, ∑ p ∈ s with cl p = C, f p) = ∑ p ∈ s, f p :=
  Mine41.sum_fibers_eq s univ cl f (fun _ _ => mem_univ _)

theorem prime_weighted :
    Tendsto (fun L => (∑ p ∈ primes L, ell p * invN p) / L) atTop (𝓝 1) := by
  have h := tendsto_finsetSum univ (fun C _ => class_weighted C)
  rw [total_density] at h
  apply h.congr
  intro L
  simp only [total,classPrimes,← sum_div,total_by_class]

theorem prime_band {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => ∑ p ∈ band (a*L) (b*L), invN p) atTop (𝓝 (log (b/a))) := by
  have h := tendsto_finsetSum univ (fun C _ => class_band C ha hab)
  rw [← sum_mul,total_density,one_mul] at h
  exact h.congr fun L => total_by_class _ _

end Disc47
end
