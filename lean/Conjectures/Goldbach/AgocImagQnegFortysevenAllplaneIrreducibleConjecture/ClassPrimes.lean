import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Size
import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.PrimeClasses

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgocImagZnegFortyoneAllplaneIrreducibleConjecture.PrimeClasses.
In the class-prime estimate we use the five distinct ideal classes above.
-/

open Finset Filter Topology
noncomputable section
namespace Disc47

open NumberField
open scoped Classical nonZeroDivisors

open Real SumEstimate

abbrev Cl := ClassGroup O
def oneClass (C : Cl) (x : ℝ) :=
  (ball x).filter (fun J => Prime J ∧ cl J = C)

def classPrimes (C : Cl) (L : ℝ) :=
  (primes L).filter (fun J => cl J = C)

theorem mem_classPrimes {C : Cl} {I : Idl} {L : ℝ} :
    I ∈ classPrimes C L ↔ Prime I ∧ ell I ≤ L ∧ cl I = C := by
  rw [classPrimes,mem_filter,mem_primes,and_assoc]

theorem oneClass_nested (C : Cl) : Nested (oneClass C) mass := by
  intro x y hx hxy
  ext J
  simp only [oneClass,mem_filter,mem_ball hx.le,mem_ball (hx.le.trans hxy)]
  exact ⟨fun h => ⟨⟨h.1.1.1,h.2⟩,h.1.2⟩,
    fun h => ⟨⟨⟨h.1.1,h.1.2.trans hxy⟩,h.2⟩,h.1.2⟩⟩

theorem class_nested (C : Cl) : Nested (classPrimes C) ell := by
  intro x y hx hxy
  ext J
  rw [mem_filter,mem_classPrimes,mem_classPrimes]
  exact ⟨fun h => ⟨h.1.1,h.2,h.1.2.2⟩,fun h => ⟨⟨h.1,h.2.1.trans hxy,h.2.2⟩,h.2.1⟩⟩

theorem oneClass_eq (C : Cl) (L : ℝ) : oneClass C (exp L) = classPrimes C L := by
  ext J
  rw [oneClass,mem_filter,mem_ball (exp_pos _).le,mem_classPrimes]
  exact ⟨fun h => ⟨h.2.1,(ell_le h.1.1).mpr h.1.2,h.2.2⟩,
    fun h => ⟨⟨h.1.ne_zero,(ell_le h.1.ne_zero).mp h.2.1⟩,h.1,h.2.2⟩⟩

def density : ℝ := (classNumber K:ℝ)⁻¹

theorem class_theta (C : Cl) :
    Tendsto (fun x => total (oneClass C) ell x / x) atTop (𝓝 density) := by
  apply (AllIdealPrimes.theta_limit C).congr
  intro x
  rw [AllIdealPrimes.theta,AllIdealPrimes.pr,filter_filter]
  rfl

theorem class_weighted (C : Cl) :
    Tendsto (fun L => total (classPrimes C) (fun p => ell p * invN p) L / L)
      atTop (𝓝 density) := by
  apply ((oneClass_nested C).log_limit (class_theta C)).congr
  intro L
  rw [recip,oneClass_eq,total]
  simp only [invN,div_eq_mul_inv]

end Disc47
end

open Finset Filter Topology
noncomputable section
namespace Disc47

open NumberField
open scoped Classical nonZeroDivisors

open Real SumEstimate

theorem class_interval (C : Cl) {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    recip (classPrimes C) ell (fun p => ell p * invN p) y -
        recip (classPrimes C) ell (fun p => ell p * invN p) x =
      ∑ p ∈ band x y with cl p = C, invN p := by
  have he (r : ℝ) : recip (classPrimes C) ell (fun p => ell p * invN p) r =
      ∑ p ∈ classPrimes C r, invN p :=
    sum_congr rfl fun p hp =>
      mul_div_cancel_left₀ _ (ell_pos (mem_classPrimes.mp hp).1).ne'
  rw [he,he,sub_eq_iff_eq_add',← class_nested C hx hxy]
  have hh : (band x y).filter (fun p => cl p = C) =
      (classPrimes C y).filter (fun p => ¬ell p ≤ x) := by
    ext p
    rw [mem_filter,mem_band,mem_filter,mem_classPrimes,not_le]
    tauto
  rw [hh,sum_filter_add_sum_filter_not]

theorem class_band (C : Cl) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun L => ∑ p ∈ band (a*L) (b*L) with cl p = C, invN p)
      atTop (𝓝 (density * log (b/a))) := by
  apply ((class_nested C).local_limit (class_weighted C) ha hab).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with L hl
  exact class_interval C (mul_pos ha hl) (mul_le_mul_of_nonneg_right hab hl.le)

theorem density_eq : density = 1 / 5 := by
  rw [density,class_five]
  norm_num

end Disc47
end
