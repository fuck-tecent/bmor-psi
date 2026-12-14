import Conjectures.EmberEdisonNumberTheory.OaiCubicGramEisensteinCoordinates.Coordinates

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI

 







noncomputable section

open scoped BigOperators

namespace CubicFirstMoment

 
theorem cStar_pos : 0 < cStar := by
  unfold cStar
  positivity

 
theorem firstMomentScale_pos {X : ℝ} (hX : 1 < X) : 0 < firstMomentScale X := by
  unfold firstMomentScale
  exact div_pos (Real.rpow_pos_of_pos (by linarith) _) (Real.log_pos hX)

@[simp] theorem theta_zero (a : Eisenstein) : theta 0 a = 1 := by
  simp [theta]

@[simp] theorem theta_one (ℓ : ℤ) : theta ℓ (1 : Eisenstein) = 1 := by
  simp [theta]

@[simp] theorem theta_mul (ℓ : ℤ) (a b : Eisenstein) :
    theta ℓ (a * b) = theta ℓ a * theta ℓ b := by
  simp only [theta, Subalgebra.coe_mul, norm_mul, Complex.ofReal_mul]
  rw [mul_div_mul_comm, mul_zpow]

@[simp] theorem norm_theta {a : Eisenstein} (ha : a ≠ 0) (ℓ : ℤ) :
    ‖theta ℓ a‖ = 1 := by
  have ha' : (a : ℂ) ≠ 0 := fun h => ha (Subtype.ext h)
  simp [theta, norm_zpow, ha']

@[simp] theorem norm_theta_mul {a : Eisenstein} (ha : a ≠ 0) (ℓ : ℤ) (z : ℂ) :
    ‖theta ℓ a * z‖ = ‖z‖ := by
  rw [norm_mul, norm_theta ha, one_mul]

@[simp] theorem theta_add (ℓ m : ℤ) {a : Eisenstein} (ha : a ≠ 0) :
    theta (ℓ + m) a = theta ℓ a * theta m a := by
  have ha' : (a : ℂ) ≠ 0 := fun h => ha (Subtype.ext h)
  exact zpow_add₀ (div_ne_zero ha' (by exact_mod_cast norm_ne_zero_iff.mpr ha')) _ _

@[simp] theorem primeCutoffSum_add (f g : Eisenstein → ℂ) (X : ℝ) :
    primeCutoffSum (fun p => f p + g p) X =
      primeCutoffSum f X + primeCutoffSum g X := by
  simp only [primeCutoffSum_eq_sum, Finset.sum_add_distrib]

@[simp] theorem primeCutoffSum_sub (f g : Eisenstein → ℂ) (X : ℝ) :
    primeCutoffSum (fun p => f p - g p) X =
      primeCutoffSum f X - primeCutoffSum g X := by
  simp only [primeCutoffSum_eq_sum, Finset.sum_sub_distrib]

@[simp] theorem primeCutoffSum_const_mul (z : ℂ) (f : Eisenstein → ℂ) (X : ℝ) :
    primeCutoffSum (fun p => z * f p) X = z * primeCutoffSum f X := by
  simp only [primeCutoffSum_eq_sum, Finset.mul_sum]

 
def angularPrimeModel (ℓ : ℤ) (p : Eisenstein) : ℂ :=
  theta ℓ p * (cStar * norm p ^ (-1 / 6 : ℝ) : ℝ)

 
def angularPrimeMoment (ℓ : ℤ) (X : ℝ) : ℂ :=
  primeCutoffSum (fun p => theta ℓ p * gaussAtPrime p) X

 
def angularPrimeDifference (ℓ : ℤ) (X : ℝ) : ℂ :=
  primeCutoffSum (fun p => theta ℓ p *
    (gaussAtPrime p - (cStar * norm p ^ (-1 / 6 : ℝ) : ℝ))) X

theorem angularPrimeDifference_eq_sub (ℓ : ℤ) (X : ℝ) :
    angularPrimeDifference ℓ X =
      angularPrimeMoment ℓ X - primeCutoffSum (angularPrimeModel ℓ) X := by
  simp only [angularPrimeDifference, angularPrimeMoment, mul_sub, primeCutoffSum_sub]
  rfl

 

theorem angularCancellation_of_comparison
    (hcomparison : AngularComparisonStatement)
    (hmodel : ∀ ℓ : ℤ, ℓ ≠ 0 → Asymptotics.IsLittleO Filter.atTop
      (primeCutoffSum (angularPrimeModel ℓ)) firstMomentScale) :
    AngularCancellationStatement := by
  intro ℓ hℓ
  have h := (hcomparison ℓ).add (hmodel ℓ hℓ)
  have heq : (fun X => angularPrimeDifference ℓ X +
      primeCutoffSum (angularPrimeModel ℓ) X) = angularPrimeMoment ℓ := by
    funext X
    rw [angularPrimeDifference_eq_sub, sub_add_cancel]
  change Asymptotics.IsLittleO Filter.atTop (angularPrimeMoment ℓ) firstMomentScale
  change Asymptotics.IsLittleO Filter.atTop
    (fun X => angularPrimeDifference ℓ X + primeCutoffSum (angularPrimeModel ℓ) X)
    firstMomentScale at h
  rwa [heq] at h


theorem firstMoment_of_comparison_and_model
    (comparison : AngularComparisonStatement)
    (model : Asymptotics.IsLittleO Filter.atTop
      (fun X : ℝ => primeCutoffSum (angularPrimeModel 0) X -
        (((6 / 5 : ℝ) * cStar * firstMomentScale X : ℝ) : ℂ))
      firstMomentScale) : FirstMomentStatement := by
  have bound := (comparison 0).add model
  have sum_eq (X : ℝ) : angularPrimeDifference 0 X +
      (primeCutoffSum (angularPrimeModel 0) X -
        (((6 / 5 : ℝ) * cStar * firstMomentScale X : ℝ) : ℂ)) =
      primeCutoffSum gaussAtPrime X -
        (((6 / 5 : ℝ) * cStar * firstMomentScale X : ℝ) : ℂ) := by
    rw [angularPrimeDifference_eq_sub]
    simp only [angularPrimeMoment, theta_zero, one_mul]
    ring
  change Asymptotics.IsLittleO Filter.atTop
    (fun X => angularPrimeDifference 0 X +
      (primeCutoffSum (angularPrimeModel 0) X -
        (((6 / 5 : ℝ) * cStar * firstMomentScale X : ℝ) : ℂ))) firstMomentScale at bound
  exact bound.congr' (Filter.Eventually.of_forall sum_eq) Filter.EventuallyEq.rfl

end CubicFirstMoment

end

end OAI
