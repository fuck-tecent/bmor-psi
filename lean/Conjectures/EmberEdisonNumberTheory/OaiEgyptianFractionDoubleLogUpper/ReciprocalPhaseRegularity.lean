import Conjectures.EmberEdisonNumberTheory.OaiEgyptianFractionDoubleLogUpper.ForwardDifference

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

namespace OAI
noncomputable section
open Set
open scoped ContDiff

namespace Problem337

 

theorem forwardDifference_iteratedDeriv_contDiffOn (k : ℕ) (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 ≤ h) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ContDiffOn ℝ ∞ (iteratedDeriv k (forwardDifference hs f)) (Ioi 0) := by
  induction k with
  | zero => simpa using forwardDifference_contDiffOn hs hhs hf
  | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.deriv_of_isOpen isOpen_Ioi (by simp)

 

theorem forwardDifference_iteratedDeriv_hasDerivAt (k : ℕ) (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 ≤ h) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (iteratedDeriv k (forwardDifference hs f))
      (iteratedDeriv (k + 1) (forwardDifference hs f) x) x := by
  rw [iteratedDeriv_succ]
  exact ((forwardDifference_iteratedDeriv_contDiffOn k hs hhs hf).contDiffAt
    (isOpen_Ioi.mem_nhds hx)).differentiableAt (by simp) |>.hasDerivAt

 
theorem reciprocal_forwardDifference_hasDerivAt (k : ℕ) (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 ≤ h) (Z : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (iteratedDeriv k (forwardDifference hs (fun y => Z / y)))
      (iteratedDeriv (k + 1) (forwardDifference hs (fun y => Z / y)) x) x := by
  apply forwardDifference_iteratedDeriv_hasDerivAt k hs hhs _ hx
  exact contDiffOn_const.div contDiffOn_id (fun y hy => ne_of_gt hy)

 
theorem reciprocal_forwardDifference_second_derivative_data (hs : List ℝ)
    (hhs : ∀ h ∈ hs, 0 ≤ h) (Z : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (forwardDifference hs (fun y => Z / y))
      (iteratedDeriv 1 (forwardDifference hs (fun y => Z / y)) x) x ∧
    HasDerivAt (iteratedDeriv 1 (forwardDifference hs (fun y => Z / y)))
      (iteratedDeriv 2 (forwardDifference hs (fun y => Z / y)) x) x := by
  constructor
  · simpa using reciprocal_forwardDifference_hasDerivAt 0 hs hhs Z hx
  · exact reciprocal_forwardDifference_hasDerivAt 1 hs hhs Z hx

end Problem337

end

end OAI
