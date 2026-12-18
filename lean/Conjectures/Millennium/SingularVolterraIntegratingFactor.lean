import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Licensed under the Apache License, Version 2.0 (the License);
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an AS IS BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Adapted from OpenAI's NavierStokesAndEuler repository:
- `NavierStokes/RegularSingularIntegral.lean` (theorem `eq_regularPrimitive_of_hasDerivAt`, line 27)
Commit: f9e8bc5b38b6e212696e8a30e3e91517af887bbd
Modifications:
- Inlined the rescaling identity for `regularPrimitive` directly via
  `intervalIntegral.smul_integral_comp_mul_right` so the proof is fully self-contained.
- Adapted to the frozen Goldbach platform theorem signature
  `Conjectures.Millennium.SingularVolterraIntegratingFactor`.
-/

noncomputable section

namespace Conjectures.Millennium.SingularVolterraIntegratingFactorAux

open Set MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem integratingFactor_hasDerivAt (c : ℕ) {W g : ℝ → E} {r : ℝ}
    (hr : r ≠ 0) (hW : HasDerivAt W (g r - ((c : ℝ) / r) • W r) r) :
    HasDerivAt (fun s => s ^ c • W s) (r ^ c • g r) r := by
  have hfactor : (c : ℝ) * r ^ (c - 1) = r ^ c * ((c : ℝ) / r) := by
    cases c with
    | zero => simp
    | succ n =>
        simp only [Nat.add_sub_cancel, pow_succ]
        field_simp
  convert (hasDerivAt_pow c r).smul hW using 1
  rw [smul_sub, smul_smul, hfactor]
  exact (sub_add_cancel _ _).symm

private theorem regularPrimitive_eq_div [CompleteSpace E] (c : ℕ) (g : ℝ → E) {r : ℝ}
    (hr : r ≠ 0) :
    r • ∫ t in (0 : ℝ)..1, (t ^ c) • g (t * r) =
      (r ^ c)⁻¹ • ∫ s in (0 : ℝ)..r, s ^ c • g s := by
  have hmul : ∫ s in (0 : ℝ)..r, s ^ c • g s =
      r ^ c • (r • ∫ t in (0 : ℝ)..1, (t ^ c) • g (t * r)) := by
    have h1 := intervalIntegral.smul_integral_comp_mul_right
      (f := fun s => s ^ c • g s) (a := (0 : ℝ)) (b := (1 : ℝ)) r
    simp only [zero_mul, one_mul] at h1
    rw [← h1, smul_comm]
    congr 1
    rw [← intervalIntegral.integral_smul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [smul_smul, ← mul_pow, mul_comm]
  rw [hmul, inv_smul_smul₀ (pow_ne_zero c hr)]

theorem eq_regularPrimitive_of_hasDerivAt [CompleteSpace E] (c : ℕ)
    {R : ℝ} {W g : ℝ → E}
    (hW : ContinuousOn W (Icc (0 : ℝ) R))
    (hg : ContinuousOn g (Icc (0 : ℝ) R)) (hW0 : W 0 = 0)
    (hderiv : ∀ r ∈ Ioo (0 : ℝ) R,
      HasDerivAt W (g r - ((c : ℝ) / r) • W r) r)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) R) :
    W r = r • ∫ t in (0 : ℝ)..1, (t ^ c) • g (t * r) := by
  by_cases hr0 : r = 0
  · simpa only [hr0, zero_smul] using hW0
  have hsub : Icc (0 : ℝ) r ⊆ Icc (0 : ℝ) R := Icc_subset_Icc le_rfl hr.2
  have hcont : ContinuousOn (fun s => s ^ c • W s) (Icc (0 : ℝ) r) :=
    (continuous_id.pow c).continuousOn.smul (hW.mono hsub)
  have hint : IntervalIntegrable (fun s => s ^ c • g s) volume 0 r :=
    ((continuous_id.pow c).continuousOn.smul (hg.mono hsub)).intervalIntegrable_of_Icc hr.1
  have heq : (∫ s in (0 : ℝ)..r, s ^ c • g s) = r ^ c • W r := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1 hcont
      (fun s hs => integratingFactor_hasDerivAt c hs.1.ne'
        (hderiv s ⟨hs.1, hs.2.trans_le hr.2⟩)) hint
    simpa only [hW0, smul_zero, sub_zero] using hftc
  rw [regularPrimitive_eq_div c g hr0, heq, inv_smul_smul₀ (pow_ne_zero c hr0)]

end Conjectures.Millennium.SingularVolterraIntegratingFactorAux

theorem Conjectures.Millennium.SingularVolterraIntegratingFactor : (by
  classical
  exact
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E], ∀ (c : ℕ) (R : ℝ) (W g : ℝ → E),
    ContinuousOn W (Set.Icc 0 R) → ContinuousOn g (Set.Icc 0 R) → W 0 = 0 →
    (∀ r ∈ Set.Ioo 0 R, HasDerivAt W (g r - ((c : ℝ) / r) • W r) r) →
    ∀ r ∈ Set.Icc 0 R, W r = r • ∫ t in (0 : ℝ)..1, (t ^ c) • g (t * r)) := by
  intro E _ _ _ c R W g hW hg hW0 hderiv r hr
  exact Conjectures.Millennium.SingularVolterraIntegratingFactorAux.eq_regularPrimitive_of_hasDerivAt
    c hW hg hW0 hderiv hr
