import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.LowerTangent

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.LowerSliceIFT
open Matrix Filter
open scoped Topology Matrix.Norms.L2Operator
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def skewProject : (Matrix ι ι ℂ) →L[ℝ] (Matrix ι ι ℂ) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ -
    (starL' ℝ : (Matrix ι ι ℂ) ≃L[ℝ] (Matrix ι ι ℂ)).toContinuousLinearMap)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def hermProject : (Matrix ι ι ℂ) →L[ℝ] (Matrix ι ι ℂ) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ +
    (starL' ℝ : (Matrix ι ι ℂ) ≃L[ℝ] (Matrix ι ι ℂ)).toContinuousLinearMap)
omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem skewProject_apply (Z : (Matrix ι ι ℂ)) :
    skewProject Z = (1 / 2 : ℂ) • (Z - Zᴴ) := by
  ext i j
  change ((1 / 2 : ℝ) : ℂ) * (Z i j - star (Z j i)) =
    (1 / 2 : ℂ) * (Z i j - star (Z j i))
  norm_num
omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hermProject_apply (Z : (Matrix ι ι ℂ)) :
    hermProject Z = (1 / 2 : ℂ) • (Z + Zᴴ) := by
  ext i j
  change ((1 / 2 : ℝ) : ℂ) * (Z i j + star (Z j i)) =
    (1 / 2 : ℂ) * (Z i j + star (Z j i))
  norm_num
omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem skewProject_skew (Z : (Matrix ι ι ℂ)) : (skewProject Z)ᴴ = -skewProject Z := by
  simp only [skewProject_apply, conjTranspose_smul, conjTranspose_sub,
    conjTranspose_conjTranspose, star_div₀, star_one, star_ofNat]
  module
omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem hermProject_herm (Z : (Matrix ι ι ℂ)) : (hermProject Z)ᴴ = hermProject Z := by
  simp only [hermProject_apply, conjTranspose_smul, conjTranspose_add,
    conjTranspose_conjTranspose, star_div₀, star_one, star_ofNat]
  module
omit [Fintype ι] [DecidableEq ι] in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem project_sum (Z : (Matrix ι ι ℂ)) : skewProject Z + hermProject Z = Z := by
  rw [skewProject_apply, hermProject_apply]
  module

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def parameterization (J X K : (Matrix ι ι ℂ) →L[ℝ] (Matrix ι ι ℂ)) (Z : (Matrix ι ι ℂ)) :=
  NormedSpace.exp (J (skewProject Z)) * NormedSpace.exp (X (skewProject Z)) *
    NormedSpace.exp (K (skewProject Z)) * NormedSpace.exp (hermProject Z)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem parameterization_derivative (J X K : (Matrix ι ι ℂ) →L[ℝ] (Matrix ι ι ℂ))
    (hdecomp : ∀ Z : (Matrix ι ι ℂ), Zᴴ = -Z → J Z + X Z + K Z = Z) :
    HasStrictFDerivAt (parameterization J X K)
      (ContinuousLinearEquiv.refl ℝ (Matrix ι ι ℂ) : (Matrix ι ι ℂ) →L[ℝ] (Matrix ι ι ℂ)) 0 := by
  have hd (L : (Matrix ι ι ℂ) →L[ℝ] (Matrix ι ι ℂ)) :
      HasStrictFDerivAt (fun Z => NormedSpace.exp (L Z)) L 0 := by
    have he : HasStrictFDerivAt (NormedSpace.exp : (Matrix ι ι ℂ) → (Matrix ι ι ℂ))
        (ContinuousLinearMap.id ℝ (Matrix ι ι ℂ)) (L 0) := by
      simpa only [map_zero, ContinuousLinearEquiv.coe_refl] using
        (LowerSlice.exp_derivative (ι := ι))
    simpa only [ContinuousLinearMap.id_comp] using he.comp 0 L.hasStrictFDerivAt
  have h := (((hd (J.comp skewProject)).mul' (hd (X.comp skewProject))).mul'
    (hd (K.comp skewProject))).mul' (hd hermProject)
  convert h using 1
  · ext1 Z; rfl
  · apply ContinuousLinearMap.ext
    intro Z
    simp only [Pi.mul_apply, map_zero, NormedSpace.exp_zero, one_smul, MulOpposite.op_one,
      Matrix.mul_one, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.id_apply]
    have hh := congrArg (fun A : (Matrix ι ι ℂ) => A + hermProject Z)
      (hdecomp (skewProject Z) (skewProject_skew Z))
    simpa only [add_comm, add_left_comm, add_assoc] using (hh.trans (project_sum Z)).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem unitary_mul (A B : (Matrix ι ι ℂ)) (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) :
    (A * B)ᴴ * (A * B) = 1 := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Aᴴ A, hA, Matrix.one_mul, hB]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem factor_coordinates (J X K : (Matrix ι ι ℂ) →L[ℝ] (Matrix ι ι ℂ))
    (hdecomp : ∀ Z : (Matrix ι ι ℂ), Zᴴ = -Z → J Z + X Z + K Z = Z)
    (hJ : ∀ Z : (Matrix ι ι ℂ), Zᴴ = -Z → (J Z)ᴴ = -J Z)
    (hX : ∀ Z : (Matrix ι ι ℂ), Zᴴ = -Z → (X Z)ᴴ = -X Z)
    (hK : ∀ Z : (Matrix ι ι ℂ), Zᴴ = -Z → (K Z)ᴴ = -K Z)
    (U : ℕ → (Matrix ι ι ℂ)) (hU : ∀ n, (U n)ᴴ * U n = 1) (hlim : Tendsto U atTop (𝓝 1)) :
    ∃ Z : ℕ → (Matrix ι ι ℂ), Tendsto Z atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      U n = NormedSpace.exp (J (skewProject (Z n))) *
        NormedSpace.exp (X (skewProject (Z n))) * NormedSpace.exp (K (skewProject (Z n))) := by
  have hd := parameterization_derivative J X K hdecomp
  have hf0 : parameterization J X K 0 = 1 := by simp [parameterization]
  let z : (Matrix ι ι ℂ) → (Matrix ι ι ℂ) := hd.localInverse (parameterization J X K) (ContinuousLinearEquiv.refl ℝ (Matrix ι ι ℂ)) 0
  have hz : Tendsto z (𝓝 1) (𝓝 0) := by simpa only [hf0] using hd.localInverse_tendsto
  have he : ∀ᶠ n in atTop, parameterization J X K (z (U n)) = U n :=
    hlim.eventually (by simpa only [hf0] using hd.eventually_right_inverse)
  have hh : Tendsto (fun n => hermProject (z (U n))) atTop (𝓝 (0 : (Matrix ι ι ℂ))) := by
    simpa only [map_zero, Function.comp_def] using
      hermProject.continuous.continuousAt.tendsto.comp (hz.comp hlim)
  refine ⟨fun n => z (U n), hz.comp hlim, ?_⟩
  filter_upwards [he, hh.eventually LowerSlice.selfadjoint_unitary_exp] with n hn hherm
  set Y := skewProject (z (U n))
  set A := NormedSpace.exp (J Y) * NormedSpace.exp (X Y) * NormedSpace.exp (K Y)
  have ha : Aᴴ * A = 1 := unitary_mul _ _
    (unitary_mul _ _ (UpperExpansion.exp_unitary _ (hJ Y (skewProject_skew _)))
      (UpperExpansion.exp_unitary _ (hX Y (skewProject_skew _))))
    (UpperExpansion.exp_unitary _ (hK Y (skewProject_skew _)))
  have hb : (NormedSpace.exp (hermProject (z (U n))))ᴴ *
      NormedSpace.exp (hermProject (z (U n))) = 1 := by
    have heq : A * NormedSpace.exp (hermProject (z (U n))) = U n := hn
    have hu : (A * NormedSpace.exp (hermProject (z (U n))))ᴴ *
        (A * NormedSpace.exp (hermProject (z (U n)))) = 1 := by rw [heq]; exact hU n
    simpa only [conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Aᴴ A, ha, Matrix.one_mul] using hu
  have hzero := hherm (hermProject_herm _) hb
  simpa only [parameterization, hzero, NormedSpace.exp_zero, Matrix.mul_one] using hn.symm

end AimeOrbitProof.LowerSliceIFT
