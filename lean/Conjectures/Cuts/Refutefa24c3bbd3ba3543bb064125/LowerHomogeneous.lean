import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.LowerGramData9

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.LowerHomogeneous
open Matrix LowerTangent LowerSchurFamily LowerSchurGeometry
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def form (X L N : Big 6) : Big 6 :=
  LowerSchurGeometry.quadratic 6 (L + N + commutator X)
    ((X * N - N * X) + (1 / 2 : ℂ) • (X * commutator X - commutator X * X))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem continuous_linear_form (m : ℕ) : Continuous (LowerSchurGeometry.linear m) := by
  change Continuous (fun M : Big m => (Dm m)ᴴ * M + Mᴴ * Dm m)
  exact (continuous_const.mul continuous_id).add
    (continuous_id.matrix_conjTranspose.mul continuous_const)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem continuous_quadratic_form (m : ℕ) :
    Continuous (fun p : Big m × Big m => LowerSchurGeometry.quadratic m p.1 p.2) := by
  have hM : Continuous (fun p : Big m × Big m => p.1) := continuous_fst
  have hJ : Continuous (fun p : Big m × Big m => p.2) := continuous_snd
  have hLM : Continuous (fun p : Big m × Big m => linear m p.1) :=
    (continuous_linear_form m).comp hM
  have hLJ : Continuous (fun p : Big m × Big m => linear m p.2) :=
    (continuous_linear_form m).comp hJ
  have hE : Continuous (fun _ : Big m × Big m => Em m) := continuous_const
  have hF : Continuous (fun _ : Big m × Big m => Fm m) := continuous_const
  have hc : Continuous (fun _ : Big m × Big m => (13 / 23 : ℂ)) := continuous_const
  have hMM : Continuous (fun p : Big m × Big m => p.1ᴴ * p.1) :=
    hM.matrix_conjTranspose.mul hM
  have hLMFM : Continuous (fun p : Big m × Big m =>
      linear m p.1 * Fm m * linear m p.1) := (hLM.mul hF).mul hLM
  have hsum : Continuous (fun p : Big m × Big m =>
      p.1ᴴ * p.1 + linear m p.2 + (13 / 23 : ℂ) •
        (linear m p.1 * Fm m * linear m p.1)) := (hMM.add hLJ).add (hc.smul hLMFM)
  exact (hE.mul hsum).mul hE

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem continuous_form : Continuous (fun p : Big 6 × Big 6 × Big 6 =>
    form p.1 p.2.1 p.2.2) := by
  have hX : Continuous (fun p : Big 6 × Big 6 × Big 6 => p.1) := continuous_fst
  have hL : Continuous (fun p : Big 6 × Big 6 × Big 6 => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hN : Continuous (fun p : Big 6 × Big 6 × Big 6 => p.2.2) :=
    continuous_snd.comp continuous_snd
  have hC : Continuous (fun p : Big 6 × Big 6 × Big 6 => commutator p.1) :=
    commutator.continuous.comp hX
  have hM : Continuous (fun p : Big 6 × Big 6 × Big 6 =>
      p.2.1 + p.2.2 + commutator p.1) := (hL.add hN).add hC
  have hc : Continuous (fun _ : Big 6 × Big 6 × Big 6 => (1 / 2 : ℂ)) :=
    continuous_const
  have hJ : Continuous (fun p : Big 6 × Big 6 × Big 6 =>
      (p.1 * p.2.2 - p.2.2 * p.1) + (1 / 2 : ℂ) •
        (p.1 * commutator p.1 - commutator p.1 * p.1)) :=
    ((hX.mul hN).sub (hN.mul hX)).add (hc.smul ((hX.mul hC).sub (hC.mul hX)))
  unfold form
  simpa only [Function.comp_def] using
    (continuous_quadratic_form 6).comp (hM.prodMk hJ)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem scaled (a : ℝ) (X L N : Big 6) :
    form (a • X) (a • L) (a • N) = a ^ 2 • form X L N := by
  simp only [form,LowerSchurGeometry.quadratic,LowerSchurGeometry.linear,map_smul,
    ← smul_add,smul_mul_assoc,mul_smul_comm,smul_smul,conjTranspose_smul,star_trivial,
    ← smul_sub,← pow_two,smul_comm (1 / 2 : ℂ) (a ^ 2 : ℝ),
    smul_comm (13 / 23 : ℂ) (a ^ 2 : ℝ)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem quad_eq (t : ℝ) (Y : Fin 3 → Small 6) (X : Big 6) :
    quad t Y X = form X (LowerBridge.left t Y) (LowerBridge.right t Y) := rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem normalized (t : ℝ) (X L N : Big 6) :
    (t ^ 4)⁻¹ • form X L N = form ((t ^ 2)⁻¹ • X) ((t ^ 2)⁻¹ • L) ((t ^ 2)⁻¹ • N) := by
  rw [scaled]
  congr 1
  simp only [← inv_pow,← pow_mul]
end AimeOrbitProof.LowerHomogeneous
