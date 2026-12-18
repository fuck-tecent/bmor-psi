import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.UpperBound

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.LowerLimit

open Matrix Filter
open scoped Topology Matrix.Norms.L2Operator

abbrev Mat := Matrix (Fin 18) (Fin 18) ℂ

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem unitary_limit (U : ℕ → Mat) (U₀ : Mat) (hU : ∀ n, (U n)ᴴ * U n = 1)
    (hlim : Tendsto U atTop (𝓝 U₀)) : U₀ᴴ * U₀ = 1 := by
  have hprod : Tendsto (fun n => (U n)ᴴ * U n) atTop (𝓝 (U₀ᴴ * U₀)) := hlim.star.mul hlim
  have hc : Tendsto (fun n => (U n)ᴴ * U n) atTop (𝓝 1) := by
    simpa only [hU] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : Mat)) atTop (𝓝 1))
  exact tendsto_nhds_unique hprod hc

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem near_optimizer_limit (A B : ℝ → Mat) (C : ℝ) (t : ℕ → ℝ) (U : ℕ → Mat) (U₀ : Mat)
    (hA : ContinuousAt A 0) (hB : ContinuousAt B 0)
    (ht : Tendsto t atTop (𝓝 0)) (hU : ∀ n, (U n)ᴴ * U n = 1)
    (hlim : Tendsto U atTop (𝓝 U₀))
    (hb : ∀ᶠ n in atTop, ‖A (t n) - (U n)ᴴ * B (t n) * U n‖ ^ 2 ≤ 27 / 13 + C * t n ^ 5) :
    U₀ᴴ * U₀ = 1 ∧ ‖A 0 - U₀ᴴ * B 0 * U₀‖ ^ 2 ≤ 27 / 13 := by
  refine ⟨unitary_limit U U₀ hU hlim, ?_⟩
  have hn : Tendsto (fun n => ‖A (t n) - (U n)ᴴ * B (t n) * U n‖ ^ 2) atTop
      (𝓝 (‖A 0 - U₀ᴴ * B 0 * U₀‖ ^ 2)) :=
    ((hA.tendsto.comp ht).sub ((hlim.star.mul (hB.tendsto.comp ht)).mul hlim)).norm.pow 2
  have hr : Tendsto (fun n => 27 / 13 + C * t n ^ 5) atTop (𝓝 (27 / 13 : ℝ)) := by
    have h : Continuous (fun x : ℝ => 27 / 13 + C * x ^ 5) := by fun_prop
    simpa only [Function.comp_def, zero_pow (by decide : 5 ≠ 0), mul_zero, add_zero]
      using (h.tendsto 0).comp ht
  exact le_of_tendsto_of_tendsto hn hr hb

end AimeOrbitProof.LowerLimit
