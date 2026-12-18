import Conjectures.Cuts.Refutefa24c3bbd3ba3543bb064125.LowerPreRate

/-
Copyright (c) 2026 Ezzeri Esa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeri Esa

来源：https://github.com/savarin/NLA-SP-09-orbit-distance-block-repetition
固定版本：e05a1b8cf34c46e1d86622c4f2db563b08a1aa69。
此包保留原数学证明和证书，将源码适配至平台的4.36.0工具链。
-/

namespace AimeOrbitProof.LowerCompetitors
open Matrix Filter Asymptotics LowerTangent
open scoped Topology Matrix.Norms.L2Operator

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
structure Competitor (C₀ : ℝ) where
  t : ℕ → ℝ
  H : Fin 4 → ℕ → Small 6
  Y : Fin 3 → ℕ → Small 6
  t_pos : ∀ n, 0 < t n
  t_zero : Tendsto t atTop (𝓝 0)
  H_zero : ∀ i, Tendsto (H i) atTop (𝓝 0)
  H_star : ∀ i n, (H i n)ᴴ = H i n
  Y_orbit : ∀ j n, Y j n ∈ LowerFamilies.orbit j
  X_zero : Tendsto (fun n => LowerGauge.generator 6 (fun i => H i n)) atTop (𝓝 0)
  bound : ∀ᶠ n in atTop,
    ‖LowerBridge.residual (t n) (fun j => Y j n) (LowerGauge.generator 6 (fun i => H i n))‖ ^ 2 ≤
      27 / 13 + C₀ * t n ^ 5

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem exists_of_failure (C₀ : ℝ)
    (h : ¬ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      27 / 13 + C₀ * t ^ 5 < orbitDist (pairA t) (pairB t) ^ 2) :
    Nonempty (Competitor C₀) := by
  obtain ⟨t,H,Y,hp,ht,hh,hs,hy,hx,hb⟩ := LowerBridge.countersequence_residual C₀ h
  exact ⟨⟨t,H,Y,hp,ht,hh,hs,hy,hx,hb⟩⟩

namespace Competitor
variable {C₀ : ℝ}
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def X (s : Competitor C₀) (n : ℕ) : Big 6 :=
  LowerGauge.generator 6 (fun i => s.H i n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def T (s : Competitor C₀) : ℕ → Small 6 := s.H 0
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def S (s : Competitor C₀) (n : ℕ) : Big 6 := LowerPreRate.S (fun i => s.H i n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def A (s : Competitor C₀) (n : ℕ) : Big 6 :=
  lift 6 (UpperGeometry.inputX 3) (s.T n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def L (s : Competitor C₀) (n : ℕ) : Big 6 :=
  LowerBridge.left (s.t n) (fun j => s.Y j n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def N (s : Competitor C₀) (n : ℕ) : Big 6 :=
  LowerBridge.right (s.t n) (fun j => s.Y j n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def r (s : Competitor C₀) (n : ℕ) : ℝ := ‖s.T n‖
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def f (s : Competitor C₀) (n : ℕ) : ℝ := s.t n ^ 2 + s.r n ^ 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def w (s : Competitor C₀) (n : ℕ) : ℝ := s.r n + s.t n ^ 2
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
noncomputable def z (s : Competitor C₀) (n : ℕ) : ℝ :=
  s.t n ^ 4 + s.t n ^ 2 * s.r n + s.r n ^ 3

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem X_skew (s : Competitor C₀) (n : ℕ) : (s.X n)ᴴ = -s.X n :=
  LowerGauge.generator_skew 6 _ (fun i => s.H_star i n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem T_star (s : Competitor C₀) (n : ℕ) : (s.T n)ᴴ = s.T n := s.H_star 0 n
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r_nonneg (s : Competitor C₀) (n : ℕ) : 0 ≤ s.r n := norm_nonneg _
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem f_nonneg (s : Competitor C₀) (n : ℕ) : 0 ≤ s.f n :=
  (add_nonneg) (sq_nonneg _) (sq_nonneg _)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem w_nonneg (s : Competitor C₀) (n : ℕ) : 0 ≤ s.w n :=
  (add_nonneg) (s.r_nonneg n) (sq_nonneg _)
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem z_nonneg (s : Competitor C₀) (n : ℕ) : 0 ≤ s.z n :=
  (add_nonneg) (add_nonneg (pow_nonneg (le_of_lt (s.t_pos n)) _)
    (mul_nonneg (sq_nonneg _) (s.r_nonneg n))) (pow_nonneg (s.r_nonneg n) _)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem r_zero (s : Competitor C₀) : Tendsto s.r atTop (𝓝 0) := by
  change Tendsto (fun n => ‖s.H 0 n‖) atTop (𝓝 0)
  simpa only [norm_zero] using (s.H_zero 0).norm

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem split (s : Competitor C₀) (n : ℕ) : s.X n = s.A n + s.S n := by
  rw [X,LowerTransverse.generator_eq]
  rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem S_order (s : Competitor C₀) : s.S =O[atTop] s.f :=
  LowerPreRate.transverse_order atTop C₀ s.t s.t_zero s.Y s.Y_orbit s.H s.H_star
    (s.H_zero 0) s.X_zero s.bound

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem A_order (s : Competitor C₀) : s.A =O[atTop] s.r := by
  have hn : s.T =O[atTop] s.r := by
    refine isBigO_iff.mpr ⟨1,Eventually.of_forall ?_⟩
    intro n
    simp [r]
  exact ((lift 6 (UpperGeometry.inputX 3)).isBigO_comp s.T atTop).trans hn

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem L_order (s : Competitor C₀) : s.L =O[atTop] (fun n => s.t n ^ 2) :=
  LowerFamilyJets.left_order atTop s.t s.t_zero s.Y s.Y_orbit

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem N_order (s : Competitor C₀) : s.N =O[atTop] (fun n => s.t n ^ 2) :=
  LowerFamilyJets.right_order atTop s.t s.t_zero s.Y s.Y_orbit
end Competitor
end AimeOrbitProof.LowerCompetitors
