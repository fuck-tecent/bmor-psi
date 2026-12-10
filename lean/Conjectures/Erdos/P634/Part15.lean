import Mathlib
import Mathlib.Algebra.Module.ZMod
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Conjectures.Erdos.P634.Part03
import Conjectures.Erdos.P634.Part06
import Conjectures.Erdos.P634.Part07
import Conjectures.Erdos.P634.Part08
import Conjectures.Erdos.P634.Part12
import Conjectures.Erdos.P634.Part13

/-
Adapted from Vico Bonfioli, erdos_634_proof (MIT License).
Copyright (c) 2026 Vico Bonfioli.
Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files, to deal in the Software
without restriction, including without limitation the rights to use, copy,
modify, merge, publish, distribute, sublicense, and/or sell copies of the
Software, subject to the MIT License terms.
Modified for compiler 4.36.0 multi-file packaging and Erdős 634 n=19 bridge.
-/

section PackMod_15_01
open scoped Classical

namespace Erdos634.Geometry

noncomputable def rankMap (n : ℕ) (θ : ℝ) : ℤ × ℤ →+ Real.Angle where
  toFun p := p.1 • ((Real.pi / n : ℝ) : Real.Angle) + p.2 • ((θ : ℝ) : Real.Angle)
  map_zero' := by simp
  map_add' := by
    intro p q
    simp only [Prod.fst_add, Prod.snd_add, add_zsmul]
    abel

theorem rankMap_apply (n : ℕ) (θ : ℝ) (j k : ℤ) :
    rankMap n θ (j, k) = (((j : ℝ) * (Real.pi / n) + (k : ℝ) * θ : ℝ) : Real.Angle) := by
  show j • ((Real.pi / n : ℝ) : Real.Angle) + k • ((θ : ℝ) : Real.Angle) = _
  rw [Real.Angle.coe_add, ← Real.Angle.coe_zsmul, ← Real.Angle.coe_zsmul, zsmul_eq_mul,
    zsmul_eq_mul]

theorem rankn_ker (n : ℕ) (hn : 0 < n) (θ : ℝ) (hθ : ¬ ∃ r : ℚ, θ = (r : ℝ) * Real.pi)
    (b : ZMod 2) (p : ℤ × ℤ) (hp : rankMap n θ p = 0) : rank2Par b p = 0 := by
  obtain ⟨j, k⟩ := p
  rw [rankMap_apply, Real.Angle.coe_eq_zero_iff] at hp
  obtain ⟨m, hm⟩ := hp
  rw [zsmul_eq_mul] at hm
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e : (j : ℝ) * (Real.pi / n) * n = j * Real.pi := by field_simp
  by_cases hk : k = 0
  · have hk0 : (k : ℝ) = 0 := by exact_mod_cast hk
    have h2 : ((j : ℝ) - 2 * m * n) * Real.pi = 0 := by
      linear_combination (-(n : ℝ)) * hm - e - (θ * n) * hk0
    have h3 : (j : ℝ) - 2 * m * n = 0 := (mul_eq_zero.mp h2).resolve_right Real.pi_ne_zero
    have hj : j = 2 * (m * n) := by
      have h4 : (j : ℝ) = ((2 * (m * n) : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast h4
    show (j : ZMod 2) + b * (k : ZMod 2) = 0
    rw [hj, hk]
    push_cast
    have h20 : (2 : ZMod 2) = 0 := by decide
    rw [h20]
    ring
  · exfalso
    apply hθ
    have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have h1 : (k : ℝ) * n * θ = (2 * m * n - j) * Real.pi := by
      linear_combination (-(n : ℝ)) * hm - e
    refine ⟨((2 * m * n - j : ℤ) : ℚ) / ((n * k : ℤ) : ℚ), ?_⟩
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hn' hk')]
    linear_combination h1

noncomputable def GridChar.rankn (n : ℕ) (hn : 0 < n) (hodd : (n : ZMod 2) = 1) (θ : ℝ)
    (hθ : ¬ ∃ r : ℚ, θ = (r : ℝ) * Real.pi) (b : ZMod 2) (anchor : Real.Angle) : GridChar ℝ :=
  GridChar.ofHom (rankMap n θ) (rank2Par b) (rankn_ker n hn θ hθ b) ((n : ℤ), 0)
    (by
      rw [rankMap_apply]
      congr 1
      have hn' : (n : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring)
    (by
      show (((n : ℤ)) : ZMod 2) + b * ((0 : ℤ) : ZMod 2) = 1
      push_cast
      rw [hodd]
      ring)
    anchor

theorem GridChar.rankn_mem (n : ℕ) (hn : 0 < n) (hodd : (n : ZMod 2) = 1) (θ : ℝ)
    (hθ : ¬ ∃ r : ℚ, θ = (r : ℝ) * Real.pi) (b : ZMod 2) (anchor : Real.Angle) (j k : ℤ) :
    (((j : ℝ) * (Real.pi / n) + (k : ℝ) * θ : ℝ) : Real.Angle)
      ∈ (GridChar.rankn n hn hodd θ hθ b anchor).L := by
  rw [← rankMap_apply]
  exact AddMonoidHom.mem_range.mpr ⟨(j, k), rfl⟩

theorem GridChar.rankn_chi (n : ℕ) (hn : 0 < n) (hodd : (n : ZMod 2) = 1) (θ : ℝ)
    (hθ : ¬ ∃ r : ℚ, θ = (r : ℝ) * Real.pi) (b : ZMod 2) (anchor : Real.Angle) (j k : ℤ) :
    (GridChar.rankn n hn hodd θ hθ b anchor).chi
        (((j : ℝ) * (Real.pi / n) + (k : ℝ) * θ : ℝ) : Real.Angle)
      = if (j : ZMod 2) + b * (k : ZMod 2) = 0 then 1 else -1 := by
  rw [← rankMap_apply]
  exact GridChar.ofHom_chi _ _ _ _ _ _ _ (j, k)

theorem GridChar.rankn_sq (n : ℕ) (hn : 0 < n) (hodd : (n : ZMod 2) = 1) (θ : ℝ)
    (hθ : ¬ ∃ r : ℚ, θ = (r : ℝ) * Real.pi) (b : ZMod 2) (anchor : Real.Angle) :
    ∀ l ∈ (GridChar.rankn n hn hodd θ hθ b anchor).L,
      (GridChar.rankn n hn hodd θ hθ b anchor).chi l
        * (GridChar.rankn n hn hodd θ hθ b anchor).chi l = 1 :=
  GridChar.ofHom_sq _ _ _ _ _ _ _

theorem GridChar.val_of_mem_anchor {R : Type*} [CommRing R] (G : GridChar R) {θ : Real.Angle}
    (h : θ - G.anchor ∈ G.L) : G.val θ = G.chi (θ - G.anchor) := by
  unfold GridChar.val GridChar.rep
  rw [if_pos h]

noncomputable def fAlpha (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) : GridChar ℝ :=
  GridChar.rankn 3 (by norm_num) (by decide) α hα 0 0

noncomputable def fBeta (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) : GridChar ℝ :=
  GridChar.rankn 3 (by norm_num) (by decide) α hα 1 0

theorem grid_form (α : ℝ) (j k : ℤ) :
    ((j : ℝ) * (Real.pi / 3) + (k : ℝ) * α) = ((j : ℝ) * (Real.pi / ((3 : ℕ) : ℝ)) + (k : ℝ) * α) := by
  push_cast; ring

theorem fAlpha_weight_on_grid (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (d : Dir) (j k : ℤ)
    (hd : d.angle = (((j : ℝ) * (Real.pi / 3) + (k : ℝ) * α : ℝ) : Real.Angle)) :
    (fAlpha α hα).weight d = if (j : ZMod 2) = 0 then 1 else -1 := by
  unfold GridChar.weight
  rw [hd, grid_form]
  have hmem := GridChar.rankn_mem 3 (by norm_num) (by decide) α hα 0 0 j k
  rw [GridChar.val_of_mem_anchor _ (by show _ - (0 : Real.Angle) ∈ _; rw [sub_zero]; exact hmem)]
  show (fAlpha α hα).chi (_ - (0 : Real.Angle)) = _
  rw [sub_zero]
  unfold fAlpha
  rw [GridChar.rankn_chi]
  simp

theorem fBeta_weight_on_grid (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (d : Dir) (j k : ℤ)
    (hd : d.angle = (((j : ℝ) * (Real.pi / 3) + (k : ℝ) * α : ℝ) : Real.Angle)) :
    (fBeta α hα).weight d = if (j : ZMod 2) + (k : ZMod 2) = 0 then 1 else -1 := by
  unfold GridChar.weight
  rw [hd, grid_form]
  have hmem := GridChar.rankn_mem 3 (by norm_num) (by decide) α hα 1 0 j k
  rw [GridChar.val_of_mem_anchor _ (by show _ - (0 : Real.Angle) ∈ _; rw [sub_zero]; exact hmem)]
  show (fBeta α hα).chi (_ - (0 : Real.Angle)) = _
  rw [sub_zero]
  unfold fBeta
  rw [GridChar.rankn_chi]
  simp

def Tri.TwoPiThreeData (T : Tri) (α a b c : ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3),
    T.angleAt (σ 0) = α ∧ T.oppLen (σ 0) = a ∧
    T.angleAt (σ 1) = Real.pi / 3 - α ∧ T.oppLen (σ 1) = b ∧
    T.angleAt (σ 2) = 2 * Real.pi / 3 ∧ T.oppLen (σ 2) = c

theorem Tri.data_angles_mem {T : Tri} {α a b c : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.TwoPiThreeData α a b c) (b' : ZMod 2) :
    ∀ j, ((T.angleAt j : ℝ) : Real.Angle)
      ∈ (GridChar.rankn 3 (by norm_num) (by decide) α hα b' 0).L := by
  obtain ⟨σ, h0, -, h1, -, h2, -⟩ := h
  intro j
  obtain ⟨k, rfl⟩ := σ.surjective j
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl
  · rw [h0, show ((α : ℝ) : Real.Angle)
        = ((((0 : ℤ) : ℝ) * (Real.pi / ((3 : ℕ) : ℝ)) + ((1 : ℤ) : ℝ) * α : ℝ) : Real.Angle) by
          congr 1; push_cast; ring]
    exact GridChar.rankn_mem _ _ _ _ _ _ _ _ _
  · rw [h1, show ((Real.pi / 3 - α : ℝ) : Real.Angle)
        = ((((1 : ℤ) : ℝ) * (Real.pi / ((3 : ℕ) : ℝ)) + ((-1 : ℤ) : ℝ) * α : ℝ) : Real.Angle) by
          congr 1; push_cast; ring]
    exact GridChar.rankn_mem _ _ _ _ _ _ _ _ _
  · rw [h2, show ((2 * Real.pi / 3 : ℝ) : Real.Angle)
        = ((((2 : ℤ) : ℝ) * (Real.pi / ((3 : ℕ) : ℝ)) + ((0 : ℤ) : ℝ) * α : ℝ) : Real.Angle) by
          congr 1; push_cast; ring]
    exact GridChar.rankn_mem _ _ _ _ _ _ _ _ _

theorem data_tileValue (T : Tri) {α a b c : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.TwoPiThreeData α a b c) (b' : ZMod 2) :
    (GridChar.rankn 3 (by norm_num) (by decide) α hα b' 0).tileValue T
      = (if ((3 : ℤ) : ZMod 2) + b' * ((-1 : ℤ) : ZMod 2) = 0 then 1 else -1) * a
        + (if ((2 : ℤ) : ZMod 2) + b' * ((1 : ℤ) : ZMod 2) = 0 then 1 else -1) * b
        + (if ((1 : ℤ) : ZMod 2) + b' * ((0 : ℤ) : ZMod 2) = 0 then 1 else -1) * c := by
  obtain ⟨σ, h0, o0, h1, o1, h2, o2⟩ := h
  unfold GridChar.tileValue
  rw [← Equiv.sum_comp σ (fun j => (GridChar.rankn 3 (by norm_num) (by decide) α hα b' 0).chi
    ((Real.pi - T.angleAt j : ℝ) : Real.Angle) * T.oppLen j), Fin.sum_univ_three]
  rw [h0, o0, h1, o1, h2, o2,
    show Real.pi - α = ((3 : ℤ) : ℝ) * (Real.pi / ((3 : ℕ) : ℝ)) + ((-1 : ℤ) : ℝ) * α by
      push_cast; ring,
    show Real.pi - (Real.pi / 3 - α) = ((2 : ℤ) : ℝ) * (Real.pi / ((3 : ℕ) : ℝ)) + ((1 : ℤ) : ℝ) * α by
      push_cast; ring,
    show Real.pi - 2 * Real.pi / 3 = ((1 : ℤ) : ℝ) * (Real.pi / ((3 : ℕ) : ℝ)) + ((0 : ℤ) : ℝ) * α by
      push_cast; ring,
    GridChar.rankn_chi, GridChar.rankn_chi, GridChar.rankn_chi]

theorem data_tileValue_alpha (T : Tri) {α a b c : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.TwoPiThreeData α a b c) : (fAlpha α hα).tileValue T = -(c + a - b) := by
  unfold fAlpha
  rw [data_tileValue T hα h 0, if_neg (by decide), if_pos (by decide), if_neg (by decide)]
  ring

theorem data_tileValue_beta (T : Tri) {α a b c : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.TwoPiThreeData α a b c) : (fBeta α hα).tileValue T = -(c + b - a) := by
  unfold fBeta
  rw [data_tileValue T hα h 1, if_pos (by decide), if_neg (by decide), if_neg (by decide)]
  ring

theorem Paper.lem_value_alpha (T : Tri) {α a b c : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.TwoPiThreeData α a b c) :
    T.flux (fAlpha α hα).weight = c + a - b ∨ T.flux (fAlpha α hα).weight = -(c + a - b) := by
  rcases T.flux_grid_pm (fAlpha α hα) (GridChar.rankn_sq _ _ _ _ _ _ _) (T.data_angles_mem hα h 0)
    with h1 | h1
  · right; rw [h1, data_tileValue_alpha T hα h]
  · left; rw [h1, data_tileValue_alpha T hα h, neg_neg]

theorem Paper.lem_value_beta (T : Tri) {α a b c : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.TwoPiThreeData α a b c) :
    T.flux (fBeta α hα).weight = c + b - a ∨ T.flux (fBeta α hα).weight = -(c + b - a) := by
  rcases T.flux_grid_pm (fBeta α hα) (GridChar.rankn_sq _ _ _ _ _ _ _) (T.data_angles_mem hα h 1)
    with h1 | h1
  · right; rw [h1, data_tileValue_beta T hα h]
  · left; rw [h1, data_tileValue_beta T hα h, neg_neg]

theorem Paper.cor_int {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoPiThreeData α a b c) :
    ∃ Mα Mβ : ℤ, (2 : ℤ) ∣ Mα - N ∧ (2 : ℤ) ∣ Mβ - N ∧
      D.target.flux (fAlpha α hα).weight = (Mα : ℝ) * (c + a - b) ∧
      D.target.flux (fBeta α hα).weight = (Mβ : ℝ) * (c + b - a) := by
  obtain ⟨S, hS2, -, hSf⟩ := D.target_flux_signs (fAlpha α hα)
    (GridChar.rankn_sq _ _ _ _ _ _ _) (D.model.data_angles_mem hα h 0)
  obtain ⟨S', hS2', -, hSf'⟩ := D.target_flux_signs (fBeta α hα)
    (GridChar.rankn_sq _ _ _ _ _ _ _) (D.model.data_angles_mem hα h 1)
  refine ⟨-S, -S', ?_, ?_, ?_, ?_⟩
  · rw [show -S - (N : ℤ) = -(S - N) - 2 * N by ring]
    exact dvd_sub (dvd_neg.mpr hS2) (dvd_mul_right 2 _)
  · rw [show -S' - (N : ℤ) = -(S' - N) - 2 * N by ring]
    exact dvd_sub (dvd_neg.mpr hS2') (dvd_mul_right 2 _)
  · rw [hSf, data_tileValue_alpha D.model hα h]; push_cast; ring
  · rw [hSf', data_tileValue_beta D.model hα h]; push_cast; ring

end Erdos634.Geometry
end PackMod_15_01

section PackMod_15_02
open scoped Classical

namespace Erdos634.Geometry

variable {N : ℕ}

namespace GridChar

variable (G : GridChar ℝ)

theorem chi_pi_sub (hsq : ∀ l ∈ G.L, G.chi l * G.chi l = 1) {θ : ℝ}
    (h : ((θ : ℝ) : Real.Angle) ∈ G.L) :
    G.chi ((Real.pi - θ : ℝ) : Real.Angle) = - G.chi ((θ : ℝ) : Real.Angle) := by
  have hneg : ((-θ : ℝ) : Real.Angle) ∈ G.L := by
    rw [Real.Angle.coe_neg]; exact G.L.neg_mem h
  have e : ((Real.pi - θ : ℝ) : Real.Angle)
      = ((Real.pi : ℝ) : Real.Angle) + ((-θ : ℝ) : Real.Angle) := by
    rw [← Real.Angle.coe_add, sub_eq_add_neg]
  have h0 : G.chi ((θ : ℝ) : Real.Angle) * G.chi ((-θ : ℝ) : Real.Angle) = 1 := by
    rw [← G.chi_add h hneg, ← Real.Angle.coe_add, add_neg_cancel, Real.Angle.coe_zero, G.chi_zero]
  have hs := hsq _ h
  have hsym : G.chi ((-θ : ℝ) : Real.Angle) = G.chi ((θ : ℝ) : Real.Angle) := by
    linear_combination (G.chi ((θ : ℝ) : Real.Angle)) * h0
      - (G.chi ((-θ : ℝ) : Real.Angle)) * hs
  rw [e, G.chi_add G.pi_mem hneg, G.chi_pi, hsym]
  ring

noncomputable def paperK (T : Tri) : ℝ :=
  - ∑ k : Fin 3, G.chi ((T.angleAt k : ℝ) : Real.Angle) * T.oppLen k

theorem tileValue_eq_paperK (hsq : ∀ l ∈ G.L, G.chi l * G.chi l = 1) (T : Tri)
    (h : ∀ k, ((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) : G.tileValue T = G.paperK T := by
  unfold tileValue paperK
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [G.chi_pi_sub hsq (h k)]
  ring

noncomputable def edgeSign (T : Tri) (k : Fin 3) : ℝ :=
  G.chi ((Real.pi - T.angleAt (k + 2) : ℝ) : Real.Angle) * G.weight (T.leftUnit k)

theorem edgeSign_eq_paper (hsq : ∀ l ∈ G.L, G.chi l * G.chi l = 1) (T : Tri)
    (h : ∀ k, ((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) (k : Fin 3) :
    G.edgeSign T k = - G.chi ((T.angleAt (k + 2) : ℝ) : Real.Angle) * G.weight (T.leftUnit k) := by
  unfold edgeSign
  rw [G.chi_pi_sub hsq (h (k + 2))]

theorem edgeSign_sq (hsq : ∀ l ∈ G.L, G.chi l * G.chi l = 1) (T : Tri)
    (h : ∀ k, ((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) (k : Fin 3) :
    G.edgeSign T k * G.edgeSign T k = 1 := by
  unfold edgeSign
  have h1 := hsq _ (T.pi_sub_angleAt_mem G h (k + 2))
  have h2 := G.val_sq hsq (T.leftUnit k).angle
  unfold weight
  linear_combination (G.val (T.leftUnit k).angle * G.val (T.leftUnit k).angle) * h1 + h2

end GridChar

theorem Tri.weight_succ_of_pos (G : GridChar ℝ) (T : Tri) (hT : 0 < T.det)
    (h : ∀ k, ((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) (k : Fin 3) :
    G.weight (T.leftUnit (k + 1))
      = G.chi ((Real.pi - T.angleAt (k + 1) : ℝ) : Real.Angle) * G.weight (T.leftUnit k) := by
  unfold GridChar.weight
  rw [T.leftUnit_turn_of_pos hT k, G.val_add _ (T.pi_sub_angleAt_mem G h (k + 1))]

theorem Tri.weight_succ_of_neg (G : GridChar ℝ) (T : Tri) (hT : T.det < 0)
    (h : ∀ k, ((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) (k : Fin 3) :
    G.weight (T.leftUnit k)
      = G.chi ((Real.pi - T.angleAt (k + 1) : ℝ) : Real.Angle) * G.weight (T.leftUnit (k + 1)) := by
  unfold GridChar.weight
  rw [T.leftUnit_turn_of_neg hT k, G.val_add _ (T.pi_sub_angleAt_mem G h (k + 1))]

set_option maxHeartbeats 800000 in
theorem Tri.flux_eq_edgeSign (G : GridChar ℝ) (hsq : ∀ l ∈ G.L, G.chi l * G.chi l = 1) (T : Tri)
    (h : ∀ k, ((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) (k : Fin 3) :
    T.flux G.weight = G.edgeSign T k * G.tileValue T := by
  have hc0 := hsq _ (T.pi_sub_angleAt_mem G h 0)
  have hc1 := hsq _ (T.pi_sub_angleAt_mem G h 1)
  have hc2 := hsq _ (T.pi_sub_angleAt_mem G h 2)
  have hprod := T.chi_prod G h
  have hK : G.tileValue T
      = G.chi ((Real.pi - T.angleAt 0 : ℝ) : Real.Angle) * T.oppLen 0
        + G.chi ((Real.pi - T.angleAt 1 : ℝ) : Real.Angle) * T.oppLen 1
        + G.chi ((Real.pi - T.angleAt 2 : ℝ) : Real.Angle) * T.oppLen 2 := by
    unfold GridChar.tileValue
    rw [Fin.sum_univ_three]
  unfold GridChar.edgeSign
  set c0 := G.chi ((Real.pi - T.angleAt 0 : ℝ) : Real.Angle) with hc0def
  set c1 := G.chi ((Real.pi - T.angleAt 1 : ℝ) : Real.Angle) with hc1def
  set c2 := G.chi ((Real.pi - T.angleAt 2 : ℝ) : Real.Angle) with hc2def
  have e02 : c0 * c2 = c1 := by linear_combination c1 * hprod - (c0 * c2) * hc1
  have e01 : c0 * c1 = c2 := by linear_combination c2 * hprod - (c0 * c1) * hc2
  rcases T.det_pos_or_neg with hT | hT
  · have hF := T.flux_grid_of_pos G hT h
    have w1 := T.weight_succ_of_pos G hT h 0
    have w2 := T.weight_succ_of_pos G hT h 1
    simp only [show (0:Fin 3) + 1 = 1 from rfl, show (1:Fin 3) + 1 = 2 from rfl] at w1 w2
    rw [← hc1def] at w1
    rw [← hc2def] at w2
    rw [← hc1def, ← hc2def] at hF
    set w0 := G.weight (T.leftUnit 0)
    
    have key : T.flux G.weight = (c2 * w0) * G.tileValue T := by
      rw [hF, hK]
      linear_combination (-(w0 * T.oppLen 0)) * e02 - (w0 * T.oppLen 2) * hc2
    rw [key]
    fin_cases k
    · show (c2 * w0) * _ = (G.chi ((Real.pi - T.angleAt ((0 : Fin 3) + 2) : ℝ) : Real.Angle)
        * w0) * _
      rfl
    · show (c2 * w0) * _ = (G.chi ((Real.pi - T.angleAt ((1 : Fin 3) + 2) : ℝ) : Real.Angle)
        * G.weight (T.leftUnit 1)) * _
      rw [show (1 : Fin 3) + 2 = 0 from rfl, ← hc0def, w1]
      congr 1
      linear_combination (-w0) * e01
    · show (c2 * w0) * _ = (G.chi ((Real.pi - T.angleAt ((2 : Fin 3) + 2) : ℝ) : Real.Angle)
        * G.weight (T.leftUnit 2)) * _
      rw [show (2 : Fin 3) + 2 = 1 from rfl, ← hc1def, w2, w1]
      congr 1
      linear_combination (-(c2 * w0)) * hc1
  · have hF := T.flux_grid_of_neg G hT h
    have w0 := T.weight_succ_of_neg G hT h 0
    have w1 := T.weight_succ_of_neg G hT h 1
    simp only [show (0:Fin 3) + 1 = 1 from rfl, show (1:Fin 3) + 1 = 2 from rfl] at w0 w1
    rw [← hc1def] at w0
    rw [← hc2def] at w1
    rw [← hc1def, ← hc2def] at hF
    set w2 := G.weight (T.leftUnit 2)
    have key : T.flux G.weight = (c1 * w2) * G.tileValue T := by
      rw [hF, hK]
      linear_combination (-(w2 * T.oppLen 0)) * e01 - (w2 * T.oppLen 1) * hc1
    rw [key]
    fin_cases k
    · show (c1 * w2) * _ = (G.chi ((Real.pi - T.angleAt ((0 : Fin 3) + 2) : ℝ) : Real.Angle)
        * G.weight (T.leftUnit 0)) * _
      rw [show (0 : Fin 3) + 2 = 2 from rfl, ← hc2def, w0, w1]
      congr 1
      linear_combination (-(c1 * w2)) * hc2
    · show (c1 * w2) * _ = (G.chi ((Real.pi - T.angleAt ((1 : Fin 3) + 2) : ℝ) : Real.Angle)
        * G.weight (T.leftUnit 1)) * _
      rw [show (1 : Fin 3) + 2 = 0 from rfl, ← hc0def, w1]
      congr 1
      linear_combination (-w2) * e02
    · change (c1 * w2) * G.tileValue T =
        (G.chi ((Real.pi - T.angleAt ((2 : Fin 3) + 2) : ℝ) : Real.Angle) * w2) * G.tileValue T
      rw [show (2 : Fin 3) + 2 = 1 from rfl, ← hc1def]

theorem Tri.flux_eq_of_anchor (G : GridChar ℝ) (hsq : ∀ l ∈ G.L, G.chi l * G.chi l = 1) (T : Tri)
    (h : ∀ k, ((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) (k : Fin 3)
    (hanc : G.anchor = (T.leftUnit k).angle) :
    T.flux G.weight = - G.chi ((T.angleAt (k + 2) : ℝ) : Real.Angle) * G.paperK T := by
  rw [T.flux_eq_edgeSign G hsq h k, G.edgeSign_eq_paper hsq T h k, G.tileValue_eq_paperK hsq T h]
  have hw : G.weight (T.leftUnit k) = 1 := by
    unfold GridChar.weight; rw [← hanc]; exact G.val_anchor
  rw [hw, mul_one]

theorem CongruentDissection.triangle_boundary (D : CongruentDissection N) (G : GridChar ℝ)
    (hsq : ∀ l ∈ G.L, G.chi l * G.chi l = 1)
    (hmodel : ∀ k, ((D.model.angleAt k : ℝ) : Real.Angle) ∈ G.L)
    (htarget : ∀ k, ((D.target.angleAt k : ℝ) : Real.Angle) ∈ G.L) :
    ∃ S : ℤ, (2 : ℤ) ∣ S - N ∧ |S| ≤ N ∧
      ∀ k : Fin 3, (S : ℝ) * G.paperK D.model = G.edgeSign D.target k * G.paperK D.target := by
  obtain ⟨S, hS2, hSN, hSf⟩ := D.target_flux_signs G hsq hmodel
  refine ⟨S, hS2, hSN, fun k => ?_⟩
  rw [← G.tileValue_eq_paperK hsq _ hmodel, ← G.tileValue_eq_paperK hsq _ htarget, ← hSf]
  exact D.target.flux_eq_edgeSign G hsq htarget k

theorem CongruentDissection.triangle_boundary_pm (D : CongruentDissection N) (G : GridChar ℝ)
    (hsq : ∀ l ∈ G.L, G.chi l * G.chi l = 1)
    (hmodel : ∀ k, ((D.model.angleAt k : ℝ) : Real.Angle) ∈ G.L)
    (htarget : ∀ k, ((D.target.angleAt k : ℝ) : Real.Angle) ∈ G.L) :
    ∃ S : ℤ, (2 : ℤ) ∣ S - N ∧ |S| ≤ N ∧
      ((S : ℝ) * G.paperK D.model = G.paperK D.target
        ∨ (S : ℝ) * G.paperK D.model = - G.paperK D.target) := by
  obtain ⟨S, hS2, hSN, hk⟩ := D.triangle_boundary G hsq hmodel htarget
  refine ⟨S, hS2, hSN, ?_⟩
  have h0 := hk 0
  rcases mul_self_eq_one_iff.mp (G.edgeSign_sq hsq D.target htarget 0) with e | e
  · left; rw [h0, e, one_mul]
  · right; rw [h0, e, neg_one_mul]

theorem CongruentDissection.triangle_boundary_anchor (D : CongruentDissection N)
    (G : GridChar ℝ) (hsq : ∀ l ∈ G.L, G.chi l * G.chi l = 1)
    (hmodel : ∀ k, ((D.model.angleAt k : ℝ) : Real.Angle) ∈ G.L)
    (htarget : ∀ k, ((D.target.angleAt k : ℝ) : Real.Angle) ∈ G.L) (k : Fin 3)
    (hanc : G.anchor = (D.target.leftUnit k).angle) :
    ∃ S : ℤ, (2 : ℤ) ∣ S - N ∧ |S| ≤ N ∧
      (S : ℝ) * G.paperK D.model
        = - G.chi ((D.target.angleAt (k + 2) : ℝ) : Real.Angle) * G.paperK D.target := by
  obtain ⟨S, hS2, hSN, hSf⟩ := D.target_flux_signs G hsq hmodel
  refine ⟨S, hS2, hSN, ?_⟩
  rw [← G.tileValue_eq_paperK hsq _ hmodel, ← hSf]
  exact D.target.flux_eq_of_anchor G hsq htarget k hanc

theorem GridChar.paperK_congr (G : GridChar ℝ) (hsq : ∀ l ∈ G.L, G.chi l * G.chi l = 1)
    {T U : Tri} (hTU : T.Congruent U) (hT : ∀ k, ((T.angleAt k : ℝ) : Real.Angle) ∈ G.L)
    (hU : ∀ k, ((U.angleAt k : ℝ) : Real.Angle) ∈ G.L) : G.paperK T = G.paperK U := by
  rw [← G.tileValue_eq_paperK hsq T hT, ← G.tileValue_eq_paperK hsq U hU,
    G.tileValue_congr hTU]

end Erdos634.Geometry
end PackMod_15_02

section PackMod_15_03
namespace Erdos634.Draft.ThickEFminus1Steps

open Erdos634.Geometry Finset

theorem a_rep_unique (e f na nb nc B : ℕ) (he : 1 ≤ e) (hef : e < f)
    (hcop : Nat.Coprime e f) (hB : B + e ^ 2 = f ^ 2)
    (h : na * (e * f) + nb * B + nc * f ^ 2 = e * f) :
    na = 1 ∧ nb = 0 ∧ nc = 0 := by
  have hf : 2 ≤ f := by omega
  have hef2 : e * f < f ^ 2 := by nlinarith
  have hnc : nc = 0 := by
    rcases Nat.eq_zero_or_pos nc with h0 | h0
    · exact h0
    · exfalso
      have : f ^ 2 ≤ nc * f ^ 2 := Nat.le_mul_of_pos_left _ h0
      omega
  subst hnc
  have hepos : 0 < e * f := by positivity
  have hBge : 1 < B := by
    by_contra hB1
    have : (e + 1) ^ 2 ≤ f ^ 2 := Nat.pow_le_pow_left hef 2
    nlinarith
  have hna : na ≤ 1 := by
    by_contra hc
    have : 2 * (e * f) ≤ na * (e * f) := Nat.mul_le_mul_right _ (by omega)
    omega
  rcases Nat.lt_or_ge na 1 with h0 | h1
  · 
    exfalso
    have hna0 : na = 0 := by omega
    subst hna0
    have hnb : nb * B = e * f := by simpa using h
    have hdvd : B ∣ e * f := ⟨nb, by rw [← hnb, mul_comm]⟩
    have hcBe : Nat.Coprime B e := by
      have h1 : Nat.Coprime (f ^ 2) e := Nat.Coprime.pow_left 2 hcop.symm
      rw [← hB] at h1
      have : B + e ^ 2 = B + e * e := by ring
      rw [this] at h1
      exact (Nat.coprime_add_mul_right_left B e e).mp h1
    have hcBf : Nat.Coprime B f := by
      have h1 : Nat.Coprime (e ^ 2) f := Nat.Coprime.pow_left 2 hcop
      have hg1 : Nat.gcd B f ∣ B + e ^ 2 := by
        rw [hB]; exact Dvd.dvd.trans (Nat.gcd_dvd_right B f) (Dvd.intro_left _ (by ring))
      have hg2 : Nat.gcd B f ∣ e ^ 2 := (Nat.dvd_add_right (Nat.gcd_dvd_left B f)).mp hg1
      have hg3 : Nat.gcd B f ∣ Nat.gcd (e ^ 2) f := Nat.dvd_gcd hg2 (Nat.gcd_dvd_right B f)
      rw [h1] at hg3
      exact Nat.dvd_one.mp hg3
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.mul_right hcBe hcBf) hdvd
    omega
  · have hna1 : na = 1 := by omega
    subst hna1
    have : nb * B = 0 := by omega
    rcases Nat.mul_eq_zero.mp this with h0 | h0
    · exact ⟨rfl, h0, rfl⟩
    · omega

theorem a_rep_unique_thick (f na nb nc : ℕ) (hf : 2 ≤ f)
    (h : na * ((f - 1) * f) + nb * (2 * f - 1) + nc * f ^ 2 = (f - 1) * f) :
    na = 1 ∧ nb = 0 ∧ nc = 0 := by
  obtain ⟨e, rfl⟩ : ∃ e, f = e + 1 := ⟨f - 1, by omega⟩
  have hcop : Nat.Coprime e (e + 1) := by
    simp [Nat.coprime_self_add_right]
  have hB : (2 * (e + 1) - 1) + e ^ 2 = (e + 1) ^ 2 := by
    have : 2 * (e + 1) - 1 = 2 * e + 1 := by omega
    rw [this]; ring
  simp only [Nat.add_sub_cancel] at h
  exact a_rep_unique e (e + 1) na nb nc _ (by omega) (by omega) hcop hB h

theorem fill_rest {α β γ : ℝ} (hγ : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) {x : ℝ} (hx : x = β ∨ x = γ) (p q r : ℕ)
    (hfill : x + (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * γ = Real.pi - β) :
    q = 0 ∧ r = 0 ∧ ((x = β ∧ p = 3) ∨ (x = γ ∧ p = 1)) := by
  subst hγ
  rcases hx with rfl | rfl
  · have h : (p : ℝ) * α + (q : ℝ) * x + (r : ℝ) * (2 * α + x)
        = ((3 : ℤ) : ℝ) * α + ((0 : ℤ) : ℝ) * x := by push_cast; linarith
    obtain ⟨h1, h2⟩ := vertex_multiplicities hrel hirr p q r 3 0 h
    refine ⟨by omega, by omega, Or.inl ⟨rfl, by omega⟩⟩
  · have h : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * (2 * α + β)
        = ((1 : ℤ) : ℝ) * α + ((0 : ℤ) : ℝ) * β := by push_cast; linarith
    obtain ⟨h1, h2⟩ := vertex_multiplicities hrel hirr p q r 1 0 h
    refine ⟨by omega, by omega, Or.inr ⟨rfl, by omega⟩⟩

theorem flank_endpoint_below_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (depth : E →ₗ[ℝ] ℝ)
    {κ c fb : ℝ} (hκ : 0 < κ) (ur u : E) (hur : depth ur = κ) (hu : depth u = κ) :
    fb * κ < depth (c • ur + c • u) ↔ fb < 2 * c := by
  simp only [map_add, map_smul, smul_eq_mul, hur, hu]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem flank_endpoint_below_thick {E : Type*} [AddCommGroup E] [Module ℝ E]
    (depth : E →ₗ[ℝ] ℝ) {κ f : ℝ} (hκ : 0 < κ) (hf : 1 < f) (ur u : E)
    (hur : depth ur = κ) (hu : depth u = κ) :
    f * (2 * f - 1) * κ < depth (f ^ 2 • ur + f ^ 2 • u) :=
  (flank_endpoint_below_iff depth hκ ur u hur hu).mpr (by nlinarith)

theorem no_straight_at_two_gamma {N : ℕ} (D : Dissection N) {α β γ : ℝ}
    (hγ : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi) (hα : 0 < α) (hβ : 0 < β)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {P : Plane} (hP : P ∈ interior D.target.carrier)
    (hvals : ∀ i, (D.tile i).localAngle P ∈ ({α, β, γ, Real.pi, 2 * Real.pi, 0} : Finset ℝ))
    (i j : Fin N) (hij : i ≠ j)
    (hi : (D.tile i).localAngle P = γ) (hj : (D.tile j).localAngle P = γ) :
    ∀ k, (D.tile k).localAngle P ≠ Real.pi := by
  classical
  intro k hk
  have hπ := Real.pi_pos
  have hαβ : α ≠ β := by
    intro h; apply hirr; refine ⟨1/5, ?_⟩; push_cast; linarith
  have key := Erdos634.VertexFigureReal.interior_multiplicities_cards D α β γ hαβ
    (by intro h; linarith) (by intro h; linarith) (by intro h; linarith) (by intro h; linarith)
    (by intro h; linarith) (by intro h; linarith) (by intro h; linarith) (by intro h; linarith)
    (by intro h; linarith) (by intro h; linarith) (by intro h; linarith)
    (by intro h; linarith) (by intro h; linarith) (by intro h; linarith) hP hvals
  have hcγ : 2 ≤ ({i | (D.tile i).localAngle P = γ} : Finset (Fin N)).card := by
    have : ({i, j} : Finset (Fin N)) ⊆ ({i | (D.tile i).localAngle P = γ} : Finset (Fin N)) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [hi, hj]
    have := Finset.card_le_card this
    rwa [Finset.card_pair hij] at this
  have hcπ : 1 ≤ ({i | (D.tile i).localAngle P = Real.pi} : Finset (Fin N)).card :=
    Finset.card_pos.mpr ⟨k, by simp [hk]⟩
  have hcγ' : (2 : ℝ) ≤ (({i | (D.tile i).localAngle P = γ} : Finset (Fin N)).card : ℝ) := by
    exact_mod_cast hcγ
  have hcπ' : (1 : ℝ) ≤ (({i | (D.tile i).localAngle P = Real.pi} : Finset (Fin N)).card : ℝ) := by
    exact_mod_cast hcπ
  have hγ0 : 0 < γ := by linarith
  set A := (({i | (D.tile i).localAngle P = α} : Finset (Fin N)).card : ℝ)
  set B := (({i | (D.tile i).localAngle P = β} : Finset (Fin N)).card : ℝ)
  set C := (({i | (D.tile i).localAngle P = 2 * Real.pi} : Finset (Fin N)).card : ℝ)
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hC : 0 ≤ C := Nat.cast_nonneg _
  nlinarith [mul_nonneg hA hα.le, mul_nonneg hB hβ.le, mul_nonneg hC hπ.le]

theorem corners_fill_pi_sub_beta {N : ℕ} (D : Dissection N) {α β γ : ℝ}
    (hγ : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi) (hα : 0 < α) (hβ : 0 < β)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {V : Plane} (hV : V ∈ interior D.target.carrier)
    (hvals : ∀ i, (D.tile i).localAngle V ∈ ({α, β, γ, Real.pi, 2 * Real.pi, 0} : Finset ℝ))
    (k t : Fin N) (hk : (D.tile k).localAngle V = Real.pi) (ht : (D.tile t).localAngle V = β) :
    ({i | (D.tile i).localAngle V = Real.pi} : Finset (Fin N)).card = 1 ∧
    ({i | (D.tile i).localAngle V = 2 * Real.pi} : Finset (Fin N)).card = 0 ∧
    (({i | (D.tile i).localAngle V = α} : Finset (Fin N)).card : ℝ) * α
      + ((({i | (D.tile i).localAngle V = β} : Finset (Fin N)).card : ℝ) - 1) * β
      + (({i | (D.tile i).localAngle V = γ} : Finset (Fin N)).card : ℝ) * γ
      = Real.pi - β := by
  classical
  have hπ := Real.pi_pos
  have hαβ : α ≠ β := by
    intro h; apply hirr; refine ⟨1/5, ?_⟩; push_cast; linarith
  have key := Erdos634.VertexFigureReal.interior_multiplicities_cards D α β γ hαβ
    (by intro h; linarith) (by intro h; linarith) (by intro h; linarith) (by intro h; linarith)
    (by intro h; linarith) (by intro h; linarith) (by intro h; linarith) (by intro h; linarith)
    (by intro h; linarith) (by intro h; linarith) (by intro h; linarith)
    (by intro h; linarith) (by intro h; linarith) (by intro h; linarith) hV hvals
  have hcπ : 1 ≤ ({i | (D.tile i).localAngle V = Real.pi} : Finset (Fin N)).card :=
    Finset.card_pos.mpr ⟨k, by simp [hk]⟩
  have hcβ : 1 ≤ ({i | (D.tile i).localAngle V = β} : Finset (Fin N)).card :=
    Finset.card_pos.mpr ⟨t, by simp [ht]⟩
  set A := (({i | (D.tile i).localAngle V = α} : Finset (Fin N)).card : ℝ)
  set C := (({i | (D.tile i).localAngle V = γ} : Finset (Fin N)).card : ℝ)
  set nP := ({i | (D.tile i).localAngle V = Real.pi} : Finset (Fin N)).card with hnP
  set nB := ({i | (D.tile i).localAngle V = β} : Finset (Fin N)).card with hnB
  set n2 := ({i | (D.tile i).localAngle V = 2 * Real.pi} : Finset (Fin N)).card with hn2
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hC : 0 ≤ C := Nat.cast_nonneg _
  have hcπ' : (1 : ℝ) ≤ nP := by exact_mod_cast hcπ
  have hcβ' : (1 : ℝ) ≤ nB := by exact_mod_cast hcβ
  have hn2' : (0 : ℝ) ≤ n2 := Nat.cast_nonneg _
  have hγ0 : 0 < γ := by linarith
  have h2 : n2 = 0 := by
    by_contra h
    have : (1 : ℝ) ≤ n2 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    nlinarith [mul_nonneg hA hα.le, mul_nonneg hC hγ0.le]
  have hP1 : nP = 1 := by
    by_contra h
    have : (2 : ℝ) ≤ nP := by exact_mod_cast (show 2 ≤ nP by omega)
    nlinarith [mul_nonneg hA hα.le, mul_nonneg hC hγ0.le]
  refine ⟨hP1, h2, ?_⟩
  rw [hP1, h2] at key; push_cast at key
  linarith

end Erdos634.Draft.ThickEFminus1Steps
end PackMod_15_03

section PackMod_15_04
namespace Erdos634.Draft.FluxGRow3Witness

open Erdos634.Geometry Erdos634.CertCoord Erdos634.AreaDet

theorem hdet0 : det3 (-2) 0 0 0 0 1 ≠ 0 := by norm_num [det3]
theorem hdet1 : det3 2 0 0 0 0 1 ≠ 0 := by norm_num [det3]
theorem hDTpos : (0:ℝ) < det3 (-2) 0 2 0 0 1 := by norm_num [det3]

noncomputable def tile0 : Tri := mkTri (-2) 0 0 0 0 1 hdet0

noncomputable def tile1 : Tri := mkTri 2 0 0 0 0 1 hdet1

noncomputable def target : Tri := mkTri (-2) 0 2 0 0 1 hDTpos.ne'

noncomputable def model : Tri := tile0

noncomputable def tileF : Fin 2 → Tri := ![tile0, tile1]

theorem tile0_pts : tile0.pts = ![mkPt (-2) 0, mkPt 0 0, mkPt 0 1] := mkTri_pts _ _ _ _ _ _ _
theorem tile1_pts : tile1.pts = ![mkPt 2 0, mkPt 0 0, mkPt 0 1] := mkTri_pts _ _ _ _ _ _ _

theorem hd01 : ∀ i, dist ((tileF i).pts 0) ((tileF i).pts 1) = dist (model.pts 0) (model.pts 1) := by
  intro i
  fin_cases i
  · rfl
  · show dist ((tile1).pts 0) ((tile1).pts 1) = dist ((tile0).pts 0) ((tile0).pts 1)
    rw [tile0_pts, tile1_pts]
    show dist (mkPt 2 0) (mkPt 0 0) = dist (mkPt (-2) 0) (mkPt 0 0)
    apply Erdos634.SssCongruent.dist_of_sq
    rw [dist_sq_mkPt, dist_sq_mkPt]; ring

theorem hd12 : ∀ i, dist ((tileF i).pts 1) ((tileF i).pts 2) = dist (model.pts 1) (model.pts 2) := by
  intro i
  fin_cases i
  · rfl
  · show dist ((tile1).pts 1) ((tile1).pts 2) = dist ((tile0).pts 1) ((tile0).pts 2)
    rw [tile0_pts, tile1_pts]
    simp

theorem hd20 : ∀ i, dist ((tileF i).pts 2) ((tileF i).pts 0) = dist (model.pts 2) (model.pts 0) := by
  intro i
  fin_cases i
  · rfl
  · show dist ((tile1).pts 2) ((tile1).pts 0) = dist ((tile0).pts 2) ((tile0).pts 0)
    rw [tile0_pts, tile1_pts]
    show dist (mkPt 0 1) (mkPt 2 0) = dist (mkPt 0 1) (mkPt (-2) 0)
    apply Erdos634.SssCongruent.dist_of_sq
    rw [dist_sq_mkPt, dist_sq_mkPt]; ring

theorem memB : mkPt (-2 : ℝ) 0 ∈ target.carrier :=
  Erdos634.CertCoord.mem_carrier_of_dets hDTpos (by norm_num [det3]) (by norm_num [det3])
    (by norm_num [det3])

theorem memM : mkPt (0 : ℝ) 0 ∈ target.carrier :=
  Erdos634.CertCoord.mem_carrier_of_dets hDTpos (by norm_num [det3]) (by norm_num [det3])
    (by norm_num [det3])

theorem memA : mkPt (0 : ℝ) 1 ∈ target.carrier :=
  Erdos634.CertCoord.mem_carrier_of_dets hDTpos (by norm_num [det3]) (by norm_num [det3])
    (by norm_num [det3])

theorem memC : mkPt (2 : ℝ) 0 ∈ target.carrier :=
  Erdos634.CertCoord.mem_carrier_of_dets hDTpos (by norm_num [det3]) (by norm_num [det3])
    (by norm_num [det3])

theorem tile0_sub : tile0.carrier ⊆ target.carrier := by
  show Erdos634.Geometry.Tri.carrier tile0 ⊆ target.carrier
  unfold Erdos634.Geometry.Tri.carrier
  rw [tile0_pts]
  apply convexHull_min _ target.convex
  rintro p ⟨i, rfl⟩
  fin_cases i
  · exact memB
  · exact memM
  · exact memA

theorem tile1_sub : tile1.carrier ⊆ target.carrier := by
  show Erdos634.Geometry.Tri.carrier tile1 ⊆ target.carrier
  unfold Erdos634.Geometry.Tri.carrier
  rw [tile1_pts]
  apply convexHull_min _ target.convex
  rintro p ⟨i, rfl⟩
  fin_cases i
  · exact memC
  · exact memM
  · exact memA

theorem hsub : ∀ i, (tileF i).carrier ⊆ target.carrier := by
  intro i; fin_cases i
  · exact tile0_sub
  · exact tile1_sub

theorem hlin0 : IsLinearMap ℝ (fun y : Plane => y 0) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem convex_le0 : Convex ℝ {p : Plane | p 0 ≤ 0} := convex_halfSpace_le hlin0 0
theorem convex_ge0 : Convex ℝ {p : Plane | 0 ≤ p 0} := convex_halfSpace_ge hlin0 0

theorem tile0_le0 : tile0.carrier ⊆ {p : Plane | p 0 ≤ 0} := by
  show Erdos634.Geometry.Tri.carrier tile0 ⊆ _
  unfold Erdos634.Geometry.Tri.carrier
  rw [tile0_pts]
  apply convexHull_min _ convex_le0
  rintro p ⟨i, rfl⟩
  fin_cases i <;> simp [mkPt_zero]

theorem tile1_ge0 : tile1.carrier ⊆ {p : Plane | 0 ≤ p 0} := by
  show Erdos634.Geometry.Tri.carrier tile1 ⊆ _
  unfold Erdos634.Geometry.Tri.carrier
  rw [tile1_pts]
  apply convexHull_min _ convex_ge0
  rintro p ⟨i, rfl⟩
  fin_cases i <;> simp [mkPt_zero]

theorem dist_eq_of_sq {x y : Plane} {s : ℝ} (hs : 0 ≤ s) (h : dist x y ^ 2 = s ^ 2) :
    dist x y = s :=
  (pow_left_inj₀ dist_nonneg hs two_ne_zero).mp h

theorem interior_lt0_of_le0 (T : Tri) (h : T.carrier ⊆ {p : Plane | p 0 ≤ 0}) :
    interior T.carrier ⊆ {p : Plane | p 0 < 0} := by
  intro p hp
  have hp' : p ∈ T.carrier := interior_subset hp
  have hle : p 0 ≤ 0 := h hp'
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hlt
  · exfalso
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    set v : Plane := mkPt (r / 2) 0 with hv
    set q : Plane := p + v with hq
    have hq0 : q 0 = p 0 + r / 2 := by
      show p 0 + v 0 = p 0 + r / 2
      rw [hv, mkPt_zero]
    have hq1 : q 1 = p 1 := by
      show p 1 + v 1 = p 1
      rw [hv, mkPt_one]; ring
    have hdistsq : dist p q ^ 2 = (r / 2) ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
        Real.dist_eq, hq0, hq1, sq_abs, sq_abs]
      ring
    have hdisteq : dist p q = r / 2 := dist_eq_of_sq (by linarith) hdistsq
    have hballmem : q ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_comm, hdisteq]; linarith
    have hqT : q ∈ T.carrier := interior_subset (hball hballmem)
    have hqle : q 0 ≤ 0 := h hqT
    rw [hq0, ← heq] at hqle
    linarith

theorem interior_gt0_of_ge0 (T : Tri) (h : T.carrier ⊆ {p : Plane | 0 ≤ p 0}) :
    interior T.carrier ⊆ {p : Plane | 0 < p 0} := by
  intro p hp
  have hp' : p ∈ T.carrier := interior_subset hp
  have hge : 0 ≤ p 0 := h hp'
  rcases lt_or_eq_of_le hge with hlt | heq
  · exact hlt
  · exfalso
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    set v : Plane := mkPt (-(r / 2)) 0 with hv
    set q : Plane := p + v with hq
    have hq0 : q 0 = p 0 - r / 2 := by
      show p 0 + v 0 = p 0 - r / 2
      rw [hv, mkPt_zero]; ring
    have hq1 : q 1 = p 1 := by
      show p 1 + v 1 = p 1
      rw [hv, mkPt_one]; ring
    have hdistsq : dist p q ^ 2 = (r / 2) ^ 2 := by
      rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
        Real.dist_eq, hq0, hq1, sq_abs, sq_abs]
      ring
    have hdisteq : dist p q = r / 2 := dist_eq_of_sq (by linarith) hdistsq
    have hballmem : q ∈ Metric.ball p r := by
      rw [Metric.mem_ball, dist_comm, hdisteq]; linarith
    have hqT : q ∈ T.carrier := interior_subset (hball hballmem)
    have hqge : 0 ≤ q 0 := h hqT
    rw [hq0, ← heq] at hqge
    linarith

theorem tiles01_disjoint : Disjoint (interior tile0.carrier) (interior tile1.carrier) := by
  rw [Set.disjoint_left]
  intro p hp0 hp1
  have h0 : p 0 < 0 := interior_lt0_of_le0 tile0 tile0_le0 hp0
  have h1 : 0 < p 0 := interior_gt0_of_ge0 tile1 tile1_ge0 hp1
  linarith

theorem hdisj :
    Pairwise fun i j => Disjoint (interior ((tileF i)).carrier) (interior ((tileF j)).carrier) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | exact tiles01_disjoint
    | exact tiles01_disjoint.symm

theorem hdet : ∑ i, |Erdos634.AreaDet.detTri (tileF i)| = |Erdos634.AreaDet.detTri target| := by
  have e0 : Erdos634.AreaDet.detTri tile0 = det3 (-2) 0 0 0 0 1 := detTri_mkTri _ _ _ _ _ _ hdet0
  have e1 : Erdos634.AreaDet.detTri tile1 = det3 2 0 0 0 0 1 := detTri_mkTri _ _ _ _ _ _ hdet1
  have eT : Erdos634.AreaDet.detTri target = det3 (-2) 0 2 0 0 1 := detTri_mkTri _ _ _ _ _ _ hDTpos.ne'
  simp only [tileF, Fin.sum_univ_two]
  show |Erdos634.AreaDet.detTri tile0| + |Erdos634.AreaDet.detTri tile1| = _
  rw [e0, e1, eT]
  norm_num [det3]

noncomputable def dissection : CongruentDissection 2 :=
  Erdos634.CertBridge.ofCert target model tileF hd01 hd12 hd20 hsub hdisj hdet

theorem dissection_target : dissection.target = target := rfl
theorem dissection_model : dissection.model = model := rfl

end Erdos634.Draft.FluxGRow3Witness
end PackMod_15_04

section PackMod_15_05
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSGprime

open Erdos634.LemmaSGpp (SpPP lemmaGpp exists_primitive_pp)
open Erdos634.DirichletCRT (unitsCRT unitsCRT_fst unitsCRT_snd const_iff decomp prod_unit
  isPrimitive_iff)

def Sp (d : ℕ) (z : ℤ) : Prop := ∀ q ∈ d.primeFactors, SpPP q (d.factorization q) z

noncomputable def tau (d : ℕ) (z : ℤ) : ℕ := by
  classical
  exact (d.primeFactors.filter (fun q : ℕ => ¬ z ≡ 1 [ZMOD (q : ℤ) ^ d.factorization q])).card

theorem Sp_pp {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (z : ℤ) : Sp (p ^ n) z ↔ SpPP p n z := by
  simp [Sp, Nat.primeFactors_prime_pow hn hp, hp.factorization_self]

theorem tau_pp {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) (z : ℤ) :
    tau (p ^ n) z = if z ≡ 1 [ZMOD (p : ℤ) ^ n] then 0 else 1 := by
  classical
  unfold tau
  rw [Nat.primeFactors_prime_pow hn hp, filter_singleton, Nat.factorization_pow_self hp]
  split_ifs <;> simp_all

section Mul
variable {a b : ℕ} (h : a.Coprime b) (ha : a ≠ 0) (hb : b ≠ 0)
include h ha hb

omit ha hb in
theorem fact_left {q : ℕ} (hq : q ∈ a.primeFactors) : (a * b).factorization q = a.factorization q :=
  Nat.factorization_eq_of_coprime_left h (Nat.mem_primeFactors_iff_mem_primeFactorsList.1 hq)

omit ha hb in
theorem fact_right {q : ℕ} (hq : q ∈ b.primeFactors) : (a * b).factorization q = b.factorization q :=
  Nat.factorization_eq_of_coprime_right h (Nat.mem_primeFactors_iff_mem_primeFactorsList.1 hq)

theorem Sp_mul (z : ℤ) : Sp (a * b) z ↔ Sp a z ∧ Sp b z := by
  unfold Sp
  rw [Nat.primeFactors_mul ha hb]
  constructor
  · intro H
    refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · have := H q (mem_union_left _ hq); rwa [fact_left h hq] at this
    · have := H q (mem_union_right _ hq); rwa [fact_right h hq] at this
  · rintro ⟨Ha, Hb⟩ q hq
    rcases mem_union.1 hq with hq | hq
    · rw [fact_left h hq]; exact Ha q hq
    · rw [fact_right h hq]; exact Hb q hq

theorem tau_mul (z : ℤ) : tau (a * b) z = tau a z + tau b z := by
  classical
  unfold tau
  rw [Nat.primeFactors_mul ha hb, filter_union, card_union_of_disjoint
    (disjoint_filter_filter h.disjoint_primeFactors)]
  congr 1
  · congr 1; apply filter_congr; intro q hq; rw [fact_left h hq]
  · congr 1; apply filter_congr; intro q hq; rw [fact_right h hq]

end Mul

def Stmt (d : ℕ) : Prop :=
  d ≠ 0 → (HMod.hMod (d) (4)) ≠ 2 → (∃ χ : DirichletCharacter ℂ d, χ.IsPrimitive) ∧
    ∀ (g : (ZMod d)ˣ) (z : ℤ), ((z : ℤ) : ZMod d) = g →
      ((∃ c : ℂ, ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ (g : ZMod d) = c) ↔ Sp d z) ∧
      (Sp d z → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ (g : ZMod d) = (-1) ^ tau d z)

theorem mod4_left {a b : ℕ} (h : a.Coprime b) (hab : (HMod.hMod ((a * b)) (4)) ≠ 2) : (HMod.hMod (a) (4)) ≠ 2 := by
  intro ha
  have h2a : 2 ∣ a := by omega
  have hb : ¬ 2 ∣ b := fun h2b => by
    have := Nat.dvd_gcd h2a h2b; rw [h.gcd_eq_one] at this; omega
  apply hab
  rw [Nat.mul_mod, ha]
  have : (HMod.hMod (b) (4)) = 1 ∨ (HMod.hMod (b) (4)) = 3 := by omega
  rcases this with e | e <;> rw [e]

theorem stmt_all (d : ℕ) : Stmt d := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => intro h; exact absurd rfl h
  | one =>
    intro _ _
    refine ⟨⟨1, DirichletCharacter.isPrimitive_one_level_one⟩, fun g z _ => ?_⟩
    have hg : (g : ZMod 1) = 1 := Subsingleton.elim _ _
    have hS : Sp 1 z := by simp [Sp]
    have ht : tau 1 z = 0 := by simp [tau]
    refine ⟨⟨fun _ => hS, fun _ => ⟨1, fun χ _ => by rw [hg, map_one]⟩⟩, fun _ χ _ => ?_⟩
    rw [hg, map_one, ht, pow_zero]
  | prime_pow p n hp hn =>
    intro _ h4
    haveI : Fact p.Prime := ⟨hp⟩
    have h2 : p ^ n ≠ 2 := fun e => h4 (by rw [e])
    refine ⟨exists_primitive_pp hn h2, fun g z hz => ?_⟩
    obtain ⟨H1, H2⟩ := lemmaGpp hn h2 g z hz
    rw [Sp_pp hp hn.ne' z, tau_pp hp hn.ne' z]
    refine ⟨H1, fun hs χ hχ => ?_⟩
    rw [H2 hs χ hχ]
    split_ifs <;> simp
  | coprime a b ha hb h IHa IHb =>
    intro _ h4
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    haveI : NeZero a := ⟨ha0⟩
    haveI : NeZero b := ⟨hb0⟩
    have h4a := mod4_left h h4
    have h4b : (HMod.hMod (b) (4)) ≠ 2 := mod4_left h.symm (by rwa [mul_comm])
    obtain ⟨⟨ψ, hψ⟩, Ga⟩ := IHa ha0 h4a
    obtain ⟨⟨η, hη⟩, Gb⟩ := IHb hb0 h4b
    refine ⟨⟨_, (isPrimitive_iff h rfl).2 ⟨hψ, hη⟩⟩, fun g z hz => ?_⟩
    have hz₁ : ((z : ℤ) : ZMod a) = ((unitsCRT h g).1 : ZMod a) := by
      rw [unitsCRT_fst, ZMod.unitsMap_val, ← hz, ZMod.cast_intCast (Nat.dvd_mul_right a b)]
    have hz₂ : ((z : ℤ) : ZMod b) = ((unitsCRT h g).2 : ZMod b) := by
      rw [unitsCRT_snd, ZMod.unitsMap_val, ← hz, ZMod.cast_intCast (Nat.dvd_mul_left b a)]
    obtain ⟨A1, A2⟩ := Ga _ z hz₁
    obtain ⟨B1, B2⟩ := Gb _ z hz₂
    refine ⟨?_, fun hs χ hχ => ?_⟩
    · rw [const_iff h g ⟨ψ, hψ⟩ ⟨η, hη⟩, A1, B1, Sp_mul h ha0 hb0]
    · obtain ⟨sa, sb⟩ := (Sp_mul h ha0 hb0 z).1 hs
      have e := decomp h χ
      obtain ⟨p1, p2⟩ := (isPrimitive_iff h e).1 hχ
      rw [e, prod_unit h, A2 sa _ p1, B2 sb _ p2, ← pow_add, tau_mul h ha0 hb0]

theorem exists_primitive {d : ℕ} (hd0 : d ≠ 0) (hd : (HMod.hMod (d) (4)) ≠ 2) :
    ∃ χ : DirichletCharacter ℂ d, χ.IsPrimitive := (stmt_all d hd0 hd).1

theorem lemmaG' {d : ℕ} (hd0 : d ≠ 0) (hd : (HMod.hMod (d) (4)) ≠ 2) (g : (ZMod d)ˣ) (z : ℤ)
    (hz : ((z : ℤ) : ZMod d) = g) :
    ((∃ c : ℂ, ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ (g : ZMod d) = c) ↔ Sp d z) ∧
    (Sp d z → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ (g : ZMod d) = (-1) ^ tau d z) :=
  (stmt_all d hd0 hd).2 g z hz

theorem witness_mod8 : (∃ χ : DirichletCharacter ℂ (2 ^ 3), χ.IsPrimitive) ∧
    ∀ χ : DirichletCharacter ℂ (2 ^ 3), χ.IsPrimitive → χ 5 = -1 := by
  refine ⟨exists_primitive (by norm_num) (by norm_num), fun χ hχ => ?_⟩
  have hu : IsUnit (5 : ZMod (2 ^ 3)) := by decide
  have hS : Sp (2 ^ 3) 5 := (Sp_pp Nat.prime_two (by norm_num) 5).2
    (Or.inr (Or.inr ⟨rfl, by norm_num, by decide⟩))
  have := (lemmaG' (by norm_num) (by norm_num) hu.unit 5 (by simp)).2 hS χ hχ
  rw [IsUnit.unit_spec] at this
  rw [this, tau_pp Nat.prime_two (by norm_num), if_neg (by decide)]; norm_num

theorem control_mod8 : ¬ ∃ c : ℂ, ∀ χ : DirichletCharacter ℂ (2 ^ 3), χ.IsPrimitive → χ 3 = c := by
  have hu : IsUnit (3 : ZMod (2 ^ 3)) := by decide
  have := (lemmaG' (by norm_num) (by norm_num) hu.unit 3 (by simp)).1
  rw [IsUnit.unit_spec] at this
  rw [this, Sp_pp Nat.prime_two (by norm_num)]
  rintro (h | ⟨h, -⟩ | ⟨-, -, h⟩)
  · exact absurd h (by decide)
  · exact absurd h (by norm_num)
  · exact absurd h (by decide)

theorem witness_mod12 : (∃ χ : DirichletCharacter ℂ (3 ^ 1 * 2 ^ 2), χ.IsPrimitive) ∧
    ∀ χ : DirichletCharacter ℂ (3 ^ 1 * 2 ^ 2), χ.IsPrimitive → χ 11 = 1 := by
  have hc : (3 ^ 1).Coprime (2 ^ 2) := by decide
  refine ⟨exists_primitive (by norm_num) (by norm_num), fun χ hχ => ?_⟩
  have hu : IsUnit (11 : ZMod (3 ^ 1 * 2 ^ 2)) := by decide
  have hS : Sp (3 ^ 1 * 2 ^ 2) 11 := (Sp_mul hc (by norm_num) (by norm_num) 11).2
    ⟨(Sp_pp Nat.prime_three one_ne_zero 11).2 (Or.inr (Or.inl ⟨rfl, rfl, by decide⟩)),
     (Sp_pp Nat.prime_two (by norm_num) 11).2 (Or.inr (Or.inr ⟨rfl, le_rfl, by decide⟩))⟩
  have := (lemmaG' (by norm_num) (by norm_num) hu.unit 11 (by simp)).2 hS χ hχ
  rw [IsUnit.unit_spec] at this
  rw [this, tau_mul hc (by norm_num) (by norm_num), tau_pp Nat.prime_three one_ne_zero,
    tau_pp Nat.prime_two (by norm_num), if_neg (by decide), if_neg (by decide)]; norm_num

end Erdos634.LemmaSGprime
end PackMod_15_05

section PackMod_15_06
open scoped Classical

namespace Erdos634.Geometry.Row3

open Real

def IsGridA (α θ₀ : ℝ) (θ : Real.Angle) : Prop :=
  ∃ k j : ℤ, θ = ((θ₀ + (k : ℝ) * α + (j : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle)

theorem isGridA_unique {α θ₀ : ℝ} (hα : Irrational (α / Real.pi)) {θ : Real.Angle} {k j k' j' : ℤ}
    (h : θ = ((θ₀ + (k : ℝ) * α + (j : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle))
    (h' : θ = ((θ₀ + (k' : ℝ) * α + (j' : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle)) :
    k = k' ∧ (4 : ℤ) ∣ (j - j') := by
  have heq : ((θ₀ + (k : ℝ) * α + (j : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle)
           = ((θ₀ + (k' : ℝ) * α + (j' : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle) := h ▸ h'
  rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub] at heq
  obtain ⟨m, hm⟩ := heq
  
  have hm' : (k : ℝ) * α + (j : ℝ) * (Real.pi / 2)
           = (k' : ℝ) * α + (j' : ℝ) * (Real.pi / 2) + (m : ℝ) * (2 * Real.pi) := by
    linarith [hm]
  exact Row3.grid_unique hα k k' j j' m hm'

noncomputable def gridK (α θ₀ : ℝ) (θ : Real.Angle) : ℤ :=
  if h : IsGridA α θ₀ θ then h.choose else 0

noncomputable def gridJ (α θ₀ : ℝ) (θ : Real.Angle) : ℤ :=
  if h : IsGridA α θ₀ θ then h.choose_spec.choose else 0

theorem gridK_gridJ_spec {α θ₀ : ℝ} {θ : Real.Angle} (h : IsGridA α θ₀ θ) :
    θ = ((θ₀ + (gridK α θ₀ θ : ℝ) * α + (gridJ α θ₀ θ : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle) := by
  unfold gridK gridJ
  rw [dif_pos h, dif_pos h]
  exact h.choose_spec.choose_spec

theorem gridK_eq_of_spec {α θ₀ : ℝ} (hα : Irrational (α / Real.pi)) {θ : Real.Angle} {k j : ℤ}
    (h : θ = ((θ₀ + (k : ℝ) * α + (j : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle)) :
    gridK α θ₀ θ = k :=
  ((isGridA_unique hα (gridK_gridJ_spec ⟨k, j, h⟩) h).1)

theorem gridJ_eq_of_spec {α θ₀ : ℝ} (hα : Irrational (α / Real.pi)) {θ : Real.Angle} {k j : ℤ}
    (h : θ = ((θ₀ + (k : ℝ) * α + (j : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle)) :
    (4 : ℤ) ∣ (gridJ α θ₀ θ - j) :=
  ((isGridA_unique hα (gridK_gridJ_spec ⟨k, j, h⟩) h).2)

theorem isGridA_add_pi {α θ₀ : ℝ} {θ : Real.Angle} (h : IsGridA α θ₀ θ) :
    IsGridA α θ₀ (θ + ((Real.pi : ℝ) : Real.Angle)) := by
  obtain ⟨k, j, hk⟩ := h
  refine ⟨k, j + 2, ?_⟩
  rw [hk, ← Real.Angle.coe_add]
  congr 1
  push_cast
  ring

theorem isGridA_of_add_pi {α θ₀ : ℝ} {θ : Real.Angle}
    (h : IsGridA α θ₀ (θ + ((Real.pi : ℝ) : Real.Angle))) : IsGridA α θ₀ θ := by
  have h2 := isGridA_add_pi h
  have hcancel : θ + ((Real.pi : ℝ) : Real.Angle) + ((Real.pi : ℝ) : Real.Angle) = θ := by
    rw [add_assoc, ← Real.Angle.coe_add, show (Real.pi + Real.pi : ℝ) = 2 * Real.pi by ring,
      Real.Angle.coe_two_pi, add_zero]
  rwa [hcancel] at h2

theorem isGridA_add_pi_iff {α θ₀ : ℝ} {θ : Real.Angle} :
    IsGridA α θ₀ (θ + ((Real.pi : ℝ) : Real.Angle)) ↔ IsGridA α θ₀ θ :=
  ⟨isGridA_of_add_pi, isGridA_add_pi⟩

theorem gridK_add_pi {α θ₀ : ℝ} (hα : Irrational (α / Real.pi)) {θ : Real.Angle}
    (h : IsGridA α θ₀ θ) :
    gridK α θ₀ (θ + ((Real.pi : ℝ) : Real.Angle)) = gridK α θ₀ θ := by
  obtain ⟨k, j, hk⟩ := h
  have hspec : θ + ((Real.pi : ℝ) : Real.Angle)
      = ((θ₀ + (k : ℝ) * α + ((j + 2 : ℤ) : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle) := by
    rw [hk, ← Real.Angle.coe_add]; congr 1; push_cast; ring
  rw [gridK_eq_of_spec hα hspec, gridK_eq_of_spec hα hk]

theorem gridJ_add_pi {α θ₀ : ℝ} (hα : Irrational (α / Real.pi)) {θ : Real.Angle}
    (h : IsGridA α θ₀ θ) :
    (4 : ℤ) ∣ (gridJ α θ₀ (θ + ((Real.pi : ℝ) : Real.Angle)) - (gridJ α θ₀ θ + 2)) := by
  obtain ⟨k, j, hk⟩ := h
  have hspec : θ + ((Real.pi : ℝ) : Real.Angle)
      = ((θ₀ + (k : ℝ) * α + ((j + 2 : ℤ) : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle) := by
    rw [hk, ← Real.Angle.coe_add]; congr 1; push_cast; ring
  have hd1 : (4 : ℤ) ∣ (gridJ α θ₀ (θ + ((Real.pi : ℝ) : Real.Angle)) - (j + 2)) :=
    gridJ_eq_of_spec hα hspec
  have hd2 : (4 : ℤ) ∣ (gridJ α θ₀ θ - j) := gridJ_eq_of_spec hα hk
  have : gridJ α θ₀ (θ + ((Real.pi : ℝ) : Real.Angle)) - (gridJ α θ₀ θ + 2)
       = (gridJ α θ₀ (θ + ((Real.pi : ℝ) : Real.Angle)) - (j + 2)) - (gridJ α θ₀ θ - j) := by ring
  rw [this]
  exact dvd_sub hd1 hd2

theorem Complex.I_zpow_eq_of_mod4 {m n : ℤ} (h : (4 : ℤ) ∣ (m - n)) :
    (Complex.I : ℂ) ^ m = Complex.I ^ n := by
  obtain ⟨t, ht⟩ := h
  have : m = n + 4 * t := by omega
  rw [this, zpow_add₀ Complex.I_ne_zero, zpow_mul,
    show ((4:ℤ)) = ((4:ℕ):ℤ) by norm_num, zpow_natCast, Complex.I_pow_four, one_zpow, mul_one]

noncomputable def gaussWeightA (α θ₀ : ℝ) (X : ℤ) (θ : Real.Angle) : ℂ :=
  if h : IsGridA α θ₀ θ then (if gridK α θ₀ θ = X then (Complex.I : ℂ) ^ gridJ α θ₀ θ else 0) else 0

theorem gaussWeightA_odd {α θ₀ : ℝ} (hα : Irrational (α / Real.pi)) (X : ℤ) (θ : Real.Angle) :
    gaussWeightA α θ₀ X (θ + ((Real.pi : ℝ) : Real.Angle)) = - gaussWeightA α θ₀ X θ := by
  unfold gaussWeightA
  by_cases h : IsGridA α θ₀ θ
  · have h2 : IsGridA α θ₀ (θ + ((Real.pi : ℝ) : Real.Angle)) := isGridA_add_pi h
    rw [dif_pos h, dif_pos h2, gridK_add_pi hα h]
    by_cases hX : gridK α θ₀ θ = X
    · rw [if_pos hX, if_pos hX]
      have hj := gridJ_add_pi hα h
      rw [Complex.I_zpow_eq_of_mod4 hj, zpow_add₀ Complex.I_ne_zero]
      norm_cast
      rw [Complex.I_sq]
      ring
    · rw [if_neg hX, if_neg hX, neg_zero]
  · have h2 : ¬ IsGridA α θ₀ (θ + ((Real.pi : ℝ) : Real.Angle)) := fun hc => h (isGridA_of_add_pi hc)
    rw [dif_neg h, dif_neg h2, neg_zero]

noncomputable def gaussWeight (α θ₀ : ℝ) (X : ℤ) (d : Dir) : ℂ :=
  gaussWeightA α θ₀ X d.angle

theorem gaussWeight_odd {α θ₀ : ℝ} (hα : Irrational (α / Real.pi)) (X : ℤ) (d : Dir) :
    gaussWeight α θ₀ X (Dir.neg d) = - gaussWeight α θ₀ X d := by
  unfold gaussWeight
  rw [Dir.angle_neg]
  exact gaussWeightA_odd hα X d.angle

theorem gaussWeight_flux_cancel {α θ₀ : ℝ} (hα : Irrational (α / Real.pi)) (X : ℤ)
    {N : ℕ} (D : Dissection N) :
    ∑ i, (D.tile i).flux (gaussWeight α θ₀ X) = D.target.flux (gaussWeight α θ₀ X) :=
  D.flux_cancel (gaussWeight α θ₀ X) (gaussWeight_odd hα X)

theorem gaussWeight_witness_alpha : Irrational ((Real.sqrt 2 * Real.pi) / Real.pi) :=
  Row3.grid_unique_witness

theorem isGridA_self (α θ₀ : ℝ) : IsGridA α θ₀ (θ₀ : Real.Angle) := by
  refine ⟨0, 0, ?_⟩
  norm_num

theorem gaussWeightA_witness :
    gaussWeightA (Real.sqrt 2 * Real.pi) 0 0 (0 : Real.Angle) = 1 := by
  have hg : IsGridA (Real.sqrt 2 * Real.pi) 0 (0 : Real.Angle) := by
    refine ⟨0, 0, ?_⟩; norm_num
  have hα := gaussWeight_witness_alpha
  unfold gaussWeightA
  rw [dif_pos hg]
  have hk : gridK (Real.sqrt 2 * Real.pi) 0 (0 : Real.Angle) = 0 :=
    gridK_eq_of_spec hα (k := 0) (j := 0) (by norm_num)
  have hj : (4:ℤ) ∣ (gridJ (Real.sqrt 2 * Real.pi) 0 (0 : Real.Angle) - 0) :=
    gridJ_eq_of_spec hα (k := 0) (j := 0) (by norm_num)
  rw [if_pos hk]
  obtain ⟨t, ht⟩ := hj
  have : gridJ (Real.sqrt 2 * Real.pi) 0 (0 : Real.Angle) = 4 * t := by omega
  rw [this, zpow_mul, show ((4:ℤ)) = ((4:ℕ):ℤ) by norm_num, zpow_natCast, Complex.I_pow_four,
    one_zpow]

theorem gaussWeightA_odd_witness :
    gaussWeightA (Real.sqrt 2 * Real.pi) 0 0 ((Real.pi : ℝ) : Real.Angle) = -1 := by
  have hα := gaussWeight_witness_alpha
  have h0 : gaussWeightA (Real.sqrt 2 * Real.pi) 0 0 ((0:Real.Angle) + ((Real.pi:ℝ):Real.Angle))
      = - gaussWeightA (Real.sqrt 2 * Real.pi) 0 0 (0 : Real.Angle) :=
    gaussWeightA_odd hα 0 0
  rwa [zero_add, gaussWeightA_witness] at h0

end Erdos634.Geometry.Row3
end PackMod_15_06

section PackMod_15_07
open scoped Classical

namespace Erdos634.Geometry

def Tri.TwoAlphaData (T : Tri) (α a b c : ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3),
    T.angleAt (σ 0) = α ∧ T.oppLen (σ 0) = a ∧
    T.angleAt (σ 1) = Real.pi - 3 * α ∧ T.oppLen (σ 1) = b ∧
    T.angleAt (σ 2) = 2 * α ∧ T.oppLen (σ 2) = c

theorem Tri.twoAlpha_angles_mem {T : Tri} {α a b c : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.TwoAlphaData α a b c) (b' : ZMod 2) :
    ∀ j, ((T.angleAt j : ℝ) : Real.Angle) ∈ (GridChar.rank2 α hα b' 0).L := by
  obtain ⟨σ, h0, -, h1, -, h2, -⟩ := h
  intro j
  obtain ⟨k, rfl⟩ := σ.surjective j
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl
  · rw [h0, show ((α : ℝ) : Real.Angle)
        = ((((0 : ℤ) : ℝ) * Real.pi + ((1 : ℤ) : ℝ) * α : ℝ) : Real.Angle) by
      congr 1; push_cast; ring]
    exact GridChar.rank2_mem _ _ _ _ _ _
  · rw [h1, show ((Real.pi - 3 * α : ℝ) : Real.Angle)
        = ((((1 : ℤ) : ℝ) * Real.pi + ((-3 : ℤ) : ℝ) * α : ℝ) : Real.Angle) by
      congr 1; push_cast; ring]
    exact GridChar.rank2_mem _ _ _ _ _ _
  · rw [h2, show ((2 * α : ℝ) : Real.Angle)
        = ((((0 : ℤ) : ℝ) * Real.pi + ((2 : ℤ) : ℝ) * α : ℝ) : Real.Angle) by
      congr 1; push_cast; ring]
    exact GridChar.rank2_mem _ _ _ _ _ _

theorem twoAlpha_tileValue (T : Tri) {α a b c : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.TwoAlphaData α a b c) (b' : ZMod 2) :
    (GridChar.rank2 α hα b' 0).tileValue T
      = (if ((1 : ℤ) : ZMod 2) + b' * ((-1 : ℤ) : ZMod 2) = 0 then 1 else -1) * a
        + (if ((0 : ℤ) : ZMod 2) + b' * ((3 : ℤ) : ZMod 2) = 0 then 1 else -1) * b
        + (if ((1 : ℤ) : ZMod 2) + b' * ((-2 : ℤ) : ZMod 2) = 0 then 1 else -1) * c := by
  obtain ⟨σ, h0, o0, h1, o1, h2, o2⟩ := h
  unfold GridChar.tileValue
  rw [← Equiv.sum_comp σ (fun j => (GridChar.rank2 α hα b' 0).chi
      ((Real.pi - T.angleAt j : ℝ) : Real.Angle) * T.oppLen j), Fin.sum_univ_three]
  rw [h0, o0, h1, o1, h2, o2,
    show Real.pi - α = ((1 : ℤ) : ℝ) * Real.pi + ((-1 : ℤ) : ℝ) * α by push_cast; ring,
    show Real.pi - (Real.pi - 3 * α) = ((0 : ℤ) : ℝ) * Real.pi + ((3 : ℤ) : ℝ) * α by
      push_cast; ring,
    show Real.pi - 2 * α = ((1 : ℤ) : ℝ) * Real.pi + ((-2 : ℤ) : ℝ) * α by push_cast; ring,
    GridChar.rank2_chi, GridChar.rank2_chi, GridChar.rank2_chi]

theorem Row4.flux_signs {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoAlphaData α a b c) :
    ∃ S₁ S₂ : ℤ, (2 : ℤ) ∣ S₁ - N ∧ (2 : ℤ) ∣ S₂ - N ∧ |S₁| ≤ N ∧ |S₂| ≤ N ∧
      D.target.flux (GridChar.rank2 α hα 0 0).weight = (S₁ : ℝ) * (a + c - b) ∧
      D.target.flux (GridChar.rank2 α hα 1 0).weight = (S₂ : ℝ) * (b + c - a) := by
  obtain ⟨S, hS2, hSN, hSf⟩ := D.target_flux_signs (GridChar.rank2 α hα 0 0)
    (GridChar.rank2_sq _ _ _ _) (D.model.twoAlpha_angles_mem hα h 0)
  obtain ⟨S', hS2', hSN', hSf'⟩ := D.target_flux_signs (GridChar.rank2 α hα 1 0)
    (GridChar.rank2_sq _ _ _ _) (D.model.twoAlpha_angles_mem hα h 1)
  have hK1 : (GridChar.rank2 α hα 0 0).tileValue D.model = -(a + c - b) := by
    rw [twoAlpha_tileValue D.model hα h 0, if_neg (by decide), if_pos (by decide),
      if_neg (by decide)]
    ring
  have hK2 : (GridChar.rank2 α hα 1 0).tileValue D.model = -(b + c - a) := by
    rw [twoAlpha_tileValue D.model hα h 1, if_pos (by decide), if_neg (by decide),
      if_neg (by decide)]
    ring
  refine ⟨-S, -S', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show -S - (N : ℤ) = -(S - N) - 2 * N by ring]
    exact dvd_sub (dvd_neg.mpr hS2) (dvd_mul_right 2 _)
  · rw [show -S' - (N : ℤ) = -(S' - N) - 2 * N by ring]
    exact dvd_sub (dvd_neg.mpr hS2') (dvd_mul_right 2 _)
  · rw [abs_neg]; exact hSN
  · rw [abs_neg]; exact hSN'
  · rw [hSf, hK1]; push_cast; ring
  · rw [hSf', hK2]; push_cast; ring

theorem Row4.invariants {N : ℕ} (D : CongruentDissection N) {α a b c X Y : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoAlphaData α a b c)
    (hA : D.target.angleAt 0 = α) (hB : D.target.angleAt 1 = α)
    (hX : D.target.oppLen 0 = X ∧ D.target.oppLen 1 = X) (hY : D.target.oppLen 2 = Y) :
    ∃ S₁ S₂ : ℤ, (2 : ℤ) ∣ S₁ - N ∧ (2 : ℤ) ∣ S₂ - N ∧ |S₁| ≤ N ∧ |S₂| ≤ N ∧
      Y - 2 * X = (S₁ : ℝ) * (a + c - b) ∧ Y + 2 * X = (S₂ : ℝ) * (b + c - a) := by
  obtain ⟨S₁, S₂, h1, h2, h3, h4, hf1, hf2⟩ := Row4.flux_signs D hα h
  have hC : D.target.angleAt 2 = Real.pi - 2 * α := by
    have hs := D.target.angleAt_sum; rw [hA, hB] at hs; linarith
  have hT : ∀ b' : ZMod 2, ∀ k, ((D.target.angleAt k : ℝ) : Real.Angle)
      ∈ (GridChar.rank2 α hα b' 0).L := by
    intro b' k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · rw [hA, show ((α : ℝ) : Real.Angle)
          = ((((0 : ℤ) : ℝ) * Real.pi + ((1 : ℤ) : ℝ) * α : ℝ) : Real.Angle) by
        congr 1; push_cast; ring]
      exact GridChar.rank2_mem _ _ _ _ _ _
    · rw [hB, show ((α : ℝ) : Real.Angle)
          = ((((0 : ℤ) : ℝ) * Real.pi + ((1 : ℤ) : ℝ) * α : ℝ) : Real.Angle) by
        congr 1; push_cast; ring]
      exact GridChar.rank2_mem _ _ _ _ _ _
    · rw [hC, show ((Real.pi - 2 * α : ℝ) : Real.Angle)
          = ((((1 : ℤ) : ℝ) * Real.pi + ((-2 : ℤ) : ℝ) * α : ℝ) : Real.Angle) by
        congr 1; push_cast; ring]
      exact GridChar.rank2_mem _ _ _ _ _ _
  have hKT : ∀ b' : ZMod 2, (GridChar.rank2 α hα b' 0).tileValue D.target
      = (if ((1 : ℤ) : ZMod 2) + b' * ((-1 : ℤ) : ZMod 2) = 0 then 1 else -1) * X
        + (if ((1 : ℤ) : ZMod 2) + b' * ((-1 : ℤ) : ZMod 2) = 0 then 1 else -1) * X
        + (if ((0 : ℤ) : ZMod 2) + b' * ((2 : ℤ) : ZMod 2) = 0 then 1 else -1) * Y := by
    intro b'
    unfold GridChar.tileValue
    rw [Fin.sum_univ_three, hA, hB, hC, hX.1, hX.2, hY,
      show Real.pi - α = ((1 : ℤ) : ℝ) * Real.pi + ((-1 : ℤ) : ℝ) * α by push_cast; ring,
      show Real.pi - (Real.pi - 2 * α) = ((0 : ℤ) : ℝ) * Real.pi + ((2 : ℤ) : ℝ) * α by
        push_cast; ring,
      GridChar.rank2_chi, GridChar.rank2_chi]
  have hK1 : (GridChar.rank2 α hα 0 0).tileValue D.target = Y - 2 * X := by
    rw [hKT, if_neg (by decide), if_pos (by decide)]; ring
  have hK2 : (GridChar.rank2 α hα 1 0).tileValue D.target = Y + 2 * X := by
    rw [hKT, if_pos (by decide), if_pos (by decide)]; ring
  have p1 := D.target.flux_grid_pm _ (GridChar.rank2_sq α hα 0 0) (hT 0)
  have p2 := D.target.flux_grid_pm _ (GridChar.rank2_sq α hα 1 0) (hT 1)
  rw [hK1, hf1] at p1
  rw [hK2, hf2] at p2
  have hneg : ∀ S : ℤ, (2 : ℤ) ∣ S - N → (2 : ℤ) ∣ -S - N := fun S hS => by
    rw [show -S - (N : ℤ) = -(S - N) - 2 * N by ring]
    exact dvd_sub (dvd_neg.mpr hS) (dvd_mul_right 2 _)
  rcases p1 with e1 | e1 <;> rcases p2 with e2 | e2
  · exact ⟨S₁, S₂, h1, h2, h3, h4, e1.symm, e2.symm⟩
  · exact ⟨S₁, -S₂, h1, hneg _ h2, h3, by rw [abs_neg]; exact h4, e1.symm,
      by push_cast; linarith⟩
  · exact ⟨-S₁, S₂, hneg _ h1, h2, by rw [abs_neg]; exact h3, h4, by push_cast; linarith,
      e2.symm⟩
  · exact ⟨-S₁, -S₂, hneg _ h1, hneg _ h2, by rw [abs_neg]; exact h3, by rw [abs_neg]; exact h4,
      by push_cast; linarith, by push_cast; linarith⟩

end Erdos634.Geometry
end PackMod_15_07

section PackMod_15_08
open scoped Classical

namespace Erdos634.Geometry

theorem exists_zmod2_char {A : Type*} [AddCommGroup A] (x : A) (hx : ∀ y : A, x ≠ 2 • y) :
    ∃ χ : A →+ ZMod 2, χ x = 1 := by
  let H : AddSubgroup A := (nsmulAddMonoidHom 2 : A →+ A).range
  have hH : ∀ z : A, 2 • z ∈ H := fun z => AddMonoidHom.mem_range.mpr ⟨z, rfl⟩
  letI : Module (ZMod 2) (A ⧸ H) := QuotientAddGroup.zmodModule hH
  have hq : (QuotientAddGroup.mk x : A ⧸ H) ≠ 0 := by
    intro h
    rw [QuotientAddGroup.eq_zero_iff] at h
    obtain ⟨z, hz⟩ := AddMonoidHom.mem_range.mp h
    exact hx z hz.symm
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hq
  exact ⟨f.toAddMonoidHom.comp (QuotientAddGroup.mk' H), hf⟩

theorem Tri.range_pts_eq' (T : Tri) (j : Fin 3) :
    Set.range T.pts = {T.pts (j + 1), T.pts j, T.pts (j + 2)} := by
  have hfin : ∀ a b : Fin 3, a = b ∨ a = b + 1 ∨ a = b + 2 := by decide
  have hfin' : ∀ i : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 2 := fun i => hfin i j
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    rcases hfin' i with rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨j + 1, rfl⟩
    · exact ⟨j, rfl⟩
    · exact ⟨j + 2, rfl⟩

theorem Tri.strict_triangle' (T : Tri) (j : Fin 3) :
    dist (T.pts (j + 1)) (T.pts (j + 2))
      < dist (T.pts (j + 1)) (T.pts j) + dist (T.pts j) (T.pts (j + 2)) := by
  rcases lt_or_eq_of_le (dist_triangle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))) with h | h
  · exact h
  · exfalso
    have hw : Wbtw ℝ (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) :=
      dist_add_dist_eq_iff.mp h.symm
    have hcol : Collinear ℝ (Set.range T.pts) := by
      rw [T.range_pts_eq' j]; exact hw.collinear
    exact (affineIndependent_iff_not_collinear.mp T.indep) hcol

theorem GridChar.tileValue_ne_zero (G : GridChar ℝ) (hsq : ∀ l ∈ G.L, G.chi l * G.chi l = 1)
    (T : Tri) (h : ∀ k, ((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) : G.tileValue T ≠ 0 := by
  unfold GridChar.tileValue Tri.oppLen
  rw [Fin.sum_univ_three]
  simp only [show (0:Fin 3) + 1 = 1 from rfl, show (0:Fin 3) + 2 = 2 from rfl,
    show (1:Fin 3) + 1 = 2 from rfl, show (1:Fin 3) + 2 = 0 from rfl,
    show (2:Fin 3) + 1 = 0 from rfl, show (2:Fin 3) + 2 = 1 from rfl]
  have s0 := T.strict_triangle' 0
  have s1 := T.strict_triangle' 1
  have s2 := T.strict_triangle' 2
  simp only [show (0:Fin 3) + 1 = 1 from rfl, show (0:Fin 3) + 2 = 2 from rfl,
    show (1:Fin 3) + 1 = 2 from rfl, show (1:Fin 3) + 2 = 0 from rfl,
    show (2:Fin 3) + 1 = 0 from rfl, show (2:Fin 3) + 2 = 1 from rfl] at s0 s1 s2
  have c01 := dist_comm (T.pts 0) (T.pts 1)
  have c12 := dist_comm (T.pts 1) (T.pts 2)
  have c20 := dist_comm (T.pts 2) (T.pts 0)
  rcases mul_self_eq_one_iff.mp (hsq _ (T.pi_sub_angleAt_mem G h 0)) with e0 | e0 <;>
  rcases mul_self_eq_one_iff.mp (hsq _ (T.pi_sub_angleAt_mem G h 1)) with e1 | e1 <;>
  rcases mul_self_eq_one_iff.mp (hsq _ (T.pi_sub_angleAt_mem G h 2)) with e2 | e2 <;>
  · rw [e0, e1, e2]
    intro hz
    linarith

theorem Row2.lemmaW {N : ℕ} (D : CongruentDissection N) (μ : ℝ)
    (hsim : ∀ k, D.target.angleAt k = D.model.angleAt k
      ∧ D.target.oppLen k = μ * D.model.oppLen k)
    (hπ : ∀ y ∈ AddSubgroup.closure ({D.model.angleAt 0, D.model.angleAt 1, Real.pi} : Set ℝ),
      Real.pi ≠ 2 * y) :
    ∃ S : ℤ, μ = S ∧ (2 : ℤ) ∣ S - N := by
  set Λ := AddSubgroup.closure ({D.model.angleAt 0, D.model.angleAt 1, Real.pi} : Set ℝ) with hΛ
  have hπΛ : Real.pi ∈ Λ := AddSubgroup.subset_closure (by simp)
  have h0Λ : D.model.angleAt 0 ∈ Λ := AddSubgroup.subset_closure (by simp)
  have h1Λ : D.model.angleAt 1 ∈ Λ := AddSubgroup.subset_closure (by simp)
  have h2Λ : D.model.angleAt 2 ∈ Λ := by
    have hs := D.model.angleAt_sum
    have e : D.model.angleAt 2 = Real.pi - D.model.angleAt 0 - D.model.angleAt 1 := by linarith
    rw [e]
    exact Λ.sub_mem (Λ.sub_mem hπΛ h0Λ) h1Λ
  let x₀ : Λ := ⟨Real.pi, hπΛ⟩
  have hx : ∀ y : Λ, x₀ ≠ 2 • y := by
    intro y hy
    have h1 : ((x₀ : Λ) : ℝ) = ((2 • y : Λ) : ℝ) := congrArg Subtype.val hy
    have h2 : Real.pi = 2 * (y : ℝ) := by
      rw [show ((x₀ : Λ) : ℝ) = Real.pi from rfl, AddSubgroup.coe_nsmul, nsmul_eq_mul] at h1
      exact_mod_cast h1
    exact hπ y y.2 h2
  obtain ⟨χ, hχ⟩ := exists_zmod2_char x₀ hx
  let φ : Λ →+ Real.Angle := Real.Angle.coeHom.comp Λ.subtype
  have hφ : ∀ a : Λ, φ a = ((a : ℝ) : Real.Angle) := fun a => rfl
  have hker : ∀ a, φ a = 0 → χ a = 0 := by
    intro a ha
    rw [hφ, Real.Angle.coe_eq_zero_iff] at ha
    obtain ⟨m, hm⟩ := ha
    have hsplit : a = 2 • (m • x₀) := by
      apply Subtype.ext
      rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zsmul, ← hm]
      show m • (2 * Real.pi) = 2 • (m • Real.pi)
      rw [zsmul_eq_mul, zsmul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    rw [hsplit, map_nsmul, two_nsmul]
    exact CharTwo.add_self_eq_zero _
  let G : GridChar ℝ := GridChar.ofHom φ χ hker x₀ rfl hχ 0
  have hsq : ∀ l ∈ G.L, G.chi l * G.chi l = 1 := GridChar.ofHom_sq φ χ hker x₀ rfl hχ 0
  have hmemL : ∀ θ ∈ Λ, ((θ : ℝ) : Real.Angle) ∈ G.L := fun θ hθ =>
    AddMonoidHom.mem_range.mpr ⟨⟨θ, hθ⟩, rfl⟩
  have hmodel : ∀ k, ((D.model.angleAt k : ℝ) : Real.Angle) ∈ G.L := by
    intro k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl
    · exact hmemL _ h0Λ
    · exact hmemL _ h1Λ
    · exact hmemL _ h2Λ
  have htarget : ∀ k, ((D.target.angleAt k : ℝ) : Real.Angle) ∈ G.L := fun k => by
    rw [(hsim k).1]; exact hmodel k
  obtain ⟨S, hS2, -, hSf⟩ := D.target_flux_signs G hsq hmodel
  have hKt : G.tileValue D.target = μ * G.tileValue D.model := by
    unfold GridChar.tileValue
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [(hsim k).1, (hsim k).2]
    ring
  have hK0 := G.tileValue_ne_zero hsq D.model hmodel
  rcases D.target.flux_grid_pm G hsq htarget with h1 | h1
  · refine ⟨S, ?_, hS2⟩
    rw [hSf, hKt] at h1
    exact (mul_right_cancel₀ hK0 h1).symm
  · refine ⟨-S, ?_, ?_⟩
    · rw [hSf, hKt] at h1
      have h3 : ((S : ℝ) + μ) * G.tileValue D.model = 0 := by linear_combination h1
      have h4 := (mul_eq_zero.mp h3).resolve_right hK0
      push_cast
      linarith
    · rw [show -S - (N : ℤ) = -(S - N) - 2 * N by ring]
      exact dvd_sub (dvd_neg.mpr hS2) (dvd_mul_right 2 _)

end Erdos634.Geometry
end PackMod_15_08

section PackMod_15_09
open MeasureTheory Set MvPolynomial

namespace Erdos634.KMoment

open Erdos634.Geometry

variable {ι : Type*} [Fintype ι] {U : ι → Set Plane} (c : ι → ℝ)

noncomputable def comb (U : ι → Set Plane) (x : Plane) : ℝ := ∑ k, c k * (U k).indicator 1 x

theorem mul_comb (h : Plane → ℝ) (x : Plane) :
    h x * comb c U x = ∑ k, c k * (U k).indicator h x := by
  rw [comb, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  by_cases hx : x ∈ U k
  · simp [indicator_of_mem hx]; ring
  · simp [indicator_of_notMem hx]

theorem integrable_mul_comb (hU : ∀ k, IsCompact (U k)) {h : Plane → ℝ} (hh : Continuous h) :
    Integrable (fun x => h x * comb c U x) := by
  simp_rw [mul_comb]
  refine integrable_finsetSum _ (fun k _ => ?_)
  exact ((integrable_indicator_iff (hU k).measurableSet).mpr
    (hh.continuousOn.integrableOn_compact (hU k))).const_mul _

theorem integral_mul_comb (hU : ∀ k, IsCompact (U k)) {h : Plane → ℝ} (hh : Continuous h) :
    ∫ x, h x * comb c U x = ∑ k, c k * ∫ x in U k, h x := by
  simp_rw [mul_comb]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [integral_const_mul, integral_indicator (hU k).measurableSet]
  · intro k _
    exact ((integrable_indicator_iff (hU k).measurableSet).mpr
      (hh.continuousOn.integrableOn_compact (hU k))).const_mul _

theorem cont_coord (v : Fin 2) : Continuous (fun x : Plane => x v) := PiLp.continuous_apply 2 _ v

theorem cont_eval (P : MvPolynomial (Fin 2) ℝ) : Continuous (fun x : Plane => eval (fun v => x v) P) := by
  simp_rw [eval_eq', Fin.prod_univ_two]
  exact continuous_finsetSum _ (fun m _ => continuous_const.mul
    (((cont_coord 0).pow _).mul ((cont_coord 1).pow _)))

theorem poly_moment (hU : ∀ k, IsCompact (U k))
    (hmom : ∀ i j : ℕ, ∑ k, c k * ∫ x in U k, (x 0) ^ i * (x 1) ^ j = 0)
    (P : MvPolynomial (Fin 2) ℝ) : ∫ x, eval (fun v => x v) P * comb c U x = 0 := by
  rw [integral_mul_comb c hU (cont_eval P)]
  simp_rw [eval_eq', Fin.prod_univ_two]
  have : ∀ k, ∫ x in U k, ∑ m ∈ P.support, P.coeff m * ((x 0) ^ m 0 * (x 1) ^ m 1)
      = ∑ m ∈ P.support, P.coeff m * ∫ x in U k, (x 0) ^ m 0 * (x 1) ^ m 1 := by
    intro k
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · intro m _
      exact (continuous_const.mul (((cont_coord 0).pow _).mul ((cont_coord 1).pow _))).continuousOn
        |>.integrableOn_compact (hU k)
  simp_rw [this, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun m _ => ?_)
  have h := hmom (m 0) (m 1)
  calc ∑ k, c k * (P.coeff m * ∫ x in U k, (x 0) ^ m 0 * (x 1) ^ m 1)
      = P.coeff m * ∑ k, c k * ∫ x in U k, (x 0) ^ m 0 * (x 1) ^ m 1 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
    _ = 0 := by rw [h, mul_zero]

section SW

variable (R : ℝ)

noncomputable abbrev Kb := Metric.closedBall (0 : Plane) R

instance : CompactSpace (Kb R) := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R)

def crd (v : Fin 2) : C(Kb R, ℝ) := ⟨fun x => (x : Plane) v, (cont_coord v).comp continuous_subtype_val⟩

noncomputable def polyA : Subalgebra ℝ C(Kb R, ℝ) := (aeval (crd R)).range

theorem aeval_apply (P : MvPolynomial (Fin 2) ℝ) (x : Kb R) :
    (aeval (crd R) P) x = eval (fun v => (x : Plane) v) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp => simp [hp, crd]

theorem polyA_sep : (polyA R).SeparatesPoints := by
  intro x y hxy
  have : ∃ v, (x : Plane) v ≠ (y : Plane) v := by
    by_contra h; push Not at h
    exact hxy (Subtype.ext (PiLp.ext h))
  obtain ⟨v, hv⟩ := this
  exact ⟨crd R v, ⟨crd R v, ⟨X v, by simp⟩, rfl⟩, hv⟩

end SW

theorem ae_zero_of_moments (hU : ∀ k, IsCompact (U k))
    (hmom : ∀ i j : ℕ, ∑ k, c k * ∫ x in U k, (x 0) ^ i * (x 1) ^ j = 0) :
    ∀ᵐ x, comb c U x = 0 := by
  have hint : Integrable (comb c U) := by
    have := integrable_mul_comb c hU (h := fun _ => (1 : ℝ)) continuous_const
    simpa using this
  obtain ⟨R, hR⟩ := (isCompact_iUnion hU).isBounded.subset_closedBall (0 : Plane)
  have hsupp : ∀ x, x ∉ Metric.closedBall (0 : Plane) R → comb c U x = 0 := by
    intro x hx
    refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [indicator_of_notMem (fun h => hx (hR (mem_iUnion.mpr ⟨k, h⟩))), mul_zero]
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hint.locallyIntegrable
  intro g hg _
  have hgc : Continuous g := hg.continuous
  simp only [smul_eq_mul]
  set C := ∫ x, |comb c U x|
  have key : ∀ ε > 0, |∫ x, g x * comb c U x| ≤ ε * C := by
    intro ε hε
    let gK : C(Kb R, ℝ) := ⟨fun x => g x, hgc.comp continuous_subtype_val⟩
    obtain ⟨⟨p, hpA⟩, hp⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints (polyA R)
        (polyA_sep R) gK ε hε
    obtain ⟨P, rfl⟩ := hpA
    have hP := poly_moment c hU hmom P
    have hdiff : ∫ x, g x * comb c U x
        = ∫ x, (g x - eval (fun v => x v) P) * comb c U x := by
      simp_rw [sub_mul]
      rw [integral_sub (integrable_mul_comb c hU hgc) (integrable_mul_comb c hU (cont_eval P)), hP,
        sub_zero]
    rw [hdiff, ← Real.norm_eq_abs]
    have hb : ∀ x, ‖(g x - eval (fun v => x v) P) * comb c U x‖ ≤ ε * |comb c U x| := by
      intro x
      by_cases hx : x ∈ Metric.closedBall (0 : Plane) R
      · rw [norm_mul, Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        have h1 := ContinuousMap.norm_coe_le_norm ((aeval (crd R)) P - gK) ⟨x, hx⟩
        rw [ContinuousMap.sub_apply, aeval_apply, Real.norm_eq_abs] at h1
        have h2 : |g x - eval (fun v => x v) P| = |eval (fun v => x v) P - g x| := abs_sub_comm _ _
        rw [h2]; exact (h1.trans hp.le)
      · rw [hsupp x hx]; simp
    calc ‖∫ x, (g x - eval (fun v => x v) P) * comb c U x‖
        ≤ ∫ x, ε * |comb c U x| :=
          norm_integral_le_of_norm_le (hint.abs.const_mul ε) (Filter.Eventually.of_forall hb)
      _ = ε * C := integral_const_mul _ _
  have hC : 0 ≤ C := integral_nonneg (fun x => abs_nonneg _)
  have : |∫ x, g x * comb c U x| ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro δ hδ
    have := key (δ / (C + 1)) (div_pos hδ (by linarith))
    calc _ ≤ δ / (C + 1) * C := this
      _ ≤ 0 + δ := by
        rw [zero_add, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith
  exact abs_nonpos_iff.mp this

end Erdos634.KMoment
end PackMod_15_09

section PackMod_15_10
namespace Erdos634.ChordChartPlanar

open Erdos634.Geometry Erdos634.CertCoord

theorem mkPt_coords (q : Plane) : mkPt (q 0) (q 1) = q := by
  refine PiLp.ext ?_
  intro i
  fin_cases i <;> simp

theorem continuous_det3_fst (x₁ y₁ x₂ y₂ : ℝ) :
    Continuous fun q : Plane => det3 (q 0) (q 1) x₁ y₁ x₂ y₂ := by
  have h0 : Continuous fun q : Plane => q 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous
  have h1 : Continuous fun q : Plane => q 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous
  simp only [det3]
  fun_prop

theorem continuous_det3_mid (x₀ y₀ x₂ y₂ : ℝ) :
    Continuous fun q : Plane => det3 x₀ y₀ (q 0) (q 1) x₂ y₂ := by
  have h0 : Continuous fun q : Plane => q 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous
  have h1 : Continuous fun q : Plane => q 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous
  simp only [det3]
  fun_prop

theorem continuous_det3_snd (x₀ y₀ x₁ y₁ : ℝ) :
    Continuous fun q : Plane => det3 x₀ y₀ x₁ y₁ (q 0) (q 1) := by
  have h0 : Continuous fun q : Plane => q 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous
  have h1 : Continuous fun q : Plane => q 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous
  simp only [det3]
  fun_prop

theorem mem_interior_carrier_of_dets_pos {x₀ y₀ x₁ y₁ x₂ y₂ a b : ℝ}
    (hD : 0 < det3 x₀ y₀ x₁ y₁ x₂ y₂)
    (h₀ : 0 < det3 a b x₁ y₁ x₂ y₂)
    (h₁ : 0 < det3 x₀ y₀ a b x₂ y₂)
    (h₂ : 0 < det3 x₀ y₀ x₁ y₁ a b) :
    mkPt a b ∈ interior (mkTri x₀ y₀ x₁ y₁ x₂ y₂ hD.ne').carrier := by
  set S : Set Plane :=
      ({q : Plane | 0 < det3 (q 0) (q 1) x₁ y₁ x₂ y₂} ∩
       {q : Plane | 0 < det3 x₀ y₀ (q 0) (q 1) x₂ y₂}) ∩
      {q : Plane | 0 < det3 x₀ y₀ x₁ y₁ (q 0) (q 1)} with hS
  have hopen : IsOpen S := by
    have e₀ : IsOpen {q : Plane | 0 < det3 (q 0) (q 1) x₁ y₁ x₂ y₂} :=
      isOpen_lt continuous_const (continuous_det3_fst x₁ y₁ x₂ y₂)
    have e₁ : IsOpen {q : Plane | 0 < det3 x₀ y₀ (q 0) (q 1) x₂ y₂} :=
      isOpen_lt continuous_const (continuous_det3_mid x₀ y₀ x₂ y₂)
    have e₂ : IsOpen {q : Plane | 0 < det3 x₀ y₀ x₁ y₁ (q 0) (q 1)} :=
      isOpen_lt continuous_const (continuous_det3_snd x₀ y₀ x₁ y₁)
    exact (e₀.inter e₁).inter e₂
  have hsub : S ⊆ (mkTri x₀ y₀ x₁ y₁ x₂ y₂ hD.ne').carrier := by
    rintro q ⟨⟨k₀, k₁⟩, k₂⟩
    have := mem_carrier_of_dets (a := q 0) (b := q 1) hD k₀.le k₁.le k₂.le
    rwa [mkPt_coords q] at this
  refine interior_maximal hsub hopen ?_
  exact ⟨⟨by simpa using h₀, by simpa using h₁⟩, by simpa using h₂⟩

theorem vertical_mem_interior_right (p qx qy μ : ℝ) (hp : 0 < p) (hqx : qx < 0) (_hqy : 0 < qy)
    (hμ : 0 < μ) (hsmall : μ * (p - qx) < p * qy)
    (hD : 0 < det3 0 0 p 0 qx qy) :
    mkPt 0 μ ∈ interior (mkTri 0 0 p 0 qx qy hD.ne').carrier := by
  refine mem_interior_carrier_of_dets_pos hD ?_ ?_ ?_
  · simp only [det3]; nlinarith
  · simp only [det3]; nlinarith
  · simp only [det3]; nlinarith

theorem vertical_mem_interior_left (p qx qy μ : ℝ) (hp : p < 0) (hqx : 0 < qx) (_hqy : 0 < qy)
    (hμ : 0 < μ) (hsmall : μ * (qx - p) < -p * qy)
    (hD : 0 < det3 0 0 qx qy p 0) :
    mkPt 0 μ ∈ interior (mkTri 0 0 qx qy p 0 hD.ne').carrier := by
  refine mem_interior_carrier_of_dets_pos hD ?_ ?_ ?_
  · simp only [det3]; nlinarith
  · simp only [det3]; nlinarith
  · simp only [det3]; nlinarith

theorem exists_small_scale (d₁ d₂ n₁ n₂ : ℝ) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    ∃ μ : ℝ, 0 < μ ∧ μ * d₁ < n₁ ∧ μ * d₂ < n₂ := by
  have q₁ : 0 < n₁ / d₁ := div_pos hn₁ hd₁
  have q₂ : 0 < n₂ / d₂ := div_pos hn₂ hd₂
  set μ : ℝ := min (n₁ / d₁) (n₂ / d₂) / 2 with hμdef
  have hmin : 0 < min (n₁ / d₁) (n₂ / d₂) := lt_min q₁ q₂
  refine ⟨μ, by simpa [hμdef] using half_pos hmin, ?_, ?_⟩
  · have h1 : μ ≤ (n₁ / d₁) / 2 := by
      have := min_le_left (n₁ / d₁) (n₂ / d₂); simp only [hμdef]; linarith
    have h2 : μ * d₁ ≤ ((n₁ / d₁) / 2) * d₁ := mul_le_mul_of_nonneg_right h1 hd₁.le
    have h3 : ((n₁ / d₁) / 2) * d₁ = n₁ / 2 := by field_simp
    rw [h3] at h2; linarith
  · have h1 : μ ≤ (n₂ / d₂) / 2 := by
      have := min_le_right (n₁ / d₁) (n₂ / d₂); simp only [hμdef]; linarith
    have h2 : μ * d₂ ≤ ((n₂ / d₂) / 2) * d₂ := mul_le_mul_of_nonneg_right h1 hd₂.le
    have h3 : ((n₂ / d₂) / 2) * d₂ = n₂ / 2 := by field_simp
    rw [h3] at h2; linarith

theorem interiors_meet_at_shared_foot
    (p₁ qx₁ qy₁ p₂ qx₂ qy₂ : ℝ)
    (hp₁ : p₁ < 0) (hqx₁ : 0 < qx₁) (hqy₁ : 0 < qy₁)
    (hp₂ : 0 < p₂) (hqx₂ : qx₂ < 0) (hqy₂ : 0 < qy₂)
    (hD₁ : 0 < det3 0 0 qx₁ qy₁ p₁ 0) (hD₂ : 0 < det3 0 0 p₂ 0 qx₂ qy₂) :
    ∃ z : Plane,
      z ∈ interior (mkTri 0 0 qx₁ qy₁ p₁ 0 hD₁.ne').carrier ∧
      z ∈ interior (mkTri 0 0 p₂ 0 qx₂ qy₂ hD₂.ne').carrier := by
  obtain ⟨μ, hμ, hs₁, hs₂⟩ :=
    exists_small_scale (qx₁ - p₁) (p₂ - qx₂) (-p₁ * qy₁) (p₂ * qy₂)
      (by linarith) (by linarith) (by nlinarith) (by nlinarith)
  exact ⟨mkPt 0 μ,
    vertical_mem_interior_left p₁ qx₁ qy₁ μ hp₁ hqx₁ hqy₁ hμ hs₁ hD₁,
    vertical_mem_interior_right p₂ qx₂ qy₂ μ hp₂ hqx₂ hqy₂ hμ hs₂ hD₂⟩

theorem member_signs (e f xu xr : ℝ) (he : 0 < e) (hef : e < f)
    (hu : e * f < xu) (hr : xr < 0) :
    -(e * f) < 0 ∧ 0 < -(e * f) + xu ∧ 0 < e * f ∧ xr < 0 := by
  have hf : 0 < f := lt_trans he hef
  exact ⟨by nlinarith, by linarith, mul_pos he hf, hr⟩

theorem member_configuration_interiors_meet
    (e f xu xr c₁ c₂ : ℝ) (he : 0 < e) (hef : e < f)
    (hu : e * f < xu) (hr : xr < 0) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hD₁ : 0 < det3 0 0 (-(e * f) + xu) c₁ (-(e * f)) 0)
    (hD₂ : 0 < det3 0 0 (e * f) 0 xr c₂) :
    ∃ z : Plane,
      z ∈ interior (mkTri 0 0 (-(e * f) + xu) c₁ (-(e * f)) 0 hD₁.ne').carrier ∧
      z ∈ interior (mkTri 0 0 (e * f) 0 xr c₂ hD₂.ne').carrier := by
  obtain ⟨s₁, s₂, s₃, s₄⟩ := member_signs e f xu xr he hef hu hr
  exact interiors_meet_at_shared_foot _ _ _ _ _ _ s₁ s₂ hc₁ s₃ s₄ hc₂ hD₁ hD₂

theorem member_hypotheses_inhabited :
    (0:ℝ) < 1 ∧ (1:ℝ) < 2 ∧ ((1:ℝ) * 2) < 11/4 ∧ (-1:ℝ) < 0 ∧
      0 < det3 0 0 (-((1:ℝ) * 2) + 11/4) 1 (-((1:ℝ) * 2)) 0 ∧
      0 < det3 0 0 ((1:ℝ) * 2) 0 (-1) 1 := by
  norm_num [det3]

end Erdos634.ChordChartPlanar
end PackMod_15_10

section PackMod_15_11
namespace Erdos634.MarchRun

open Erdos634.Geometry

theorem junction_dichotomy {N : ℕ} (D : Dissection N) {α β γ : ℝ}
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {v : Plane} (hv : v ∈ frontier D.target.carrier) (hnv : v ∉ Set.range D.target.pts)
    (hvals : ∀ i, (D.tile i).localAngle v ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ))
    (hns : ({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card = 0) :
    (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 3 ∧
     ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 2 ∧
     ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 0)
    ∨
    (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 1 ∧
     ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 1 ∧
     ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 1) := by
  classical
  have hsum := Erdos634.VertexFigureReal.boundary_multiplicities_cards D α β γ
    hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0 hv hnv hvals
  rcases Erdos634.VertexFigureReal.boundary_figure_cases hγdef hrel hirr _ _ _ _ hsum with
    ⟨hs, hp, hq, hr⟩ | ⟨-, hcase⟩
  · omega
  · rcases hcase with ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩
    · exact Or.inl ⟨hp, hq, hr⟩
    · exact Or.inr ⟨hp, hq, hr⟩

theorem gamma_of_not_exceptional {N : ℕ} (D : Dissection N) {α β γ : ℝ}
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {v : Plane} (hv : v ∈ frontier D.target.carrier) (hnv : v ∉ Set.range D.target.pts)
    (hvals : ∀ i, (D.tile i).localAngle v ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ))
    (hns : ({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card = 0)
    (hnotexc : ¬ (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 3 ∧
      ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 2 ∧
      ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 0)) :
    ∃ i : Fin N, (D.tile i).localAngle v = γ := by
  classical
  rcases junction_dichotomy D hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr
    hv hnv hvals hns with h | ⟨-, -, hr⟩
  · exact absurd h hnotexc
  · have : ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := this
    exact ⟨i, by simpa using hi⟩

theorem all_but_one_is_march_junction {J : Type*} [Fintype J] [DecidableEq J]
    (exc march : Finset J) (hmono : exc.card ≤ 1)
    (hdich : ∀ j, j ∉ exc → j ∈ march) :
    (Finset.univ \ march).card ≤ 1 := by
  refine le_trans (Finset.card_le_card ?_) hmono
  intro j hj
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hj
  by_contra hne
  exact hj (hdich j hne)

theorem no_two_gammas {N : ℕ} (D : Dissection N) {α β γ : ℝ}
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {v : Plane} (hv : v ∈ frontier D.target.carrier) (hnv : v ∉ Set.range D.target.pts)
    (hvals : ∀ i, (D.tile i).localAngle v ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ))
    (i j : Fin N) (hij : i ≠ j)
    (hi : (D.tile i).localAngle v = γ) (hj : (D.tile j).localAngle v = γ) :
    False := by
  classical
  obtain ⟨-, -, hcard, -⟩ := Erdos634.VertexFigureReal.gamma_boundary_figure_real D
    hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hv hnv hvals i hi
  have hsub : ({i, j} : Finset (Fin N))
      ⊆ ({k | (D.tile k).localAngle v = γ} : Finset (Fin N)) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · simpa using hi
    · simpa using hj
  have h2 : ({i, j} : Finset (Fin N)).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simpa using hij), Finset.card_singleton]
  have := Finset.card_le_card hsub
  omega

theorem junction_cases {N : ℕ} (D : Dissection N) {α β γ : ℝ}
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {v : Plane} (hv : v ∈ frontier D.target.carrier) (hnv : v ∉ Set.range D.target.pts)
    (hvals : ∀ i, (D.tile i).localAngle v ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ))
    (i j : Fin N) (hij : i ≠ j)
    (hi : (D.tile i).localAngle v = β ∨ (D.tile i).localAngle v = γ)
    (hj : (D.tile j).localAngle v = β ∨ (D.tile j).localAngle v = γ) :
    ((D.tile i).localAngle v = β ∧ (D.tile j).localAngle v = β) ∨
    ((D.tile i).localAngle v = β ∧ (D.tile j).localAngle v = γ) ∨
    ((D.tile i).localAngle v = γ ∧ (D.tile j).localAngle v = β) := by
  rcases hi with hi | hi
  · rcases hj with hj | hj
    · exact Or.inl ⟨hi, hj⟩
    · exact Or.inr (Or.inl ⟨hi, hj⟩)
  · rcases hj with hj | hj
    · exact Or.inr (Or.inr ⟨hi, hj⟩)
    · exact absurd (no_two_gammas D hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0
        hγdef hrel hirr hv hnv hvals i j hij hi hj) not_false

end Erdos634.MarchRun
end PackMod_15_11

section PackMod_15_12
open scoped Classical

namespace Erdos634.Geometry

theorem theta_irr_of_alpha {α : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) :
    ¬ ∃ r : ℚ, α / 2 + Real.pi / 2 = (r : ℝ) * Real.pi := by
  rintro ⟨r, hr⟩
  apply hα
  refine ⟨2 * r - 1, ?_⟩
  push_cast
  linear_combination 2 * hr

noncomputable def chiPlus (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) : GridChar ℝ :=
  GridChar.rank2 (α / 2 + Real.pi / 2) (theta_irr_of_alpha hα) 0 0

noncomputable def chiMinus (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) : GridChar ℝ :=
  GridChar.rank2 (α / 2 + Real.pi / 2) (theta_irr_of_alpha hα) 1 0

def Tri.ThreeAlphaData (T : Tri) (α β a b c : ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3),
    T.angleAt (σ 0) = α ∧ T.oppLen (σ 0) = a ∧
    T.angleAt (σ 1) = β ∧ T.oppLen (σ 1) = b ∧
    T.angleAt (σ 2) = 2 * α + β ∧ T.oppLen (σ 2) = c

theorem Tri.threeAlpha_angles_mem {T : Tri} {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : T.ThreeAlphaData α β a b c) (b' : ZMod 2) :
    ∀ j, ((T.angleAt j : ℝ) : Real.Angle)
      ∈ (GridChar.rank2 (α / 2 + Real.pi / 2) (theta_irr_of_alpha hα) b' 0).L := by
  obtain ⟨σ, h0, -, h1, -, h2, -⟩ := h
  intro j
  obtain ⟨k, rfl⟩ := σ.surjective j
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl
  · rw [h0, show ((α : ℝ) : Real.Angle)
        = ((((-1 : ℤ) : ℝ) * Real.pi + ((2 : ℤ) : ℝ) * (α / 2 + Real.pi / 2) : ℝ) : Real.Angle) by
      congr 1; push_cast; ring]
    exact GridChar.rank2_mem _ _ _ _ _ _
  · rw [h1, show β = ((2 : ℤ) : ℝ) * Real.pi + ((-3 : ℤ) : ℝ) * (α / 2 + Real.pi / 2) by
      push_cast; linarith]
    exact GridChar.rank2_mem _ _ _ _ _ _
  · rw [h2, show 2 * α + β = ((0 : ℤ) : ℝ) * Real.pi + ((1 : ℤ) : ℝ) * (α / 2 + Real.pi / 2) by
      push_cast; linarith]
    exact GridChar.rank2_mem _ _ _ _ _ _

theorem threeAlpha_tileValue (T : Tri) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : T.ThreeAlphaData α β a b c) (b' : ZMod 2) :
    (GridChar.rank2 (α / 2 + Real.pi / 2) (theta_irr_of_alpha hα) b' 0).tileValue T
      = (if ((2 : ℤ) : ZMod 2) + b' * ((-2 : ℤ) : ZMod 2) = 0 then 1 else -1) * a
        + (if ((-1 : ℤ) : ZMod 2) + b' * ((3 : ℤ) : ZMod 2) = 0 then 1 else -1) * b
        + (if ((1 : ℤ) : ZMod 2) + b' * ((-1 : ℤ) : ZMod 2) = 0 then 1 else -1) * c := by
  obtain ⟨σ, h0, o0, h1, o1, h2, o2⟩ := h
  unfold GridChar.tileValue
  rw [← Equiv.sum_comp σ (fun j =>
    (GridChar.rank2 (α / 2 + Real.pi / 2) (theta_irr_of_alpha hα) b' 0).chi
      ((Real.pi - T.angleAt j : ℝ) : Real.Angle) * T.oppLen j), Fin.sum_univ_three]
  rw [h0, o0, h1, o1, h2, o2,
    show Real.pi - α = ((2 : ℤ) : ℝ) * Real.pi + ((-2 : ℤ) : ℝ) * (α / 2 + Real.pi / 2) by
      push_cast; ring,
    show Real.pi - β = ((-1 : ℤ) : ℝ) * Real.pi + ((3 : ℤ) : ℝ) * (α / 2 + Real.pi / 2) by
      push_cast; linarith,
    show Real.pi - (2 * α + β) = ((1 : ℤ) : ℝ) * Real.pi + ((-1 : ℤ) : ℝ) * (α / 2 + Real.pi / 2) by
      push_cast; linarith,
    GridChar.rank2_chi, GridChar.rank2_chi, GridChar.rank2_chi]

theorem threeAlpha_tileValue_plus (T : Tri) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : T.ThreeAlphaData α β a b c) : (chiPlus α hα).tileValue T = -(c + b - a) := by
  unfold chiPlus
  rw [threeAlpha_tileValue T hα hrel h 0, if_pos (by decide), if_neg (by decide),
    if_neg (by decide)]
  ring

theorem threeAlpha_tileValue_minus (T : Tri) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : T.ThreeAlphaData α β a b c) : (chiMinus α hα).tileValue T = a + b + c := by
  unfold chiMinus
  rw [threeAlpha_tileValue T hα hrel h 1, if_pos (by decide), if_pos (by decide),
    if_pos (by decide)]
  ring

theorem Row11.chi_identities {N : ℕ} (D : CongruentDissection N) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c) :
    ∃ K M : ℤ, (2 : ℤ) ∣ K - N ∧ (2 : ℤ) ∣ M - N ∧ |K| ≤ N ∧ |M| ≤ N ∧
      D.target.flux (chiPlus α hα).weight = (K : ℝ) * (c + b - a) ∧
      D.target.flux (chiMinus α hα).weight = (M : ℝ) * (a + b + c) := by
  obtain ⟨S, hS2, hSN, hSf⟩ := D.target_flux_signs (chiPlus α hα)
    (GridChar.rank2_sq _ _ _ _) (D.model.threeAlpha_angles_mem hα hrel h 0)
  obtain ⟨S', hS2', hSN', hSf'⟩ := D.target_flux_signs (chiMinus α hα)
    (GridChar.rank2_sq _ _ _ _) (D.model.threeAlpha_angles_mem hα hrel h 1)
  refine ⟨-S, S', ?_, hS2', ?_, hSN', ?_, ?_⟩
  · rw [show -S - (N : ℤ) = -(S - N) - 2 * N by ring]
    exact dvd_sub (dvd_neg.mpr hS2) (dvd_mul_right 2 _)
  · rw [abs_neg]; exact hSN
  · rw [hSf, threeAlpha_tileValue_plus D.model hα hrel h]; push_cast; ring
  · rw [hSf', threeAlpha_tileValue_minus D.model hα hrel h]

theorem Rationality.beeson_thm1 {N : ℕ} (D : CongruentDissection N) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c) :
    ∃ M : ℤ, (2 : ℤ) ∣ M - N ∧ |M| ≤ N ∧
      D.target.flux (chiMinus α hα).weight = (M : ℝ) * (a + b + c) := by
  obtain ⟨-, M, -, hM2, -, hMN, -, hMf⟩ := Row11.chi_identities D hα hrel h
  exact ⟨M, hM2, hMN, hMf⟩

end Erdos634.Geometry
end PackMod_15_12

section PackMod_15_13
namespace Erdos634.JunctionWedge

open Erdos634.Geometry

theorem wedge_opening (α β γ : ℝ) (hγ : γ = 2 * α + β) (hsum : 3 * α + 2 * β = Real.pi) :
    Real.pi - (γ + β) = α := by rw [hγ, ← hsum]; ring

theorem alpha_lt_pi (α β : ℝ) (hβ : 0 < β) (hα : 0 < α) (hsum : 3 * α + 2 * β = Real.pi) :
    α < Real.pi := by nlinarith

theorem junction_step (o : Orientation ℝ Plane (Fin 2)) {A P Q u : Plane} {α β γ φ ψ : ℝ}
    (hγ : γ = 2 * α + β) (hsum : 3 * α + 2 * β = Real.pi) (hβ : 0 < β) (hα : 0 < α)
    (hu : u ≠ 0) (hP : P - A ≠ 0) (hQ : Q - A ≠ 0)
    (hφ : (o.oangle u (P - A)).toReal = φ) (hψ : (o.oangle u (Q - A)).toReal = ψ)
    (hφm : φ ∈ Set.Icc (0:ℝ) (Real.pi - (γ + β)))
    (hψm : ψ ∈ Set.Icc (0:ℝ) (Real.pi - (γ + β)))
    (hcorner : cornerAngle P A Q = Real.pi - (γ + β)) :
    (φ = 0 ∧ ψ = Real.pi - (γ + β)) ∨ (φ = Real.pi - (γ + β) ∧ ψ = 0) := by
  have hopen : Real.pi - (γ + β) = α := wedge_opening α β γ hγ hsum
  rw [hopen] at hφm hψm hcorner ⊢
  exact Erdos634.WedgeExtremal.Dissection.corner_on_wedge_sides o hu hP hQ
    (alpha_lt_pi α β hβ hα hsum) hφ hψ hφm hψm hcorner

theorem junction_figure (x y z : ℕ) (h1 : y + z = 2) (h2 : 2 * x + z = 3 * y) (hγ : 1 ≤ z) :
    x = 1 ∧ y = 1 ∧ z = 1 := by
  rcases Erdos634.BaseBetaE1.vertex_pi x y z h1 h2 with ⟨_, _, hz⟩ | h
  · omega
  · exact h

theorem junction_uncovered (α β γ : ℝ) (x y z : ℕ)
    (h1 : y + z = 2) (h2 : 2 * x + z = 3 * y) (hγz : 1 ≤ z)
    (hγ : γ = 2 * α + β) (hsum : 3 * α + 2 * β = Real.pi) :
    x = 1 ∧ Real.pi - (γ + β) = α :=
  ⟨(junction_figure x y z h1 h2 hγz).1, wedge_opening α β γ hγ hsum⟩

theorem march_junction_two_placements (o : Orientation ℝ Plane (Fin 2))
    {A P Q u : Plane} {α β γ φ ψ : ℝ} (x y z : ℕ)
    (h1 : y + z = 2) (h2 : 2 * x + z = 3 * y) (hγz : 1 ≤ z)
    (hγ : γ = 2 * α + β) (hsum : 3 * α + 2 * β = Real.pi) (hβ : 0 < β) (hα : 0 < α)
    (hu : u ≠ 0) (hP : P - A ≠ 0) (hQ : Q - A ≠ 0)
    (hφ : (o.oangle u (P - A)).toReal = φ) (hψ : (o.oangle u (Q - A)).toReal = ψ)
    (hφm : φ ∈ Set.Icc (0:ℝ) α) (hψm : ψ ∈ Set.Icc (0:ℝ) α)
    (hcorner : cornerAngle P A Q = α) :
    (x = 1 ∧ y = 1 ∧ z = 1) ∧ ((φ = 0 ∧ ψ = α) ∨ (φ = α ∧ ψ = 0)) := by
  refine ⟨junction_figure x y z h1 h2 hγz, ?_⟩
  have := junction_step o hγ hsum hβ hα hu hP hQ hφ hψ
    (by rw [wedge_opening α β γ hγ hsum]; exact hφm)
    (by rw [wedge_opening α β γ hγ hsum]; exact hψm)
    (by rw [wedge_opening α β γ hγ hsum]; exact hcorner)
  rw [wedge_opening α β γ hγ hsum] at this
  exact this

theorem junction_angles_witness :
    (0:ℝ) < Real.pi / 9 ∧ (0:ℝ) < Real.pi / 3 ∧
    3 * (Real.pi / 9) + 2 * (Real.pi / 3) = Real.pi ∧
    Real.pi - ((2 * (Real.pi / 9) + Real.pi / 3) + Real.pi / 3) = Real.pi / 9 := by
  have hπ := Real.pi_pos
  refine ⟨by linarith, by linarith, by ring, by ring⟩

theorem march_junction_real {N : ℕ} (D : Dissection N) (o : Orientation ℝ Plane (Fin 2))
    {α β γ : ℝ}
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hβpos : 0 < β) (hαpos : 0 < α)
    {v : Plane} (hv : v ∈ frontier D.target.carrier) (hnv : v ∉ Set.range D.target.pts)
    (hvals : ∀ i, (D.tile i).localAngle v ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ))
    (iγ : Fin N) (hiγ : (D.tile iγ).localAngle v = γ)
    {P Q u : Plane} {φ ψ : ℝ}
    (hu : u ≠ 0) (hP : P - v ≠ 0) (hQ : Q - v ≠ 0)
    (hφ : (o.oangle u (P - v)).toReal = φ) (hψ : (o.oangle u (Q - v)).toReal = ψ)
    (hφm : φ ∈ Set.Icc (0:ℝ) α) (hψm : ψ ∈ Set.Icc (0:ℝ) α)
    (hcorner : cornerAngle P v Q = α) :
    (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 1 ∧
     ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 1 ∧
     ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 1 ∧
     ({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card = 0)
    ∧ ((φ = 0 ∧ ψ = α) ∨ (φ = α ∧ ψ = 0)) := by
  refine ⟨Erdos634.VertexFigureReal.gamma_boundary_figure_real D hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0
    hγdef hrel hirr hv hnv hvals iγ hiγ, ?_⟩
  have hstep := junction_step o hγdef hrel hβpos hαpos hu hP hQ hφ hψ
    (by rw [wedge_opening α β γ hγdef hrel]; exact hφm)
    (by rw [wedge_opening α β γ hγdef hrel]; exact hψm)
    (by rw [wedge_opening α β γ hγdef hrel]; exact hcorner)
  rw [wedge_opening α β γ hγdef hrel] at hstep
  exact hstep

end Erdos634.JunctionWedge
end PackMod_15_13

section PackMod_15_14
namespace Erdos634.OrientWord

open Erdos634.Geometry Erdos634.Inflation List

def word (n : ℕ) (o : ℕ → Orient) : List Orient := (List.range n).map o

theorem word_length (n : ℕ) (o : ℕ → Orient) : (word n o).length = n := by
  simp [word]

theorem word_apply {n : ℕ} {o : ℕ → Orient} {c : Orient} (h : word n o = List.replicate n c)
    (m : ℕ) (hm : m < n) : o m = c := by
  have hmem : o m ∈ word n o := by
    rw [word]
    exact List.mem_map_of_mem (List.mem_range.mpr hm)
  rw [h] at hmem
  exact List.eq_of_mem_replicate hmem

theorem word_isChain {N : ℕ} (D : Dissection N) (n : ℕ) (o : ℕ → Orient) (tile : ℕ → Fin N)
    (p : ℕ → Plane) (α β γ : ℝ) (hα : 0 < α) (hγ : γ = 2 * α + β)
    (hπ : 3 * α + 2 * β = Real.pi)
    (hfront : ∀ j, j + 1 < n → p j ∈ frontier D.target.carrier)
    (hvert : ∀ j, j + 1 < n → p j ∉ Set.range D.target.pts)
    (hne : ∀ j, j + 1 < n → tile j ≠ tile (j + 1))
    (hBG : ∀ j, j + 1 < n → o j = Orient.BG → (D.tile (tile j)).localAngle (p j) = γ)
    (hGB : ∀ j, j + 1 < n → o (j + 1) = Orient.GB →
      (D.tile (tile (j + 1))).localAngle (p j) = γ) :
    (word n o).IsChain (fun l r => admissiblePair l r = true) := by
  rw [word, List.isChain_iff_getElem]
  intro i hi
  rw [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range]
  exact Erdos634.OrientBridge.adjacent_admissible D (hfront i hi) (hvert i hi) α β γ hα hγ hπ
    (tile i) (tile (i + 1)) (hne i hi) (o i) (o (i + 1)) (hBG i hi) (hGB i hi)

theorem corner_anchored_word {N : ℕ} (D : Dissection N) (n : ℕ) (o : ℕ → Orient) (tile : ℕ → Fin N)
    (p : ℕ → Plane) (α β γ : ℝ) (hα : 0 < α) (hγ : γ = 2 * α + β)
    (hπ : 3 * α + 2 * β = Real.pi)
    (hfront : ∀ j, j + 1 < n → p j ∈ frontier D.target.carrier)
    (hvert : ∀ j, j + 1 < n → p j ∉ Set.range D.target.pts)
    (hne : ∀ j, j + 1 < n → tile j ≠ tile (j + 1))
    (hBG : ∀ j, j + 1 < n → o j = Orient.BG → (D.tile (tile j)).localAngle (p j) = γ)
    (hGB : ∀ j, j + 1 < n → o (j + 1) = Orient.GB →
      (D.tile (tile (j + 1))).localAngle (p j) = γ)
    (hseed : (word n o).head? = some Orient.BG) :
    word n o = List.replicate (word n o).length Orient.BG :=
  Erdos634.RunOrientation.corner_anchored_run_all_BG (word n o)
    (word_isChain D n o tile p α β γ hα hγ hπ hfront hvert hne hBG hGB) hseed

end Erdos634.OrientWord
end PackMod_15_14

section PackMod_15_15
namespace Erdos634.ChainInstance

open Erdos634.Geometry Erdos634.OrientBridge Set

noncomputable def edgeEnd {N : ℕ} (D : Dissection N) (dir : Plane →ₗ[ℝ] ℝ)
    (e : Fin N × Fin 3) : ℝ :=
  max (dir ((D.tile e.1).pts e.2)) (dir ((D.tile e.1).pts (e.2 + 1)))

theorem edge_image_eq_uIcc (T : Tri) (i : Fin 3) (dir : Plane →ₗ[ℝ] ℝ) :
    dir '' (T.edge i) = uIcc (dir (T.pts i)) (dir (T.pts (i + 1))) := by
  have h := image_segment ℝ dir.toAffineMap (T.pts i) (T.pts (i + 1))
  simp only [LinearMap.coe_toAffineMap] at h
  rw [Tri.edge, h, segment_eq_uIcc]

theorem edge_image_eq_Icc {N : ℕ} (D : Dissection N) (dir : Plane →ₗ[ℝ] ℝ)
    (e : Fin N × Fin 3) :
    dir '' ((D.tile e.1).edge e.2) = Icc (edgePos D dir e) (edgeEnd D dir e) := by
  rw [edge_image_eq_uIcc, uIcc, edgePos, edgeEnd]

theorem edgePos_le_edgeEnd {N : ℕ} (D : Dissection N) (dir : Plane →ₗ[ℝ] ℝ)
    (e : Fin N × Fin 3) : edgePos D dir e ≤ edgeEnd D dir e :=
  le_trans (min_le_left _ _) (le_max_left _ _)

theorem consecutive_edges_meet {N : ℕ} (D : Dissection N) (dir : Plane →ₗ[ℝ] ℝ)
    (n : ℕ) (E : ℕ → Fin N × Fin 3) (a b : ℝ) (k : ℕ) (hk1 : k + 1 < n)
    (hcov : Icc a b ⊆ ⋃ j ∈ Finset.range n, dir '' ((D.tile (E j).1).edge (E j).2))
    (hsub : ∀ j, j < n → dir '' ((D.tile (E j).1).edge (E j).2) ⊆ Icc a b)
    (hsorted : ∀ i j, i ≤ j → j < n → edgePos D dir (E i) ≤ edgePos D dir (E j)) :
    ∃ j ≤ k, edgePos D dir (E (k + 1)) ≤ edgeEnd D dir (E j) := by
  refine Erdos634.ChainOrder.reach_next n (fun j => edgePos D dir (E j))
    (fun j => edgeEnd D dir (E j)) a b k hk1
    (fun j _ => edgePos_le_edgeEnd D dir (E j)) ?_ ?_ hsorted
  · refine hcov.trans (Set.iUnion₂_mono fun j _ => ?_)
    rw [edge_image_eq_Icc]
  · intro j hj
    rw [← edge_image_eq_Icc]
    exact hsub j hj

end Erdos634.ChainInstance
end PackMod_15_15

