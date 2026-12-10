import Mathlib
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.StarOrdered
import Mathlib.Geometry.Euclidean.Angle.Unoriented.RightAngle
import Mathlib.Tactic
import Conjectures.Erdos.P634.Part04
import Conjectures.Erdos.P634.Part06
import Conjectures.Erdos.P634.Part07
import Conjectures.Erdos.P634.Part08
import Conjectures.Erdos.P634.Part09
import Conjectures.Erdos.P634.Part10
import Conjectures.Erdos.P634.Part11
import Conjectures.Erdos.P634.Part13
import Conjectures.Erdos.P634.Part15
import Conjectures.Erdos.P634.Part17
import Conjectures.Erdos.P634.Part18
import Conjectures.Erdos.P634.Part19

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

section PackMod_20_01
open scoped Classical

namespace Erdos634.Geometry

noncomputable def fAlphaAt (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (θ₀ : Real.Angle) :
    GridChar ℝ :=
  GridChar.rankn 3 (by norm_num) (by decide) α hα 0 θ₀

noncomputable def fBetaAt (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (θ₀ : Real.Angle) :
    GridChar ℝ :=
  GridChar.rankn 3 (by norm_num) (by decide) α hα 1 θ₀

theorem fAlphaAt_zero (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) :
    fAlphaAt α hα 0 = fAlpha α hα := rfl

theorem fBetaAt_zero (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) :
    fBetaAt α hα 0 = fBeta α hα := rfl

theorem fAlphaAt_weight_on_grid (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (θ₀ : Real.Angle) (d : Dir) (j k : ℤ)
    (hd : d.angle = θ₀ + (((j : ℝ) * (Real.pi / 3) + (k : ℝ) * α : ℝ) : Real.Angle)) :
    (fAlphaAt α hα θ₀).weight d = if (j : ZMod 2) = 0 then 1 else -1 := by
  unfold GridChar.weight
  have hmem := GridChar.rankn_mem 3 (by norm_num) (by decide) α hα 0 θ₀ j k
  rw [← grid_form] at hmem
  have hsub : d.angle - (fAlphaAt α hα θ₀).anchor
      = (((j : ℝ) * (Real.pi / 3) + (k : ℝ) * α : ℝ) : Real.Angle) := by
    rw [hd]; show θ₀ + _ - θ₀ = _; abel
  rw [GridChar.val_of_mem_anchor _ (by rw [hsub]; exact hmem), hsub, grid_form]
  unfold fAlphaAt
  rw [GridChar.rankn_chi]
  simp

theorem fBetaAt_weight_on_grid (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (θ₀ : Real.Angle) (d : Dir) (j k : ℤ)
    (hd : d.angle = θ₀ + (((j : ℝ) * (Real.pi / 3) + (k : ℝ) * α : ℝ) : Real.Angle)) :
    (fBetaAt α hα θ₀).weight d = if (j : ZMod 2) + (k : ZMod 2) = 0 then 1 else -1 := by
  unfold GridChar.weight
  have hmem := GridChar.rankn_mem 3 (by norm_num) (by decide) α hα 1 θ₀ j k
  rw [← grid_form] at hmem
  have hsub : d.angle - (fBetaAt α hα θ₀).anchor
      = (((j : ℝ) * (Real.pi / 3) + (k : ℝ) * α : ℝ) : Real.Angle) := by
    rw [hd]; show θ₀ + _ - θ₀ = _; abel
  rw [GridChar.val_of_mem_anchor _ (by rw [hsub]; exact hmem), hsub, grid_form]
  unfold fBetaAt
  rw [GridChar.rankn_chi]
  simp

theorem Tri.data_angles_mem_at {T : Tri} {α a b c : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.TwoPiThreeData α a b c) (b' : ZMod 2) (θ₀ : Real.Angle) :
    ∀ j, ((T.angleAt j : ℝ) : Real.Angle)
      ∈ (GridChar.rankn 3 (by norm_num) (by decide) α hα b' θ₀).L := by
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

theorem data_tileValue_at (T : Tri) {α a b c : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.TwoPiThreeData α a b c) (b' : ZMod 2) (θ₀ : Real.Angle) :
    (GridChar.rankn 3 (by norm_num) (by decide) α hα b' θ₀).tileValue T
      = (if ((3 : ℤ) : ZMod 2) + b' * ((-1 : ℤ) : ZMod 2) = 0 then 1 else -1) * a
        + (if ((2 : ℤ) : ZMod 2) + b' * ((1 : ℤ) : ZMod 2) = 0 then 1 else -1) * b
        + (if ((1 : ℤ) : ZMod 2) + b' * ((0 : ℤ) : ZMod 2) = 0 then 1 else -1) * c := by
  obtain ⟨σ, h0, o0, h1, o1, h2, o2⟩ := h
  unfold GridChar.tileValue
  rw [← Equiv.sum_comp σ (fun j => (GridChar.rankn 3 (by norm_num) (by decide) α hα b' θ₀).chi
    ((Real.pi - T.angleAt j : ℝ) : Real.Angle) * T.oppLen j), Fin.sum_univ_three]
  rw [h0, o0, h1, o1, h2, o2,
    show Real.pi - α = ((3 : ℤ) : ℝ) * (Real.pi / ((3 : ℕ) : ℝ)) + ((-1 : ℤ) : ℝ) * α by
      push_cast; ring,
    show Real.pi - (Real.pi / 3 - α) = ((2 : ℤ) : ℝ) * (Real.pi / ((3 : ℕ) : ℝ)) + ((1 : ℤ) : ℝ) * α by
      push_cast; ring,
    show Real.pi - 2 * Real.pi / 3 = ((1 : ℤ) : ℝ) * (Real.pi / ((3 : ℕ) : ℝ)) + ((0 : ℤ) : ℝ) * α by
      push_cast; ring,
    GridChar.rankn_chi, GridChar.rankn_chi, GridChar.rankn_chi]

theorem data_tileValue_alpha_at (T : Tri) {α a b c : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.TwoPiThreeData α a b c) (θ₀ : Real.Angle) :
    (fAlphaAt α hα θ₀).tileValue T = -(c + a - b) := by
  unfold fAlphaAt
  rw [data_tileValue_at T hα h 0 θ₀, if_neg (by decide), if_pos (by decide), if_neg (by decide)]
  ring

theorem data_tileValue_beta_at (T : Tri) {α a b c : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.TwoPiThreeData α a b c) (θ₀ : Real.Angle) :
    (fBetaAt α hα θ₀).tileValue T = -(c + b - a) := by
  unfold fBetaAt
  rw [data_tileValue_at T hα h 1 θ₀, if_pos (by decide), if_neg (by decide), if_neg (by decide)]
  ring

theorem Tri.oppLen_lt_sum (T : Tri) (j : Fin 3) :
    T.oppLen j < T.oppLen (j + 1) + T.oppLen (j + 2) := by
  have h0 := T.strict_triangle' 0
  have h1 := T.strict_triangle' 1
  have h2 := T.strict_triangle' 2
  have c01 := dist_comm (T.pts 0) (T.pts 1)
  have c02 := dist_comm (T.pts 0) (T.pts 2)
  have c12 := dist_comm (T.pts 1) (T.pts 2)
  unfold Tri.oppLen
  fin_cases j <;> simp at h0 h1 h2 ⊢ <;> linarith

theorem Tri.TwoPiThreeData.tri_ineq {T : Tri} {α a b c : ℝ} (h : T.TwoPiThreeData α a b c) :
    a < b + c ∧ b < a + c ∧ c < a + b := by
  obtain ⟨σ, -, o0, -, o1, -, o2⟩ := h
  have H : ∀ j, T.oppLen j < T.oppLen (j + 1) + T.oppLen (j + 2) := T.oppLen_lt_sum
  have i01 : σ 0 ≠ σ 1 := fun e => absurd (σ.injective e) (by decide)
  have i02 : σ 0 ≠ σ 2 := fun e => absurd (σ.injective e) (by decide)
  have i12 : σ 1 ≠ σ 2 := fun e => absurd (σ.injective e) (by decide)
  subst o0 o1 o2
  generalize σ 0 = x at *
  generalize σ 1 = y at *
  generalize σ 2 = z at *
  have H0 := H 0; have H1 := H 1; have H2 := H 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at H0 H1 H2
  refine ⟨?_, ?_, ?_⟩ <;>
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp at i01 i02 i12 ⊢ <;> linarith

theorem Tri.TwoPiThreeData.pos_caMb {T : Tri} {α a b c : ℝ} (h : T.TwoPiThreeData α a b c) :
    0 < c + a - b := by linarith [h.tri_ineq.2.1]

theorem Tri.TwoPiThreeData.pos_cbMa {T : Tri} {α a b c : ℝ} (h : T.TwoPiThreeData α a b c) :
    0 < c + b - a := by linarith [h.tri_ineq.1]

theorem Paper.cor_int_at {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoPiThreeData α a b c)
    (θ₀ : Real.Angle) :
    0 < c + a - b ∧ 0 < c + b - a ∧
    ∃ Mα Mβ : ℤ,
      (Mα : ℝ) = D.target.flux (fAlphaAt α hα θ₀).weight / (c + a - b) ∧
      (Mβ : ℝ) = D.target.flux (fBetaAt α hα θ₀).weight / (c + b - a) ∧
      (2 : ℤ) ∣ Mα - N ∧ (2 : ℤ) ∣ Mβ - N ∧ (2 : ℤ) ∣ Mα - Mβ := by
  have hA := h.pos_caMb
  have hB := h.pos_cbMa
  obtain ⟨S, hS2, -, hSf⟩ := D.target_flux_signs (fAlphaAt α hα θ₀)
    (GridChar.rankn_sq _ _ _ _ _ _ _) (D.model.data_angles_mem_at hα h 0 θ₀)
  obtain ⟨S', hS2', -, hSf'⟩ := D.target_flux_signs (fBetaAt α hα θ₀)
    (GridChar.rankn_sq _ _ _ _ _ _ _) (D.model.data_angles_mem_at hα h 1 θ₀)
  have p1 : (2 : ℤ) ∣ -S - N := by
    rw [show -S - (N : ℤ) = -(S - N) - 2 * N by ring]
    exact dvd_sub (dvd_neg.mpr hS2) (dvd_mul_right 2 _)
  have p2 : (2 : ℤ) ∣ -S' - N := by
    rw [show -S' - (N : ℤ) = -(S' - N) - 2 * N by ring]
    exact dvd_sub (dvd_neg.mpr hS2') (dvd_mul_right 2 _)
  refine ⟨hA, hB, -S, -S', ?_, ?_, p1, p2, ?_⟩
  · rw [hSf, data_tileValue_alpha_at D.model hα h θ₀, eq_div_iff hA.ne']; push_cast; ring
  · rw [hSf', data_tileValue_beta_at D.model hα h θ₀, eq_div_iff hB.ne']; push_cast; ring
  · rw [show -S - -S' = (-S - N) - (-S' - N) by ring]; exact dvd_sub p1 p2

theorem Paper.cor_int_anchored {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoPiThreeData α a b c)
    (i : Fin N) (k : Fin 3) :
    c + a - b ≠ 0 ∧ c + b - a ≠ 0 ∧
    ∃ Mα Mβ : ℤ,
      (Mα : ℝ) = D.target.flux (fAlphaAt α hα ((D.tile i).leftUnit k).angle).weight / (c + a - b) ∧
      (Mβ : ℝ) = D.target.flux (fBetaAt α hα ((D.tile i).leftUnit k).angle).weight / (c + b - a) ∧
      (2 : ℤ) ∣ Mα - N ∧ (2 : ℤ) ∣ Mβ - N ∧ (2 : ℤ) ∣ Mα - Mβ := by
  obtain ⟨hA, hB, rest⟩ := Paper.cor_int_at D hα h ((D.tile i).leftUnit k).angle
  exact ⟨hA.ne', hB.ne', rest⟩

theorem fAlphaAt_reference (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (d : Dir) :
    (fAlphaAt α hα d.angle).weight d = 1 := by
  rw [fAlphaAt_weight_on_grid α hα d.angle d 0 0 (by push_cast; simp)]
  simp

end Erdos634.Geometry

namespace Erdos634.Draft.FluxPaperWitness

open Erdos634.Geometry

theorem cor_int_anchored_357 :
    (7 : ℝ) + 3 - 5 ≠ 0 ∧ (7 : ℝ) + 5 - 3 ≠ 0 ∧
    ∃ Mα Mβ : ℤ,
      (Mα : ℝ) = D357.target.flux
        (fAlphaAt α357 α357_irr ((D357.tile 0).leftUnit 0).angle).weight / (7 + 3 - 5) ∧
      (Mβ : ℝ) = D357.target.flux
        (fBetaAt α357 α357_irr ((D357.tile 0).leftUnit 0).angle).weight / (7 + 5 - 3) ∧
      (2 : ℤ) ∣ Mα - ((2 * 2 : ℕ) : ℤ) ∧ (2 : ℤ) ∣ Mβ - ((2 * 2 : ℕ) : ℤ) ∧ (2 : ℤ) ∣ Mα - Mβ :=
  Paper.cor_int_anchored D357 α357_irr data357 0 0

end Erdos634.Draft.FluxPaperWitness
end PackMod_20_01

section PackMod_20_02
open scoped Classical

namespace Erdos634.Geometry.Row3

open Real Erdos634.Geometry

theorem fin3_perm_shape : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
    (y = x + 1 ∧ z = x + 2) ∨ (y = x - 1 ∧ z = x - 2) := by decide

theorem perm3_rot_or_rev (τ : Equiv.Perm (Fin 3)) :
    (∀ k, τ k = τ 0 + k) ∨ (∀ k, τ k = τ 0 - k) := by
  have h01 : τ 0 ≠ τ 1 := fun h => absurd (τ.injective h) (by decide)
  have h02 : τ 0 ≠ τ 2 := fun h => absurd (τ.injective h) (by decide)
  have h12 : τ 1 ≠ τ 2 := fun h => absurd (τ.injective h) (by decide)
  rcases fin3_perm_shape _ _ _ h01 h02 h12 with ⟨a, b⟩ | ⟨a, b⟩
  · left; intro k; fin_cases k
    · simp
    · simpa using a
    · simpa using b
  · right; intro k; fin_cases k
    · simp
    · simpa using a
    · simpa using b

theorem cross_swap (u v : Plane) : cross v u = - cross u v := by
  simp only [cross]; ring

theorem Tri.flux_relabel {E : Type*} [AddCommGroup E] [Module ℝ E] (T : Tri)
    (τ : Equiv.Perm (Fin 3)) (f : Dir → E) : (T.relabel τ).flux f = T.flux f := by
  set r := τ 0 with hr
  rcases perm3_rot_or_rev τ with hA | hB
  · have hpts : ∀ k, (T.relabel τ).pts k = T.pts (r + k) := fun k => by
      rw [Tri.relabel_pts, hA]
    have hdet : (T.relabel τ).det = T.det := by
      have h := T.det_cyclic r
      show cross ((T.relabel τ).pts 1 - (T.relabel τ).pts 0)
        ((T.relabel τ).pts 2 - (T.relabel τ).pts 0) = _
      rw [hpts, hpts, hpts, add_zero, ← h]
    have hleft : ∀ k, (T.relabel τ).leftDir k = T.leftDir (r + k) := fun k => by
      unfold Tri.leftDir
      rw [hdet, hpts, hpts, add_assoc]
    have hunit : ∀ k, (T.relabel τ).leftUnit k = T.leftUnit (r + k) := fun k => by
      apply Subtype.ext
      show ‖(T.relabel τ).leftDir k‖⁻¹ • (T.relabel τ).leftDir k
        = ‖T.leftDir (r + k)‖⁻¹ • T.leftDir (r + k)
      rw [hleft]
    unfold Tri.flux
    have hterm : ∀ k, dist ((T.relabel τ).pts k) ((T.relabel τ).pts (k + 1))
        • f ((T.relabel τ).leftUnit k)
        = (fun m => dist (T.pts m) (T.pts (m + 1)) • f (T.leftUnit m)) (Equiv.addLeft r k) := by
      intro k
      simp only [Equiv.coe_addLeft, hpts, hunit, add_assoc]
    rw [Finset.sum_congr rfl (fun k _ => hterm k)]
    exact Equiv.sum_comp (Equiv.addLeft r) (fun m => dist (T.pts m) (T.pts (m + 1)) • f (T.leftUnit m))
  · have hpts : ∀ k, (T.relabel τ).pts k = T.pts (r - k) := fun k => by
      rw [Tri.relabel_pts, hB]
    have hdet : (T.relabel τ).det = - T.det := by
      have h := T.det_cyclic r
      show cross ((T.relabel τ).pts 1 - (T.relabel τ).pts 0)
        ((T.relabel τ).pts 2 - (T.relabel τ).pts 0) = _
      rw [hpts, hpts, hpts, sub_zero, ← h, cross_swap]
      have e1 : r - 1 = r + 2 := (by decide : ∀ s : Fin 3, s - 1 = s + 2) r
      have e2 : r - 2 = r + 1 := (by decide : ∀ s : Fin 3, s - 2 = s + 1) r
      rw [e1, e2]
    have hleft : ∀ k, (T.relabel τ).leftDir k = T.leftDir (r - k - 1) := fun k => by
      have e : r - k - 1 + 1 = r - k := (by decide : ∀ a b : Fin 3, a - b - 1 + 1 = a - b) r k
      have e' : r - (k + 1) = r - k - 1 := (by decide : ∀ a b : Fin 3, a - (b + 1) = a - b - 1) r k
      unfold Tri.leftDir
      rw [hdet, hpts, hpts, e', e]
      rcases lt_or_gt_of_ne T.det_ne_zero with hneg | hpos
      · rw [if_pos (by linarith), if_neg (by linarith)]
      · rw [if_neg (by linarith), if_pos hpos]
    have hunit : ∀ k, (T.relabel τ).leftUnit k = T.leftUnit (r - k - 1) := fun k => by
      apply Subtype.ext
      show ‖(T.relabel τ).leftDir k‖⁻¹ • (T.relabel τ).leftDir k
        = ‖T.leftDir (r - k - 1)‖⁻¹ • T.leftDir (r - k - 1)
      rw [hleft]
    unfold Tri.flux
    have hterm : ∀ k, dist ((T.relabel τ).pts k) ((T.relabel τ).pts (k + 1))
        • f ((T.relabel τ).leftUnit k)
        = (fun m => dist (T.pts m) (T.pts (m + 1)) • f (T.leftUnit m))
            (Equiv.subLeft (r - 1) k) := by
      intro k
      have e : r - 1 - k = r - k - 1 := (by decide : ∀ a b : Fin 3, a - 1 - b = a - b - 1) r k
      have e' : r - (k + 1) = r - k - 1 := (by decide : ∀ a b : Fin 3, a - (b + 1) = a - b - 1) r k
      have e'' : r - k - 1 + 1 = r - k := (by decide : ∀ a b : Fin 3, a - b - 1 + 1 = a - b) r k
      simp only [Equiv.subLeft_apply, hpts, hunit, e, e', e'']
      rw [dist_comm]
    rw [Finset.sum_congr rfl (fun k _ => hterm k)]
    exact Equiv.sum_comp (Equiv.subLeft (r - 1)) (fun m => dist (T.pts m) (T.pts (m + 1)) • f (T.leftUnit m))

theorem angle_oppLen_of_isometry {T U : Tri} (f : Plane ≃ᵢ Plane)
    (hf : ∀ k, f (T.pts k) = U.pts k) (k : Fin 3) :
    T.angleAt k = U.angleAt k ∧ T.oppLen k = U.oppLen k := by
  constructor
  · unfold Tri.angleAt cornerAngle
    rw [← hf, ← hf, ← hf]
    rw [show (f : Plane → Plane) = f.toRealAffineIsometryEquiv from
      (IsometryEquiv.coeFn_toRealAffineIsometryEquiv f).symm]
    exact (f.toRealAffineIsometryEquiv.toAffineIsometry.angle_map _ _ _).symm
  · unfold Tri.oppLen
    rw [← hf, ← hf, f.dist_eq]

theorem Tri.Congruent.exists_normal {T U : Tri} (h : T.Congruent U) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ k,
      (T.relabel τ).angleAt k = U.angleAt k ∧ (T.relabel τ).oppLen k = U.oppLen k := by
  obtain ⟨f, σ, hf⟩ := h
  refine ⟨σ.symm, angle_oppLen_of_isometry f (fun k => ?_)⟩
  rw [Tri.relabel_pts, hf, Equiv.apply_symm_apply]

theorem isGridA_of_eq_add {α θ₀ : ℝ} {θ θ' : Real.Angle} (p q : ℤ)
    (h : θ' = θ + (((p : ℝ) * α + (q : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle))
    (hg : IsGridA α θ₀ θ') : IsGridA α θ₀ θ := by
  obtain ⟨k, j, hk⟩ := hg
  refine ⟨k - p, j - q, ?_⟩
  have e : θ = θ' - (((p : ℝ) * α + (q : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle) := by
    rw [h]; abel
  rw [e, hk, ← Real.Angle.coe_sub]
  congr 1; push_cast; ring

theorem isGridA_of_eq_add' {α θ₀ : ℝ} {θ θ' : Real.Angle} (p q : ℤ)
    (h : θ' = θ + (((p : ℝ) * α + (q : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle))
    (hg : IsGridA α θ₀ θ) : IsGridA α θ₀ θ' := by
  rw [h]; exact isGridA_add_shift hg p q

theorem gaussWeight_offGrid {α θ₀ : ℝ} (X : ℤ) (d : Dir) (h : ¬ IsGridA α θ₀ d.angle) :
    gaussWeight α θ₀ X d = 0 := by
  unfold gaussWeight gaussWeightA; rw [dif_neg h]

theorem legs_offGrid {α θ₀ : ℝ} (T : Tri)
    (hβ : T.angleAt 1 = Real.pi / 2 - α) (hγ : T.angleAt 2 = Real.pi / 2)
    (h0 : ¬ IsGridA α θ₀ (T.leftUnit 0).angle) :
    ¬ IsGridA α θ₀ (T.leftUnit 1).angle ∧ ¬ IsGridA α θ₀ (T.leftUnit 2).angle := by
  have c1 : ((Real.pi - (Real.pi / 2 - α) : ℝ) : Real.Angle)
      = ((((1 : ℤ) : ℝ) * α + ((1 : ℤ) : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle) := by
    congr 1; push_cast; ring
  have c2 : ((Real.pi - Real.pi / 2 : ℝ) : Real.Angle)
      = ((((0 : ℤ) : ℝ) * α + ((1 : ℤ) : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle) := by
    congr 1; push_cast; ring
  rcases lt_or_gt_of_ne T.det_ne_zero with hneg | hpos
  · have t0 := T.leftUnit_turn_of_neg hneg 0
    have t1 := T.leftUnit_turn_of_neg hneg 1
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl] at t0 t1
    rw [hβ, c1] at t0
    rw [hγ, c2] at t1
    have g1 : ¬ IsGridA α θ₀ (T.leftUnit 1).angle := fun h => h0 (isGridA_of_eq_add' _ _ t0 h)
    exact ⟨g1, fun h => g1 (isGridA_of_eq_add' _ _ t1 h)⟩
  · have t0 := T.leftUnit_turn_of_pos hpos 0
    have t1 := T.leftUnit_turn_of_pos hpos 1
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl] at t0 t1
    rw [hβ, c1] at t0
    rw [hγ, c2] at t1
    have g1 : ¬ IsGridA α θ₀ (T.leftUnit 1).angle := fun h => h0 (isGridA_of_eq_add _ _ t0 h)
    exact ⟨g1, fun h => g1 (isGridA_of_eq_add _ _ t1 h)⟩

theorem rightTile_flux_value {α θ₀ : ℝ} (hα : Irrational (α / Real.pi)) (T : Tri)
    (hβ : T.angleAt 1 = Real.pi / 2 - α) (hγ : T.angleAt 2 = Real.pi / 2)
    (ha : T.oppLen 0 = Real.sin α) (hb : T.oppLen 1 = Real.cos α) (hc : T.oppLen 2 = 1)
    (X : ℤ) :
    T.flux (gaussWeight α θ₀ X)
      = Step6.tileVal α (IsGridA α θ₀ (T.leftUnit 0).angle) (T.det < 0)
          (gridK α θ₀ (T.leftUnit 0).angle) (gridJ α θ₀ (T.leftUnit 0).angle) X := by
  unfold Step6.tileVal
  by_cases hg : IsGridA α θ₀ (T.leftUnit 0).angle
  · rw [if_pos hg]
    rcases lt_or_gt_of_ne T.det_ne_zero with hneg | hpos
    · rw [if_pos hneg, Tri.flux_gauss_reflected T hα hneg hβ hγ hg X, ha, hb, hc]
      unfold Step6.vv; push_cast; ring
    · rw [if_neg (by linarith), Tri.flux_gauss_direct T hα hpos hβ hγ hg X, ha, hb, hc]
      unfold Step6.uu; push_cast; ring
  · rw [if_neg hg]
    obtain ⟨g1, g2⟩ := legs_offGrid T hβ hγ hg
    unfold Tri.flux
    rw [Fin.sum_univ_three, gaussWeight_offGrid X _ hg, gaussWeight_offGrid X _ g1,
      gaussWeight_offGrid X _ g2]
    simp

end Erdos634.Geometry.Row3
end PackMod_20_02

section PackMod_20_03
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSElim

open DirichletCharacter
open Erdos634.LemmaSC (bracket eulerPrimes)
open Erdos634.LemmaSPhi (dm)
open Erdos634.LemmaSIso (fpc lemmaIso fpc_dvd fpc_mod4 fpc_ne_zero)

def classSum {ι : Type*} [Fintype ι] (a : ι → ℕ) (e : ι → ℚ) (y : ℕ) : ℚ :=
  ∑ j ∈ univ.filter (fun j => a j = y), e j

theorem regroup {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
    (χ : DirichletCharacter ℂ n) (a : ι → ℕ) (e : ι → ℚ) :
    ∑ j, (e j : ℂ) * bracket χ (a j) =
      ∑ y : (univ.image a), ((classSum a e y : ℚ) : ℂ) * bracket χ y := by
  rw [sum_coe_sort (univ.image a) (fun y => ((classSum a e y : ℚ) : ℂ) * bracket χ y),
    ← sum_fiberwise_of_maps_to (g := a) (t := univ.image a)
      (fun j _ => mem_image_of_mem a (mem_univ j))]
  refine sum_congr rfl (fun y _ => ?_)
  unfold classSum
  rw [Rat.cast_sum, sum_mul]
  exact sum_congr rfl (fun j hj => by rw [(mem_filter.1 hj).2])

section Cls
variable {p r m : ℕ} [hp : Fact p.Prime] [NeZero m]

theorem lemmaIso_class (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (a : ι → ℕ) (e : ι → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (x : ℕ) (hx : x ∈ univ.image a) (hpx : ¬ p ∣ x)
    (hiso : ∀ y ∈ univ.image a, y ≠ x → ¬ p ∣ y → classSum a e y ≠ 0 →
      ¬ fpc (dm m x) ∣ dm m y) :
    classSum a e x = 0 := by
  have := lemmaIso (p := p) (r := r) (m := m) hp7 hr hpm (ι := univ.image a)
    (fun y => (y : ℕ)) (fun y => classSum a e y)
    (fun χ ho hc => by rw [← regroup χ a e]; exact hP χ ho hc) ⟨x, hx⟩ hpx
    (fun k hk hpk hek => hiso k k.2 (fun h => hk (Subtype.ext h)) hpk hek)
  exact this

theorem pp_dvd_dm {q k a : ℕ} (hq : q.Prime) (hqm : q ^ k ∣ m) (hqa : ¬ q ∣ a) :
    q ^ k ∣ dm m a := by
  have hc : (q ^ k).Coprime (m.gcd a) :=
    Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hq).2
      (fun h => hqa (dvd_trans h (Nat.gcd_dvd_right m a))))
  refine hc.dvd_of_dvd_mul_right ?_
  rw [dm, Nat.div_mul_cancel (Nat.gcd_dvd_left m a)]; exact hqm

theorem dvd_fpc {q k d : ℕ} (hqd : q ^ k ∣ d) (h2 : q ≠ 2 ∨ 2 ≤ k) (hq : q.Prime) :
    q ^ k ∣ fpc d := by
  unfold fpc
  split_ifs with h
  · rcases h2 with h2 | h2
    · have hc : (q ^ k).Coprime 2 :=
        Nat.Coprime.pow_left k ((Nat.coprime_primes hq Nat.prime_two).2 h2)
      refine hc.dvd_of_dvd_mul_left ?_
      rwa [Nat.mul_div_cancel' (show 2 ∣ d by omega)]
    · by_cases hq2 : q = 2
      · subst hq2
        have : 4 ∣ d := dvd_trans (by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num]; exact Nat.pow_dvd_pow 2 h2) hqd
        omega
      · have hc : (q ^ k).Coprime 2 :=
          Nat.Coprime.pow_left k ((Nat.coprime_primes hq Nat.prime_two).2 hq2)
        refine hc.dvd_of_dvd_mul_left ?_
        rwa [Nat.mul_div_cancel' (show 2 ∣ d by omega)]
  · exact hqd

theorem deficiency {y : ℕ} (hnf : ¬ fpc m ∣ dm m y) :
    ∃ q k : ℕ, q.Prime ∧ 1 ≤ k ∧ q ^ k ∣ fpc m ∧ ¬ q ^ k ∣ dm m y ∧ (q ≠ 2 ∨ 2 ≤ k) := by
  have hm0 : m ≠ 0 := NeZero.ne m
  have hf0 : fpc m ≠ 0 := fpc_ne_zero hm0
  have hd0 : dm m y ≠ 0 := by
    intro h0
    have := Nat.div_mul_cancel (Nat.gcd_dvd_left m y)
    rw [show m / m.gcd y = 0 from h0, zero_mul] at this
    exact hm0 this.symm
  rw [← Nat.factorization_le_iff_dvd hf0 hd0, Finsupp.le_def] at hnf
  push_neg at hnf
  obtain ⟨q, hq⟩ := hnf
  have hqp : q.Prime := by
    by_contra hnp
    simp [Nat.factorization_eq_zero_of_not_prime _ hnp] at hq
  refine ⟨q, (fpc m).factorization q, hqp, by omega, Nat.ordProj_dvd _ _,
    fun h => by rw [hqp.pow_dvd_iff_le_factorization hd0] at h; omega, ?_⟩
  by_cases hq2 : q = 2
  · subst hq2
    right
    have h2 : 2 ∣ fpc m := by
      have := Nat.ordProj_dvd (fpc m) 2
      exact dvd_trans (dvd_pow_self 2 (by omega)) this
    have h4 : 2 ^ 2 ∣ fpc m := by have := fpc_mod4 m; norm_num; omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hf0).1 h4
  · exact Or.inl hq2

theorem not_two_dvd {a : Fin 3 → ℕ} (hgcd : univ.gcd a = 1) {q : ℕ} (hq : q.Prime)
    (hn : q ∣ a 0 + a 1 + a 2) {j k : Fin 3} (hjk : j ≠ k) (hj : q ∣ a j) (hk : q ∣ a k) : False := by
  have H : ∀ t : Fin 3, ((a t : ℕ) : ZMod q) = 0 := by
    have hs : ((a 0 : ZMod q) + a 1 + a 2) = 0 := by
      have := (ZMod.natCast_eq_zero_iff _ _).2 hn; push_cast at this; exact this
    have hj' := (ZMod.natCast_eq_zero_iff _ _).2 hj
    have hk' := (ZMod.natCast_eq_zero_iff _ _).2 hk
    intro t
    fin_cases j <;> fin_cases k <;> fin_cases t <;> simp at hjk hj' hk' ⊢ <;>
      first | exact hj' | exact hk' | linear_combination hs - hj' - hk'
  have : q ∣ univ.gcd a := Finset.dvd_gcd (fun t _ => (ZMod.natCast_eq_zero_iff _ _).1 (H t))
  rw [hgcd] at this
  exact hq.one_lt.ne' (Nat.dvd_one.1 this)

theorem lemmaElim (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) (a : Fin 3 → ℕ) (e : Fin 3 → ℚ)
    (hsum : a 0 + a 1 + a 2 = p ^ r * m) (hgcd : univ.gcd a = 1)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (hfull : ∀ x ∈ univ.image a, ¬ p ∣ x → fpc m ∣ dm m x → classSum a e x = 0) :
    ∀ x ∈ univ.image a, ¬ p ∣ x → classSum a e x = 0 := by
  intro z hz hpz
  by_cases hzf : fpc m ∣ dm m z
  · exact hfull z hz hpz hzf
  refine lemmaIso_class hp7 hr hpm a e hP z hz hpz (fun y hy hyz hpy hEy hdiv => ?_)
  have hyf : ¬ fpc m ∣ dm m y := fun h => hEy (hfull y hy hpy h)
  obtain ⟨q, k, hq, hk, hqf, hqy, h2⟩ := deficiency hyf
  have hqm : q ^ k ∣ m := dvd_trans hqf (fpc_dvd m)
  have hqa : q ∣ y := by
    by_contra h; exact hqy (pp_dvd_dm hq hqm h)
  have hqz : ¬ q ∣ z := by
    intro h
    obtain ⟨jy, -, rfl⟩ := mem_image.1 hy
    obtain ⟨jz, -, rfl⟩ := mem_image.1 hz
    have hne : jy ≠ jz := fun h' => hyz (by rw [h'])
    have hqn : q ∣ a 0 + a 1 + a 2 := by
      rw [hsum]; exact dvd_mul_of_dvd_right (dvd_trans (dvd_pow_self q (by omega)) hqm) _
    exact not_two_dvd hgcd hq hqn hne hqa h
  have := dvd_fpc (pp_dvd_dm hq hqm hqz) h2 hq
  exact hqy (dvd_trans this hdiv)

end Cls

theorem witness_elim : ∀ x ∈ univ.image (![2, 5, 7] : Fin 3 → ℕ), ¬ 7 ∣ x →
    classSum ![2, 5, 7] ![0, 0, 1] x = 0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine lemmaElim (p := 7) (r := 1) (m := 2) (by norm_num) le_rfl (by norm_num) _ _
    (by decide) (by decide) ?_ ?_
  · intro χ ho _
    have := Erdos634.LemmaSC.crit_witness_14 χ ho
    simp [Fin.sum_univ_three, this]
  · intro x hx hpx _
    simp only [mem_image, mem_univ, true_and] at hx
    obtain ⟨j, rfl⟩ := hx
    fin_cases j
    · dsimp; simp [classSum, sum_filter, Fin.sum_univ_three]; try decide
    · dsimp; simp [classSum, sum_filter, Fin.sum_univ_three]; try decide
    · exact absurd (by decide) hpx

end Erdos634.LemmaSElim
end PackMod_20_03

section PackMod_20_04
open scoped Classical

namespace Erdos634.Geometry

def Tri.F3PrimeData (T : Tri) (α a b c ν : ℝ) : Prop :=
  0 < ν ∧ T.GridTriData α 1 (-1) 2 (-2) 0 3
    (ν * c ^ 2) (ν * (c * (2 * a + b))) (3 * ν * (a * (a + b)))

theorem Row8.lemmaW_F3prime_alpha (T : Tri) {α a b c ν : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.F3PrimeData α a b c ν) :
    T.flux (fAlpha α hα).weight = ν * (c ^ 2 - c * (2 * a + b) - 3 * a * (a + b))
      ∨ T.flux (fAlpha α hα).weight = -(ν * (c ^ 2 - c * (2 * a + b) - 3 * a * (a + b))) := by
  obtain ⟨-, hgrid⟩ := h
  unfold fAlpha
  rcases T.gridTriData_flux_pm hα hgrid 0 with h1 | h1
  · left
    rw [h1, if_pos (by decide), if_neg (by decide), if_neg (by decide)]
    ring
  · right
    rw [h1, if_pos (by decide), if_neg (by decide), if_neg (by decide)]
    ring

theorem Row8.lemmaW_F3prime_beta (T : Tri) {α a b c ν : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.F3PrimeData α a b c ν) :
    T.flux (fBeta α hα).weight = ν * (-(c ^ 2) - c * (2 * a + b) + 3 * a * (a + b))
      ∨ T.flux (fBeta α hα).weight = -(ν * (-(c ^ 2) - c * (2 * a + b) + 3 * a * (a + b))) := by
  obtain ⟨-, hgrid⟩ := h
  unfold fBeta
  rcases T.gridTriData_flux_pm hα hgrid 1 with h1 | h1
  · left
    rw [h1, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    ring
  · right
    rw [h1, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    ring

def Tri.F4PrimeData (T : Tri) (α a b c ν : ℝ) : Prop :=
  0 < ν ∧ T.GridTriData α 1 (-1) 0 2 2 (-1)
    (ν * (b * c)) (ν * (a * (a + 2 * b))) (ν * (c * (a + b)))

theorem Row8.lemmaW_F4prime_alpha (T : Tri) {α a b c ν : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.F4PrimeData α a b c ν) :
    T.flux (fAlpha α hα).weight = ν * (b * c - a * (a + 2 * b) - c * (a + b))
      ∨ T.flux (fAlpha α hα).weight = -(ν * (b * c - a * (a + 2 * b) - c * (a + b))) := by
  obtain ⟨-, hgrid⟩ := h
  unfold fAlpha
  rcases T.gridTriData_flux_pm hα hgrid 0 with h1 | h1
  · left
    rw [h1, if_pos (by decide), if_neg (by decide), if_neg (by decide)]
    ring
  · right
    rw [h1, if_pos (by decide), if_neg (by decide), if_neg (by decide)]
    ring

theorem Row8.lemmaW_F4prime_beta (T : Tri) {α a b c ν : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.F4PrimeData α a b c ν) :
    T.flux (fBeta α hα).weight = ν * (-(b * c) - a * (a + 2 * b) + c * (a + b))
      ∨ T.flux (fBeta α hα).weight = -(ν * (-(b * c) - a * (a + 2 * b) + c * (a + b))) := by
  obtain ⟨-, hgrid⟩ := h
  unfold fBeta
  rcases T.gridTriData_flux_pm hα hgrid 1 with h1 | h1
  · left
    rw [h1, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    ring
  · right
    rw [h1, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    ring

theorem Row8.F3prime_flux_alpha_simplified {a b c ν : ℝ} (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    ν * (c ^ 2 - c * (2 * a + b) - 3 * a * (a + b)) =
    ν * (-(2 * a ^ 2) - 2 * a * b + b ^ 2 - c * (2 * a + b)) := by
  linear_combination ν * hc2

theorem Row8.F3prime_flux_beta_simplified {a b c ν : ℝ} (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    ν * (-(c ^ 2) - c * (2 * a + b) + 3 * a * (a + b)) =
    ν * (2 * a ^ 2 + 2 * a * b - b ^ 2 - c * (2 * a + b)) := by
  linear_combination -ν * hc2

theorem Row8.F4prime_flux_alpha_simplified {a b c ν : ℝ} :
    ν * (b * c - a * (a + 2 * b) - c * (a + b)) = -(ν * a * (a + 2 * b + c)) := by
  ring

theorem Row8.F4prime_flux_beta_simplified {a b c ν : ℝ} :
    ν * (-(b * c) - a * (a + 2 * b) + c * (a + b)) = ν * a * (c - a - 2 * b) := by
  ring

end Erdos634.Geometry
end PackMod_20_04

section PackMod_20_05
namespace Erdos634.WallEdges

open Erdos634.Geometry

theorem endpoints_of_interior_max (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ) (p q : Plane) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t < 1) (hp : g p ≤ c) (hq : g q ≤ c)
    (hx : g (AffineMap.lineMap p q t) = c) :
    g p = c ∧ g q = c := by
  rw [AffineMap.apply_lineMap] at hx
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_eq_mul] at hx
  constructor <;> nlinarith

theorem edge_along_wall {N : ℕ} (D : Dissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (hwall : ∀ y ∈ D.target.carrier, g y ≤ c)
    (i : Fin N) (k : Fin 3) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (hx : g (AffineMap.lineMap ((D.tile i).pts k) ((D.tile i).pts (k + 1)) t) = c) :
    g ((D.tile i).pts k) = c ∧ g ((D.tile i).pts (k + 1)) = c := by
  have hsub := Erdos634.BaseSelection.tile_subset_target D i
  have hmem : ∀ j : Fin 3, (D.tile i).pts j ∈ (D.tile i).carrier := by
    intro j
    rw [Tri.carrier]
    exact subset_convexHull ℝ _ (Set.mem_range_self j)
  have hp : g ((D.tile i).pts k) ≤ c := hwall _ (hsub (hmem k))
  have hq : g ((D.tile i).pts (k + 1)) ≤ c := hwall _ (hsub (hmem (k + 1)))
  exact endpoints_of_interior_max g c _ _ t ht0 ht1 hp hq hx

def WallEdge {N : ℕ} (D : Dissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ) (p : Fin N × Fin 3) : Prop :=
  g ((D.tile p.1).pts p.2) = c ∧ g ((D.tile p.1).pts (p.2 + 1)) = c

theorem mem_segment_interior {p q x : Plane} (hx : x ∈ segment ℝ p q) (hp : x ≠ p) (hq : x ≠ q) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x = AffineMap.lineMap p q t := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hx
  have hu0 : u ≠ 0 := by rintro rfl; exact hq (by simp_all)
  have hv0 : v ≠ 0 := by rintro rfl; exact hp (by simp_all)
  refine ⟨v, lt_of_le_of_ne hv (Ne.symm hv0), by
    rcases lt_or_eq_of_le hu with h | h
    · linarith
    · exact absurd h.symm hu0, ?_⟩
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, smul_sub]
  have : u = 1 - v := by linarith
  rw [this]
  module

theorem base_covered_by_wall_edges {N : ℕ} (D : Dissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (hwall : ∀ y ∈ D.target.carrier, g y ≤ c) (a b : Plane) (hab : a ≠ b)
    (hbase : segment ℝ a b ⊆ frontier D.target.carrier)
    (hline : ∀ y ∈ segment ℝ a b, g y = c) :
    segment ℝ a b ⊆ ⋃ p ∈ {p : Fin N × Fin 3 | WallEdge D g c p}, (D.tile p.1).edge p.2 := by
  classical
  set U : Set Plane := ⋃ p ∈ {p : Fin N × Fin 3 | WallEdge D g c p}, (D.tile p.1).edge p.2 with hU
  
  have hUclosed : IsClosed U := by
    rw [hU]
    exact Set.Finite.isClosed_biUnion (Set.toFinite _)
      (fun p _ => (D.tile p.1).isClosed_edge p.2)
  
  set V : Set Plane := Set.range (fun p : Fin N × Fin 3 => (D.tile p.1).pts p.2) with hV
  have hVfin : V.Finite := Set.finite_range _
  
  have hoff : segment ℝ a b \ V ⊆ U := by
    rintro x ⟨hxs, hxv⟩
    obtain ⟨i, k, hxe⟩ := Erdos634.BaseSelection.frontier_subset_edges D (hbase hxs)
    have hne : ∀ j : Fin 3, x ≠ (D.tile i).pts j := by
      intro j hj; exact hxv ⟨(i, j), hj.symm⟩
    rw [Tri.edge] at hxe
    obtain ⟨t, ht0, ht1, hxt⟩ := mem_segment_interior hxe (hne k) (hne (k + 1))
    have hgc : g (AffineMap.lineMap ((D.tile i).pts k) ((D.tile i).pts (k + 1)) t) = c := by
      rw [← hxt]; exact hline x hxs
    have hw := edge_along_wall D g c hwall i k t ht0 ht1 hgc
    exact Set.mem_biUnion (show (i, k) ∈ {p : Fin N × Fin 3 | WallEdge D g c p} from hw)
      (by rw [Tri.edge]; exact hxt ▸ hxe)
  
  intro x hx
  have := Erdos634.SegmentDense.subset_closure_diff_finite hab hVfin hx
  exact hUclosed.closure_subset (closure_mono hoff this)

end Erdos634.WallEdges
end PackMod_20_05

section PackMod_20_06
open scoped Classical

namespace Erdos634.Geometry

def Tri.F3Data (T : Tri) (α a b c ν : ℝ) : Prop :=
  0 < ν ∧ T.GridTriData α 0 1 0 2 3 (-3) (ν * c ^ 2) (ν * (c * (a + 2 * b))) (3 * ν * (b * (a + b)))

theorem Row8.lemmaW_F3_alpha (T : Tri) {α a b c ν : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.F3Data α a b c ν) :
    T.flux (fAlpha α hα).weight = ν * (-(c ^ 2) - c * (a + 2 * b) + 3 * b * (a + b))
      ∨ T.flux (fAlpha α hα).weight = -(ν * (-(c ^ 2) - c * (a + 2 * b) + 3 * b * (a + b))) := by
  obtain ⟨-, hgrid⟩ := h
  unfold fAlpha
  rcases T.gridTriData_flux_pm hα hgrid 0 with h1 | h1
  · left
    rw [h1, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    ring
  · right
    rw [h1, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    ring

theorem Row8.lemmaW_F3_beta (T : Tri) {α a b c ν : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.F3Data α a b c ν) :
    T.flux (fBeta α hα).weight = ν * (c ^ 2 - c * (a + 2 * b) - 3 * b * (a + b))
      ∨ T.flux (fBeta α hα).weight = -(ν * (c ^ 2 - c * (a + 2 * b) - 3 * b * (a + b))) := by
  obtain ⟨-, hgrid⟩ := h
  unfold fBeta
  rcases T.gridTriData_flux_pm hα hgrid 1 with h1 | h1
  · left
    rw [h1, if_pos (by decide), if_neg (by decide), if_neg (by decide)]
    ring
  · right
    rw [h1, if_pos (by decide), if_neg (by decide), if_neg (by decide)]
    ring

theorem Row8.F3_flux_alpha_simplified {a b c ν : ℝ} (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    ν * (-(c ^ 2) - c * (a + 2 * b) + 3 * b * (a + b)) =
    ν * (-(a ^ 2) + 2 * a * b + 2 * b ^ 2 - c * (a + 2 * b)) := by
  linear_combination -ν * hc2

theorem Row8.F3_flux_beta_simplified {a b c ν : ℝ} (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    ν * (c ^ 2 - c * (a + 2 * b) - 3 * b * (a + b)) =
    ν * (a ^ 2 - 2 * a * b - 2 * b ^ 2 - c * (a + 2 * b)) := by
  linear_combination ν * hc2

theorem F3Data_angle_sum (α β : ℝ) (hβ : β = Real.pi / 3 - α) (hα0 : 0 < α)
    (hαβ : α < Real.pi / 3) :
    0 < α ∧ 0 < 2 * α ∧ 0 < 3 * β ∧
    α + 2 * α + 3 * β = Real.pi := by
  have hpi := Real.pi_pos
  refine ⟨hα0, by linarith, by rw [hβ]; linarith, ?_⟩
  rw [hβ]; ring

end Erdos634.Geometry
end PackMod_20_06

section PackMod_20_07
open scoped Classical

namespace Erdos634.Geometry

def Tri.F1Data (T : Tri) (α a b c μ : ℝ) : Prop :=
  0 < μ ∧ T.GridTriData α 0 1 1 0 2 (-1) (μ * a) (μ * c) (μ * (a + b))

theorem Row7.lemmaW_alpha (T : Tri) {α a b c μ : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.F1Data α a b c μ) :
    T.flux (fAlpha α hα).weight = μ * (2 * a + b - c)
      ∨ T.flux (fAlpha α hα).weight = -(μ * (2 * a + b - c)) := by
  obtain ⟨-, hgrid⟩ := h
  unfold fAlpha
  rcases T.gridTriData_flux_pm hα hgrid 0 with h1 | h1
  · right
    rw [h1, if_neg (by decide), if_pos (by decide), if_neg (by decide)]
    ring
  · left
    rw [h1, if_neg (by decide), if_pos (by decide), if_neg (by decide)]
    ring

theorem Row7.lemmaW_beta (T : Tri) {α a b c μ : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.F1Data α a b c μ) :
    T.flux (fBeta α hα).weight = μ * (2 * a + b + c)
      ∨ T.flux (fBeta α hα).weight = -(μ * (2 * a + b + c)) := by
  obtain ⟨-, hgrid⟩ := h
  unfold fBeta
  rcases T.gridTriData_flux_pm hα hgrid 1 with h1 | h1
  · left
    rw [h1, if_pos (by decide), if_pos (by decide), if_pos (by decide)]
    ring
  · right
    rw [h1, if_pos (by decide), if_pos (by decide), if_pos (by decide)]
    ring

theorem F1Data_angle_sum (α β : ℝ) (hβ : β = Real.pi / 3 - α) (hα0 : 0 < α) (hαβ : α < Real.pi / 3) :
    0 < α ∧ 0 < Real.pi / 3 ∧ 0 < Real.pi / 3 + β ∧ α + Real.pi / 3 + (Real.pi / 3 + β) = Real.pi := by
  have hpi := Real.pi_pos
  refine ⟨hα0, by positivity, by rw [hβ]; linarith, ?_⟩
  rw [hβ]; ring

theorem F1Data_sides_consistent (a b μ : ℝ) (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    ∃ c : ℝ, 0 < c ∧ c ^ 2 = a ^ 2 + a * b + b ^ 2 ∧ 0 < μ * a ∧ 0 < μ * c ∧ 0 < μ * (a + b) := by
  refine ⟨Real.sqrt (a ^ 2 + a * b + b ^ 2), Real.sqrt_pos.mpr (by positivity),
    Real.sq_sqrt (by positivity), by positivity, ?_, by positivity⟩
  exact mul_pos hμ (Real.sqrt_pos.mpr (by positivity))

end Erdos634.Geometry
end PackMod_20_07

section PackMod_20_08
open scoped Classical

namespace Erdos634.Geometry

def Tri.F2Data (T : Tri) (α a b c ν : ℝ) : Prop :=
  0 < ν ∧ T.GridTriData α 0 2 2 (-2) 1 0 (ν * (a * (a + 2 * b))) (ν * (b * (2 * a + b))) (ν * c ^ 2)

theorem Row8.lemmaW_F2_alpha (T : Tri) {α a b c ν : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.F2Data α a b c ν) :
    T.flux (fAlpha α hα).weight = ν * (c ^ 2 - a * (a + 2 * b) - b * (2 * a + b))
      ∨ T.flux (fAlpha α hα).weight = -(ν * (c ^ 2 - a * (a + 2 * b) - b * (2 * a + b))) := by
  obtain ⟨-, hgrid⟩ := h
  unfold fAlpha
  rcases T.gridTriData_flux_pm hα hgrid 0 with h1 | h1
  · left
    rw [h1, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    ring
  · right
    rw [h1, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    ring

theorem Row8.lemmaW_F2_beta (T : Tri) {α a b c ν : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.F2Data α a b c ν) :
    T.flux (fBeta α hα).weight = ν * (c ^ 2 - a * (a + 2 * b) - b * (2 * a + b))
      ∨ T.flux (fBeta α hα).weight = -(ν * (c ^ 2 - a * (a + 2 * b) - b * (2 * a + b))) := by
  obtain ⟨-, hgrid⟩ := h
  unfold fBeta
  rcases T.gridTriData_flux_pm hα hgrid 1 with h1 | h1
  · left
    rw [h1, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    ring
  · right
    rw [h1, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    ring

theorem Row8.F2_flux_eq_neg3ab {a b c ν : ℝ} (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    ν * (c ^ 2 - a * (a + 2 * b) - b * (2 * a + b)) = -(3 * ν * a * b) := by
  linear_combination ν * hc2

theorem F2Data_angle_sum (α β : ℝ) (hβ : β = Real.pi / 3 - α) (hα0 : 0 < α)
    (hαβ : α < Real.pi / 3) :
    0 < 2 * α ∧ 0 < 2 * β ∧ 0 < Real.pi / 3 ∧
    2 * α + 2 * β + Real.pi / 3 = Real.pi := by
  have hpi := Real.pi_pos
  refine ⟨by linarith, by rw [hβ]; linarith, by linarith, ?_⟩
  rw [hβ]; ring

end Erdos634.Geometry
end PackMod_20_08

section PackMod_20_09
namespace Erdos634.WallFace

open Erdos634.Geometry

theorem affine_barycentric (T : Tri) (g : Plane →ᵃ[ℝ] ℝ) (y : Plane) :
    g y = (T.basis.coord 0 y) * g (T.pts 0) + (T.basis.coord 1 y) * g (T.pts 1)
        + (T.basis.coord 2 y) * g (T.pts 2) := by
  have h := T.basis.affineCombination_coord_eq_self (k := ℝ) y
  have hw : ∑ i : Fin 3, T.basis.coord i y = 1 := T.basis.sum_coord_apply_eq_one y
  have hm := Finset.map_affineCombination (Finset.univ : Finset (Fin 3)) (⇑T.basis)
    (fun i => T.basis.coord i y) hw g
  rw [h] at hm
  rw [hm, Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three]
  rfl

theorem face_eq_edge (T : Tri) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (h0 : g (T.pts 0) = c) (h1 : g (T.pts 1) = c) (h2 : g (T.pts 2) < c)
    {y : Plane} (hy : y ∈ T.carrier) (hgy : g y = c) :
    y ∈ T.edge 0 := by
  have hnn : ∀ j, 0 ≤ T.basis.coord j y := by
    have hy' : y ∈ T.carrier := hy
    rw [T.carrier_eq_nonneg_coord] at hy'
    exact hy'
  have hw : T.basis.coord 0 y + T.basis.coord 1 y + T.basis.coord 2 y = 1 := by
    have := T.basis.sum_coord_apply_eq_one (k := ℝ) y
    rwa [Fin.sum_univ_three] at this
  have hbar := affine_barycentric T g y
  rw [h0, h1, hgy] at hbar
  
  have hz : T.basis.coord 2 y = 0 := by
    by_contra hne
    have hpos : 0 < T.basis.coord 2 y := lt_of_le_of_ne (hnn 2) (Ne.symm hne)
    have hc : c = T.basis.coord 0 y * c + T.basis.coord 1 y * c
        + T.basis.coord 2 y * g (T.pts 2) := hbar
    have : T.basis.coord 0 y * c + T.basis.coord 1 y * c
        = (1 - T.basis.coord 2 y) * c := by rw [← hw]; ring
    rw [this] at hc
    nlinarith [hpos, h2]
  have hseg := Erdos634.BaseSelection.coord_zero_mem_segment T 2 y hz hnn
  rw [Tri.edge]
  simpa using hseg

end Erdos634.WallFace
end PackMod_20_09

section PackMod_20_10
open scoped Classical

namespace Erdos634.Geometry

def Tri.BaseAlphaData (T : Tri) (α a b c μ : ℝ) : Prop :=
  0 < μ ∧ T.GridTriData α 0 1 0 1 3 (-2) (μ * c) (μ * c) (μ * (a + 2 * b))

theorem Row9.lemmaCF_alpha (T : Tri) {α a b c μ : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.BaseAlphaData α a b c μ) :
    T.flux (fAlpha α hα).weight = μ * (a + 2 * b - 2 * c)
      ∨ T.flux (fAlpha α hα).weight = -(μ * (a + 2 * b - 2 * c)) := by
  obtain ⟨-, hgrid⟩ := h
  unfold fAlpha
  rcases T.gridTriData_flux_pm hα hgrid 0 with h1 | h1
  · left
    rw [h1, if_neg (by decide), if_pos (by decide)]
    ring
  · right
    rw [h1, if_neg (by decide), if_pos (by decide)]
    ring

theorem Row9.lemmaCF_beta (T : Tri) {α a b c μ : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.BaseAlphaData α a b c μ) :
    T.flux (fBeta α hα).weight = μ * (a + 2 * b + 2 * c)
      ∨ T.flux (fBeta α hα).weight = -(μ * (a + 2 * b + 2 * c)) := by
  obtain ⟨-, hgrid⟩ := h
  unfold fBeta
  rcases T.gridTriData_flux_pm hα hgrid 1 with h1 | h1
  · left
    rw [h1, if_pos (by decide), if_pos (by decide)]
    ring
  · right
    rw [h1, if_pos (by decide), if_pos (by decide)]
    ring

theorem BaseAlphaData_angle_sum (α : ℝ) (hα0 : 0 < α) (hαlt : α < Real.pi / 2) :
    0 < α ∧ 0 < Real.pi - 2 * α ∧ α + α + (Real.pi - 2 * α) = Real.pi := by
  exact ⟨hα0, by linarith, by ring⟩

theorem BaseAlphaData_sides_consistent (a b μ : ℝ) (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    ∃ c : ℝ, 0 < c ∧ c ^ 2 = a ^ 2 + a * b + b ^ 2 ∧ 0 < μ * c ∧ 0 < μ * (a + 2 * b) := by
  refine ⟨Real.sqrt (a ^ 2 + a * b + b ^ 2), Real.sqrt_pos.mpr (by positivity),
    Real.sq_sqrt (by positivity), by positivity, by positivity⟩

end Erdos634.Geometry
end PackMod_20_10

section PackMod_20_11
open scoped Classical

namespace Erdos634.Geometry

def Tri.F4Data (T : Tri) (α a b c ν : ℝ) : Prop :=
  0 < ν ∧ T.GridTriData α 0 1 2 (-2) 1 1 (ν * (a * c)) (ν * (b * (2 * a + b))) (ν * (c * (a + b)))

theorem Row8.lemmaW_F4_alpha (T : Tri) {α a b c ν : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.F4Data α a b c ν) :
    T.flux (fAlpha α hα).weight = ν * b * (2 * a + b - c)
      ∨ T.flux (fAlpha α hα).weight = -(ν * b * (2 * a + b - c)) := by
  obtain ⟨-, hgrid⟩ := h
  unfold fAlpha
  rcases T.gridTriData_flux_pm hα hgrid 0 with h1 | h1
  · right
    rw [h1, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    ring
  · left
    rw [h1, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
    ring

theorem Row8.lemmaW_F4_beta (T : Tri) {α a b c ν : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.F4Data α a b c ν) :
    T.flux (fBeta α hα).weight = ν * b * (2 * a + b + c)
      ∨ T.flux (fBeta α hα).weight = -(ν * b * (2 * a + b + c)) := by
  obtain ⟨-, hgrid⟩ := h
  unfold fBeta
  rcases T.gridTriData_flux_pm hα hgrid 1 with h1 | h1
  · right
    rw [h1, if_pos (by decide), if_neg (by decide), if_neg (by decide)]
    ring
  · left
    rw [h1, if_pos (by decide), if_neg (by decide), if_neg (by decide)]
    ring

theorem F4Data_angle_sum (α β : ℝ) (hβ : β = Real.pi / 3 - α) (hα0 : 0 < α)
    (hαβ : α < Real.pi / 3) :
    0 < α ∧ 0 < 2 * β ∧ 0 < α + Real.pi / 3 ∧
    α + 2 * β + (α + Real.pi / 3) = Real.pi := by
  have hpi := Real.pi_pos
  refine ⟨hα0, by rw [hβ]; linarith, by linarith, ?_⟩
  rw [hβ]; ring

end Erdos634.Geometry
end PackMod_20_11

section PackMod_20_12
open scoped Classical

namespace Erdos634.Geometry

variable {N : ℕ}

theorem Tri.oppLen_succ (T : Tri) (v : Fin 3) : T.oppLen (v + 1) = dist (T.pts (v + 2)) (T.pts v) := by
  unfold Tri.oppLen
  rw [show v + 1 + 1 = v + 2 by fin_cases v <;> rfl, show v + 1 + 2 = v by fin_cases v <;> rfl]

theorem Tri.oppLen_succ2 (T : Tri) (v : Fin 3) : T.oppLen (v + 2) = dist (T.pts (v + 1)) (T.pts v) := by
  unfold Tri.oppLen
  rw [show v + 2 + 1 = v by fin_cases v <;> rfl, show v + 2 + 2 = v + 1 by fin_cases v <;> rfl,
    dist_comm]

theorem Tri.sum_rot (T : Tri) (n : ℕ) (v : Fin 3) :
    ∑ k, T.oppLen k ^ n = T.oppLen v ^ n + T.oppLen (v + 1) ^ n + T.oppLen (v + 2) ^ n := by
  rw [Fin.sum_univ_three]
  have hv : v = 0 ∨ v = 1 ∨ v = 2 := by fin_cases v <;> simp
  rcases hv with rfl | rfl | rfl
  · rfl
  · show _ = T.oppLen 1 ^ n + T.oppLen 2 ^ n + T.oppLen 0 ^ n; ring
  · show _ = T.oppLen 2 ^ n + T.oppLen 0 ^ n + T.oppLen 1 ^ n; ring

theorem Tri.sum_perm (T : Tri) (n : ℕ) (σ : Equiv.Perm (Fin 3)) :
    ∑ k, T.oppLen k ^ n = T.oppLen (σ 0) ^ n + T.oppLen (σ 1) ^ n + T.oppLen (σ 2) ^ n := by
  rw [← Equiv.sum_comp σ (fun k => T.oppLen k ^ n), Fin.sum_univ_three]

theorem Tri.oppLen_lt (T : Tri) (v : Fin 3) : T.oppLen v < T.oppLen (v + 1) + T.oppLen (v + 2) := by
  have h := T.strict_triangle' v
  rw [T.oppLen_succ, T.oppLen_succ2]
  have e := dist_comm (T.pts v) (T.pts (v + 2))
  show dist (T.pts (v + 1)) (T.pts (v + 2)) < _
  linarith

theorem Tri.oppLen_lt_perm (T : Tri) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    2 * T.oppLen (σ i) < T.oppLen (σ 0) + T.oppLen (σ 1) + T.oppLen (σ 2) := by
  have h := T.oppLen_lt (σ i)
  have s1 := T.sum_rot 1 (σ i)
  have s2 := T.sum_perm 1 σ
  simp only [pow_one] at s1 s2
  linarith

theorem Tri.lawCos (T : Tri) (v : Fin 3) :
    T.oppLen v ^ 2 = T.oppLen (v + 1) ^ 2 + T.oppLen (v + 2) ^ 2
      - 2 * T.oppLen (v + 1) * T.oppLen (v + 2) * Real.cos (T.angleAt v) := by
  have hlaw :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle
      (T.pts (v + 1)) (T.pts v) (T.pts (v + 2))
  rw [T.oppLen_succ, T.oppLen_succ2]
  show dist (T.pts (v + 1)) (T.pts (v + 2)) ^ 2 = _ - _ * Real.cos
    (EuclideanGeometry.angle (T.pts (v + 1)) (T.pts v) (T.pts (v + 2)))
  linear_combination hlaw

theorem Tri.lawCos_perm (T : Tri) (σ : Equiv.Perm (Fin 3)) :
    T.oppLen (σ 2) ^ 2 = T.oppLen (σ 0) ^ 2 + T.oppLen (σ 1) ^ 2
      - 2 * T.oppLen (σ 0) * T.oppLen (σ 1) * Real.cos (T.angleAt (σ 2)) := by
  have hl := T.lawCos (σ 2)
  have r1 := T.sum_rot 1 (σ 2)
  have p1 := T.sum_perm 1 σ
  have r2 := T.sum_rot 2 (σ 2)
  have p2 := T.sum_perm 2 σ
  simp only [pow_one] at r1 p1
  set x := T.oppLen (σ 2 + 1)
  set y := T.oppLen (σ 2 + 2)
  set A := T.oppLen (σ 0)
  set B := T.oppLen (σ 1)
  set C := T.oppLen (σ 2)
  set co := Real.cos (T.angleAt (σ 2))
  have hs1 : x + y = A + B := by linarith
  have hs2 : x ^ 2 + y ^ 2 = A ^ 2 + B ^ 2 := by linarith
  linear_combination hl + (1 + co) * hs2 - co * (x + y + A + B) * hs1

theorem Tri.four_detTri_sq_sym (T : Tri) :
    4 * Erdos634.AreaDet.detTri T ^ 2
      = (∑ k, T.oppLen k ^ 2) ^ 2 - 2 * ∑ k, T.oppLen k ^ 4 := by
  rw [T.four_detTri_sq, Fin.sum_univ_three, Fin.sum_univ_three]
  ring

noncomputable def wAt (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (b : ZMod 2)
    (anc : Real.Angle) : GridChar ℝ :=
  GridChar.rankn 3 (by norm_num) (by decide) α hα b anc

theorem wAt_sq (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (b : ZMod 2) (anc : Real.Angle) :
    ∀ l ∈ (wAt α hα b anc).L, (wAt α hα b anc).chi l * (wAt α hα b anc).chi l = 1 :=
  GridChar.rankn_sq _ _ _ _ _ _ _

theorem wAt_form (α : ℝ) (j k : ℤ) :
    ((j : ℝ) * (Real.pi / 3) + (k : ℝ) * α) = ((j : ℝ) * (Real.pi / ((3 : ℕ) : ℝ)) + (k : ℝ) * α) := by
  push_cast; ring

theorem wAt_mem (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (b : ZMod 2) (anc : Real.Angle)
    (j k : ℤ) : (((j : ℝ) * (Real.pi / 3) + (k : ℝ) * α : ℝ) : Real.Angle) ∈ (wAt α hα b anc).L := by
  rw [wAt_form]
  exact GridChar.rankn_mem _ _ _ _ _ _ _ _ _

theorem wAt_chi (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (b : ZMod 2) (anc : Real.Angle)
    (j k : ℤ) :
    (wAt α hα b anc).chi (((j : ℝ) * (Real.pi / 3) + (k : ℝ) * α : ℝ) : Real.Angle)
      = if (j : ZMod 2) + b * (k : ZMod 2) = 0 then 1 else -1 := by
  rw [wAt_form]
  exact GridChar.rankn_chi _ _ _ _ _ _ _ _ _

theorem wAt_tileValue (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (b : ZMod 2)
    (anc : Real.Angle) (T : Tri) : (wAt α hα b anc).tileValue T = (wAt α hα b 0).tileValue T := rfl

def Tri.SixtyData (T : Tri) (α a b c : ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3),
    T.angleAt (σ 0) = α ∧ T.oppLen (σ 0) = a ∧
    T.angleAt (σ 1) = 2 * Real.pi / 3 - α ∧ T.oppLen (σ 1) = b ∧
    T.angleAt (σ 2) = Real.pi / 3 ∧ T.oppLen (σ 2) = c

theorem Tri.sixty_angles_mem {T : Tri} {α a b c : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.SixtyData α a b c) (b' : ZMod 2) (anc : Real.Angle) :
    ∀ j, ((T.angleAt j : ℝ) : Real.Angle) ∈ (wAt α hα b' anc).L := by
  obtain ⟨σ, h0, -, h1, -, h2, -⟩ := h
  intro j
  obtain ⟨k, rfl⟩ := σ.surjective j
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl
  · rw [h0, show ((α : ℝ) : Real.Angle)
        = ((((0 : ℤ) : ℝ) * (Real.pi / 3) + ((1 : ℤ) : ℝ) * α : ℝ) : Real.Angle) by
          congr 1; push_cast; ring]
    exact wAt_mem _ _ _ _ _ _
  · rw [h1, show 2 * Real.pi / 3 - α = ((2 : ℤ) : ℝ) * (Real.pi / 3) + ((-1 : ℤ) : ℝ) * α by
      push_cast; ring]
    exact wAt_mem _ _ _ _ _ _
  · rw [h2, show Real.pi / 3 = ((1 : ℤ) : ℝ) * (Real.pi / 3) + ((0 : ℤ) : ℝ) * α by push_cast; ring]
    exact wAt_mem _ _ _ _ _ _

theorem sixty_tileValue (T : Tri) {α a b c : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.SixtyData α a b c) (b' : ZMod 2) :
    (wAt α hα b' 0).tileValue T
      = (if ((3 : ℤ) : ZMod 2) + b' * ((-1 : ℤ) : ZMod 2) = 0 then 1 else -1) * a
        + (if ((1 : ℤ) : ZMod 2) + b' * ((1 : ℤ) : ZMod 2) = 0 then 1 else -1) * b
        + (if ((2 : ℤ) : ZMod 2) + b' * ((0 : ℤ) : ZMod 2) = 0 then 1 else -1) * c := by
  obtain ⟨σ, h0, o0, h1, o1, h2, o2⟩ := h
  unfold GridChar.tileValue
  rw [← Equiv.sum_comp σ (fun j => (wAt α hα b' 0).chi
      ((Real.pi - T.angleAt j : ℝ) : Real.Angle) * T.oppLen j), Fin.sum_univ_three]
  rw [h0, o0, h1, o1, h2, o2,
    show Real.pi - α = ((3 : ℤ) : ℝ) * (Real.pi / 3) + ((-1 : ℤ) : ℝ) * α by push_cast; ring,
    show Real.pi - (2 * Real.pi / 3 - α) = ((1 : ℤ) : ℝ) * (Real.pi / 3) + ((1 : ℤ) : ℝ) * α by
      push_cast; ring,
    show Real.pi - Real.pi / 3 = ((2 : ℤ) : ℝ) * (Real.pi / 3) + ((0 : ℤ) : ℝ) * α by
      push_cast; ring,
    wAt_chi, wAt_chi, wAt_chi]

theorem sixty_tileValue_one (T : Tri) {α a b c : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.SixtyData α a b c) : (wAt α hα 0 0).tileValue T = -(a + b - c) := by
  rw [sixty_tileValue T hα h 0, if_neg (by decide), if_neg (by decide), if_pos (by decide)]
  ring

theorem sixty_tileValue_two (T : Tri) {α a b c : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (h : T.SixtyData α a b c) : (wAt α hα 1 0).tileValue T = a + b + c := by
  rw [sixty_tileValue T hα h 1, if_pos (by decide), if_pos (by decide), if_pos (by decide)]
  ring

theorem Row5.equilateral_boundary (D : CongruentDissection N) {α : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (b' : ZMod 2)
    (hmodel : ∀ k, ((D.model.angleAt k : ℝ) : Real.Angle)
      ∈ (wAt α hα b' (D.target.leftUnit 0).angle).L)
    (hP : ∀ k, D.target.angleAt k = Real.pi / 3) :
    D.target.oppLen 1 = D.target.oppLen 0 ∧ D.target.oppLen 2 = D.target.oppLen 0 ∧
    ∃ S : ℤ, (2 : ℤ) ∣ S - N ∧ |S| ≤ N ∧
      (S : ℝ) * (wAt α hα b' 0).tileValue D.model = 3 * D.target.oppLen 0 := by
  set anc := (D.target.leftUnit 0).angle with hancdef
  have e3 : Real.pi / 3 = ((1 : ℤ) : ℝ) * (Real.pi / 3) + ((0 : ℤ) : ℝ) * α := by push_cast; ring
  have htarget : ∀ k, ((D.target.angleAt k : ℝ) : Real.Angle) ∈ (wAt α hα b' anc).L := by
    intro k; rw [hP k, e3]; exact wAt_mem _ _ _ _ _ _
  have hchi : (wAt α hα b' anc).chi ((Real.pi / 3 : ℝ) : Real.Angle) = -1 := by
    rw [e3, wAt_chi, if_neg]
    have h1 : ((1 : ℤ) : ZMod 2) = 1 := by decide
    have h0 : ((0 : ℤ) : ZMod 2) = 0 := by decide
    rw [h1, h0, mul_zero, add_zero]
    decide
  
  have hsin : 0 < Real.sin (Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have l01 := D.target.lawSin 0 1
  have l02 := D.target.lawSin 0 2
  rw [hP 0, hP 1] at l01
  rw [hP 0, hP 2] at l02
  have e1 : D.target.oppLen 1 = D.target.oppLen 0 := mul_left_cancel₀ hsin.ne' l01
  have e2 : D.target.oppLen 2 = D.target.oppLen 0 := mul_left_cancel₀ hsin.ne' l02
  refine ⟨e1, e2, ?_⟩
  have hPK : (wAt α hα b' anc).paperK D.target = 3 * D.target.oppLen 0 := by
    unfold GridChar.paperK
    rw [Fin.sum_univ_three, hP 0, hP 1, hP 2, hchi, e1, e2]
    ring
  obtain ⟨S, hS2, hSN, hSe⟩ := D.triangle_boundary_anchor (wAt α hα b' anc) (wAt_sq _ _ _ _)
    hmodel htarget 0 rfl
  rw [show (0 : Fin 3) + 2 = 2 from rfl, hP 2, hchi, hPK,
    ← GridChar.tileValue_eq_paperK _ (wAt_sq _ _ _ _) _ hmodel, wAt_tileValue] at hSe
  exact ⟨S, hS2, hSN, by linear_combination hSe⟩

theorem Row5.area (D : CongruentDissection N) (σ : Equiv.Perm (Fin 3)) {a b c κ : ℝ}
    (ha : D.model.oppLen (σ 0) = a) (hb : D.model.oppLen (σ 1) = b) (hc : D.model.oppLen (σ 2) = c)
    (hκ : κ ^ 2 = 1) (hcos : c ^ 2 = a ^ 2 + b ^ 2 + κ * a * b)
    (hP1 : D.target.oppLen 1 = D.target.oppLen 0) (hP2 : D.target.oppLen 2 = D.target.oppLen 0) :
    D.target.oppLen 0 ^ 2 = N * a * b := by
  have hA := D.abs_detTri_target
  have hT := D.target.four_detTri_sq_sym
  have hM := D.model.four_detTri_sq_sym
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hP1, hP2] at hT
  rw [D.model.sum_perm 2 σ, D.model.sum_perm 4 σ, ha, hb, hc] at hM
  have hsq : Erdos634.AreaDet.detTri D.target ^ 2
      = (N : ℝ) ^ 2 * Erdos634.AreaDet.detTri D.model ^ 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hA
    simp only [mul_pow, sq_abs] at h
    exact h
  have ha0 : 0 < a := ha ▸ D.model.oppLen_pos (σ 0)
  have hb0 : 0 < b := hb ▸ D.model.oppLen_pos (σ 1)
  have hS0 : 0 < D.target.oppLen 0 := D.target.oppLen_pos 0
  set S := D.target.oppLen 0
  
  have h4 : (S ^ 2) ^ 2 = ((N : ℝ) * a * b) ^ 2 := by
    have eT : 4 * Erdos634.AreaDet.detTri D.target ^ 2 = 3 * S ^ 4 := by rw [hT]; ring
    have eM : 4 * Erdos634.AreaDet.detTri D.model ^ 2 = 3 * a ^ 2 * b ^ 2 := by
      rw [hM]
      linear_combination (-(a ^ 2 * b ^ 2)) * hκ - (c ^ 2 - a ^ 2 - b ^ 2 + κ * a * b) * hcos
    linear_combination (-1 / 3 : ℝ) * eT + ((N : ℝ) ^ 2 / 3) * eM + (4 / 3 : ℝ) * hsq
  have hN0 : (0 : ℝ) ≤ N * a * b := mul_nonneg (mul_nonneg (Nat.cast_nonneg N) ha0.le) hb0.le
  exact (pow_left_inj₀ (sq_nonneg S) hN0 two_ne_zero).mp h4

theorem Row5.prime_pin (hN : N.Prime) (s t : ℤ) (hs1 : 1 ≤ s) (hsN : s ≤ N) (ht1 : 1 ≤ t)
    (htN : t ≤ N) (hst : s * t = 3 * N) : (s = 3 ∧ t = N) ∨ (s = N ∧ t = 3) := by
  lift s to ℕ using (by omega)
  lift t to ℕ using (by omega)
  have hst' : s * t = 3 * N := by exact_mod_cast hst
  have hsN' : s ≤ N := by exact_mod_cast hsN
  have htN' : t ≤ N := by exact_mod_cast htN
  have hs1' : 1 ≤ s := by exact_mod_cast hs1
  have ht1' : 1 ≤ t := by exact_mod_cast ht1
  have hNpos := hN.pos
  have hdvd : N ∣ s * t := ⟨3, by rw [hst']; ring⟩
  rcases (Nat.Prime.dvd_mul hN).mp hdvd with h | h
  · have hs : s = N := le_antisymm hsN' (Nat.le_of_dvd (by omega) h)
    subst hs
    have : t = 3 := by
      have h' : s * t = s * 3 := by rw [hst']; ring
      exact Nat.eq_of_mul_eq_mul_left hNpos h'
    right; exact ⟨rfl, by exact_mod_cast this⟩
  · have ht : t = N := le_antisymm htN' (Nat.le_of_dvd (by omega) h)
    subst ht
    have : s = 3 := by
      have h' : t * s = t * 3 := by rw [mul_comm, hst']; ring
      exact Nat.eq_of_mul_eq_mul_left hNpos h'
    left; exact ⟨by exact_mod_cast this, rfl⟩

theorem Row5.theoremE_twoPiThree (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoPiThreeData α a b c)
    (hP : ∀ k, D.target.angleAt k = Real.pi / 3) :
    ∃ s t : ℤ, (2 : ℤ) ∣ s - N ∧ (2 : ℤ) ∣ t - N ∧ 1 ≤ s ∧ s ≤ N ∧ 1 ≤ t ∧ t ≤ N ∧
      (s : ℝ) * (c + a - b) = 3 * D.target.oppLen 0 ∧
      (t : ℝ) * (c + b - a) = 3 * D.target.oppLen 0 ∧
      D.target.oppLen 0 ^ 2 = N * a * b ∧ s * t = 3 * N ∧
      (N.Prime → (s = 3 ∧ t = N) ∨ (s = N ∧ t = 3)) := by
  have hmodel : ∀ b' : ZMod 2, ∀ k, ((D.model.angleAt k : ℝ) : Real.Angle)
      ∈ (wAt α hα b' (D.target.leftUnit 0).angle).L :=
    fun b' => D.model.data_angles_mem hα h b'
  obtain ⟨e1, e2, S₁, h1, hN1, hS1⟩ := Row5.equilateral_boundary D hα 0 (hmodel 0) hP
  obtain ⟨-, -, S₂, h2, hN2, hS2⟩ := Row5.equilateral_boundary D hα 1 (hmodel 1) hP
  have tv1 : (wAt α hα 0 0).tileValue D.model = -(c + a - b) := data_tileValue_alpha D.model hα h
  have tv2 : (wAt α hα 1 0).tileValue D.model = -(c + b - a) := data_tileValue_beta D.model hα h
  rw [tv1] at hS1
  rw [tv2] at hS2
  obtain ⟨σ, -, oa, -, ob, hγ, oc⟩ := h
  
  have tb := D.model.oppLen_lt_perm σ 1
  have ta := D.model.oppLen_lt_perm σ 0
  rw [oa, ob, oc] at tb ta
  have hS0 : 0 < D.target.oppLen 0 := D.target.oppLen_pos 0
  have ha0 : 0 < a := oa ▸ D.model.oppLen_pos (σ 0)
  have hb0 : 0 < b := ob ▸ D.model.oppLen_pos (σ 1)
  
  have hcos : c ^ 2 = a ^ 2 + b ^ 2 + 1 * a * b := by
    have hl := D.model.lawCos_perm σ
    rw [oa, ob, oc, hγ, show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three] at hl
    linear_combination hl
  have harea := Row5.area D σ oa ob oc (by norm_num) hcos e1 e2
  set S := D.target.oppLen 0
  have hs_pos : (0 : ℝ) < -S₁ := by
    by_contra hc; push Not at hc
    have : (-(S₁ : ℝ)) * (c + a - b) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by linarith)
    linarith
  have ht_pos : (0 : ℝ) < -S₂ := by
    by_contra hc; push Not at hc
    have : (-(S₂ : ℝ)) * (c + b - a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by linarith)
    linarith
  have hs1 : 1 ≤ -S₁ := by
    have : (0 : ℤ) < -S₁ := by exact_mod_cast hs_pos
    omega
  have ht1 : 1 ≤ -S₂ := by
    have : (0 : ℤ) < -S₂ := by exact_mod_cast ht_pos
    omega
  have hsN : -S₁ ≤ N := by have := (abs_le.mp hN1).1; linarith
  have htN : -S₂ ≤ N := by have := (abs_le.mp hN2).1; linarith
  
  have hprod : (-S₁) * (-S₂) = 3 * (N : ℤ) := by
    have hab : a * b ≠ 0 := (mul_pos ha0 hb0).ne'
    have hXY := Erdos634.EqSpecAlgebra.XY_eq (a := a) (b := b) (c := c)
      (by linear_combination hcos)
    have h := Erdos634.EqSpecAlgebra.st_eq (S := S) (c + a - b) (c + b - a) (-(S₁ : ℝ))
      (-(S₂ : ℝ)) (N : ℝ) (by linear_combination hS1) (by linear_combination hS2) hXY
      (by linear_combination (-1 : ℝ) * harea) hab
    have h2 : (-(S₁ : ℝ)) * (-(S₂ : ℝ)) = 3 * (N : ℝ) := mul_right_cancel₀ hab h
    exact_mod_cast h2
  refine ⟨-S₁, -S₂, ?_, ?_, hs1, hsN, ht1, htN, ?_, ?_, harea, hprod,
    fun hN => Row5.prime_pin hN _ _ hs1 hsN ht1 htN hprod⟩
  · rw [show -S₁ - (N : ℤ) = -(S₁ - N) - 2 * N by ring]
    exact dvd_sub (dvd_neg.mpr h1) (dvd_mul_right 2 _)
  · rw [show -S₂ - (N : ℤ) = -(S₂ - N) - 2 * N by ring]
    exact dvd_sub (dvd_neg.mpr h2) (dvd_mul_right 2 _)
  · push_cast; linear_combination hS1
  · push_cast; linear_combination hS2

theorem Row5.theoremE_sixty (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.SixtyData α a b c)
    (hP : ∀ k, D.target.angleAt k = Real.pi / 3) :
    ∃ m₁ m₂ : ℤ, (2 : ℤ) ∣ m₁ - N ∧ (2 : ℤ) ∣ m₂ - N ∧ 1 ≤ m₁ ∧ m₁ ≤ N ∧ 1 ≤ m₂ ∧ m₂ ≤ N ∧
      (m₁ : ℝ) * (a + b - c) = 3 * D.target.oppLen 0 ∧
      (m₂ : ℝ) * (a + b + c) = 3 * D.target.oppLen 0 ∧
      D.target.oppLen 0 ^ 2 = N * a * b ∧ m₁ * m₂ = 3 * N ∧ m₂ < m₁ ∧
      (N.Prime → 3 < N → m₁ = N ∧ m₂ = 3) := by
  have hmodel : ∀ b' : ZMod 2, ∀ k, ((D.model.angleAt k : ℝ) : Real.Angle)
      ∈ (wAt α hα b' (D.target.leftUnit 0).angle).L :=
    fun b' => D.model.sixty_angles_mem hα h b' _
  obtain ⟨e1, e2, S₁, h1, hN1, hS1⟩ := Row5.equilateral_boundary D hα 0 (hmodel 0) hP
  obtain ⟨-, -, S₂, h2, hN2, hS2⟩ := Row5.equilateral_boundary D hα 1 (hmodel 1) hP
  rw [sixty_tileValue_one D.model hα h] at hS1
  rw [sixty_tileValue_two D.model hα h] at hS2
  obtain ⟨σ, -, oa, -, ob, hγ, oc⟩ := h
  have tc := D.model.oppLen_lt_perm σ 2
  rw [oa, ob, oc] at tc
  have hS0 : 0 < D.target.oppLen 0 := D.target.oppLen_pos 0
  have ha0 : 0 < a := oa ▸ D.model.oppLen_pos (σ 0)
  have hb0 : 0 < b := ob ▸ D.model.oppLen_pos (σ 1)
  have hc0 : 0 < c := oc ▸ D.model.oppLen_pos (σ 2)
  have hcos : c ^ 2 = a ^ 2 + b ^ 2 + (-1) * a * b := by
    have hl := D.model.lawCos_perm σ
    rw [oa, ob, oc, hγ, Real.cos_pi_div_three] at hl
    linear_combination hl
  have harea := Row5.area D σ oa ob oc (by norm_num) hcos e1 e2
  set S := D.target.oppLen 0
  have hm1_pos : (0 : ℝ) < -S₁ := by
    by_contra hc; push Not at hc
    have : (-(S₁ : ℝ)) * (a + b - c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by linarith)
    linarith
  have hm2_pos : (0 : ℝ) < S₂ := by
    by_contra hc; push Not at hc
    have : (S₂ : ℝ) * (a + b + c) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc (by linarith)
    linarith
  have hm1 : 1 ≤ -S₁ := by
    have : (0 : ℤ) < -S₁ := by exact_mod_cast hm1_pos
    omega
  have hm2 : 1 ≤ S₂ := by
    have : (0 : ℤ) < S₂ := by exact_mod_cast hm2_pos
    omega
  have hm1N : -S₁ ≤ N := by have := (abs_le.mp hN1).1; linarith
  have hm2N : S₂ ≤ N := by have := (abs_le.mp hN2).2; linarith
  have eq1 : (-(S₁ : ℝ)) * (a + b - c) = 3 * S := by linear_combination hS1
  
  have hprod : (-S₁) * S₂ = 3 * (N : ℤ) := by
    have hab : a * b ≠ 0 := (mul_pos ha0 hb0).ne'
    have hXY : (a + b - c) * (a + b + c) = 3 * (a * b) := by linear_combination (-1 : ℝ) * hcos
    have h := Erdos634.EqSpecAlgebra.st_eq (S := S) (a + b - c) (a + b + c) (-(S₁ : ℝ))
      (S₂ : ℝ) (N : ℝ) eq1 hS2 hXY (by linear_combination (-1 : ℝ) * harea) hab
    have h2 : (-(S₁ : ℝ)) * (S₂ : ℝ) = 3 * (N : ℝ) := mul_right_cancel₀ hab h
    exact_mod_cast h2
  
  have hlt : S₂ < -S₁ := by
    have : (S₂ : ℝ) < -S₁ := by
      by_contra hc; push Not at hc
      have h3 : (-(S₁ : ℝ)) * (a + b - c) < (S₂ : ℝ) * (a + b + c) := by
        calc (-(S₁ : ℝ)) * (a + b - c) ≤ (S₂ : ℝ) * (a + b - c) :=
              mul_le_mul_of_nonneg_right hc (by linarith)
          _ < (S₂ : ℝ) * (a + b + c) := mul_lt_mul_of_pos_left (by linarith) hm2_pos
      linarith
    exact_mod_cast this
  refine ⟨-S₁, S₂, ?_, h2, hm1, hm1N, hm2, hm2N, ?_, hS2, harea, hprod, hlt, fun hN h3 => ?_⟩
  · rw [show -S₁ - (N : ℤ) = -(S₁ - N) - 2 * N by ring]
    exact dvd_sub (dvd_neg.mpr h1) (dvd_mul_right 2 _)
  · push_cast; linear_combination hS1
  · rcases Row5.prime_pin hN _ _ hm1 hm1N hm2 hm2N hprod with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exfalso
      have : (N : ℤ) < 3 := by rw [← hb, ← ha]; exact hlt
      omega
    · exact ⟨ha, hb⟩

end Erdos634.Geometry
end PackMod_20_12

section PackMod_20_13
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSFC

open DirichletCharacter
open Erdos634.LemmaSC (bracket eulerPrimes)
open Erdos634.LemmaSPhi (chi dm conductor_chi bracket_p_dvd bracket_unit primChar_nat_of_isPrimitive
  sum_indicator)
open Erdos634.LemmaSElim (classSum regroup)
open Erdos634.LemmaSN (pred_dvd lemmaN_a lemmaN_b)

section FC
variable {p r m : ℕ} [hp : Fact p.Prime] [NeZero m]

theorem dm_eq_iff (y : ℕ) : dm m y = m ↔ y.Coprime m := by
  rw [dm, Nat.div_eq_self]
  simp only [NeZero.ne m, false_or]
  exact ⟨fun h => Nat.coprime_comm.1 h, fun h => Nat.coprime_comm.1 h⟩

theorem fc_term (hpm : ¬ p ∣ m) {ψ : DirichletCharacter ℂ (p ^ r)} (hψ : ψ.IsPrimitive)
    {η : DirichletCharacter ℂ m} (hη : η.IsPrimitive) (y : ℕ) (hy : ¬ p ∣ y) :
    bracket (chi ψ η) y = if y.Coprime m then ψ (y : ZMod (p ^ r)) * η (y : ZMod m) else 0 := by
  have hc : η.conductor = m := hη
  rw [bracket_unit hpm hψ η y hy]
  by_cases hcop : y.Coprime m
  · have hdm : dm m y = m := (dm_eq_iff y).2 hcop
    have hg : m.gcd y = 1 := Nat.coprime_comm.1 hcop
    rw [if_pos (by rw [hc, hdm]), if_pos hcop, hg, Nat.div_one, hdm]
    have hE : eulerPrimes m η.conductor = ∅ := by
      rw [hc]; ext ℓ
      simp only [eulerPrimes, mem_filter, Nat.mem_primeFactors, Finset.notMem_empty, iff_false]
      rintro ⟨⟨-, h, -⟩, h'⟩; exact h' h
    rw [hE, prod_empty, primChar_nat_of_isPrimitive hη,
      div_self (by exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))).ne')]
    ring
  · rw [if_neg hcop, if_neg]
    intro h
    rw [hc] at h
    exact hcop ((dm_eq_iff y).1 (Nat.dvd_antisymm (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m y)) h))

def fullPts {ι : Type*} [Fintype ι] [DecidableEq ι] (p m : ℕ) (a : ι → ℕ) : Finset ℕ :=
  (univ.image a).filter (fun y => ¬ p ∣ y ∧ y.Coprime m)

theorem fc_component (hr : 1 ≤ r) (hpm : ¬ p ∣ m) {ψ : DirichletCharacter ℂ (p ^ r)}
    (hψ : ψ.IsPrimitive) {η : DirichletCharacter ℂ m} (hη : η.IsPrimitive) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (a : ι → ℕ) (e : ι → ℚ) :
    ∑ j, (e j : ℂ) * bracket (chi ψ η) (a j) =
      ∑ y ∈ fullPts p m a, ((classSum a e y : ℚ) : ℂ) * (ψ (y : ZMod (p ^ r)) * η (y : ZMod m)) := by
  rw [regroup, sum_coe_sort (univ.image a)
    (fun y => ((classSum a e y : ℚ) : ℂ) * bracket (chi ψ η) y), fullPts, sum_filter]
  refine sum_congr rfl (fun y _ => ?_)
  by_cases hpy : p ∣ y
  · rw [bracket_p_dvd hr hpm hψ η y hpy, if_neg (fun h => h.1 hpy), mul_zero]
  · rw [fc_term hpm hψ hη y hpy]
    by_cases hcop : y.Coprime m
    · rw [if_pos hcop, if_pos ⟨hpy, hcop⟩]
    · rw [if_neg hcop, if_neg (fun h => hcop h.2), mul_zero]

noncomputable def PhiF {ι : Type*} [Fintype ι] [DecidableEq ι] (p r m : ℕ)
    (η : DirichletCharacter ℂ m) (a : ι → ℕ) (e : ι → ℚ) (u : (ZMod (p ^ r))ˣ) : ℂ :=
  ∑ y ∈ fullPts p m a, if (u : ZMod (p ^ r)) = y then ((classSum a e y : ℚ) : ℂ) * η (y : ZMod m) else 0

theorem psi_PhiF (ψ : DirichletCharacter ℂ (p ^ r)) (η : DirichletCharacter ℂ m) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (e : ι → ℚ) :
    ∑ u : (ZMod (p ^ r))ˣ, ψ (u : ZMod (p ^ r)) * PhiF p r m η a e u =
      ∑ y ∈ fullPts p m a, ((classSum a e y : ℚ) : ℂ) * (ψ (y : ZMod (p ^ r)) * η (y : ZMod m)) := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  unfold PhiF
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl (fun y _ => ?_)
  have := sum_indicator ψ 1 (y : ZMod (p ^ r)) isUnit_one
  rw [map_one, inv_one, mul_one] at this
  calc _ = ((classSum a e y : ℚ) : ℂ) * η (y : ZMod m) * ∑ u : (ZMod (p ^ r))ˣ,
        ψ (u : ZMod (p ^ r)) * (if (u : ZMod (p ^ r)) * 1 = y then 1 else 0) := by
          rw [mul_sum]; refine sum_congr rfl (fun u _ => ?_)
          rw [mul_one]; split_ifs <;> ring
    _ = _ := by rw [this]; ring

theorem card_val_le_one {N : ℕ} [NeZero N] (x : ZMod N) :
    (univ.filter (fun v : (ZMod N)ˣ => (v : ZMod N) = x)).card ≤ 1 :=
  card_le_one.2 (fun v hv w hw => Units.ext ((mem_filter.1 hv).2.trans (mem_filter.1 hw).2.symm))

theorem fc_symm (hr : 1 ≤ r) (hpm : ¬ p ∣ m) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (e : ι → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    {η : DirichletCharacter ℂ m} (hη : η.IsPrimitive)
    (hN : 2 * ((fullPts p m a).image (fun y : ℕ => (y : ZMod (p ^ r)))).card <
      (univ.filter (fun v : (ZMod (p ^ r))ˣ => ZMod.unitsMap (pred_dvd p r) v = 1)).card) :
    ∀ u, PhiF p r m η a e u = η (-1) * PhiF p r m η a e (-u) := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  set ε : ℂ := -η (-1)
  have hε : ε = 1 ∨ ε = -1 := by
    rcases η.even_or_odd with h | h
    · right; simp only [ε, show η (-1) = 1 from h]
    · left; simp only [ε, show η (-1) = -1 from h, neg_neg]
  have hη2 : η (-1) * η (-1) = 1 := by
    rcases η.even_or_odd with h | h
    · rw [show η (-1) = 1 from h]; ring
    · rw [show η (-1) = -1 from h]; ring
  set Φ := PhiF p r m η a e
  have hΦ : ∀ ψ : DirichletCharacter ℂ (p ^ r), ψ.IsPrimitive → ψ (-1) = ε →
      ∑ u : (ZMod (p ^ r))ˣ, ψ (u : ZMod (p ^ r)) * Φ u = 0 := by
    intro ψ hψ hψε
    have hodd : (chi ψ η).Odd := by
      show (chi ψ η) (-1) = -1
      rw [MulChar.coeToFun_mul, Pi.mul_apply,
        Erdos634.LemmaSG2.changeLevel_neg_one (Nat.dvd_mul_right (p ^ r) m) ψ,
        Erdos634.LemmaSG2.changeLevel_neg_one (Nat.dvd_mul_left m (p ^ r)) η, hψε]
      simp only [ε]; linear_combination -hη2
    have h0 := hP (chi ψ η) hodd (by rw [conductor_chi hpm hψ η]; exact Nat.dvd_mul_right _ _)
    rw [fc_component hr hpm hψ hη a e] at h0
    rw [psi_PhiF]; exact h0
  
  have hS : ∀ v : (ZMod (p ^ r))ˣ, Φ v ≠ 0 → ∃ y ∈ fullPts p m a, (v : ZMod (p ^ r)) = y := by
    intro v hv
    by_contra hno
    push Not at hno
    exact hv (sum_eq_zero (fun y hy => if_neg (hno y hy)))
  have hcount : ∀ u : (ZMod (p ^ r))ˣ,
      (univ.filter (fun v => ZMod.unitsMap (pred_dvd p r) v = ZMod.unitsMap (pred_dvd p r) u ∧
        (Φ v ≠ 0 ∨ Φ (-v) ≠ 0))).card
        < (univ.filter (fun v => ZMod.unitsMap (pred_dvd p r) v = 1)).card := by
    intro u
    refine lt_of_le_of_lt ?_ hN
    calc _ ≤ (((fullPts p m a).image (fun y : ℕ => (y : ZMod (p ^ r)))).biUnion (fun t =>
            univ.filter (fun v : (ZMod (p ^ r))ˣ => (v : ZMod (p ^ r)) = t) ∪
            univ.filter (fun v : (ZMod (p ^ r))ˣ => (v : ZMod (p ^ r)) = -t))).card := by
          refine card_le_card (fun v hv => ?_)
          rcases (mem_filter.1 hv).2.2 with h | h
          · obtain ⟨y, hy, hvy⟩ := hS v h
            exact mem_biUnion.2 ⟨_, mem_image_of_mem _ hy,
              mem_union_left _ (mem_filter.2 ⟨mem_univ _, hvy⟩)⟩
          · obtain ⟨y, hy, hvy⟩ := hS (-v) h
            refine mem_biUnion.2 ⟨_, mem_image_of_mem _ hy,
              mem_union_right _ (mem_filter.2 ⟨mem_univ _, ?_⟩)⟩
            rw [Units.val_neg] at hvy; rw [← hvy, neg_neg]
      _ ≤ ∑ t ∈ (fullPts p m a).image (fun y : ℕ => (y : ZMod (p ^ r))), 2 := by
          refine card_biUnion_le.trans (sum_le_sum (fun t _ => ?_))
          exact (card_union_le _ _).trans (by
            have := card_val_le_one (N := p ^ r) t
            have := card_val_le_one (N := p ^ r) (-t)
            omega)
      _ = 2 * ((fullPts p m a).image (fun y : ℕ => (y : ZMod (p ^ r)))).card := by
          rw [sum_const, smul_eq_mul, mul_comm]
  intro u
  rw [lemmaN_a hr Φ hε hΦ hcount u]
  simp only [ε, neg_neg]

theorem fc_isolated_img (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) (hm4 : (HMod.hMod (m) (4)) ≠ 2) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (e : ι → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (x : ℕ) (hx : x ∈ fullPts p m a)
    (hsep : ∀ y ∈ fullPts p m a, y ≠ x → classSum a e y ≠ 0 →
      (y : ZMod (p ^ r)) ≠ x ∧ (y : ZMod (p ^ r)) ≠ -x)
    (hN : 2 * ((fullPts p m a).image (fun y : ℕ => (y : ZMod (p ^ r)))).card <
      (univ.filter (fun v : (ZMod (p ^ r))ˣ => ZMod.unitsMap (pred_dvd p r) v = 1)).card) :
    classSum a e x = 0 := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨η, hη⟩ := Erdos634.LemmaSGprime.exists_primitive (NeZero.ne m) hm4
  set Φ := PhiF p r m η a e
  have hN' : ∀ u, Φ u = η (-1) * Φ (-u) := fc_symm hr hpm a e hP hη hN
  
  have hxf := mem_filter.1 hx
  have hxP : x.Coprime (p ^ r) :=
    Nat.Coprime.pow_right r ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hxf.2.1).symm
  set ux : (ZMod (p ^ r))ˣ := ZMod.unitOfCoprime x hxP
  have hux : (ux : ZMod (p ^ r)) = x := ZMod.coe_unitOfCoprime x hxP
  have hxx : (x : ZMod (p ^ r)) ≠ -x := by
    intro h
    have h2 : ((2 * x : ℕ) : ZMod (p ^ r)) = 0 := by push_cast; linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := (Nat.Prime.dvd_mul hp.out).1 (dvd_trans (dvd_pow_self p (by omega)) h2)
    rcases this with h | h
    · exact absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
    · exact hxf.2.1 h
  have hv1 : Φ ux = ((classSum a e x : ℚ) : ℂ) * η (x : ZMod m) := by
    simp only [Φ, PhiF]
    rw [sum_eq_single x]
    · rw [if_pos hux]
    · intro y hy hyx
      by_cases hE : classSum a e y = 0
      · split_ifs <;> simp [hE]
      · rw [if_neg]; rw [hux]; exact fun h => (hsep y hy hyx hE).1 h.symm
    · intro h; exact absurd hx h
  have hv2 : Φ (-ux) = 0 := by
    simp only [Φ, PhiF]
    refine sum_eq_zero (fun y hy => ?_)
    rw [Units.val_neg, hux]
    by_cases hyx : y = x
    · subst hyx; rw [if_neg (fun h => hxx h.symm)]
    by_cases hE : classSum a e y = 0
    · split_ifs <;> simp [hE]
    · rw [if_neg]; exact fun h => (hsep y hy hyx hE).2 h.symm
  have := hN' ux
  rw [hv1, hv2, mul_zero] at this
  have hηx : η (x : ZMod m) ≠ 0 := by
    rw [← ZMod.coe_unitOfCoprime x hxf.2.2]; exact Erdos634.DirichletCRT.unit_val_ne_zero _ _
  exact_mod_cast (mul_eq_zero.1 this).resolve_right hηx

theorem fc_isolated (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) (hm4 : (HMod.hMod (m) (4)) ≠ 2) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (e : ι → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (x : ℕ) (hx : x ∈ fullPts p m a)
    (hsep : ∀ y ∈ fullPts p m a, y ≠ x → classSum a e y ≠ 0 →
      (y : ZMod (p ^ r)) ≠ x ∧ (y : ZMod (p ^ r)) ≠ -x)
    (hN : 2 * (fullPts p m a).card <
      (univ.filter (fun v : (ZMod (p ^ r))ˣ => ZMod.unitsMap (pred_dvd p r) v = 1)).card) :
    classSum a e x = 0 :=
  fc_isolated_img hp7 hr hpm hm4 a e hP x hx hsep
    (lt_of_le_of_lt (Nat.mul_le_mul_left 2 card_image_le) hN)

theorem fc_isolated_even (hp7 : 7 ≤ p) (hpm : ¬ p ∣ m) (hm4 : (HMod.hMod (m) (4)) ≠ 2) (hm34 : m ≠ 3 ∧ m ≠ 4)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (e : ι → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ 1 * m), χ.Odd → p ^ 1 ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (x : ℕ) (hx : x ∈ fullPts p m a)
    (hsep : ∀ y ∈ fullPts p m a, y ≠ x → classSum a e y ≠ 0 →
      (y : ZMod (p ^ 1)) ≠ x ∧ (y : ZMod (p ^ 1)) ≠ -x) :
    classSum a e x = 0 := by
  haveI : NeZero (p ^ 1) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  obtain ⟨η, hη, hev⟩ :=
    (Erdos634.LemmaSParity.exists_even_primitive_iff (NeZero.ne m) hm4).2 hm34
  set Φ := PhiF p 1 m η a e
  have hΦ : ∀ ψ : DirichletCharacter ℂ (p ^ 1), ψ.IsPrimitive → ψ (-1) = -1 →
      ∑ u : (ZMod (p ^ 1))ˣ, ψ (u : ZMod (p ^ 1)) * Φ u = 0 := by
    intro ψ hψ hψε
    have hodd : (chi ψ η).Odd := by
      show (chi ψ η) (-1) = -1
      rw [MulChar.coeToFun_mul, Pi.mul_apply,
        Erdos634.LemmaSG2.changeLevel_neg_one (Nat.dvd_mul_right (p ^ 1) m) ψ,
        Erdos634.LemmaSG2.changeLevel_neg_one (Nat.dvd_mul_left m (p ^ 1)) η, hψε,
        show η (-1) = 1 from hev, mul_one]
    have h0 := hP (chi ψ η) hodd (by rw [conductor_chi hpm hψ η]; exact Nat.dvd_mul_right _ _)
    rw [fc_component le_rfl hpm hψ hη a e] at h0
    rw [psi_PhiF]; exact h0
  have hN' := lemmaN_b Φ hΦ
  have hxf := mem_filter.1 hx
  have hxP : x.Coprime (p ^ 1) :=
    Nat.Coprime.pow_right 1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hxf.2.1).symm
  set ux : (ZMod (p ^ 1))ˣ := ZMod.unitOfCoprime x hxP
  have hux : (ux : ZMod (p ^ 1)) = x := ZMod.coe_unitOfCoprime x hxP
  have hxx : (x : ZMod (p ^ 1)) ≠ -x := by
    intro h
    have h2 : ((2 * x : ℕ) : ZMod (p ^ 1)) = 0 := by push_cast; linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := (Nat.Prime.dvd_mul hp.out).1 (dvd_trans (dvd_pow_self p (by omega)) h2)
    rcases this with h | h
    · exact absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
    · exact hxf.2.1 h
  have hv1 : Φ ux = ((classSum a e x : ℚ) : ℂ) * η (x : ZMod m) := by
    simp only [Φ, PhiF]
    rw [sum_eq_single x]
    · rw [if_pos hux]
    · intro y hy hyx
      by_cases hE : classSum a e y = 0
      · split_ifs <;> simp [hE]
      · rw [if_neg]; rw [hux]; exact fun h => (hsep y hy hyx hE).1 h.symm
    · intro h; exact absurd hx h
  have hv2 : Φ (-ux) = 0 := by
    simp only [Φ, PhiF]
    refine sum_eq_zero (fun y hy => ?_)
    rw [Units.val_neg, hux]
    by_cases hyx : y = x
    · subst hyx; rw [if_neg (fun h => hxx h.symm)]
    by_cases hE : classSum a e y = 0
    · split_ifs <;> simp [hE]
    · rw [if_neg]; exact fun h => (hsep y hy hyx hE).2 h.symm
  have := hN' ux
  rw [hv1, hv2] at this
  have hηx : η (x : ZMod m) ≠ 0 := by
    rw [← ZMod.coe_unitOfCoprime x hxf.2.2]; exact Erdos634.DirichletCRT.unit_val_ne_zero _ _
  exact_mod_cast (mul_eq_zero.1 this).resolve_right hηx

theorem card_N (hr : 1 ≤ r) :
    (univ.filter (fun v : (ZMod (p ^ r))ˣ => ZMod.unitsMap (pred_dvd p r) v = 1)).card =
      if r = 1 then p - 1 else p := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  haveI : NeZero (p ^ (r - 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have h := Erdos634.LemmaSC.fiber_card (pred_dvd p r)
  have hT0 : ((p ^ (r - 1)).totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (pow_pos hp.out.pos _)).ne'
  rw [eq_div_iff hT0] at h
  have hnat : (univ.filter (fun v : (ZMod (p ^ r))ˣ => ZMod.unitsMap (pred_dvd p r) v = 1)).card *
      (p ^ (r - 1)).totient = (p ^ r).totient := by exact_mod_cast h
  have hT0' : 0 < (p ^ (r - 1)).totient := Nat.totient_pos.2 (pow_pos hp.out.pos _)
  split_ifs with h1
  · subst h1
    simp only [Nat.sub_self, pow_zero, Nat.totient_one, mul_one, pow_one,
      Nat.totient_prime hp.out] at hnat
    exact hnat
  · have htot : (p ^ r).totient = p * (p ^ (r - 1)).totient := by
      rw [show p ^ r = p * p ^ (r - 1) by rw [← pow_succ']; congr 1; omega]
      exact Nat.totient_mul_of_dvd (dvd_pow_self p (by omega))
    rw [htot] at hnat
    exact Nat.eq_of_mul_eq_mul_right hT0' hnat

theorem fc_generic (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) (hm4 : (HMod.hMod (m) (4)) ≠ 2)
    (a : Fin 3 → ℕ) (e : Fin 3 → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (hcase : 11 ≤ p ∨ 2 ≤ r ∨ (fullPts p m a).card ≤ 2 ∨ (r = 1 ∧ m ≠ 3 ∧ m ≠ 4))
    (x : ℕ) (hx : x ∈ fullPts p m a)
    (hsep : ∀ y ∈ fullPts p m a, y ≠ x → classSum a e y ≠ 0 →
      (y : ZMod (p ^ r)) ≠ x ∧ (y : ZMod (p ^ r)) ≠ -x) :
    classSum a e x = 0 := by
  have h3 : (fullPts p m a).card ≤ 3 :=
    (card_filter_le _ _).trans ((card_image_le).trans (by simp))
  rcases hcase with hc | hc | hc | ⟨rfl, hm34⟩
  rotate_left 3
  · exact fc_isolated_even hp7 hpm hm4 hm34 a e hP x hx hsep
  all_goals refine fc_isolated hp7 hr hpm hm4 a e hP x hx hsep ?_
  all_goals rw [card_N hr]
  all_goals split_ifs with h1 <;> omega

end FC

theorem witness_fc : classSum (![1, 2, 60] : Fin 3 → ℕ) (fun _ => 0) 1 = 0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hfp : fullPts 7 9 (![1, 2, 60] : Fin 3 → ℕ) = {1, 2} := by decide
  refine fc_generic (p := 7) (r := 1) (m := 9) (by norm_num) le_rfl (by norm_num) (by norm_num)
    _ _ (fun χ _ _ => by simp) (Or.inr (Or.inr (Or.inl (by rw [hfp]; decide)))) 1
    (by rw [hfp]; decide) (fun y _ _ h => absurd (by simp [classSum]) h)

end Erdos634.LemmaSFC
end PackMod_20_13

section PackMod_20_14
open scoped Classical

namespace Erdos634.Geometry.Row3.RP

open Real Erdos634.Geometry Erdos634.Geometry.Row3

theorem oppLen_pos (T : Tri) (k : Fin 3) : 0 < T.oppLen k := by
  unfold Tri.oppLen
  apply dist_pos.mpr
  intro h
  have := T.indep.injective h
  revert this; fin_cases k <;> decide

theorem abs_det_eq (T : Tri) :
    |T.det| = T.oppLen 1 * T.oppLen 2 * Real.sin (T.angleAt 0) := by
  have hang : T.angleAt 0
      = InnerProductGeometry.angle (T.pts 1 - T.pts 0) (T.pts 2 - T.pts 0) := rfl
  have h1 : T.oppLen 1 = ‖T.pts 2 - T.pts 0‖ := by
    show dist (T.pts 2) (T.pts 0) = _; rw [dist_eq_norm]
  have h2 : T.oppLen 2 = ‖T.pts 1 - T.pts 0‖ := by
    show dist (T.pts 0) (T.pts 1) = _; rw [dist_comm, dist_eq_norm]
  have hsin := InnerProductGeometry.sin_angle_mul_norm_mul_norm (T.pts 1 - T.pts 0)
    (T.pts 2 - T.pts 0)
  have hid : inner ℝ (T.pts 1 - T.pts 0) (T.pts 1 - T.pts 0)
        * inner ℝ (T.pts 2 - T.pts 0) (T.pts 2 - T.pts 0)
      - inner ℝ (T.pts 1 - T.pts 0) (T.pts 2 - T.pts 0)
        * inner ℝ (T.pts 1 - T.pts 0) (T.pts 2 - T.pts 0) = T.det ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_two]
    unfold Tri.det; ring
  rw [← Real.sqrt_sq_eq_abs, ← hid, ← hsin, hang, h1, h2]
  ring

theorem right_sides (T : Tri) (h2 : T.angleAt 2 = Real.pi / 2) :
    T.oppLen 1 = T.oppLen 2 * Real.cos (T.angleAt 0)
      ∧ T.oppLen 0 = T.oppLen 2 * Real.sin (T.angleAt 0) := by
  have h : EuclideanGeometry.angle (T.pts 1) (T.pts 2) (T.pts 0) = Real.pi / 2 := by
    rw [EuclideanGeometry.angle_comm]; exact h2
  have hc := EuclideanGeometry.cos_angle_mul_dist_of_angle_eq_pi_div_two h
  have hs := EuclideanGeometry.sin_angle_mul_dist_of_angle_eq_pi_div_two h
  have ha : T.angleAt 0 = EuclideanGeometry.angle (T.pts 2) (T.pts 0) (T.pts 1) := by
    show EuclideanGeometry.angle (T.pts 1) (T.pts 0) (T.pts 2) = _
    exact EuclideanGeometry.angle_comm _ _ _
  have e2 : T.oppLen 2 = dist (T.pts 1) (T.pts 0) := by
    show dist (T.pts 0) (T.pts 1) = _; exact dist_comm _ _
  have e1 : T.oppLen 1 = dist (T.pts 0) (T.pts 2) := by
    show dist (T.pts 2) (T.pts 0) = _; exact dist_comm _ _
  have e0 : T.oppLen 0 = dist (T.pts 1) (T.pts 2) := rfl
  rw [ha, e2, e1, e0]
  exact ⟨by rw [← hc]; ring, by rw [← hs]; ring⟩

theorem iso_sides (T : Tri) {α : ℝ} (hα : 0 < α) (hα2 : α < Real.pi / 2)
    (h0 : T.angleAt 0 = α) (h1 : T.angleAt 1 = α) :
    T.oppLen 0 = T.oppLen 1 ∧ T.oppLen 2 = 2 * T.oppLen 1 * Real.cos α := by
  have hsum := T.angleAt_sum
  have h2 : T.angleAt 2 = Real.pi - 2 * α := by linarith
  have l0 : Real.sin (T.angleAt 1) * T.oppLen 0 = Real.sin (T.angleAt 0) * T.oppLen 1 :=
    Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 0
  have l2 : Real.sin (T.angleAt 0) * T.oppLen 2 = Real.sin (T.angleAt 2) * T.oppLen 0 :=
    Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 2
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα (by linarith [Real.pi_pos])
  rw [h0, h1] at l0
  have e0 : T.oppLen 0 = T.oppLen 1 := mul_left_cancel₀ hs.ne' l0
  refine ⟨e0, ?_⟩
  rw [h0, h2, Real.sin_pi_sub, Real.sin_two_mul, e0] at l2
  have : Real.sin α * (T.oppLen 2 - 2 * T.oppLen 1 * Real.cos α) = 0 := by linarith
  have := (mul_eq_zero.mp this).resolve_left hs.ne'
  linarith

theorem abs_det_target {N : ℕ} (D : CongruentDissection N) :
    |D.target.det| = N * |D.model.det| := by
  have hdt : ∀ T : Tri, Erdos634.AreaDet.detTri T = T.det := fun T => by
    rw [Erdos634.AreaDet.detTri_eq]; unfold Tri.det; ring
  have hv := Erdos634.CongruentArea.congruentDissection_volume_target D
  rw [Erdos634.AreaDet.volume_eq_det_mul, Erdos634.AreaDet.volume_eq_det_mul, hdt, hdt] at hv
  set S := MeasureTheory.volume Erdos634.AreaDet.stdCarrier
  have hB : ENNReal.ofReal |D.model.det| ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact abs_pos.mpr D.model.det_ne_zero
  have hS0 : S ≠ 0 := by
    have hp := D.model.volume_pos
    rw [Erdos634.AreaDet.volume_eq_det_mul, hdt] at hp
    change 0 < ENNReal.ofReal |D.model.det| * S at hp
    intro h; rw [h, mul_zero] at hp; exact lt_irrefl _ hp
  have hST : S ≠ ⊤ := by
    have hf := D.model.volume_ne_top
    rw [Erdos634.AreaDet.volume_eq_det_mul, hdt] at hf
    change ENNReal.ofReal |D.model.det| * S ≠ ⊤ at hf
    intro h; apply hf; rw [h]; exact ENNReal.mul_top hB
  have hpos : 0 < S.toReal := ENNReal.toReal_pos hS0 hST
  have hr := congrArg ENNReal.toReal hv
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_natCast] at hr
  have : (|D.target.det| - N * |D.model.det|) * S.toReal = 0 := by linear_combination hr
  have := (mul_eq_zero.mp this).resolve_right hpos.ne'
  linarith

theorem rightTile_flux_value_c {α θ₀ c : ℝ} (hα : Irrational (α / Real.pi)) (T : Tri)
    (hβ : T.angleAt 1 = Real.pi / 2 - α) (hγ : T.angleAt 2 = Real.pi / 2)
    (ha : T.oppLen 0 = c * Real.sin α) (hb : T.oppLen 1 = c * Real.cos α) (hc : T.oppLen 2 = c)
    (X : ℤ) :
    T.flux (gaussWeight α θ₀ X)
      = (c : ℂ) * Step6.tileVal α (IsGridA α θ₀ (T.leftUnit 0).angle) (T.det < 0)
          (gridK α θ₀ (T.leftUnit 0).angle) (gridJ α θ₀ (T.leftUnit 0).angle) X := by
  unfold Step6.tileVal
  by_cases hg : IsGridA α θ₀ (T.leftUnit 0).angle
  · rw [if_pos hg]
    rcases lt_or_gt_of_ne T.det_ne_zero with hneg | hpos
    · rw [if_pos hneg, Tri.flux_gauss_reflected T hα hneg hβ hγ hg X, ha, hb, hc]
      unfold Step6.vv; push_cast; split_ifs <;> ring
    · rw [if_neg (by linarith), Tri.flux_gauss_direct T hα hpos hβ hγ hg X, ha, hb, hc]
      unfold Step6.uu; push_cast; split_ifs <;> ring
  · rw [if_neg hg, mul_zero]
    obtain ⟨g1, g2⟩ := legs_offGrid T hβ hγ hg
    unfold Tri.flux
    rw [Fin.sum_univ_three, gaussWeight_offGrid X _ hg, gaussWeight_offGrid X _ g1,
      gaussWeight_offGrid X _ g2]
    simp

theorem target_flux_general {α c lam : ℝ} (hα : Irrational (α / Real.pi)) (T : Tri)
    (hdet : 0 < T.det) (h1 : T.angleAt 1 = α) (h2 : T.angleAt 2 = Real.pi - 2 * α)
    (hs0 : T.oppLen 0 = lam * c) (hs1 : T.oppLen 1 = lam * c)
    (hs2 : T.oppLen 2 = 2 * lam * c * Real.cos α) (X : ℤ) :
    T.flux (gaussWeight α (T.leftUnit 0).angle.toReal X) = (c : ℂ) * Step6.bdryVal α lam X := by
  set θ₀ := (T.leftUnit 0).angle.toReal with hθ₀
  have hspec : (T.leftUnit 0).angle
      = ((θ₀ + ((0 : ℤ) : ℝ) * α + ((0 : ℤ) : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle) := by
    rw [show θ₀ + ((0 : ℤ) : ℝ) * α + ((0 : ℤ) : ℝ) * (Real.pi / 2) = θ₀ by push_cast; ring,
      hθ₀, Real.Angle.coe_toReal]
  have hg0 : IsGridA α θ₀ (T.leftUnit 0).angle := ⟨0, 0, hspec⟩
  have hk0 : gridK α θ₀ (T.leftUnit 0).angle = 0 := gridK_eq_of_spec hα hspec
  have hj0 : (Complex.I : ℂ) ^ gridJ α θ₀ (T.leftUnit 0).angle = 1 := by
    rw [Erdos634.Geometry.Row3.Complex.I_zpow_eq_of_mod4 (gridJ_eq_of_spec hα hspec)]; simp
  have hw0 : ∀ Y, gaussWeightA α θ₀ Y (T.leftUnit 0).angle = if (0 : ℤ) = Y then 1 else 0 := by
    intro Y; unfold gaussWeightA; rw [dif_pos hg0, hk0, hj0]
  have hI2 : (Complex.I : ℂ) ^ (2 : ℤ) = -1 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, Complex.I_sq]
  have t0 := T.leftUnit_turn_of_pos hdet 0
  have t1 := T.leftUnit_turn_of_pos hdet 1
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl] at t0 t1
  have t0' : (T.leftUnit 1).angle = (T.leftUnit 0).angle
      + ((((-1 : ℤ) : ℝ) * α + ((2 : ℤ) : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle) := by
    rw [t0, h1]; congr 2; push_cast; ring
  have t1' : (T.leftUnit 2).angle = (T.leftUnit 0).angle
      + ((((1 : ℤ) : ℝ) * α + ((2 : ℤ) : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle) := by
    rw [t1, h2, t0, h1, add_assoc, ← Real.Angle.coe_add]; congr 2; push_cast; ring
  have hw1 : gaussWeight α θ₀ X (T.leftUnit 1) = -(if (0 : ℤ) = X + 1 then 1 else 0) := by
    unfold gaussWeight
    rw [t0', gaussWeightA_shift hα hg0 (-1) 2 X, hw0, hI2, show X - -1 = X + 1 by ring]; ring
  have hw2 : gaussWeight α θ₀ X (T.leftUnit 2) = -(if (0 : ℤ) = X - 1 then 1 else 0) := by
    unfold gaussWeight
    rw [t1', gaussWeightA_shift hα hg0 1 2 X, hw0, hI2]; ring
  have hw0' : gaussWeight α θ₀ X (T.leftUnit 0) = if (0 : ℤ) = X then 1 else 0 := hw0 X
  unfold Tri.flux
  rw [Fin.sum_univ_three]
  show dist (T.pts 0) (T.pts 1) • gaussWeight α θ₀ X (T.leftUnit 0)
      + dist (T.pts 1) (T.pts 2) • gaussWeight α θ₀ X (T.leftUnit 1)
      + dist (T.pts 2) (T.pts 0) • gaussWeight α θ₀ X (T.leftUnit 2) = _
  have d2 : dist (T.pts 0) (T.pts 1) = T.oppLen 2 := rfl
  have d0 : dist (T.pts 1) (T.pts 2) = T.oppLen 0 := rfl
  have d1 : dist (T.pts 2) (T.pts 0) = T.oppLen 1 := rfl
  rw [d2, d0, d1, hs0, hs1, hs2, hw0', hw1, hw2, Complex.real_smul, Complex.real_smul,
    Complex.real_smul]
  unfold Step6.bdryVal
  split_ifs <;> first | omega | (push_cast; ring)

theorem row3_RP_even {N : ℕ} (D : CongruentDissection N) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < Real.pi / 2) (hirr : Irrational (α / Real.pi))
    (hm0 : D.model.angleAt 0 = α) (hm2 : D.model.angleAt 2 = Real.pi / 2)
    (ht0 : D.target.angleAt 0 = α) (ht1 : D.target.angleAt 1 = α) (htdet : 0 < D.target.det) :
    Even N := by
  
  set c := D.model.oppLen 2 with hc
  have hc0 : 0 < c := oppLen_pos _ _
  have hm1 : D.model.angleAt 1 = Real.pi / 2 - α := by
    have := D.model.angleAt_sum; linarith
  obtain ⟨hmb, hma⟩ := right_sides D.model hm2
  rw [hm0] at hmb hma
  
  obtain ⟨te0, te2⟩ := iso_sides D.target hα0 hα2 ht0 ht1
  have ht2 : D.target.angleAt 2 = Real.pi - 2 * α := by
    have := D.target.angleAt_sum; linarith
  set L := D.target.oppLen 1 with hL
  set lam := L / c with hlam
  have hLc : L = lam * c := by rw [hlam]; field_simp
  
  have hN : (N : ℝ) = 2 * lam ^ 2 := by
    have h := abs_det_target D
    rw [abs_det_eq, abs_det_eq, ht0, hm0, te2, hmb, ← hL, ← hc] at h
    have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
    have hco : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα2⟩
    have hk : (2 * lam ^ 2 - N) * (c ^ 2 * Real.cos α * Real.sin α) = 0 := by
      rw [hLc] at h; linear_combination h
    have := (mul_eq_zero.mp hk).resolve_right (by positivity)
    linarith
  
  choose τ hτ using fun i => Tri.Congruent.exists_normal (D.tiles_congruent i)
  set T' : Fin N → Tri := fun i => (D.tile i).relabel (τ i) with hT'
  set θ₀ := (D.target.leftUnit 0).angle.toReal with hθ₀
  have hsum : ∀ X, ∑ i, Step6.tileVal α (IsGridA α θ₀ ((T' i).leftUnit 0).angle)
      ((T' i).det < 0) (gridK α θ₀ ((T' i).leftUnit 0).angle)
      (gridJ α θ₀ ((T' i).leftUnit 0).angle) X = Step6.bdryVal α lam X := by
    intro X
    have hcancel := gaussWeight_flux_cancel (θ₀ := θ₀) hirr X D.toDissection
    have htgt : D.toDissection.target.flux (gaussWeight α θ₀ X) = (c : ℂ) * Step6.bdryVal α lam X :=
      target_flux_general hirr D.target htdet ht1 ht2 (by rw [te0, hLc]) hLc
        (by rw [te2, hLc]; ring) X
    have htile : ∀ i, (D.toDissection.tile i).flux (gaussWeight α θ₀ X)
        = (c : ℂ) * Step6.tileVal α (IsGridA α θ₀ ((T' i).leftUnit 0).angle)
          ((T' i).det < 0) (gridK α θ₀ ((T' i).leftUnit 0).angle)
          (gridJ α θ₀ ((T' i).leftUnit 0).angle) X := by
      intro i
      show (D.tile i).flux _ = _
      rw [← Tri.flux_relabel (D.tile i) (τ i)]
      exact rightTile_flux_value_c hirr (T' i) ((hτ i 1).1.trans hm1) ((hτ i 2).1.trans hm2)
        ((hτ i 0).2.trans hma) ((hτ i 1).2.trans hmb) ((hτ i 2).2) X
    rw [Finset.sum_congr rfl (fun i _ => htile i), ← Finset.mul_sum, htgt] at hcancel
    exact mul_left_cancel₀ (by exact_mod_cast hc0.ne') hcancel
  exact Step6.step6_even N α lam _ _ _ _ hN hsum

end Erdos634.Geometry.Row3.RP
end PackMod_20_14

section PackMod_20_15
open Erdos634.Geometry Erdos634.DissectionMap Erdos634.TranslateDissection Erdos634.CertCoord

theorem mkPt_add (x1 y1 x2 y2 : ℝ) : mkPt x1 y1 + mkPt x2 y2 = mkPt (x1 + x2) (y1 + y2) := by
  ext i; fin_cases i <;> simp [PiLp.add_apply, mkPt_zero, mkPt_one]

theorem smul_mkPt (c x y : ℝ) : c • mkPt x y = mkPt (c * x) (c * y) := by
  ext i; fin_cases i <;> simp [PiLp.smul_apply, mkPt_zero, mkPt_one]

theorem pgram_scaled_corners :
    (2:ℝ) • Erdos634.PgramTiling22Bridge.v1 = mkPt 0 0 ∧
    (2:ℝ) • Erdos634.PgramTiling22Bridge.v2 = mkPt 88 0 ∧
    (2:ℝ) • Erdos634.PgramTiling22Bridge.v3 = mkPt 132 (12 * Real.sqrt 15) ∧
    (2:ℝ) • Erdos634.PgramTiling22Bridge.v4 = mkPt 44 (12 * Real.sqrt 15) := by
  have key : ∀ (q : PgramTiling22.Pt) (a b c d : ℤ),
      (Erdos634.Z15Real.zx (q : Erdos634.Z15Real.ZPt) = (a, 0) ∧
       Erdos634.Z15Real.zy (q : Erdos634.Z15Real.ZPt) = (0, b)) →
      (2:ℝ) • mkPt (Erdos634.Z15Real.toR (Erdos634.Z15Real.zx (q : Erdos634.Z15Real.ZPt)))
        (Erdos634.Z15Real.toR (Erdos634.Z15Real.zy (q : Erdos634.Z15Real.ZPt)))
      = mkPt ((a:ℝ) * 2) ((b:ℝ) * 2 * Real.sqrt 15) := by
    intro q a b c d ⟨hx, hy⟩
    rw [hx, hy]; simp only [Erdos634.Z15Real.toR]; push_cast
    rw [smul_mkPt]; congr 1 <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key PgramTiling22.q1 0 0 0 0 (by constructor <;> decide)
    unfold Erdos634.PgramTiling22Bridge.v1 Erdos634.PgramTiling22Bridge.toZPt
    rw [this]; norm_num
  · have := key PgramTiling22.q2 44 0 0 0 (by constructor <;> decide)
    unfold Erdos634.PgramTiling22Bridge.v2 Erdos634.PgramTiling22Bridge.toZPt
    rw [this]; norm_num
  · have := key PgramTiling22.q3 66 6 0 0 (by constructor <;> decide)
    unfold Erdos634.PgramTiling22Bridge.v3 Erdos634.PgramTiling22Bridge.toZPt
    rw [this]; norm_num
  · have := key PgramTiling22.q4 22 6 0 0 (by constructor <;> decide)
    unfold Erdos634.PgramTiling22Bridge.v4 Erdos634.PgramTiling22Bridge.toZPt
    rw [this]; norm_num

theorem apex_copy_pts :
    (translateCongruentDissection (mkPt 88 (24 * Real.sqrt 15))
        Erdos634.Tiling44Bridge.dissection).target.pts 0 = mkPt 88 (24 * Real.sqrt 15) ∧
    (translateCongruentDissection (mkPt 88 (24 * Real.sqrt 15))
        Erdos634.Tiling44Bridge.dissection).target.pts 1 = mkPt 264 (24 * Real.sqrt 15) ∧
    (translateCongruentDissection (mkPt 88 (24 * Real.sqrt 15))
        Erdos634.Tiling44Bridge.dissection).target.pts 2 = mkPt 176 (48 * Real.sqrt 15) := by
  have key : ∀ (k : Fin 3) (a b : ℤ),
      (Erdos634.Z15Real.zx (Erdos634.Tiling44Bridge.toZPt
          (![Tiling44.t1 Tiling44.target, Tiling44.t2 Tiling44.target,
            Tiling44.t3 Tiling44.target] k)) = (a, 0) ∧
       Erdos634.Z15Real.zy (Erdos634.Tiling44Bridge.toZPt
          (![Tiling44.t1 Tiling44.target, Tiling44.t2 Tiling44.target,
            Tiling44.t3 Tiling44.target] k)) = (0, b)) →
      (translateCongruentDissection (mkPt 88 (24 * Real.sqrt 15))
        Erdos634.Tiling44Bridge.dissection).target.pts k
        = mkPt (88 + (a:ℝ)) (24 * Real.sqrt 15 + (b:ℝ) * Real.sqrt 15) := by
    intro k a b ⟨hx, hy⟩
    show (transEquiv _).toAffineEquiv (Erdos634.Tiling44Bridge.targetTri.pts k) = _
    rw [Erdos634.Tiling44Bridge.targetTri_pts_eq k, hx, hy]
    show mkPt 88 (24 * Real.sqrt 15) + mkPt (Erdos634.Z15Real.toR (a,0))
      (Erdos634.Z15Real.toR (0,b)) = _
    simp only [Erdos634.Z15Real.toR]; push_cast; rw [mkPt_add]; congr 1 <;> ring
  refine ⟨?_, ?_, ?_⟩
  · have := key 0 0 0 (by constructor <;> decide); rw [this]; norm_num
  · have := key 1 176 0 (by constructor <;> decide); rw [this]; norm_num
  · have := key 2 88 24 (by constructor <;> decide); rw [this]; push_cast; congr 1 <;> ring

theorem corner_copy_pts :
    (translateCongruentDissection (mkPt 176 0)
        Erdos634.Tiling44Bridge.dissection).target.pts 0 = mkPt 176 0 ∧
    (translateCongruentDissection (mkPt 176 0)
        Erdos634.Tiling44Bridge.dissection).target.pts 1 = mkPt 352 0 ∧
    (translateCongruentDissection (mkPt 176 0)
        Erdos634.Tiling44Bridge.dissection).target.pts 2 = mkPt 264 (24 * Real.sqrt 15) := by
  have key : ∀ (k : Fin 3) (a b : ℤ),
      (Erdos634.Z15Real.zx (Erdos634.Tiling44Bridge.toZPt
          (![Tiling44.t1 Tiling44.target, Tiling44.t2 Tiling44.target,
            Tiling44.t3 Tiling44.target] k)) = (a, 0) ∧
       Erdos634.Z15Real.zy (Erdos634.Tiling44Bridge.toZPt
          (![Tiling44.t1 Tiling44.target, Tiling44.t2 Tiling44.target,
            Tiling44.t3 Tiling44.target] k)) = (0, b)) →
      (translateCongruentDissection (mkPt 176 0)
        Erdos634.Tiling44Bridge.dissection).target.pts k
        = mkPt (176 + (a:ℝ)) ((b:ℝ) * Real.sqrt 15) := by
    intro k a b ⟨hx, hy⟩
    show (transEquiv _).toAffineEquiv (Erdos634.Tiling44Bridge.targetTri.pts k) = _
    rw [Erdos634.Tiling44Bridge.targetTri_pts_eq k, hx, hy]
    show mkPt 176 0 + mkPt (Erdos634.Z15Real.toR (a,0)) (Erdos634.Z15Real.toR (0,b)) = _
    simp only [Erdos634.Z15Real.toR]; push_cast; rw [mkPt_add]; congr 1 <;> ring
  refine ⟨?_, ?_, ?_⟩
  · have := key 0 0 0 (by constructor <;> decide); rw [this]; norm_num
  · have := key 1 176 0 (by constructor <;> decide); rw [this]; norm_num
  · have := key 2 88 24 (by constructor <;> decide); rw [this]; push_cast; congr 1 <;> ring

theorem piece0_scaled_pts :
    Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
      ((Erdos634.PgramTiling22Bridge.pieceAt ⟨0, by decide⟩).pts 0) = mkPt 0 0 ∧
    Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
      ((Erdos634.PgramTiling22Bridge.pieceAt ⟨0, by decide⟩).pts 1) = mkPt 16 0 ∧
    Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
      ((Erdos634.PgramTiling22Bridge.pieceAt ⟨0, by decide⟩).pts 2)
      = mkPt 22 (6 * Real.sqrt 15) := by
  have h0 : mkPt (0:ℝ) 0 = (0 : Plane) := by ext i; fin_cases i <;> simp [mkPt_zero, mkPt_one]
  have key : ∀ (k : Fin 3) (a b : ℤ),
      (Erdos634.Z15Real.zx (Erdos634.PgramTiling22Bridge.toZPt
          (Erdos634.PgramTiling22Bridge.vertexOf PgramTiling22.tiles[0] k)) = (a, 0) ∧
       Erdos634.Z15Real.zy (Erdos634.PgramTiling22Bridge.toZPt
          (Erdos634.PgramTiling22Bridge.vertexOf PgramTiling22.tiles[0] k)) = (0, b)) →
      Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
        ((Erdos634.PgramTiling22Bridge.pieceAt ⟨0, by decide⟩).pts k)
        = mkPt ((a:ℝ) * 2) ((b:ℝ) * 2 * Real.sqrt 15) := by
    intro k a b ⟨hx, hy⟩
    unfold Erdos634.PgramTiling22Bridge.pieceAt
    rw [Erdos634.PgramTiling22Bridge.pieceTri_pts, Erdos634.Realizable.homothetyEquiv_apply]
    simp only [AffineMap.homothety_apply]
    rw [h0]; simp
    rw [hx, hy]
    simp only [Erdos634.Z15Real.toR]
    push_cast
    rw [smul_mkPt]
    congr 1 <;> ring
  refine ⟨?_, ?_, ?_⟩
  · have := key 0 0 0 (by constructor <;> decide); rw [this]; norm_num
  · have := key 1 8 0 (by constructor <;> decide); rw [this]; norm_num
  · have := key 2 11 3 (by constructor <;> decide); rw [this]; push_cast; congr 1 <;> ring
end PackMod_20_15

section PackMod_20_16
namespace Erdos634.EdgeWordConversion

open Erdos634.Geometry Erdos634.TPErdos

variable {N : ℕ}

noncomputable def sideLen (D : CongruentDissection N) : Fin 3 → ℝ :=
  fun i => dist (D.model.pts i) (D.model.pts (i + 1))

noncomputable def len (D : CongruentDissection N) : Fin N × Fin 3 → ℝ :=
  fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))

theorem len_eq (D : CongruentDissection N) (e : Fin N × Fin 3) :
    len D e = dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) := rfl

theorem dist_pair_mem_sideLen (T : Erdos634.Geometry.Tri) (i i' : Fin 3) (hii' : i ≠ i') :
    ∃ k : Fin 3, dist (T.pts i) (T.pts i') = dist (T.pts k) (T.pts (k + 1)) := by
  fin_cases i <;> fin_cases i' <;> simp_all
  · exact ⟨0, rfl⟩
  · exact ⟨2, dist_comm _ _⟩
  · exact ⟨0, dist_comm _ _⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨1, dist_comm _ _⟩

theorem edge_succ_ne (j : Fin 3) : j ≠ j + 1 := by
  fin_cases j <;> decide

theorem chain_edge_length_mem_model (D : CongruentDissection N) (e : Fin N × Fin 3) :
    ∃ i : Fin 3, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = sideLen D i := by
  have hne : e.2 ≠ e.2 + 1 := edge_succ_ne e.2
  obtain ⟨i, i', hii', hdist⟩ :=
    congruent_edge_lengths (D.tiles_congruent e.1).symm e.2 (e.2 + 1) hne
  obtain ⟨k, hk⟩ := dist_pair_mem_sideLen D.model i i' hii'
  exact ⟨k, hdist.trans hk⟩

theorem word_of_chain_sum (D : CongruentDissection N)
    (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c0 : ℝ) {P Q : Plane} (hPQ : P ≠ Q)
    (hfP : f P = c0) (hfQ : f Q = c0)
    (g : Plane →ₗ[ℝ] ℝ) (cg : ℝ) (hg : ∀ y ∈ D.target.carrier, g y ≤ cg)
    (hgP : g P = cg) (hgQ : g Q < cg)
    (h : Plane →ₗ[ℝ] ℝ) (ch : ℝ) (hh : ∀ y ∈ D.target.carrier, h y ≤ ch)
    (hhQ : h Q = ch) (hhP : h P < ch)
    (hS : segment ℝ P Q ⊆ {y | f y = c0})
    (hint : openSegment ℝ P Q ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ P Q, ∀ i, y ∉ interior (D.tile i).carrier) :
    ∃ n : Fin 3 → ℕ,
      ∑ i : Fin 3, (n i : ℝ) * sideLen D i = dist P Q := by
  classical
  choose cat hcat using chain_edge_length_mem_model D
  refine ⟨fun i => (D.lineChain f c0).filter (fun e => cat e = i) |>.card, ?_⟩
  have hsum := TPErdos.chain_edge_lengths_sum D.toDissection f hf c0 hPQ hfP hfQ
    g cg hg hgP hgQ h ch hh hhQ hhP hS hint hwall
  have hreal : ∑ e ∈ D.lineChain f c0, len D e = dist P Q := by
    have hcongr : ∀ e ∈ D.lineChain f c0,
        (ENNReal.ofReal (len D e)).toReal = len D e :=
      fun e _ => ENNReal.toReal_ofReal dist_nonneg
    have heq : ∑ e ∈ D.lineChain f c0, ENNReal.ofReal (len D e)
        = ENNReal.ofReal (dist P Q) := hsum
    have := congrArg ENNReal.toReal heq
    rwa [ENNReal.toReal_sum (fun e _ => ENNReal.ofReal_ne_top),
      Finset.sum_congr rfl hcongr, ENNReal.toReal_ofReal dist_nonneg] at this
  have hfiber : ∑ i : Fin 3, ∑ e ∈ (D.lineChain f c0).filter (fun e => cat e = i), len D e
      = ∑ e ∈ D.lineChain f c0, len D e :=
    Finset.sum_fiberwise (D.lineChain f c0) cat (len D)
  have hconst : ∀ i : Fin 3,
      ∑ e ∈ (D.lineChain f c0).filter (fun e => cat e = i), len D e
        = ((D.lineChain f c0).filter (fun e => cat e = i)).card * sideLen D i := by
    intro i
    have hval : ∀ e ∈ (D.lineChain f c0).filter (fun e => cat e = i), len D e = sideLen D i := by
      intro e he
      rw [len_eq, hcat e, (Finset.mem_filter.mp he).2]
    rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  have hgoal : ∑ i : Fin 3, (((D.lineChain f c0).filter (fun e => cat e = i)).card : ℝ) * sideLen D i
      = ∑ i : Fin 3, ∑ e ∈ (D.lineChain f c0).filter (fun e => cat e = i), len D e :=
    Finset.sum_congr rfl (fun i _ => (hconst i).symm)
  rw [hgoal, hfiber, hreal]

theorem edge_length_trichotomy (D : CongruentDissection N) (j : Fin N) (k : Fin 3) :
    dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = sideLen D 0
    ∨ dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = sideLen D 1
    ∨ dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = sideLen D 2 := by
  obtain ⟨i, hi⟩ := chain_edge_length_mem_model D (j, k)
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr (Or.inl hi)
  · exact Or.inr (Or.inr hi)

theorem side_walk_congruent (D : CongruentDissection N) (i : Fin 3) :
    ∃ P Q R : ℕ,
      (P : ℝ) * sideLen D 0 + (Q : ℝ) * sideLen D 1 + (R : ℝ) * sideLen D 2
        = dist (D.target.pts i) (D.target.pts (i + 1)) ∧ P + Q + R ≤ 3 * N :=
  D.toDissection.side_walk_abc i _ _ _ (edge_length_trichotomy D)

theorem side_walk_congruent_nat (D : CongruentDissection N) (i : Fin 3) (a b c L : ℕ)
    (ha : sideLen D 0 = (a : ℝ)) (hb : sideLen D 1 = (b : ℝ)) (hc : sideLen D 2 = (c : ℝ))
    (hL : dist (D.target.pts i) (D.target.pts (i + 1)) = (L : ℝ)) :
    ∃ P Q R : ℕ, P * a + Q * b + R * c = L ∧ P + Q + R ≤ 3 * N := by
  refine D.toDissection.side_walk_abc_nat i a b c L (fun j k => ?_) hL
  rcases edge_length_trichotomy D j k with h | h | h
  · exact Or.inl (h.trans ha)
  · exact Or.inr (Or.inl (h.trans hb))
  · exact Or.inr (Or.inr (h.trans hc))

open Erdos634.SssCongruent Erdos634.CertCoord Erdos634.TPErdos in
theorem wallTileB_congruent_wallTileA : wallTileB.Congruent wallTileA := by
  apply congruent_of_sq_dist_perm (Equiv.swap (1 : Fin 3) 2)
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [wallTileA, wallTileB, dist_sq_mkPt, Equiv.swap_apply_def] <;> norm_num

open Erdos634.TPErdos in
noncomputable def wallCongruentDissection : CongruentDissection 2 where
  toDissection := wallDissection
  model := wallTileA
  tiles_congruent := by
    intro i
    fin_cases i
    · show wallTileA.Congruent wallTileA; exact Erdos634.Geometry.Tri.Congruent.refl _
    · show wallTileB.Congruent wallTileA; exact wallTileB_congruent_wallTileA

open Erdos634.TPErdos in

theorem word_of_chain_sum_witness :
    ∃ n : Fin 3 → ℕ,
      ∑ i : Fin 3, (n i : ℝ) * sideLen wallCongruentDissection i = dist wallU wallV :=
  word_of_chain_sum wallCongruentDissection wallF wallF_ne 0 wallU_ne_wallV wallF_u wallF_v
    gBase 0 gBase_bound_target (by rw [wallU, gBase_pt]; norm_num)
    (by rw [wallV, gBase_pt]; norm_num)
    hHyp 2 hHyp_bound (by rw [wallV, hHyp_pt]; norm_num)
    (by rw [wallU, hHyp_pt]; norm_num)
    wall_hS wall_hint wall_hwall

end Erdos634.EdgeWordConversion
end PackMod_20_16

section PackMod_20_17
namespace Erdos634.Placement

open Erdos634.Geometry Erdos634.OrientBridge Erdos634.ChainInstance

noncomputable def edgeWest {N : ℕ} (D : Dissection N) (dir : Plane →ₗ[ℝ] ℝ)
    (e : Fin N × Fin 3) : Plane :=
  open Classical in
  if dir ((D.tile e.1).pts e.2) ≤ dir ((D.tile e.1).pts (e.2 + 1))
  then (D.tile e.1).pts e.2 else (D.tile e.1).pts (e.2 + 1)

noncomputable def edgeEast {N : ℕ} (D : Dissection N) (dir : Plane →ₗ[ℝ] ℝ)
    (e : Fin N × Fin 3) : Plane :=
  open Classical in
  if dir ((D.tile e.1).pts e.2) ≤ dir ((D.tile e.1).pts (e.2 + 1))
  then (D.tile e.1).pts (e.2 + 1) else (D.tile e.1).pts e.2

theorem dir_edgeWest {N : ℕ} (D : Dissection N) (dir : Plane →ₗ[ℝ] ℝ) (e : Fin N × Fin 3) :
    dir (edgeWest D dir e) = edgePos D dir e := by
  classical
  unfold edgeWest edgePos
  split <;> rename_i h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_not_ge h)).symm

theorem dir_edgeEast {N : ℕ} (D : Dissection N) (dir : Plane →ₗ[ℝ] ℝ) (e : Fin N × Fin 3) :
    dir (edgeEast D dir e) = edgeEnd D dir e := by
  classical
  unfold edgeEast edgeEnd
  split <;> rename_i h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_not_ge h)).symm

theorem contiguous_of_no_gap (L R : ℕ → ℝ) (n k : ℕ) (hk1 : k + 1 < n)
    (hnd : ∀ j < n, L j ≤ R j)
    (hsorted : ∀ i j, i ≤ j → j < n → L i ≤ L j)
    (hnoov : ∀ i j, i < j → j < n → R i ≤ L j)
    (hreach : ∃ j ≤ k, L (k + 1) ≤ R j) :
    R k = L (k + 1) := by
  obtain ⟨j, hjk, hj⟩ := hreach
  have hup : R k ≤ L (k + 1) := hnoov k (k + 1) (by omega) hk1
  rcases eq_or_lt_of_le hjk with rfl | hlt
  · exact le_antisymm hup hj
  · have h1 : R j ≤ L k := hnoov j k hlt (by omega)
    have h2 : L k ≤ R k := hnd k (by omega)
    exact le_antisymm hup (le_trans hj (le_trans h1 h2))

theorem shared_junction {N : ℕ} (D : Dissection N) (dir : Plane →ₗ[ℝ] ℝ) (S : Set Plane)
    (hinj : Set.InjOn dir S) (e f : Fin N × Fin 3)
    (hE : edgeEast D dir e ∈ S) (hW : edgeWest D dir f ∈ S)
    (h : edgeEnd D dir e = edgePos D dir f) :
    edgeEast D dir e = edgeWest D dir f := by
  refine hinj hE hW ?_
  rw [dir_edgeEast, dir_edgeWest, h]

theorem constant_of_vertices_eq (T : Tri) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (h0 : g (T.pts 0) = c) (h1 : g (T.pts 1) = c) (h2 : g (T.pts 2) = c) (y : Plane) :
    g y = c := by
  have hb := Erdos634.WallFace.affine_barycentric T g y
  have hw : T.basis.coord 0 y + T.basis.coord 1 y + T.basis.coord 2 y = 1 := by
    have := T.basis.sum_coord_apply_eq_one (k := ℝ) y
    rwa [Fin.sum_univ_three] at this
  rw [h0, h1, h2] at hb
  rw [hb]
  have : T.basis.coord 0 y * c + T.basis.coord 1 y * c + T.basis.coord 2 y * c
      = (T.basis.coord 0 y + T.basis.coord 1 y + T.basis.coord 2 y) * c := by ring
  rw [this, hw, one_mul]

theorem no_double_wall_tile (T : Tri) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ) (hlin : ∃ y, g y ≠ c)
    (h0 : g (T.pts 0) = c) (h1 : g (T.pts 1) = c) (h2 : g (T.pts 2) = c) : False := by
  obtain ⟨y, hy⟩ := hlin
  exact hy (constant_of_vertices_eq T g c h0 h1 h2 y)

end Erdos634.Placement
end PackMod_20_17

section PackMod_20_18
namespace Erdos634.ShadowCover

open Erdos634.Geometry Erdos634.OrientBridge Erdos634.ChainInstance Set

theorem shadow_cover {N : ℕ} (D : Dissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (dir : Plane →ₗ[ℝ] ℝ)
    (hwall : ∀ y ∈ D.target.carrier, g y ≤ c) (a b : Plane) (hab : a ≠ b)
    (hbase : segment ℝ a b ⊆ frontier D.target.carrier)
    (hline : ∀ y ∈ segment ℝ a b, g y = c) :
    uIcc (dir a) (dir b) ⊆
      ⋃ p ∈ {p : Fin N × Fin 3 | Erdos634.WallEdges.WallEdge D g c p},
        Icc (edgePos D dir p) (edgeEnd D dir p) := by
  have hbase' := Erdos634.WallEdges.base_covered_by_wall_edges D g c hwall a b hab hbase hline
  have himg : dir '' (segment ℝ a b) = uIcc (dir a) (dir b) := by
    have h := image_segment ℝ dir.toAffineMap a b
    simp only [LinearMap.coe_toAffineMap] at h
    rw [h, segment_eq_uIcc]
  rw [← himg]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hy
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hbase' hx)
  refine mem_iUnion₂.mpr ⟨p, hp, ?_⟩
  rw [← edge_image_eq_Icc]
  exact ⟨x, hxp, rfl⟩

end Erdos634.ShadowCover
end PackMod_20_18

