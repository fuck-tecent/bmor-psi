import Conjectures.Erdos.P634.Part04
import Conjectures.Erdos.P634.Part12
import Conjectures.Erdos.P634.Part24
import Conjectures.Erdos.P634.Part25
import Conjectures.Erdos.P634.Part29
import Conjectures.Erdos.P634.Part33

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

section PackMod_34_01
namespace Erdos634.MarchKillsFan

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MarchCoords Erdos634.BaseBetaTargetCoord
  Erdos634.MarchKills Erdos634.TilePlacement

theorem wedge_L_BG {α β γ : ℝ} (hγ : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi) :
    Real.pi - (α + β) = γ := by rw [hγ, ← hrel]; ring

theorem wedge_L_GB {α β γ : ℝ} (hγ : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi) :
    Real.pi - (α + γ) = β := by rw [hγ, ← hrel]; ring

theorem wedge_R_BG {α β : ℝ} (hrel : 3 * α + 2 * β = Real.pi) :
    Real.pi - (β + β) = 3 * α := by rw [← hrel]; ring

theorem wedge_R_GB {α β γ : ℝ} (hγ : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi) :
    Real.pi - (β + γ) = α := by rw [hγ, ← hrel]; ring

theorem residual_L_BG {α β : ℝ} (hrel : 3 * α + 2 * β = Real.pi) :
    Real.pi - (α + β + α + α) - α = β - α := by rw [← hrel]; ring

theorem residual_L_GB {α β γ : ℝ} (hγ : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi) :
    Real.pi - (α + γ) - α = β - α := by rw [hγ, ← hrel]; ring

theorem fans_agree {α β γ : ℝ} (hγ : γ = 2 * α + β) : γ - (α + α) = β := by rw [hγ]; ring

theorem beta_sub_alpha_not_cone {α β : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (X Y : ℕ) :
    (X : ℝ) * α + (Y : ℝ) * β ≠ β - α := by
  intro h
  have hsum : (X : ℝ) * α + (Y : ℝ) * β + ((0 : ℕ) : ℝ) * (2 * α + β)
      = ((-1 : ℤ) : ℝ) * α + ((1 : ℤ) : ℝ) * β := by push_cast; linarith
  obtain ⟨h1, _⟩ := Erdos634.Geometry.vertex_multiplicities hrel hirr X Y 0 (-1) 1 hsum
  omega

theorem neg_label_not_cone {α β : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (s t : ℤ) (hst : s < 0 ∨ t < 0) (X Y Z : ℕ) :
    (X : ℝ) * α + (Y : ℝ) * β + (Z : ℝ) * (2 * α + β) ≠ (s : ℝ) * α + (t : ℝ) * β := by
  intro h
  obtain ⟨h1, h2⟩ := Erdos634.Geometry.vertex_multiplicities hrel hirr X Y Z s t h
  omega

theorem ledger_residuals_not_cone {α β : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (X Y Z : ℕ) :
    (X : ℝ) * α + (Y : ℝ) * β + (Z : ℝ) * (2 * α + β) ≠ β - α ∧
    (X : ℝ) * α + (Y : ℝ) * β + (Z : ℝ) * (2 * α + β) ≠ 2 * β - α ∧
    (X : ℝ) * α + (Y : ℝ) * β + (Z : ℝ) * (2 * α + β) ≠ β - 2 * α := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact neg_label_not_cone hrel hirr (-1) 1 (Or.inl (by norm_num)) X Y Z (by push_cast; linarith)
  · exact neg_label_not_cone hrel hirr (-1) 2 (Or.inl (by norm_num)) X Y Z (by push_cast; linarith)
  · exact neg_label_not_cone hrel hirr (-2) 1 (Or.inl (by norm_num)) X Y Z (by push_cast; linarith)

theorem beta_wedge_only_beta {α β : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (X Y Z : ℕ)
    (h : (X : ℝ) * α + (Y : ℝ) * β + (Z : ℝ) * (2 * α + β) = β) :
    X = 0 ∧ Y = 1 ∧ Z = 0 := by
  have hsum : (X : ℝ) * α + (Y : ℝ) * β + (Z : ℝ) * (2 * α + β)
      = ((0 : ℤ) : ℝ) * α + ((1 : ℤ) : ℝ) * β := by push_cast; linarith
  obtain ⟨h1, h2⟩ := Erdos634.Geometry.vertex_multiplicities hrel hirr X Y Z 0 1 hsum
  omega

theorem pi_point_no_fourth_alpha (na nb ng : ℕ) (hx : na + 2 * ng = 3) (hy : nb + ng = 2) :
    na ≤ 3 := by omega

theorem pi_point_gamma_at_most_one_alpha (na nb ng : ℕ) (hx : na + 2 * ng = 3)
    (hy : nb + ng = 2) (hg : 1 ≤ ng) : na ≤ 1 := by omega

theorem modelAlpha_pos {f : ℝ} (hf : 1 < f) : 0 < modelAlpha 1 f := by
  have := (modelBeta_mem one_pos hf).2
  unfold modelAlpha; linarith

theorem modelAlpha_lt_pi_div_three {f : ℝ} (hf : 1 < f) : modelAlpha 1 f < Real.pi / 3 := by
  have := (modelBeta_mem one_pos hf).1
  unfold modelAlpha; linarith

theorem modelAlpha_lt_modelBeta {f : ℝ} (hf : 2 ≤ f) : modelAlpha 1 f < modelBeta 1 f := by
  have hf1 : 1 < f := by linarith
  have hβ := modelBeta_mem one_pos hf1
  have hα0 := modelAlpha_pos hf1
  have hαπ := modelAlpha_lt_pi_div_three hf1
  have hpi := Real.pi_pos
  have hcosα := cos_modelAlpha (e := 1) (f := f) one_pos hf1
  have hcosβ := cos_modelBeta (e := 1) (f := f) one_pos hf1
  have hf0 : (0 : ℝ) < f := by linarith
  have hlt : Real.cos (modelBeta 1 f) < Real.cos (modelAlpha 1 f) := by
    rw [hcosα, hcosβ, baseLen_one]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ f - 2) (by positivity : (0:ℝ) ≤ 2 * f ^ 2 + f + 1),
      pow_pos hf0 2, pow_pos hf0 3]
  by_contra hle
  have hle' : modelBeta 1 f ≤ modelAlpha 1 f := not_lt.mp hle
  have := Real.cos_le_cos_of_nonneg_of_le_pi hβ.1.le (by linarith) hle'
  linarith

theorem sin_half_modelAlpha {f : ℝ} (hf : 1 < f) :
    Real.sin (modelAlpha 1 f / 2) = 1 / (2 * f) := by
  have hf0 : (0 : ℝ) < f := by linarith
  have hα0 := modelAlpha_pos hf
  have hαπ := modelAlpha_lt_pi_div_three hf
  have hpi := Real.pi_pos
  have hsq : Real.sin (modelAlpha 1 f / 2) ^ 2 = (1 / (2 * f)) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub, show 2 * (modelAlpha 1 f / 2) = modelAlpha 1 f by ring,
      cos_modelAlpha one_pos hf]
    field_simp; ring
  have hnn : 0 ≤ Real.sin (modelAlpha 1 f / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  exact (sq_eq_sq₀ hnn (by positivity)).mp hsq

theorem modelAlpha_irrational (f : ℕ) (hf : 2 ≤ f) :
    ¬ ∃ r : ℚ, modelAlpha 1 (f : ℝ) = (r : ℝ) * Real.pi := by
  have hf1 : (1 : ℝ) < f := by exact_mod_cast (by omega : 1 < f)
  refine Erdos634.BaseBetaE1.tile_alpha_irrational 1 f le_rfl (by omega) _ ?_
  rw [sin_half_modelAlpha hf1]; push_cast; ring

theorem angle_bundle_nonvacuous_f3 :
    ∃ α β γ : ℝ, γ = 2 * α + β ∧ 3 * α + 2 * β = Real.pi ∧
      (¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) ∧ 0 < α ∧ α < β := by
  refine ⟨modelAlpha 1 3, modelBeta 1 3, 2 * modelAlpha 1 3 + modelBeta 1 3, rfl,
    modelAngle_rel 1 3, ?_, modelAlpha_pos (by norm_num), modelAlpha_lt_modelBeta (by norm_num)⟩
  have h := modelAlpha_irrational 3 (by norm_num)
  rw [show ((3 : ℕ) : ℝ) = 3 by norm_num] at h
  exact h

theorem tile_det {f : ℝ} (hf : 1 < f) (x : ℝ) :
    det3 x 0 (x + f ^ 2) 0 (x + dBG f / f) (1 / f * apexH f) = f * apexH f := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  unfold det3; field_simp; ring

noncomputable def overrunX (x f : ℝ) : ℝ := x + f ^ 2 - 1 / 2
noncomputable def overrunY (f : ℝ) : ℝ := f / (f ^ 2 - 1) * apexH f

theorem overrun_on_ray {f : ℝ} (hf : 1 < f) (x : ℝ) :
    overrunX x f = x + f ^ 2 / (f ^ 2 - 1) * (f ^ 2 - dBG f / f) ∧
    overrunY f = f ^ 2 / (f ^ 2 - 1) * (1 / f * apexH f) := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : f ^ 2 - 1 ≠ 0 := (by nlinarith : (0:ℝ) < f ^ 2 - 1).ne'
  constructor
  · unfold overrunX dBG; field_simp; ring
  · unfold overrunY; field_simp

theorem pocketR_AC {f : ℝ} (hf : 1 < f) (x : ℝ) :
    dist (mkPt (x + f ^ 2 - dBG f / f) (1 / f * apexH f)) (mkPt (overrunX x f) (overrunY f)) ^ 2
      = 1 := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : f ^ 2 - 1 ≠ 0 := (by nlinarith : (0:ℝ) < f ^ 2 - 1).ne'
  unfold overrunX overrunY
  rw [dist_sq_kapex_kapex hf]; unfold h2 dBG; field_simp; ring

theorem pocketR_VC {f : ℝ} (hf : 1 < f) (x : ℝ) :
    dist (mkPt (x + f ^ 2) 0) (mkPt (overrunX x f) (overrunY f)) ^ 2 = f ^ 2 := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : f ^ 2 - 1 ≠ 0 := (by nlinarith : (0:ℝ) < f ^ 2 - 1).ne'
  unfold overrunX overrunY
  rw [dist_sq_zero_kapex hf]; unfold h2; field_simp; ring

theorem pocketR_VA {f : ℝ} (hf : 1 < f) (x : ℝ) :
    dist (mkPt (x + f ^ 2) 0) (mkPt (x + f ^ 2 - dBG f / f) (1 / f * apexH f)) ^ 2 = f ^ 2 :=
  (cSlotTile_sides x f hf).2.1

theorem pocketR_det {f : ℝ} (hf : 1 < f) (x : ℝ) :
    det3 (x + f ^ 2) 0 (x + f ^ 2 - dBG f / f) (1 / f * apexH f) (overrunX x f) (overrunY f)
      = -(f * apexH f / (f ^ 2 - 1)) := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : f ^ 2 - 1 ≠ 0 := (by nlinarith : (0:ℝ) < f ^ 2 - 1).ne'
  unfold det3 overrunX overrunY dBG; field_simp; ring

theorem pocketR_det_ne {f : ℝ} (hf : 1 < f) (x : ℝ) :
    det3 (x + f ^ 2) 0 (x + f ^ 2 - dBG f / f) (1 / f * apexH f) (overrunX x f) (overrunY f)
      ≠ 0 := by
  rw [pocketR_det hf]
  have hb : 0 < f ^ 2 - 1 := by nlinarith
  have := div_pos (mul_pos (by linarith) (apexH_pos hf)) hb
  linarith

noncomputable def pocketR (x f : ℝ) (hf : 1 < f) : Tri :=
  mkTri (x + f ^ 2) 0 (x + f ^ 2 - dBG f / f) (1 / f * apexH f) (overrunX x f) (overrunY f)
    (pocketR_det_ne hf x)

theorem pocketR_not_tile_multiple {f : ℝ} (hf : 2 ≤ f) (k : ℕ) :
    (k : ℝ) * (f * apexH f) ≠ f * apexH f / (f ^ 2 - 1) := by
  intro h
  have hf1 : 1 < f := by linarith
  have hpos : 0 < f * apexH f := mul_pos (by linarith) (apexH_pos hf1)
  have hb : 0 < f ^ 2 - 1 := by nlinarith
  have h2 : ((k : ℝ) * (f ^ 2 - 1) - 1) * (f * apexH f) = 0 := by
    have h' := h
    rw [eq_div_iff hb.ne'] at h'
    linear_combination h'
  rcases mul_eq_zero.mp h2 with h3 | h3
  · rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · subst hk0; norm_num at h3
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      nlinarith
  · exact absurd h3 hpos.ne'

noncomputable def pocketLX (x f : ℝ) : ℝ := x + (2 * f ^ 2 - 1) / f ^ 2 * (dBG f / f)
noncomputable def pocketLY (f : ℝ) : ℝ := (2 * f ^ 2 - 1) / f ^ 3 * apexH f

theorem pocketL_VK {f : ℝ} (hf : 1 < f) (x : ℝ) :
    dist (mkPt (x + f ^ 2) 0) (mkPt (pocketLX x f) (pocketLY f)) ^ 2 = (f ^ 2 - 1) ^ 2 := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  unfold pocketLX pocketLY
  rw [dist_sq_zero_kapex hf]; unfold h2 dBG; field_simp; ring

theorem pocketL_VA {f : ℝ} (hf : 1 < f) (x : ℝ) :
    dist (mkPt (x + f ^ 2) 0) (mkPt (x + dBG f / f) (1 / f * apexH f)) ^ 2 = (f ^ 2 - 1) ^ 2 :=
  (cSlotTile_sides x f hf).1.2

theorem pocketL_AK {f : ℝ} (hf : 1 < f) (x : ℝ) :
    dist (mkPt (x + dBG f / f) (1 / f * apexH f)) (mkPt (pocketLX x f) (pocketLY f)) ^ 2
      = ((f ^ 2 - 1) / f) ^ 2 := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  unfold pocketLX pocketLY
  rw [dist_sq_kapex_kapex hf]; unfold h2 dBG; field_simp; ring

theorem pocketL_det {f : ℝ} (hf : 1 < f) (x : ℝ) :
    det3 (x + f ^ 2) 0 (x + dBG f / f) (1 / f * apexH f) (pocketLX x f) (pocketLY f)
      = -((f ^ 2 - 1) * apexH f / f) := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  unfold det3 pocketLX pocketLY dBG; field_simp; ring

theorem pocketL_det_ne {f : ℝ} (hf : 1 < f) (x : ℝ) :
    det3 (x + f ^ 2) 0 (x + dBG f / f) (1 / f * apexH f) (pocketLX x f) (pocketLY f) ≠ 0 := by
  rw [pocketL_det hf]
  have hb : 0 < f ^ 2 - 1 := by nlinarith
  have := div_pos (mul_pos hb (apexH_pos hf)) (by linarith : (0:ℝ) < f)
  linarith

noncomputable def pocketL (x f : ℝ) (hf : 1 < f) : Tri :=
  mkTri (x + f ^ 2) 0 (x + dBG f / f) (1 / f * apexH f) (pocketLX x f) (pocketLY f)
    (pocketL_det_ne hf x)

theorem pocketL_not_tile_multiple {f : ℝ} (hf : 2 ≤ f) (k : ℕ) :
    (k : ℝ) * (f * apexH f) ≠ (f ^ 2 - 1) * apexH f / f ∧
    (k : ℝ) * (f * apexH f) ≠ (2 * f ^ 2 - 1) * apexH f / f := by
  have hf1 : 1 < f := by linarith
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hpos := apexH_pos hf1
  constructor
  · intro h
    have h2 : ((k : ℝ) * f ^ 2 - (f ^ 2 - 1)) * apexH f = 0 := by
      have h' := h
      rw [eq_div_iff hf0] at h'
      linear_combination h'
    rcases mul_eq_zero.mp h2 with h3 | h3
    · rcases Nat.eq_zero_or_pos k with hk0 | hk0
      · subst hk0; norm_num at h3; nlinarith
      · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
        nlinarith
    · exact absurd h3 hpos.ne'
  · intro h
    have h2 : ((k : ℝ) * f ^ 2 - (2 * f ^ 2 - 1)) * apexH f = 0 := by
      have h' := h
      rw [eq_div_iff hf0] at h'
      linear_combination h'
    rcases mul_eq_zero.mp h2 with h3 | h3
    · by_cases hk1 : k ≤ 1
      · have : (k : ℝ) ≤ 1 := by exact_mod_cast hk1
        nlinarith
      · have : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
        nlinarith
    · exact absurd h3 hpos.ne'

theorem pockets_f3 :
    (3 : ℝ) * apexH 3 / (3 ^ 2 - 1) = 3 / 8 * apexH 3 ∧
    ((3 : ℝ) ^ 2 - 1) * apexH 3 / 3 = 8 / 3 * apexH 3 ∧
    overrunX 0 3 = 17 / 2 ∧ pocketLX 0 3 = 221 / 81 := by
  refine ⟨by ring, by ring, ?_, ?_⟩
  · unfold overrunX; norm_num
  · unfold pocketLX dBG; norm_num

theorem localAngle_of_oppSide {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (hs0 : sideOpp D.model 0 = f) (hs1 : sideOpp D.model 1 = f ^ 2 - 1)
    (hs2 : sideOpp D.model 2 = f ^ 2)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (i : Fin N) (j : Fin 3) :
    (dist ((D.tile i).pts (j + 1)) ((D.tile i).pts (j + 2)) = f →
      (D.tile i).localAngle ((D.tile i).pts j) = α) ∧
    (dist ((D.tile i).pts (j + 1)) ((D.tile i).pts (j + 2)) = f ^ 2 - 1 →
      (D.tile i).localAngle ((D.tile i).pts j) = β) ∧
    (dist ((D.tile i).pts (j + 1)) ((D.tile i).pts (j + 2)) = f ^ 2 →
      (D.tile i).localAngle ((D.tile i).pts j) = γ) := by
  rw [Tri.localAngle_vertex]
  obtain ⟨k, hk, hd⟩ :=
    Erdos634.CornerBaseEdgesReal.congruent_opposite_side (D.tiles_congruent i).symm j
  rw [hk]
  simp only [sideOpp] at hs0 hs1 hs2
  have h1 : f ≠ f ^ 2 - 1 := by nlinarith
  have h2 : f ≠ f ^ 2 := by nlinarith
  have h3 : f ^ 2 - 1 ≠ f ^ 2 := by linarith
  fin_cases k <;> simp at hd hs0 hs1 hs2 ⊢
  · refine ⟨fun _ => hα', fun h => ?_, fun h => ?_⟩
    · exact absurd (hs0.symm.trans (hd.trans h)) h1
    · exact absurd (hs0.symm.trans (hd.trans h)) h2
  · refine ⟨fun h => ?_, fun _ => hβ', fun h => ?_⟩
    · exact absurd (hs1.symm.trans (hd.trans h)) h1.symm
    · exact absurd (hs1.symm.trans (hd.trans h)) h3
  · refine ⟨fun h => ?_, fun h => ?_, fun _ => hγ'⟩
    · exact absurd (hs2.symm.trans (hd.trans h)) h2.symm
    · exact absurd (hs2.symm.trans (hd.trans h)) h3.symm

theorem dist_eq_of_sq_eq {d s : ℝ} (hd : d ^ 2 = s ^ 2) (h0 : 0 ≤ d) (hs : 0 ≤ s) : d = s :=
  (sq_eq_sq₀ h0 hs).mp hd

structure ModelData {N : ℕ} (D : CongruentDissection N) (f α β γ : ℝ) : Prop where
  hs0 : sideOpp D.model 0 = f
  hs1 : sideOpp D.model 1 = f ^ 2 - 1
  hs2 : sideOpp D.model 2 = f ^ 2
  hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α
  hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β
  hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ

theorem cSlotTile_localAngle_V {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (hM : ModelData D f α β γ) {i : Fin N} {x : ℝ} (hi : D.tile i = cSlotTile x f (by linarith)) :
    (D.tile i).localAngle (mkPt (x + f ^ 2) 0) = α := by
  have hf1 : 1 < f := by linarith
  have hV : mkPt (x + f ^ 2) 0 = (D.tile i).pts 1 := by rw [hi]; rfl
  rw [hV]
  refine (localAngle_of_oppSide D hf hM.hs0 hM.hs1 hM.hs2 hM.hα' hM.hβ' hM.hγ' i 1).1 ?_
  rw [hi]
  show dist ((cSlotTile x f hf1).pts 2) ((cSlotTile x f hf1).pts 0) = f
  rw [dist_comm]
  exact dist_eq_of_sq_eq (cSlotTile_sides x f hf1).1.1 dist_nonneg (by linarith)

theorem aTileBG_localAngle_left {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (hM : ModelData D f α β γ) {j : Fin N} {t : ℝ} (hj : D.tile j = aTileBG t f (by linarith)) :
    (D.tile j).localAngle (mkPt t 0) = β := by
  have hf1 : 1 < f := by linarith
  have hV : mkPt t 0 = (D.tile j).pts 1 := by rw [hj]; rfl
  rw [hV]
  refine (localAngle_of_oppSide D hf hM.hs0 hM.hs1 hM.hs2 hM.hα' hM.hβ' hM.hγ' j 1).2.1 ?_
  rw [hj]
  show dist (mkPt (t + dBG f) (apexH f)) (mkPt (t + f) 0) = f ^ 2 - 1
  refine dist_eq_of_sq_eq ?_ dist_nonneg (by nlinarith)
  rw [dist_comm, dist_sq_zero_apex hf1]
  have := bg_right f (by linarith : (0:ℝ) < f).ne'
  rw [← this]; ring

theorem aTileGB_localAngle_left {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (hM : ModelData D f α β γ) {j : Fin N} {t : ℝ} (hj : D.tile j = aTileGB t f (by linarith)) :
    (D.tile j).localAngle (mkPt t 0) = γ := by
  have hf1 : 1 < f := by linarith
  have hV : mkPt t 0 = (D.tile j).pts 0 := by rw [hj]; rfl
  rw [hV]
  refine (localAngle_of_oppSide D hf hM.hs0 hM.hs1 hM.hs2 hM.hα' hM.hβ' hM.hγ' j 0).2.2 ?_
  rw [hj]
  show dist (mkPt (t + f) 0) (mkPt (t + dGB f) (apexH f)) = f ^ 2
  refine dist_eq_of_sq_eq ?_ dist_nonneg (by positivity)
  rw [dist_sq_zero_apex hf1]
  have := gb_right f (by linarith : (0:ℝ) < f).ne'
  rw [← this]; ring

theorem flushFiller_localAngle {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (hM : ModelData D f α β γ) {k : Fin N} {t : ℝ}
    (hk : D.tile k = flushFiller t f (by linarith)) :
    (D.tile k).localAngle (mkPt (t + f) 0) = α := by
  have hf1 : 1 < f := by linarith
  have hV : mkPt (t + f) 0 = (D.tile k).pts 0 := by rw [hk]; rfl
  rw [hV]
  refine (localAngle_of_oppSide D hf hM.hs0 hM.hs1 hM.hs2 hM.hα' hM.hβ' hM.hγ' k 0).1 ?_
  rw [hk]
  show dist (mkPt (t + f + dBG f) (apexH f)) (mkPt (t + dBG f) (apexH f)) = f
  refine dist_eq_of_sq_eq ?_ dist_nonneg (by linarith)
  rw [show apexH f = 1 * apexH f by ring, dist_sq_kapex_kapex hf1]; ring

theorem offsetFiller_localAngle {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (hM : ModelData D f α β γ) {k : Fin N} {t : ℝ}
    (hk : D.tile k = offsetFiller t f (by linarith)) :
    (D.tile k).localAngle (mkPt (t + f) 0) = α := by
  have hf1 : 1 < f := by linarith
  have hV : mkPt (t + f) 0 = (D.tile k).pts 0 := by rw [hk]; rfl
  rw [hV]
  refine (localAngle_of_oppSide D hf hM.hs0 hM.hs1 hM.hs2 hM.hα' hM.hβ' hM.hγ' k 0).1 ?_
  rw [hk]
  exact dist_eq_of_sq_eq (offsetFiller_sides t f hf1).2.2 dist_nonneg (by linarith)

theorem base_point_mem_frontier {f : ℝ} (hf : 1 < f) {v : ℝ} (h0 : 0 ≤ v)
    (hL : v ≤ baseLen 1 f) :
    mkPt v 0 ∈ frontier (baseBetaTarget 1 f one_pos hf).carrier := by
  apply Erdos634.SideWall.edge_subset_frontier _ 0
  have hLpos := baseLen_pos one_pos hf
  show mkPt v 0 ∈ segment ℝ (mkPt 0 0) (mkPt (baseLen 1 f) 0)
  refine ⟨1 - v / baseLen 1 f, v / baseLen 1 f, ?_, by positivity, by ring, ?_⟩
  · rw [sub_nonneg, div_le_one hLpos]; exact hL
  · ext k
    fin_cases k
    · simp [mkPt_zero]
      first | done | field_simp
    · simp [mkPt_one]

theorem base_point_not_vertex {f : ℝ} (hf : 1 < f) {v : ℝ} (h0 : 0 < v)
    (hL : v < baseLen 1 f) :
    mkPt v 0 ∉ Set.range (baseBetaTarget 1 f one_pos hf).pts := by
  rintro ⟨k, hk⟩
  have hH := height_pos one_pos hf
  fin_cases k
  · have := congrArg (fun p : Plane => p 0) hk
    simp [mkPt_zero] at this; linarith
  · have := congrArg (fun p : Plane => p 0) hk
    simp [mkPt_zero] at this; linarith
  · have := congrArg (fun p : Plane => p 1) hk
    simp [mkPt_one] at this; linarith

theorem distinct_of_pos_ne {α β γ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α ≠ β)
    (hγ : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi) :
    α ≠ β ∧ α ≠ γ ∧ α ≠ Real.pi ∧ α ≠ 0 ∧ β ≠ γ ∧ β ≠ Real.pi ∧ β ≠ 0 ∧ γ ≠ Real.pi ∧ γ ≠ 0 ∧
      Real.pi ≠ 0 := by
  subst hγ
  refine ⟨hαβ, ?_, ?_, hα.ne', ?_, ?_, hβ.ne', ?_, ?_, Real.pi_pos.ne'⟩ <;> nlinarith

theorem distinct_of_order {α β γ : ℝ} (hα : 0 < α) (hαβ : α < β) (hγ : γ = 2 * α + β)
    (hrel : 3 * α + 2 * β = Real.pi) :
    α ≠ β ∧ α ≠ γ ∧ α ≠ Real.pi ∧ α ≠ 0 ∧ β ≠ γ ∧ β ≠ Real.pi ∧ β ≠ 0 ∧ γ ≠ Real.pi ∧ γ ≠ 0 ∧
      Real.pi ≠ 0 :=
  distinct_of_pos_ne hα (hα.trans hαβ) hαβ.ne hγ hrel

theorem straight_point_no_fourth_alpha {N : ℕ} (D : CongruentDissection N) {α β γ : ℝ}
    (hα : 0 < α) (hβpos : 0 < β) (hαβ : α ≠ β) (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    {v : Plane} (hv : v ∈ frontier D.target.carrier) (hnv : v ∉ Set.range D.target.pts)
    {i k₁ k₂ l : Fin N} (h12 : i ≠ k₁) (h13 : i ≠ k₂) (h14 : i ≠ l) (h23 : k₁ ≠ k₂)
    (h24 : k₁ ≠ l) (h34 : k₂ ≠ l)
    (hi : (D.tile i).localAngle v = α) (hk₁ : (D.tile k₁).localAngle v = α)
    (hk₂ : (D.tile k₂).localAngle v = α) (hl : (D.tile l).localAngle v = α) : False := by
  classical
  obtain ⟨hαβ', hαγ, hαπ, hα0, hβγ, hβπ, hβ0, hγπ, hγ0, hπ0⟩ := distinct_of_pos_ne hα hβpos hαβ hγdef hrel
  have hsub : ({i, k₁, k₂, l} : Finset (Fin N)) ⊆ ({m | (D.tile m).localAngle v = α} : Finset (Fin N)) := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hm with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({i, k₁, k₂, l} : Finset (Fin N)).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h34]
    · simp [h23, h24]
    · simp [h12, h13, h14]
  have h4 := Finset.card_le_card hsub
  rw [hcard] at h4
  rcases Erdos634.Geometry.Dissection.congruentDissection_boundary_figure_cases D α β γ hαβ' hαγ
      hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hα' hβ' hγ' hv hnv with
    ⟨_, hA, _, _⟩ | ⟨hA, _, _⟩ | ⟨hA, _, _⟩ <;> omega

theorem straight_point_gamma_no_second_alpha {N : ℕ} (D : CongruentDissection N) {α β γ : ℝ}
    (hα : 0 < α) (hβpos : 0 < β) (hαβ : α ≠ β) (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    {v : Plane} (hv : v ∈ frontier D.target.carrier) (hnv : v ∉ Set.range D.target.pts)
    {i j l : Fin N} (hil : i ≠ l)
    (hi : (D.tile i).localAngle v = α) (hj : (D.tile j).localAngle v = γ)
    (hl : (D.tile l).localAngle v = α) : False := by
  classical
  obtain ⟨hαβ', hαγ, hαπ, hα0, hβγ, hβπ, hβ0, hγπ, hγ0, hπ0⟩ := distinct_of_pos_ne hα hβpos hαβ hγdef hrel
  have hsubα : ({i, l} : Finset (Fin N)) ⊆ ({m | (D.tile m).localAngle v = α} : Finset (Fin N)) := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hm with rfl | rfl <;> assumption
  have hsubγ : ({j} : Finset (Fin N)) ⊆ ({m | (D.tile m).localAngle v = γ} : Finset (Fin N)) := by
    intro m hm
    simp only [Finset.mem_singleton] at hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    subst hm; exact hj
  have h2 := Finset.card_le_card hsubα
  rw [Finset.card_pair hil] at h2
  have h1 := Finset.card_le_card hsubγ
  rw [Finset.card_singleton] at h1
  rcases Erdos634.Geometry.Dissection.congruentDissection_boundary_figure_cases D α β γ hαβ' hαγ
      hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hα' hβ' hγ' hv hnv with
    ⟨_, hA, _, hG⟩ | ⟨hA, _, hG⟩ | ⟨hA, _, hG⟩ <;> omega

theorem straight_point_three_alpha_two_beta {N : ℕ} (D : CongruentDissection N) {α β γ : ℝ}
    (hα : 0 < α) (hβpos : 0 < β) (hαβ : α ≠ β) (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    {v : Plane} (hv : v ∈ frontier D.target.carrier) (hnv : v ∉ Set.range D.target.pts)
    {i k₁ k₂ : Fin N} (h12 : i ≠ k₁) (h13 : i ≠ k₂) (h23 : k₁ ≠ k₂)
    (hi : (D.tile i).localAngle v = α) (hk₁ : (D.tile k₁).localAngle v = α)
    (hk₂ : (D.tile k₂).localAngle v = α) :
    ({m | (D.tile m).localAngle v = β} : Finset (Fin N)).card = 2 := by
  classical
  obtain ⟨hαβ', hαγ, hαπ, hα0, hβγ, hβπ, hβ0, hγπ, hγ0, hπ0⟩ := distinct_of_pos_ne hα hβpos hαβ hγdef hrel
  have hsub : ({i, k₁, k₂} : Finset (Fin N)) ⊆ ({m | (D.tile m).localAngle v = α} : Finset (Fin N)) := by
    intro m hm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hm with rfl | rfl | rfl <;> assumption
  have hcard : ({i, k₁, k₂} : Finset (Fin N)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]
  have h3 := Finset.card_le_card hsub
  rw [hcard] at h3
  rcases Erdos634.Geometry.Dissection.congruentDissection_boundary_figure_cases D α β γ hαβ' hαγ
      hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hα' hβ' hγ' hv hnv with
    ⟨_, hA, _, _⟩ | ⟨hA, hB, _⟩ | ⟨hA, _, _⟩
  · omega
  · exact hB
  · omega

theorem c_slot_kill {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith))
    (hM : ModelData D f α β γ)
    (hα : 0 < α) (hβpos : 0 < β) (hαβ : α ≠ β) (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {x : ℝ} (hx : 0 ≤ x) (hxL : x + f ^ 2 < baseLen 1 f)
    {i k₁ k₂ : Fin N} (h12 : i ≠ k₁) (h13 : i ≠ k₂) (h23 : k₁ ≠ k₂)
    (hi : D.tile i = cSlotTile x f (by linarith))
    (hk₁ : (D.tile k₁).localAngle (mkPt (x + f ^ 2) 0) = α)
    (hk₂ : (D.tile k₂).localAngle (mkPt (x + f ^ 2) 0) = α) :
    ∀ l : Fin N, l ≠ i → l ≠ k₁ → l ≠ k₂ → (D.tile l).localAngle (mkPt (x + f ^ 2) 0) ≠ α := by
  intro l hli hl1 hl2 hl
  have hf1 : 1 < f := by linarith
  have hv : mkPt (x + f ^ 2) 0 ∈ frontier D.target.carrier := by
    rw [htgt]; exact base_point_mem_frontier hf1 (by positivity) hxL.le
  have hnv : mkPt (x + f ^ 2) 0 ∉ Set.range D.target.pts := by
    rw [htgt]; exact base_point_not_vertex hf1 (by positivity) hxL
  exact straight_point_no_fourth_alpha D hα hβpos hαβ hγdef hrel hirr hM.hα' hM.hβ' hM.hγ' hv hnv
    h12 h13 (Ne.symm hli) h23 (Ne.symm hl1) (Ne.symm hl2)
    (cSlotTile_localAngle_V D hf hM hi) hk₁ hk₂ hl

theorem c_slot_kill_gb {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith))
    (hM : ModelData D f α β γ)
    (hα : 0 < α) (hβpos : 0 < β) (hαβ : α ≠ β) (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {x : ℝ} (hx : 0 ≤ x) (hxL : x + f ^ 2 < baseLen 1 f)
    {i j : Fin N}
    (hi : D.tile i = cSlotTile x f (by linarith))
    (hj : D.tile j = aTileGB (x + f ^ 2) f (by linarith)) :
    ∀ l : Fin N, l ≠ i → (D.tile l).localAngle (mkPt (x + f ^ 2) 0) ≠ α := by
  intro l hli hl
  have hf1 : 1 < f := by linarith
  have hv : mkPt (x + f ^ 2) 0 ∈ frontier D.target.carrier := by
    rw [htgt]; exact base_point_mem_frontier hf1 (by positivity) hxL.le
  have hnv : mkPt (x + f ^ 2) 0 ∉ Set.range D.target.pts := by
    rw [htgt]; exact base_point_not_vertex hf1 (by positivity) hxL
  exact straight_point_gamma_no_second_alpha D hα hβpos hαβ hγdef hrel hirr hM.hα' hM.hβ' hM.hγ' hv hnv
    (Ne.symm hli) (cSlotTile_localAngle_V D hf hM hi) (aTileGB_localAngle_left D hf hM hj) hl

theorem c_slot_forced_beta {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith))
    (hM : ModelData D f α β γ)
    (hα : 0 < α) (hβpos : 0 < β) (hαβ : α ≠ β) (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {x : ℝ} (hx : 0 ≤ x) (hxL : x + f ^ 2 < baseLen 1 f)
    {i j k₁ k₂ : Fin N} (h12 : i ≠ k₁) (h13 : i ≠ k₂) (h23 : k₁ ≠ k₂)
    (hi : D.tile i = cSlotTile x f (by linarith))
    (hj : D.tile j = aTileBG (x + f ^ 2) f (by linarith))
    (hk₁ : (D.tile k₁).localAngle (mkPt (x + f ^ 2) 0) = α)
    (hk₂ : (D.tile k₂).localAngle (mkPt (x + f ^ 2) 0) = α) :
    ∃ l : Fin N, l ≠ j ∧ (D.tile l).localAngle (mkPt (x + f ^ 2) 0) = β ∧
      ∀ m : Fin N, (D.tile m).localAngle (mkPt (x + f ^ 2) 0) = β → m = j ∨ m = l := by
  classical
  have hf1 : 1 < f := by linarith
  have hv : mkPt (x + f ^ 2) 0 ∈ frontier D.target.carrier := by
    rw [htgt]; exact base_point_mem_frontier hf1 (by positivity) hxL.le
  have hnv : mkPt (x + f ^ 2) 0 ∉ Set.range D.target.pts := by
    rw [htgt]; exact base_point_not_vertex hf1 (by positivity) hxL
  have hcard := straight_point_three_alpha_two_beta D hα hβpos hαβ hγdef hrel hirr hM.hα' hM.hβ' hM.hγ'
    hv hnv h12 h13 h23 (cSlotTile_localAngle_V D hf hM hi) hk₁ hk₂
  have hjβ : (D.tile j).localAngle (mkPt (x + f ^ 2) 0) = β := aTileBG_localAngle_left D hf hM hj
  set S : Finset (Fin N) := ({m | (D.tile m).localAngle (mkPt (x + f ^ 2) 0) = β} : Finset (Fin N)) with hS
  have hjS : j ∈ S := by simp [hS, hjβ]
  obtain ⟨l, hlS, hlj⟩ : ∃ l ∈ S, l ≠ j := by
    by_contra hcon
    have hall : ∀ m ∈ S, m = j := fun m hm => by
      by_contra hne; exact hcon ⟨m, hm, hne⟩
    have : S = {j} := by
      ext m; constructor
      · intro hm; simp [hall m hm]
      · intro hm; simp at hm; subst hm; exact hjS
    rw [this, Finset.card_singleton] at hcard; omega
  refine ⟨l, hlj, by simpa [hS] using hlS, fun m hm => ?_⟩
  by_contra hcon
  have hmj : m ≠ j := fun h => hcon (Or.inl h)
  have hml : m ≠ l := fun h => hcon (Or.inr h)
  have hsub : ({j, l, m} : Finset (Fin N)) ⊆ S := by
    intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl
    · exact hjS
    · exact hlS
    · simp [hS, hm]
  have h3 : ({j, l, m} : Finset (Fin N)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hml.symm]
    simp [hlj.symm, hmj.symm]
  have := Finset.card_le_card hsub
  omega

theorem cslot_config_in_target {f : ℝ} (hf : 2 ≤ f) {x : ℝ} (hx : 0 ≤ x)
    (hxL : x + f ^ 2 + 2 * dBG f ≤ baseLen 1 f) :
    (∀ k, (cSlotTile x f (by linarith)).pts k ∈ (baseBetaTarget 1 f one_pos (by linarith)).carrier) ∧
    (∀ k, (aTileBG (x + f ^ 2) f (by linarith)).pts k
      ∈ (baseBetaTarget 1 f one_pos (by linarith)).carrier) := by
  have hf1 : 1 < f := by linarith
  have hH := height_pos one_pos hf1
  have hf0 : (0:ℝ) < f := by linarith
  have hL := baseLen_pos one_pos hf1
  have hpos := apexH_pos hf1
  have hL' : baseLen 1 f = 3 * f ^ 2 - 1 := baseLen_one f
  have hapexH : apexH f = height 1 f / f := rfl
  have hdBG : 2 * dBG f = (3 * f ^ 2 - 1) / f := by unfold dBG; field_simp
  have hfL : f ≤ 2 * dBG f := by rw [hdBG, le_div_iff₀ hf0]; nlinarith
  have hxf : x * f ≤ (2 * f ^ 2 - 1) * f - (3 * f ^ 2 - 1) := by
    have h1 : (3 * f ^ 2 - 1) / f ≤ 2 * f ^ 2 - 1 - x := by rw [hdBG, hL'] at hxL; linarith
    rw [div_le_iff₀ hf0] at h1; nlinarith
  have base_pt : ∀ v, 0 ≤ v → v ≤ baseLen 1 f →
      mkPt v 0 ∈ (baseBetaTarget 1 f one_pos hf1).carrier := by
    intro v h0 hv
    refine mem_carrier_of_dets (target_det_pos one_pos hf1) ?_ ?_ ?_ <;> unfold det3
    · nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ baseLen 1 f - v) hH.le]
    · nlinarith [mul_nonneg h0 hH.le]
    · nlinarith
  have capex : mkPt (x + dBG f / f) (1 / f * apexH f)
      ∈ (baseBetaTarget 1 f one_pos hf1).carrier := by
    refine mem_carrier_of_dets (target_det_pos one_pos hf1) ?_ ?_ ?_
    · have e : det3 (x + dBG f / f) (1 / f * apexH f) (baseLen 1 f) 0 (baseLen 1 f / 2)
          (height 1 f) = height 1 f / f ^ 2 * ((3 * f ^ 2 - 1) * (f ^ 2 - 1) - x * f ^ 2) := by
        unfold det3 dBG; rw [hapexH, hL']; field_simp; ring
      rw [e]
      apply mul_nonneg (by positivity)
      nlinarith [mul_le_mul_of_nonneg_right hxf hf0.le, pow_pos hf0 2, pow_pos hf0 3,
        pow_pos hf0 4, mul_nonneg (mul_nonneg hf0.le hf0.le) (by linarith : (0:ℝ) ≤ f - 2)]
    · have e : det3 0 0 (x + dBG f / f) (1 / f * apexH f) (baseLen 1 f / 2) (height 1 f)
          = height 1 f * x := by
        unfold det3 dBG; rw [hapexH, hL']; field_simp; ring
      rw [e]; exact mul_nonneg hH.le hx
    · have e : det3 0 0 (baseLen 1 f) 0 (x + dBG f / f) (1 / f * apexH f)
          = baseLen 1 f * (1 / f * apexH f) := by unfold det3; ring
      rw [e]; positivity
  have bgapex : mkPt (x + f ^ 2 + dBG f) (apexH f)
      ∈ (baseBetaTarget 1 f one_pos hf1).carrier := by
    refine mem_carrier_of_dets (target_det_pos one_pos hf1) ?_ ?_ ?_
    · have e : det3 (x + f ^ 2 + dBG f) (apexH f) (baseLen 1 f) 0 (baseLen 1 f / 2) (height 1 f)
          = height 1 f * (baseLen 1 f - (x + f ^ 2 + 2 * dBG f)) := by
        unfold det3 dBG; rw [hapexH, hL']; field_simp; ring
      rw [e]; exact mul_nonneg hH.le (by linarith)
    · have e : det3 0 0 (x + f ^ 2 + dBG f) (apexH f) (baseLen 1 f / 2) (height 1 f)
          = height 1 f * (x + f ^ 2) := by
        unfold det3 dBG; rw [hapexH, hL']; field_simp; ring
      rw [e]; exact mul_nonneg hH.le (by positivity)
    · have e : det3 0 0 (baseLen 1 f) 0 (x + f ^ 2 + dBG f) (apexH f)
          = baseLen 1 f * apexH f := by unfold det3; ring
      rw [e]; positivity
  have hxL1 : x + f ^ 2 ≤ baseLen 1 f := by linarith
  have hxL2 : x + f ^ 2 + f ≤ baseLen 1 f := by linarith
  constructor <;> intro k <;> fin_cases k
  · exact base_pt x hx (by linarith)
  · exact base_pt (x + f ^ 2) (by positivity) hxL1
  · exact capex
  · exact base_pt (x + f ^ 2 + f) (by positivity) hxL2
  · exact base_pt (x + f ^ 2) (by positivity) hxL1
  · exact bgapex

theorem cslot_f3 :
    (0 : ℝ) + 3 ^ 2 = 9 ∧ dBG 3 / 3 = 13 / 9 ∧ (0 : ℝ) + 3 ^ 2 + dBG 3 = 40 / 3 ∧
    baseLen 1 3 = 26 ∧ (0 : ℝ) + 3 ^ 2 + 2 * dBG 3 ≤ baseLen 1 3 := by
  refine ⟨by norm_num, ?_, ?_, ?_, ?_⟩ <;> simp only [dBG, baseLen, Nq] <;> norm_num

end Erdos634.MarchKillsFan
end PackMod_34_01

section PackMod_34_02
namespace Erdos634.CertNode

open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom Erdos634.PlacementCompleteness
  Erdos634.SixPlacements

noncomputable def sr (Dn : ℝ) : ℝ := Real.sqrt Dn

theorem sr_pos {Dn : ℝ} (hD : 0 < Dn) : 0 < sr Dn := Real.sqrt_pos.mpr hD

theorem sr_sq {Dn : ℝ} (hD : 0 < Dn) : sr Dn ^ 2 = Dn := Real.sq_sqrt hD.le

theorem sr_lt {Dn B : ℝ} (hD : 0 < Dn) (hB : 0 < B) (h : Dn < B ^ 2) : sr Dn < B := by
  nlinarith [sr_sq hD, sr_pos hD]

theorem sr_gt {Dn B : ℝ} (hD : 0 < Dn) (hB : 0 ≤ B) (h : B ^ 2 < Dn) : B < sr Dn := by
  nlinarith [sr_sq hD, sr_pos hD]

noncomputable def rp (Dn x y : ℝ) : Plane := mkPt x (y * sr Dn)

@[simp] theorem rp_zero (Dn x y : ℝ) : rp Dn x y 0 = x := by simp [rp]
@[simp] theorem rp_one (Dn x y : ℝ) : rp Dn x y 1 = y * sr Dn := by simp [rp]

theorem rp_eq_mkPt_zero (Dn x : ℝ) : rp Dn x 0 = mkPt x 0 := by simp [rp]

theorem exists_rp {Dn : ℝ} (hD : 0 < Dn) (p : Plane) : ∃ X Y : ℝ, p = rp Dn X Y := by
  refine ⟨p 0, p 1 / sr Dn, plane_ext ?_ ?_⟩
  · simp
  · simp only [rp_one]; field_simp [(sr_pos hD).ne']

theorem rp_add_smul (Dn xv yv c a b : ℝ) :
    rp Dn xv yv + c • rp Dn a b = rp Dn (xv + c * a) (yv + c * b) := by
  refine plane_ext ?_ ?_ <;> simp <;> ring

theorem rp_unit {Dn a b : ℝ} (hD : 0 < Dn) (h : a ^ 2 + Dn * b ^ 2 = 1) :
    (rp Dn a b) 0 ^ 2 + (rp Dn a b) 1 ^ 2 = 1 := by
  simp only [rp_zero, rp_one]
  linear_combination (b ^ 2) * sr_sq hD + h

theorem dist_rp_sq (Dn : ℝ) (hD : 0 < Dn) (x₁ y₁ x₂ y₂ : ℝ) :
    dist (rp Dn x₁ y₁) (rp Dn x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + Dn * (y₁ - y₂) ^ 2 := by
  rw [rp, rp, dist_sq_mkPt]
  linear_combination ((y₁ - y₂) ^ 2) * sr_sq hD

theorem dist_rp {Dn : ℝ} (hD : 0 < Dn) {x₁ y₁ x₂ y₂ c : ℝ} (hc : 0 ≤ c)
    (h : (x₁ - x₂) ^ 2 + Dn * (y₁ - y₂) ^ 2 = c ^ 2) :
    dist (rp Dn x₁ y₁) (rp Dn x₂ y₂) = c := by
  have := dist_rp_sq Dn hD x₁ y₁ x₂ y₂
  rw [h] at this
  nlinarith [dist_nonneg (x := rp Dn x₁ y₁) (y := rp Dn x₂ y₂)]

def ef (x₀ y₀ x₁ y₁ X Y : ℝ) : ℝ := (x₁ - x₀) * (Y - y₀) - (X - x₀) * (y₁ - y₀)

theorem det3_rp (Dn x₀ y₀ x₁ y₁ X Y : ℝ) :
    det3 x₀ (y₀ * sr Dn) x₁ (y₁ * sr Dn) X (Y * sr Dn) = sr Dn * ef x₀ y₀ x₁ y₁ X Y := by
  unfold det3 ef; ring

theorem ef_cyc (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) :
    ef x₁ y₁ x₂ y₂ x₀ y₀ = ef x₀ y₀ x₁ y₁ x₂ y₂ ∧ ef x₂ y₂ x₀ y₀ x₁ y₁ = ef x₀ y₀ x₁ y₁ x₂ y₂ := by
  unfold ef; constructor <;> ring

theorem ef_split (x₀ y₀ x₁ y₁ x₂ y₂ X Y : ℝ) :
    ef x₁ y₁ x₂ y₂ X Y + ef x₂ y₂ x₀ y₀ X Y + ef x₀ y₀ x₁ y₁ X Y = ef x₀ y₀ x₁ y₁ x₂ y₂ := by
  unfold ef; ring

theorem rtri_det {Dn : ℝ} (hD : 0 < Dn) {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ} (h : 0 < ef x₀ y₀ x₁ y₁ x₂ y₂) :
    0 < det3 x₀ (y₀ * sr Dn) x₁ (y₁ * sr Dn) x₂ (y₂ * sr Dn) := by
  rw [det3_rp]; exact mul_pos (sr_pos hD) h

noncomputable def rtri (Dn : ℝ) (hD : 0 < Dn) (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ)
    (h : 0 < ef x₀ y₀ x₁ y₁ x₂ y₂) : Tri :=
  mkTri x₀ (y₀ * sr Dn) x₁ (y₁ * sr Dn) x₂ (y₂ * sr Dn) (rtri_det hD h).ne'

theorem rtri_pts (Dn : ℝ) (hD : 0 < Dn) (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) (h : 0 < ef x₀ y₀ x₁ y₁ x₂ y₂) :
    (rtri Dn hD x₀ y₀ x₁ y₁ x₂ y₂ h).pts 0 = rp Dn x₀ y₀ ∧
    (rtri Dn hD x₀ y₀ x₁ y₁ x₂ y₂ h).pts 1 = rp Dn x₁ y₁ ∧
    (rtri Dn hD x₀ y₀ x₁ y₁ x₂ y₂ h).pts 2 = rp Dn x₂ y₂ := ⟨rfl, rfl, rfl⟩

theorem mem_rtri {Dn : ℝ} (hD : 0 < Dn) {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ} (h : 0 < ef x₀ y₀ x₁ y₁ x₂ y₂)
    {X Y : ℝ} (h₀ : 0 ≤ ef x₀ y₀ x₁ y₁ X Y) (h₁ : 0 ≤ ef x₁ y₁ x₂ y₂ X Y)
    (h₂ : 0 ≤ ef x₂ y₂ x₀ y₀ X Y) :
    rp Dn X Y ∈ (rtri Dn hD x₀ y₀ x₁ y₁ x₂ y₂ h).carrier := by
  have hs := (sr_pos hD).le
  refine mem_carrier_of_dets (rtri_det hD h) ?_ ?_ ?_
  · have e : det3 X (Y * sr Dn) x₁ (y₁ * sr Dn) x₂ (y₂ * sr Dn) = sr Dn * ef x₁ y₁ x₂ y₂ X Y := by
      unfold det3 ef; ring
    rw [e]; exact mul_nonneg hs h₁
  · have e : det3 x₀ (y₀ * sr Dn) X (Y * sr Dn) x₂ (y₂ * sr Dn) = sr Dn * ef x₂ y₂ x₀ y₀ X Y := by
      unfold det3 ef; ring
    rw [e]; exact mul_nonneg hs h₂
  · rw [det3_rp]; exact mul_nonneg hs h₀

theorem lineFun_rp (Dn px py qx qy X Y : ℝ) :
    lineFun px (py * sr Dn) qx (qy * sr Dn) (rp Dn X Y) = sr Dn * ef px py qx qy X Y := by
  simp only [lineFun_apply, rp_zero, rp_one, ef]; ring

theorem rtri_ef_nonneg {Dn : ℝ} (hD : 0 < Dn) {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ}
    (h : 0 < ef x₀ y₀ x₁ y₁ x₂ y₂) {X Y : ℝ}
    (hm : rp Dn X Y ∈ (rtri Dn hD x₀ y₀ x₁ y₁ x₂ y₂ h).carrier) :
    0 ≤ ef x₀ y₀ x₁ y₁ X Y ∧ 0 ≤ ef x₁ y₁ x₂ y₂ X Y ∧ 0 ≤ ef x₂ y₂ x₀ y₀ X Y := by
  have hs := sr_pos hD
  have h' : 0 < (x₁ - x₀) * (y₂ - y₀) - (x₂ - x₀) * (y₁ - y₀) := h
  obtain ⟨c1, c2⟩ := ef_cyc x₀ y₀ x₁ y₁ x₂ y₂
  have key : ∀ px py qx qy : ℝ,
      (∀ k, 0 ≤ lineFun px (py * sr Dn) qx (qy * sr Dn) ((rtri Dn hD x₀ y₀ x₁ y₁ x₂ y₂ h).pts k)) →
      0 ≤ ef px py qx qy X Y := by
    intro px py qx qy hk
    have := Erdos634.ThickBlockingLemmas.ge_of_forall_pts_ge _ hk _ hm
    rw [lineFun_rp] at this
    exact (mul_nonneg_iff_of_pos_left hs).mp this
  refine ⟨key _ _ _ _ ?_, key _ _ _ _ ?_, key _ _ _ _ ?_⟩ <;> intro k <;> fin_cases k <;>
    simp only [rtri, mkTri_pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    (try rw [show mkPt x₀ (y₀ * sr Dn) = rp Dn x₀ y₀ from rfl]) <;>
    (try rw [show mkPt x₁ (y₁ * sr Dn) = rp Dn x₁ y₁ from rfl]) <;>
    (try rw [show mkPt x₂ (y₂ * sr Dn) = rp Dn x₂ y₂ from rfl]) <;>
    rw [lineFun_rp] <;> refine mul_nonneg hs.le ?_ <;>
    (unfold ef; linarith [h'])

theorem not_mem_rtri_of_edge0 {Dn : ℝ} (hD : 0 < Dn) {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ}
    (h : 0 < ef x₀ y₀ x₁ y₁ x₂ y₂) {X Y : ℝ} (hn : ef x₀ y₀ x₁ y₁ X Y < 0) :
    rp Dn X Y ∉ (rtri Dn hD x₀ y₀ x₁ y₁ x₂ y₂ h).carrier :=
  fun hm => absurd (rtri_ef_nonneg hD h hm).1 (not_le.mpr hn)

theorem not_mem_rtri_of_edge1 {Dn : ℝ} (hD : 0 < Dn) {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ}
    (h : 0 < ef x₀ y₀ x₁ y₁ x₂ y₂) {X Y : ℝ} (hn : ef x₁ y₁ x₂ y₂ X Y < 0) :
    rp Dn X Y ∉ (rtri Dn hD x₀ y₀ x₁ y₁ x₂ y₂ h).carrier :=
  fun hm => absurd (rtri_ef_nonneg hD h hm).2.1 (not_le.mpr hn)

theorem not_mem_rtri_of_edge2 {Dn : ℝ} (hD : 0 < Dn) {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ}
    (h : 0 < ef x₀ y₀ x₁ y₁ x₂ y₂) {X Y : ℝ} (hn : ef x₂ y₂ x₀ y₀ X Y < 0) :
    rp Dn X Y ∉ (rtri Dn hD x₀ y₀ x₁ y₁ x₂ y₂ h).carrier :=
  fun hm => absurd (rtri_ef_nonneg hD h hm).2.2 (not_le.mpr hn)

theorem mem_interior_rtri {Dn : ℝ} (hD : 0 < Dn) {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ}
    (h : 0 < ef x₀ y₀ x₁ y₁ x₂ y₂) {X Y : ℝ} (h₀ : 0 < ef x₀ y₀ x₁ y₁ X Y)
    (h₁ : 0 < ef x₁ y₁ x₂ y₂ X Y) (h₂ : 0 < ef x₂ y₂ x₀ y₀ X Y) :
    rp Dn X Y ∈ interior (rtri Dn hD x₀ y₀ x₁ y₁ x₂ y₂ h).carrier := by
  set T := rtri Dn hD x₀ y₀ x₁ y₁ x₂ y₂ h with hT
  set E := ef x₀ y₀ x₁ y₁ x₂ y₂ with hE
  set a := ef x₂ y₂ x₀ y₀ X Y / E with ha
  set b := ef x₀ y₀ x₁ y₁ X Y / E with hb
  have hE0 : E ≠ 0 := h.ne'
  have hpt : rp Dn X Y = T.pts 0 + a • (T.pts 1 - T.pts 0) + b • (T.pts 2 - T.pts 0) := by
    obtain ⟨p0, p1, p2⟩ := rtri_pts Dn hD x₀ y₀ x₁ y₁ x₂ y₂ h
    rw [← hT] at p0 p1 p2
    rw [p0, p1, p2]
    refine plane_ext ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, rp_zero, ha, hb, hE]
      field_simp
      unfold ef; ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, rp_one, ha, hb, hE]
      field_simp
      unfold ef; ring
  rw [hpt, (edge_combo_mem_iff T a b).2]
  refine ⟨div_pos h₂ h, div_pos h₀ h, ?_⟩
  rw [ha, hb, ← add_div, div_lt_one h, hE, ← ef_split x₀ y₀ x₁ y₁ x₂ y₂ X Y]
  linarith

theorem rtri_rot_carrier {Dn : ℝ} (hD : 0 < Dn) {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ}
    (h : 0 < ef x₀ y₀ x₁ y₁ x₂ y₂) (h' : 0 < ef x₁ y₁ x₂ y₂ x₀ y₀) :
    (rtri Dn hD x₁ y₁ x₂ y₂ x₀ y₀ h').carrier = (rtri Dn hD x₀ y₀ x₁ y₁ x₂ y₂ h).carrier := by
  show convexHull ℝ (Set.range _) = convexHull ℝ (Set.range _)
  congr 1
  ext p
  simp only [Set.mem_range, rtri, mkTri_pts]
  constructor
  · rintro ⟨k, rfl⟩
    fin_cases k
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩
  · rintro ⟨k, rfl⟩
    fin_cases k
    · exact ⟨2, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

theorem fin3_exhaust : ∀ k₀ k₁ k₂ k : Fin 3, k₀ ≠ k₁ → k₀ ≠ k₂ → k₁ ≠ k₂ →
    k = k₀ ∨ k = k₁ ∨ k = k₂ := by decide

theorem fin3_third : ∀ k₀ k₁ : Fin 3, k₀ ≠ k₁ → ∃ k₂, k₂ ≠ k₀ ∧ k₂ ≠ k₁ := by decide

theorem carrier_eq_rtri_of_pts {Dn : ℝ} (hD : 0 < Dn) (T : Tri) {k₀ k₁ k₂ : Fin 3}
    (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂) {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ}
    (h0 : T.pts k₀ = rp Dn x₀ y₀) (h1 : T.pts k₁ = rp Dn x₁ y₁) (h2 : T.pts k₂ = rp Dn x₂ y₂)
    (h : 0 < ef x₀ y₀ x₁ y₁ x₂ y₂) :
    T.carrier = (rtri Dn hD x₀ y₀ x₁ y₁ x₂ y₂ h).carrier := by
  show convexHull ℝ (Set.range _) = convexHull ℝ (Set.range _)
  congr 1
  ext p
  simp only [Set.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    rcases fin3_exhaust k₀ k₁ k₂ k h01 h02 h12 with rfl | rfl | rfl
    · exact ⟨0, by rw [h0]; rfl⟩
    · exact ⟨1, by rw [h1]; rfl⟩
    · exact ⟨2, by rw [h2]; rfl⟩
  · rintro ⟨k, rfl⟩
    fin_cases k
    · exact ⟨k₀, h0⟩
    · exact ⟨k₁, h1⟩
    · exact ⟨k₂, h2⟩

theorem mem_unfilled_iff {N : ℕ} (D : Dissection N) (l : List (Fin N)) (p : Plane) :
    p ∈ unfilled D l.toFinset ↔ p ∈ D.target.carrier ∧ ∀ i ∈ l, p ∉ (D.tile i).carrier := by
  rw [unfilled, Set.mem_diff, Set.mem_iUnion₂]
  simp only [List.mem_toFinset, not_exists]

def halfR (Dn α β γ : ℝ) : Set Plane := {p | 0 ≤ α * p 0 + β * (p 1 / sr Dn) + γ}

theorem isClosed_halfR (Dn α β γ : ℝ) : IsClosed (halfR Dn α β γ) := by
  have h0 : Continuous fun q : Plane => q 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous
  have h1 : Continuous fun q : Plane => q 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous
  exact isClosed_le continuous_const
    (((continuous_const.mul h0).add (continuous_const.mul (h1.div_const _))).add continuous_const)

theorem mem_halfR_rp {Dn : ℝ} (hD : 0 < Dn) (α β γ X Y : ℝ) :
    rp Dn X Y ∈ halfR Dn α β γ ↔ 0 ≤ α * X + β * Y + γ := by
  simp only [halfR, Set.mem_setOf_eq, rp_zero, rp_one]
  rw [mul_div_assoc, div_self (sr_pos hD).ne', mul_one]

theorem lexLE_rp {Dn : ℝ} (hD : 0 < Dn) {xv yv X Y : ℝ} (hY : yv ≤ Y) (hX : yv = Y → xv ≤ X) :
    LexLE (rp Dn xv yv) (rp Dn X Y) := by
  simp only [LexLE, rp_zero, rp_one]
  rcases lt_or_eq_of_le hY with h | h
  · exact Or.inl (mul_lt_mul_of_pos_right h (sr_pos hD))
  · exact Or.inr ⟨by rw [h], hX h⟩

theorem hlex_of {N : ℕ} (D : Dissection N) (S : Finset (Fin N)) (v : Plane) (C : Set Plane)
    (hC : IsClosed C) (hsub : ∀ p ∈ D.target.carrier, (∀ i ∈ S, p ∉ (D.tile i).carrier) → p ∈ C)
    (hlexC : ∀ p ∈ C, LexLE v p) : ∀ p ∈ closure (unfilled D S), LexLE v p := by
  intro p hp
  refine hlexC p (closure_minimal ?_ hC hp)
  intro q hq
  obtain ⟨hqt, hqn⟩ := hq
  refine hsub q hqt fun i hi hqi => hqn ?_
  exact Set.mem_iUnion₂.mpr ⟨i, hi, hqi⟩

theorem pt_ccw_rp (Dn : ℝ) (hD : 0 < Dn) (xv yv a b t : ℝ) :
    rp Dn xv yv + t • (rp Dn a b + (t * sr Dn) • perp (rp Dn a b))
      = rp Dn (xv + a * t - Dn * b * t ^ 2) (yv + b * t + a * t ^ 2) := by
  refine plane_ext ?_ ?_
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perp_zero, rp_zero, rp_one]
    linear_combination (-(t ^ 2 * b)) * sr_sq hD
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perp_one, rp_zero, rp_one]
    ring

theorem hfree_of {Dn B : ℝ} (hD : 0 < Dn) (hB : 1 ≤ B) (hsB : sr Dn < B) {τ : ℝ} (hτ : 0 < τ)
    (v d : Plane) (U : Set Plane)
    (key : ∀ t : ℝ, 0 < t → t ≤ τ → v + t • (d + (t * sr Dn) • perp d) ∈ U) :
    ∀ ε : ℝ, 0 < ε → ∃ t s : ℝ, 0 < t ∧ t < ε ∧ 0 < s ∧ s < ε ∧ v + t • (d + s • perp d) ∈ U := by
  intro ε hε
  have hs := sr_pos hD
  set t := min (ε / (2 * B)) τ with ht
  have ht0 : 0 < t := by positivity
  have htτ : t ≤ τ := min_le_right _ _
  have htB : t ≤ ε / (2 * B) := min_le_left _ _
  have htε : t < ε := by
    have : ε / (2 * B) < ε := by
      rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  refine ⟨t, t * sr Dn, ht0, htε, by positivity, ?_, key t ht0 htτ⟩
  have h1 : t * sr Dn < t * B := mul_lt_mul_of_pos_left hsB ht0
  have h2 : t * B ≤ ε / 2 := by
    calc t * B ≤ ε / (2 * B) * B := mul_le_mul_of_nonneg_right htB (by positivity)
      _ = ε / 2 := by field_simp
  linarith

theorem cw_eq {Dn : ℝ} (hD : 0 < Dn) (v d : Plane) (t s : ℝ) :
    v + t • (d - s • perp d) = v + t • (d - (s / sr Dn) • (sr Dn • perp d)) := by
  rw [smul_smul, div_mul_cancel₀ _ (sr_pos hD).ne']

theorem sr_smul_perp_rp {Dn : ℝ} (hD : 0 < Dn) (a b : ℝ) :
    sr Dn • perp (rp Dn a b) = rp Dn (-(Dn * b)) a := by
  refine plane_ext ?_ ?_
  · simp only [PiLp.smul_apply, smul_eq_mul, perp_zero, rp_zero, rp_one]
    linear_combination (-b) * sr_sq hD
  · simp only [PiLp.smul_apply, smul_eq_mul, perp_one, rp_zero, rp_one]
    ring

theorem hblocked_of_wedge {Dn : ℝ} (hD : 0 < Dn) (h1 : 1 < sr Dn) {N : ℕ} (D : Dissection N)
    (S : Finset (Fin N)) {i : Fin N} (hi : i ∈ S) (v d : Plane) (T : Tri)
    (hT : T.carrier ⊆ (D.tile i).carrier) (hT0 : T.pts 0 = v)
    (hw : ∃ δ : ℝ, 0 < δ ∧ ∀ t s : ℝ, 0 < t → t < δ → 0 < s → s < δ →
      T.pts 0 + t • (d - s • (sr Dn • perp d)) ∈ interior T.carrier) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t s : ℝ, 0 < t → t < δ → 0 < s → s < δ →
      v + t • (d - s • perp d) ∉ unfilled D S := by
  obtain ⟨δ, hδ, h⟩ := hw
  refine ⟨δ, hδ, fun t s ht htδ hs hsδ hU => ?_⟩
  have hs' : 0 < s / sr Dn := div_pos hs (by linarith)
  have hsδ' : s / sr Dn < δ := by
    calc s / sr Dn < s := div_lt_self hs h1
      _ < δ := hsδ
  have hmem := h t (s / sr Dn) ht htδ hs' hsδ'
  rw [hT0, ← cw_eq hD] at hmem
  obtain ⟨-, hn⟩ := hU
  apply hn
  exact Set.mem_iUnion₂.mpr ⟨i, hi, hT (interior_subset hmem)⟩

theorem target_y_nonneg {Dn : ℝ} (hD : 0 < Dn) {tx ax ay : ℝ} (htx : 0 < tx)
    (h : 0 < ef 0 0 tx 0 ax ay) {p : Plane} (hp : p ∈ (rtri Dn hD 0 0 tx 0 ax ay h).carrier) :
    0 ≤ p 1 := by
  obtain ⟨X, Y, rfl⟩ := exists_rp hD p
  have := (rtri_ef_nonneg hD h hp).1
  unfold ef at this
  rw [rp_one]
  have hY : 0 ≤ Y := by nlinarith
  exact mul_nonneg hY (sr_pos hD).le

theorem hblocked_base {Dn : ℝ} (hD : 0 < Dn) {N : ℕ} (D : Dissection N) (S : Finset (Fin N))
    (hy : ∀ p ∈ D.target.carrier, 0 ≤ p 1) (xv : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t s : ℝ, 0 < t → t < δ → 0 < s → s < δ →
      rp Dn xv 0 + t • (rp Dn 1 0 - s • perp (rp Dn 1 0)) ∉ unfilled D S := by
  refine ⟨1, one_pos, fun t s ht _ hs _ hU => ?_⟩
  have := hy _ hU.1
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, perp_one, rp_zero,
    rp_one] at this
  nlinarith [mul_pos ht hs]

theorem escape_of {N : ℕ} (D : Dissection N) {T : Tri} (htarget : D.target.carrier = T.carrier)
    (j : Fin N) (k : Fin 3) {w : Plane} (hpt : (D.tile j).pts k = w) (hout : w ∉ T.carrier) :
    False := by
  apply hout
  rw [← htarget, ← hpt]
  exact Erdos634.BaseSelection.tile_subset_target D j (subset_convexHull ℝ _ (Set.mem_range_self k))

theorem overlap_of {N : ℕ} (D : Dissection N) {i j : Fin N} (hij : i ≠ j) {Ti Tj : Tri}
    (hi : (D.tile i).carrier = Ti.carrier) (hj : (D.tile j).carrier = Tj.carrier) {w : Plane}
    (hwi : w ∈ interior Ti.carrier) (hwj : w ∈ interior Tj.carrier) : False := by
  have hdis : Disjoint (interior (D.tile i).carrier) (interior (D.tile j).carrier) :=
    D.interiors_disjoint hij
  rw [hi, hj] at hdis
  exact Set.disjoint_left.mp hdis hwi hwj

def HasBaseEdge {N : ℕ} (D : Dissection N) (i : Fin N) (x₀ x₁ : ℝ) : Prop :=
  ∃ k₀ k₁ : Fin 3, k₀ ≠ k₁ ∧ (D.tile i).pts k₀ = mkPt x₀ 0 ∧ (D.tile i).pts k₁ = mkPt x₁ 0

theorem tri_det_eq (T : Tri) : T.det = (T.pts 1 - T.pts 0) 0 * (T.pts 2 - T.pts 0) 1
    - (T.pts 1 - T.pts 0) 1 * (T.pts 2 - T.pts 0) 0 := rfl

theorem third_above (T : Tri) (hy : ∀ p ∈ T.carrier, 0 ≤ p 1) {k₀ k₁ : Fin 3} (hk : k₀ ≠ k₁)
    {x₀ x₁ : ℝ} (h0 : T.pts k₀ = mkPt x₀ 0) (h1 : T.pts k₁ = mkPt x₁ 0) :
    ∃ k₂, k₂ ≠ k₀ ∧ k₂ ≠ k₁ ∧ 0 < (T.pts k₂) 1 := by
  obtain ⟨k₂, h20, h21⟩ := fin3_third k₀ k₁ hk
  refine ⟨k₂, h20, h21, ?_⟩
  have hnn := hy _ (subset_convexHull ℝ _ (Set.mem_range_self k₂))
  rcases lt_or_eq_of_le hnn with h | h
  · exact h
  · exfalso
    have hall : ∀ k, (T.pts k) 1 = 0 := by
      intro k
      rcases fin3_exhaust k₀ k₁ k₂ k hk (Ne.symm h20) (Ne.symm h21) with rfl | rfl | rfl
      · rw [h0]; simp
      · rw [h1]; simp
      · exact h.symm
    apply T.det_ne_zero
    rw [tri_det_eq]
    simp only [PiLp.sub_apply, hall]
    ring

theorem fin3_succ : ∀ k₀ k₁ : Fin 3, k₀ ≠ k₁ → k₁ = 1 + k₀ ∨ k₁ = 2 + k₀ := by decide

theorem base_wedge (T : Tri) {k₀ k₁ k₂ : Fin 3} (h01 : k₀ ≠ k₁) (h02 : k₀ ≠ k₂) (h12 : k₁ ≠ k₂)
    {x₀ x₁ : ℝ} (h0 : T.pts k₀ = mkPt x₀ 0) (h1 : T.pts k₁ = mkPt x₁ 0) (hq : 0 < (T.pts k₂) 1)
    (hx : x₀ < x₁) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t s : ℝ, 0 < t → t < δ → 0 < s → s < δ →
      mkPt (x₀ + t) (t * s) ∈ interior T.carrier := by
  set T' := T.relabel (Equiv.addRight k₀) with hT'
  have hTc : T'.carrier = T.carrier := relabel_carrier _ _
  have p0 : T'.pts 0 = mkPt x₀ 0 := by rw [hT', Tri.relabel_pts]; simpa using h0
  have hpt : ∀ t s : ℝ, mkPt (x₀ + t) (t * s) = T'.pts 0 + t • (mkPt 1 0 - s • mkPt 0 (-1)) := by
    intro t s; rw [p0]; refine plane_ext ?_ ?_ <;> simp
  rw [← hTc]
  have hx' : x₁ - x₀ ≠ 0 := sub_ne_zero.mpr hx.ne'
  rcases fin3_succ k₀ k₁ h01 with hk | hk
  · 
    have hk2 : k₂ = 2 + k₀ := by
      rcases fin3_succ k₀ k₂ h02 with h | h
      · exact absurd (h.trans hk.symm) (Ne.symm h12)
      · exact h
    have p1 : T'.pts 1 = mkPt x₁ 0 := by
      rw [hT', Tri.relabel_pts]; simp only [Equiv.coe_addRight]; rw [← hk]; exact h1
    have p2 : 0 < (T'.pts 2) 1 := by
      rw [hT', Tri.relabel_pts]; simp only [Equiv.coe_addRight]; rw [← hk2]; exact hq
    set q := (T'.pts 2) 1 with hqdef
    set p := (T'.pts 2) 0 with hpdef
    have hq0 : q ≠ 0 := p2.ne'
    have hd : mkPt 1 0 = (1 / (x₁ - x₀)) • (T'.pts 1 - T'.pts 0) + (0:ℝ) • (T'.pts 2 - T'.pts 0) := by
      rw [p0, p1]; refine plane_ext ?_ ?_
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mkPt_zero]
        field_simp; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mkPt_one]
        ring
    have hn : mkPt 0 (-1) = ((p - x₀) / (q * (x₁ - x₀))) • (T'.pts 1 - T'.pts 0)
        + (-1 / q) • (T'.pts 2 - T'.pts 0) := by
      rw [p0, p1]; refine plane_ext ?_ ?_
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mkPt_zero, ← hpdef]
        field_simp; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mkPt_one, ← hqdef]
        field_simp; ring
    obtain ⟨δ, hδ, hw⟩ := wedge_interior T' (mkPt 1 0) (mkPt 0 (-1)) _ _ _ _ hd hn
      (Or.inl (by positivity)) (Or.inr ⟨rfl, div_neg_of_neg_of_pos (by norm_num) p2⟩)
    exact ⟨δ, hδ, fun t s ht htδ hs hsδ => by rw [hpt]; exact hw t s ht htδ hs hsδ⟩
  · 
    have hk2 : k₂ = 1 + k₀ := by
      rcases fin3_succ k₀ k₂ h02 with h | h
      · exact h
      · exact absurd (h.trans hk.symm) (Ne.symm h12)
    have p2 : T'.pts 2 = mkPt x₁ 0 := by
      rw [hT', Tri.relabel_pts]; simp only [Equiv.coe_addRight]; rw [← hk]; exact h1
    have p1 : 0 < (T'.pts 1) 1 := by
      rw [hT', Tri.relabel_pts]; simp only [Equiv.coe_addRight]; rw [← hk2]; exact hq
    set q := (T'.pts 1) 1 with hqdef
    set p := (T'.pts 1) 0 with hpdef
    have hq0 : q ≠ 0 := p1.ne'
    have hd : mkPt 1 0 = (0:ℝ) • (T'.pts 1 - T'.pts 0) + (1 / (x₁ - x₀)) • (T'.pts 2 - T'.pts 0) := by
      rw [p0, p2]; refine plane_ext ?_ ?_
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mkPt_zero]
        field_simp; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mkPt_one]
        ring
    have hn : mkPt 0 (-1) = (-1 / q) • (T'.pts 1 - T'.pts 0)
        + ((p - x₀) / (q * (x₁ - x₀))) • (T'.pts 2 - T'.pts 0) := by
      rw [p0, p2]; refine plane_ext ?_ ?_
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mkPt_zero, ← hpdef]
        field_simp; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mkPt_one, ← hqdef]
        field_simp; ring
    obtain ⟨δ, hδ, hw⟩ := wedge_interior T' (mkPt 1 0) (mkPt 0 (-1)) _ _ _ _ hd hn
      (Or.inr ⟨rfl, div_neg_of_neg_of_pos (by norm_num) p1⟩) (Or.inl (by positivity))
    exact ⟨δ, hδ, fun t s ht htδ hs hsδ => by rw [hpt]; exact hw t s ht htδ hs hsδ⟩

theorem pts_injective (T : Tri) : Function.Injective T.pts := T.indep.injective

theorem base_edge_clash {N : ℕ} (D : Dissection N) (hy : ∀ i, ∀ p ∈ (D.tile i).carrier, 0 ≤ p 1)
    {i j : Fin N} {x₀ x₁ x₁' : ℝ} (hi : HasBaseEdge D i x₀ x₁) (hj : HasBaseEdge D j x₀ x₁')
    (h1 : x₀ < x₁) (h1' : x₀ < x₁') (hne : x₁ ≠ x₁') : False := by
  obtain ⟨k₀, k₁, hk, h0, h1e⟩ := hi
  obtain ⟨k₀', k₁', hk', h0', h1e'⟩ := hj
  obtain ⟨k₂, h20, h21, hq⟩ := third_above (D.tile i) (hy i) hk h0 h1e
  obtain ⟨k₂', h20', h21', hq'⟩ := third_above (D.tile j) (hy j) hk' h0' h1e'
  by_cases hij : i = j
  · subst hij
    have e0 : k₀ = k₀' := pts_injective _ (h0.trans h0'.symm)
    have e1 : k₁ ≠ k₁' := by
      intro e; rw [e, h1e'] at h1e
      have := congrArg (fun p : Plane => p 0) h1e
      simp at this; exact hne this.symm
    have hk2 : k₂ = k₁' := by
      rcases fin3_exhaust k₀ k₁ k₂ k₁' hk (Ne.symm h20) (Ne.symm h21) with h | h | h
      · exact absurd (h.trans e0) (Ne.symm hk')
      · exact absurd h (Ne.symm e1)
      · exact h.symm
    rw [hk2, h1e'] at hq
    simp at hq
  · obtain ⟨δ₁, hδ₁, hw₁⟩ := base_wedge (D.tile i) hk h20.symm h21.symm h0 h1e hq h1
    obtain ⟨δ₂, hδ₂, hw₂⟩ := base_wedge (D.tile j) hk' h20'.symm h21'.symm h0' h1e' hq' h1'
    set t := min δ₁ δ₂ / 2 with ht
    have ht0 : 0 < t := by positivity
    have ht1 : t < δ₁ := by
      have := min_le_left δ₁ δ₂; linarith
    have ht2 : t < δ₂ := by
      have := min_le_right δ₁ δ₂; linarith
    have hm₁ := hw₁ t t ht0 ht1 ht0 ht1
    have hm₂ := hw₂ t t ht0 ht2 ht0 ht2
    have hdis : Disjoint (interior (D.tile i).carrier) (interior (D.tile j).carrier) :=
      D.interiors_disjoint hij
    exact Set.disjoint_left.mp hdis hm₁ hm₂

theorem tiles_y_nonneg {N : ℕ} (D : Dissection N) {T : Tri} (htarget : D.target.carrier = T.carrier)
    (hy : ∀ p ∈ T.carrier, 0 ≤ p 1) : ∀ i, ∀ p ∈ (D.tile i).carrier, 0 ≤ p 1 :=
  fun i p hp => hy p (htarget ▸ Erdos634.BaseSelection.tile_subset_target D i hp)

theorem placeThird_rp {Dn : ℝ} (hD : 0 < Dn) (xv yv a b ℓ₁ ℓ₂ ℓ₃ p q : ℝ)
    (hp : (ℓ₁ ^ 2 + ℓ₂ ^ 2 - ℓ₃ ^ 2) / (2 * ℓ₁) = p) (hq : 0 ≤ q)
    (hq2 : ℓ₂ ^ 2 - p ^ 2 = Dn * q ^ 2) :
    placeThird (rp Dn xv yv) (rp Dn a b) ℓ₁ ℓ₂ ℓ₃
      = rp Dn (xv + p * a - Dn * q * b) (yv + p * b + q * a) := by
  rw [placeThird, hp, hq2]
  have hsq : Real.sqrt (Dn * q ^ 2) = q * sr Dn := by
    rw [Real.sqrt_mul hD.le, Real.sqrt_sq hq, mul_comm]; rfl
  rw [hsq]
  refine plane_ext ?_ ?_
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perp_zero, rp_zero, rp_one]
    linear_combination (-(q * b)) * sr_sq hD
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perp_one, rp_zero, rp_one]
    ring

theorem model_sides_rp {Dn : ℝ} (hD : 0 < Dn) {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ}
    (h : 0 < ef x₀ y₀ x₁ y₁ x₂ y₂) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (ea : (x₀ - x₁) ^ 2 + Dn * (y₀ - y₁) ^ 2 = a ^ 2)
    (eb : (x₁ - x₂) ^ 2 + Dn * (y₁ - y₂) ^ 2 = b ^ 2)
    (ec : (x₀ - x₂) ^ 2 + Dn * (y₀ - y₂) ^ 2 = c ^ 2) :
    dist ((rtri Dn hD x₀ y₀ x₁ y₁ x₂ y₂ h).pts 0) ((rtri Dn hD x₀ y₀ x₁ y₁ x₂ y₂ h).pts 1) = a ∧
    dist ((rtri Dn hD x₀ y₀ x₁ y₁ x₂ y₂ h).pts 1) ((rtri Dn hD x₀ y₀ x₁ y₁ x₂ y₂ h).pts 2) = b ∧
    dist ((rtri Dn hD x₀ y₀ x₁ y₁ x₂ y₂ h).pts 0) ((rtri Dn hD x₀ y₀ x₁ y₁ x₂ y₂ h).pts 2) = c := by
  obtain ⟨p0, p1, p2⟩ := rtri_pts Dn hD x₀ y₀ x₁ y₁ x₂ y₂ h
  rw [p0, p1, p2]
  exact ⟨dist_rp hD ha ea, dist_rp hD hb eb, dist_rp hD hc ec⟩

theorem disj_of_sep_edge {Dn : ℝ} (hD : 0 < Dn) (T U : Tri) (px py qx qy : ℝ)
    (hpq : px ≠ qx ∨ py ≠ qy)
    (hT : ∀ k, ∃ X Y, T.pts k = rp Dn X Y ∧ ef px py qx qy X Y ≤ 0)
    (hU : ∀ k, ∃ X Y, U.pts k = rp Dn X Y ∧ 0 ≤ ef px py qx qy X Y) :
    Disjoint (interior T.carrier) (interior U.carrier) := by
  have hs := sr_pos hD
  refine interiors_disjoint_of_separating (lineFun px (py * sr Dn) qx (qy * sr Dn)) ?_ 0 ?_ ?_
  · refine lineFun_linear_ne_zero ?_
    rcases hpq with h | h
    · exact Or.inl h
    · exact Or.inr (fun e => h (mul_right_cancel₀ hs.ne' e))
  · refine le_of_forall_pts_le _ ?_
    intro k
    obtain ⟨X, Y, e, h⟩ := hT k
    rw [e, lineFun_rp]
    exact mul_nonpos_of_nonneg_of_nonpos hs.le h
  · refine Erdos634.ThickBlockingLemmas.ge_of_forall_pts_ge _ ?_
    intro k
    obtain ⟨X, Y, e, h⟩ := hU k
    rw [e, lineFun_rp]
    exact mul_nonneg hs.le h

theorem rtri_subset {Dn : ℝ} (hD : 0 < Dn) {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ} (h : 0 < ef x₀ y₀ x₁ y₁ x₂ y₂)
    (T : Tri) (h0 : rp Dn x₀ y₀ ∈ T.carrier) (h1 : rp Dn x₁ y₁ ∈ T.carrier)
    (h2 : rp Dn x₂ y₂ ∈ T.carrier) : (rtri Dn hD x₀ y₀ x₁ y₁ x₂ y₂ h).carrier ⊆ T.carrier := by
  refine carrier_subset_of_pts_mem ?_
  intro k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

end Erdos634.CertNode
end PackMod_34_02

section PackMod_34_03
namespace Erdos634.NormalPosition

open Erdos634.Geometry Erdos634.DissectionMap Erdos634.Ladder
open Erdos634.CertCoord Erdos634.BaseBetaTargetCoord

theorem tri_eq_of_pts {T U : Tri} (h : T.pts = U.pts) : T = U := by
  cases T; cases U; cases h; rfl

noncomputable def relabelTri (T : Tri) (σ : Equiv.Perm (Fin 3)) : Tri where
  pts := T.pts ∘ σ
  indep := T.indep.comp_embedding σ.toEmbedding

@[simp] theorem relabelTri_pts (T : Tri) (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    (relabelTri T σ).pts k = T.pts (σ k) := rfl

@[simp] theorem relabelTri_carrier (T : Tri) (σ : Equiv.Perm (Fin 3)) :
    (relabelTri T σ).carrier = T.carrier := by
  simp only [Tri.carrier, relabelTri]
  rw [Set.range_comp, σ.surjective.range_eq, Set.image_univ]

noncomputable def relabelTarget {N : ℕ} (D : Dissection N) (σ : Equiv.Perm (Fin 3)) :
    Dissection N where
  target := relabelTri D.target σ
  tile := D.tile
  covers := by rw [D.covers, relabelTri_carrier]
  interiors_disjoint := D.interiors_disjoint

@[simp] theorem relabelTarget_tile {N : ℕ} (D : Dissection N) (σ : Equiv.Perm (Fin 3))
    (i : Fin N) : (relabelTarget D σ).tile i = D.tile i := rfl

@[simp] theorem relabelTarget_target {N : ℕ} (D : Dissection N) (σ : Equiv.Perm (Fin 3)) :
    (relabelTarget D σ).target = relabelTri D.target σ := rfl

theorem mapTri_relabel_eq {T U : Tri} {f : Plane ≃ᵢ Plane} {σ : Equiv.Perm (Fin 3)}
    (hf : ∀ k, f (T.pts k) = U.pts (σ k)) :
    mapTri (isoAff f) (relabelTri T σ.symm) = U := by
  refine tri_eq_of_pts (funext fun k => ?_)
  show f (T.pts (σ.symm k)) = U.pts k
  rw [hf (σ.symm k), Equiv.apply_symm_apply]

noncomputable def normalize {N : ℕ} (D : Dissection N) (f : Plane ≃ᵢ Plane)
    (σ : Equiv.Perm (Fin 3)) : Dissection N :=
  mapDissection (isoAff f) (relabelTarget D σ.symm)

@[simp] theorem normalize_tile {N : ℕ} (D : Dissection N) (f : Plane ≃ᵢ Plane)
    (σ : Equiv.Perm (Fin 3)) (i : Fin N) :
    (normalize D f σ).tile i = mapTri (isoAff f) (D.tile i) := rfl

theorem normalize_target {N : ℕ} (D : Dissection N) {U : Tri} {f : Plane ≃ᵢ Plane}
    {σ : Equiv.Perm (Fin 3)} (hf : ∀ k, f (D.target.pts k) = U.pts (σ k)) :
    (normalize D f σ).target = U :=
  mapTri_relabel_eq hf

@[simp] theorem normalize_tile_pts {N : ℕ} (D : Dissection N) (f : Plane ≃ᵢ Plane)
    (σ : Equiv.Perm (Fin 3)) (i : Fin N) (m : Fin 3) :
    ((normalize D f σ).tile i).pts m = f ((D.tile i).pts m) := rfl

theorem normalize_tile_carrier {N : ℕ} (D : Dissection N) (f : Plane ≃ᵢ Plane)
    (σ : Equiv.Perm (Fin 3)) (i : Fin N) :
    ((normalize D f σ).tile i).carrier = f '' (D.tile i).carrier := by
  rw [normalize_tile, mapTri_carrier]; rfl

noncomputable def normalizeC {N : ℕ} (D : CongruentDissection N) (f : Plane ≃ᵢ Plane)
    (σ : Equiv.Perm (Fin 3)) : CongruentDissection N where
  toDissection := normalize D.toDissection f σ
  model := D.model
  tiles_congruent := fun i =>
    (congruent_mapTri f (D.tile i)).symm.trans (D.tiles_congruent i)

@[simp] theorem normalizeC_model {N : ℕ} (D : CongruentDissection N) (f : Plane ≃ᵢ Plane)
    (σ : Equiv.Perm (Fin 3)) : (normalizeC D f σ).model = D.model := rfl

@[simp] theorem normalizeC_toDissection {N : ℕ} (D : CongruentDissection N) (f : Plane ≃ᵢ Plane)
    (σ : Equiv.Perm (Fin 3)) :
    (normalizeC D f σ).toDissection = normalize D.toDissection f σ := rfl

theorem exists_normal_position {N : ℕ} (D : Dissection N) {U : Tri}
    (h : D.target.Congruent U) :
    ∃ (g : Plane ≃ᵢ Plane) (D' : Dissection N),
      D'.target = U ∧ ∀ i m, (D'.tile i).pts m = g ((D.tile i).pts m) := by
  obtain ⟨f, σ, hf⟩ := h
  exact ⟨f, normalize D f σ, normalize_target D hf, fun _ _ => rfl⟩

theorem exists_normal_position_congruent {N : ℕ} (D : CongruentDissection N) {U : Tri}
    (h : D.target.Congruent U) :
    ∃ (g : Plane ≃ᵢ Plane) (D' : CongruentDissection N),
      D'.target = U ∧ D'.model = D.model ∧
      ∀ i m, (D'.tile i).pts m = g ((D.tile i).pts m) := by
  obtain ⟨f, σ, hf⟩ := h
  exact ⟨f, normalizeC D f σ, normalize_target D.toDissection hf, rfl, fun _ _ => rfl⟩

theorem flank_at_route1uniform_of_congruent {N : ℕ} (D : Dissection N) {e f : ℝ}
    (he : 1 ≤ e) (hef : e < f) (hf2 : 2 ≤ f)
    (g : Plane ≃ᵢ Plane) (σ : Equiv.Perm (Fin 3))
    (hg : ∀ k, g (D.target.pts k) = (baseBetaTarget e f (by linarith) hef).pts (σ k))
    (j : Fin N) (mj : Fin 3)
    (hjseg : openSegment ℝ (mkPt (escapeV e f).1 (escapeV e f).2)
        (mkPt (sideA e f).1 (sideA e f).2)
      ⊆ openSegment ℝ (g ((D.tile j).pts (mj + 1))) (g ((D.tile j).pts (mj + 2))))
    (habovej : ∀ q : Plane, q ∈ (D.tile j).carrier →
      0 ≤ (g q - mkPt (escapeV e f).1 (escapeV e f).2) 1)
    (hjleft : ∀ q : Plane, q ∈ (D.tile j).carrier →
      (g q - mkPt (escapeV e f).1 (escapeV e f).2) 0 ≤ 0)
    (hwall : ∃ ρ : ℝ, 0 < ρ ∧ ∀ k : Fin N,
      (∃ q : Plane, q ∈ (D.tile k).carrier ∧
        0 < (g q - mkPt (escapeV e f).1 (escapeV e f).2) 0 ∧
        0 < (g q - mkPt (escapeV e f).1 (escapeV e f).2) 1 ∧
        dist (g q) (mkPt (escapeV e f).1 (escapeV e f).2) < ρ) →
      ∀ q : Plane, q ∈ (D.tile k).carrier →
        0 ≤ (g q - mkPt (escapeV e f).1 (escapeV e f).2) 1) :
    ∃ (i : Fin N) (m : Fin 3),
      g ((D.tile i).pts m) = mkPt (escapeV e f).1 (escapeV e f).2 ∧
      ((g ((D.tile i).pts (m + 1)) - mkPt (escapeV e f).1 (escapeV e f).2) 1 = 0 ∧
          0 < (g ((D.tile i).pts (m + 1)) - mkPt (escapeV e f).1 (escapeV e f).2) 0 ∨
       (g ((D.tile i).pts (m + 2)) - mkPt (escapeV e f).1 (escapeV e f).2) 1 = 0 ∧
          0 < (g ((D.tile i).pts (m + 2)) - mkPt (escapeV e f).1 (escapeV e f).2) 0) := by
  
  have hcar : ∀ k : Fin N, ((normalize D g σ).tile k).carrier = g '' (D.tile k).carrier :=
    fun k => normalize_tile_carrier D g σ k
  refine Erdos634.RouteOneBoundaryA.flank_at_route1uniform (normalize D g σ) he hef hf2
    (normalize_target D hg) j mj hjseg ?_ ?_ ?_
  · intro q hq
    rw [hcar] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact habovej p hp
  · intro q hq
    rw [hcar] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    exact hjleft p hp
  · obtain ⟨ρ, hρ, hw⟩ := hwall
    refine ⟨ρ, hρ, fun k hex q hq => ?_⟩
    obtain ⟨q₀, hq₀, h1, h2, h3⟩ := hex
    rw [hcar] at hq₀ hq
    obtain ⟨p₀, hp₀, rfl⟩ := hq₀
    obtain ⟨p, hp, rfl⟩ := hq
    exact hw k ⟨p₀, hp₀, h1, h2, h3⟩ p hp

theorem exists_placement_data {N : ℕ} (D : Dissection N) {U : Tri} (h : D.target.Congruent U) :
    ∃ (g : Plane ≃ᵢ Plane) (σ : Equiv.Perm (Fin 3)),
      ∀ k, g (D.target.pts k) = U.pts (σ k) := h

theorem flank_at_route1uniform_recovered {N : ℕ} (D : Dissection N) {e f : ℝ}
    (he : 1 ≤ e) (hef : e < f) (hf2 : 2 ≤ f)
    (htgt : D.target = baseBetaTarget e f (by linarith) hef)
    (j : Fin N) (mj : Fin 3)
    (hjseg : openSegment ℝ (mkPt (escapeV e f).1 (escapeV e f).2)
        (mkPt (sideA e f).1 (sideA e f).2)
      ⊆ openSegment ℝ ((D.tile j).pts (mj + 1)) ((D.tile j).pts (mj + 2)))
    (habovej : ∀ q : Plane, q ∈ (D.tile j).carrier →
      0 ≤ (q - mkPt (escapeV e f).1 (escapeV e f).2) 1)
    (hjleft : ∀ q : Plane, q ∈ (D.tile j).carrier →
      (q - mkPt (escapeV e f).1 (escapeV e f).2) 0 ≤ 0)
    (hwall : ∃ ρ : ℝ, 0 < ρ ∧ ∀ k : Fin N,
      (∃ q : Plane, q ∈ (D.tile k).carrier ∧
        0 < (q - mkPt (escapeV e f).1 (escapeV e f).2) 0 ∧
        0 < (q - mkPt (escapeV e f).1 (escapeV e f).2) 1 ∧
        dist q (mkPt (escapeV e f).1 (escapeV e f).2) < ρ) →
      ∀ q : Plane, q ∈ (D.tile k).carrier →
        0 ≤ (q - mkPt (escapeV e f).1 (escapeV e f).2) 1) :
    ∃ (i : Fin N) (m : Fin 3),
      (D.tile i).pts m = mkPt (escapeV e f).1 (escapeV e f).2 ∧
      ((((D.tile i).pts (m + 1) - mkPt (escapeV e f).1 (escapeV e f).2) 1 = 0 ∧
          0 < ((D.tile i).pts (m + 1) - mkPt (escapeV e f).1 (escapeV e f).2) 0) ∨
       (((D.tile i).pts (m + 2) - mkPt (escapeV e f).1 (escapeV e f).2) 1 = 0 ∧
          0 < ((D.tile i).pts (m + 2) - mkPt (escapeV e f).1 (escapeV e f).2) 0)) :=
  flank_at_route1uniform_of_congruent D he hef hf2 (IsometryEquiv.refl Plane) (Equiv.refl _)
    (fun k => by rw [htgt]; rfl) j mj hjseg habovej hjleft hwall

end Erdos634.NormalPosition
end PackMod_34_03

