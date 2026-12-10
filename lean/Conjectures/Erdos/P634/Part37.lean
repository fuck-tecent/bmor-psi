import Conjectures.Erdos.P634.Part09
import Conjectures.Erdos.P634.Part10
import Conjectures.Erdos.P634.Part12
import Conjectures.Erdos.P634.Part20
import Conjectures.Erdos.P634.Part35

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

section PackMod_37_01
open scoped Classical

namespace Erdos634.Geometry.Row3.RP

open Real Erdos634.Geometry

noncomputable def relabelModel {N : ℕ} (D : CongruentDissection N) (τ : Equiv.Perm (Fin 3)) :
    CongruentDissection N :=
  { toDissection := D.toDissection, model := D.model.relabel τ,
    tiles_congruent := fun i => (D.tiles_congruent i).relabel τ }

theorem angleAt_of_pts {T U : Tri} (τ : Equiv.Perm (Fin 3)) (h : ∀ k, U.pts k = T.pts (τ k))
    (k : Fin 3) : U.angleAt k = T.angleAt (τ k) := by
  have key : ∀ a b c : Fin 3, b ≠ a → c ≠ a → b ≠ c →
      cornerAngle (T.pts b) (T.pts a) (T.pts c) = cornerAngle (T.pts (a + 1)) (T.pts a) (T.pts (a + 2)) := by
    intro a b c hba hca hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hba hca hbc ⊢ <;>
      first | rfl | exact EuclideanGeometry.angle_comm (V := Plane) _ _ _
  unfold Tri.angleAt
  rw [h, h, h]
  exact key _ _ _ (fun e => by have := τ.injective e; revert this; fin_cases k <;> decide)
    (fun e => by have := τ.injective e; revert this; fin_cases k <;> decide)
    (fun e => by have := τ.injective e; revert this; fin_cases k <;> decide)

theorem perm_exists : ∀ p q r s : Fin 3, p ≠ q → r ≠ s →
    ∃ τ : Equiv.Perm (Fin 3), τ r = p ∧ τ s = q := by decide

theorem angle_third {T : Tri} {p q r : Fin 3} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    T.angleAt p + T.angleAt q + T.angleAt r = Real.pi := by
  have := T.angleAt_sum
  fin_cases p <;> fin_cases q <;> fin_cases r <;> simp at hpq hpr hqr ⊢ <;> linarith

theorem row3_RP_even_alpha {N : ℕ} (D : CongruentDissection N) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < Real.pi / 2) (hirr : Irrational (α / Real.pi))
    {p q : Fin 3} (hpq : p ≠ q) (hmp : D.model.angleAt p = α) (hmq : D.model.angleAt q = Real.pi / 2)
    {i j : Fin 3} (hij : i ≠ j) (hi : D.target.angleAt i = α) (hj : D.target.angleAt j = α) :
    Even N := by
  obtain ⟨τ, hτ0, hτ2⟩ := perm_exists p q 0 2 hpq (by decide)
  obtain ⟨σ, hσ0, hσ1⟩ := perm_exists i j 0 1 hij (by decide)
  set D2 := (relabelModel D τ).relabelTarget' σ with hD2
  have hm0 : D2.model.angleAt 0 = α := by
    rw [angleAt_of_pts (T := D.model) τ (fun k => rfl), hτ0, hmp]
  have hm2 : D2.model.angleAt 2 = Real.pi / 2 := by
    rw [angleAt_of_pts (T := D.model) τ (fun k => rfl), hτ2, hmq]
  have ht0 : D2.target.angleAt 0 = α := by
    rw [angleAt_of_pts (T := D.target) σ (fun k => rfl), hσ0, hi]
  have ht1 : D2.target.angleAt 1 = α := by
    rw [angleAt_of_pts (T := D.target) σ (fun k => rfl), hσ1, hj]
  rcases lt_or_gt_of_ne D2.target.det_ne_zero with hneg | hpos
  · set D3 := D2.relabelTarget' (Equiv.swap 0 1) with hD3
    have e0 : D3.target.angleAt 0 = α := by
      rw [angleAt_of_pts (T := D2.target) (Equiv.swap 0 1) (fun k => rfl)]
      simpa using ht1
    have e1 : D3.target.angleAt 1 = α := by
      rw [angleAt_of_pts (T := D2.target) (Equiv.swap 0 1) (fun k => rfl)]
      simpa using ht0
    have hdet : D3.target.det = - D2.target.det := by
      have p0 : D3.target.pts 0 = D2.target.pts 1 := rfl
      have p1 : D3.target.pts 1 = D2.target.pts 0 := rfl
      have p2 : D3.target.pts 2 = D2.target.pts 2 := rfl
      unfold Tri.det; rw [p0, p1, p2]; simp only [PiLp.sub_apply]; ring
    exact row3_RP_even D3 hα0 hα2 hirr hm0 hm2 e0 e1 (by rw [hdet]; linarith)
  · exact row3_RP_even D2 hα0 hα2 hirr hm0 hm2 ht0 ht1 hpos

theorem row3_RP_even_any_label {N : ℕ} (D : CongruentDissection N) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < Real.pi / 2) (hirr : Irrational (α / Real.pi))
    {p q : Fin 3} (hpq : p ≠ q) (hmp : D.model.angleAt p = α) (hmq : D.model.angleAt q = Real.pi / 2)
    {γ : ℝ} (hγ : γ = α ∨ γ = Real.pi / 2 - α)
    {i j : Fin 3} (hij : i ≠ j) (hi : D.target.angleAt i = γ) (hj : D.target.angleAt j = γ) :
    Even N := by
  rcases hγ with hγ | hγ <;> subst hγ
  · exact row3_RP_even_alpha D hα0 hα2 hirr hpq hmp hmq hij hi hj
  · 
    obtain ⟨r, hrp, hrq⟩ : ∃ r : Fin 3, p ≠ r ∧ q ≠ r := by
      fin_cases p <;> fin_cases q <;> simp at hpq ⊢ <;> decide
    have hmr : D.model.angleAt r = Real.pi / 2 - α := by
      have := angle_third (T := D.model) hpq hrp hrq; linarith
    have hirr' : Irrational ((Real.pi / 2 - α) / Real.pi) := by
      have h : (Real.pi / 2 - α) / Real.pi = ((1 / 2 : ℚ) : ℝ) - α / Real.pi := by
        field_simp; push_cast; ring
      rw [h]; exact irrational_ratCast_sub_iff.mpr hirr
    have hβ0 : 0 < Real.pi / 2 - α := by linarith
    have hβ2 : Real.pi / 2 - α < Real.pi / 2 := by linarith
    exact row3_RP_even_alpha D hβ0 hβ2 hirr' (Ne.symm hrq) hmr hmq hij hi hj

theorem oppLen_of_pts {T U : Tri} (τ : Equiv.Perm (Fin 3)) (h : ∀ k, U.pts k = T.pts (τ k))
    (k : Fin 3) : U.oppLen k = T.oppLen (τ k) := by
  have key : ∀ a b c : Fin 3, b ≠ a → c ≠ a → b ≠ c →
      dist (T.pts b) (T.pts c) = dist (T.pts (a + 1)) (T.pts (a + 2)) := by
    intro a b c hba hca hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hba hca hbc ⊢ <;>
      first | rfl | exact dist_comm _ _
  unfold Tri.oppLen
  rw [h, h]
  exact key (τ k) _ _ (fun e => by have := τ.injective e; revert this; fin_cases k <;> decide)
    (fun e => by have := τ.injective e; revert this; fin_cases k <;> decide)
    (fun e => by have := τ.injective e; revert this; fin_cases k <;> decide)

theorem area_normal {N : ℕ} (D : CongruentDissection N) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < Real.pi / 2) (hm0 : D.model.angleAt 0 = α) (hm2 : D.model.angleAt 2 = Real.pi / 2)
    (ht0 : D.target.angleAt 0 = α) (ht1 : D.target.angleAt 1 = α) :
    (N : ℝ) = 2 * (D.target.oppLen 1 / D.model.oppLen 2) ^ 2 := by
  set c := D.model.oppLen 2 with hc
  have hc0 : 0 < c := oppLen_pos _ _
  obtain ⟨hmb, _⟩ := right_sides D.model hm2
  rw [hm0] at hmb
  obtain ⟨_, te2⟩ := iso_sides D.target hα0 hα2 ht0 ht1
  set L := D.target.oppLen 1 with hL
  set lam := L / c with hlam
  have hLc : L = lam * c := by rw [hlam]; field_simp
  have h := abs_det_target D
  rw [abs_det_eq, abs_det_eq, ht0, hm0, te2, hmb, ← hL, ← hc] at h
  have hs : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith [Real.pi_pos])
  have hco : 0 < Real.cos α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hα2⟩
  have hk : (2 * lam ^ 2 - N) * (c ^ 2 * Real.cos α * Real.sin α) = 0 := by
    rw [hLc] at h; linear_combination h
  have := (mul_eq_zero.mp hk).resolve_right (by positivity)
  linarith

theorem row3_RP_area_alpha {N : ℕ} (D : CongruentDissection N) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < Real.pi / 2)
    {p q : Fin 3} (hpq : p ≠ q) (hmp : D.model.angleAt p = α) (hmq : D.model.angleAt q = Real.pi / 2)
    {i j : Fin 3} (hij : i ≠ j) (hi : D.target.angleAt i = α) (hj : D.target.angleAt j = α) :
    (N : ℝ) = 2 * (D.target.oppLen j / D.model.oppLen q) ^ 2 := by
  obtain ⟨τ, hτ0, hτ2⟩ := perm_exists p q 0 2 hpq (by decide)
  obtain ⟨σ, hσ0, hσ1⟩ := perm_exists i j 0 1 hij (by decide)
  set D2 := (relabelModel D τ).relabelTarget' σ with hD2
  have hm0 : D2.model.angleAt 0 = α := by
    rw [angleAt_of_pts (T := D.model) τ (fun k => rfl), hτ0, hmp]
  have hm2 : D2.model.angleAt 2 = Real.pi / 2 := by
    rw [angleAt_of_pts (T := D.model) τ (fun k => rfl), hτ2, hmq]
  have ht0 : D2.target.angleAt 0 = α := by
    rw [angleAt_of_pts (T := D.target) σ (fun k => rfl), hσ0, hi]
  have ht1 : D2.target.angleAt 1 = α := by
    rw [angleAt_of_pts (T := D.target) σ (fun k => rfl), hσ1, hj]
  have h := area_normal D2 hα0 hα2 hm0 hm2 ht0 ht1
  have e1 : D2.target.oppLen 1 = D.target.oppLen j := by
    rw [oppLen_of_pts (T := D.target) (U := D2.target) σ (fun k => rfl), hσ1]
  have e2 : D2.model.oppLen 2 = D.model.oppLen q := by
    rw [oppLen_of_pts (T := D.model) (U := D2.model) τ (fun k => rfl), hτ2]
  rwa [e1, e2] at h

theorem row3_RP_area_any_label {N : ℕ} (D : CongruentDissection N) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < Real.pi / 2)
    {p q : Fin 3} (hpq : p ≠ q) (hmp : D.model.angleAt p = α) (hmq : D.model.angleAt q = Real.pi / 2)
    {γ : ℝ} (hγ : γ = α ∨ γ = Real.pi / 2 - α)
    {i j : Fin 3} (hij : i ≠ j) (hi : D.target.angleAt i = γ) (hj : D.target.angleAt j = γ) :
    (N : ℝ) = 2 * (D.target.oppLen j / D.model.oppLen q) ^ 2 := by
  rcases hγ with hγ | hγ <;> subst hγ
  · exact row3_RP_area_alpha D hα0 hα2 hpq hmp hmq hij hi hj
  · obtain ⟨r, hrp, hrq⟩ : ∃ r : Fin 3, p ≠ r ∧ q ≠ r := by
      fin_cases p <;> fin_cases q <;> simp at hpq ⊢ <;> decide
    have hmr : D.model.angleAt r = Real.pi / 2 - α := by
      have := angle_third (T := D.model) hpq hrp hrq; linarith
    exact row3_RP_area_alpha D (by linarith) (by linarith) (Ne.symm hrq) hmr hmq hij hi hj

end Erdos634.Geometry.Row3.RP
end PackMod_37_01

section PackMod_37_02
open scoped Classical
open Erdos634.Geometry Erdos634.Draft.CutGen

namespace Erdos634.Draft.RWGlue

theorem transport_cd {N : ℕ} (D : CongruentDissection N) (U : Tri) (h : D.target.Congruent U) :
    ∃ D' : CongruentDissection N, D'.target.carrier = U.carrier ∧ D'.model = D.model := by
  obtain ⟨f, σ, hf⟩ := h
  refine ⟨{ Erdos634.DissectionMap.mapDissection (Erdos634.Ladder.isoAff f) D.toDissection with
    model := D.model
    tiles_congruent := fun i => ?_ }, ?_, rfl⟩
  · show Tri.Congruent (Erdos634.DissectionMap.mapTri (Erdos634.Ladder.isoAff f) (D.tile i)) D.model
    exact (Erdos634.Ladder.congruent_mapTri f (D.tile i)).symm.trans (D.tiles_congruent i)
  · show (Erdos634.DissectionMap.mapTri (Erdos634.Ladder.isoAff f) D.target).carrier = U.carrier
    rw [Erdos634.DissectionMap.mapTri_carrier, Erdos634.Ladder.isoAff_coe]
    exact Erdos634.CongruentArea.image_carrier_of_congruent hf

noncomputable def remodel {N : ℕ} (D : CongruentDissection N) (M : Tri) (h : D.model.Congruent M) :
    CongruentDissection N :=
  { D with model := M, tiles_congruent := fun i => (D.tiles_congruent i).trans h }

theorem glue_two {N₁ N₂ : ℕ} (T T1 T2 : Tri) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (h1 : T1.pts 0 = T.pts 0) (h2 : T1.pts 1 = T.pts 1)
    (h3 : T1.pts 2 = AffineMap.lineMap (T.pts 1) (T.pts 2) t)
    (g1 : T2.pts 0 = T.pts 0) (g2 : T2.pts 1 = AffineMap.lineMap (T.pts 1) (T.pts 2) t)
    (g3 : T2.pts 2 = T.pts 2)
    (D1 : CongruentDissection N₁) (D2 : CongruentDissection N₂)
    (hm : D2.model.Congruent D1.model)
    (hD1 : D1.target.Congruent T1) (hD2 : D2.target.Congruent T2) :
    ∃ D : CongruentDissection (N₁ + N₂), D.target = T ∧ D.model = D1.model := by
  obtain ⟨D1', hc1, hm1⟩ := transport_cd D1 T1 hD1
  obtain ⟨D2', hc2, hm2⟩ := transport_cd D2 T2 hD2
  have hm2' : D2'.model.Congruent D1'.model := by rw [hm1, hm2]; exact hm
  set D2'' := remodel D2' D1'.model hm2' with hD2''
  have hcut := cut_carrier T T1 T2 t ht0 ht1 h1 h2 h3 g1 g2 g3
  have hc2'' : D2''.target.carrier = T2.carrier := hc2
  have hcov : D1'.target.carrier ∪ D2''.target.carrier = T.carrier := by
    rw [hc1, hc2'']; exact hcut.1
  have hdisj : Disjoint (interior D1'.target.carrier) (interior D2''.target.carrier) := by
    rw [hc1, hc2'']; exact hcut.2
  refine ⟨unionCongruentDissection T D1' D2'' rfl hcov hdisj, rfl, ?_⟩
  show D1'.model = D1.model
  exact hm1

end Erdos634.Draft.RWGlue
end PackMod_37_02

