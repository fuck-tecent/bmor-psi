import Conjectures.Erdos.P634.Part08
import Conjectures.Erdos.P634.Part12
import Conjectures.Erdos.P634.Part32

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

section PackMod_33_01
namespace Erdos634.ThickBlockingLemmas

open Erdos634.Geometry Erdos634.CertCoord Erdos634.CertGeom Erdos634.BaseBetaTargetCoord

noncomputable def rr : ℝ := Real.sqrt 32

theorem rr_pos : 0 < rr := Real.sqrt_pos.mpr (by norm_num)

theorem rr_sq : rr ^ 2 = 32 := Real.sq_sqrt (by norm_num)

theorem det_target63 : det3 (0:ℝ) (0:ℝ) (46:ℝ) (0:ℝ) (23:ℝ) (5/2*rr) ≠ 0 := by
  have h : det3 (0:ℝ) (0:ℝ) (46:ℝ) (0:ℝ) (23:ℝ) (5/2*rr) = 115*rr := by unfold det3; ring
  rw [h]; exact ne_of_gt (by nlinarith [rr_pos])

noncomputable def target63 : Tri := mkTri 0 0 46 0 23 (5/2*rr) det_target63

theorem baseLen_63 : baseLen 2 3 = (46:ℝ) := by unfold baseLen Nq; norm_num

theorem height_63 : height 2 3 = 5/2*rr := by
  unfold height Dr rr
  norm_num
  ring

theorem target63_carrier_eq :
    target63.carrier = (baseBetaTarget 2 3 (by norm_num) (by norm_num)).carrier := by
  have hpts : target63.pts = (baseBetaTarget 2 3 (by norm_num) (by norm_num)).pts := by
    simp only [target63, baseBetaTarget, mkTri_pts]
    rw [baseLen_63, height_63]
    norm_num
  unfold Tri.carrier
  rw [hpts]

theorem ge_of_forall_pts_ge {t : Tri} (f : Plane →ᵃ[ℝ] ℝ) {c : ℝ} (h : ∀ k, c ≤ f (t.pts k)) :
    ∀ x ∈ t.carrier, c ≤ f x := by
  have hconv : Convex ℝ (f ⁻¹' Set.Ici c) := (convex_Ici c).affine_preimage f
  have hsub : t.carrier ⊆ f ⁻¹' Set.Ici c :=
    convexHull_min (Set.range_subset_iff.mpr h) hconv
  exact fun x hx => hsub hx

theorem not_mem_target63_of_left {x y : ℝ} (h : 0 < 23*y - 5/2*rr*x) :
    mkPt x y ∉ target63.carrier := by
  intro hm
  have hb : ∀ z ∈ target63.carrier, lineFun 0 0 23 (5/2*rr) z ≤ 0 := by
    refine le_of_forall_pts_le _ ?_
    intro k
    fin_cases k <;>
      simp [target63, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
      nlinarith [rr_pos]
  have := hb _ hm
  simp only [lineFun_apply, mkPt_zero, mkPt_one] at this
  nlinarith

theorem not_mem_target63_of_below {x y : ℝ} (h : y < 0) : mkPt x y ∉ target63.carrier := by
  intro hm
  have hb : ∀ z ∈ target63.carrier, lineFun 46 0 0 0 z ≤ 0 := by
    refine le_of_forall_pts_le _ ?_
    intro k
    fin_cases k <;>
      simp [target63, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
      nlinarith [rr_pos]
  have := hb _ hm
  simp only [lineFun_apply, mkPt_zero, mkPt_one] at this
  nlinarith

theorem mem_target63 {x y : ℝ} (hb : 0 ≤ y) (hl : 0 ≤ 5/2*rr*x - 23*y)
    (hr : 0 ≤ 5/2*rr*(46 - x) - 23*y) : mkPt x y ∈ target63.carrier := by
  refine mem_carrier_of_dets (x₀ := 0) (y₀ := 0) (x₁ := 46) (y₁ := 0) (x₂ := 23) (y₂ := 5/2*rr)
    ?_ ?_ ?_ ?_
  · have h : det3 (0:ℝ) (0:ℝ) (46:ℝ) (0:ℝ) (23:ℝ) (5/2*rr) = 115*rr := by unfold det3; ring
    rw [h]; nlinarith [rr_pos]
  · unfold det3; nlinarith [hr]
  · unfold det3; nlinarith [hl]
  · unfold det3; nlinarith [hb]

theorem det_b1alpha59 : det3 (6 : ℝ) (0:ℝ) (89/9 : ℝ) ((5/9 : ℝ)*rr) (71/9 : ℝ) ((14/9 : ℝ)*rr) ≠ 0 := by
  have h : det3 (6 : ℝ) (0:ℝ) (89/9 : ℝ) ((5/9 : ℝ)*rr) (71/9 : ℝ) ((14/9 : ℝ)*rr) = (5 : ℝ)*rr := by unfold det3; ring
  rw [h]; exact ne_of_gt (by nlinarith [rr_pos])

noncomputable def b1alpha59 : Tri := mkTri (6 : ℝ) (0:ℝ) (89/9 : ℝ) ((5/9 : ℝ)*rr) (71/9 : ℝ) ((14/9 : ℝ)*rr) det_b1alpha59

theorem sides_b1alpha59 :
    dist (b1alpha59.pts 0) (b1alpha59.pts 1) ^ 2 = (25 : ℝ) ∧
    dist (b1alpha59.pts 1) (b1alpha59.pts 2) ^ 2 = (36 : ℝ) ∧
    dist (b1alpha59.pts 2) (b1alpha59.pts 0) ^ 2 = (81 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt (6 : ℝ) (0:ℝ)) (mkPt (89/9 : ℝ) ((5/9 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((25/81 : ℝ)) * rr_sq
  · show dist (mkPt (89/9 : ℝ) ((5/9 : ℝ)*rr)) (mkPt (71/9 : ℝ) ((14/9 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((1 : ℝ)) * rr_sq
  · show dist (mkPt (71/9 : ℝ) ((14/9 : ℝ)*rr)) (mkPt (6 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((196/81 : ℝ)) * rr_sq

theorem escape_b1alpha59 : ¬ (b1alpha59.carrier ⊆ target63.carrier) := by
  intro h
  have hv : (b1alpha59.pts 2) ∈ target63.carrier := h (subset_convexHull ℝ _ (Set.mem_range_self 2))
  have he : b1alpha59.pts 2 = mkPt (71/9 : ℝ) ((14/9 : ℝ)*rr) := rfl
  rw [he] at hv
  exact not_mem_target63_of_left (by nlinarith [rr_pos]) hv

theorem det_b1alpha95 : det3 (6 : ℝ) (0:ℝ) (13 : ℝ) ((1 : ℝ)*rr) (571/81 : ℝ) ((70/81 : ℝ)*rr) ≠ 0 := by
  have h : det3 (6 : ℝ) (0:ℝ) (13 : ℝ) ((1 : ℝ)*rr) (571/81 : ℝ) ((70/81 : ℝ)*rr) = (5 : ℝ)*rr := by unfold det3; ring
  rw [h]; exact ne_of_gt (by nlinarith [rr_pos])

noncomputable def b1alpha95 : Tri := mkTri (6 : ℝ) (0:ℝ) (13 : ℝ) ((1 : ℝ)*rr) (571/81 : ℝ) ((70/81 : ℝ)*rr) det_b1alpha95

theorem sides_b1alpha95 :
    dist (b1alpha95.pts 0) (b1alpha95.pts 1) ^ 2 = (81 : ℝ) ∧
    dist (b1alpha95.pts 1) (b1alpha95.pts 2) ^ 2 = (36 : ℝ) ∧
    dist (b1alpha95.pts 2) (b1alpha95.pts 0) ^ 2 = (25 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt (6 : ℝ) (0:ℝ)) (mkPt (13 : ℝ) ((1 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((1 : ℝ)) * rr_sq
  · show dist (mkPt (13 : ℝ) ((1 : ℝ)*rr)) (mkPt (571/81 : ℝ) ((70/81 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((121/6561 : ℝ)) * rr_sq
  · show dist (mkPt (571/81 : ℝ) ((70/81 : ℝ)*rr)) (mkPt (6 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((4900/6561 : ℝ)) * rr_sq

theorem escape_b1alpha95 : ¬ (b1alpha95.carrier ⊆ target63.carrier) := by
  intro h
  have hv : (b1alpha95.pts 2) ∈ target63.carrier := h (subset_convexHull ℝ _ (Set.mem_range_self 2))
  have he : b1alpha95.pts 2 = mkPt (571/81 : ℝ) ((70/81 : ℝ)*rr) := rfl
  rw [he] at hv
  exact not_mem_target63_of_left (by nlinarith [rr_pos]) hv

theorem det_b1beta69 : det3 (6 : ℝ) (0:ℝ) (32/3 : ℝ) ((2/3 : ℝ)*rr) (9 : ℝ) ((3/2 : ℝ)*rr) ≠ 0 := by
  have h : det3 (6 : ℝ) (0:ℝ) (32/3 : ℝ) ((2/3 : ℝ)*rr) (9 : ℝ) ((3/2 : ℝ)*rr) = (5 : ℝ)*rr := by unfold det3; ring
  rw [h]; exact ne_of_gt (by nlinarith [rr_pos])

noncomputable def b1beta69 : Tri := mkTri (6 : ℝ) (0:ℝ) (32/3 : ℝ) ((2/3 : ℝ)*rr) (9 : ℝ) ((3/2 : ℝ)*rr) det_b1beta69

theorem sides_b1beta69 :
    dist (b1beta69.pts 0) (b1beta69.pts 1) ^ 2 = (36 : ℝ) ∧
    dist (b1beta69.pts 1) (b1beta69.pts 2) ^ 2 = (25 : ℝ) ∧
    dist (b1beta69.pts 2) (b1beta69.pts 0) ^ 2 = (81 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt (6 : ℝ) (0:ℝ)) (mkPt (32/3 : ℝ) ((2/3 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((4/9 : ℝ)) * rr_sq
  · show dist (mkPt (32/3 : ℝ) ((2/3 : ℝ)*rr)) (mkPt (9 : ℝ) ((3/2 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((25/36 : ℝ)) * rr_sq
  · show dist (mkPt (9 : ℝ) ((3/2 : ℝ)*rr)) (mkPt (6 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((9/4 : ℝ)) * rr_sq

theorem escape_b1beta69 : ¬ (b1beta69.carrier ⊆ target63.carrier) := by
  intro h
  have hv : (b1beta69.pts 2) ∈ target63.carrier := h (subset_convexHull ℝ _ (Set.mem_range_self 2))
  have he : b1beta69.pts 2 = mkPt (9 : ℝ) ((3/2 : ℝ)*rr) := rfl
  rw [he] at hv
  exact not_mem_target63_of_left (by nlinarith [rr_pos]) hv

theorem det_b1beta96 : det3 (6 : ℝ) (0:ℝ) (13 : ℝ) ((1 : ℝ)*rr) (8 : ℝ) ((1 : ℝ)*rr) ≠ 0 := by
  have h : det3 (6 : ℝ) (0:ℝ) (13 : ℝ) ((1 : ℝ)*rr) (8 : ℝ) ((1 : ℝ)*rr) = (5 : ℝ)*rr := by unfold det3; ring
  rw [h]; exact ne_of_gt (by nlinarith [rr_pos])

noncomputable def b1beta96 : Tri := mkTri (6 : ℝ) (0:ℝ) (13 : ℝ) ((1 : ℝ)*rr) (8 : ℝ) ((1 : ℝ)*rr) det_b1beta96

theorem sides_b1beta96 :
    dist (b1beta96.pts 0) (b1beta96.pts 1) ^ 2 = (81 : ℝ) ∧
    dist (b1beta96.pts 1) (b1beta96.pts 2) ^ 2 = (25 : ℝ) ∧
    dist (b1beta96.pts 2) (b1beta96.pts 0) ^ 2 = (36 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt (6 : ℝ) (0:ℝ)) (mkPt (13 : ℝ) ((1 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((1 : ℝ)) * rr_sq
  · show dist (mkPt (13 : ℝ) ((1 : ℝ)*rr)) (mkPt (8 : ℝ) ((1 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((0 : ℝ)) * rr_sq
  · show dist (mkPt (8 : ℝ) ((1 : ℝ)*rr)) (mkPt (6 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((1 : ℝ)) * rr_sq

theorem escape_b1beta96 : ¬ (b1beta96.carrier ⊆ target63.carrier) := by
  intro h
  have hv : (b1beta96.pts 2) ∈ target63.carrier := h (subset_convexHull ℝ _ (Set.mem_range_self 2))
  have he : b1beta96.pts 2 = mkPt (8 : ℝ) ((1 : ℝ)*rr) := rfl
  rw [he] at hv
  exact not_mem_target63_of_left (by nlinarith [rr_pos]) hv

theorem det_b1gamma65 : det3 (6 : ℝ) (0:ℝ) (32/3 : ℝ) ((2/3 : ℝ)*rr) (47/27 : ℝ) ((25/54 : ℝ)*rr) ≠ 0 := by
  have h : det3 (6 : ℝ) (0:ℝ) (32/3 : ℝ) ((2/3 : ℝ)*rr) (47/27 : ℝ) ((25/54 : ℝ)*rr) = (5 : ℝ)*rr := by unfold det3; ring
  rw [h]; exact ne_of_gt (by nlinarith [rr_pos])

noncomputable def b1gamma65 : Tri := mkTri (6 : ℝ) (0:ℝ) (32/3 : ℝ) ((2/3 : ℝ)*rr) (47/27 : ℝ) ((25/54 : ℝ)*rr) det_b1gamma65

theorem sides_b1gamma65 :
    dist (b1gamma65.pts 0) (b1gamma65.pts 1) ^ 2 = (36 : ℝ) ∧
    dist (b1gamma65.pts 1) (b1gamma65.pts 2) ^ 2 = (81 : ℝ) ∧
    dist (b1gamma65.pts 2) (b1gamma65.pts 0) ^ 2 = (25 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt (6 : ℝ) (0:ℝ)) (mkPt (32/3 : ℝ) ((2/3 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((4/9 : ℝ)) * rr_sq
  · show dist (mkPt (32/3 : ℝ) ((2/3 : ℝ)*rr)) (mkPt (47/27 : ℝ) ((25/54 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((121/2916 : ℝ)) * rr_sq
  · show dist (mkPt (47/27 : ℝ) ((25/54 : ℝ)*rr)) (mkPt (6 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((625/2916 : ℝ)) * rr_sq

theorem escape_b1gamma65 : ¬ (b1gamma65.carrier ⊆ target63.carrier) := by
  intro h
  have hv : (b1gamma65.pts 2) ∈ target63.carrier := h (subset_convexHull ℝ _ (Set.mem_range_self 2))
  have he : b1gamma65.pts 2 = mkPt (47/27 : ℝ) ((25/54 : ℝ)*rr) := rfl
  rw [he] at hv
  exact not_mem_target63_of_left (by nlinarith [rr_pos]) hv

theorem det_b1gamma56 : det3 (6 : ℝ) (0:ℝ) (89/9 : ℝ) ((5/9 : ℝ)*rr) (8/9 : ℝ) ((5/9 : ℝ)*rr) ≠ 0 := by
  have h : det3 (6 : ℝ) (0:ℝ) (89/9 : ℝ) ((5/9 : ℝ)*rr) (8/9 : ℝ) ((5/9 : ℝ)*rr) = (5 : ℝ)*rr := by unfold det3; ring
  rw [h]; exact ne_of_gt (by nlinarith [rr_pos])

noncomputable def b1gamma56 : Tri := mkTri (6 : ℝ) (0:ℝ) (89/9 : ℝ) ((5/9 : ℝ)*rr) (8/9 : ℝ) ((5/9 : ℝ)*rr) det_b1gamma56

theorem sides_b1gamma56 :
    dist (b1gamma56.pts 0) (b1gamma56.pts 1) ^ 2 = (25 : ℝ) ∧
    dist (b1gamma56.pts 1) (b1gamma56.pts 2) ^ 2 = (81 : ℝ) ∧
    dist (b1gamma56.pts 2) (b1gamma56.pts 0) ^ 2 = (36 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt (6 : ℝ) (0:ℝ)) (mkPt (89/9 : ℝ) ((5/9 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((25/81 : ℝ)) * rr_sq
  · show dist (mkPt (89/9 : ℝ) ((5/9 : ℝ)*rr)) (mkPt (8/9 : ℝ) ((5/9 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((0 : ℝ)) * rr_sq
  · show dist (mkPt (8/9 : ℝ) ((5/9 : ℝ)*rr)) (mkPt (6 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((25/81 : ℝ)) * rr_sq

theorem escape_b1gamma56 : ¬ (b1gamma56.carrier ⊆ target63.carrier) := by
  intro h
  have hv : (b1gamma56.pts 2) ∈ target63.carrier := h (subset_convexHull ℝ _ (Set.mem_range_self 2))
  have he : b1gamma56.pts 2 = mkPt (8/9 : ℝ) ((5/9 : ℝ)*rr) := rfl
  rw [he] at hv
  exact not_mem_target63_of_left (by nlinarith [rr_pos]) hv

theorem blocking_B1 :
    ¬ (b1alpha59.carrier ⊆ target63.carrier) ∧
    ¬ (b1alpha95.carrier ⊆ target63.carrier) ∧
    ¬ (b1beta69.carrier ⊆ target63.carrier) ∧
    ¬ (b1beta96.carrier ⊆ target63.carrier) ∧
    ¬ (b1gamma65.carrier ⊆ target63.carrier) ∧
    ¬ (b1gamma56.carrier ⊆ target63.carrier) :=
  ⟨escape_b1alpha59, escape_b1alpha95, escape_b1beta69, escape_b1beta96, escape_b1gamma65, escape_b1gamma56⟩

theorem B1_frame :
    (b1alpha59.pts 0 = mkPt (6 : ℝ) (0:ℝ) ∧ b1alpha59.pts 1 = mkPt (89/9 : ℝ) ((5/9 : ℝ)*rr)) ∧
    (b1alpha95.pts 0 = mkPt (6 : ℝ) (0:ℝ) ∧ b1alpha95.pts 1 = mkPt (13 : ℝ) ((1 : ℝ)*rr)) ∧
    (b1beta69.pts 0 = mkPt (6 : ℝ) (0:ℝ) ∧ b1beta69.pts 1 = mkPt (32/3 : ℝ) ((2/3 : ℝ)*rr)) ∧
    (b1beta96.pts 0 = mkPt (6 : ℝ) (0:ℝ) ∧ b1beta96.pts 1 = mkPt (13 : ℝ) ((1 : ℝ)*rr)) ∧
    (b1gamma65.pts 0 = mkPt (6 : ℝ) (0:ℝ) ∧ b1gamma65.pts 1 = mkPt (32/3 : ℝ) ((2/3 : ℝ)*rr)) ∧
    (b1gamma56.pts 0 = mkPt (6 : ℝ) (0:ℝ) ∧ b1gamma56.pts 1 = mkPt (89/9 : ℝ) ((5/9 : ℝ)*rr)) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem det_w1t0 : det3 (0 : ℝ) (0:ℝ) (6 : ℝ) (0:ℝ) (23/3 : ℝ) ((5/6 : ℝ)*rr) ≠ 0 := by
  have h : det3 (0 : ℝ) (0:ℝ) (6 : ℝ) (0:ℝ) (23/3 : ℝ) ((5/6 : ℝ)*rr) = (5 : ℝ)*rr := by unfold det3; ring
  rw [h]; exact ne_of_gt (by nlinarith [rr_pos])

noncomputable def w1t0 : Tri := mkTri (0 : ℝ) (0:ℝ) (6 : ℝ) (0:ℝ) (23/3 : ℝ) ((5/6 : ℝ)*rr) det_w1t0

theorem sides_w1t0 :
    dist (w1t0.pts 0) (w1t0.pts 1) ^ 2 = (36 : ℝ) ∧
    dist (w1t0.pts 1) (w1t0.pts 2) ^ 2 = (25 : ℝ) ∧
    dist (w1t0.pts 2) (w1t0.pts 0) ^ 2 = (81 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt (0 : ℝ) (0:ℝ)) (mkPt (6 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((0 : ℝ)) * rr_sq
  · show dist (mkPt (6 : ℝ) (0:ℝ)) (mkPt (23/3 : ℝ) ((5/6 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((25/36 : ℝ)) * rr_sq
  · show dist (mkPt (23/3 : ℝ) ((5/6 : ℝ)*rr)) (mkPt (0 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((25/36 : ℝ)) * rr_sq

theorem inside_w1t0 : w1t0.carrier ⊆ target63.carrier := by
  refine carrier_subset_of_pts_mem ?_
  intro k
  fin_cases k <;>
    simp only [w1t0, mkTri_pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] <;>
    exact mem_target63 (by nlinarith [rr_pos]) (by nlinarith [rr_pos]) (by nlinarith [rr_pos])

theorem det_w1t1 : det3 (6 : ℝ) (0:ℝ) (15 : ℝ) (0:ℝ) (89/9 : ℝ) ((5/9 : ℝ)*rr) ≠ 0 := by
  have h : det3 (6 : ℝ) (0:ℝ) (15 : ℝ) (0:ℝ) (89/9 : ℝ) ((5/9 : ℝ)*rr) = (5 : ℝ)*rr := by unfold det3; ring
  rw [h]; exact ne_of_gt (by nlinarith [rr_pos])

noncomputable def w1t1 : Tri := mkTri (6 : ℝ) (0:ℝ) (15 : ℝ) (0:ℝ) (89/9 : ℝ) ((5/9 : ℝ)*rr) det_w1t1

theorem sides_w1t1 :
    dist (w1t1.pts 0) (w1t1.pts 1) ^ 2 = (81 : ℝ) ∧
    dist (w1t1.pts 1) (w1t1.pts 2) ^ 2 = (36 : ℝ) ∧
    dist (w1t1.pts 2) (w1t1.pts 0) ^ 2 = (25 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt (6 : ℝ) (0:ℝ)) (mkPt (15 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((0 : ℝ)) * rr_sq
  · show dist (mkPt (15 : ℝ) (0:ℝ)) (mkPt (89/9 : ℝ) ((5/9 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((25/81 : ℝ)) * rr_sq
  · show dist (mkPt (89/9 : ℝ) ((5/9 : ℝ)*rr)) (mkPt (6 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((25/81 : ℝ)) * rr_sq

theorem inside_w1t1 : w1t1.carrier ⊆ target63.carrier := by
  refine carrier_subset_of_pts_mem ?_
  intro k
  fin_cases k <;>
    simp only [w1t1, mkTri_pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] <;>
    exact mem_target63 (by nlinarith [rr_pos]) (by nlinarith [rr_pos]) (by nlinarith [rr_pos])

theorem disj_w1t0_w1t1 : Disjoint (interior w1t0.carrier) (interior w1t1.carrier) := by
  have key : Disjoint (interior w1t0.carrier) (interior w1t1.carrier) :=
    interiors_disjoint_of_separating (lineFun (23/3 : ℝ) ((5/6 : ℝ)*rr) (6 : ℝ) (0:ℝ))
      (lineFun_linear_ne_zero (Or.inl (by norm_num))) 0
      (le_of_forall_pts_le _ (by
        intro k; fin_cases k <;>
          simp [w1t0, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
      (ge_of_forall_pts_ge _ (by
        intro k; fin_cases k <;>
          simp [w1t1, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
  exact key

theorem B1_witness :
    w1t0.carrier ⊆ target63.carrier ∧ w1t1.carrier ⊆ target63.carrier ∧
    Disjoint (interior w1t0.carrier) (interior w1t1.carrier) ∧
    w1t0.pts 1 = mkPt (6:ℝ) (0:ℝ) ∧ w1t1.pts 0 = mkPt (6:ℝ) (0:ℝ) :=
  ⟨inside_w1t0, inside_w1t1, disj_w1t0_w1t1, rfl, rfl⟩

theorem det_b2alpha59 : det3 (15 : ℝ) (0:ℝ) (1130/81 : ℝ) ((70/81 : ℝ)*rr) (8 : ℝ) ((1 : ℝ)*rr) ≠ 0 := by
  have h : det3 (15 : ℝ) (0:ℝ) (1130/81 : ℝ) ((70/81 : ℝ)*rr) (8 : ℝ) ((1 : ℝ)*rr) = (5 : ℝ)*rr := by unfold det3; ring
  rw [h]; exact ne_of_gt (by nlinarith [rr_pos])

noncomputable def b2alpha59 : Tri := mkTri (15 : ℝ) (0:ℝ) (1130/81 : ℝ) ((70/81 : ℝ)*rr) (8 : ℝ) ((1 : ℝ)*rr) det_b2alpha59

theorem sides_b2alpha59 :
    dist (b2alpha59.pts 0) (b2alpha59.pts 1) ^ 2 = (25 : ℝ) ∧
    dist (b2alpha59.pts 1) (b2alpha59.pts 2) ^ 2 = (36 : ℝ) ∧
    dist (b2alpha59.pts 2) (b2alpha59.pts 0) ^ 2 = (81 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt (15 : ℝ) (0:ℝ)) (mkPt (1130/81 : ℝ) ((70/81 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((4900/6561 : ℝ)) * rr_sq
  · show dist (mkPt (1130/81 : ℝ) ((70/81 : ℝ)*rr)) (mkPt (8 : ℝ) ((1 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((121/6561 : ℝ)) * rr_sq
  · show dist (mkPt (8 : ℝ) ((1 : ℝ)*rr)) (mkPt (15 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((1 : ℝ)) * rr_sq

theorem escape_b2alpha59 : ¬ (b2alpha59.carrier ⊆ target63.carrier) := by
  intro h
  have hv : (b2alpha59.pts 2) ∈ target63.carrier := h (subset_convexHull ℝ _ (Set.mem_range_self 2))
  have he : b2alpha59.pts 2 = mkPt (8 : ℝ) ((1 : ℝ)*rr) := rfl
  rw [he] at hv
  exact not_mem_target63_of_left (by nlinarith [rr_pos]) hv

theorem det_b2alpha95 : det3 (15 : ℝ) (0:ℝ) (118/9 : ℝ) ((14/9 : ℝ)*rr) (100/9 : ℝ) ((5/9 : ℝ)*rr) ≠ 0 := by
  have h : det3 (15 : ℝ) (0:ℝ) (118/9 : ℝ) ((14/9 : ℝ)*rr) (100/9 : ℝ) ((5/9 : ℝ)*rr) = (5 : ℝ)*rr := by unfold det3; ring
  rw [h]; exact ne_of_gt (by nlinarith [rr_pos])

noncomputable def b2alpha95 : Tri := mkTri (15 : ℝ) (0:ℝ) (118/9 : ℝ) ((14/9 : ℝ)*rr) (100/9 : ℝ) ((5/9 : ℝ)*rr) det_b2alpha95

theorem sides_b2alpha95 :
    dist (b2alpha95.pts 0) (b2alpha95.pts 1) ^ 2 = (81 : ℝ) ∧
    dist (b2alpha95.pts 1) (b2alpha95.pts 2) ^ 2 = (36 : ℝ) ∧
    dist (b2alpha95.pts 2) (b2alpha95.pts 0) ^ 2 = (25 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt (15 : ℝ) (0:ℝ)) (mkPt (118/9 : ℝ) ((14/9 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((196/81 : ℝ)) * rr_sq
  · show dist (mkPt (118/9 : ℝ) ((14/9 : ℝ)*rr)) (mkPt (100/9 : ℝ) ((5/9 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((1 : ℝ)) * rr_sq
  · show dist (mkPt (100/9 : ℝ) ((5/9 : ℝ)*rr)) (mkPt (15 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((25/81 : ℝ)) * rr_sq

theorem escape_b2alpha95 : ¬ (b2alpha95.carrier ⊆ target63.carrier) := by
  intro h
  have hv : (b2alpha95.pts 1) ∈ target63.carrier := h (subset_convexHull ℝ _ (Set.mem_range_self 1))
  have he : b2alpha95.pts 1 = mkPt (118/9 : ℝ) ((14/9 : ℝ)*rr) := rfl
  rw [he] at hv
  exact not_mem_target63_of_left (by nlinarith [rr_pos]) hv

theorem det_b2beta69 : det3 (15 : ℝ) (0:ℝ) (371/27 : ℝ) ((28/27 : ℝ)*rr) (2134/243 : ℝ) ((559/486 : ℝ)*rr) ≠ 0 := by
  have h : det3 (15 : ℝ) (0:ℝ) (371/27 : ℝ) ((28/27 : ℝ)*rr) (2134/243 : ℝ) ((559/486 : ℝ)*rr) = (5 : ℝ)*rr := by unfold det3; ring
  rw [h]; exact ne_of_gt (by nlinarith [rr_pos])

noncomputable def b2beta69 : Tri := mkTri (15 : ℝ) (0:ℝ) (371/27 : ℝ) ((28/27 : ℝ)*rr) (2134/243 : ℝ) ((559/486 : ℝ)*rr) det_b2beta69

theorem sides_b2beta69 :
    dist (b2beta69.pts 0) (b2beta69.pts 1) ^ 2 = (36 : ℝ) ∧
    dist (b2beta69.pts 1) (b2beta69.pts 2) ^ 2 = (25 : ℝ) ∧
    dist (b2beta69.pts 2) (b2beta69.pts 0) ^ 2 = (81 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt (15 : ℝ) (0:ℝ)) (mkPt (371/27 : ℝ) ((28/27 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((784/729 : ℝ)) * rr_sq
  · show dist (mkPt (371/27 : ℝ) ((28/27 : ℝ)*rr)) (mkPt (2134/243 : ℝ) ((559/486 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((3025/236196 : ℝ)) * rr_sq
  · show dist (mkPt (2134/243 : ℝ) ((559/486 : ℝ)*rr)) (mkPt (15 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((312481/236196 : ℝ)) * rr_sq

theorem escape_b2beta69 : ¬ (b2beta69.carrier ⊆ target63.carrier) := by
  intro h
  have hv : (b2beta69.pts 2) ∈ target63.carrier := h (subset_convexHull ℝ _ (Set.mem_range_self 2))
  have he : b2beta69.pts 2 = mkPt (2134/243 : ℝ) ((559/486 : ℝ)*rr) := rfl
  rw [he] at hv
  exact not_mem_target63_of_left (by nlinarith [rr_pos]) hv

theorem det_b2beta96 : det3 (15 : ℝ) (0:ℝ) (118/9 : ℝ) ((14/9 : ℝ)*rr) (7913/729 : ℝ) ((559/729 : ℝ)*rr) ≠ 0 := by
  have h : det3 (15 : ℝ) (0:ℝ) (118/9 : ℝ) ((14/9 : ℝ)*rr) (7913/729 : ℝ) ((559/729 : ℝ)*rr) = (5 : ℝ)*rr := by unfold det3; ring
  rw [h]; exact ne_of_gt (by nlinarith [rr_pos])

noncomputable def b2beta96 : Tri := mkTri (15 : ℝ) (0:ℝ) (118/9 : ℝ) ((14/9 : ℝ)*rr) (7913/729 : ℝ) ((559/729 : ℝ)*rr) det_b2beta96

theorem sides_b2beta96 :
    dist (b2beta96.pts 0) (b2beta96.pts 1) ^ 2 = (81 : ℝ) ∧
    dist (b2beta96.pts 1) (b2beta96.pts 2) ^ 2 = (25 : ℝ) ∧
    dist (b2beta96.pts 2) (b2beta96.pts 0) ^ 2 = (36 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt (15 : ℝ) (0:ℝ)) (mkPt (118/9 : ℝ) ((14/9 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((196/81 : ℝ)) * rr_sq
  · show dist (mkPt (118/9 : ℝ) ((14/9 : ℝ)*rr)) (mkPt (7913/729 : ℝ) ((559/729 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((330625/531441 : ℝ)) * rr_sq
  · show dist (mkPt (7913/729 : ℝ) ((559/729 : ℝ)*rr)) (mkPt (15 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((312481/531441 : ℝ)) * rr_sq

theorem escape_b2beta96 : ¬ (b2beta96.carrier ⊆ target63.carrier) := by
  intro h
  have hv : (b2beta96.pts 1) ∈ target63.carrier := h (subset_convexHull ℝ _ (Set.mem_range_self 1))
  have he : b2beta96.pts 1 = mkPt (118/9 : ℝ) ((14/9 : ℝ)*rr) := rfl
  rw [he] at hv
  exact not_mem_target63_of_left (by nlinarith [rr_pos]) hv

theorem det_b2gamma65 : det3 (15 : ℝ) (0:ℝ) (371/27 : ℝ) ((28/27 : ℝ)*rr) (290/27 : ℝ) ((-25/54 : ℝ)*rr) ≠ 0 := by
  have h : det3 (15 : ℝ) (0:ℝ) (371/27 : ℝ) ((28/27 : ℝ)*rr) (290/27 : ℝ) ((-25/54 : ℝ)*rr) = (5 : ℝ)*rr := by unfold det3; ring
  rw [h]; exact ne_of_gt (by nlinarith [rr_pos])

noncomputable def b2gamma65 : Tri := mkTri (15 : ℝ) (0:ℝ) (371/27 : ℝ) ((28/27 : ℝ)*rr) (290/27 : ℝ) ((-25/54 : ℝ)*rr) det_b2gamma65

theorem sides_b2gamma65 :
    dist (b2gamma65.pts 0) (b2gamma65.pts 1) ^ 2 = (36 : ℝ) ∧
    dist (b2gamma65.pts 1) (b2gamma65.pts 2) ^ 2 = (81 : ℝ) ∧
    dist (b2gamma65.pts 2) (b2gamma65.pts 0) ^ 2 = (25 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt (15 : ℝ) (0:ℝ)) (mkPt (371/27 : ℝ) ((28/27 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((784/729 : ℝ)) * rr_sq
  · show dist (mkPt (371/27 : ℝ) ((28/27 : ℝ)*rr)) (mkPt (290/27 : ℝ) ((-25/54 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((9/4 : ℝ)) * rr_sq
  · show dist (mkPt (290/27 : ℝ) ((-25/54 : ℝ)*rr)) (mkPt (15 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((625/2916 : ℝ)) * rr_sq

theorem escape_b2gamma65 : ¬ (b2gamma65.carrier ⊆ target63.carrier) := by
  intro h
  have hv : (b2gamma65.pts 2) ∈ target63.carrier := h (subset_convexHull ℝ _ (Set.mem_range_self 2))
  have he : b2gamma65.pts 2 = mkPt (290/27 : ℝ) ((-25/54 : ℝ)*rr) := rfl
  rw [he] at hv
  exact not_mem_target63_of_below (by nlinarith [rr_pos]) hv

theorem det_b2gamma56 : det3 (15 : ℝ) (0:ℝ) (1130/81 : ℝ) ((70/81 : ℝ)*rr) (89/9 : ℝ) ((-5/9 : ℝ)*rr) ≠ 0 := by
  have h : det3 (15 : ℝ) (0:ℝ) (1130/81 : ℝ) ((70/81 : ℝ)*rr) (89/9 : ℝ) ((-5/9 : ℝ)*rr) = (5 : ℝ)*rr := by unfold det3; ring
  rw [h]; exact ne_of_gt (by nlinarith [rr_pos])

noncomputable def b2gamma56 : Tri := mkTri (15 : ℝ) (0:ℝ) (1130/81 : ℝ) ((70/81 : ℝ)*rr) (89/9 : ℝ) ((-5/9 : ℝ)*rr) det_b2gamma56

theorem sides_b2gamma56 :
    dist (b2gamma56.pts 0) (b2gamma56.pts 1) ^ 2 = (25 : ℝ) ∧
    dist (b2gamma56.pts 1) (b2gamma56.pts 2) ^ 2 = (81 : ℝ) ∧
    dist (b2gamma56.pts 2) (b2gamma56.pts 0) ^ 2 = (36 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt (15 : ℝ) (0:ℝ)) (mkPt (1130/81 : ℝ) ((70/81 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((4900/6561 : ℝ)) * rr_sq
  · show dist (mkPt (1130/81 : ℝ) ((70/81 : ℝ)*rr)) (mkPt (89/9 : ℝ) ((-5/9 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((13225/6561 : ℝ)) * rr_sq
  · show dist (mkPt (89/9 : ℝ) ((-5/9 : ℝ)*rr)) (mkPt (15 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((25/81 : ℝ)) * rr_sq

theorem escape_b2gamma56 : ¬ (b2gamma56.carrier ⊆ target63.carrier) := by
  intro h
  have hv : (b2gamma56.pts 2) ∈ target63.carrier := h (subset_convexHull ℝ _ (Set.mem_range_self 2))
  have he : b2gamma56.pts 2 = mkPt (89/9 : ℝ) ((-5/9 : ℝ)*rr) := rfl
  rw [he] at hv
  exact not_mem_target63_of_below (by nlinarith [rr_pos]) hv

theorem blocking_B2 :
    ¬ (b2alpha59.carrier ⊆ target63.carrier) ∧
    ¬ (b2alpha95.carrier ⊆ target63.carrier) ∧
    ¬ (b2beta69.carrier ⊆ target63.carrier) ∧
    ¬ (b2beta96.carrier ⊆ target63.carrier) ∧
    ¬ (b2gamma65.carrier ⊆ target63.carrier) ∧
    ¬ (b2gamma56.carrier ⊆ target63.carrier) :=
  ⟨escape_b2alpha59, escape_b2alpha95, escape_b2beta69, escape_b2beta96, escape_b2gamma65, escape_b2gamma56⟩

theorem B2_frame :
    (b2alpha59.pts 0 = mkPt (15 : ℝ) (0:ℝ) ∧ b2alpha59.pts 1 = mkPt (1130/81 : ℝ) ((70/81 : ℝ)*rr)) ∧
    (b2alpha95.pts 0 = mkPt (15 : ℝ) (0:ℝ) ∧ b2alpha95.pts 1 = mkPt (118/9 : ℝ) ((14/9 : ℝ)*rr)) ∧
    (b2beta69.pts 0 = mkPt (15 : ℝ) (0:ℝ) ∧ b2beta69.pts 1 = mkPt (371/27 : ℝ) ((28/27 : ℝ)*rr)) ∧
    (b2beta96.pts 0 = mkPt (15 : ℝ) (0:ℝ) ∧ b2beta96.pts 1 = mkPt (118/9 : ℝ) ((14/9 : ℝ)*rr)) ∧
    (b2gamma65.pts 0 = mkPt (15 : ℝ) (0:ℝ) ∧ b2gamma65.pts 1 = mkPt (371/27 : ℝ) ((28/27 : ℝ)*rr)) ∧
    (b2gamma56.pts 0 = mkPt (15 : ℝ) (0:ℝ) ∧ b2gamma56.pts 1 = mkPt (1130/81 : ℝ) ((70/81 : ℝ)*rr)) :=
  ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem det_w2t0 : det3 (0 : ℝ) (0:ℝ) (6 : ℝ) (0:ℝ) (23/3 : ℝ) ((5/6 : ℝ)*rr) ≠ 0 := by
  have h : det3 (0 : ℝ) (0:ℝ) (6 : ℝ) (0:ℝ) (23/3 : ℝ) ((5/6 : ℝ)*rr) = (5 : ℝ)*rr := by unfold det3; ring
  rw [h]; exact ne_of_gt (by nlinarith [rr_pos])

noncomputable def w2t0 : Tri := mkTri (0 : ℝ) (0:ℝ) (6 : ℝ) (0:ℝ) (23/3 : ℝ) ((5/6 : ℝ)*rr) det_w2t0

theorem sides_w2t0 :
    dist (w2t0.pts 0) (w2t0.pts 1) ^ 2 = (36 : ℝ) ∧
    dist (w2t0.pts 1) (w2t0.pts 2) ^ 2 = (25 : ℝ) ∧
    dist (w2t0.pts 2) (w2t0.pts 0) ^ 2 = (81 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt (0 : ℝ) (0:ℝ)) (mkPt (6 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((0 : ℝ)) * rr_sq
  · show dist (mkPt (6 : ℝ) (0:ℝ)) (mkPt (23/3 : ℝ) ((5/6 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((25/36 : ℝ)) * rr_sq
  · show dist (mkPt (23/3 : ℝ) ((5/6 : ℝ)*rr)) (mkPt (0 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((25/36 : ℝ)) * rr_sq

theorem inside_w2t0 : w2t0.carrier ⊆ target63.carrier := by
  refine carrier_subset_of_pts_mem ?_
  intro k
  fin_cases k <;>
    simp only [w2t0, mkTri_pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] <;>
    exact mem_target63 (by nlinarith [rr_pos]) (by nlinarith [rr_pos]) (by nlinarith [rr_pos])

theorem det_w2t1 : det3 (6 : ℝ) (0:ℝ) (15 : ℝ) (0:ℝ) (100/9 : ℝ) ((5/9 : ℝ)*rr) ≠ 0 := by
  have h : det3 (6 : ℝ) (0:ℝ) (15 : ℝ) (0:ℝ) (100/9 : ℝ) ((5/9 : ℝ)*rr) = (5 : ℝ)*rr := by unfold det3; ring
  rw [h]; exact ne_of_gt (by nlinarith [rr_pos])

noncomputable def w2t1 : Tri := mkTri (6 : ℝ) (0:ℝ) (15 : ℝ) (0:ℝ) (100/9 : ℝ) ((5/9 : ℝ)*rr) det_w2t1

theorem sides_w2t1 :
    dist (w2t1.pts 0) (w2t1.pts 1) ^ 2 = (81 : ℝ) ∧
    dist (w2t1.pts 1) (w2t1.pts 2) ^ 2 = (25 : ℝ) ∧
    dist (w2t1.pts 2) (w2t1.pts 0) ^ 2 = (36 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt (6 : ℝ) (0:ℝ)) (mkPt (15 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((0 : ℝ)) * rr_sq
  · show dist (mkPt (15 : ℝ) (0:ℝ)) (mkPt (100/9 : ℝ) ((5/9 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((25/81 : ℝ)) * rr_sq
  · show dist (mkPt (100/9 : ℝ) ((5/9 : ℝ)*rr)) (mkPt (6 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((25/81 : ℝ)) * rr_sq

theorem inside_w2t1 : w2t1.carrier ⊆ target63.carrier := by
  refine carrier_subset_of_pts_mem ?_
  intro k
  fin_cases k <;>
    simp only [w2t1, mkTri_pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] <;>
    exact mem_target63 (by nlinarith [rr_pos]) (by nlinarith [rr_pos]) (by nlinarith [rr_pos])

theorem det_w2t2 : det3 (6 : ℝ) (0:ℝ) (41/3 : ℝ) ((5/6 : ℝ)*rr) (23/3 : ℝ) ((5/6 : ℝ)*rr) ≠ 0 := by
  have h : det3 (6 : ℝ) (0:ℝ) (41/3 : ℝ) ((5/6 : ℝ)*rr) (23/3 : ℝ) ((5/6 : ℝ)*rr) = (5 : ℝ)*rr := by unfold det3; ring
  rw [h]; exact ne_of_gt (by nlinarith [rr_pos])

noncomputable def w2t2 : Tri := mkTri (6 : ℝ) (0:ℝ) (41/3 : ℝ) ((5/6 : ℝ)*rr) (23/3 : ℝ) ((5/6 : ℝ)*rr) det_w2t2

theorem sides_w2t2 :
    dist (w2t2.pts 0) (w2t2.pts 1) ^ 2 = (81 : ℝ) ∧
    dist (w2t2.pts 1) (w2t2.pts 2) ^ 2 = (36 : ℝ) ∧
    dist (w2t2.pts 2) (w2t2.pts 0) ^ 2 = (25 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt (6 : ℝ) (0:ℝ)) (mkPt (41/3 : ℝ) ((5/6 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((25/36 : ℝ)) * rr_sq
  · show dist (mkPt (41/3 : ℝ) ((5/6 : ℝ)*rr)) (mkPt (23/3 : ℝ) ((5/6 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((0 : ℝ)) * rr_sq
  · show dist (mkPt (23/3 : ℝ) ((5/6 : ℝ)*rr)) (mkPt (6 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((25/36 : ℝ)) * rr_sq

theorem inside_w2t2 : w2t2.carrier ⊆ target63.carrier := by
  refine carrier_subset_of_pts_mem ?_
  intro k
  fin_cases k <;>
    simp only [w2t2, mkTri_pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] <;>
    exact mem_target63 (by nlinarith [rr_pos]) (by nlinarith [rr_pos]) (by nlinarith [rr_pos])

theorem det_w2t3 : det3 (15 : ℝ) (0:ℝ) (20 : ℝ) (0:ℝ) (22 : ℝ) ((1 : ℝ)*rr) ≠ 0 := by
  have h : det3 (15 : ℝ) (0:ℝ) (20 : ℝ) (0:ℝ) (22 : ℝ) ((1 : ℝ)*rr) = (5 : ℝ)*rr := by unfold det3; ring
  rw [h]; exact ne_of_gt (by nlinarith [rr_pos])

noncomputable def w2t3 : Tri := mkTri (15 : ℝ) (0:ℝ) (20 : ℝ) (0:ℝ) (22 : ℝ) ((1 : ℝ)*rr) det_w2t3

theorem sides_w2t3 :
    dist (w2t3.pts 0) (w2t3.pts 1) ^ 2 = (25 : ℝ) ∧
    dist (w2t3.pts 1) (w2t3.pts 2) ^ 2 = (36 : ℝ) ∧
    dist (w2t3.pts 2) (w2t3.pts 0) ^ 2 = (81 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt (15 : ℝ) (0:ℝ)) (mkPt (20 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((0 : ℝ)) * rr_sq
  · show dist (mkPt (20 : ℝ) (0:ℝ)) (mkPt (22 : ℝ) ((1 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((1 : ℝ)) * rr_sq
  · show dist (mkPt (22 : ℝ) ((1 : ℝ)*rr)) (mkPt (15 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((1 : ℝ)) * rr_sq

theorem inside_w2t3 : w2t3.carrier ⊆ target63.carrier := by
  refine carrier_subset_of_pts_mem ?_
  intro k
  fin_cases k <;>
    simp only [w2t3, mkTri_pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] <;>
    exact mem_target63 (by nlinarith [rr_pos]) (by nlinarith [rr_pos]) (by nlinarith [rr_pos])

theorem det_w2t4 : det3 (15 : ℝ) (0:ℝ) (59/3 : ℝ) ((2/3 : ℝ)*rr) (18 : ℝ) ((3/2 : ℝ)*rr) ≠ 0 := by
  have h : det3 (15 : ℝ) (0:ℝ) (59/3 : ℝ) ((2/3 : ℝ)*rr) (18 : ℝ) ((3/2 : ℝ)*rr) = (5 : ℝ)*rr := by unfold det3; ring
  rw [h]; exact ne_of_gt (by nlinarith [rr_pos])

noncomputable def w2t4 : Tri := mkTri (15 : ℝ) (0:ℝ) (59/3 : ℝ) ((2/3 : ℝ)*rr) (18 : ℝ) ((3/2 : ℝ)*rr) det_w2t4

theorem sides_w2t4 :
    dist (w2t4.pts 0) (w2t4.pts 1) ^ 2 = (36 : ℝ) ∧
    dist (w2t4.pts 1) (w2t4.pts 2) ^ 2 = (25 : ℝ) ∧
    dist (w2t4.pts 2) (w2t4.pts 0) ^ 2 = (81 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt (15 : ℝ) (0:ℝ)) (mkPt (59/3 : ℝ) ((2/3 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((4/9 : ℝ)) * rr_sq
  · show dist (mkPt (59/3 : ℝ) ((2/3 : ℝ)*rr)) (mkPt (18 : ℝ) ((3/2 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((25/36 : ℝ)) * rr_sq
  · show dist (mkPt (18 : ℝ) ((3/2 : ℝ)*rr)) (mkPt (15 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((9/4 : ℝ)) * rr_sq

theorem inside_w2t4 : w2t4.carrier ⊆ target63.carrier := by
  refine carrier_subset_of_pts_mem ?_
  intro k
  fin_cases k <;>
    simp only [w2t4, mkTri_pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] <;>
    exact mem_target63 (by nlinarith [rr_pos]) (by nlinarith [rr_pos]) (by nlinarith [rr_pos])

theorem det_w2t5 : det3 (15 : ℝ) (0:ℝ) (18 : ℝ) ((3/2 : ℝ)*rr) (371/27 : ℝ) ((28/27 : ℝ)*rr) ≠ 0 := by
  have h : det3 (15 : ℝ) (0:ℝ) (18 : ℝ) ((3/2 : ℝ)*rr) (371/27 : ℝ) ((28/27 : ℝ)*rr) = (5 : ℝ)*rr := by unfold det3; ring
  rw [h]; exact ne_of_gt (by nlinarith [rr_pos])

noncomputable def w2t5 : Tri := mkTri (15 : ℝ) (0:ℝ) (18 : ℝ) ((3/2 : ℝ)*rr) (371/27 : ℝ) ((28/27 : ℝ)*rr) det_w2t5

theorem sides_w2t5 :
    dist (w2t5.pts 0) (w2t5.pts 1) ^ 2 = (81 : ℝ) ∧
    dist (w2t5.pts 1) (w2t5.pts 2) ^ 2 = (25 : ℝ) ∧
    dist (w2t5.pts 2) (w2t5.pts 0) ^ 2 = (36 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · show dist (mkPt (15 : ℝ) (0:ℝ)) (mkPt (18 : ℝ) ((3/2 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((9/4 : ℝ)) * rr_sq
  · show dist (mkPt (18 : ℝ) ((3/2 : ℝ)*rr)) (mkPt (371/27 : ℝ) ((28/27 : ℝ)*rr)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((625/2916 : ℝ)) * rr_sq
  · show dist (mkPt (371/27 : ℝ) ((28/27 : ℝ)*rr)) (mkPt (15 : ℝ) (0:ℝ)) ^ 2 = _
    rw [dist_sq_mkPt]; linear_combination ((784/729 : ℝ)) * rr_sq

theorem inside_w2t5 : w2t5.carrier ⊆ target63.carrier := by
  refine carrier_subset_of_pts_mem ?_
  intro k
  fin_cases k <;>
    simp only [w2t5, mkTri_pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] <;>
    exact mem_target63 (by nlinarith [rr_pos]) (by nlinarith [rr_pos]) (by nlinarith [rr_pos])

theorem disj_w2t0_w2t1 : Disjoint (interior w2t0.carrier) (interior w2t1.carrier) := by
  have key : Disjoint (interior w2t0.carrier) (interior w2t1.carrier) :=
    interiors_disjoint_of_separating (lineFun (23/3 : ℝ) ((5/6 : ℝ)*rr) (6 : ℝ) (0:ℝ))
      (lineFun_linear_ne_zero (Or.inl (by norm_num))) 0
      (le_of_forall_pts_le _ (by
        intro k; fin_cases k <;>
          simp [w2t0, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
      (ge_of_forall_pts_ge _ (by
        intro k; fin_cases k <;>
          simp [w2t1, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
  exact key

theorem disj_w2t0_w2t2 : Disjoint (interior w2t0.carrier) (interior w2t2.carrier) := by
  have key : Disjoint (interior w2t0.carrier) (interior w2t2.carrier) :=
    interiors_disjoint_of_separating (lineFun (23/3 : ℝ) ((5/6 : ℝ)*rr) (6 : ℝ) (0:ℝ))
      (lineFun_linear_ne_zero (Or.inl (by norm_num))) 0
      (le_of_forall_pts_le _ (by
        intro k; fin_cases k <;>
          simp [w2t0, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
      (ge_of_forall_pts_ge _ (by
        intro k; fin_cases k <;>
          simp [w2t2, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
  exact key

theorem disj_w2t0_w2t3 : Disjoint (interior w2t0.carrier) (interior w2t3.carrier) := by
  have key : Disjoint (interior w2t0.carrier) (interior w2t3.carrier) :=
    interiors_disjoint_of_separating (lineFun (23/3 : ℝ) ((5/6 : ℝ)*rr) (6 : ℝ) (0:ℝ))
      (lineFun_linear_ne_zero (Or.inl (by norm_num))) 0
      (le_of_forall_pts_le _ (by
        intro k; fin_cases k <;>
          simp [w2t0, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
      (ge_of_forall_pts_ge _ (by
        intro k; fin_cases k <;>
          simp [w2t3, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
  exact key

theorem disj_w2t0_w2t4 : Disjoint (interior w2t0.carrier) (interior w2t4.carrier) := by
  have key : Disjoint (interior w2t0.carrier) (interior w2t4.carrier) :=
    interiors_disjoint_of_separating (lineFun (23/3 : ℝ) ((5/6 : ℝ)*rr) (6 : ℝ) (0:ℝ))
      (lineFun_linear_ne_zero (Or.inl (by norm_num))) 0
      (le_of_forall_pts_le _ (by
        intro k; fin_cases k <;>
          simp [w2t0, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
      (ge_of_forall_pts_ge _ (by
        intro k; fin_cases k <;>
          simp [w2t4, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
  exact key

theorem disj_w2t0_w2t5 : Disjoint (interior w2t0.carrier) (interior w2t5.carrier) := by
  have key : Disjoint (interior w2t0.carrier) (interior w2t5.carrier) :=
    interiors_disjoint_of_separating (lineFun (23/3 : ℝ) ((5/6 : ℝ)*rr) (6 : ℝ) (0:ℝ))
      (lineFun_linear_ne_zero (Or.inl (by norm_num))) 0
      (le_of_forall_pts_le _ (by
        intro k; fin_cases k <;>
          simp [w2t0, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
      (ge_of_forall_pts_ge _ (by
        intro k; fin_cases k <;>
          simp [w2t5, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
  exact key

theorem disj_w2t1_w2t2 : Disjoint (interior w2t1.carrier) (interior w2t2.carrier) := by
  have key : Disjoint (interior w2t1.carrier) (interior w2t2.carrier) :=
    interiors_disjoint_of_separating (lineFun (6 : ℝ) (0:ℝ) (100/9 : ℝ) ((5/9 : ℝ)*rr))
      (lineFun_linear_ne_zero (Or.inl (by norm_num))) 0
      (le_of_forall_pts_le _ (by
        intro k; fin_cases k <;>
          simp [w2t1, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
      (ge_of_forall_pts_ge _ (by
        intro k; fin_cases k <;>
          simp [w2t2, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
  exact key

theorem disj_w2t1_w2t3 : Disjoint (interior w2t1.carrier) (interior w2t3.carrier) := by
  have key : Disjoint (interior w2t1.carrier) (interior w2t3.carrier) :=
    interiors_disjoint_of_separating (lineFun (100/9 : ℝ) ((5/9 : ℝ)*rr) (15 : ℝ) (0:ℝ))
      (lineFun_linear_ne_zero (Or.inl (by norm_num))) 0
      (le_of_forall_pts_le _ (by
        intro k; fin_cases k <;>
          simp [w2t1, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
      (ge_of_forall_pts_ge _ (by
        intro k; fin_cases k <;>
          simp [w2t3, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
  exact key

theorem disj_w2t1_w2t4 : Disjoint (interior w2t1.carrier) (interior w2t4.carrier) := by
  have key : Disjoint (interior w2t1.carrier) (interior w2t4.carrier) :=
    interiors_disjoint_of_separating (lineFun (100/9 : ℝ) ((5/9 : ℝ)*rr) (15 : ℝ) (0:ℝ))
      (lineFun_linear_ne_zero (Or.inl (by norm_num))) 0
      (le_of_forall_pts_le _ (by
        intro k; fin_cases k <;>
          simp [w2t1, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
      (ge_of_forall_pts_ge _ (by
        intro k; fin_cases k <;>
          simp [w2t4, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
  exact key

theorem disj_w2t1_w2t5 : Disjoint (interior w2t1.carrier) (interior w2t5.carrier) := by
  have key : Disjoint (interior w2t1.carrier) (interior w2t5.carrier) :=
    interiors_disjoint_of_separating (lineFun (100/9 : ℝ) ((5/9 : ℝ)*rr) (15 : ℝ) (0:ℝ))
      (lineFun_linear_ne_zero (Or.inl (by norm_num))) 0
      (le_of_forall_pts_le _ (by
        intro k; fin_cases k <;>
          simp [w2t1, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
      (ge_of_forall_pts_ge _ (by
        intro k; fin_cases k <;>
          simp [w2t5, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
  exact key

theorem disj_w2t2_w2t3 : Disjoint (interior w2t2.carrier) (interior w2t3.carrier) := by
  have key : Disjoint (interior w2t2.carrier) (interior w2t3.carrier) :=
    interiors_disjoint_of_separating (lineFun (41/3 : ℝ) ((5/6 : ℝ)*rr) (6 : ℝ) (0:ℝ))
      (lineFun_linear_ne_zero (Or.inl (by norm_num))) 0
      (le_of_forall_pts_le _ (by
        intro k; fin_cases k <;>
          simp [w2t2, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
      (ge_of_forall_pts_ge _ (by
        intro k; fin_cases k <;>
          simp [w2t3, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
  exact key

theorem disj_w2t2_w2t4 : Disjoint (interior w2t2.carrier) (interior w2t4.carrier) := by
  have key : Disjoint (interior w2t4.carrier) (interior w2t2.carrier) :=
    interiors_disjoint_of_separating (lineFun (15 : ℝ) (0:ℝ) (18 : ℝ) ((3/2 : ℝ)*rr))
      (lineFun_linear_ne_zero (Or.inl (by norm_num))) 0
      (le_of_forall_pts_le _ (by
        intro k; fin_cases k <;>
          simp [w2t4, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
      (ge_of_forall_pts_ge _ (by
        intro k; fin_cases k <;>
          simp [w2t2, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
  exact key.symm

theorem disj_w2t2_w2t5 : Disjoint (interior w2t2.carrier) (interior w2t5.carrier) := by
  have key : Disjoint (interior w2t5.carrier) (interior w2t2.carrier) :=
    interiors_disjoint_of_separating (lineFun (15 : ℝ) (0:ℝ) (371/27 : ℝ) ((28/27 : ℝ)*rr))
      (lineFun_linear_ne_zero (Or.inl (by norm_num))) 0
      (le_of_forall_pts_le _ (by
        intro k; fin_cases k <;>
          simp [w2t5, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
      (ge_of_forall_pts_ge _ (by
        intro k; fin_cases k <;>
          simp [w2t2, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
  exact key.symm

theorem disj_w2t3_w2t4 : Disjoint (interior w2t3.carrier) (interior w2t4.carrier) := by
  have key : Disjoint (interior w2t3.carrier) (interior w2t4.carrier) :=
    interiors_disjoint_of_separating (lineFun (15 : ℝ) (0:ℝ) (22 : ℝ) ((1 : ℝ)*rr))
      (lineFun_linear_ne_zero (Or.inl (by norm_num))) 0
      (le_of_forall_pts_le _ (by
        intro k; fin_cases k <;>
          simp [w2t3, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
      (ge_of_forall_pts_ge _ (by
        intro k; fin_cases k <;>
          simp [w2t4, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
  exact key

theorem disj_w2t3_w2t5 : Disjoint (interior w2t3.carrier) (interior w2t5.carrier) := by
  have key : Disjoint (interior w2t3.carrier) (interior w2t5.carrier) :=
    interiors_disjoint_of_separating (lineFun (15 : ℝ) (0:ℝ) (22 : ℝ) ((1 : ℝ)*rr))
      (lineFun_linear_ne_zero (Or.inl (by norm_num))) 0
      (le_of_forall_pts_le _ (by
        intro k; fin_cases k <;>
          simp [w2t3, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
      (ge_of_forall_pts_ge _ (by
        intro k; fin_cases k <;>
          simp [w2t5, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
  exact key

theorem disj_w2t4_w2t5 : Disjoint (interior w2t4.carrier) (interior w2t5.carrier) := by
  have key : Disjoint (interior w2t4.carrier) (interior w2t5.carrier) :=
    interiors_disjoint_of_separating (lineFun (15 : ℝ) (0:ℝ) (18 : ℝ) ((3/2 : ℝ)*rr))
      (lineFun_linear_ne_zero (Or.inl (by norm_num))) 0
      (le_of_forall_pts_le _ (by
        intro k; fin_cases k <;>
          simp [w2t4, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
      (ge_of_forall_pts_ge _ (by
        intro k; fin_cases k <;>
          simp [w2t5, mkTri_pts, mkPt_zero, mkPt_one, lineFun_apply] <;>
          nlinarith [rr_pos]))
  exact key

theorem B2_witness :
    w2t0.carrier ⊆ target63.carrier ∧
    w2t1.carrier ⊆ target63.carrier ∧
    w2t2.carrier ⊆ target63.carrier ∧
    w2t3.carrier ⊆ target63.carrier ∧
    w2t4.carrier ⊆ target63.carrier ∧
    w2t5.carrier ⊆ target63.carrier ∧
    Disjoint (interior w2t0.carrier) (interior w2t1.carrier) ∧
    Disjoint (interior w2t0.carrier) (interior w2t2.carrier) ∧
    Disjoint (interior w2t0.carrier) (interior w2t3.carrier) ∧
    Disjoint (interior w2t0.carrier) (interior w2t4.carrier) ∧
    Disjoint (interior w2t0.carrier) (interior w2t5.carrier) ∧
    Disjoint (interior w2t1.carrier) (interior w2t2.carrier) ∧
    Disjoint (interior w2t1.carrier) (interior w2t3.carrier) ∧
    Disjoint (interior w2t1.carrier) (interior w2t4.carrier) ∧
    Disjoint (interior w2t1.carrier) (interior w2t5.carrier) ∧
    Disjoint (interior w2t2.carrier) (interior w2t3.carrier) ∧
    Disjoint (interior w2t2.carrier) (interior w2t4.carrier) ∧
    Disjoint (interior w2t2.carrier) (interior w2t5.carrier) ∧
    Disjoint (interior w2t3.carrier) (interior w2t4.carrier) ∧
    Disjoint (interior w2t3.carrier) (interior w2t5.carrier) ∧
    Disjoint (interior w2t4.carrier) (interior w2t5.carrier) :=
  ⟨inside_w2t0, inside_w2t1, inside_w2t2, inside_w2t3, inside_w2t4, inside_w2t5, disj_w2t0_w2t1, disj_w2t0_w2t2, disj_w2t0_w2t3, disj_w2t0_w2t4, disj_w2t0_w2t5, disj_w2t1_w2t2, disj_w2t1_w2t3, disj_w2t1_w2t4, disj_w2t1_w2t5, disj_w2t2_w2t3, disj_w2t2_w2t4, disj_w2t2_w2t5, disj_w2t3_w2t4, disj_w2t3_w2t5, disj_w2t4_w2t5⟩

end Erdos634.ThickBlockingLemmas
end PackMod_33_01

section PackMod_33_02
namespace Erdos634.MarchKills

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MarchCoords Erdos634.BaseBetaTargetCoord

noncomputable def apexH (f : ℝ) : ℝ := height 1 f / f

theorem apexH_pos {f : ℝ} (hf : 1 < f) : 0 < apexH f :=
  div_pos (height_pos one_pos hf) (by linarith)

theorem apexH_sq {f : ℝ} (hf : 1 < f) : apexH f ^ 2 = h2 f := by
  have hs := sq_sqrtD (e := 1) (f := f) one_pos hf
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have : apexH f ^ 2 = (f ^ 2 - 1 ^ 2) ^ 2 * Real.sqrt (Dr 1 f) ^ 2 / (4 * f ^ 2) := by
    unfold apexH height; field_simp; ring
  rw [this, hs]; unfold Dr h2; ring

theorem apexH_eq_c_sinβ {f : ℝ} (hf : 1 < f) : f ^ 2 * (height 1 f / f ^ 3) = apexH f := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  unfold apexH; field_simp

theorem apexH_lt_b {f : ℝ} (hf : 1 < f) : apexH f < f ^ 2 - 1 := by
  have hb : 0 < f ^ 2 - 1 := by nlinarith
  have hpos := apexH_pos hf
  have hsq : apexH f ^ 2 < (f ^ 2 - 1) ^ 2 := by
    rw [apexH_sq hf]; unfold h2
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hb hb]
  nlinarith

theorem apexH_f12 : apexH 12 = 143 * Real.sqrt 575 / 24 := by
  unfold apexH height Dr; norm_num; ring

noncomputable def overshootH (f : ℝ) : ℝ := f ^ 2 / (f ^ 2 - 1) * apexH f

theorem overshootH_eq {f : ℝ} (hf : 1 < f) :
    overshootH f = apexH f + apexH f / (f ^ 2 - 1) := by
  have hb : f ^ 2 - 1 ≠ 0 := (by nlinarith : (0:ℝ) < f ^ 2 - 1).ne'
  unfold overshootH; field_simp; ring

theorem overshootH_eq_c_sq_sinβ_div_b {f : ℝ} (hf : 1 < f) :
    overshootH f = (f ^ 2) ^ 2 * (height 1 f / f ^ 3) / (f ^ 2 - 1) := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : f ^ 2 - 1 ≠ 0 := (by nlinarith : (0:ℝ) < f ^ 2 - 1).ne'
  unfold overshootH apexH; field_simp

theorem apexH_lt_overshootH {f : ℝ} (hf : 1 < f) : apexH f < overshootH f := by
  rw [overshootH_eq hf]
  have hb : 0 < f ^ 2 - 1 := by nlinarith
  have := div_pos (apexH_pos hf) hb
  linarith

theorem overshootH_lt_strip {f : ℝ} (hf : 1 < f) : overshootH f < apexH f + 1 := by
  rw [overshootH_eq hf]
  have hb : 0 < f ^ 2 - 1 := by nlinarith
  have : apexH f / (f ^ 2 - 1) < 1 := by rw [div_lt_one hb]; exact apexH_lt_b hf
  linarith

theorem det_aTileBG (t f : ℝ) (hf : 1 < f) : det3 (t + f) 0 t 0 (t + dBG f) (apexH f) ≠ 0 := by
  have : det3 (t + f) 0 t 0 (t + dBG f) (apexH f) = -(f * apexH f) := by unfold det3; ring
  rw [this]; exact neg_ne_zero.mpr (mul_pos (by linarith) (apexH_pos hf)).ne'

theorem det_aTileGB (t f : ℝ) (hf : 1 < f) : det3 t 0 (t + f) 0 (t + dGB f) (apexH f) ≠ 0 := by
  have : det3 t 0 (t + f) 0 (t + dGB f) (apexH f) = f * apexH f := by unfold det3; ring
  rw [this]; exact (mul_pos (by linarith) (apexH_pos hf)).ne'

theorem det_flushFiller (t f : ℝ) (hf : 1 < f) :
    det3 (t + f) 0 (t + f + dBG f) (apexH f) (t + dBG f) (apexH f) ≠ 0 := by
  have : det3 (t + f) 0 (t + f + dBG f) (apexH f) (t + dBG f) (apexH f) = f * apexH f := by
    unfold det3; ring
  rw [this]; exact (mul_pos (by linarith) (apexH_pos hf)).ne'

theorem det_offsetFiller (t f : ℝ) (hf : 1 < f) :
    det3 (t + f) 0 (t + f + (f ^ 2 - 1) / f ^ 2 * dBG f) ((f ^ 2 - 1) / f ^ 2 * apexH f)
      (t + f + f ^ 2 / (f ^ 2 - 1) * (dBG f - f)) (f ^ 2 / (f ^ 2 - 1) * apexH f) ≠ 0 := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : f ^ 2 - 1 ≠ 0 := (by nlinarith : (0:ℝ) < f ^ 2 - 1).ne'
  have : det3 (t + f) 0 (t + f + (f ^ 2 - 1) / f ^ 2 * dBG f) ((f ^ 2 - 1) / f ^ 2 * apexH f)
      (t + f + f ^ 2 / (f ^ 2 - 1) * (dBG f - f)) (f ^ 2 / (f ^ 2 - 1) * apexH f)
      = f * apexH f := by
    unfold det3; field_simp; ring
  rw [this]; exact (mul_pos (by linarith) (apexH_pos hf)).ne'

theorem det_cSlotTile (x f : ℝ) (hf : 1 < f) :
    det3 x 0 (x + f ^ 2) 0 (x + dBG f / f) (1 / f * apexH f) ≠ 0 := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have : det3 x 0 (x + f ^ 2) 0 (x + dBG f / f) (1 / f * apexH f) = f * apexH f := by
    unfold det3; field_simp; ring
  rw [this]; exact (mul_pos (by linarith) (apexH_pos hf)).ne'

theorem det_cSlotTile' (x f : ℝ) (hf : 1 < f) :
    det3 x 0 (x + f ^ 2) 0 (x + f ^ 2 - dBG f / f) (1 / f * apexH f) ≠ 0 := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have : det3 x 0 (x + f ^ 2) 0 (x + f ^ 2 - dBG f / f) (1 / f * apexH f) = f * apexH f := by
    unfold det3; field_simp; ring
  rw [this]; exact (mul_pos (by linarith) (apexH_pos hf)).ne'

theorem det_bSlotTile (x f : ℝ) (hf : 1 < f) :
    det3 x 0 (x + (f ^ 2 - 1)) 0 (x - 1 / 2) (f / (f ^ 2 - 1) * apexH f) ≠ 0 := by
  have hb : f ^ 2 - 1 ≠ 0 := (by nlinarith : (0:ℝ) < f ^ 2 - 1).ne'
  have : det3 x 0 (x + (f ^ 2 - 1)) 0 (x - 1 / 2) (f / (f ^ 2 - 1) * apexH f) = f * apexH f := by
    unfold det3; field_simp; ring
  rw [this]; exact (mul_pos (by linarith) (apexH_pos hf)).ne'

theorem det_bSlotTile' (x f : ℝ) (hf : 1 < f) :
    det3 x 0 (x + (f ^ 2 - 1)) 0 (x + (f ^ 2 - 1) + 1 / 2) (f / (f ^ 2 - 1) * apexH f) ≠ 0 := by
  have hb : f ^ 2 - 1 ≠ 0 := (by nlinarith : (0:ℝ) < f ^ 2 - 1).ne'
  have : det3 x 0 (x + (f ^ 2 - 1)) 0 (x + (f ^ 2 - 1) + 1 / 2) (f / (f ^ 2 - 1) * apexH f)
      = f * apexH f := by
    unfold det3; field_simp; ring
  rw [this]; exact (mul_pos (by linarith) (apexH_pos hf)).ne'

noncomputable def aTileBG (t f : ℝ) (hf : 1 < f) : Tri :=
  mkTri (t + f) 0 t 0 (t + dBG f) (apexH f) (det_aTileBG t f hf)

noncomputable def aTileGB (t f : ℝ) (hf : 1 < f) : Tri :=
  mkTri t 0 (t + f) 0 (t + dGB f) (apexH f) (det_aTileGB t f hf)

noncomputable def flushFiller (t f : ℝ) (hf : 1 < f) : Tri :=
  mkTri (t + f) 0 (t + f + dBG f) (apexH f) (t + dBG f) (apexH f) (det_flushFiller t f hf)

noncomputable def offsetFiller (t f : ℝ) (hf : 1 < f) : Tri :=
  mkTri (t + f) 0 (t + f + (f ^ 2 - 1) / f ^ 2 * dBG f) ((f ^ 2 - 1) / f ^ 2 * apexH f)
    (t + f + f ^ 2 / (f ^ 2 - 1) * (dBG f - f)) (f ^ 2 / (f ^ 2 - 1) * apexH f)
    (det_offsetFiller t f hf)

noncomputable def cSlotTile (x f : ℝ) (hf : 1 < f) : Tri :=
  mkTri x 0 (x + f ^ 2) 0 (x + dBG f / f) (1 / f * apexH f) (det_cSlotTile x f hf)

noncomputable def cSlotTile' (x f : ℝ) (hf : 1 < f) : Tri :=
  mkTri x 0 (x + f ^ 2) 0 (x + f ^ 2 - dBG f / f) (1 / f * apexH f) (det_cSlotTile' x f hf)

noncomputable def bSlotTile (x f : ℝ) (hf : 1 < f) : Tri :=
  mkTri x 0 (x + (f ^ 2 - 1)) 0 (x - 1 / 2) (f / (f ^ 2 - 1) * apexH f) (det_bSlotTile x f hf)

noncomputable def bSlotTile' (x f : ℝ) (hf : 1 < f) : Tri :=
  mkTri x 0 (x + (f ^ 2 - 1)) 0 (x + (f ^ 2 - 1) + 1 / 2) (f / (f ^ 2 - 1) * apexH f)
    (det_bSlotTile' x f hf)

theorem mkTri_pts₀ (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) (h : det3 x₀ y₀ x₁ y₁ x₂ y₂ ≠ 0) :
    (mkTri x₀ y₀ x₁ y₁ x₂ y₂ h).pts 0 = mkPt x₀ y₀ := rfl
theorem mkTri_pts₁ (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) (h : det3 x₀ y₀ x₁ y₁ x₂ y₂ ≠ 0) :
    (mkTri x₀ y₀ x₁ y₁ x₂ y₂ h).pts 1 = mkPt x₁ y₁ := rfl
theorem mkTri_pts₂ (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) (h : det3 x₀ y₀ x₁ y₁ x₂ y₂ ≠ 0) :
    (mkTri x₀ y₀ x₁ y₁ x₂ y₂ h).pts 2 = mkPt x₂ y₂ := rfl

theorem dist_sq_zero_apex {f : ℝ} (hf : 1 < f) (x₁ x₂ : ℝ) :
    dist (mkPt x₁ 0) (mkPt x₂ (apexH f)) ^ 2 = (x₁ - x₂) ^ 2 + h2 f := by
  rw [dist_sq_mkPt, zero_sub, neg_sq, apexH_sq hf]

theorem dist_sq_zero_kapex {f : ℝ} (hf : 1 < f) (x₁ x₂ k : ℝ) :
    dist (mkPt x₁ 0) (mkPt x₂ (k * apexH f)) ^ 2 = (x₁ - x₂) ^ 2 + k ^ 2 * h2 f := by
  rw [dist_sq_mkPt, zero_sub, neg_sq, mul_pow, apexH_sq hf]

theorem dist_sq_kapex_kapex {f : ℝ} (hf : 1 < f) (x₁ x₂ k₁ k₂ : ℝ) :
    dist (mkPt x₁ (k₁ * apexH f)) (mkPt x₂ (k₂ * apexH f)) ^ 2
      = (x₁ - x₂) ^ 2 + (k₁ - k₂) ^ 2 * h2 f := by
  rw [dist_sq_mkPt, ← sub_mul, mul_pow, apexH_sq hf]

theorem offsetFiller_sides (t f : ℝ) (hf : 1 < f) :
    dist ((offsetFiller t f hf).pts 0) ((offsetFiller t f hf).pts 1) ^ 2 = (f ^ 2 - 1) ^ 2 ∧
    dist ((offsetFiller t f hf).pts 0) ((offsetFiller t f hf).pts 2) ^ 2 = (f ^ 2) ^ 2 ∧
    dist ((offsetFiller t f hf).pts 1) ((offsetFiller t f hf).pts 2) ^ 2 = f ^ 2 := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : f ^ 2 - 1 ≠ 0 := (by nlinarith : (0:ℝ) < f ^ 2 - 1).ne'
  simp only [offsetFiller, mkTri_pts₀, mkTri_pts₁, mkTri_pts₂]
  refine ⟨?_, ?_, ?_⟩
  · rw [dist_sq_zero_kapex hf]; unfold h2 dBG; field_simp; ring
  · rw [dist_sq_zero_kapex hf]; unfold h2 dBG; field_simp; ring
  · rw [dist_sq_kapex_kapex hf]; unfold h2 dBG; field_simp; ring

theorem cSlotTile_sides (x f : ℝ) (hf : 1 < f) :
    (dist ((cSlotTile x f hf).pts 0) ((cSlotTile x f hf).pts 2) ^ 2 = f ^ 2 ∧
     dist ((cSlotTile x f hf).pts 1) ((cSlotTile x f hf).pts 2) ^ 2 = (f ^ 2 - 1) ^ 2) ∧
    (dist ((cSlotTile' x f hf).pts 1) ((cSlotTile' x f hf).pts 2) ^ 2 = f ^ 2 ∧
     dist ((cSlotTile' x f hf).pts 0) ((cSlotTile' x f hf).pts 2) ^ 2 = (f ^ 2 - 1) ^ 2) := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  simp only [cSlotTile, cSlotTile', mkTri_pts₀, mkTri_pts₁, mkTri_pts₂]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [dist_sq_zero_kapex hf] <;> unfold h2 dBG <;> field_simp <;> ring

theorem bSlotTile_sides (x f : ℝ) (hf : 1 < f) :
    (dist ((bSlotTile x f hf).pts 0) ((bSlotTile x f hf).pts 2) ^ 2 = f ^ 2 ∧
     dist ((bSlotTile x f hf).pts 1) ((bSlotTile x f hf).pts 2) ^ 2 = (f ^ 2) ^ 2) ∧
    (dist ((bSlotTile' x f hf).pts 1) ((bSlotTile' x f hf).pts 2) ^ 2 = f ^ 2 ∧
     dist ((bSlotTile' x f hf).pts 0) ((bSlotTile' x f hf).pts 2) ^ 2 = (f ^ 2) ^ 2) := by
  have hb : f ^ 2 - 1 ≠ 0 := (by nlinarith : (0:ℝ) < f ^ 2 - 1).ne'
  simp only [bSlotTile, bSlotTile', mkTri_pts₀, mkTri_pts₁, mkTri_pts₂]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> rw [dist_sq_zero_kapex hf] <;> unfold h2 <;> field_simp <;> ring

theorem slot_apex_heights {f : ℝ} (hf : 2 ≤ f) (x : ℝ) :
    (cSlotTile x f (by linarith)).pts 2 1 = 1 / f * apexH f ∧
    (cSlotTile' x f (by linarith)).pts 2 1 = 1 / f * apexH f ∧
    (bSlotTile x f (by linarith)).pts 2 1 = f / (f ^ 2 - 1) * apexH f ∧
    (bSlotTile' x f (by linarith)).pts 2 1 = f / (f ^ 2 - 1) * apexH f ∧
    1 / f * apexH f < apexH f ∧ f / (f ^ 2 - 1) * apexH f < apexH f := by
  have hf1 : 1 < f := by linarith
  have hpos := apexH_pos hf1
  have hb : 0 < f ^ 2 - 1 := by nlinarith
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · have : 1 / f < 1 := by rw [div_lt_one (by linarith)]; exact hf1
    nlinarith
  · have : f / (f ^ 2 - 1) < 1 := by rw [div_lt_one hb]; nlinarith
    nlinarith

theorem march_confined {f : ℝ} (hf : 2 ≤ f) (t x : ℝ) :
    (∀ k, (aTileBG t f (by linarith)).pts k 1 ≤ overshootH f) ∧
    (∀ k, (aTileGB t f (by linarith)).pts k 1 ≤ overshootH f) ∧
    (∀ k, (flushFiller t f (by linarith)).pts k 1 ≤ overshootH f) ∧
    (∀ k, (offsetFiller t f (by linarith)).pts k 1 ≤ overshootH f) ∧
    (∀ k, (cSlotTile x f (by linarith)).pts k 1 ≤ overshootH f) ∧
    (∀ k, (bSlotTile x f (by linarith)).pts k 1 ≤ overshootH f) ∧
    (offsetFiller t f (by linarith)).pts 2 1 = overshootH f := by
  have hf1 : 1 < f := by linarith
  have hpos := apexH_pos hf1
  have hb : 0 < f ^ 2 - 1 := by nlinarith
  have hov := apexH_lt_overshootH hf1
  have h0 : (0:ℝ) ≤ overshootH f := by linarith
  have hsl := slot_apex_heights hf x
  have hbc : (f ^ 2 - 1) / f ^ 2 * apexH f ≤ overshootH f := by
    have : (f ^ 2 - 1) / f ^ 2 < 1 := by rw [div_lt_one (by positivity)]; linarith
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> intro k <;> fin_cases k <;>
    simp only [aTileBG, aTileGB, flushFiller, offsetFiller, cSlotTile, bSlotTile,
      mkTri_pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, mkPt_one, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;>
    first
    | exact h0
    | exact hov.le
    | exact le_refl _
    | exact hbc
    | exact (lt_trans hsl.2.2.2.2.1 hov).le
    | exact (lt_trans hsl.2.2.2.2.2 hov).le

theorem rightFunctional_carrier {e f : ℝ} (he : 0 < e) (hef : e < f) :
    ∀ q : Plane, q ∈ (baseBetaTarget e f he hef).carrier →
      0 ≤ (baseLen e f - q 0) * height e f - baseLen e f / 2 * q 1 := by
  have hH := height_pos he hef
  have hL := baseLen_pos he hef
  have hconv : Convex ℝ
      {q : Plane | 0 ≤ (baseLen e f - q 0) * height e f - baseLen e f / 2 * q 1} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    have hx0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
    have hx1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by simp
    rw [hx0, hx1]
    have key : (baseLen e f - (a * x 0 + b * y 0)) * height e f
        - baseLen e f / 2 * (a * x 1 + b * y 1)
        = a * ((baseLen e f - x 0) * height e f - baseLen e f / 2 * x 1)
          + b * ((baseLen e f - y 0) * height e f - baseLen e f / 2 * y 1) := by
      have hb' : b = 1 - a := by linarith
      subst hb'; ring
    rw [key]; exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hsub : (baseBetaTarget e f he hef).carrier
      ⊆ {q : Plane | 0 ≤ (baseLen e f - q 0) * height e f - baseLen e f / 2 * q 1} := by
    refine convexHull_min ?_ hconv
    rintro _ ⟨k, rfl⟩
    fin_cases k <;>
      simp [baseBetaTarget, mkTri_pts, mkPt_zero, mkPt_one] <;> nlinarith [mul_pos hL hH]
  exact fun q hq => hsub hq

theorem not_mem_target_of_right {e f : ℝ} (he : 0 < e) (hef : e < f) {x y : ℝ}
    (hxy : (baseLen e f - x) * height e f - baseLen e f / 2 * y < 0) :
    mkPt x y ∉ (baseBetaTarget e f he hef).carrier := by
  intro hmem
  have := rightFunctional_carrier he hef _ hmem
  simp only [mkPt_zero, mkPt_one] at this
  linarith

theorem baseLen_one (f : ℝ) : baseLen 1 f = 3 * f ^ 2 - 1 := by unfold baseLen Nq; ring

theorem right_at_level {f : ℝ} (hf : 1 < f) (x : ℝ) :
    (baseLen 1 f - x) * height 1 f - baseLen 1 f / 2 * apexH f
      = (baseLen 1 f - x - baseLen 1 f / (2 * f)) * height 1 f := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  unfold apexH; field_simp

theorem bg_apex_second_to_last_outside {f : ℝ} (hf : 1 < f) :
    mkPt (baseLen 1 f - 2 * f + dBG f) (apexH f) ∉ (baseBetaTarget 1 f one_pos hf).carrier := by
  apply not_mem_target_of_right
  rw [right_at_level hf]
  have hH := height_pos one_pos hf
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : 0 < f ^ 2 - 1 := by nlinarith
  have : baseLen 1 f - (baseLen 1 f - 2 * f + dBG f) - baseLen 1 f / (2 * f) = -((f ^ 2 - 1) / f) := by
    rw [baseLen_one]; unfold dBG; field_simp; ring
  rw [this]
  have : 0 < (f ^ 2 - 1) / f * height 1 f := by positivity
  linarith

theorem bg_apex_last_outside {f : ℝ} (hf : 1 < f) :
    mkPt (baseLen 1 f - f + dBG f) (apexH f) ∉ (baseBetaTarget 1 f one_pos hf).carrier := by
  apply not_mem_target_of_right
  rw [right_at_level hf]
  have hH := height_pos one_pos hf
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : 0 < 2 * f ^ 2 - 1 := by nlinarith
  have : baseLen 1 f - (baseLen 1 f - f + dBG f) - baseLen 1 f / (2 * f) = -((2 * f ^ 2 - 1) / f) := by
    rw [baseLen_one]; unfold dBG; field_simp; ring
  rw [this]
  have : 0 < (2 * f ^ 2 - 1) / f * height 1 f := by positivity
  linarith

theorem march_tile_apex_inside {f : ℝ} (hf : 1 < f) :
    (baseLen 1 f - (baseLen 1 f - 3 * f + dBG f)) * height 1 f - baseLen 1 f / 2 * apexH f
      = height 1 f / f := by
  rw [right_at_level hf, baseLen_one]
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  unfold dBG; field_simp; ring

theorem gb_candidate_pts_mem {f : ℝ} (hf : 2 ≤ f) (k : Fin 3) :
    (aTileGB (baseLen 1 f - 2 * f) f (by linarith)).pts k
      ∈ (baseBetaTarget 1 f one_pos (by linarith)).carrier := by
  have hf1 : 1 < f := by linarith
  have hH := height_pos one_pos hf1
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hL := baseLen_pos one_pos hf1
  have hpos := apexH_pos hf1
  have hLf : 2 * f ≤ baseLen 1 f := by rw [baseLen_one]; nlinarith
  fin_cases k <;>
    simp only [aTileGB, baseBetaTarget, mkTri_pts, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;>
    refine mem_carrier_of_dets (target_det_pos one_pos hf1) ?_ ?_ ?_
  · unfold det3; nlinarith [mul_pos hH (by linarith : (0:ℝ) < 2 * f)]
  · unfold det3; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ baseLen 1 f - 2 * f) hH.le]
  · unfold det3; nlinarith
  · unfold det3; nlinarith [mul_pos hH (by linarith : (0:ℝ) < f)]
  · unfold det3; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ baseLen 1 f - f) hH.le]
  · unfold det3; nlinarith
  · 
    have : det3 (baseLen 1 f - 2 * f + dGB f) (apexH f) (baseLen 1 f) 0 (baseLen 1 f / 2)
        (height 1 f) = f * height 1 f := by
      unfold det3 apexH; rw [baseLen_one]; unfold dGB; field_simp; ring
    rw [this]; positivity
  · 
    have : det3 0 0 (baseLen 1 f - 2 * f + dGB f) (apexH f) (baseLen 1 f / 2) (height 1 f)
        = (3 * f ^ 3 - 4 * f ^ 2 - f + 1) / f * height 1 f := by
      unfold det3 apexH; rw [baseLen_one]; unfold dGB; field_simp; ring
    rw [this]
    have : 0 < 3 * f ^ 3 - 4 * f ^ 2 - f + 1 := by nlinarith [sq_nonneg (f - 2), mul_pos (by linarith : (0:ℝ) < f) (by linarith : (0:ℝ) < f - 1)]
    positivity
  · 
    have : det3 0 0 (baseLen 1 f) 0 (baseLen 1 f - 2 * f + dGB f) (apexH f)
        = baseLen 1 f * apexH f := by unfold det3; ring
    rw [this]; positivity

theorem gb_candidate_subset_target {f : ℝ} (hf : 2 ≤ f) :
    (aTileGB (baseLen 1 f - 2 * f) f (by linarith)).carrier
      ⊆ (baseBetaTarget 1 f one_pos (by linarith)).carrier := by
  refine convexHull_min ?_ (Tri.convex _)
  rintro _ ⟨k, rfl⟩
  exact gb_candidate_pts_mem hf k

theorem no_bg_then_gb {N : ℕ} (D : Dissection N) {f : ℝ} (hf : 1 < f) {i j : Fin N}
    (hij : i ≠ j) {t s : ℝ} (hts : s = t + f)
    (hi : D.tile i = aTileBG t f hf) (hj : D.tile j = aTileGB s f hf) : False := by
  subst hts
  have hshare : (D.tile i).pts 0 = (D.tile j).pts 0 := by
    simp only [hi, hj, aTileBG, aTileGB, mkTri_pts₀]
  have hA0 : ((D.tile i).pts (0 + 1) - (D.tile i).pts 0) 0 = -f := by
    simp only [hi, aTileBG, zero_add, mkTri_pts₀, mkTri_pts₁, mkTri_pts₂, PiLp.sub_apply, mkPt_zero] <;> ring
  have hA1 : ((D.tile i).pts (0 + 1) - (D.tile i).pts 0) 1 = 0 := by
    simp only [hi, aTileBG, zero_add, mkTri_pts₀, mkTri_pts₁, mkTri_pts₂, PiLp.sub_apply, mkPt_one] <;> ring
  have hC0 : ((D.tile i).pts (0 + 2) - (D.tile i).pts 0) 0 = dBG f - f := by
    simp only [hi, aTileBG, zero_add, mkTri_pts₀, mkTri_pts₁, mkTri_pts₂, PiLp.sub_apply, mkPt_zero] <;> ring
  have hC1 : ((D.tile i).pts (0 + 2) - (D.tile i).pts 0) 1 = apexH f := by
    simp only [hi, aTileBG, zero_add, mkTri_pts₀, mkTri_pts₁, mkTri_pts₂, PiLp.sub_apply, mkPt_one] <;> ring
  have hD0 : ((D.tile j).pts (0 + 1) - (D.tile j).pts 0) 0 = f := by
    simp only [hj, aTileGB, zero_add, mkTri_pts₀, mkTri_pts₁, mkTri_pts₂, PiLp.sub_apply, mkPt_zero] <;> ring
  have hD1 : ((D.tile j).pts (0 + 1) - (D.tile j).pts 0) 1 = 0 := by
    simp only [hj, aTileGB, zero_add, mkTri_pts₀, mkTri_pts₁, mkTri_pts₂, PiLp.sub_apply, mkPt_one] <;> ring
  have hE0 : ((D.tile j).pts (0 + 2) - (D.tile j).pts 0) 0 = dGB f := by
    simp only [hj, aTileGB, zero_add, mkTri_pts₀, mkTri_pts₁, mkTri_pts₂, PiLp.sub_apply, mkPt_zero] <;> ring
  have hE1 : ((D.tile j).pts (0 + 2) - (D.tile j).pts 0) 1 = apexH f := by
    simp only [hj, aTileGB, zero_add, mkTri_pts₀, mkTri_pts₁, mkTri_pts₂, PiLp.sub_apply, mkPt_one] <;> ring
  exact Erdos634.MarchKill.bg_gb_dies D hij hshare f (apexH f) hf (apexH_pos hf)
    hA0 hA1 hC0 hC1 hD0 hD1 hE0 hE1

theorem far_corner_kill {N : ℕ} (D : Dissection N) {f : ℝ} (hf : 1 < f)
    (htgt : D.target = baseBetaTarget 1 f one_pos hf)
    {iM j : Fin N} (hne : iM ≠ j)
    (hiM : D.tile iM = aTileBG (baseLen 1 f - 3 * f) f hf)
    (hj : D.tile j = aTileBG (baseLen 1 f - 2 * f) f hf ∨
          D.tile j = aTileGB (baseLen 1 f - 2 * f) f hf) : False := by
  rcases hj with hj | hj
  · have hmem : (aTileBG (baseLen 1 f - 2 * f) f hf).pts 2 ∈ (D.tile j).carrier := by
      rw [hj]; exact subset_convexHull ℝ _ ⟨2, rfl⟩
    have h2 := Erdos634.Geometry.tile_subset_target D j hmem
    rw [htgt] at h2
    exact bg_apex_second_to_last_outside hf h2
  · exact no_bg_then_gb D hf hne (by ring) hiM hj

theorem far_corner_f3 :
    baseLen 1 3 - 2 * 3 + dBG 3 = 73 / 3 ∧ baseLen 1 3 - baseLen 1 3 / (2 * 3) = 65 / 3 ∧
    baseLen 1 3 - 3 * 3 + dBG 3 = 64 / 3 := by
  unfold dBG baseLen Nq; norm_num

end Erdos634.MarchKills
end PackMod_33_02

section PackMod_33_03
namespace Erdos634.RouteOneBoundaryA

open Erdos634.Geometry Erdos634.CertCoord Erdos634.BaseBetaTargetCoord

theorem sideA_mem_carrier {e f : ℝ} (he : 0 < e) (hef : e < f) (hf1 : 1 ≤ f) :
    mkPt (sideA e f).1 (sideA e f).2 ∈ (baseBetaTarget e f he hef).carrier := by
  have hf : (0:ℝ) < f := lt_of_lt_of_le one_pos hf1
  have hf0 : (f : ℝ) ≠ 0 := ne_of_gt hf
  have hH := height_pos he hef
  have hL := baseLen_pos he hef
  refine Erdos634.CertCoord.mem_carrier_of_dets (target_det_pos he hef) ?_ ?_ ?_
  · 
    have : det3 (sideA e f).1 (sideA e f).2 (baseLen e f) 0 (baseLen e f / 2) (height e f)
        = baseLen e f * height e f * (1 - 1 / f) := by
      unfold det3 sideA; field_simp; ring
    rw [this]
    have : 0 ≤ 1 - 1 / f := by
      rw [sub_nonneg, div_le_one hf]; exact hf1
    positivity
  · 
    have : det3 0 0 (sideA e f).1 (sideA e f).2 (baseLen e f / 2) (height e f) = 0 := by
      unfold det3 sideA; field_simp; ring
    rw [this]
  · 
    have : det3 0 0 (baseLen e f) 0 (sideA e f).1 (sideA e f).2
        = baseLen e f * height e f / f := by
      unfold det3 sideA; field_simp; ring
    rw [this]
    positivity

theorem sideA_sub_escapeV (e f : ℝ) (hf : 0 < f) :
    (mkPt (sideA e f).1 (sideA e f).2 - mkPt (escapeV e f).1 (escapeV e f).2) 1 = 0 ∧
    (mkPt (sideA e f).1 (sideA e f).2 - mkPt (escapeV e f).1 (escapeV e f).2) 0 < 0 := by
  obtain ⟨h1, h2⟩ := escapeV_eq_A_shift e f
  constructor
  · simp only [PiLp.sub_apply, mkPt_one, h2]; ring
  · simp only [PiLp.sub_apply, mkPt_zero, h1]
    nlinarith

theorem flank_at_route1uniform {N : ℕ} (D : Dissection N) {e f : ℝ}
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
          0 < ((D.tile i).pts (m + 2) - mkPt (escapeV e f).1 (escapeV e f).2) 0)) := by
  have he0 : (0:ℝ) < e := by linarith
  have hf : (0:ℝ) < f := lt_trans he0 hef
  obtain ⟨hAy, hAx⟩ := sideA_sub_escapeV e f hf
  refine Erdos634.RouteOneWallOnly.flank_from_wall_only D _ _ j mj
    (escapeV_mem_interior_of_target D he hef hf2 htgt) ?_ hjseg hAy hAx habovej hjleft hwall
  rw [htgt]
  exact sideA_mem_carrier he0 hef (by linarith)

end Erdos634.RouteOneBoundaryA
end PackMod_33_03

