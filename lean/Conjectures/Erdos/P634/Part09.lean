import Mathlib
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic
import Conjectures.Erdos.P634.Part03
import Conjectures.Erdos.P634.Part05
import Conjectures.Erdos.P634.Part06
import Conjectures.Erdos.P634.Part07
import Conjectures.Erdos.P634.Part08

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

section PackMod_09_01
namespace Erdos634.Geometry

open MeasureTheory Set Metric InnerProductGeometry
open scoped RealInnerProductSpace Pointwise

theorem inner_coords (x y : Plane) : ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial,
    Fin.sum_univ_two]
  ring

theorem norm_sq_coords (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coords]
  ring

theorem cross_swap (u v : Plane) : cross u v = - cross v u := by
  simp only [cross]; ring

theorem mem_ball_sq (y : Plane) : y ∈ Metric.ball (0 : Plane) 1 ↔ y 0 ^ 2 + y 1 ^ 2 < 1 := by
  rw [Metric.mem_ball, dist_zero_right, ← norm_sq_coords]
  constructor
  · intro h
    nlinarith [norm_nonneg y]
  · intro h
    nlinarith [norm_nonneg y]

noncomputable def rot90 (u : Plane) : Plane :=
  EuclideanSpace.single 0 (-(u 1)) + EuclideanSpace.single 1 (u 0)

@[simp] theorem rot90_apply0 (u : Plane) : rot90 u 0 = -(u 1) := by
  simp [rot90]

@[simp] theorem rot90_apply1 (u : Plane) : rot90 u 1 = u 0 := by
  simp [rot90]

noncomputable def frame (u n : Plane) : Plane →ₗ[ℝ] Plane where
  toFun q := q 0 • u + q 1 • n
  map_add' a b := by
    show ((a + b) 0) • u + ((a + b) 1) • n = (a 0 • u + a 1 • n) + (b 0 • u + b 1 • n)
    simp only [PiLp.add_apply]
    module
  map_smul' c a := by
    show ((c • a) 0) • u + ((c • a) 1) • n = c • (a 0 • u + a 1 • n)
    simp only [PiLp.smul_apply, smul_eq_mul]
    module

theorem frame_apply (u n q : Plane) (i : Fin 2) :
    frame u n q i = q 0 * u i + q 1 * n i := by
  show (q 0 • u + q 1 • n) i = _
  simp [PiLp.add_apply, PiLp.smul_apply]

theorem frame_det (u n : Plane) : LinearMap.det (frame u n) = u 0 * n 1 - n 0 * u 1 := by
  classical
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis (frame u n),
    Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, frame_apply, PiLp.single_apply]
  norm_num

theorem inner_sq_add_cross_sq (u v : Plane) :
    ⟪u, v⟫ ^ 2 + cross u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_coords, norm_sq_coords, norm_sq_coords]
  simp only [cross]
  ring

theorem cos_angle_eq_inner (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    Real.cos (angle u v) = ⟪u, v⟫ := by
  rw [cos_angle, hu, hv]
  norm_num

theorem sin_angle_eq_cross (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hpos : 0 < cross u v) : Real.sin (angle u v) = cross u v := by
  have h := sin_angle_mul_norm_mul_norm u v
  rw [hu, hv] at h
  have hlag : ⟪u, u⟫ * ⟪v, v⟫ - ⟪u, v⟫ * ⟪u, v⟫ = cross u v ^ 2 := by
    have hl := inner_sq_add_cross_sq u v
    rw [hu, hv] at hl
    have huu : ⟪u, u⟫ = (1:ℝ) := by
      rw [real_inner_self_eq_norm_sq, hu]; norm_num
    have hvv : ⟪v, v⟫ = (1:ℝ) := by
      rw [real_inner_self_eq_norm_sq, hv]; norm_num
    rw [huu, hvv]
    linear_combination - hl
  rw [hlag] at h
  rw [Real.sqrt_sq hpos.le] at h
  simpa using h

theorem angle_mem_Ioo (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hpos : 0 < cross u v) : 0 < angle u v ∧ angle u v < Real.pi := by
  have hsin : 0 < Real.sin (angle u v) := by
    rw [sin_angle_eq_cross u v hu hv hpos]; exact hpos
  constructor
  · rcases (angle_nonneg u v).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, Real.sin_zero] at hsin
      exact lt_irrefl 0 hsin
  · rcases (angle_le_pi u v).lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h, Real.sin_pi] at hsin
      exact lt_irrefl 0 hsin

theorem mem_wedge_iff (θ : ℝ) (q : Plane) :
    q ∈ Erdos634.E2Join.wedge θ ↔
      q 0 ^ 2 + q 1 ^ 2 < 1 ∧ 0 < q 1 ∧ 0 < Real.sin θ * q 0 - Real.cos θ * q 1 := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨by simpa [pow_two, Erdos634.E2Join.toPair] using h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨by simpa [pow_two, Erdos634.E2Join.toPair] using h1, h2⟩, h3⟩

theorem frame_image_wedge (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hpos : 0 < cross u v) :
    frame u (rot90 u) '' Erdos634.E2Join.wedge (angle u v)
      = {y : Plane | 0 < cross u y} ∩ {y : Plane | 0 < cross y v}
          ∩ Metric.ball (0 : Plane) 1 := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_coords, hu]; norm_num
  have hsin := sin_angle_eq_cross u v hu hv hpos
  have hcos := cos_angle_eq_inner u v hu hv
  have hF0 : ∀ q : Plane, frame u (rot90 u) q 0 = q 0 * u 0 - q 1 * u 1 := by
    intro q; rw [frame_apply, rot90_apply0]; ring
  have hF1 : ∀ q : Plane, frame u (rot90 u) q 1 = q 0 * u 1 + q 1 * u 0 := by
    intro q; rw [frame_apply, rot90_apply1]
  
  have hnorm : ∀ q : Plane,
      (frame u (rot90 u) q) 0 ^ 2 + (frame u (rot90 u) q) 1 ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
    intro q
    rw [hF0, hF1]
    linear_combination (q 0 ^ 2 + q 1 ^ 2) * hu2
  have hcru : ∀ q : Plane, cross u (frame u (rot90 u) q) = q 1 := by
    intro q
    simp only [cross]
    rw [hF0, hF1]
    linear_combination (q 1) * hu2
  have hcrv : ∀ q : Plane, cross (frame u (rot90 u) q) v
      = Real.sin (angle u v) * q 0 - Real.cos (angle u v) * q 1 := by
    intro q
    rw [hsin, hcos, inner_coords]
    simp only [cross]
    rw [hF0, hF1]
    ring
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [mem_wedge_iff] at hq
    obtain ⟨h1, h2, h3⟩ := hq
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show 0 < cross u (frame u (rot90 u) q)
      rw [hcru]; exact h2
    · show 0 < cross (frame u (rot90 u) q) v
      rw [hcrv]; exact h3
    · rw [mem_ball_sq, hnorm]; exact h1
  · rintro ⟨⟨hy1, hy2⟩, hy3⟩
    
    set q : Plane := EuclideanSpace.single (0 : Fin 2) (u 0 * y 0 + u 1 * y 1)
      + EuclideanSpace.single (1 : Fin 2) (cross u y) with hqdef
    have hq0 : q 0 = u 0 * y 0 + u 1 * y 1 := by
      rw [hqdef]; simp
    have hq1 : q 1 = cross u y := by
      rw [hqdef]; simp
    have hcuy : cross u y = u 0 * y 1 - u 1 * y 0 := rfl
    have hy2' : 0 < y 0 * v 1 - y 1 * v 0 := hy2
    have hy1' : 0 < cross u y := hy1
    refine ⟨q, ?_, ?_⟩
    · rw [mem_wedge_iff]
      rw [mem_ball_sq] at hy3
      refine ⟨?_, ?_, ?_⟩
      · rw [hq0, hq1, hcuy]
        have hid : (u 0 * y 0 + u 1 * y 1) ^ 2 + (u 0 * y 1 - u 1 * y 0) ^ 2
            = y 0 ^ 2 + y 1 ^ 2 := by
          linear_combination (y 0 ^ 2 + y 1 ^ 2) * hu2
        rw [hid]
        exact hy3
      · rw [hq1]; exact hy1'
      · rw [hq0, hq1, hsin, hcos, inner_coords, hcuy]
        have hid : cross u v * (u 0 * y 0 + u 1 * y 1)
            - (u 0 * v 0 + u 1 * v 1) * (u 0 * y 1 - u 1 * y 0)
            = y 0 * v 1 - y 1 * v 0 := by
          simp only [cross]
          linear_combination (y 0 * v 1 - y 1 * v 0) * hu2
        rw [hid]
        exact hy2'
    · ext i
      fin_cases i
      · show frame u (rot90 u) q 0 = y 0
        rw [hF0, hq0, hq1, hcuy]
        linear_combination (y 0) * hu2
      · show frame u (rot90 u) q 1 = y 1
        rw [hF1, hq0, hq1, hcuy]
        linear_combination (y 1) * hu2

def vertexCone (u v : Plane) : Set Plane :=
  {y | 0 ≤ cross u y * cross u v ∧ 0 ≤ cross y v * cross u v}

theorem vertexCone_swap (u v : Plane) : vertexCone v u = vertexCone u v := by
  ext y
  simp only [vertexCone, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · calc (0:ℝ) ≤ cross y u * cross v u := h2
        _ = cross u y * cross u v := by rw [cross_swap y u, cross_swap v u]; ring
    · calc (0:ℝ) ≤ cross v y * cross v u := h1
        _ = cross y v * cross u v := by rw [cross_swap v y, cross_swap v u]; ring
  · rintro ⟨h1, h2⟩
    constructor
    · calc (0:ℝ) ≤ cross y v * cross u v := h2
        _ = cross v y * cross v u := by rw [cross_swap v y, cross_swap v u]; ring
    · calc (0:ℝ) ≤ cross u y * cross u v := h1
        _ = cross y u * cross v u := by rw [cross_swap y u, cross_swap v u]; ring

theorem nonneg_of_mul_nonneg_left' {a c : ℝ} (h : 0 ≤ c * a) (hc : 0 < c) : 0 ≤ a := by
  nlinarith

theorem vertexCone_smul (u v : Plane) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    vertexCone (s • u) (t • v) = vertexCone u v := by
  have e1 : ∀ y : Plane, cross (s • u) y * cross (s • u) (t • v)
      = (s * s * t) * (cross u y * cross u v) := by
    intro y
    rw [cross_smul_left, cross_smul_left, cross_smul_right]
    ring
  have e2 : ∀ y : Plane, cross y (t • v) * cross (s • u) (t • v)
      = (s * t * t) * (cross y v * cross u v) := by
    intro y
    rw [cross_smul_right, cross_smul_left, cross_smul_right]
    ring
  have h1 : (0:ℝ) < s * s * t := by positivity
  have h2 : (0:ℝ) < s * t * t := by positivity
  ext y
  simp only [vertexCone, Set.mem_setOf_eq, e1, e2]
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨nonneg_of_mul_nonneg_left' ha h1, nonneg_of_mul_nonneg_left' hb h2⟩
  · rintro ⟨ha, hb⟩
    exact ⟨mul_nonneg h1.le ha, mul_nonneg h2.le hb⟩

theorem volume_cross_zero (u v : Plane) (hne : cross u v ≠ 0) :
    volume {y : Plane | cross u y = 0} = 0 := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply hne
    show (0:Plane) 0 * v 1 - (0:Plane) 1 * v 0 = 0
    simp
  have hsub : {y : Plane | cross u y = 0} ⊆ (Submodule.span ℝ {u} : Submodule ℝ Plane) := by
    intro y hy
    obtain ⟨τ, hτ⟩ := parallel_of_cross_eq_zero hu0 hy
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    exact ⟨τ, hτ.symm⟩
  have htop : (Submodule.span ℝ ({u} : Set Plane)) ≠ ⊤ := by
    intro htop
    have hv : v ∈ Submodule.span ℝ ({u} : Set Plane) := by
      rw [htop]; trivial
    obtain ⟨τ, hτ⟩ := Submodule.mem_span_singleton.mp hv
    apply hne
    rw [← hτ, cross_smul_right, cross_self, mul_zero]
  have hnull := MeasureTheory.Measure.addHaar_submodule (volume : Measure Plane) _ htop
  have hle : volume {y : Plane | cross u y = 0}
      ≤ volume ((Submodule.span ℝ ({u} : Set Plane) : Submodule ℝ Plane) : Set Plane) :=
    measure_mono hsub
  rw [hnull] at hle
  exact nonpos_iff_eq_zero.mp hle

theorem volume_vertexCone_unit_pos (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hpos : 0 < cross u v) :
    volume (vertexCone u v ∩ Metric.ball (0 : Plane) 1)
      = ENNReal.ofReal (angle u v / 2) := by
  set θ := angle u v with hθ
  obtain ⟨hθ0, hθπ⟩ := angle_mem_Ioo u v hu hv hpos
  
  have hopen : volume ({y : Plane | 0 < cross u y} ∩ {y : Plane | 0 < cross y v}
      ∩ Metric.ball (0 : Plane) 1) = ENNReal.ofReal (θ / 2) := by
    rw [← frame_image_wedge u v hu hv hpos,
      Measure.addHaar_image_linearMap volume (frame u (rot90 u))]
    have hdet : LinearMap.det (frame u (rot90 u)) = 1 := by
      rw [frame_det, rot90_apply0, rot90_apply1]
      have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_coords, hu]; norm_num
      linear_combination hu2
    rw [hdet]
    simp only [abs_one, ENNReal.ofReal_one, one_mul]
    exact Erdos634.E2Join.volume_wedge hθ0 hθπ
  
  have hCpos : vertexCone u v = {y : Plane | 0 ≤ cross u y ∧ 0 ≤ cross y v} := by
    ext y
    simp only [vertexCone, Set.mem_setOf_eq]
    constructor
    · rintro ⟨h1, h2⟩
      constructor
      · nlinarith [h1, hpos]
      · nlinarith [h2, hpos]
    · rintro ⟨h1, h2⟩
      exact ⟨mul_nonneg h1 hpos.le, mul_nonneg h2 hpos.le⟩
  have hsplit : vertexCone u v ∩ Metric.ball (0 : Plane) 1
      ⊆ ({y : Plane | 0 < cross u y} ∩ {y : Plane | 0 < cross y v}
          ∩ Metric.ball (0 : Plane) 1)
        ∪ ({y : Plane | cross u y = 0} ∪ {y : Plane | cross y v = 0}) := by
    rintro y ⟨hy, hyb⟩
    rw [hCpos] at hy
    obtain ⟨h1, h2⟩ := hy
    rcases h1.lt_or_eq with h1' | h1'
    · rcases h2.lt_or_eq with h2' | h2'
      · exact Or.inl ⟨⟨h1', h2'⟩, hyb⟩
      · exact Or.inr (Or.inr h2'.symm)
    · exact Or.inr (Or.inl h1'.symm)
  have hnull1 : volume {y : Plane | cross u y = 0} = 0 :=
    volume_cross_zero u v hpos.ne'
  have hnull2 : volume {y : Plane | cross y v = 0} = 0 := by
    have hvu : cross v u ≠ 0 := by
      rw [cross_swap v u]
      simpa using hpos.ne'
    have h := volume_cross_zero v u hvu
    have hEq : {y : Plane | cross y v = 0} = {y : Plane | cross v y = 0} := by
      ext y
      simp only [Set.mem_setOf_eq]
      rw [cross_swap y v]
      constructor <;> intro h' <;> linarith
    rw [hEq]
    exact h
  have hle1 : volume (vertexCone u v ∩ Metric.ball (0 : Plane) 1)
      ≤ ENNReal.ofReal (θ / 2) := by
    calc volume (vertexCone u v ∩ Metric.ball (0 : Plane) 1)
        ≤ volume (({y : Plane | 0 < cross u y} ∩ {y : Plane | 0 < cross y v}
            ∩ Metric.ball (0 : Plane) 1)
          ∪ ({y : Plane | cross u y = 0} ∪ {y : Plane | cross y v = 0})) :=
          measure_mono hsplit
      _ ≤ volume ({y : Plane | 0 < cross u y} ∩ {y : Plane | 0 < cross y v}
            ∩ Metric.ball (0 : Plane) 1)
          + volume ({y : Plane | cross u y = 0} ∪ {y : Plane | cross y v = 0}) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (θ / 2) + (volume {y : Plane | cross u y = 0}
          + volume {y : Plane | cross y v = 0}) := by
          rw [hopen]
          have hun : volume ({y : Plane | cross u y = 0} ∪ {y : Plane | cross y v = 0})
              ≤ volume {y : Plane | cross u y = 0} + volume {y : Plane | cross y v = 0} :=
            measure_union_le _ _
          exact add_le_add le_rfl hun
      _ = ENNReal.ofReal (θ / 2) := by rw [hnull1, hnull2, add_zero, add_zero]
  have hle2 : ENNReal.ofReal (θ / 2)
      ≤ volume (vertexCone u v ∩ Metric.ball (0 : Plane) 1) := by
    rw [← hopen]
    refine measure_mono ?_
    rintro y ⟨⟨h1, h2⟩, hyb⟩
    refine ⟨?_, hyb⟩
    rw [hCpos]
    exact ⟨h1.le, h2.le⟩
  exact le_antisymm hle1 hle2

theorem volume_vertexCone_unit (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : cross u v ≠ 0) :
    volume (vertexCone u v ∩ Metric.ball (0 : Plane) 1)
      = ENNReal.ofReal (angle u v / 2) := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hpos' : 0 < cross v u := by
      rw [cross_swap v u]; linarith
    rw [← vertexCone_swap, angle_comm]
    exact volume_vertexCone_unit_pos v u hv hu hpos'
  · exact volume_vertexCone_unit_pos u v hu hv hpos

theorem vertexCone_ball_smul (u v : Plane) {r : ℝ} (hr : 0 < r) :
    vertexCone u v ∩ Metric.ball (0 : Plane) r
      = r • (vertexCone u v ∩ Metric.ball (0 : Plane) 1) := by
  have hrinv : 0 < r⁻¹ := inv_pos.mpr hr
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  simp only [vertexCone, Set.mem_inter_iff, Set.mem_setOf_eq, Metric.mem_ball,
    dist_zero_right, cross_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hrinv]
  have hcl : ∀ z : Plane, cross (r⁻¹ • y) z = r⁻¹ * cross y z := fun z =>
    cross_smul_left r⁻¹ y z
  rw [hcl]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · calc (0:ℝ) ≤ r⁻¹ * (cross u y * cross u v) := by positivity
        _ = r⁻¹ * cross u y * cross u v := by ring
    · calc (0:ℝ) ≤ r⁻¹ * (cross y v * cross u v) := by positivity
        _ = r⁻¹ * cross y v * cross u v := by ring
    · calc r⁻¹ * ‖y‖ < r⁻¹ * r := mul_lt_mul_of_pos_left h3 hrinv
        _ = 1 := inv_mul_cancel₀ hr.ne'
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have h1' : 0 ≤ r * (r⁻¹ * cross u y * cross u v) := by positivity
      calc (0:ℝ) ≤ r * (r⁻¹ * cross u y * cross u v) := h1'
        _ = cross u y * cross u v := by
            field_simp
    · have h2' : 0 ≤ r * (r⁻¹ * cross y v * cross u v) := by positivity
      calc (0:ℝ) ≤ r * (r⁻¹ * cross y v * cross u v) := h2'
        _ = cross y v * cross u v := by
            field_simp
    · have := mul_lt_mul_of_pos_left h3 hr
      rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul, mul_one] at this
      exact this

theorem volume_vertexCone_ball (u v : Plane) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hne : cross u v ≠ 0) {r : ℝ} (hr : 0 < r) :
    volume (vertexCone u v ∩ Metric.ball (0 : Plane) r)
      = ENNReal.ofReal (angle u v / 2 * r ^ 2) := by
  rw [vertexCone_ball_smul u v hr, Measure.addHaar_smul,
    volume_vertexCone_unit u v hu hv hne]
  have hfr : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  rw [hfr]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ r ^ 2)]
  ring

noncomputable def Tri.edgeVec (T : Tri) (j : Fin 3) : Plane := T.pts (j + 1) - T.pts j

theorem Tri.edgeVec_ne_zero (T : Tri) (j : Fin 3) : T.edgeVec j ≠ 0 := by
  rw [Tri.edgeVec, sub_ne_zero]
  intro h
  have h1 : j + 1 = j := T.indep.injective h
  have h2 : ∀ m : Fin 3, m + 1 ≠ m := by decide
  exact h2 j h1

noncomputable def Tri.edgeVec' (T : Tri) (j : Fin 3) : Plane := T.pts (j + 2) - T.pts j

theorem Tri.edgeVec'_ne_zero (T : Tri) (j : Fin 3) : T.edgeVec' j ≠ 0 := by
  rw [Tri.edgeVec', sub_ne_zero]
  intro h
  have h1 : j + 2 = j := T.indep.injective h
  have h2 : ∀ m : Fin 3, m + 2 ≠ m := by decide
  exact h2 j h1

theorem Tri.cross_edgeVec (T : Tri) (j : Fin 3) :
    cross (T.edgeVec j) (T.edgeVec' j) = T.det := T.det_cyclic j

theorem Tri.inter_ball_eq_vertexCone (T : Tri) (j : Fin 3) :
    ∃ r > 0, T.carrier ∩ Metric.ball (T.pts j) r
      = {y : Plane | y - T.pts j ∈ vertexCone (T.edgeVec j) (T.edgeVec' j)}
        ∩ Metric.ball (T.pts j) r := by
  
  have hcont : Continuous (T.basis.coord j) := AffineMap.continuous_of_finiteDimensional _
  have hj1 : T.basis.coord j (T.pts j) = 1 := T.basis.coord_apply_eq j
  have hopen : IsOpen {y : Plane | 0 < T.basis.coord j y} :=
    isOpen_lt continuous_const hcont
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen (T.pts j) (by
    rw [Set.mem_setOf_eq, hj1]; norm_num)
  refine ⟨r, hr, ?_⟩
  
  have hfin : ∀ m : Fin 3, (m + 2) + 2 = m + 1 ∧ (m + 2) + 1 = m := by decide
  have hc2 : ∀ y : Plane, T.basis.coord (j + 2) y * T.det
      = cross (T.edgeVec j) (y - T.pts j) := fun y => T.coord_mul_det j y
  have hc1 : ∀ y : Plane, T.basis.coord (j + 1) y * T.det
      = cross (y - T.pts j) (T.edgeVec' j) := by
    intro y
    have h := T.coord_mul_det (j + 2) y
    rw [(hfin j).1, (hfin j).2] at h
    rw [h]
    have hsplit : y - T.pts (j + 2) = (y - T.pts j) - T.edgeVec' j := by
      rw [Tri.edgeVec']; abel
    have h1 : T.pts j - T.pts (j + 2) = -(T.edgeVec' j) := by
      rw [Tri.edgeVec']; abel
    rw [hsplit, cross_sub_right, h1, cross_neg_left, cross_neg_left, cross_self,
      neg_zero, sub_zero]
    rw [cross_swap (T.edgeVec' j) ((y - T.pts j))]
    ring
  have hsq : (0:ℝ) < T.det ^ 2 := by
    have := T.det_ne_zero
    positivity
  ext y
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, T.carrier_eq_nonneg_coord, vertexCone]
  constructor
  · rintro ⟨hy, hyb⟩
    refine ⟨⟨?_, ?_⟩, hyb⟩
    · rw [T.cross_edgeVec j]
      have h := hc2 y
      have hcd : cross (T.edgeVec j) (y - T.pts j) * T.det
          = T.basis.coord (j + 2) y * T.det ^ 2 := by rw [← h]; ring
      rw [hcd]
      exact mul_nonneg (hy (j + 2)) hsq.le
    · rw [T.cross_edgeVec j]
      have h := hc1 y
      have hcd : cross (y - T.pts j) (T.edgeVec' j) * T.det
          = T.basis.coord (j + 1) y * T.det ^ 2 := by rw [← h]; ring
      rw [hcd]
      exact mul_nonneg (hy (j + 1)) hsq.le
  · rintro ⟨⟨h1, h2⟩, hyb⟩
    rw [T.cross_edgeVec j] at h1 h2
    refine ⟨fun i => ?_, hyb⟩
    have hexh : ∀ m i : Fin 3, i = m ∨ i = m + 1 ∨ i = m + 2 := by decide
    rcases hexh j i with rfl | rfl | rfl
    · exact (hball hyb).le
    · have h := hc1 y
      have hcd : cross (y - T.pts j) (T.edgeVec' j) * T.det
          = T.basis.coord (j + 1) y * T.det ^ 2 := by rw [← h]; ring
      rw [hcd] at h2
      nlinarith [h2, hsq]
    · have h := hc2 y
      have hcd : cross (T.edgeVec j) (y - T.pts j) * T.det
          = T.basis.coord (j + 2) y * T.det ^ 2 := by rw [← h]; ring
      rw [hcd] at h1
      nlinarith [h1, hsq]

theorem Tri.cornerAngle_eq_angle (T : Tri) (j : Fin 3) :
    cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))
      = angle (T.edgeVec j) (T.edgeVec' j) := by
  rw [cornerAngle, EuclideanGeometry.angle, Tri.edgeVec, Tri.edgeVec']
  simp [vsub_eq_sub]

theorem Tri.volume_inter_ball_vertex (T : Tri) (j : Fin 3) :
    ∃ r > 0, ∀ r', 0 < r' → r' ≤ r →
      volume (T.carrier ∩ Metric.ball (T.pts j) r')
        = ENNReal.ofReal
            (cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) / 2 * r' ^ 2) := by
  obtain ⟨r, hr, hEq⟩ := T.inter_ball_eq_vertexCone j
  refine ⟨r, hr, fun r' hr' hle => ?_⟩
  rw [inter_ball_mono hEq hle]
  
  set u := T.edgeVec j with hudef
  set v := T.edgeVec' j with hvdef
  have hu0 : u ≠ 0 := T.edgeVec_ne_zero j
  have hv0 : v ≠ 0 := T.edgeVec'_ne_zero j
  have hun : (0:ℝ) < ‖u‖ := norm_pos_iff.mpr hu0
  have hvn : (0:ℝ) < ‖v‖ := norm_pos_iff.mpr hv0
  have hsupos : 0 < ‖u‖⁻¹ := inv_pos.mpr hun
  have hsvpos : 0 < ‖v‖⁻¹ := inv_pos.mpr hvn
  have hunorm : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsupos, inv_mul_cancel₀ hun.ne']
  have hvnorm : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hsvpos, inv_mul_cancel₀ hvn.ne']
  have hcone : vertexCone u v = vertexCone (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) :=
    (vertexCone_smul u v hsupos hsvpos).symm
  have hangle : angle (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) = angle u v := by
    rw [angle_smul_left_of_pos _ _ hsupos, angle_smul_right_of_pos _ _ hsvpos]
  have hcross : cross (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) ≠ 0 := by
    rw [cross_smul_left, cross_smul_right, T.cross_edgeVec j]
    have hd := T.det_ne_zero
    positivity
  
  have htrans : (fun z : Plane => T.pts j + z) ⁻¹'
      ({y : Plane | y - T.pts j ∈ vertexCone u v} ∩ Metric.ball (T.pts j) r')
      = vertexCone u v ∩ Metric.ball (0 : Plane) r' := by
    ext z
    simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq, Metric.mem_ball]
    rw [add_sub_cancel_left, dist_eq_norm, add_sub_cancel_left, dist_zero_right]
  calc volume ({y : Plane | y - T.pts j ∈ vertexCone u v} ∩ Metric.ball (T.pts j) r')
      = volume ((fun z : Plane => T.pts j + z) ⁻¹'
          ({y : Plane | y - T.pts j ∈ vertexCone u v} ∩ Metric.ball (T.pts j) r')) := by
        rw [measure_preimage_add]
    _ = volume (vertexCone u v ∩ Metric.ball (0 : Plane) r') := by rw [htrans]
    _ = volume (vertexCone (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) ∩ Metric.ball (0 : Plane) r') := by
        rw [← hcone]
    _ = ENNReal.ofReal (angle (‖u‖⁻¹ • u) (‖v‖⁻¹ • v) / 2 * r' ^ 2) :=
        volume_vertexCone_ball _ _ hunorm hvnorm hcross hr'
    _ = ENNReal.ofReal
          (cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) / 2 * r' ^ 2) := by
        rw [hangle, hudef, hvdef, ← T.cornerAngle_eq_angle j]

theorem volume_ball_plane (x : Plane) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball x r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [EuclideanSpace.volume_ball]
  have hcard : Fintype.card (Fin 2) = 2 := by simp
  rw [hcard]
  have hg : Real.Gamma (1 + 1) = 1 := by
    have h := Real.Gamma_add_one (s := 1) one_ne_zero
    rw [Real.Gamma_one] at h
    simpa using h
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast
  rw [show (2 : ℝ) / 2 + 1 = 1 + 1 by norm_num, hg, Real.sq_sqrt Real.pi_pos.le]
  ring

end Erdos634.Geometry
end PackMod_09_01

section PackMod_09_02
namespace Erdos634.Geometry

open MeasureTheory Set

theorem Tri.carrier_subset_halfplane (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ)
    (h : ∀ i, f (T.pts i) ≤ c) : ∀ y ∈ T.carrier, f y ≤ c := by
  intro y hy
  rw [Tri.carrier] at hy
  have hsub : convexHull ℝ (Set.range T.pts) ⊆ {z | f z ≤ c} := by
    refine convexHull_min ?_ ?_
    · rintro z ⟨i, rfl⟩
      exact h i
    · intro p hp q hq a b ha hb hab
      simp only [Set.mem_setOf_eq] at hp hq ⊢
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have habc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      have h1 : a * f p ≤ a * c := mul_le_mul_of_nonneg_left hp ha
      have h2 : b * f q ≤ b * c := mul_le_mul_of_nonneg_left hq hb
      linarith
  exact hsub hy

theorem Dissection.carrier_point_not_interior {N : ℕ} (D : Dissection N)
    {j : Fin N} {x : Plane} (hx : x ∈ (D.tile j).carrier) :
    ∀ i, i ≠ j → x ∉ interior (D.tile i).carrier := by
  intro i hij hi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hi
  obtain ⟨y₀, hy₀⟩ := (D.tile j).interior_nonempty
  by_cases hyx : y₀ ∈ Metric.ball x r
  · exact Set.disjoint_left.mp (D.interiors_disjoint hij) (hball hyx) hy₀
  · have hd : r ≤ ‖y₀ - x‖ := by
      rw [Metric.mem_ball, dist_eq_norm] at hyx
      push_neg at hyx
      exact hyx
    have hdpos : 0 < ‖y₀ - x‖ := lt_of_lt_of_le hr hd
    set t := r / (2 * ‖y₀ - x‖) with htdef
    have htpos : 0 < t := by positivity
    have htlt : t < 1 := by
      rw [htdef]
      rw [div_lt_one (by positivity)]
      linarith
    set z := x + t • (y₀ - x) with hzdef
    have hz₁ : z ∈ openSegment ℝ x y₀ := by
      rw [openSegment_eq_image' ℝ x y₀]
      exact ⟨t, ⟨htpos, htlt⟩, rfl⟩
    have hz₂ : z ∈ interior (D.tile j).carrier := by
      have hseg : openSegment ℝ y₀ x ⊆ interior (D.tile j).carrier :=
        (D.tile j).convex.openSegment_interior_closure_subset_interior hy₀
          (subset_closure hx)
      rw [openSegment_symm ℝ x y₀] at hz₁
      exact hseg hz₁
    have hz₃ : z ∈ interior (D.tile i).carrier := by
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : z - x = t • (y₀ - x) := by rw [hzdef]; abel
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
      have h2 : t * ‖y₀ - x‖ = r / 2 := by
        rw [htdef]; field_simp
      rw [h2]; linarith
    exact Set.disjoint_left.mp (D.interiors_disjoint hij) hz₃ hz₂

theorem Dissection.edge_point_not_interior {N : ℕ} (D : Dissection N)
    {j : Fin N} {k : Fin 3} {x : Plane} (hx : x ∈ (D.tile j).edge k) :
    ∀ i, x ∉ interior (D.tile i).carrier := by
  intro i hi
  by_cases hij : i = j
  · subst hij
    have hz := (D.tile i).coord_eq_zero_of_mem_edge k hx
    exact absurd hz (ne_of_gt ((D.tile i).interior_coord_pos hi (k + 2)))
  · exact D.carrier_point_not_interior ((D.tile j).edge_subset_carrier k hx) i hij hi

theorem openSegment_two_sided {u₁ u₂ x : Plane} (hx : x ∈ openSegment ℝ u₁ u₂) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, |ε| < ε₀ → x + ε • (u₂ - u₁) ∈ openSegment ℝ u₁ u₂ := by
  rw [openSegment_eq_image' ℝ u₁ u₂] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  refine ⟨min t (1 - t), lt_min ht.1 (by linarith [ht.2]), fun ε hε => ?_⟩
  rw [openSegment_eq_image' ℝ u₁ u₂]
  refine ⟨t + ε, ⟨?_, ?_⟩, ?_⟩
  · have h1 : |ε| < t := lt_of_lt_of_le hε (min_le_left _ _)
    have h2 := abs_lt.mp h1
    linarith [h2.1]
  · have h1 : |ε| < 1 - t := lt_of_lt_of_le hε (min_le_right _ _)
    have h2 := abs_lt.mp h1
    linarith [h2.2]
  · show u₁ + (t + ε) • (u₂ - u₁) = u₁ + t • (u₂ - u₁) + ε • (u₂ - u₁)
    rw [add_smul]
    abel

theorem Tri.edge_on_line (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    {x : Plane} {m : Fin 3}
    (hm : T.basis.coord m x = 0) (ho : ∀ j, j ≠ m → 0 < T.basis.coord j x)
    (hfx : f x = c) {w : Plane} (hw0 : w ≠ 0) (hfw : f w = 0)
    (hcross : cross (T.leftDir (m + 1)) w = 0) :
    f (T.pts (m + 1)) = c ∧ f (T.pts (m + 2)) = c ∧ f (T.pts m) ≠ c := by
  obtain ⟨τ, hτ⟩ := parallel_of_cross_eq_zero (T.leftDir_ne_zero (m + 1)) hcross
  have hτne : τ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hτ
    exact hw0 hτ
  have hfdir : f (T.leftDir (m + 1)) = 0 := by
    have h1 : f w = τ * f (T.leftDir (m + 1)) := by rw [hτ, map_smul, smul_eq_mul]
    rw [hfw] at h1
    rcases mul_eq_zero.mp h1.symm with h | h
    · exact absurd h hτne
    · exact h
  have hidx : (m + 1) + 1 = m + 2 := by fin_cases m <;> rfl
  have hPQ : f (T.pts (m + 2)) = f (T.pts (m + 1)) := by
    rcases T.leftDir_eq_or (m + 1) with h | h
    · have h2 := hfdir
      rw [h, hidx, map_sub] at h2
      linarith
    · have h2 := hfdir
      rw [h, hidx, map_neg, map_sub] at h2
      linarith
  have hxe := T.mem_edge_of_coord_zero hm ho
  rw [Tri.edge, hidx] at hxe
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hxe
  have hfP : f (T.pts (m + 1)) = c := by
    have h1 : a * f (T.pts (m + 1)) + b * f (T.pts (m + 2)) = c := by
      rw [← hfx, ← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rw [hPQ] at h1
    have h2 : (a + b) * f (T.pts (m + 1)) = c := by rw [add_mul]; linarith
    rw [hab, one_mul] at h2
    exact h2
  have hfQ : f (T.pts (m + 2)) = c := by rw [hPQ, hfP]
  refine ⟨hfP, hfQ, fun hfm => ?_⟩
  have hall : ∀ i, f (T.pts i) = c := by
    intro i
    have h3 : ∀ i m : Fin 3, i = m ∨ i = m + 1 ∨ i = m + 2 := by decide
    rcases h3 i m with rfl | rfl | rfl
    · exact hfm
    · exact hfP
    · exact hfQ
  exact two_vertices_on_line T f c hf hall

open Classical in

noncomputable def Dissection.lineChain {N : ℕ} (D : Dissection N)
    (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) : Finset (Fin N × Fin 3) :=
  Finset.univ.filter fun e =>
    f ((D.tile e.1).pts e.2) = c ∧ f ((D.tile e.1).pts (e.2 + 1)) = c
      ∧ ∀ i, f ((D.tile e.1).pts i) ≤ c

theorem Dissection.mem_lineChain {N : ℕ} {D : Dissection N} {f : Plane →ₗ[ℝ] ℝ} {c : ℝ}
    {e : Fin N × Fin 3} :
    e ∈ D.lineChain f c ↔
      f ((D.tile e.1).pts e.2) = c ∧ f ((D.tile e.1).pts (e.2 + 1)) = c
        ∧ ∀ i, f ((D.tile e.1).pts i) ≤ c := by
  classical
  simp [Dissection.lineChain]

theorem Dissection.lineChain_edge_subset {N : ℕ} (D : Dissection N)
    {f : Plane →ₗ[ℝ] ℝ} {c : ℝ} {e : Fin N × Fin 3} (he : e ∈ D.lineChain f c) :
    ∀ y ∈ (D.tile e.1).edge e.2, f y = c := by
  obtain ⟨h1, h2, -⟩ := Dissection.mem_lineChain.mp he
  intro y hy
  rw [Tri.edge] at hy
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hy
  rw [← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1, h2,
    ← add_mul, hab, one_mul]

theorem Dissection.wall_cover {N : ℕ} (D : Dissection N)
    (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0) {u₁ u₂ : Plane} (hu : u₁ ≠ u₂)
    (hS : segment ℝ u₁ u₂ ⊆ {y | f y = c})
    (hint : openSegment ℝ u₁ u₂ ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ u₁ u₂, ∀ i, y ∉ interior (D.tile i).carrier)
    {x : Plane} (hx : x ∈ openSegment ℝ u₁ u₂) (hxv : x ∉ D.vertexSet) :
    ∃ e ∈ D.lineChain f c, x ∈ (D.tile e.1).edge e.2 := by
  classical
  have hnv := D.notMem_vertexSet hxv
  have hxint : x ∈ interior D.target.carrier := hint hx
  have hxtar : x ∈ D.target.carrier := interior_subset hxint
  have hfx : f x = c := hS (openSegment_subset_segment ℝ u₁ u₂ hx)
  have hw0 : u₂ - u₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hu)
  have hfw : f (u₂ - u₁) = 0 := by
    have h1 : f u₁ = c := hS (left_mem_segment ℝ u₁ u₂)
    have h2 : f u₂ = c := hS (right_mem_segment ℝ u₁ u₂)
    rw [map_sub, h1, h2, sub_self]
  obtain ⟨j₀, hj₀⟩ : ∃ j, x ∈ (D.tile j).carrier := by
    have h1 := hxtar
    rw [← D.covers] at h1
    exact Set.mem_iUnion.mp h1
  rcases (D.tile j₀).classify (hnv j₀) with hpos | ⟨m₀, hm₀, ho₀⟩ | ⟨m₀, hneg⟩
  · obtain ⟨r, hr, hsub'⟩ := (D.tile j₀).ball_subset_of_pos hpos
    exact absurd (mem_interior.mpr ⟨Metric.ball x r, hsub', Metric.isOpen_ball,
      Metric.mem_ball_self hr⟩) (hwall x hx j₀)
  · 
    have hcr : cross ((D.tile j₀).leftDir (m₀ + 1)) (u₂ - u₁) = 0 := by
      by_contra hc
      obtain ⟨ε₀, hε₀, hmove⟩ := openSegment_two_sided hx
      rcases lt_or_gt_of_ne hc with hneg' | hpos'
      · have hpos'' : 0 < cross ((D.tile j₀).leftDir (m₀ + 1)) (-(u₂ - u₁)) := by
          rw [← neg_one_smul ℝ (u₂ - u₁), cross_smul_right]
          linarith
        obtain ⟨ε₁, hε₁, hpush⟩ := (D.tile j₀).mem_interior_of_cross_pos hm₀ ho₀ hpos''
        set ε := min ε₀ ε₁ / 2 with hεdef
        have hεpos : 0 < ε := by
          rw [hεdef]; have := lt_min hε₀ hε₁; linarith
        have hlt₁ : ε < ε₁ := by
          rw [hεdef]
          have h2 := min_le_right ε₀ ε₁
          have := lt_min hε₀ hε₁
          linarith
        have hlt₀ : ε < ε₀ := by
          rw [hεdef]
          have h2 := min_le_left ε₀ ε₁
          have := lt_min hε₀ hε₁
          linarith
        have h1 : x + ε • -(u₂ - u₁) ∈ interior (D.tile j₀).carrier := hpush ε hεpos hlt₁
        have h2 : x + ε • -(u₂ - u₁) ∈ openSegment ℝ u₁ u₂ := by
          have h3 : x + ε • -(u₂ - u₁) = x + (-ε) • (u₂ - u₁) := by
            rw [smul_neg, neg_smul]
          rw [h3]
          apply hmove
          rw [abs_neg, abs_of_pos hεpos]
          exact hlt₀
        exact absurd h1 (hwall _ h2 j₀)
      · obtain ⟨ε₁, hε₁, hpush⟩ := (D.tile j₀).mem_interior_of_cross_pos hm₀ ho₀ hpos'
        set ε := min ε₀ ε₁ / 2 with hεdef
        have hεpos : 0 < ε := by
          rw [hεdef]; have := lt_min hε₀ hε₁; linarith
        have hlt₁ : ε < ε₁ := by
          rw [hεdef]
          have h2 := min_le_right ε₀ ε₁
          have := lt_min hε₀ hε₁
          linarith
        have hlt₀ : ε < ε₀ := by
          rw [hεdef]
          have h2 := min_le_left ε₀ ε₁
          have := lt_min hε₀ hε₁
          linarith
        have h1 : x + ε • (u₂ - u₁) ∈ interior (D.tile j₀).carrier := hpush ε hεpos hlt₁
        have h2 : x + ε • (u₂ - u₁) ∈ openSegment ℝ u₁ u₂ := by
          apply hmove
          rw [abs_of_pos hεpos]
          exact hlt₀
        exact absurd h1 (hwall _ h2 j₀)
    obtain ⟨hfP, hfQ, hfm⟩ := (D.tile j₀).edge_on_line f c hf hm₀ ho₀ hfx hw0 hfw hcr
    have hxe : x ∈ (D.tile j₀).edge (m₀ + 1) := (D.tile j₀).mem_edge_of_coord_zero hm₀ ho₀
    have hidx : ∀ m : Fin 3, (m + 1) + 1 = m + 2 := by decide
    have h3 : ∀ i m : Fin 3, i = m ∨ i = m + 1 ∨ i = m + 2 := by decide
    rcases lt_or_gt_of_ne hfm with hlt | hgt
    · refine ⟨(j₀, m₀ + 1), ?_, hxe⟩
      rw [Dissection.mem_lineChain]
      refine ⟨hfP, by rw [hidx m₀]; exact hfQ, ?_⟩
      intro i
      rcases h3 i m₀ with rfl | rfl | rfl
      · exact hlt.le
      · exact hfP.le
      · exact hfQ.le
    · 
      have hN := D.pos
      obtain ⟨R, hR, hRt'⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
      have hRt : Metric.ball x R ⊆ D.target.carrier := hRt'.trans interior_subset
      obtain ⟨j₁, hne, hOn⟩ := D.second_tile_at_edge_point hN hnv hR hRt ⟨m₀, hm₀, ho₀⟩
      obtain ⟨m₁, hm₁, ho₁⟩ := hOn
      obtain ⟨c₀, hc₀neg, hc₀⟩ := D.leftDir_antiparallel (Ne.symm hne) hm₀ ho₀ hm₁ ho₁
      have hcr₁ : cross ((D.tile j₁).leftDir (m₁ + 1)) (u₂ - u₁) = 0 := by
        rw [hc₀, cross_smul_left, hcr, mul_zero]
      obtain ⟨hfP₁, hfQ₁, hfm₁⟩ := (D.tile j₁).edge_on_line f c hf hm₁ ho₁ hfx hw0 hfw hcr₁
      have hxe₁ : x ∈ (D.tile j₁).edge (m₁ + 1) := (D.tile j₁).mem_edge_of_coord_zero hm₁ ho₁
      rcases lt_or_gt_of_ne hfm₁ with hlt₁ | hgt₁
      · refine ⟨(j₁, m₁ + 1), ?_, hxe₁⟩
        rw [Dissection.mem_lineChain]
        refine ⟨hfP₁, by rw [hidx m₁]; exact hfQ₁, ?_⟩
        intro i
        rcases h3 i m₁ with rfl | rfl | rfl
        · exact hlt₁.le
        · exact hfP₁.le
        · exact hfQ₁.le
      · 
        exfalso
        have hle₀ : ∀ y ∈ (D.tile j₀).carrier, (-f) y ≤ -c := by
          apply (D.tile j₀).carrier_subset_halfplane
          intro i
          simp only [LinearMap.neg_apply]
          rcases h3 i m₀ with rfl | rfl | rfl
          · linarith
          · linarith [hfP.le, hfP.ge]
          · linarith [hfQ.le, hfQ.ge]
        have hle₁ : ∀ y ∈ (D.tile j₁).carrier, (-f) y ≤ -c := by
          apply (D.tile j₁).carrier_subset_halfplane
          intro i
          simp only [LinearMap.neg_apply]
          rcases h3 i m₁ with rfl | rfl | rfl
          · linarith
          · linarith [hfP₁.le, hfP₁.ge]
          · linarith [hfQ₁.le, hfQ₁.ge]
        have hfx' : (-f) x = -c := by
          simp only [LinearMap.neg_apply, hfx]
        have hf' : (-f : Plane →ₗ[ℝ] ℝ) ≠ 0 := fun h => hf (neg_eq_zero.mp h)
        exact D.no_second_tile_same_side (Ne.symm hne) (-f) (-c) hf' hle₀ hle₁ hfx'
          hm₀ ho₀ hm₁ ho₁
  · rw [(D.tile j₀).carrier_eq_nonneg_coord] at hj₀
    exact absurd (hj₀ m₀) (not_le.mpr hneg)

theorem Dissection.wall_partition {N : ℕ} (D : Dissection N)
    (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0) {u₁ u₂ : Plane} (hu : u₁ ≠ u₂)
    (hS : segment ℝ u₁ u₂ ⊆ {y | f y = c})
    (hint : openSegment ℝ u₁ u₂ ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ u₁ u₂, ∀ i, y ∉ interior (D.tile i).carrier) :
    ∑ e ∈ D.lineChain f c,
        (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane)
          ((D.tile e.1).edge e.2 ∩ segment ℝ u₁ u₂)
      = (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane) (segment ℝ u₁ u₂) := by
  classical
  have hclseg : IsClosed (segment ℝ u₁ u₂) := by
    rw [segment_eq_image ℝ u₁ u₂]
    exact (isCompact_Icc.image (by fun_prop)).isClosed
  apply sum_hausdorff_of_partition (D.lineChain f c)
    (fun e => (D.tile e.1).edge e.2 ∩ segment ℝ u₁ u₂) (segment ℝ u₁ u₂)
    (D.vertexSet ∪ {u₁, u₂})
    (D.vertexSet_finite.union ((Set.finite_singleton u₂).insert u₁))
  · exact fun e _ => (((D.tile e.1).isClosed_edge e.2).inter hclseg).measurableSet
  · intro e₁ h₁ e₂ h₂ hne
    have hsub : ((D.tile e₁.1).edge e₁.2 ∩ segment ℝ u₁ u₂)
        ∩ ((D.tile e₂.1).edge e₂.2 ∩ segment ℝ u₁ u₂)
        ⊆ (D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2 :=
      fun y hy => ⟨hy.1.1, hy.2.1⟩
    refine Set.Subsingleton.anti ?_ hsub
    obtain ⟨hP₁, hQ₁, hle₁⟩ := Dissection.mem_lineChain.mp h₁
    obtain ⟨hP₂, hQ₂, hle₂⟩ := Dissection.mem_lineChain.mp h₂
    exact D.sameside_edges_subsingleton f c hf hne
      ((D.tile e₁.1).carrier_subset_halfplane f c hle₁)
      ((D.tile e₂.1).carrier_subset_halfplane f c hle₂)
      (D.lineChain_edge_subset h₁) (D.lineChain_edge_subset h₂)
  · exact fun e _ => Set.inter_subset_right
  · intro y hy
    obtain ⟨hyS, hyF⟩ := hy
    rw [Set.mem_union, not_or] at hyF
    obtain ⟨hyv, hyends⟩ := hyF
    have hy1 : u₁ ≠ y := fun h => hyends (by rw [← h]; exact Set.mem_insert _ _)
    have hy2 : u₂ ≠ y := fun h => hyends (by rw [← h]; simp)
    have hyopen : y ∈ openSegment ℝ u₁ u₂ :=
      mem_openSegment_of_ne_left_right hy1 hy2 hyS
    obtain ⟨e, he, hye⟩ := D.wall_cover f c hf hu hS hint hwall hyopen hyv
    exact Set.mem_iUnion₂.mpr ⟨e, he, hye, hyS⟩

theorem Dissection.wall_two_sided {N : ℕ} (D : Dissection N)
    (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0) {u₁ u₂ : Plane} (hu : u₁ ≠ u₂)
    (hS : segment ℝ u₁ u₂ ⊆ {y | f y = c})
    (hint : openSegment ℝ u₁ u₂ ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ u₁ u₂, ∀ i, y ∉ interior (D.tile i).carrier) :
    (∑ e ∈ D.lineChain f c,
        (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane)
          ((D.tile e.1).edge e.2 ∩ segment ℝ u₁ u₂)
      = (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane) (segment ℝ u₁ u₂))
    ∧ (∑ e ∈ D.lineChain (-f) (-c),
        (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane)
          ((D.tile e.1).edge e.2 ∩ segment ℝ u₁ u₂)
      = (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane) (segment ℝ u₁ u₂)) := by
  refine ⟨D.wall_partition f c hf hu hS hint hwall, ?_⟩
  refine D.wall_partition (-f) (-c) (fun h => hf (neg_eq_zero.mp h)) hu ?_ hint hwall
  intro y hy
  have h1 := hS hy
  simp only [Set.mem_setOf_eq] at h1 ⊢
  simp [h1]

theorem Tri.edge_line (T : Tri) (k : Fin 3) :
    ∃ (f : Plane →ₗ[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ ∀ y ∈ T.edge k, f y = c := by
  have hne : T.pts (k + 1) - T.pts k ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have h1 : k + 1 = k := T.indep.injective h
    have h2 : ∀ m : Fin 3, m + 1 ≠ m := by decide
    exact h2 k h1
  refine ⟨crossL (T.pts (k + 1) - T.pts k),
    cross (T.pts (k + 1) - T.pts k) (T.pts k), crossL_ne_zero hne, ?_⟩
  intro y hy
  rw [Tri.edge] at hy
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hy
  have hPP' : cross (T.pts (k + 1) - T.pts k) (T.pts (k + 1))
      = cross (T.pts (k + 1) - T.pts k) (T.pts k) := by
    have h1 : cross (T.pts (k + 1) - T.pts k) (T.pts (k + 1) - T.pts k) = 0 := cross_self _
    rw [cross_sub_right] at h1
    linarith
  rw [crossL_apply, ← hcomb, cross_add_right, cross_smul_right, cross_smul_right, hPP',
    ← add_mul, hab, one_mul]

theorem Dissection.edge_two_sided {N : ℕ} (D : Dissection N) (j : Fin N) (k : Fin 3)
    (hint : openSegment ℝ ((D.tile j).pts k) ((D.tile j).pts (k + 1))
      ⊆ interior D.target.carrier) :
    ∃ (f : Plane →ₗ[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ (∀ y ∈ (D.tile j).edge k, f y = c) ∧
      (∑ e ∈ D.lineChain f c,
          (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane)
            ((D.tile e.1).edge e.2 ∩ (D.tile j).edge k)
        = (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane) ((D.tile j).edge k))
      ∧ (∑ e ∈ D.lineChain (-f) (-c),
          (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane)
            ((D.tile e.1).edge e.2 ∩ (D.tile j).edge k)
        = (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane) ((D.tile j).edge k)) := by
  obtain ⟨f, c, hf, hline⟩ := (D.tile j).edge_line k
  have hu : (D.tile j).pts k ≠ (D.tile j).pts (k + 1) := by
    intro h
    have h1 : k = k + 1 := (D.tile j).indep.injective h
    have h2 : ∀ m : Fin 3, m ≠ m + 1 := by decide
    exact h2 k h1
  have hS : segment ℝ ((D.tile j).pts k) ((D.tile j).pts (k + 1)) ⊆ {y | f y = c} := by
    intro y hy
    exact hline y hy
  have hwall : ∀ y ∈ openSegment ℝ ((D.tile j).pts k) ((D.tile j).pts (k + 1)),
      ∀ i, y ∉ interior (D.tile i).carrier := by
    intro y hy
    exact D.edge_point_not_interior
      (openSegment_subset_segment ℝ _ _ hy : y ∈ (D.tile j).edge k)
  obtain ⟨h₁, h₂⟩ := D.wall_two_sided f c hf hu hS hint hwall
  exact ⟨f, c, hf, hline, h₁, h₂⟩

end Erdos634.Geometry
end PackMod_09_02

section PackMod_09_03
open scoped BigOperators

namespace Erdos634.LemmaF

open Erdos634.LemmaS Erdos634.LemmaKStar

def Similar (a : Fin 3 → ℕ) (f : Fin 3 → Fin 3 → ℕ) : Prop :=
  ∀ x : ℕ, ∑ j, (if uu a f j = x then 1 else 0 : ℕ) = ∑ i, (if a i = x then 1 else 0 : ℕ)

def HalfIso (n : ℕ) (a : Fin 3 → ℕ) (f : Fin 3 → Fin 3 → ℕ) : Prop :=
  ∃ k l : Fin 3, 2 * a k = n ∧ l ≠ k ∧
    ∃ j₁ j₂ : Fin 3, j₁ ≠ j₂ ∧ uu a f j₁ = a l ∧ uu a f j₂ = a l

def RightIso (n : ℕ) (a : Fin 3 → ℕ) : Prop := (∃ k, 2 * a k = n) ∧ ∃ i, 4 * a i = n

variable {n : ℕ} {a : Fin 3 → ℕ} {f : Fin 3 → Fin 3 → ℕ}

theorem cover : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ l, l = i ∨ l = j ∨ l = k := by
  decide

theorem sum3 {M : Type*} [AddCommMonoid M] (g : Fin 3 → M) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : ∑ l, g l = g i + g j + g k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_three] <;> abel

theorem inv_of_mem {e : Fin 3 → ℚ} (he : e ∈ trivSpace n a) (c : Fin 3 → ℚ)
    (hc1 : ∀ i j, a i = a j → c i = c j) (hc2 : ∀ k, 2 * a k = n → c k = 0) :
    ∑ i, e i * c i = 0 := by
  unfold trivSpace at he
  induction he using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨i, j, _, hij, rfl⟩ | ⟨k, hk, rfl⟩
    · simp [sub_mul, Finset.sum_sub_distrib, Pi.single_apply, hc1 i j hij]
    · simp [Pi.single_apply, hc2 k hk]
  | zero => simp
  | add x y _ _ hx hy => simp [add_mul, Finset.sum_add_distrib, hx, hy]
  | smul r x _ hx => simp [mul_assoc, ← Finset.mul_sum, hx]

theorem ev_zero {e : Fin 3 → ℚ} (he : e ∈ trivSpace n a) (i : Fin 3)
    (hlone : ∀ q, q ≠ i → a q ≠ a i) (hnr : 2 * a i ≠ n) : e i = 0 := by
  have h := inv_of_mem he (fun p => if p = i then 1 else 0)
    (fun p q hpq => by
      by_cases hp : p = i <;> by_cases hq : q = i <;> simp only [hp, hq, if_true, if_false]
      · subst hp; exact absurd hpq.symm (hlone q hq)
      · subst hq; exact absurd hpq (hlone p hp))
    (fun k hk => by
      by_cases h : k = i
      · subst h; exact absurd hk hnr
      · simp [h])
  simpa using h

theorem ev_eq (l : Fin 3) :
    ev f l = (FF f l : ℚ) - 1 - ((FF f 0 : ℚ) - 1 + ((FF f 1 : ℚ) - 1) + ((FF f 2 : ℚ) - 1)) := by
  simp [ev, dv, δ, Fin.sum_univ_three]; ring

theorem row_ne (hf : ∀ j, f j ≠ 0) (j : Fin 3) : 1 ≤ ∑ i, f j i := by
  by_contra h
  apply hf j
  funext i
  have h0 : ∑ i, f j i = 0 := by omega
  exact (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ _)

theorem mass_eq (f : Fin 3 → Fin 3 → ℕ) : ∑ i, FF f i = ∑ j, ∑ i, f j i := by
  simp only [FF]; exact Finset.sum_comm

theorem mass_ge (hf : ∀ j, f j ≠ 0) : 3 ≤ ∑ i, FF f i := by
  rw [mass_eq, Fin.sum_univ_three]
  have := row_ne hf 0; have := row_ne hf 1; have := row_ne hf 2
  omega

theorem row_count (r : Fin 3 → ℕ) (hr : ∑ i, r i = 1) (x : ℕ) :
    (if ∑ i, r i * a i = x then 1 else 0 : ℕ) = ∑ i, r i * (if a i = x then 1 else 0) := by
  simp only [Fin.sum_univ_three] at *
  have : (r 0 = 1 ∧ r 1 = 0 ∧ r 2 = 0) ∨ (r 0 = 0 ∧ r 1 = 1 ∧ r 2 = 0) ∨
      (r 0 = 0 ∧ r 1 = 0 ∧ r 2 = 1) := by omega
  rcases this with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ <;> simp [h0, h1, h2]

theorem count_mass3 (hf : ∀ j, f j ≠ 0) (hM : ∑ i, FF f i = 3) (x : ℕ) :
    ∑ j, (if uu a f j = x then 1 else 0 : ℕ) = ∑ i, FF f i * (if a i = x then 1 else 0) := by
  rw [mass_eq, Fin.sum_univ_three] at hM
  have h0 := row_ne hf 0; have h1 := row_ne hf 1; have h2 := row_ne hf 2
  have hr : ∑ i, f 0 i = 1 ∧ ∑ i, f 1 i = 1 ∧ ∑ i, f 2 i = 1 := by omega
  have hrow : ∀ j, ∑ i, f j i = 1 := by
    intro j; fin_cases j
    exacts [hr.1, hr.2.1, hr.2.2]
  calc ∑ j, (if uu a f j = x then 1 else 0 : ℕ)
      = ∑ j, ∑ i, f j i * (if a i = x then 1 else 0) :=
        Finset.sum_congr rfl fun j _ => row_count (f j) (hrow j) x
    _ = ∑ i, FF f i * (if a i = x then 1 else 0) := by
        rw [Finset.sum_comm]; simp only [FF, Finset.sum_mul]

theorem nonright_branch (hf : ∀ j, f j ≠ 0) (hR : ∀ k, 2 * a k ≠ n)
    (he : ev f ∈ trivSpace n a) : Similar a f := by
  have h1 := inv_of_mem he (fun _ => 1) (fun _ _ _ => rfl) (fun k hk => absurd hk (hR k))
  simp only [Fin.sum_univ_three, ev_eq, mul_one] at h1
  have hM : (FF f 0 : ℚ) + FF f 1 + FF f 2 = 3 := by linarith
  have hM' : ∑ i, FF f i = 3 := by rw [Fin.sum_univ_three]; exact_mod_cast hM
  intro x
  rw [count_mass3 hf hM' x]
  have h2 := inv_of_mem he (fun i => if a i = x then 1 else 0)
    (fun i j hij => by simp [hij]) (fun k hk => absurd hk (hR k))
  simp only [Fin.sum_univ_three, ev_eq] at h2
  simp only [Fin.sum_univ_three]
  by_cases h0 : a 0 = x <;> by_cases h1' : a 1 = x <;> by_cases h2' : a 2 = x <;>
    simp [h0, h1', h2'] at h2 ⊢ <;> (qify; linarith)

theorem right_core (x0 x1 x2 y0 y1 y2 A B : ℕ)
    (hx : x0 + x1 + x2 = 2) (hy : y0 + y1 + y2 = 2)
    (h0 : 1 ≤ x0 + y0) (h1 : 1 ≤ x1 + y1) (h2 : 1 ≤ x2 + y2) :
    (∀ z : ℕ, (if x0 * A + y0 * B = z then 1 else 0 : ℕ) + (if x1 * A + y1 * B = z then 1 else 0)
        + (if x2 * A + y2 * B = z then 1 else 0) =
        (if A = z then 1 else 0) + (if B = z then 1 else 0) + (if A + B = z then 1 else 0)) ∨
    ((x0 * A + y0 * B = B ∧ x1 * A + y1 * B = B) ∨ (x0 * A + y0 * B = B ∧ x2 * A + y2 * B = B) ∨
      (x1 * A + y1 * B = B ∧ x2 * A + y2 * B = B)) ∨
    ((x0 * A + y0 * B = A ∧ x1 * A + y1 * B = A) ∨ (x0 * A + y0 * B = A ∧ x2 * A + y2 * B = A) ∨
      (x1 * A + y1 * B = A ∧ x2 * A + y2 * B = A)) := by
  have : x0 ≤ 2 := by omega
  have : x1 ≤ 2 := by omega
  have : x2 ≤ 2 := by omega
  have : y0 ≤ 2 := by omega
  have : y1 ≤ 2 := by omega
  have : y2 ≤ 2 := by omega
  interval_cases x0 <;> interval_cases x1 <;> interval_cases x2 <;> try omega
  all_goals (interval_cases y0 <;> interval_cases y1 <;> interval_cases y2 <;> try omega)
  all_goals first
    | (left; intro z; (try simp only [zero_mul, one_mul, zero_add, add_zero]);
        (try (split_ifs <;> omega)); done)
    | (right; left; simp; done)
    | (right; right; simp; done)

theorem right_case {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hk : 2 * a k = n) (hrel : a i + a j = a k) (hf : ∀ j, f j ≠ 0)
    (hFk : FF f k = 0) (hFi : FF f i = 2) (hFj : FF f j = 2) : Similar a f ∨ HalfIso n a f := by
  have hz : ∀ r, f r k = 0 := fun r =>
    (Finset.sum_eq_zero_iff.mp hFk) r (Finset.mem_univ _)
  have hu : ∀ r, uu a f r = f r i * a i + f r j * a j := by
    intro r
    simp only [uu]
    rw [sum3 (fun l => f r l * a l) hij hik hjk, hz r]
    simp
  have hx : f 0 i + f 1 i + f 2 i = 2 := by
    have := hFi; simp only [FF, Fin.sum_univ_three] at this; exact this
  have hy : f 0 j + f 1 j + f 2 j = 2 := by
    have := hFj; simp only [FF, Fin.sum_univ_three] at this; exact this
  have hne : ∀ r, 1 ≤ f r i + f r j := by
    intro r
    have := row_ne hf r
    rw [sum3 (fun l => f r l) hij hik hjk, hz r] at this
    simpa using this
  rcases right_core (f 0 i) (f 1 i) (f 2 i) (f 0 j) (f 1 j) (f 2 j) (a i) (a j) hx hy
    (hne 0) (hne 1) (hne 2) with h | h | h
  · left
    intro z
    rw [Fin.sum_univ_three, hu 0, hu 1, hu 2, sum3 (fun l => if a l = z then 1 else 0) hij hik hjk,
      ← hrel]
    exact h z
  · right
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨k, j, hk, hjk, 0, 1, by decide, by rw [hu]; exact h1, by rw [hu]; exact h2⟩
    · exact ⟨k, j, hk, hjk, 0, 2, by decide, by rw [hu]; exact h1, by rw [hu]; exact h2⟩
    · exact ⟨k, j, hk, hjk, 1, 2, by decide, by rw [hu]; exact h1, by rw [hu]; exact h2⟩
  · right
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨k, i, hk, hik, 0, 1, by decide, by rw [hu]; exact h1, by rw [hu]; exact h2⟩
    · exact ⟨k, i, hk, hik, 0, 2, by decide, by rw [hu]; exact h1, by rw [hu]; exact h2⟩
    · exact ⟨k, i, hk, hik, 1, 2, by decide, by rw [hu]; exact h1, by rw [hu]; exact h2⟩

theorem right_branch {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hpos : ∀ i, 1 ≤ a i) (hsum : ∑ i, a i = n) (hf : ∀ j, f j ≠ 0)
    (hk : 2 * a k = n) (hRI : ¬ RightIso n a) (he : ev f ∈ trivSpace n a) :
    Similar a f ∨ HalfIso n a f := by
  have hs := hsum
  rw [sum3 a hij hik hjk] at hs
  have hrel : a i + a j = a k := by omega
  have hpi := hpos i; have hpj := hpos j
  have hij' : a i ≠ a j := fun h => hRI ⟨⟨k, hk⟩, ⟨i, by omega⟩⟩
  have hei : ev f i = 0 := ev_zero he i (fun q hq => by
      rcases cover i j k hij hik hjk q with rfl | rfl | rfl
      · exact absurd rfl hq
      · exact fun h => hij' h.symm
      · omega) (by omega)
  have hej : ev f j = 0 := ev_zero he j (fun q hq => by
      rcases cover i j k hij hik hjk q with rfl | rfl | rfl
      · exact hij'
      · exact absurd rfl hq
      · omega) (by omega)
  have hδ : ∀ l, ev f l = (FF f l : ℚ) - 1 - ((FF f i : ℚ) - 1 + ((FF f j : ℚ) - 1) + ((FF f k : ℚ) - 1)) := by
    intro l; simp only [ev, dv, δ]; rw [sum3 (fun l => (FF f l : ℚ) - 1) hij hik hjk]
  rw [hδ] at hei hej
  have e1 : (FF f i : ℚ) = FF f j := by linarith
  have e2 : (FF f i : ℚ) + FF f k = 2 := by linarith
  have n1 : FF f i = FF f j := by exact_mod_cast e1
  have n2 : FF f i + FF f k = 2 := by exact_mod_cast e2
  have hm := mass_ge hf
  rw [sum3 (FF f) hij hik hjk] at hm
  by_cases h2 : FF f i = 2
  · exact right_case hij hik hjk hk hrel hf (by omega) h2 (by omega)
  · 
    left
    have hall : ∀ l, FF f l = 1 := by
      intro l; rcases cover i j k hij hik hjk l with rfl | rfl | rfl <;> omega
    have hM : ∑ l, FF f l = 3 := by simp [hall]
    intro x
    rw [count_mass3 hf hM x]
    simp [hall]

theorem lemmaF (hpos : ∀ i, 1 ≤ a i) (hsum : ∑ i, a i = n) (hf : ∀ j, f j ≠ 0)
    (hRI : ¬ RightIso n a) (he : ev f ∈ trivSpace n a) : Similar a f ∨ HalfIso n a f := by
  by_cases hR : ∃ k, 2 * a k = n
  · obtain ⟨k, hk⟩ := hR
    fin_cases k
    · exact right_branch (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
        hpos hsum hf hk hRI he
    · exact right_branch (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)
        hpos hsum hf hk hRI he
    · exact right_branch (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
        hpos hsum hf hk hRI he
  · push Not at hR
    exact Or.inl (nonright_branch hf hR he)

theorem rightIso_similar (hpos : ∀ i, 1 ≤ a i) (hsum : ∑ i, a i = n) (hf : ∀ j, f j ≠ 0)
    (hu : ∑ j, uu a f j = n) (hRI : RightIso n a) : Similar a f := by
  obtain ⟨⟨k, hk⟩, ⟨i, hi⟩⟩ := hRI
  obtain ⟨t, rfl⟩ : ∃ t, n = 4 * t := ⟨a i, hi.symm⟩
  have ht : ∀ l, a l = t ∨ a l = 2 * t := by
    rw [Fin.sum_univ_three] at hsum
    intro l
    fin_cases i <;> fin_cases k <;> fin_cases l <;> simp at hi hk ⊢ <;> omega
  have htp : 1 ≤ t := by have := hpos i; omega
  
  have hc : ∀ r, ∃ c, uu a f r = t * c ∧ 1 ≤ c := by
    intro r
    have hdvd : t ∣ uu a f r := Finset.dvd_sum fun l _ => by
      rcases ht l with h | h <;> rw [h]
      · exact Dvd.intro_left _ rfl
      · exact Dvd.dvd.mul_left (Dvd.intro_left 2 rfl) _
    have hge : t * ∑ l, f r l ≤ uu a f r := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => by
        rcases ht l with h | h <;> rw [h] <;> nlinarith
    obtain ⟨c, hc⟩ := hdvd
    refine ⟨c, hc, ?_⟩
    have := row_ne hf r
    have h2 : t * 1 ≤ t * c := by nlinarith
    exact Nat.le_of_mul_le_mul_left h2 htp
  obtain ⟨c0, hc0, p0⟩ := hc 0
  obtain ⟨c1, hc1, p1⟩ := hc 1
  obtain ⟨c2, hc2, p2⟩ := hc 2
  rw [Fin.sum_univ_three, hc0, hc1, hc2, ← mul_add, ← mul_add] at hu
  have hcs : c0 + c1 + c2 = 4 := by
    have : t * (c0 + c1 + c2) = t * 4 := by rw [hu]; ring
    exact Nat.eq_of_mul_eq_mul_left htp this
  intro x
  rw [Fin.sum_univ_three, Fin.sum_univ_three, hc0, hc1, hc2]
  rw [Fin.sum_univ_three] at hsum
  
  have hshape : (a 0 = t ∧ a 1 = t ∧ a 2 = 2 * t) ∨ (a 0 = t ∧ a 1 = 2 * t ∧ a 2 = t) ∨
      (a 0 = 2 * t ∧ a 1 = t ∧ a 2 = t) := by
    rcases ht 0 with h0 | h0 <;> rcases ht 1 with h1 | h1 <;> rcases ht 2 with h2 | h2 <;> omega
  have hcases : (c0 = 1 ∧ c1 = 1 ∧ c2 = 2) ∨ (c0 = 1 ∧ c1 = 2 ∧ c2 = 1) ∨
      (c0 = 2 ∧ c1 = 1 ∧ c2 = 1) := by omega
  rcases hshape with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ <;>
  rcases hcases with ⟨d0, d1, d2⟩ | ⟨d0, d1, d2⟩ | ⟨d0, d1, d2⟩ <;>
    (rw [e0, e1, e2, d0, d1, d2]; split_ifs <;> omega)

theorem lemmaF_all (hpos : ∀ i, 1 ≤ a i) (hsum : ∑ i, a i = n) (hf : ∀ j, f j ≠ 0)
    (hu : ∑ j, uu a f j = n) (he : ev f ∈ trivSpace n a) : Similar a f ∨ HalfIso n a f := by
  by_cases hRI : RightIso n a
  · exact Or.inl (rightIso_similar hpos hsum hf hu hRI)
  · exact lemmaF hpos hsum hf hRI he

theorem not_rightIso_of_prime {p : ℕ} (hp7 : 7 ≤ p) (hpn : p ∣ n)
    (hsum : ∑ i, a i = n)
    (hgcd : Nat.gcd (a 0) (Nat.gcd (a 1) (a 2)) = 1) : ¬ RightIso n a := by
  rintro ⟨⟨k, hk⟩, ⟨i, hi⟩⟩
  have ht : ∀ l, a i ∣ a l := by
    rw [Fin.sum_univ_three] at hsum
    intro l
    have : a l = a i ∨ a l = 2 * a i := by
      fin_cases i <;> fin_cases k <;> fin_cases l <;> simp at hi hk ⊢ <;> omega
    rcases this with h | h
    · rw [h]
    · rw [h]; exact dvd_mul_left _ _
  have h1 : a i ∣ 1 := hgcd ▸ Nat.dvd_gcd (ht 0) (Nat.dvd_gcd (ht 1) (ht 2))
  have h4 : n = 4 := by rw [← hi, Nat.dvd_one.mp h1]
  have := Nat.le_of_dvd (by norm_num) (h4 ▸ hpn)
  omega

theorem shapes_of_K (hn : 3 ≤ n) (hpos : ∀ i, 1 ≤ a i) (hsum : ∑ i, a i = n)
    (hf : ∀ j, f j ≠ 0) (hu : ∑ j, uu a f j = n)
    (hS : relSpace n a = trivSpace n a)
    (hK : ∀ k : ℤ, Int.gcd k n = 1 → K1 n a f k ∧ K2 n a f k) :
    Similar a f ∨ HalfIso n a f :=
  lemmaF_all hpos hsum hf hu (hS ▸ lemmaKStar_toRel hn hpos hsum hf hu hK)

theorem shapes_of_K_finite (hn : n = 21 ∨ n = 28 ∨ n = 42 ∨ n = 66) (hpos : ∀ i, 1 ≤ a i)
    (hsum : ∑ i, a i = n) (hgcd : Nat.gcd (a 0) (Nat.gcd (a 1) (a 2)) = 1)
    (hf : ∀ j, f j ≠ 0) (hu : ∑ j, uu a f j = n)
    (hK : ∀ k : ℤ, Int.gcd k n = 1 → K1 n a f k ∧ K2 n a f k) :
    Similar a f ∨ HalfIso n a f :=
  shapes_of_K (by omega) hpos hsum hf hu
    (lemmaS_finite hn a (fun i => hpos i) hsum hgcd) hK

def aH : Fin 3 → ℕ := ![1, 13, 14]
def fH : Fin 3 → Fin 3 → ℕ := ![![2, 0, 0], ![0, 1, 0], ![0, 1, 0]]

theorem witnessH_hyps :
    (∀ i, 1 ≤ aH i) ∧ ∑ i, aH i = 28 ∧ (∀ j, fH j ≠ 0) ∧ ∑ j, uu aH fH j = 28 ∧
      Nat.gcd (aH 0) (Nat.gcd (aH 1) (aH 2)) = 1 := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  intro j h
  fin_cases j <;> [exact absurd (congrFun h 0) (by simp [fH]);
    exact absurd (congrFun h 1) (by simp [fH]); exact absurd (congrFun h 1) (by simp [fH])]

theorem witnessH_mem : ev fH ∈ trivSpace 28 aH := by
  have h : ev fH = (-2 : ℚ) • Pi.single 2 1 := by
    have h0 : FF fH 0 = 2 := by decide
    have h1 : FF fH 1 = 2 := by decide
    have h2 : FF fH 2 = 0 := by decide
    funext i
    fin_cases i <;> simp [ev, dv, δ, Fin.sum_univ_three, h0, h1, h2] <;> norm_num
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨2, by decide, rfl⟩))

theorem witnessH :
    (∀ k : ℤ, Int.gcd k 28 = 1 → K1 28 aH fH k ∧ K2 28 aH fH k) ∧
    HalfIso 28 aH fH ∧ ¬ Similar aH fH := by
  obtain ⟨ha, hs, hf, hu, _⟩ := witnessH_hyps
  refine ⟨?_, ⟨2, 1, by decide, by decide, 1, 2, by decide, by decide, by decide⟩, ?_⟩
  · have hm : ev fH ∈ relSpaceInt 28 aH := by
      rw [relSpaceInt_eq (by norm_num)]; exact trivSpace_le _ _ witnessH_mem
    exact (lemmaKStar (by norm_num) ha hs hf hu).1.mpr
      ((lemmaKStar (by norm_num) ha hs hf hu).2.mpr hm)
  · intro h
    have := h 1
    simp [Fin.sum_univ_three, uu, aH, fH] at this
    exact absurd this (by decide)

def aE : Fin 3 → ℕ := ![1, 1, 4]
def fE : Fin 3 → Fin 3 → ℕ := ![![2, 0, 0], ![2, 0, 0], ![2, 0, 0]]

theorem negative_control :
    (∀ i, 1 ≤ aE i) ∧ ∑ i, aE i = 6 ∧ (∀ j, fE j ≠ 0) ∧ ∑ j, uu aE fE j = 6 ∧
    ¬ (Similar aE fE ∨ HalfIso 6 aE fE) ∧ ev fE ∉ trivSpace 6 aE ∧ ev fE ∈ relSpace 6 aE := by
  have hev : ev fE = ![2, -4, -4] := by
    have h0 : FF fE 0 = 6 := by decide
    have h1 : FF fE 1 = 0 := by decide
    have h2 : FF fE 2 = 0 := by decide
    funext i
    fin_cases i <;> simp [ev, dv, δ, Fin.sum_univ_three, h0, h1, h2] <;> norm_num
  refine ⟨by decide, by decide, ?_, by decide, ?_, ?_, ?_⟩
  · intro j h
    fin_cases j <;> exact absurd (congrFun h 0) (by simp [fE])
  · rintro (h | ⟨k, l, hk, -⟩)
    · exact absurd (h 2) (by decide)
    · fin_cases k <;> simp [aE] at hk
  · intro hm
    have := inv_of_mem hm (fun i => if aE i = 1 then 1 else 0)
      (fun i j hij => by simp [hij]) (fun k hk => by fin_cases k <;> simp [aE] at hk ⊢)
    rw [hev] at this
    simp [Fin.sum_univ_three, aE] at this
    norm_num at this
  · rw [hev, mem_relSpace_Z (by norm_num)]
    intro k hk
    have hr : Nat.gcd ((HMod.hMod (k) (6))) 6 = 1 := by
      rw [← Nat.gcd_rec, Nat.gcd_comm]; exact hk
    simp only [aE, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [sawZ_mod 6 k 1, sawZ_mod 6 k 4]
    have hlt : (HMod.hMod (k) (6)) < 6 := Nat.mod_lt _ (by norm_num)
    generalize (HMod.hMod (k) (6)) = r at hr hlt
    interval_cases r <;> simp_all [sawZ] <;> norm_num

end Erdos634.LemmaF
end PackMod_09_03

section PackMod_09_04
open scoped Classical
open Polynomial

namespace Erdos634.Row15Conj

theorem conj_transfer {s v : ℝ} {A B D : ℚ} (hA : A ≠ 0)
    (hs : (A : ℝ) * s ^ 2 + (B : ℝ) * s + (D : ℝ) = 0) (hirr : ∀ r : ℚ, s ≠ (r : ℝ))
    (hv : v = -((B : ℝ) / A) - s) (P : ℚ[X]) (hP : aeval s P = 0) : aeval v P = 0 := by
  have hAr : (A : ℝ) ≠ 0 := by exact_mod_cast hA
  have hcast : ∀ x : ℚ, algebraMap ℚ ℝ x = (x : ℝ) := fun x => eq_ratCast _ x
  set q : ℚ[X] := X ^ 2 + C (B / A) * X + C (D / A) with hqdef
  have hqm : q.Monic := by
    rw [hqdef]; monicity!
  have hqd : q.degree = 2 := by
    rw [hqdef]; compute_degree!
  have hqs : aeval s q = 0 := by
    rw [hqdef]; simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, hcast]
    push_cast
    field_simp
    linear_combination hs
  have hqv : aeval v q = 0 := by
    rw [hqdef]; simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, hcast]
    push_cast
    rw [hv]
    field_simp
    linear_combination (A : ℝ) * hs
  have hdiv := modByMonic_add_div P q
  set r := P.modByMonic q with hrdef
  have hqnd : q.natDegree = 2 := natDegree_eq_of_degree_eq_some hqd
  have hq1 : q ≠ 1 := by
    intro h; rw [h, natDegree_one] at hqnd; exact absurd hqnd (by decide)
  have hrlt : r.natDegree < 2 := hqnd ▸ natDegree_modByMonic_lt P hqm hq1
  have hrform := eq_X_add_C_of_natDegree_le_one (show r.natDegree ≤ 1 by omega)
  have hrs : aeval s r = 0 := by
    have := congrArg (aeval s) hdiv
    rw [map_add, map_mul, hqs, zero_mul, add_zero, hP] at this
    exact this
  rw [hrform] at hrs
  simp only [map_add, map_mul, aeval_X, aeval_C, hcast] at hrs
  have h1 : r.coeff 1 = 0 := by
    by_contra h1
    apply hirr (-(r.coeff 0) / r.coeff 1)
    have h1r : ((r.coeff 1 : ℚ) : ℝ) ≠ 0 := by exact_mod_cast h1
    push_cast
    field_simp
    linear_combination hrs
  rw [h1] at hrs
  simp at hrs
  have hr0 : r = 0 := by
    rw [hrform, h1, hrs]; simp
  rw [← hdiv, hr0, zero_add, map_mul, hqv, zero_mul]

open Erdos634.Row15 (g k)
open Erdos634.Row15Cases (h Y rho)
open Erdos634.Row15Calculus (F)

theorem S_mul_Y {x S w : ℝ} (hx : h x ≠ 0) (hw : h x * w = S) : S * Y x = w := by
  unfold Y; rw [← hw]; field_simp

theorem S_mul_X {x S w : ℝ} (hx : h x ≠ 0) (hw : h x * w = S * (2 - x ^ 2)) : S * Row15Cases.X x = w := by
  unfold Row15Cases.X; field_simp; linarith [hw]

theorem F_eq {x S N : ℝ} (hx : h x ≠ 0) (hS : S ≠ 0) (hA : N * h x ^ 2 = S ^ 2 * g x) :
    F x = N / S ^ 2 := by
  unfold F Y; field_simp; linear_combination -hA

theorem two_sub_sq_pos {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 0 < 2 - s ^ 2 := by nlinarith

theorem two_sub_sq_neg {v : ℝ} (hv : v < -2) : 2 - v ^ 2 < 0 := by nlinarith

theorem sq_ge_two {v : ℝ} (hv : 3 / 2 < v) : 2 ≤ v ^ 2 := by nlinarith

theorem ge_seventeen {v : ℝ} (hv0 : 0 < v) (hv : 3 < v ^ 2) : 17 / 10 ≤ v := by nlinarith

theorem row15_algebraic (s y : ℝ) (S : ℤ) (N na nb nc ma mb mc : ℕ)
    (hs0 : 0 < s) (hs1 : s < 1) (hy : 0 < y)
    (hflux : (S : ℝ) = (1 - s) * (2 + s) * y)
    (harea : (N : ℝ) * ((1 - s) * (2 + s)) ^ 2 = (S : ℝ) ^ 2 * ((2 - s ^ 2) * (3 - s ^ 2)))
    (hY : y = na * s + nb * (1 - s ^ 2) + nc)
    (hX : (2 - s ^ 2) * y = ma * s + mb * (1 - s ^ 2) + mc) :
    ∃ r : ℚ, s = r := by
  have hhs : 0 < (1 - s) * (2 + s) := mul_pos (by linarith) (by linarith)
  have hSpos : (0 : ℝ) < S := by rw [hflux]; exact mul_pos hhs hy
  have hSq : (0 : ℚ) < S := by exact_mod_cast hSpos
  
  set A : ℚ := (N : ℚ) - (S : ℚ) ^ 2 - 2 * S * nb with hAdef
  set B : ℚ := 2 * S * na + N + (S : ℚ) ^ 2 with hBdef
  set D : ℚ := 2 * S * (nb + nc) - 2 * N + 2 * (S : ℚ) ^ 2 with hDdef
  have hBpos : 0 < B := by
    have : (0 : ℚ) ≤ 2 * S * na := by positivity
    have : (0 : ℚ) < (S : ℚ) ^ 2 := by positivity
    have : (0 : ℚ) ≤ N := by positivity
    linarith
  have hT : (A : ℝ) * s ^ 2 + (B : ℝ) * s + (D : ℝ) = 0 := by
    have e : ((1 - s) * (2 + s)) * ((A : ℝ) * s ^ 2 + (B : ℝ) * s + (D : ℝ)) = 0 := by
      rw [hY] at hflux
      simp only [hAdef, hBdef, hDdef]; push_cast
      linear_combination (-2 * (S : ℝ)) * hflux - harea
    exact (mul_eq_zero.mp e).resolve_left hhs.ne'
  by_cases hA0 : A = 0
  · refine ⟨-D / B, ?_⟩
    have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast hBpos.ne'
    rw [hA0] at hT; push_cast at hT ⊢
    field_simp; linear_combination hT
  by_contra hne
  push_neg at hne
  have hirr : ∀ r : ℚ, s ≠ (r : ℝ) := fun r e => hne r e
  set v : ℝ := -((B : ℝ) / A) - s with hvdef
  have hvirr : ∀ r : ℚ, v ≠ (r : ℝ) := by
    intro r e
    apply hirr (-(B / A) - r)
    push_cast; linarith [e, hvdef]
  have hv1 : v ≠ 1 := fun e => hvirr 1 (by rw [e]; norm_num)
  have hvm2 : v ≠ -2 := fun e => hvirr (-2) (by rw [e]; norm_num)
  have hvm1 : v ≠ -1 := fun e => hvirr (-1) (by rw [e]; norm_num)
  have hvs : v ≠ s := by
    intro e
    apply hirr (-(B / A) / 2)
    push_cast; linarith [e, hvdef]
  have hhv : h v ≠ 0 := by
    unfold h; intro e
    rcases mul_eq_zero.mp e with e | e
    · exact hv1 (by linarith)
    · exact hvm2 (by linarith)
  have hhs' : h s ≠ 0 := by unfold h; exact hhs.ne'
  
  have tr := fun (P : ℚ[X]) => conj_transfer (s := s) (v := v) hA0 hT hirr rfl P
  have hcast : ∀ x : ℚ, algebraMap ℚ ℝ x = (x : ℝ) := fun x => eq_ratCast _ x
  set hP : ℚ[X] := (1 - X) * (2 + X) with hhP
  have ehP : ∀ x : ℝ, aeval x hP = h x := by
    intro x; simp [map_ofNat, hhP, h]
  
  have areaT := tr (C (N : ℚ) * hP ^ 2 - C ((S : ℚ) ^ 2) * ((2 - X ^ 2) * (3 - X ^ 2)))
    (by simp [map_ofNat, ehP, hcast, h]; push_cast; linear_combination harea)
  simp [map_ofNat, ehP, hcast] at areaT
  have hAv : (N : ℝ) * h v ^ 2 = (S : ℝ) ^ 2 * g v := by
    unfold g; linear_combination areaT
  have hAs : (N : ℝ) * h s ^ 2 = (S : ℝ) ^ 2 * g s := by
    unfold g h; linear_combination harea
  
  have wYT := tr (hP * ((na : ℚ[X]) * X + (nb : ℚ[X]) * (1 - X ^ 2) + (nc : ℚ[X])) - C (S : ℚ))
    (by simp [map_ofNat, ehP, hcast, h]; rw [hY] at hflux; linear_combination -hflux)
  simp [map_ofNat, ehP, hcast] at wYT
  set wY : ℝ → ℝ := fun x => na * x + nb * (1 - x ^ 2) + nc with hwY
  have hYv : h v * wY v = S := by simp only [hwY]; linear_combination wYT
  have hYs : h s * wY s = S := by simp only [hwY, h]; rw [hY] at hflux; linear_combination -hflux
  
  have wXT := tr (hP * ((ma : ℚ[X]) * X + (mb : ℚ[X]) * (1 - X ^ 2) + (mc : ℚ[X]))
      - C (S : ℚ) * (2 - X ^ 2))
    (by simp [map_ofNat, ehP, hcast, h]; linear_combination (-(2 - s ^ 2)) * hflux - (1 - s) * (2 + s) * hX)
  simp [map_ofNat, ehP, hcast] at wXT
  set wX : ℝ → ℝ := fun x => ma * x + mb * (1 - x ^ 2) + mc with hwX
  have hXv : h v * wX v = S * (2 - v ^ 2) := by simp only [hwX]; linear_combination wXT
  have hXs : h s * wX s = S * (2 - s ^ 2) := by
    simp only [hwX, h]; linear_combination (-(2 - s ^ 2)) * hflux - (1 - s) * (2 + s) * hX
  
  have hSne : (S : ℝ) ≠ 0 := hSpos.ne'
  have hF : F s = F v := by rw [F_eq hhs' hSne hAs, F_eq hhv hSne hAv]
  have hFs : F s = g s * Y s ^ 2 := rfl
  have hFv : F v = g v * Y v ^ 2 := rfl
  have hna : (0 : ℝ) ≤ na := Nat.cast_nonneg _
  have hnb : (0 : ℝ) ≤ nb := Nat.cast_nonneg _
  have hnc : (0 : ℝ) ≤ nc := Nat.cast_nonneg _
  have hma : (0 : ℝ) ≤ ma := Nat.cast_nonneg _
  have hmb : (0 : ℝ) ≤ mb := Nat.cast_nonneg _
  rcases le_or_gt (s + v) 0 with hP0 | hP0
  · 
    have hvle : v ≤ -s := by linarith
    have hYle : Y v ≤ Y s := by
      have e1 := S_mul_Y hhs' hYs
      have e2 := S_mul_Y hhv hYv
      have : wY v ≤ wY s := by
        have hid : wY s - wY v = (s - v) * (na - nb * (s + v)) := by simp only [hwY]; ring
        have h1 : (nb : ℝ) * (s + v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hnb hP0
        have : 0 ≤ (s - v) * (na - nb * (s + v)) := mul_nonneg (by linarith) (by linarith)
        linarith
      have : (S : ℝ) * Y v ≤ S * Y s := by rw [e1, e2]; exact this
      exact le_of_mul_le_mul_left this hSpos
    rcases lt_or_ge v (-2) with hv | hv
    · have hXle : Row15Cases.X v ≤ Row15Cases.X s := by
        have e1 := S_mul_X hhs' hXs
        have e2 := S_mul_X hhv hXv
        have : wX v ≤ wX s := by
          have hid : wX s - wX v = (s - v) * (ma - mb * (s + v)) := by simp only [hwX]; ring
          have h1 : (mb : ℝ) * (s + v) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hmb hP0
          have : 0 ≤ (s - v) * (ma - mb * (s + v)) := mul_nonneg (by linarith) (by linarith)
          linarith
        have : (S : ℝ) * Row15Cases.X v ≤ S * Row15Cases.X s := by rw [e1, e2]; exact this
        exact le_of_mul_le_mul_left this hSpos
      have hXr : ∀ x : ℝ, h x ≠ 0 → 2 - x ^ 2 ≠ 0 → Row15Cases.X x ^ 2 * rho x = F x := by
        intro x hx hx2
        unfold Row15Cases.X rho F Y g; field_simp
      have h2s : 2 - s ^ 2 ≠ 0 := (two_sub_sq_pos hs0 hs1).ne'
      have h2v : 2 - v ^ 2 ≠ 0 := (two_sub_sq_neg hv).ne
      exact Erdos634.Row15Cases.row15_Pge0_v_lt_neg2 s v hs0 hs1 hv hXle
        (by rw [hXr s hhs' h2s, hXr v hhv h2v]; exact hF)
    rcases lt_or_ge v (-1) with hv' | hv'
    · have hv2 : -2 < v := lt_of_le_of_ne hv (Ne.symm hvm2)
      exact Erdos634.Row15Cases.row15_Pge0_v_in_neg2_neg1 s v hs0 hs1 hv2 hv' hYle hF
    · have hv2 : -1 < v := lt_of_le_of_ne hv' (Ne.symm hvm1)
      exact Erdos634.Row15Cases2.row15_Pge0_v_in_neg1_negs s v hs0 hs1 hv2 hvle hYle hF
  · 
    rcases lt_or_ge v 1 with hv | hv
    · exact Erdos634.Row15Calculus.row15_leaf7_not_in_open_unit s v hs0 hs1 (by linarith) hv
        hvs hF
    have hv' : 1 < v := lt_of_le_of_ne hv (Ne.symm hv1)
    rcases le_or_gt v (3 / 2) with hv2 | hv2
    · 
      have hkk := Erdos634.Row15.k_s_ne_k_v s v hs0 hs1 hv' hv2
      have hbr : (1 - v ^ 2) * wY s ≤ (1 - s ^ 2) * wY v := by
        have hid : (1 - s ^ 2) * wY v - (1 - v ^ 2) * wY s
            = (v - s) * (na * (1 + s * v) + nc * (s + v)) := by simp only [hwY]; ring
        have hsv : 0 < s * v := mul_pos hs0 (by linarith)
        have h1 : 0 ≤ (na : ℝ) * (1 + s * v) := mul_nonneg hna (by linarith)
        have h2 : 0 ≤ (nc : ℝ) * (s + v) := mul_nonneg hnc (by linarith)
        have : 0 ≤ (v - s) * (na * (1 + s * v) + nc * (s + v)) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have hhvneg : h v < 0 := by
        unfold h; exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
      have hhspos : 0 < h s := hhs
      
      have e3 : (1 - s ^ 2) * h s * S ≤ (1 - v ^ 2) * h v * S := by
        have hm : h s * h v < 0 := mul_neg_of_pos_of_neg hhspos hhvneg
        have := mul_le_mul_of_nonpos_left hbr hm.le
        have i1 : h s * h v * ((1 - v ^ 2) * wY s) = (1 - v ^ 2) * h v * S := by
          rw [← hYs]; ring
        have i2 : h s * h v * ((1 - s ^ 2) * wY v) = (1 - s ^ 2) * h s * S := by
          rw [← hYv]; ring
        linarith
      have e4 : (1 - s ^ 2) * h s ≤ (1 - v ^ 2) * h v := le_of_mul_le_mul_right e3 hSpos
      have hk : ∀ x : ℝ, 2 + x ≠ 0 → (N : ℝ) * h x ^ 2 = (S : ℝ) ^ 2 * g x →
          (S : ℝ) ^ 2 * k x = N * ((1 - x ^ 2) * h x) := by
        intro x hx hA
        unfold k; unfold h at hA ⊢; field_simp
        linear_combination (-(1 + x)) * hA
      have hk2 : (S : ℝ) ^ 2 * k s ≤ S ^ 2 * k v := by
        rw [hk s (by linarith) hAs, hk v (by linarith) hAv]
        exact mul_le_mul_of_nonneg_left e4 (Nat.cast_nonneg N)
      have := le_of_mul_le_mul_left hk2 (by positivity)
      linarith
    rcases le_or_gt (v ^ 2) 3 with hv3 | hv3
    · exact Erdos634.Row15Calculus.row15_leaf8 s v hs0 hs1 (sq_ge_two hv2) hv3 hF
    · exact Erdos634.Row15Calculus.row15_leaf9 s v hs0 hs1 (ge_seventeen (by linarith) hv3) hF

end Erdos634.Row15Conj
end PackMod_09_04

section PackMod_09_05
open scoped Classical

namespace Erdos634.Geometry

open MeasureTheory Set

variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

noncomputable def Tri.flux (T : Tri) (f : Dir → E) : E :=
  ∑ k : Fin 3, dist (T.pts k) (T.pts (k + 1)) • f (T.leftUnit k)

theorem Dir.neg_ne_self (d : Dir) : Dir.neg d ≠ d := by
  intro h
  have h1 : -d.1 = d.1 := congrArg Subtype.val h
  have h2 : (2:ℝ) • d.1 = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h1]
    exact neg_add_cancel _
  have h3 : d.1 = 0 := by
    rcases smul_eq_zero.mp h2 with h | h
    · norm_num at h
    · exact h
  have h4 := d.2
  rw [h3, norm_zero] at h4
  norm_num at h4

namespace Dissection

noncomputable def eLen (D : Dissection N) (e : Fin N × Fin 3) : ℝ :=
  dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))

noncomputable def eDir (D : Dissection N) (e : Fin N × Fin 3) : Dir := (D.tile e.1).leftUnit e.2

def eSet (D : Dissection N) (e : Fin N × Fin 3) : Set Plane := (D.tile e.1).edge e.2

noncomputable def sideEdges (D : Dissection N) (j : Fin 3) : Finset (Fin N × Fin 3) :=
  Finset.univ.filter fun e => D.eSet e ⊆ D.target.edge j

noncomputable def intEdges (D : Dissection N) : Finset (Fin N × Fin 3) :=
  Finset.univ.filter fun e => ∀ j, ¬ D.eSet e ⊆ D.target.edge j

theorem flux_sum_eq (D : Dissection N) (f : Dir → E) :
    ∑ i, (D.tile i).flux f = ∑ e : Fin N × Fin 3, D.eLen e • f (D.eDir e) := by
  rw [Fintype.sum_prod_type]
  rfl

theorem eLen_nonneg (D : Dissection N) (e : Fin N × Fin 3) : 0 ≤ D.eLen e := dist_nonneg

end Dissection

theorem Tri.notMem_interior_of_mem_edge (T : Tri) {j : Fin 3} {x : Plane}
    (hx : x ∈ T.edge j) : x ∉ interior T.carrier := by
  intro hint
  have h0 := T.coord_eq_zero_of_mem_edge j hx
  have hpos := T.interior_coord_pos hint (j + 2)
  rw [h0] at hpos
  exact lt_irrefl _ hpos

theorem Tri.coord_zero_mem_segment' (T : Tri) (k : Fin 3) (x : Plane)
    (h0 : T.basis.coord k x = 0) (hnn : ∀ j, 0 ≤ T.basis.coord j x) :
    x ∈ segment ℝ (T.pts (k+1)) (T.pts (k+2)) := by
  have hx : x = (T.basis.coord 0 x) • T.pts 0 + (T.basis.coord 1 x) • T.pts 1
        + (T.basis.coord 2 x) • T.pts 2 := by
    have h := T.basis.affineCombination_coord_eq_self (k := ℝ) x
    rw [Finset.affineCombination_eq_linear_combination] at h
    · have hba : ∀ i, T.basis i = T.pts i := fun _ => rfl
      rw [Fin.sum_univ_three] at h; simpa [hba] using h.symm
    · exact T.basis.sum_coord_apply_eq_one x
  have hsum : T.basis.coord 0 x + T.basis.coord 1 x + T.basis.coord 2 x = 1 := by
    have := T.basis.sum_coord_apply_eq_one (k := ℝ) x
    rwa [Fin.sum_univ_three] at this
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl
  · refine ⟨T.basis.coord 1 x, T.basis.coord 2 x, hnn 1, hnn 2, by linarith [h0, hsum], ?_⟩
    simp only [show ((0:Fin 3)+1) = 1 from rfl, show ((0:Fin 3)+2) = 2 from rfl]
    conv_rhs => rw [hx]
    rw [h0]; module
  · refine ⟨T.basis.coord 2 x, T.basis.coord 0 x, hnn 2, hnn 0, by linarith [h0, hsum], ?_⟩
    simp only [show ((1:Fin 3)+1) = 2 from rfl, show ((1:Fin 3)+2) = 0 from rfl]
    conv_rhs => rw [hx]
    rw [h0]; module
  · refine ⟨T.basis.coord 0 x, T.basis.coord 1 x, hnn 0, hnn 1, by linarith [h0, hsum], ?_⟩
    simp only [show ((2:Fin 3)+1) = 0 from rfl, show ((2:Fin 3)+2) = 1 from rfl]
    conv_rhs => rw [hx]
    rw [h0]; module

theorem Tri.mem_edge_of_coord_zero_nonneg (T : Tri) {m : Fin 3} {x : Plane}
    (h0 : T.basis.coord m x = 0) (hnn : ∀ j, 0 ≤ T.basis.coord j x) :
    x ∈ T.edge (m + 1) := by
  have h := T.coord_zero_mem_segment' m x h0 hnn
  have hidx : m + 1 + 1 = m + 2 := by fin_cases m <;> rfl
  rw [Tri.edge, hidx]
  exact h

theorem Dissection.edge_interior_or_side (D : Dissection N) (e : Fin N × Fin 3) {x : Plane}
    (hx : x ∈ D.eSet e) (hx1 : x ≠ (D.tile e.1).pts e.2) (hx2 : x ≠ (D.tile e.1).pts (e.2 + 1)) :
    x ∈ interior D.target.carrier ∨ ∃ j, D.eSet e ⊆ D.target.edge j := by
  by_cases hint : x ∈ interior D.target.carrier
  · exact Or.inl hint
  right
  have hnnT : ∀ y ∈ (D.tile e.1).carrier, ∀ i, 0 ≤ D.target.basis.coord i y := by
    intro y hy i
    have := tile_subset_target D e.1 hy
    rw [D.target.carrier_eq_nonneg_coord] at this
    exact this i
  have haT : (D.tile e.1).pts e.2 ∈ (D.tile e.1).carrier := subset_convexHull ℝ _ ⟨e.2, rfl⟩
  have hbT : (D.tile e.1).pts (e.2 + 1) ∈ (D.tile e.1).carrier :=
    subset_convexHull ℝ _ ⟨e.2 + 1, rfl⟩
  have hxT : x ∈ (D.tile e.1).carrier := (D.tile e.1).edge_subset_carrier e.2 hx
  obtain ⟨m, hm⟩ : ∃ m, D.target.basis.coord m x = 0 := by
    by_contra hcon
    push Not at hcon
    apply hint
    have hpos : ∀ i, 0 < D.target.basis.coord i x := fun i =>
      lt_of_le_of_ne (hnnT x hxT i) (Ne.symm (hcon i))
    obtain ⟨r, hr, hsub⟩ := D.target.ball_subset_of_pos hpos
    exact mem_interior.mpr ⟨Metric.ball x r, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
  have hx' : x ∈ segment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) := hx
  obtain ⟨s, t, hs, ht, hst, hxst⟩ := hx'
  have hspos : 0 < s := by
    rcases hs.lt_or_eq with h | h
    · exact h
    · exfalso; apply hx2
      have ht1 : t = 1 := by linarith
      rw [← hxst, ← h, ht1, zero_smul, one_smul, zero_add]
  have htpos : 0 < t := by
    rcases ht.lt_or_eq with h | h
    · exact h
    · exfalso; apply hx1
      have hs1 : s = 1 := by linarith
      rw [← hxst, ← h, hs1, zero_smul, one_smul, add_zero]
  have hcomb : D.target.basis.coord m x
      = s * D.target.basis.coord m ((D.tile e.1).pts e.2)
        + t * D.target.basis.coord m ((D.tile e.1).pts (e.2 + 1)) := by
    rw [← hxst, Convex.combo_affine_apply hst, smul_eq_mul, smul_eq_mul]
  have hga := hnnT _ haT m
  have hgb := hnnT _ hbT m
  have h1 : 0 ≤ s * D.target.basis.coord m ((D.tile e.1).pts e.2) := mul_nonneg hs hga
  have h2 : 0 ≤ t * D.target.basis.coord m ((D.tile e.1).pts (e.2 + 1)) := mul_nonneg ht hgb
  have h3 : s * D.target.basis.coord m ((D.tile e.1).pts e.2) = 0 := by linarith
  have h4 : t * D.target.basis.coord m ((D.tile e.1).pts (e.2 + 1)) = 0 := by linarith
  have hza := (mul_eq_zero.mp h3).resolve_left hspos.ne'
  have hzb := (mul_eq_zero.mp h4).resolve_left htpos.ne'
  have haE := D.target.mem_edge_of_coord_zero_nonneg hza (hnnT _ haT)
  have hbE := D.target.mem_edge_of_coord_zero_nonneg hzb (hnnT _ hbT)
  exact ⟨m + 1, (convex_segment _ _).segment_subset haE hbE⟩

theorem Dissection.mem_interior_of_mem_intEdges (D : Dissection N) {e : Fin N × Fin 3}
    (he : e ∈ D.intEdges) {x : Plane} (hx : x ∈ D.eSet e)
    (hx1 : x ≠ (D.tile e.1).pts e.2) (hx2 : x ≠ (D.tile e.1).pts (e.2 + 1)) :
    x ∈ interior D.target.carrier := by
  rcases D.edge_interior_or_side e hx hx1 hx2 with h | ⟨j, hj⟩
  · exact h
  · unfold Dissection.intEdges at he
    exact absurd hj ((Finset.mem_filter.mp he).2 j)

theorem Dissection.mem_intEdges_of_interior (D : Dissection N) {e : Fin N × Fin 3} {x : Plane}
    (hx : x ∈ D.eSet e) (hxi : x ∈ interior D.target.carrier) : e ∈ D.intEdges := by
  unfold Dissection.intEdges
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, fun j hj => D.target.notMem_interior_of_mem_edge (hj hx) hxi⟩

theorem Tri.edge_inter_edge_subsingleton (T : Tri) {j j' : Fin 3} (h : j ≠ j') :
    (T.edge j ∩ T.edge j').Subsingleton := by
  have h2 : j + 2 ≠ j' + 2 := fun h' => h (add_right_cancel h')
  have key : ∀ y ∈ T.edge j ∩ T.edge j', ∃ m, y = T.pts m ∧ m ≠ j + 2 ∧ m ≠ j' + 2 := by
    rintro y ⟨hy, hy'⟩
    have hz := T.coord_eq_zero_of_mem_edge j hy
    have hz' := T.coord_eq_zero_of_mem_edge j' hy'
    obtain ⟨m, rfl⟩ := T.eq_vertex_of_two_coords_zero h2 hz hz'
    have e1 : T.basis.coord m (T.pts m) = 1 := T.basis.coord_apply_eq m
    refine ⟨m, rfl, ?_, ?_⟩
    · intro hm; rw [← hm, e1] at hz; exact one_ne_zero hz
    · intro hm; rw [← hm, e1] at hz'; exact one_ne_zero hz'
  intro y hy z hz
  obtain ⟨m, rfl, hm1, hm2⟩ := key y hy
  obtain ⟨m', rfl, hm1', hm2'⟩ := key z hz
  have hall : ∀ a b c d : Fin 3, a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by decide
  rw [hall _ _ _ _ h2 hm1 hm2 hm1' hm2']

theorem Dissection.sideEdges_disjoint (D : Dissection N) {j j' : Fin 3} (h : j ≠ j') :
    Disjoint (D.sideEdges j) (D.sideEdges j') := by
  rw [Finset.disjoint_left]
  intro e he he'
  unfold Dissection.sideEdges at he he'
  have hj := (Finset.mem_filter.mp he).2
  have hj' := (Finset.mem_filter.mp he').2
  have ha : (D.tile e.1).pts e.2 ∈ D.eSet e := left_mem_segment ℝ _ _
  have hb : (D.tile e.1).pts (e.2 + 1) ∈ D.eSet e := right_mem_segment ℝ _ _
  have hsucc : ∀ i : Fin 3, i ≠ i + 1 := by decide
  have hne : (D.tile e.1).pts e.2 ≠ (D.tile e.1).pts (e.2 + 1) := fun hh =>
    hsucc e.2 ((D.tile e.1).indep.injective hh)
  exact hne (D.target.edge_inter_edge_subsingleton h ⟨hj ha, hj' ha⟩ ⟨hj hb, hj' hb⟩)

omit [Module ℝ E] in

theorem Dissection.sum_split (D : Dissection N) (g : Fin N × Fin 3 → E) :
    ∑ e, g e = ∑ e ∈ D.intEdges, g e + ∑ j : Fin 3, ∑ e ∈ D.sideEdges j, g e := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin 3))) D.sideEdges :=
    fun j _ j' _ hjj' => D.sideEdges_disjoint hjj'
  rw [← Finset.sum_biUnion hdisj]
  have hunion : D.intEdges ∪ (Finset.univ : Finset (Fin 3)).biUnion D.sideEdges
      = Finset.univ := by
    ext e
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true,
      Dissection.intEdges, Dissection.sideEdges, Finset.mem_filter]
    by_cases h : ∀ j, ¬ D.eSet e ⊆ D.target.edge j
    · exact Or.inl h
    · push Not at h; exact Or.inr h
  have hdis2 : Disjoint D.intEdges ((Finset.univ : Finset (Fin 3)).biUnion D.sideEdges) := by
    rw [Finset.disjoint_left]
    intro e he he'
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Dissection.sideEdges,
      Finset.mem_filter] at he'
    simp only [Dissection.intEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨j, hj⟩ := he'
    exact he j hj
  rw [← Finset.sum_union hdis2, hunion]

theorem Dissection.sameDir_subsingleton (D : Dissection N) {e₁ e₂ : Fin N × Fin 3}
    (hne : e₁ ≠ e₂) (hdir : D.eDir e₁ = D.eDir e₂) :
    (D.eSet e₁ ∩ D.eSet e₂).Subsingleton := by
  intro p hp q hq
  by_contra hpq
  obtain ⟨hm1, hn1A, hn1B⟩ := mem_ne_ends_of_avg hpq hp.1 hq.1
  obtain ⟨hm2, hn2A, hn2B⟩ := mem_ne_ends_of_avg hpq hp.2 hq.2
  obtain ⟨hz₁, hp₁⟩ := (D.tile e₁.1).onEdge_param (k := e₁.2) hm1 hn1A hn1B
  obtain ⟨hz₂, hp₂⟩ := (D.tile e₂.1).onEdge_param (k := e₂.2) hm2 hn2A hn2B
  have hshift : ∀ k : Fin 3, k + 2 + 1 = k := by decide
  by_cases hsame : e₁.1 = e₂.1
  · have hk : e₁.2 ≠ e₂.2 := fun h => hne (Prod.ext hsame h)
    have hk2 : e₁.2 + 2 ≠ e₂.2 + 2 := fun h => hk (add_right_cancel h)
    rw [hsame] at hz₁
    exact absurd hz₁ (ne_of_gt (hp₂ _ hk2))
  · have hkey := D.leftUnit_neg hsame hz₁ hp₁ hz₂ hp₂
    simp only [hshift] at hkey
    exact Dir.neg_ne_self _ (hkey.symm.trans hdir.symm)

end Erdos634.Geometry
end PackMod_09_05

section PackMod_09_06
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSC

open Erdos634.LemmaS (saw)

instance conductor_neZero {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) : NeZero χ.conductor :=
  ⟨χ.conductor_ne_zero⟩

theorem sN_congr {M x y : ℕ} (h : (x : ZMod M) = (y : ZMod M)) : sN M x = sN M y := by
  rw [sN_mod, (ZMod.natCast_eq_natCast_iff' x y M).1 h, ← sN_mod]

theorem sum_comp_surj {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H] [DecidableEq H]
    (π : G →* H) (hπ : Function.Surjective π) (F : H → ℂ) :
    ∑ g, F (π g) = ((Finset.univ.filter (fun g => π g = 1)).card : ℂ) * ∑ h, F h := by
  rw [← Finset.sum_fiberwise Finset.univ π (fun g => F (π g)), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun h _ => ?_)
  rw [Finset.sum_congr rfl (fun g hg => congrArg F (Finset.mem_filter.1 hg).2), Finset.sum_const,
    nsmul_eq_mul]
  obtain ⟨g0, rfl⟩ := hπ h
  rw [MonoidHom.card_fiber_eq_of_mem_range π ⟨g0, rfl⟩ ⟨1, map_one π⟩]

theorem fiber_card {n d : ℕ} [NeZero n] [NeZero d] (hd : d ∣ n) :
    (((Finset.univ.filter (fun g => ZMod.unitsMap hd g = 1)).card : ℕ) : ℂ)
      = (n.totient : ℂ) / d.totient := by
  have h := sum_comp_surj (ZMod.unitsMap hd) (ZMod.unitsMap_surjective hd) (fun _ => (1 : ℂ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    ZMod.card_units_eq_totient] at h
  have hφ : (d.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne d))).ne'
  rw [eq_div_iff hφ, ← h]

theorem lemmaC {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (a : ℕ) :
    ∑ k : (ZMod n)ˣ, χ⁻¹ (k : ZMod n) * ((saw ((((k : ZMod n).val * a : ℕ) : ℚ) / n) : ℚ) : ℂ)
      = if χ.conductor ∣ n / n.gcd a then
          ((n.totient : ℂ) / (n / n.gcd a).totient)
            * χ.primitiveCharacter ((a / n.gcd a : ℕ) : ZMod χ.conductor)
            * B χ.primitiveCharacter⁻¹
            * ∏ ℓ ∈ eulerPrimes (n / n.gcd a) χ.conductor,
                (1 - χ.primitiveCharacter⁻¹ (ℓ : ZMod χ.conductor))
        else 0 := by
  
  set g := n.gcd a with hg
  set nx := n / g with hnxdef
  set b := a / g with hbdef
  set f := χ.conductor with hfdef
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left a hn
  have hn_eq : n = g * nx := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n a)).symm
  have ha_eq : a = g * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right n a)).symm
  have hnx0 : 0 < nx := Nat.div_pos (Nat.le_of_dvd hn (Nat.gcd_dvd_left n a)) hg0
  haveI : NeZero nx := ⟨hnx0.ne'⟩
  have hnx : nx ∣ n := ⟨g, by rw [hn_eq, mul_comm]⟩
  have hcop : b.Coprime nx := by
    have := Nat.coprime_div_gcd_div_gcd (m := a) (n := n) (by rw [Nat.gcd_comm]; exact hg0)
    rw [Nat.gcd_comm] at this; exact this
  set π := ZMod.unitsMap hnx with hπ
  set H : (ZMod nx)ˣ → ℂ := fun u => sN nx ((u : ZMod nx).val * b) with hH
  
  have step1 : ∀ k : (ZMod n)ˣ,
      ((saw ((((k : ZMod n).val * a : ℕ) : ℚ) / n) : ℚ) : ℂ) = H (π k) := by
    intro k
    change sN n ((k : ZMod n).val * a) = sN nx (((π k : (ZMod nx)ˣ) : ZMod nx).val * b)
    have e1 : sN n ((k : ZMod n).val * a) = sN nx ((k : ZMod n).val * b) := by
      have h1 := sN_mul hg0 nx ((k : ZMod n).val * b)
      rw [← hn_eq] at h1
      rw [show (k : ZMod n).val * a = g * ((k : ZMod n).val * b) by rw [ha_eq]; ring]
      exact h1
    rw [e1]
    apply sN_congr
    rw [ZMod.unitsMap_val, ZMod.cast_eq_val]
    push_cast
    rw [ZMod.natCast_zmod_val]
  simp_rw [step1]
  by_cases hdiv : f ∣ nx
  · 
    rw [if_pos hdiv]
    set χs := χ.primitiveCharacter with hχs
    set χ₁ := DirichletCharacter.changeLevel hdiv χs with hχ₁
    have hχ : χ = DirichletCharacter.changeLevel hnx χ₁ := by
      rw [hχ₁, ← DirichletCharacter.changeLevel_trans]
      exact (DirichletCharacter.changeLevel_primitiveCharacter χ).symm
    have hval : ∀ k : (ZMod n)ˣ, χ⁻¹ (k : ZMod n) = χ₁⁻¹ ((π k : (ZMod nx)ˣ) : ZMod nx) := by
      intro k
      rw [hχ, ← map_inv, DirichletCharacter.changeLevel_eq_cast_of_dvd, ZMod.unitsMap_val]
    simp_rw [hval]
    rw [sum_comp_surj π (ZMod.unitsMap_surjective hnx) (fun u => χ₁⁻¹ (u : ZMod nx) * H u),
      fiber_card hnx]
    
    set β : (ZMod nx)ˣ := ZMod.unitOfCoprime b hcop with hβ
    have hβv : (β : ZMod nx) = (b : ZMod nx) := ZMod.coe_unitOfCoprime b hcop
    have hsub : ∑ u : (ZMod nx)ˣ, χ₁⁻¹ (u : ZMod nx) * H u
        = χ₁ (β : ZMod nx) * ∑ v : (ZMod nx)ˣ, χ₁⁻¹ (v : ZMod nx) * sN nx (v : ZMod nx).val := by
      rw [← Equiv.sum_comp (Equiv.mulRight β⁻¹), Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      simp only [Equiv.coe_mulRight, Units.val_mul]
      have hH' : H (v * β⁻¹) = sN nx (v : ZMod nx).val := by
        change sN nx (((v * β⁻¹ : (ZMod nx)ˣ) : ZMod nx).val * b) = _
        apply sN_congr
        push_cast
        simp only [ZMod.natCast_zmod_val, ← hβv, Units.val_mul, Units.inv_mul_cancel_right]
      have hinv : χ₁⁻¹ ((β⁻¹ : (ZMod nx)ˣ) : ZMod nx) = χ₁ (β : ZMod nx) := by
        rw [MulChar.inv_apply, Ring.inverse_unit, inv_inv]
      rw [map_mul, hH', hinv]; ring
    rw [hsub]
    
    have hω : χ₁⁻¹ = DirichletCharacter.changeLevel hdiv χs⁻¹ := by rw [hχ₁, map_inv]
    have hT := sum_units_changeLevel χs⁻¹ hdiv
    rw [← hω] at hT
    rw [hT]
    have hb : χ₁ (β : ZMod nx) = χs ((b : ℕ) : ZMod f) := by
      rw [hχ₁, DirichletCharacter.changeLevel_eq_cast_of_dvd, hβv, ZMod.cast_natCast hdiv]
    rw [hb]; ring
  · 
    rw [if_neg hdiv]
    have hnot : ¬ DirichletCharacter.FactorsThrough χ nx := by
      intro h
      exact hdiv ((DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hnx).1 h)
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := χ) hnx] at hnot
    obtain ⟨k0, hk0, hk0'⟩ := SetLike.not_le_iff_exists.1 hnot
    have hk0π : π k0 = 1 := hk0
    have hχk0 : χ (k0 : ZMod n) ≠ 1 := by
      intro h; apply hk0'
      change χ.toUnitHom k0 = 1
      exact Units.ext (by rw [MulChar.coe_toUnitHom, h]; rfl)
    have hprod : χ⁻¹ (k0 : ZMod n) * χ (k0 : ZMod n) = 1 := by
      have h2 : (χ⁻¹ * χ) (k0 : ZMod n) = χ⁻¹ (k0 : ZMod n) * χ (k0 : ZMod n) := rfl
      rw [← h2, inv_mul_cancel, MulChar.one_apply_coe]
    have hne : χ⁻¹ (k0 : ZMod n) ≠ 1 := by
      intro h; rw [h, one_mul] at hprod; exact hχk0 hprod
    set S := ∑ k : (ZMod n)ˣ, χ⁻¹ (k : ZMod n) * H (π k) with hS
    have hSS : S = χ⁻¹ (k0 : ZMod n) * S := by
      rw [hS]
      conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft k0)]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [Equiv.coe_mulLeft, Units.val_mul, map_mul, hk0π, one_mul]
      ring
    have : (1 - χ⁻¹ (k0 : ZMod n)) * S = 0 := by rw [sub_mul, one_mul, ← hSS, sub_self]
    rcases mul_eq_zero.1 this with h | h
    · exact absurd (sub_eq_zero.1 h).symm hne
    · exact h

theorem lemmaC_addOrderOf {n : ℕ} [NeZero n] (χ : DirichletCharacter ℂ n) (a : ℕ) :
    ∑ k : (ZMod n)ˣ, χ⁻¹ (k : ZMod n) * ((saw ((((k : ZMod n).val * a : ℕ) : ℚ) / n) : ℚ) : ℂ)
      = if χ.conductor ∣ addOrderOf (a : ZMod n) then
          ((n.totient : ℂ) / (addOrderOf (a : ZMod n)).totient)
            * χ.primitiveCharacter ((a / n.gcd a : ℕ) : ZMod χ.conductor)
            * B χ.primitiveCharacter⁻¹
            * ∏ ℓ ∈ eulerPrimes (addOrderOf (a : ZMod n)) χ.conductor,
                (1 - χ.primitiveCharacter⁻¹ (ℓ : ZMod χ.conductor))
        else 0 := by
  rw [ZMod.addOrderOf_coe a (NeZero.ne n)]
  exact lemmaC χ a

theorem lemmaC_witness_mod3 : ∃ χ : DirichletCharacter ℂ 3, χ.IsPrimitive ∧ χ.Odd ∧
    χ.conductor ∣ 3 / Nat.gcd 3 1 ∧
    ∑ k : (ZMod 3)ˣ, χ⁻¹ (k : ZMod 3) * ((saw ((((k : ZMod 3).val * 1 : ℕ) : ℚ) / ((3 : ℕ) : ℚ)) : ℚ) : ℂ)
      = ((Nat.totient 3 : ℂ) / (3 / Nat.gcd 3 1).totient)
            * χ.primitiveCharacter ((1 / Nat.gcd 3 1 : ℕ) : ZMod χ.conductor)
            * B χ.primitiveCharacter⁻¹
            * ∏ ℓ ∈ eulerPrimes (3 / Nat.gcd 3 1) χ.conductor,
                (1 - χ.primitiveCharacter⁻¹ (ℓ : ZMod χ.conductor)) := by
  obtain ⟨χ, hp, ho⟩ := Erdos634.LemmaSB1.exists_odd_primitive_mod3
  have hc : χ.conductor = 3 := hp
  have hdiv : χ.conductor ∣ 3 / Nat.gcd 3 1 := by rw [hc]; norm_num
  refine ⟨χ, hp, ho, hdiv, ?_⟩
  rw [lemmaC χ 1, if_pos hdiv]

theorem lemmaC_control_zero : ∃ χ : DirichletCharacter ℂ 3, χ.Odd ∧ ¬ χ.conductor ∣ 3 / Nat.gcd 3 3 ∧
    ∑ k : (ZMod 3)ˣ, χ⁻¹ (k : ZMod 3) * ((saw ((((k : ZMod 3).val * 3 : ℕ) : ℚ) / ((3 : ℕ) : ℚ)) : ℚ) : ℂ) = 0 := by
  obtain ⟨χ, hp, ho⟩ := Erdos634.LemmaSB1.exists_odd_primitive_mod3
  have hc : χ.conductor = 3 := hp
  have hnd : ¬ χ.conductor ∣ 3 / Nat.gcd 3 3 := by rw [hc]; norm_num
  refine ⟨χ, ho, hnd, ?_⟩
  rw [lemmaC χ 3, if_neg hnd]

end Erdos634.LemmaSC
end PackMod_09_06

section PackMod_09_07
namespace Erdos634.SssCongruent

open Erdos634.Geometry RealInnerProductSpace

noncomputable def ev (T : Tri) : Fin 2 → Plane := ![T.pts 1 - T.pts 0, T.pts 2 - T.pts 0]

theorem ev_indep (T : Tri) : LinearIndependent ℝ (ev T) := by
  rw [ev, LinearIndependent.pair_iff]
  intro s t hst
  have haff := affineIndependent_iff.mp T.indep Finset.univ ![-s - t, s, t]
  have hw : ∑ i, (![-s - t, s, t] : Fin 3 → ℝ) i = 0 := by
    simp [Fin.sum_univ_three]; ring
  have hp : ∑ i, (![-s - t, s, t] : Fin 3 → ℝ) i • T.pts i = 0 := by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons]
    have h : s • (T.pts 1 - T.pts 0) + t • (T.pts 2 - T.pts 0) = 0 := hst
    rw [smul_sub, smul_sub] at h
    rw [sub_smul, neg_smul]
    linear_combination (norm := module) h
  have hz := haff hw hp
  have h1 := hz 1 (Finset.mem_univ _)
  have h2 := hz 2 (Finset.mem_univ _)
  simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons] at h1 h2
  exact ⟨h1, h2⟩

noncomputable def evBasis (T : Tri) : Module.Basis (Fin 2) ℝ Plane :=
  basisOfLinearIndependentOfCardEqFinrank (ev_indep T) (by simp)

@[simp] theorem evBasis_apply (T : Tri) (i : Fin 2) : evBasis T i = ev T i := by
  simp [evBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

theorem inner_ev_eq {T U : Tri} (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j))
    (i j : Fin 2) : ⟪ev T i, ev T j⟫ = ⟪ev U i, ev U j⟫ := by
  have hnorm : ∀ (V : Tri) (a b : Fin 3), ‖V.pts a - V.pts b‖ = dist (V.pts a) (V.pts b) :=
    fun V a b => (dist_eq_norm _ _).symm
  have key : ∀ (V : Tri) (a b : Fin 2),
      ⟪ev V a, ev V b⟫
        = (dist (V.pts a.succ) (V.pts 0) ^ 2 + dist (V.pts b.succ) (V.pts 0) ^ 2
            - dist (V.pts a.succ) (V.pts b.succ) ^ 2) / 2 := by
    intro V a b
    have hsub : ev V a - ev V b = V.pts a.succ - V.pts b.succ := by
      fin_cases a <;> fin_cases b <;> simp [ev] <;> abel
    have hpol : ⟪ev V a, ev V b⟫ = (‖ev V a‖ ^ 2 + ‖ev V b‖ ^ 2 - ‖ev V a - ev V b‖ ^ 2) / 2 := by
      rw [@norm_sub_sq_real]; ring
    rw [hpol, hsub]
    have hea : ev V a = V.pts a.succ - V.pts 0 := by fin_cases a <;> simp [ev]
    have heb : ev V b = V.pts b.succ - V.pts 0 := by fin_cases b <;> simp [ev]
    rw [hea, heb, hnorm, hnorm, hnorm]
  rw [key T, key U, hd, hd, hd]

noncomputable def evMap (T U : Tri) : Plane →ₗ[ℝ] Plane := (evBasis T).constr ℝ (ev U)

theorem evMap_basis (T U : Tri) (i : Fin 2) : evMap T U (ev T i) = ev U i := by
  rw [evMap, ← evBasis_apply T i, Module.Basis.constr_basis]

theorem expand (T : Tri) (x : Plane) :
    x = (evBasis T).repr x 0 • ev T 0 + (evBasis T).repr x 1 • ev T 1 := by
  conv_lhs => rw [← (evBasis T).sum_repr x]
  rw [Fin.sum_univ_two, evBasis_apply, evBasis_apply]

theorem evMap_expand (T U : Tri) (x : Plane) :
    evMap T U x = (evBasis T).repr x 0 • ev U 0 + (evBasis T).repr x 1 • ev U 1 := by
  conv_lhs => rw [expand T x]
  rw [map_add, map_smul, map_smul, evMap_basis, evMap_basis]

theorem evMap_inner {T U : Tri} (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j))
    (x y : Plane) : ⟪evMap T U x, evMap T U y⟫ = ⟪x, y⟫ := by
  conv_lhs => rw [evMap_expand, evMap_expand]
  conv_rhs => rw [expand T x, expand T y]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    ← inner_ev_eq hd]

noncomputable def evEquiv (T U : Tri) : Plane ≃ₗ[ℝ] Plane :=
  (evBasis T).equiv (evBasis U) (Equiv.refl (Fin 2))

theorem evEquiv_eq (T U : Tri) (x : Plane) : evEquiv T U x = evMap T U x := by
  have hb : ∀ i, (evEquiv T U).toLinearMap (evBasis T i) = evMap T U (evBasis T i) := by
    intro i
    show evEquiv T U (evBasis T i) = evMap T U (evBasis T i)
    rw [evEquiv, Module.Basis.equiv_apply]
    simp only [Equiv.refl_apply, evBasis_apply, evMap_basis]
  exact congrFun (congrArg DFunLike.coe ((evBasis T).ext hb)) x

noncomputable def evIso {T U : Tri}
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) : Plane ≃ₗᵢ[ℝ] Plane :=
  (evEquiv T U).isometryOfInner (by
    intro x y
    rw [evEquiv_eq, evEquiv_eq]
    exact evMap_inner hd x y)

@[simp] theorem evIso_apply {T U : Tri}
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) (x : Plane) :
    evIso hd x = evMap T U x := by
  rw [evIso, LinearEquiv.coe_isometryOfInner, evEquiv_eq]

noncomputable def sssIso {T U : Tri}
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) : Plane ≃ᵢ Plane :=
  ((IsometryEquiv.addRight (-T.pts 0)).trans (evIso hd).toIsometryEquiv).trans
    (IsometryEquiv.addRight (U.pts 0))

theorem sssIso_apply {T U : Tri}
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) (x : Plane) :
    sssIso hd x = evMap T U (x + -T.pts 0) + U.pts 0 := by
  simp only [sssIso, IsometryEquiv.trans_apply, IsometryEquiv.addRight_apply, LinearIsometryEquiv.coe_toIsometryEquiv, evIso_apply]

theorem congruent_of_dist {T U : Tri}
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts i) (U.pts j)) : T.Congruent U := by
  refine ⟨sssIso hd, Equiv.refl _, ?_⟩
  have htri : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
  intro k
  show sssIso hd (T.pts k) = U.pts k
  rcases htri k with rfl | rfl | rfl
  · rw [sssIso_apply]
    have h0 : T.pts 0 + -T.pts 0 = (0 : Plane) := by abel
    rw [h0, map_zero, zero_add]
  · rw [sssIso_apply]
    have h1 : T.pts 1 + -T.pts 0 = ev T 0 := by simp [ev]; abel
    rw [h1, evMap_basis]
    show U.pts 1 - U.pts 0 + U.pts 0 = U.pts 1
    abel
  · rw [sssIso_apply]
    have h2 : T.pts 2 + -T.pts 0 = ev T 1 := by simp [ev]; abel
    rw [h2, evMap_basis]
    show U.pts 2 - U.pts 0 + U.pts 0 = U.pts 2
    abel

theorem congruent_of_dist_three {T U : Tri}
    (h01 : dist (T.pts 0) (T.pts 1) = dist (U.pts 0) (U.pts 1))
    (h12 : dist (T.pts 1) (T.pts 2) = dist (U.pts 1) (U.pts 2))
    (h20 : dist (T.pts 2) (T.pts 0) = dist (U.pts 2) (U.pts 0)) : T.Congruent U := by
  refine congruent_of_dist ?_
  have htri : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
  intro i j
  rcases htri i with rfl | rfl | rfl <;> rcases htri j with rfl | rfl | rfl <;>
    simp_all [dist_comm]

def permTri (U : Tri) (σ : Equiv.Perm (Fin 3)) : Tri where
  pts := U.pts ∘ σ
  indep := U.indep.comp_embedding σ.toEmbedding

theorem congruent_permTri (U : Tri) (σ : Equiv.Perm (Fin 3)) : (permTri U σ).Congruent U :=
  ⟨IsometryEquiv.refl Plane, σ, fun k => rfl⟩

theorem congruent_of_dist_perm {T U : Tri} (σ : Equiv.Perm (Fin 3))
    (hd : ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts (σ i)) (U.pts (σ j))) : T.Congruent U :=
  (congruent_of_dist (U := permTri U σ) hd).trans (congruent_permTri U σ)

theorem dist_of_sq {a b c d : Plane} (h : dist a b ^ 2 = dist c d ^ 2) : dist a b = dist c d := by
  have h1 : (0:ℝ) ≤ dist a b := dist_nonneg
  have h2 : (0:ℝ) ≤ dist c d := dist_nonneg
  nlinarith [h, h1, h2]

theorem congruent_of_sq_dist_perm {T U : Tri} (σ : Equiv.Perm (Fin 3))
    (hd : ∀ i j, dist (T.pts i) (T.pts j) ^ 2 = dist (U.pts (σ i)) (U.pts (σ j)) ^ 2) :
    T.Congruent U :=
  congruent_of_dist_perm σ (fun i j => dist_of_sq (hd i j))

end Erdos634.SssCongruent
end PackMod_09_07

section PackMod_09_08
namespace Erdos634.UnionDissection

open Erdos634.Geometry Erdos634.Geometry.Dissection

variable {M N : ℕ}

noncomputable def unionDissection (T : Tri) (D1 : Dissection M) (D2 : Dissection N)
    (hcov : D1.target.carrier ∪ D2.target.carrier = T.carrier)
    (hdisj : Disjoint (interior D1.target.carrier) (interior D2.target.carrier)) :
    Dissection (M + N) where
  target := T
  tile := Fin.append D1.tile D2.tile
  covers := by
    rw [← hcov, ← D1.covers, ← D2.covers]
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      induction i using Fin.addCases with
      | left j => left; exact ⟨j, by rwa [Fin.append_left] at hi⟩
      | right j => right; exact ⟨j, by rwa [Fin.append_right] at hi⟩
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
      · exact ⟨Fin.castAdd N j, by rwa [Fin.append_left]⟩
      · exact ⟨Fin.natAdd M j, by rwa [Fin.append_right]⟩
  interiors_disjoint := by
    intro i j hij
    induction i using Fin.addCases with
    | left i' =>
      induction j using Fin.addCases with
      | left j' =>
        simp only [Fin.append_left]
        exact D1.interiors_disjoint (by simpa using hij)
      | right j' =>
        simp only [Fin.append_left, Fin.append_right]
        have h1 : interior (D1.tile i').carrier ⊆ interior D1.target.carrier :=
          interior_mono (by rw [← D1.covers]; exact Set.subset_iUnion (fun k => (D1.tile k).carrier) i')
        have h2 : interior (D2.tile j').carrier ⊆ interior D2.target.carrier :=
          interior_mono (by rw [← D2.covers]; exact Set.subset_iUnion (fun k => (D2.tile k).carrier) j')
        exact hdisj.mono h1 h2
    | right i' =>
      induction j using Fin.addCases with
      | left j' =>
        simp only [Fin.append_left, Fin.append_right]
        have h1 : interior (D1.tile j').carrier ⊆ interior D1.target.carrier :=
          interior_mono (by rw [← D1.covers]; exact Set.subset_iUnion (fun k => (D1.tile k).carrier) j')
        have h2 : interior (D2.tile i').carrier ⊆ interior D2.target.carrier :=
          interior_mono (by rw [← D2.covers]; exact Set.subset_iUnion (fun k => (D2.tile k).carrier) i')
        exact hdisj.symm.mono h2 h1
      | right j' =>
        simp only [Fin.append_right]
        exact D2.interiors_disjoint (by simpa using hij)

@[simp] theorem unionDissection_target (T : Tri) (D1 : Dissection M) (D2 : Dissection N)
    (hcov : D1.target.carrier ∪ D2.target.carrier = T.carrier)
    (hdisj : Disjoint (interior D1.target.carrier) (interior D2.target.carrier)) :
    (unionDissection T D1 D2 hcov hdisj).target = T := rfl

theorem unionDissection_tile_left (T : Tri) (D1 : Dissection M) (D2 : Dissection N)
    (hcov : D1.target.carrier ∪ D2.target.carrier = T.carrier)
    (hdisj : Disjoint (interior D1.target.carrier) (interior D2.target.carrier)) (i : Fin M) :
    (unionDissection T D1 D2 hcov hdisj).tile (Fin.castAdd N i) = D1.tile i := by
  show Fin.append D1.tile D2.tile (Fin.castAdd N i) = D1.tile i
  rw [Fin.append_left]

theorem unionDissection_tile_right (T : Tri) (D1 : Dissection M) (D2 : Dissection N)
    (hcov : D1.target.carrier ∪ D2.target.carrier = T.carrier)
    (hdisj : Disjoint (interior D1.target.carrier) (interior D2.target.carrier)) (i : Fin N) :
    (unionDissection T D1 D2 hcov hdisj).tile (Fin.natAdd M i) = D2.tile i := by
  show Fin.append D1.tile D2.tile (Fin.natAdd M i) = D2.tile i
  rw [Fin.append_right]

end Erdos634.UnionDissection

open Erdos634.Geometry Erdos634.UnionDissection in

noncomputable def unionCongruentDissection {M N : ℕ} (T : Tri)
    (D1 : CongruentDissection M) (D2 : CongruentDissection N) (hmodel : D1.model = D2.model)
    (hcov : D1.target.carrier ∪ D2.target.carrier = T.carrier)
    (hdisj : Disjoint (interior D1.target.carrier) (interior D2.target.carrier)) :
    CongruentDissection (M + N) where
  toDissection := unionDissection T D1.toDissection D2.toDissection hcov hdisj
  model := D1.model
  tiles_congruent := by
    intro i
    induction i using Fin.addCases with
    | left i' =>
      rw [unionDissection_tile_left]
      exact D1.tiles_congruent i'
    | right i' =>
      rw [unionDissection_tile_right, hmodel]
      exact D2.tiles_congruent i'
end PackMod_09_08

