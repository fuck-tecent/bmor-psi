import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.Tactic
import Conjectures.Erdos.P634.Part03
import Conjectures.Erdos.P634.Part05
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

section PackMod_10_01
namespace Erdos634.MarchOverlap

open Erdos634.Geometry Erdos634.EdgeDisjoint

theorem Tri.mem_interior_of_vertex_push (T : Tri) (k : Fin 3) {v : Plane}
    (h1 : 0 < ((T.basis.coord (k + 1)).linear) v)
    (h2 : 0 < ((T.basis.coord (k + 2)).linear) v) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → T.pts k + ε • v ∈ interior T.carrier := by
  classical
  have hne : ∀ j : Fin 3, j ≠ j + 1 := by decide
  have hne2 : ∀ j : Fin 3, j ≠ j + 2 := by decide
  set Lk : ℝ := ((T.basis.coord k).linear) v with hLk
  refine ⟨1 / (1 + |Lk|), by positivity, ?_⟩
  intro ε hε hεlt
  have hcoord : ∀ j : Fin 3, T.basis.coord j (T.pts k + ε • v)
      = T.basis.coord j (T.pts k) + ε * ((T.basis.coord j).linear) v := fun j =>
    coord_add_smul (T.basis.coord j) (T.pts k) v ε
  have hallpos : ∀ j : Fin 3, 0 < T.basis.coord j (T.pts k + ε • v) := by
    intro j
    have hsplit : j = k ∨ j = k + 1 ∨ j = k + 2 := by
      fin_cases j <;> fin_cases k <;> simp <;> decide
    rcases hsplit with hj | hj | hj <;> rw [hj]
    · have e1 : T.basis.coord k (T.pts k) = 1 := T.basis.coord_apply_eq k
      rw [hcoord, e1]
      have habs : |Lk| * ε < 1 := by
        rcases eq_or_lt_of_le (abs_nonneg Lk) with hz | hpos
        · rw [← hz]; linarith
        · calc |Lk| * ε < |Lk| * (1 / (1 + |Lk|)) := by
                exact mul_lt_mul_of_pos_left hεlt hpos
            _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
      have : -(1 : ℝ) < ε * Lk := by
        have := neg_abs_le Lk
        nlinarith [abs_nonneg Lk]
      linarith
    · have e0 : T.basis.coord (k + 1) (T.pts k) = 0 :=
        T.basis.coord_apply_ne (Ne.symm (hne k))
      rw [hcoord, e0]
      have := mul_pos hε h1; linarith
    · have e0 : T.basis.coord (k + 2) (T.pts k) = 0 :=
        T.basis.coord_apply_ne (Ne.symm (hne2 k))
      rw [hcoord, e0]
      have := mul_pos hε h2; linarith
  obtain ⟨r, hr, hsub⟩ := T.ball_subset_of_pos hallpos
  exact mem_interior.mpr ⟨Metric.ball _ r, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr⟩

theorem Dissection.wedge_disjoint_at_vertex {N : ℕ} (D : Dissection N)
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) {k₁ k₂ : Fin 3}
    (hshare : (D.tile i₁).pts k₁ = (D.tile i₂).pts k₂) (v : Plane) :
    ¬ (0 < (((D.tile i₁).basis.coord (k₁ + 1)).linear) v
       ∧ 0 < (((D.tile i₁).basis.coord (k₁ + 2)).linear) v
       ∧ 0 < (((D.tile i₂).basis.coord (k₂ + 1)).linear) v
       ∧ 0 < (((D.tile i₂).basis.coord (k₂ + 2)).linear) v) := by
  rintro ⟨h11, h12, h21, h22⟩
  obtain ⟨ε₁, hε₁, hmem₁⟩ := Tri.mem_interior_of_vertex_push (D.tile i₁) k₁ h11 h12
  obtain ⟨ε₂, hε₂, hmem₂⟩ := Tri.mem_interior_of_vertex_push (D.tile i₂) k₂ h21 h22
  set ε := min ε₁ ε₂ / 2 with hεdef
  have hεpos : 0 < ε := by rw [hεdef]; exact half_pos (lt_min hε₁ hε₂)
  have h₁ := hmem₁ ε hεpos (by rw [hεdef]; have := min_le_left ε₁ ε₂; linarith)
  have h₂ := hmem₂ ε hεpos (by rw [hεdef]; have := min_le_right ε₁ ε₂; linarith)
  rw [hshare] at h₁
  exact Set.disjoint_left.mp (D.interiors_disjoint hne) h₁ h₂

theorem coord_pos_of_combo (T : Tri) (k : Fin 3) {v : Plane} {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β)
    (hv : v = α • (T.pts (k + 1) - T.pts k) + β • (T.pts (k + 2) - T.pts k)) :
    0 < ((T.basis.coord (k + 1)).linear) v ∧ 0 < ((T.basis.coord (k + 2)).linear) v := by
  have hne : ∀ j : Fin 3, j ≠ j + 1 := by decide
  have hne2 : ∀ j : Fin 3, j ≠ j + 2 := by decide
  have hedge : ∀ j i : Fin 3, ((T.basis.coord j).linear) (T.pts i - T.pts k)
      = T.basis.coord j (T.pts i) - T.basis.coord j (T.pts k) := by
    intro j i
    have := (T.basis.coord j).linearMap_vsub (T.pts i) (T.pts k)
    simpa [vsub_eq_sub] using congrArg (fun g => g) this
  have h12ne : ∀ j : Fin 3, j + 1 ≠ j + 2 := by decide
  have h21ne : ∀ j : Fin 3, j + 2 ≠ j + 1 := by decide
  have e11 : T.basis.coord (k + 1) (T.pts (k + 1)) = 1 := T.basis.coord_apply_eq (k + 1)
  have e10 : T.basis.coord (k + 1) (T.pts k) = 0 := T.basis.coord_apply_ne (Ne.symm (hne k))
  have e12 : T.basis.coord (k + 1) (T.pts (k + 2)) = 0 := T.basis.coord_apply_ne (h12ne k)
  have e22 : T.basis.coord (k + 2) (T.pts (k + 2)) = 1 := T.basis.coord_apply_eq (k + 2)
  have e20 : T.basis.coord (k + 2) (T.pts k) = 0 := T.basis.coord_apply_ne (Ne.symm (hne2 k))
  have e21 : T.basis.coord (k + 2) (T.pts (k + 1)) = 0 := T.basis.coord_apply_ne (h21ne k)
  constructor
  · rw [hv, map_add, map_smul, map_smul, hedge, hedge, smul_eq_mul, smul_eq_mul,
      e11, e10, e12]
    ring_nf; linarith
  · rw [hv, map_add, map_smul, map_smul, hedge, hedge, smul_eq_mul, smul_eq_mul,
      e22, e20, e21]
    ring_nf; linarith

theorem Dissection.wedge_disjoint_combo {N : ℕ} (D : Dissection N)
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) {k₁ k₂ : Fin 3}
    (hshare : (D.tile i₁).pts k₁ = (D.tile i₂).pts k₂) {v : Plane}
    {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hv₁ : v = α₁ • ((D.tile i₁).pts (k₁ + 1) - (D.tile i₁).pts k₁)
             + β₁ • ((D.tile i₁).pts (k₁ + 2) - (D.tile i₁).pts k₁))
    (hv₂ : v = α₂ • ((D.tile i₂).pts (k₂ + 1) - (D.tile i₂).pts k₂)
             + β₂ • ((D.tile i₂).pts (k₂ + 2) - (D.tile i₂).pts k₂)) :
    False := by
  obtain ⟨h11, h12⟩ := coord_pos_of_combo (D.tile i₁) k₁ hα₁ hβ₁ hv₁
  obtain ⟨h21, h22⟩ := coord_pos_of_combo (D.tile i₂) k₂ hα₂ hβ₂ hv₂
  exact Dissection.wedge_disjoint_at_vertex D hne hshare v ⟨h11, h12, h21, h22⟩

end Erdos634.MarchOverlap
end PackMod_10_01

section PackMod_10_02
namespace Erdos634.Geometry

open EuclideanGeometry

theorem angle_of_sss {p q r p' q' r' : Plane}
    (hpq : dist p q = dist p' q') (hqr : dist q r = dist q' r') (hpr : dist p r = dist p' r')
    (hp : p ≠ q) (hr : r ≠ q) :
    EuclideanGeometry.angle (V := Plane) p q r = EuclideanGeometry.angle (V := Plane) p' q' r' := by
  have hd1 : (0:ℝ) < dist p q := dist_pos.mpr hp
  have hd2 : (0:ℝ) < dist r q := dist_pos.mpr hr
  have law1 := EuclideanGeometry.law_cos (V := Plane) p q r
  have law2 := EuclideanGeometry.law_cos (V := Plane) p' q' r'
  have hqr'' : dist r q = dist r' q' := by rw [dist_comm r q, dist_comm r' q']; exact hqr
  have hcos : Real.cos (EuclideanGeometry.angle (V := Plane) p q r)
      = Real.cos (EuclideanGeometry.angle (V := Plane) p' q' r') := by
    rw [← hpq, ← hqr'', ← hpr] at law2
    have h2d : (0:ℝ) < 2 * dist p q * dist r q := by positivity
    have hmul : 2 * dist p q * dist r q * Real.cos (EuclideanGeometry.angle (V := Plane) p q r)
        = 2 * dist p q * dist r q * Real.cos (EuclideanGeometry.angle (V := Plane) p' q' r') := by
      nlinarith [law1, law2]
    exact mul_left_cancel₀ (ne_of_gt h2d) hmul
  have hmem1 : EuclideanGeometry.angle (V := Plane) p q r ∈ Set.Icc 0 Real.pi :=
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
  have hmem2 : EuclideanGeometry.angle (V := Plane) p' q' r' ∈ Set.Icc 0 Real.pi :=
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
  exact Real.injOn_cos hmem1 hmem2 hcos

theorem fin3_cases (a k : Fin 3) (h : a ≠ k) : a = k + 1 ∨ a = k + 2 := by
  fin_cases a <;> fin_cases k <;> simp_all <;> decide

theorem congruent_corner_angles {T U : Tri} (h : T.Congruent U) (j : Fin 3) :
    ∃ k : Fin 3, cornerAngle (U.pts (j + 1)) (U.pts j) (U.pts (j + 2))
      = cornerAngle (T.pts (k + 1)) (T.pts k) (T.pts (k + 2)) := by
  obtain ⟨σ, hd⟩ := h.dist_eq
  set k := σ.symm j with hk
  have hσk : σ k = j := by rw [hk]; simp
  refine ⟨k, ?_⟩
  
  have h1 : σ (k + 1) ≠ j := by
    intro hh; have := σ.injective (hh.trans hσk.symm)
    simp at this
  have h2 : σ (k + 2) ≠ j := by
    intro hh; have := σ.injective (hh.trans hσk.symm)
    simp at this
  have hne12 : σ (k + 1) ≠ σ (k + 2) := by
    intro hh; have := σ.injective hh; simp at this
  
  have hUne1 : U.pts (j + 1) ≠ U.pts j := by
    intro hh
    have := U.indep.injective hh
    have hne : j + 1 ≠ j := by fin_cases j <;> decide
    exact hne this
  have hUne2 : U.pts (j + 2) ≠ U.pts j := by
    intro hh
    have := U.indep.injective hh
    have hne : j + 2 ≠ j := by fin_cases j <;> decide
    exact hne this
  rcases fin3_cases (σ (k+1)) j h1 with hc1 | hc1
  · 
    have hc2 : σ (k + 2) = j + 2 := by
      rcases fin3_cases (σ (k+2)) j h2 with hx | hx
      · exfalso; exact hne12 (by rw [hc1, hx])
      · exact hx
    have ptj : U.pts j = U.pts (σ k) := by rw [hσk]
    have pt1 : U.pts (j + 1) = U.pts (σ (k + 1)) := by rw [hc1]
    have pt2 : U.pts (j + 2) = U.pts (σ (k + 2)) := by rw [hc2]
    refine angle_of_sss ?_ ?_ ?_ hUne1 hUne2
    · rw [pt1, ptj]; exact (hd (k+1) k).symm
    · rw [ptj, pt2]; exact (hd k (k+2)).symm
    · rw [pt1, pt2]; exact (hd (k+1) (k+2)).symm
  · 
    have hc2 : σ (k + 2) = j + 1 := by
      rcases fin3_cases (σ (k+2)) j h2 with hx | hx
      · exact hx
      · exfalso; exact hne12 (by rw [hc1, hx])
    have hcomm : cornerAngle (U.pts (j + 1)) (U.pts j) (U.pts (j + 2))
        = cornerAngle (U.pts (j + 2)) (U.pts j) (U.pts (j + 1)) :=
      EuclideanGeometry.angle_comm (V := Plane) _ _ _
    rw [hcomm]
    have ptj : U.pts j = U.pts (σ k) := by rw [hσk]
    have pt1 : U.pts (j + 2) = U.pts (σ (k + 1)) := by rw [hc1]
    have pt2 : U.pts (j + 1) = U.pts (σ (k + 2)) := by rw [hc2]
    refine angle_of_sss ?_ ?_ ?_ hUne2 hUne1
    · rw [pt1, ptj]; exact (hd (k+1) k).symm
    · rw [ptj, pt2]; exact (hd k (k+2)).symm
    · rw [pt1, pt2]; exact (hd (k+1) (k+2)).symm

theorem congruent_edge_lengths {T U : Tri} (h : T.Congruent U) (j j' : Fin 3) (hjj : j ≠ j') :
    ∃ i i' : Fin 3, i ≠ i' ∧ dist (U.pts j) (U.pts j') = dist (T.pts i) (T.pts i') := by
  obtain ⟨σ, hd⟩ := h.dist_eq
  refine ⟨σ.symm j, σ.symm j', fun hh => hjj (σ.symm.injective hh), ?_⟩
  have := hd (σ.symm j) (σ.symm j')
  simpa using this.symm

theorem congruent_corner_angles_aux {T U : Tri} (h : T.Congruent U) (j j' : Fin 3) (hjj : j ≠ j') :
    ∃ i i' : Fin 3, i ≠ i' ∧ dist (U.pts j) (U.pts j') = dist (T.pts i) (T.pts i') :=
  congruent_edge_lengths h j j' hjj

end Erdos634.Geometry
end PackMod_10_02

section PackMod_10_03
namespace Erdos634.Compose

open Erdos634.Geometry MeasureTheory

variable {M N : ℕ}

theorem piece_subset (D : Dissection M) (inner : Fin M → Dissection N)
    (hin : ∀ i, ((inner i).target).carrier = (D.tile i).carrier) (i : Fin M) (j : Fin N) :
    ((inner i).tile j).carrier ⊆ (D.tile i).carrier := by
  rw [← hin i]; exact tile_subset_target (inner i) j

theorem piece_interior_subset (D : Dissection M) (inner : Fin M → Dissection N)
    (hin : ∀ i, ((inner i).target).carrier = (D.tile i).carrier) (i : Fin M) (j : Fin N) :
    interior ((inner i).tile j).carrier ⊆ interior (D.tile i).carrier :=
  interior_mono (piece_subset D inner hin i j)

noncomputable def piece (D : Dissection M) (inner : Fin M → Dissection N) (n : Fin (M * N)) : Tri :=
  (inner (finProdFinEquiv.symm n).1).tile (finProdFinEquiv.symm n).2

noncomputable def compose (D : Dissection M) (inner : Fin M → Dissection N)
    (hin : ∀ i, ((inner i).target).carrier = (D.tile i).carrier) : Dissection (M * N) := by
  classical
  refine Erdos634.ConvexCover.ofCertificate D.target (piece D inner) ?_ ?_ ?_
  · 
    intro n
    exact (piece_subset D inner hin _ _).trans (tile_subset_target D _)
  · 
    intro n m hnm
    by_cases hi : (finProdFinEquiv.symm n).1 = (finProdFinEquiv.symm m).1
    · 
      have hj : (finProdFinEquiv.symm n).2 ≠ (finProdFinEquiv.symm m).2 := by
        intro h
        exact hnm (finProdFinEquiv.symm.injective (Prod.ext hi h))
      show Disjoint (interior ((inner _).tile _).carrier) (interior ((inner _).tile _).carrier)
      rw [hi]
      exact (inner _).interiors_disjoint hj
    · 
      refine Set.disjoint_of_subset (piece_interior_subset D inner hin _ _)
        (piece_interior_subset D inner hin _ _) (D.interiors_disjoint hi)
  · 
    have hre : ∑ n : Fin (M * N), volume (piece D inner n).carrier
        = ∑ p : Fin M × Fin N, volume ((inner p.1).tile p.2).carrier :=
      Equiv.sum_comp finProdFinEquiv.symm (fun p => volume ((inner p.1).tile p.2).carrier)
    rw [hre, Fintype.sum_prod_type]
    have hrow : ∀ i : Fin M, ∑ j : Fin N, volume ((inner i).tile j).carrier
        = volume (D.tile i).carrier := by
      intro i; rw [← (inner i).volume_target, hin i]
    rw [Finset.sum_congr rfl (fun i _ => hrow i), ← D.volume_target]

@[simp] theorem compose_target (D : Dissection M) (inner : Fin M → Dissection N)
    (hin : ∀ i, ((inner i).target).carrier = (D.tile i).carrier) : (compose D inner hin).target = D.target := rfl

@[simp] theorem compose_tile (D : Dissection M) (inner : Fin M → Dissection N)
    (hin : ∀ i, ((inner i).target).carrier = (D.tile i).carrier) (n : Fin (M * N)) :
    (compose D inner hin).tile n
      = (inner (finProdFinEquiv.symm n).1).tile (finProdFinEquiv.symm n).2 := rfl

end Erdos634.Compose
end PackMod_10_03

section PackMod_10_04
open Erdos634.Geometry Erdos634.ChordTraceReal

namespace Erdos634.ChordTraceReal

theorem Tri.straddle_openSegment_interior (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ)
    (hlo : ∃ i, f (T.pts i) < c) (hhi : ∃ j, c < f (T.pts j))
    {x y : Plane} (hx : x ∈ T.carrier) (hfx : f x = c) (hy : y ∈ T.carrier) (hfy : f y = c)
    (hxy : x ≠ y) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    AffineMap.lineMap x y s ∈ interior T.carrier := by
  apply Tri.mem_interior_of_pos T
  intro k
  have hxk : 0 ≤ T.basis.coord k x := by
    have h := hx; rw [T.carrier_eq_nonneg_coord] at h; exact h k
  have hyk : 0 ≤ T.basis.coord k y := by
    have h := hy; rw [T.carrier_eq_nonneg_coord] at h; exact h k
  have havg : (T.basis.coord k) (AffineMap.lineMap x y s)
      = AffineMap.lineMap (T.basis.coord k x) (T.basis.coord k y) s :=
    (T.basis.coord k).apply_lineMap x y s
  rw [havg, AffineMap.lineMap_apply_module]
  rcases eq_or_lt_of_le hxk with hxk0 | hxk0
  · rcases eq_or_lt_of_le hyk with hyk0 | hyk0
    · exfalso
      have hfline : (T.basis.coord k : Plane →ᵃ[ℝ] ℝ).linear ≠ 0 := T.coord_linear_ne_zero k
      have hgx : (T.basis.coord k) x = (T.basis.coord k) y := by rw [← hxk0, ← hyk0]
      have hffx : f.toAffineMap x = f.toAffineMap y := hfx.trans hfy.symm
      have h1 := Tri.straddle_no_edge_on_line T f c hlo hhi k
      have hk1ne : (k : Fin 3) ≠ k + 1 := by fin_cases k <;> decide
      have hk2ne : (k : Fin 3) ≠ k + 2 := by fin_cases k <;> decide
      have hpts : ∀ m : Fin 3, T.pts m = (T.basis : Fin 3 → Plane) m := fun _ => rfl
      have hz1 : (T.basis.coord k) (T.pts (k + 1)) = (T.basis.coord k) x := by
        rw [hpts, ← hxk0]; exact T.basis.coord_apply_ne hk1ne
      have hz2 : (T.basis.coord k) (T.pts (k + 2)) = (T.basis.coord k) x := by
        rw [hpts, ← hxk0]; exact T.basis.coord_apply_ne hk2ne
      have hres1 : f.toAffineMap (T.pts (k + 1)) = f.toAffineMap x :=
        eq_of_mem_line_of_agree hfline hxy hgx hz1 (f := f.toAffineMap) hffx
      have hres2 : f.toAffineMap (T.pts (k + 2)) = f.toAffineMap x :=
        eq_of_mem_line_of_agree hfline hxy hgx hz2 (f := f.toAffineMap) hffx
      simp only [LinearMap.coe_toAffineMap] at hres1 hres2
      rw [hfx] at hres1 hres2
      rcases h1 with h | h
      · exact h hres1
      · exact h hres2
    · have hsum : 0 < (1 - s) * T.basis.coord k x + s * T.basis.coord k y := by nlinarith
      simpa [smul_eq_mul] using hsum
  · have hsum : 0 < (1 - s) * T.basis.coord k x + s * T.basis.coord k y := by nlinarith
    simpa [smul_eq_mul] using hsum

end Erdos634.ChordTraceReal
end PackMod_10_04

section PackMod_10_05
open Erdos634.Geometry Erdos634.ChordTraceReal

namespace Erdos634.ChordTraceReal

theorem hausdorffMeasure_one_subsingleton_eq_zero {s : Set Plane} (hs : s.Subsingleton) :
    (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane) s = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · rw [(Set.subsingleton_iff_singleton hx).1 hs]
    haveI := MeasureTheory.Measure.noAtoms_hausdorff Plane (show (0:ℝ) < 1 by norm_num)
    exact MeasureTheory.measure_singleton x

noncomputable def straddlers {N : ℕ} (D : Erdos634.Geometry.Dissection N)
    (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter
    (fun i => (∃ a, f ((D.tile i).pts a) < c) ∧ (∃ b, c < f ((D.tile i).pts b)))

theorem straddle_total_eq_sum {N : ℕ} (D : Erdos634.Geometry.Dissection N)
    (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) :
    (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)
        (⋃ i ∈ straddlers D f c, (D.tile i).carrier ∩ {x | f x = c})
      = ∑ i ∈ straddlers D f c,
          (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)
            ((D.tile i).carrier ∩ {x | f x = c}) := by
  classical
  have hmeas : ∀ b ∈ straddlers D f c,
      MeasurableSet ((D.tile b).carrier ∩ {x | f x = c}) := by
    intro b _
    exact ((D.tile b).measurableSet).inter (measurableSet_eq_fun
      (f.continuous_of_finiteDimensional.measurable) measurable_const)
  have hdisj : Set.Pairwise (↑(straddlers D f c) : Set (Fin N))
      (Function.onFun
        (MeasureTheory.AEDisjoint (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane))
        (fun i => (D.tile i).carrier ∩ {x | f x = c})) := by
    intro i hi j hj hij
    have hjval : j ∈ straddlers D f c := hj
    simp only [straddlers, Finset.mem_filter, Finset.mem_univ, true_and] at hjval
    have hsub := trace_disjoint_of_straddle D f c hij hjval.1 hjval.2
    show (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)
        (((D.tile i).carrier ∩ {x | f x = c}) ∩ ((D.tile j).carrier ∩ {x | f x = c})) = 0
    exact hausdorffMeasure_one_subsingleton_eq_zero hsub
  exact MeasureTheory.measure_biUnion_finset₀ hdisj
    (fun b hb => (hmeas b hb).nullMeasurableSet)

end Erdos634.ChordTraceReal
end PackMod_10_05

section PackMod_10_06
namespace Erdos634.CongruentArea

open Erdos634.Geometry MeasureTheory
open scoped ENNReal

theorem measurePreserving_isometryEquiv (f : Plane ≃ᵢ Plane) :
    MeasurePreserving f volume volume := by
  have hdecomp : (f : Plane → Plane) = (fun y => y + f 0) ∘ (f.toRealLinearIsometryEquiv) := by
    funext x
    simp
  have hlin : MeasurePreserving (f.toRealLinearIsometryEquiv) volume volume :=
    LinearIsometryEquiv.measurePreserving _
  have htr : MeasurePreserving (fun y : Plane => y + f 0) volume volume :=
    measurePreserving_add_right volume (f 0)
  rw [show (f : Plane → Plane) = (fun y => y + f 0) ∘ (f.toRealLinearIsometryEquiv) from hdecomp]
  exact htr.comp hlin

theorem volume_image_isometryEquiv (f : Plane ≃ᵢ Plane) (s : Set Plane)
    (hs : NullMeasurableSet s volume) :
    volume (f '' s) = volume s := by
  have himg : f '' s = (f.symm) ⁻¹' s := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨f.symm y, hy, by simp⟩
  rw [himg]
  exact (measurePreserving_isometryEquiv f.symm).measure_preimage hs

theorem image_carrier_of_congruent {T U : Tri} {f : Plane ≃ᵢ Plane} {σ : Equiv.Perm (Fin 3)}
    (hf : ∀ k, f (T.pts k) = U.pts (σ k)) :
    f '' T.carrier = U.carrier := by
  have hpts : f '' (Set.range T.pts) = Set.range U.pts := by
    ext y
    constructor
    · rintro ⟨x, ⟨k, rfl⟩, rfl⟩
      exact ⟨σ k, (hf k).symm⟩
    · rintro ⟨j, rfl⟩
      refine ⟨T.pts (σ.symm j), ⟨σ.symm j, rfl⟩, ?_⟩
      rw [hf (σ.symm j), Equiv.apply_symm_apply]
  have haff : ⇑f.toRealAffineIsometryEquiv.toAffineMap = ⇑f := rfl
  rw [Erdos634.Geometry.Tri.carrier, Erdos634.Geometry.Tri.carrier, ← hpts, ← haff,
    AffineMap.image_convexHull]

theorem volume_congruent {T U : Tri} (h : T.Congruent U) :
    volume T.carrier = volume U.carrier := by
  obtain ⟨f, σ, hf⟩ := h
  rw [← image_carrier_of_congruent hf, volume_image_isometryEquiv f _ T.nullMeasurableSet]

theorem congruentDissection_volume_target {N : ℕ} (D : CongruentDissection N) :
    volume D.target.carrier = (N : ℝ≥0∞) * volume D.model.carrier :=
  D.toDissection.volume_target_of_congruent (volume D.model.carrier)
    (fun i => volume_congruent (D.tiles_congruent i))

end Erdos634.CongruentArea
end PackMod_10_06

section PackMod_10_07
namespace Erdos634.PinLemma

theorem no_through_tile (flankW flankE rest : ℝ) (hW : 0 < flankW) (hE : 0 < flankE)
    (hrest : 0 ≤ rest) (hsum : flankW + flankE + (Real.pi + rest) = Real.pi) : False := by
  linarith

theorem pin_forces_single_beta {α β : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (x y z : ℕ)
    (hsum : (x : ℝ) * α + (y : ℝ) * β + (z : ℝ) * (2 * α + β) = β) :
    x = 0 ∧ y = 1 ∧ z = 0 := by
  have h := Erdos634.Geometry.vertex_multiplicities hrel hirr x y z 0 1 (by push_cast; linarith)
  omega

theorem pin_forces_single_alpha {α β : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (x y z : ℕ)
    (hsum : (x : ℝ) * α + (y : ℝ) * β + (z : ℝ) * (2 * α + β) = α) :
    x = 1 ∧ y = 0 ∧ z = 0 := by
  have h := Erdos634.Geometry.vertex_multiplicities hrel hirr x y z 1 0 (by push_cast; linarith)
  omega

theorem beta_tile_dies (f x y z : ℕ) (hf : 3 ≤ f)
    (hcover : x * f + y * (f * f - 1) + z * (f * f) = f * f - 1 - f ∨
              x * f + y * (f ^ 2 - 1) + z * f ^ 2 = 1) : False := by
  rcases hcover with h | h
  · exact (Erdos634.FanKill.two_gap_contract f x y z hf).1 h
  · exact (Erdos634.FanKill.two_gap_contract f x y z hf).2 h

theorem t_vertex_wedge (a b g p : ℝ) (hg : g = 2*a + b) (hp : p = 3*a + 2*b) :
    2 * p - g - p = a + b := by rw [hg, hp]; ring

theorem t_vertex_fill {α β : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (x y z : ℕ)
    (hsum : (x : ℝ) * α + (y : ℝ) * β + (z : ℝ) * (2 * α + β) = α + β) :
    x = 1 ∧ y = 1 ∧ z = 0 := by
  have h := Erdos634.Geometry.vertex_multiplicities hrel hirr x y z 1 1 (by push_cast; linarith)
  omega

theorem ladder_advances (f : ℤ) : f ^ 2 - f = (f - 1) * f := by ring

open Erdos634.Interface in

theorem west_flank_gamma (far : Corner)
    (hfar : (flanks far).1 = Edge.a ∨ (flanks far).2 = Edge.a)
    (hne : far ≠ Corner.beta) : far = Corner.gamma := by
  cases far <;> simp_all [flanks]

open Erdos634.Interface in

theorem east_flank_cases (c : Corner)
    (hc : (flanks c).1 = Edge.c ∨ (flanks c).2 = Edge.c) :
    c = Corner.alpha ∨ c = Corner.beta := by
  cases c <;> simp_all [flanks]

end Erdos634.PinLemma
end PackMod_10_07

section PackMod_10_08
namespace Erdos634.Geometry

open Erdos634.StripRigid

variable {N : ℕ}

theorem layer_rigid_of_exclusions (D : CongruentDissection N) (idx : ℕ → Fin N)
    (base_excl : ¬ (D.tile (idx 0)).Reflected D.model)
    (step_excl : ∀ j, D.UnreflectedAt (idx j) → ¬ (D.tile (idx (j + 1))).Reflected D.model) :
    ∀ j, D.UnreflectedAt (idx j) := by
  intro j
  induction j with
  | zero =>
      rcases D.unreflected_or_reflected (idx 0) with h | h
      · exact h
      · exact absurd h base_excl
  | succ n ih =>
      rcases D.unreflected_or_reflected (idx (n + 1)) with h | h
      · exact h
      · exact absurd h (step_excl n ih)

theorem strip_layer_rigid (D : CongruentDissection N) (idx : ℕ → Fin N) (e f : ℤ)
    (he : 0 < e) (hef : e < f)
    (mast : (D.tile (idx 0)).Reflected D.model →
      e * (3 * f ^ 2 - e ^ 2) ≤ 2 * (e * f) * f)
    (overlap : ∀ j, D.UnreflectedAt (idx j) → (D.tile (idx (j + 1))).Reflected D.model →
      e * (3 * f ^ 2 - e ^ 2) ≤ 2 * (e * f) * f) :
    ∀ j, D.UnreflectedAt (idx j) :=
  have hS : 2 * (e * f) * f < e * (3 * f ^ 2 - e ^ 2) := shift_gt_two_a e f he hef
  layer_rigid_of_exclusions D idx
    (fun h => absurd (mast h) (not_le.mpr hS))
    (fun j hj h => absurd (overlap j hj h) (not_le.mpr hS))

theorem c_layer_rigid_link (D : CongruentDissection N) (idx : ℕ → Fin N) (e f : ℤ)
    (he : 1 ≤ e) (hef : e < f) (hcop : IsCoprime e f)
    (left_gap : (D.tile (idx 0)).Reflected D.model →
      ∃ n : ℤ, 0 ≤ n ∧ n * f ^ 4 = f ^ 4 - e ^ 2 * (3 * f ^ 2 - e ^ 2))
    (mixed_gap : ∀ j, D.UnreflectedAt (idx j) → (D.tile (idx (j + 1))).Reflected D.model →
      ∃ n : ℤ, 0 ≤ n ∧ n * f ^ 4 = 2 * f ^ 4 - e ^ 2 * (3 * f ^ 2 - e ^ 2)) :
    ∀ j, D.UnreflectedAt (idx j) :=
  layer_rigid_of_exclusions D idx
    (fun h => by
      obtain ⟨n, hn, hEq⟩ := left_gap h
      exact Erdos634.CLayerRigid.left_gap_not_tiles e f n he hef hcop hn hEq)
    (fun j hj h => by
      obtain ⟨n, hn, hEq⟩ := mixed_gap j hj h
      exact Erdos634.CLayerRigid.mixed_gap_not_tiles e f n he hef hcop hn hEq)

end Erdos634.Geometry
end PackMod_10_08

section PackMod_10_09
namespace Erdos634.TranslateDissection

open Erdos634.Geometry Erdos634.DissectionMap

noncomputable def transEquiv (v : Plane) : Plane ≃ᵃⁱ[ℝ] Plane :=
  AffineIsometryEquiv.constVAdd ℝ Plane v

end Erdos634.TranslateDissection

section MapLeftFix
open Erdos634.Geometry Erdos634.DissectionMap Erdos634.TranslateDissection
theorem Erdos634.Geometry.Tri.Congruent.map_left {T U : Tri} (h : T.Congruent U)
    (g : Plane ≃ᵃⁱ[ℝ] Plane) : (mapTri g.toAffineEquiv T).Congruent U := by
  obtain ⟨f, σ, hf⟩ := h
  refine ⟨g.toIsometryEquiv.symm.trans f, σ, fun k => ?_⟩
  show f (g.toIsometryEquiv.symm (g.toAffineEquiv (T.pts k))) = U.pts (σ k)
  have hgg : g.toIsometryEquiv.symm (g.toAffineEquiv (T.pts k)) = T.pts k := by
    show g.toIsometryEquiv.symm (g.toIsometryEquiv (T.pts k)) = T.pts k
    exact g.toIsometryEquiv.symm_apply_apply _
  rw [hgg]
  exact hf k

end MapLeftFix

namespace Erdos634.TranslateDissection
open Erdos634.Geometry Erdos634.DissectionMap

noncomputable def translateCongruentDissection {N : ℕ} (v : Plane) (D : CongruentDissection N) :
    CongruentDissection N where
  toDissection := mapDissection (transEquiv v).toAffineEquiv D.toDissection
  model := D.model
  tiles_congruent := fun i => by
    rw [mapDissection_tile]
    exact (D.tiles_congruent i).map_left (transEquiv v)

@[simp] theorem translateCongruentDissection_target {N : ℕ} (v : Plane)
    (D : CongruentDissection N) :
    (translateCongruentDissection v D).target = mapTri (transEquiv v).toAffineEquiv D.target :=
  rfl

@[simp] theorem translateCongruentDissection_tile {N : ℕ} (v : Plane) (D : CongruentDissection N)
    (i : Fin N) :
    (translateCongruentDissection v D).tile i = mapTri (transEquiv v).toAffineEquiv (D.tile i) :=
  rfl

end Erdos634.TranslateDissection
end PackMod_10_09

