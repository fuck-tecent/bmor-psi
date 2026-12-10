import Conjectures.Erdos.P634.Part03
import Conjectures.Erdos.P634.Part08
import Conjectures.Erdos.P634.Part09
import Conjectures.Erdos.P634.Part10
import Conjectures.Erdos.P634.Part11
import Conjectures.Erdos.P634.Part12
import Conjectures.Erdos.P634.Part13
import Conjectures.Erdos.P634.Part14
import Conjectures.Erdos.P634.Part15
import Conjectures.Erdos.P634.Part17
import Conjectures.Erdos.P634.Part18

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

section PackMod_19_01
namespace Erdos634.PgramTiling22Bridge

open Erdos634.Z15Real Erdos634.Geometry

def toZPt (p : PgramTiling22.Pt) : ZPt := p

noncomputable def v1 : Plane := Erdos634.CertCoord.mkPt (toR (zx (toZPt PgramTiling22.q1)))
  (toR (zy (toZPt PgramTiling22.q1)))
noncomputable def v2 : Plane := Erdos634.CertCoord.mkPt (toR (zx (toZPt PgramTiling22.q2)))
  (toR (zy (toZPt PgramTiling22.q2)))
noncomputable def v3 : Plane := Erdos634.CertCoord.mkPt (toR (zx (toZPt PgramTiling22.q3)))
  (toR (zy (toZPt PgramTiling22.q3)))
noncomputable def v4 : Plane := Erdos634.CertCoord.mkPt (toR (zx (toZPt PgramTiling22.q4)))
  (toR (zy (toZPt PgramTiling22.q4)))

noncomputable def carrier : Set Plane := convexHull ℝ {v1, v2, v3, v4}

theorem v3_eq : v3 = v2 + v4 - v1 := by
  simp only [v1, v2, v3, v4, Erdos634.CertCoord.mkPt]
  have hx : zx (toZPt PgramTiling22.q3)
      = zsub (zadd (zx (toZPt PgramTiling22.q2)) (zx (toZPt PgramTiling22.q4)))
          (zx (toZPt PgramTiling22.q1)) := by decide
  have hy : zy (toZPt PgramTiling22.q3)
      = zsub (zadd (zy (toZPt PgramTiling22.q2)) (zy (toZPt PgramTiling22.q4)))
          (zy (toZPt PgramTiling22.q1)) := by decide
  ext i
  fin_cases i <;> simp <;>
    first
    | (rw [show toR (zx (toZPt PgramTiling22.q3)) = _ from congrArg toR hx, toR_sub, toR_add])
    | (rw [show toR (zy (toZPt PgramTiling22.q3)) = _ from congrArg toR hy, toR_sub, toR_add])

noncomputable def paramMap : (ℝ × ℝ) →ᵃ[ℝ] Plane where
  toFun p := v1 + p.1 • (v2 - v1) + p.2 • (v4 - v1)
  linear :=
    { toFun := fun p => p.1 • (v2 - v1) + p.2 • (v4 - v1)
      map_add' := by intro x y; simp; module
      map_smul' := by intro c x; simp; module }
  map_vadd' := by intro p q; simp [vadd_eq_add]; module

theorem paramMap_00 : paramMap (0, 0) = v1 := by simp [paramMap]
theorem paramMap_10 : paramMap (1, 0) = v2 := by simp [paramMap]
theorem paramMap_01 : paramMap (0, 1) = v4 := by simp [paramMap]
theorem paramMap_11 : paramMap (1, 1) = v3 := by simp [paramMap, v3_eq]; module

theorem corners_eq : paramMap '' (({(0:ℝ), 1} : Set ℝ) ×ˢ ({(0:ℝ), 1} : Set ℝ)) = {v1, v2, v3, v4} := by
  ext p
  simp only [Set.mem_image, Set.mem_prod, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨(rfl | rfl), (rfl | rfl)⟩, rfl⟩
    · left; exact paramMap_00
    · right; right; right; exact paramMap_01
    · right; left; exact paramMap_10
    · right; right; left; exact paramMap_11
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨(0, 0), ⟨Or.inl rfl, Or.inl rfl⟩, paramMap_00⟩
    · exact ⟨(1, 0), ⟨Or.inr rfl, Or.inl rfl⟩, paramMap_10⟩
    · exact ⟨(1, 1), ⟨Or.inr rfl, Or.inr rfl⟩, paramMap_11⟩
    · exact ⟨(0, 1), ⟨Or.inl rfl, Or.inr rfl⟩, paramMap_01⟩

theorem carrier_eq_image :
    carrier = paramMap '' ((Set.Icc (0:ℝ) 1) ×ˢ (Set.Icc (0:ℝ) 1)) := by
  rw [show (Set.Icc (0:ℝ) 1) ×ˢ (Set.Icc (0:ℝ) 1) =
      convexHull ℝ (({(0:ℝ), 1} : Set ℝ) ×ˢ ({(0:ℝ), 1} : Set ℝ)) from by
    rw [convexHull_prod, convexHull_pair, segment_eq_Icc (by norm_num : (0:ℝ) ≤ 1)],
    AffineMap.image_convexHull, corners_eq]
  rfl

theorem convex : Convex ℝ carrier := convex_convexHull ℝ _

theorem isCompact : IsCompact carrier :=
  (Set.toFinite ({v1, v2, v3, v4} : Set Plane)).isCompact_convexHull ℝ

theorem measurableSet : MeasurableSet carrier := isCompact.measurableSet

theorem nullMeasurableSet : MeasureTheory.NullMeasurableSet carrier MeasureTheory.volume :=
  measurableSet.nullMeasurableSet

theorem volume_frontier : MeasureTheory.volume (frontier carrier) = 0 :=
  convex.addHaar_frontier MeasureTheory.volume

theorem affineIndependent_123 :
    AffineIndependent ℝ (![v1, v2, v3] : Fin 3 → Plane) := by
  apply (affineIndependent_iff_not_collinear_of_ne
    (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide)
    (show (1 : Fin 3) ≠ 2 by decide)).mpr
  apply Erdos634.CertCoord.not_collinear_of_det
  show Erdos634.CertCoord.det3 (toR (zx (toZPt PgramTiling22.q1))) (toR (zy (toZPt PgramTiling22.q1)))
    (toR (zx (toZPt PgramTiling22.q2))) (toR (zy (toZPt PgramTiling22.q2)))
    (toR (zx (toZPt PgramTiling22.q3))) (toR (zy (toZPt PgramTiling22.q3))) ≠ 0
  rw [show Erdos634.CertCoord.det3 (toR (zx (toZPt PgramTiling22.q1))) (toR (zy (toZPt PgramTiling22.q1)))
      (toR (zx (toZPt PgramTiling22.q2))) (toR (zy (toZPt PgramTiling22.q2)))
      (toR (zx (toZPt PgramTiling22.q3))) (toR (zy (toZPt PgramTiling22.q3)))
    = toR (zcross (toZPt PgramTiling22.q1) (toZPt PgramTiling22.q2) (toZPt PgramTiling22.q3))
    from toR_zcross _ _ _]
  exact toR_ne_zero_of_sq_ne (by decide)

theorem affineSpan_eq_top : affineSpan ℝ carrier = ⊤ := by
  have h : affineSpan ℝ carrier = affineSpan ℝ ({v1, v2, v3, v4} : Set Plane) :=
    affineSpan_convexHull _
  rw [h]
  have h3 : affineSpan ℝ (Set.range (![v1, v2, v3] : Fin 3 → Plane)) = ⊤ :=
    affineIndependent_123.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
  refine top_unique ?_
  rw [← h3]
  apply affineSpan_mono
  intro x hx
  simp only [Set.mem_range] at hx
  obtain ⟨i, rfl⟩ := hx
  fin_cases i <;> simp

theorem interior_nonempty : (interior carrier).Nonempty :=
  convex.interior_nonempty_iff_affineSpan_eq_top.mpr affineSpan_eq_top

theorem volume_ne_top : MeasureTheory.volume carrier ≠ ⊤ := isCompact.measure_lt_top.ne

open MeasureTheory

theorem covers_of_volume {N : ℕ} (tile : Fin N → Tri)
    (hsub : ∀ i, (tile i).carrier ⊆ carrier)
    (hdisj : Pairwise fun i j => Disjoint (interior (tile i).carrier) (interior (tile j).carrier))
    (hvol : ∑ i, volume (tile i).carrier = volume carrier) :
    (⋃ i, (tile i).carrier) = carrier := by
  classical
  set U : Set Plane := ⋃ i, (tile i).carrier with hUdef
  have hUsub : U ⊆ carrier := Set.iUnion_subset hsub
  have hUvol : volume U = volume carrier := by
    rw [hUdef, Erdos634.ConvexCover.volume_iUnion_eq_sum tile hdisj, hvol]
  have hUclosed : IsClosed U := by
    rw [hUdef]; exact isClosed_iUnion_of_finite fun i => (tile i).isCompact.isClosed
  refine Set.Subset.antisymm hUsub ?_
  by_contra hcon
  obtain ⟨x, hxT, hxU⟩ : ∃ x, x ∈ carrier ∧ x ∉ U := by
    by_contra hall; push_neg at hall; exact hcon fun x hx => hall x hx
  have hVopen : IsOpen (Uᶜ) := hUclosed.isOpen_compl
  have hxcl : x ∈ closure (interior carrier) := by
    have hclosed : IsClosed carrier := isCompact.isClosed
    have := convex.closure_interior_eq_closure_of_nonempty_interior interior_nonempty
    rw [this, hclosed.closure_eq]; exact hxT
  obtain ⟨y, hyV, hyI⟩ : ∃ y, y ∈ Uᶜ ∧ y ∈ interior carrier :=
    mem_closure_iff.mp hxcl (Uᶜ) hVopen hxU
  set W : Set Plane := Uᶜ ∩ interior carrier with hWdef
  have hWopen : IsOpen W := hVopen.inter isOpen_interior
  have hWne : W.Nonempty := ⟨y, hyV, hyI⟩
  have hWpos : 0 < volume W := hWopen.measure_pos volume hWne
  have hWsub : W ⊆ carrier := fun z hz => interior_subset hz.2
  have hWdisj : Disjoint U W := Set.disjoint_right.mpr fun z hz => hz.1
  have hsum : volume U + volume W ≤ volume carrier := by
    have hunion : volume (U ∪ W) = volume U + volume W :=
      measure_union₀ hWopen.measurableSet.nullMeasurableSet hWdisj.aedisjoint
    rw [← hunion]; exact measure_mono (Set.union_subset hUsub hWsub)
  rw [hUvol] at hsum
  have : volume carrier + 0 < volume carrier + volume W :=
    ENNReal.add_lt_add_left volume_ne_top hWpos
  simp only [add_zero] at this
  exact absurd hsum (not_le.mpr this)

noncomputable def d2x : ℝ := v2 0 - v1 0
noncomputable def d2y : ℝ := v2 1 - v1 1
noncomputable def d4x : ℝ := v4 0 - v1 0
noncomputable def d4y : ℝ := v4 1 - v1 1
noncomputable def Ddet : ℝ := d2x * d4y - d4x * d2y

theorem Ddet_ne_zero : Ddet ≠ 0 := by
  show d2x * d4y - d4x * d2y ≠ 0
  have : Erdos634.CertCoord.det3 (v1 0) (v1 1) (v2 0) (v2 1) (v4 0) (v4 1) ≠ 0 := by
    show Erdos634.CertCoord.det3 (toR (zx (toZPt PgramTiling22.q1))) (toR (zy (toZPt PgramTiling22.q1)))
      (toR (zx (toZPt PgramTiling22.q2))) (toR (zy (toZPt PgramTiling22.q2)))
      (toR (zx (toZPt PgramTiling22.q4))) (toR (zy (toZPt PgramTiling22.q4))) ≠ 0
    rw [show Erdos634.CertCoord.det3 (toR (zx (toZPt PgramTiling22.q1))) (toR (zy (toZPt PgramTiling22.q1)))
        (toR (zx (toZPt PgramTiling22.q2))) (toR (zy (toZPt PgramTiling22.q2)))
        (toR (zx (toZPt PgramTiling22.q4))) (toR (zy (toZPt PgramTiling22.q4)))
      = toR (zcross (toZPt PgramTiling22.q1) (toZPt PgramTiling22.q2) (toZPt PgramTiling22.q4))
      from toR_zcross _ _ _]
    exact toR_ne_zero_of_sq_ne (by decide)
  simp only [Erdos634.CertCoord.det3, d2x, d2y, d4x, d4y] at *
  convert this using 1

noncomputable def uOf (p : Plane) : ℝ := ((p 0 - v1 0) * d4y - d4x * (p 1 - v1 1)) / Ddet
noncomputable def vOf (p : Plane) : ℝ := (d2x * (p 1 - v1 1) - (p 0 - v1 0) * d2y) / Ddet

theorem paramMap_uOf_vOf (p : Plane) : paramMap (uOf p, vOf p) = p := by
  have hD := Ddet_ne_zero
  have h0 : (paramMap (uOf p, vOf p)) 0 = p 0 := by
    show v1 0 + uOf p * (v2 0 - v1 0) + vOf p * (v4 0 - v1 0) = p 0
    simp only [uOf, vOf]
    field_simp
    simp only [Ddet, d2x, d2y, d4x, d4y]
    ring
  have h1 : (paramMap (uOf p, vOf p)) 1 = p 1 := by
    show v1 1 + uOf p * (v2 1 - v1 1) + vOf p * (v4 1 - v1 1) = p 1
    simp only [uOf, vOf]
    field_simp
    simp only [Ddet, d2x, d2y, d4x, d4y]
    ring
  ext i
  fin_cases i
  · exact h0
  · exact h1

theorem paramMap_unique (u v : ℝ) (p : Plane) (hp : paramMap (u, v) = p) :
    u = uOf p ∧ v = vOf p := by
  have hD := Ddet_ne_zero
  have e0 : (paramMap (u, v)) 0 = p 0 := by rw [hp]
  have e1 : (paramMap (u, v)) 1 = p 1 := by rw [hp]
  have e0' : v1 0 + u * (v2 0 - v1 0) + v * (v4 0 - v1 0) = p 0 := e0
  have e1' : v1 1 + u * (v2 1 - v1 1) + v * (v4 1 - v1 1) = p 1 := e1
  constructor
  · show u = ((p 0 - v1 0) * d4y - d4x * (p 1 - v1 1)) / Ddet
    rw [eq_div_iff hD]
    simp only [Ddet, d2x, d2y, d4x, d4y]
    linear_combination (v4 1 - v1 1) * e0' - (v4 0 - v1 0) * e1'
  · show v = (d2x * (p 1 - v1 1) - (p 0 - v1 0) * d2y) / Ddet
    rw [eq_div_iff hD]
    simp only [Ddet, d2x, d2y, d4x, d4y]
    linear_combination (v2 0 - v1 0) * e1' - (v2 1 - v1 1) * e0'

theorem mem_carrier_iff (p : Plane) :
    p ∈ carrier ↔ 0 ≤ uOf p ∧ uOf p ≤ 1 ∧ 0 ≤ vOf p ∧ vOf p ≤ 1 := by
  rw [carrier_eq_image]
  constructor
  · rintro ⟨⟨u,v⟩, ⟨hu,hv⟩, hp⟩
    obtain ⟨hu', hv'⟩ := paramMap_unique u v p hp
    exact ⟨hu' ▸ hu.1, hu' ▸ hu.2, hv' ▸ hv.1, hv' ▸ hv.2⟩
  · rintro ⟨h1,h2,h3,h4⟩
    exact ⟨(uOf p, vOf p), ⟨⟨h1,h2⟩,⟨h3,h4⟩⟩, paramMap_uOf_vOf p⟩

theorem det3_eq_toR_cross (t : PgramTiling22.Tri) :
    Erdos634.CertCoord.det3
      (toR (zx (toZPt (PgramTiling22.t1 t)))) (toR (zy (toZPt (PgramTiling22.t1 t))))
      (toR (zx (toZPt (PgramTiling22.t2 t)))) (toR (zy (toZPt (PgramTiling22.t2 t))))
      (toR (zx (toZPt (PgramTiling22.t3 t)))) (toR (zy (toZPt (PgramTiling22.t3 t))))
    = toR (zcross (toZPt (PgramTiling22.t1 t)) (toZPt (PgramTiling22.t2 t))
        (toZPt (PgramTiling22.t3 t))) :=
  toR_zcross _ _ _

set_option maxRecDepth 2000 in
theorem all_pieces_pos :
    ∀ t ∈ PgramTiling22.tiles,
      zpos (zcross (toZPt (PgramTiling22.t1 t)) (toZPt (PgramTiling22.t2 t))
        (toZPt (PgramTiling22.t3 t))) = true := by
  decide

noncomputable def pieceTri {t : PgramTiling22.Tri} (ht : t ∈ PgramTiling22.tiles) : Tri :=
  Erdos634.CertCoord.mkTri
    (toR (zx (toZPt (PgramTiling22.t1 t)))) (toR (zy (toZPt (PgramTiling22.t1 t))))
    (toR (zx (toZPt (PgramTiling22.t2 t)))) (toR (zy (toZPt (PgramTiling22.t2 t))))
    (toR (zx (toZPt (PgramTiling22.t3 t)))) (toR (zy (toZPt (PgramTiling22.t3 t))))
    (by rw [det3_eq_toR_cross]; exact (toR_pos (all_pieces_pos t ht)).ne')

theorem dist2_eq_zdist2 (p q : PgramTiling22.Pt) :
    PgramTiling22.dist2 p q = zdist2 (toZPt p) (toZPt q) := rfl

def vertexOf (t : PgramTiling22.Tri) (i : Fin 3) : PgramTiling22.Pt :=
  ![PgramTiling22.t1 t, PgramTiling22.t2 t, PgramTiling22.t3 t] i

theorem pieceTri_pts (t : PgramTiling22.Tri) (ht : t ∈ PgramTiling22.tiles) (i : Fin 3) :
    (pieceTri ht).pts i
      = Erdos634.CertCoord.mkPt (toR (zx (toZPt (vertexOf t i)))) (toR (zy (toZPt (vertexOf t i)))) := by
  fin_cases i <;> rfl

theorem pieceTri_dist_sq (t : PgramTiling22.Tri) (ht : t ∈ PgramTiling22.tiles) (i j : Fin 3) :
    dist ((pieceTri ht).pts i) ((pieceTri ht).pts j) ^ 2
      = toR (PgramTiling22.dist2 (vertexOf t i) (vertexOf t j)) := by
  rw [pieceTri_pts t ht i, pieceTri_pts t ht j, Erdos634.CertCoord.dist_sq_mkPt, dist2_eq_zdist2]
  exact toR_zdist2 _ _

theorem headI_mem_tiles : PgramTiling22.tiles.headI ∈ PgramTiling22.tiles := by
  simp [PgramTiling22.tiles]

def congOK' (t : PgramTiling22.Tri) : Bool :=
  decide (∃ σ : Equiv.Perm (Fin 3), ∀ i j : Fin 3,
    PgramTiling22.dist2 (vertexOf t i) (vertexOf t j)
      = PgramTiling22.dist2 (vertexOf PgramTiling22.tiles.headI (σ i))
          (vertexOf PgramTiling22.tiles.headI (σ j)))

set_option maxRecDepth 2000 in
theorem all_pieces_cong : ∀ t ∈ PgramTiling22.tiles, congOK' t = true := by decide

theorem pieceTri_congruent {t : PgramTiling22.Tri} (ht : t ∈ PgramTiling22.tiles) :
    (pieceTri ht).Congruent (pieceTri headI_mem_tiles) := by
  have hex := all_pieces_cong t ht
  simp only [congOK', decide_eq_true_eq] at hex
  obtain ⟨σ, hσ⟩ := hex
  refine Erdos634.SssCongruent.congruent_of_sq_dist_perm σ (fun i j => ?_)
  rw [pieceTri_dist_sq t ht, pieceTri_dist_sq PgramTiling22.tiles.headI headI_mem_tiles]
  exact congrArg toR (hσ i j)

theorem model_sides :
    (dist ((pieceTri headI_mem_tiles).pts 0) ((pieceTri headI_mem_tiles).pts 1) ^ 2 = 64)
    ∧ (dist ((pieceTri headI_mem_tiles).pts 1) ((pieceTri headI_mem_tiles).pts 2) ^ 2 = 144)
    ∧ (dist ((pieceTri headI_mem_tiles).pts 2) ((pieceTri headI_mem_tiles).pts 0) ^ 2 = 256) := by
  have e01 : PgramTiling22.dist2 (vertexOf PgramTiling22.tiles.headI 0)
      (vertexOf PgramTiling22.tiles.headI 1) = ((64:ℤ),(0:ℤ)) := by decide
  have e12 : PgramTiling22.dist2 (vertexOf PgramTiling22.tiles.headI 1)
      (vertexOf PgramTiling22.tiles.headI 2) = ((144:ℤ),(0:ℤ)) := by decide
  have e20 : PgramTiling22.dist2 (vertexOf PgramTiling22.tiles.headI 2)
      (vertexOf PgramTiling22.tiles.headI 0) = ((256:ℤ),(0:ℤ)) := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [pieceTri_dist_sq PgramTiling22.tiles.headI headI_mem_tiles 0 1, e01]; simp [toR]
  · rw [pieceTri_dist_sq PgramTiling22.tiles.headI headI_mem_tiles 1 2, e12]; simp [toR]
  · rw [pieceTri_dist_sq PgramTiling22.tiles.headI headI_mem_tiles 2 0, e20]; simp [toR]

theorem cross12_eq (p : Plane) :
    Erdos634.CertCoord.det3 (v1 0) (v1 1) (v2 0) (v2 1) (p 0) (p 1) = Ddet * vOf p := by
  have hD := Ddet_ne_zero
  show (v2 0 - v1 0) * (p 1 - v1 1) - (p 0 - v1 0) * (v2 1 - v1 1) = Ddet * vOf p
  simp only [vOf]
  field_simp
  simp only [Ddet, d2x, d2y, d4x, d4y]
  ring

theorem cross41_eq (p : Plane) :
    Erdos634.CertCoord.det3 (v4 0) (v4 1) (v1 0) (v1 1) (p 0) (p 1) = Ddet * uOf p := by
  have hD := Ddet_ne_zero
  show (v1 0 - v4 0) * (p 1 - v4 1) - (p 0 - v4 0) * (v1 1 - v4 1) = Ddet * uOf p
  simp only [uOf]
  field_simp
  simp only [Ddet, d2x, d2y, d4x, d4y]
  ring

theorem cross23_eq (p : Plane) :
    Erdos634.CertCoord.det3 (v2 0) (v2 1) (v3 0) (v3 1) (p 0) (p 1) = Ddet * (1 - uOf p) := by
  have hD := Ddet_ne_zero
  have hv3 := v3_eq
  show (v3 0 - v2 0) * (p 1 - v2 1) - (p 0 - v2 0) * (v3 1 - v2 1) = Ddet * (1 - uOf p)
  have h30 : v3 0 = v2 0 + v4 0 - v1 0 := by rw [hv3]; simp
  have h31 : v3 1 = v2 1 + v4 1 - v1 1 := by rw [hv3]; simp
  rw [h30, h31]
  simp only [uOf]
  field_simp
  simp only [Ddet, d2x, d2y, d4x, d4y]
  ring

theorem cross34_eq (p : Plane) :
    Erdos634.CertCoord.det3 (v3 0) (v3 1) (v4 0) (v4 1) (p 0) (p 1) = Ddet * (1 - vOf p) := by
  have hD := Ddet_ne_zero
  have hv3 := v3_eq
  show (v4 0 - v3 0) * (p 1 - v3 1) - (p 0 - v3 0) * (v4 1 - v3 1) = Ddet * (1 - vOf p)
  have h30 : v3 0 = v2 0 + v4 0 - v1 0 := by rw [hv3]; simp
  have h31 : v3 1 = v2 1 + v4 1 - v1 1 := by rw [hv3]; simp
  rw [h30, h31]
  simp only [vOf]
  field_simp
  simp only [Ddet, d2x, d2y, d4x, d4y]
  ring

theorem Ddet_pos : 0 < Ddet := by
  show 0 < d2x * d4y - d4x * d2y
  have heq : Erdos634.CertCoord.det3 (v1 0) (v1 1) (v2 0) (v2 1) (v4 0) (v4 1)
      = toR (zcross (toZPt PgramTiling22.q1) (toZPt PgramTiling22.q2) (toZPt PgramTiling22.q4)) :=
    toR_zcross _ _ _
  have hpos : (0:ℝ) < toR (zcross (toZPt PgramTiling22.q1) (toZPt PgramTiling22.q2)
      (toZPt PgramTiling22.q4)) := by
    apply toR_pos; decide
  rw [← heq] at hpos
  simp only [Erdos634.CertCoord.det3, d2x, d2y, d4x, d4y] at *
  convert hpos using 1

theorem mem_carrier_of_cross (q : PgramTiling22.Pt)
    (h1 : PgramTiling22.znonneg (PgramTiling22.cross PgramTiling22.q1 PgramTiling22.q2 q) = true)
    (h2 : PgramTiling22.znonneg (PgramTiling22.cross PgramTiling22.q2 PgramTiling22.q3 q) = true)
    (h3 : PgramTiling22.znonneg (PgramTiling22.cross PgramTiling22.q3 PgramTiling22.q4 q) = true)
    (h4 : PgramTiling22.znonneg (PgramTiling22.cross PgramTiling22.q4 PgramTiling22.q1 q) = true) :
    Erdos634.CertCoord.mkPt (toR (zx (toZPt q))) (toR (zy (toZPt q))) ∈ carrier := by
  set p : Plane := Erdos634.CertCoord.mkPt (toR (zx (toZPt q))) (toR (zy (toZPt q))) with hp
  have hDp := Ddet_pos
  rw [mem_carrier_iff]
  have e1 : Erdos634.CertCoord.det3 (v1 0) (v1 1) (v2 0) (v2 1) (p 0) (p 1)
      = toR (zcross (toZPt PgramTiling22.q1) (toZPt PgramTiling22.q2) (toZPt q)) := by
    rw [hp]; simp only [Erdos634.CertCoord.mkPt_zero, Erdos634.CertCoord.mkPt_one]
    exact toR_zcross _ _ _
  have e2 : Erdos634.CertCoord.det3 (v2 0) (v2 1) (v3 0) (v3 1) (p 0) (p 1)
      = toR (zcross (toZPt PgramTiling22.q2) (toZPt PgramTiling22.q3) (toZPt q)) := by
    rw [hp]; simp only [Erdos634.CertCoord.mkPt_zero, Erdos634.CertCoord.mkPt_one]
    exact toR_zcross _ _ _
  have e3 : Erdos634.CertCoord.det3 (v3 0) (v3 1) (v4 0) (v4 1) (p 0) (p 1)
      = toR (zcross (toZPt PgramTiling22.q3) (toZPt PgramTiling22.q4) (toZPt q)) := by
    rw [hp]; simp only [Erdos634.CertCoord.mkPt_zero, Erdos634.CertCoord.mkPt_one]
    exact toR_zcross _ _ _
  have e4 : Erdos634.CertCoord.det3 (v4 0) (v4 1) (v1 0) (v1 1) (p 0) (p 1)
      = toR (zcross (toZPt PgramTiling22.q4) (toZPt PgramTiling22.q1) (toZPt q)) := by
    rw [hp]; simp only [Erdos634.CertCoord.mkPt_zero, Erdos634.CertCoord.mkPt_one]
    exact toR_zcross _ _ _
  have n1 : (0:ℝ) ≤ toR (zcross (toZPt PgramTiling22.q1) (toZPt PgramTiling22.q2) (toZPt q)) :=
    toR_nonneg h1
  have n2 : (0:ℝ) ≤ toR (zcross (toZPt PgramTiling22.q2) (toZPt PgramTiling22.q3) (toZPt q)) :=
    toR_nonneg h2
  have n3 : (0:ℝ) ≤ toR (zcross (toZPt PgramTiling22.q3) (toZPt PgramTiling22.q4) (toZPt q)) :=
    toR_nonneg h3
  have n4 : (0:ℝ) ≤ toR (zcross (toZPt PgramTiling22.q4) (toZPt PgramTiling22.q1) (toZPt q)) :=
    toR_nonneg h4
  rw [← e1] at n1; rw [← e4] at n4; rw [← e2] at n2; rw [← e3] at n3
  rw [cross12_eq] at n1
  rw [cross41_eq] at n4
  rw [cross23_eq] at n2
  rw [cross34_eq] at n3
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [n4]
  · nlinarith [n2]
  · nlinarith [n1]
  · nlinarith [n3]

theorem all_pieces_inside : ∀ t ∈ PgramTiling22.tiles, PgramTiling22.insideOK t = true := by
  decide

theorem insideOK_vertex {t : PgramTiling22.Tri} (ht : t ∈ PgramTiling22.tiles) (i : Fin 3) :
    PgramTiling22.znonneg (PgramTiling22.cross PgramTiling22.q1 PgramTiling22.q2 (vertexOf t i)) = true
    ∧ PgramTiling22.znonneg (PgramTiling22.cross PgramTiling22.q2 PgramTiling22.q3 (vertexOf t i)) = true
    ∧ PgramTiling22.znonneg (PgramTiling22.cross PgramTiling22.q3 PgramTiling22.q4 (vertexOf t i)) = true
    ∧ PgramTiling22.znonneg (PgramTiling22.cross PgramTiling22.q4 PgramTiling22.q1 (vertexOf t i)) = true := by
  have hins := all_pieces_inside t ht
  simp only [PgramTiling22.insideOK, Bool.and_eq_true, List.all_eq_true] at hins
  have hv : vertexOf t i ∈
      ([PgramTiling22.t1 t, PgramTiling22.t2 t, PgramTiling22.t3 t] : List PgramTiling22.Pt) := by
    fin_cases i <;> simp [vertexOf]
  have h4 := hins.2 (vertexOf t i) hv
  exact ⟨h4.1.1.1, h4.1.1.2, h4.1.2, h4.2⟩

theorem vertexOf_mem_carrier {t : PgramTiling22.Tri} (ht : t ∈ PgramTiling22.tiles) (i : Fin 3) :
    Erdos634.CertCoord.mkPt (toR (zx (toZPt (vertexOf t i)))) (toR (zy (toZPt (vertexOf t i))))
      ∈ carrier := by
  obtain ⟨h1, h2, h3, h4⟩ := insideOK_vertex ht i
  exact mem_carrier_of_cross (vertexOf t i) h1 h2 h3 h4

theorem pieceTri_subset_carrier {t : PgramTiling22.Tri} (ht : t ∈ PgramTiling22.tiles) :
    (pieceTri ht).carrier ⊆ carrier := by
  apply convexHull_min _ convex
  rintro x ⟨k, rfl⟩
  rw [pieceTri_pts t ht k]
  exact vertexOf_mem_carrier ht k

theorem cross_eq_zcross (o a b : PgramTiling22.Pt) :
    PgramTiling22.cross o a b = zcross (toZPt o) (toZPt a) (toZPt b) := rfl

theorem sep_of_sepBy {P Q : PgramTiling22.Pt} {A B : PgramTiling22.Tri}
    (hPQ : (zsub (zx (toZPt P)) (zx (toZPt Q))).1 ^ 2
             ≠ 15 * (zsub (zx (toZPt P)) (zx (toZPt Q))).2 ^ 2
         ∨ (zsub (zy (toZPt P)) (zy (toZPt Q))).1 ^ 2
             ≠ 15 * (zsub (zy (toZPt P)) (zy (toZPt Q))).2 ^ 2)
    (hsep : PgramTiling22.sepBy P Q A B = true)
    (hA : A ∈ PgramTiling22.tiles) (hB : B ∈ PgramTiling22.tiles) :
    ∃ (f : Plane →ᵃ[ℝ] ℝ) (_ : f.linear ≠ 0) (c : ℝ),
      (∀ x ∈ (pieceTri hA).carrier, f x ≤ c) ∧ (∀ x ∈ (pieceTri hB).carrier, c ≤ f x) := by
  set f : Plane →ᵃ[ℝ] ℝ :=
    Erdos634.CertGeom.lineFun (toR (zx (toZPt P))) (toR (zy (toZPt P)))
      (toR (zx (toZPt Q))) (toR (zy (toZPt Q))) with hfdef
  have hflin : f.linear ≠ 0 := Erdos634.Tiling44Bridge.lineFun_ne_zero_of_sq_ne hPQ
  have hfval : ∀ v : PgramTiling22.Pt,
      f (Erdos634.CertCoord.mkPt (toR (zx (toZPt v))) (toR (zy (toZPt v))))
        = toR (PgramTiling22.cross P Q v) := by
    intro v
    rw [hfdef, Erdos634.CertGeom.lineFun_apply, Erdos634.CertCoord.mkPt_zero,
      Erdos634.CertCoord.mkPt_one, cross_eq_zcross]
    exact toR_zcross _ _ _
  have hpts : ∀ (t : PgramTiling22.Tri) (ht : t ∈ PgramTiling22.tiles) (k : Fin 3),
      (pieceTri ht).pts k
        = Erdos634.CertCoord.mkPt (toR (zx (toZPt (vertexOf t k)))) (toR (zy (toZPt (vertexOf t k)))) :=
    fun t ht k => pieceTri_pts t ht k
  simp only [PgramTiling22.sepBy, List.all_eq_true, List.mem_cons, Bool.and_eq_true,
    Bool.or_eq_true, List.map, forall_eq_or_imp] at hsep
  rcases hsep with ⟨hsA, hsB⟩ | ⟨hsA, hsB⟩
  · refine ⟨-f, neg_ne_zero.mpr hflin, 0, ?_, ?_⟩
    · exact Erdos634.CertGeom.le_of_forall_pts_le (-f) (t := pieceTri hA) (c := 0)
        (fun k => by
          rw [Erdos634.Tiling44Bridge.affNeg_apply, hpts A hA k, hfval, neg_le, neg_zero]
          fin_cases k <;> first | exact Erdos634.Z15Real.toR_nonneg hsA.1 | exact Erdos634.Z15Real.toR_nonneg hsA.2.1 | exact Erdos634.Z15Real.toR_nonneg hsA.2.2.1)
    · intro x hx
      have hb := Erdos634.CertGeom.le_of_forall_pts_le f (t := pieceTri hB) (c := 0)
        (fun k => by
          rw [hpts B hB k, hfval]
          fin_cases k <;> first | exact Erdos634.Z15Real.toR_nonpos hsB.1 | exact Erdos634.Z15Real.toR_nonpos hsB.2.1 | exact Erdos634.Z15Real.toR_nonpos hsB.2.2.1)
      have := hb x hx
      rw [Erdos634.Tiling44Bridge.affNeg_apply]
      linarith
  · refine ⟨f, hflin, 0, ?_, ?_⟩
    · exact Erdos634.CertGeom.le_of_forall_pts_le f (t := pieceTri hA) (c := 0)
        (fun k => by
          rw [hpts A hA k, hfval]
          fin_cases k <;> first | exact Erdos634.Z15Real.toR_nonpos hsA.1 | exact Erdos634.Z15Real.toR_nonpos hsA.2.1 | exact Erdos634.Z15Real.toR_nonpos hsA.2.2.1)
    · intro x hx
      have hb := Erdos634.CertGeom.le_of_forall_pts_le (-f) (t := pieceTri hB) (c := 0)
        (fun k => by
          rw [Erdos634.Tiling44Bridge.affNeg_apply, hpts B hB k, hfval, neg_le, neg_zero]
          fin_cases k <;> first | exact Erdos634.Z15Real.toR_nonneg hsB.1 | exact Erdos634.Z15Real.toR_nonneg hsB.2.1 | exact Erdos634.Z15Real.toR_nonneg hsB.2.2.1)
      have := hb x hx
      rw [Erdos634.Tiling44Bridge.affNeg_apply] at this
      linarith

def edgeCands (A B : PgramTiling22.Tri) : List (PgramTiling22.Pt × PgramTiling22.Pt) :=
  [PgramTiling22.edgeOf A 0, PgramTiling22.edgeOf A 1, PgramTiling22.edgeOf A 2,
   PgramTiling22.edgeOf B 0, PgramTiling22.edgeOf B 1, PgramTiling22.edgeOf B 2]

def sqCond (pq : PgramTiling22.Pt × PgramTiling22.Pt) : Bool :=
  decide ((zsub (zx (toZPt pq.1)) (zx (toZPt pq.2))).1 ^ 2
             ≠ 15 * (zsub (zx (toZPt pq.1)) (zx (toZPt pq.2))).2 ^ 2
         ∨ (zsub (zy (toZPt pq.1)) (zy (toZPt pq.2))).1 ^ 2
             ≠ 15 * (zsub (zy (toZPt pq.1)) (zy (toZPt pq.2))).2 ^ 2)

def pairOK (A B : PgramTiling22.Tri) : Bool :=
  (edgeCands A B).any (fun pq => PgramTiling22.sepBy pq.1 pq.2 A B && sqCond pq)

set_option maxRecDepth 4000 in
theorem all_pairs_ok :
    ∀ A ∈ PgramTiling22.tiles, ∀ B ∈ PgramTiling22.tiles, A ≠ B → pairOK A B = true := by
  decide

theorem sqCond_iff (pq : PgramTiling22.Pt × PgramTiling22.Pt) :
    sqCond pq = true ↔
      (zsub (zx (toZPt pq.1)) (zx (toZPt pq.2))).1 ^ 2 ≠ 15 * (zsub (zx (toZPt pq.1)) (zx (toZPt pq.2))).2 ^ 2
        ∨ (zsub (zy (toZPt pq.1)) (zy (toZPt pq.2))).1 ^ 2
            ≠ 15 * (zsub (zy (toZPt pq.1)) (zy (toZPt pq.2))).2 ^ 2 := by
  rw [sqCond, decide_eq_true_iff]

theorem pieces_interiors_disjoint {A B : PgramTiling22.Tri} (hA : A ∈ PgramTiling22.tiles)
    (hB : B ∈ PgramTiling22.tiles) (hne : A ≠ B) :
    Disjoint (interior (pieceTri hA).carrier) (interior (pieceTri hB).carrier) := by
  have hok := all_pairs_ok A hA B hB hne
  simp only [pairOK, List.any_eq_true] at hok
  obtain ⟨pq, hmem, hsep⟩ := hok
  rw [Bool.and_eq_true] at hsep
  obtain ⟨hsepBy, hsq⟩ := hsep
  obtain ⟨f, hf, c, h1, h2⟩ := sep_of_sepBy ((sqCond_iff pq).mp hsq) hsepBy hA hB
  exact Erdos634.CertGeom.interiors_disjoint_of_separating f hf c h1 h2

noncomputable def pieceAt (i : Fin PgramTiling22.tiles.length) : Tri :=
  pieceTri (t := PgramTiling22.tiles[i.val]) (List.getElem_mem i.isLt)

theorem detTri_pieceAt (i : Fin PgramTiling22.tiles.length) :
    Erdos634.AreaDet.detTri (pieceAt i) = toR (PgramTiling22.area2 (PgramTiling22.tiles[i.val])) := by
  unfold pieceAt pieceTri
  rw [Erdos634.CertCoord.detTri_mkTri, det3_eq_toR_cross]
  rfl

theorem foldl_zadd_eq (l : List PgramTiling22.Z15) (acc : PgramTiling22.Z15) :
    l.foldl PgramTiling22.zadd acc = acc + l.sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.sum_cons]
    rw [ih]; apply Prod.ext <;> simp [PgramTiling22.zadd] <;> ring

theorem zsum_eq_sum (l : List PgramTiling22.Z15) : PgramTiling22.zsum l = l.sum := by
  simp only [PgramTiling22.zsum]; rw [foldl_zadd_eq]; simp

theorem pgram_zadd_eq_zreal (u v : PgramTiling22.Z15) : PgramTiling22.zadd u v = zadd u v := rfl

theorem toR_list_sum (l : List PgramTiling22.Z15) : toR l.sum = (l.map toR).sum := by
  induction l with
  | nil => simp [toR]
  | cons a t ih =>
    simp only [List.sum_cons, List.map_cons]
    show toR (a + t.sum) = toR a + (List.map toR t).sum
    rw [show (a + t.sum : PgramTiling22.Z15) = PgramTiling22.zadd a t.sum from rfl,
      pgram_zadd_eq_zreal, toR_add, ih]

theorem area_sum_transfer :
    ∑ i : Fin PgramTiling22.tiles.length, toR (PgramTiling22.area2 (PgramTiling22.tiles[i.val]))
      = toR (PgramTiling22.zsum (PgramTiling22.tiles.map PgramTiling22.area2)) := by
  rw [zsum_eq_sum, toR_list_sum, List.map_map,
    ← List.ofFn_getElem_eq_map PgramTiling22.tiles (toR ∘ PgramTiling22.area2)]
  rfl

theorem area_sum_eq_target :
    ∑ i : Fin PgramTiling22.tiles.length, toR (PgramTiling22.area2 (PgramTiling22.tiles[i.val]))
      = toR PgramTiling22.area2target := by
  rw [area_sum_transfer]
  apply congrArg toR
  have h := PgramTiling22.pgram22_certificate
  simp only [PgramTiling22.checkAll, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

theorem abs_detTri_sum_eq_target :
    ∑ i : Fin PgramTiling22.tiles.length, |Erdos634.AreaDet.detTri (pieceAt i)|
      = |toR PgramTiling22.area2target| := by
  have step : ∑ i : Fin PgramTiling22.tiles.length, |Erdos634.AreaDet.detTri (pieceAt i)|
      = ∑ i : Fin PgramTiling22.tiles.length,
          toR (PgramTiling22.area2 (PgramTiling22.tiles[i.val])) := by
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [detTri_pieceAt]
    exact abs_of_pos (toR_pos (all_pieces_pos _ (List.getElem_mem i.isLt)))
  rw [step, area_sum_eq_target, abs_of_pos]
  apply toR_pos
  decide

noncomputable def dEdge : Plane →ₗ[ℝ] Plane :=
  Erdos634.AreaDet.pb.constr ℝ (fun i : Fin 2 => ![v2 - v1, v4 - v1] i)

noncomputable def dDet : ℝ := LinearMap.det dEdge

theorem dEdge_basis (i : Fin 2) : dEdge (Erdos634.AreaDet.pb i) = ![v2 - v1, v4 - v1] i := by
  simp [dEdge, Module.Basis.constr_basis]

theorem dDet_eq_Ddet : dDet = Ddet := by
  rw [dDet, ← LinearMap.det_toMatrix Erdos634.AreaDet.pb, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, dEdge_basis, Erdos634.AreaDet.pb_repr]
  show (v2 - v1) 0 * (v4 - v1) 1 - (v4 - v1) 0 * (v2 - v1) 1 = Ddet
  show (v2 0 - v1 0) * (v4 1 - v1 1) - (v4 0 - v1 0) * (v2 1 - v1 1) = Ddet
  simp only [Ddet, d2x, d2y, d4x, d4y]

noncomputable def stdSquare : Set Plane :=
  {x : Plane | x 0 ∈ Set.Icc (0:ℝ) 1 ∧ x 1 ∈ Set.Icc (0:ℝ) 1}

theorem stdSquare_eq_preimage :
    stdSquare = (WithLp.ofLp : Plane → (Fin 2 → ℝ)) ⁻¹' (Set.Icc (0 : Fin 2 → ℝ) 1) := by
  ext x
  simp only [stdSquare, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Pi.zero_apply,
    Pi.one_apply]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp_all
  · rintro ⟨h0, h1⟩
    exact ⟨⟨h0 0, h1 0⟩, ⟨h0 1, h1 1⟩⟩

theorem volume_stdSquare : MeasureTheory.volume stdSquare = 1 := by
  rw [stdSquare_eq_preimage, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage]
  · rw [Real.volume_Icc_pi]; simp
  · exact measurableSet_Icc.nullMeasurableSet

theorem dEdge_apply (x : Plane) : dEdge x = x 0 • (v2 - v1) + x 1 • (v4 - v1) := by
  have := Erdos634.AreaDet.pb.constr_apply_fintype ℝ (fun i : Fin 2 => ![v2 - v1, v4 - v1] i) x
  show dEdge x = _
  unfold dEdge
  rw [this]
  simp only [Erdos634.AreaDet.pb.equivFun_apply, Erdos634.AreaDet.pb_repr]
  rw [Fin.sum_univ_two]
  simp

theorem carrier_eq_gimage : carrier = (fun x : Plane => v1 + dEdge x) '' stdSquare := by
  ext p
  simp only [Set.mem_image]
  constructor
  · intro hp
    rw [mem_carrier_iff] at hp
    obtain ⟨h1, h2, h3, h4⟩ := hp
    refine ⟨Erdos634.CertCoord.mkPt (uOf p) (vOf p), ?_, ?_⟩
    · simp only [stdSquare, Set.mem_setOf_eq, Erdos634.CertCoord.mkPt_zero,
        Erdos634.CertCoord.mkPt_one]
      exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    · rw [dEdge_apply, Erdos634.CertCoord.mkPt_zero, Erdos634.CertCoord.mkPt_one]
      show v1 + (uOf p • (v2 - v1) + vOf p • (v4 - v1)) = p
      have heq : v1 + (uOf p • (v2 - v1) + vOf p • (v4 - v1))
          = paramMap (uOf p, vOf p) := by
        show v1 + (uOf p • (v2 - v1) + vOf p • (v4 - v1))
          = v1 + uOf p • (v2 - v1) + vOf p • (v4 - v1)
        abel
      rw [heq, paramMap_uOf_vOf]
  · rintro ⟨x, hx, rfl⟩
    rw [mem_carrier_iff]
    simp only [stdSquare, Set.mem_setOf_eq] at hx
    rw [dEdge_apply]
    have heq : v1 + (x 0 • (v2 - v1) + x 1 • (v4 - v1)) = paramMap (x 0, x 1) := by
      show v1 + (x 0 • (v2 - v1) + x 1 • (v4 - v1)) = v1 + x 0 • (v2 - v1) + x 1 • (v4 - v1)
      abel
    rw [heq]
    obtain ⟨hu', hv'⟩ := paramMap_unique (x 0) (x 1) (paramMap (x 0, x 1)) rfl
    rw [← hu', ← hv']
    exact ⟨hx.1.1, hx.1.2, hx.2.1, hx.2.2⟩

theorem volume_carrier_eq :
    MeasureTheory.volume carrier = ENNReal.ofReal |Ddet| * MeasureTheory.volume stdSquare := by
  rw [carrier_eq_gimage]
  have hcomp : (fun x : Plane => v1 + dEdge x) '' stdSquare
      = (fun h : Plane => v1 + h) '' (dEdge '' stdSquare) := by
    rw [← Set.image_comp]; rfl
  have hpre : (fun h : Plane => v1 + h) '' (dEdge '' stdSquare)
      = (fun h : Plane => (-v1) + h) ⁻¹' (dEdge '' stdSquare) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨(-v1) + y, hy, by abel⟩
  rw [hcomp, hpre, MeasureTheory.measure_preimage_add, MeasureTheory.Measure.addHaar_image_linearMap]
  rw [show LinearMap.det dEdge = Ddet from dDet_eq_Ddet]

theorem volume_carrier_eq_abs_Ddet : MeasureTheory.volume carrier = ENNReal.ofReal |Ddet| := by
  rw [volume_carrier_eq, volume_stdSquare, mul_one]

theorem area2target_eq_two_Ddet : toR PgramTiling22.area2target = 2 * Ddet := by
  have hz : PgramTiling22.area2target
      = zadd (zcross (toZPt PgramTiling22.q1) (toZPt PgramTiling22.q2) (toZPt PgramTiling22.q4))
          (zcross (toZPt PgramTiling22.q1) (toZPt PgramTiling22.q2) (toZPt PgramTiling22.q4)) := by
    decide
  rw [hz, toR_add]
  have heq : Erdos634.CertCoord.det3 (v1 0) (v1 1) (v2 0) (v2 1) (v4 0) (v4 1)
      = toR (zcross (toZPt PgramTiling22.q1) (toZPt PgramTiling22.q2) (toZPt PgramTiling22.q4)) :=
    toR_zcross _ _ _
  have hDdet : Ddet = toR (zcross (toZPt PgramTiling22.q1) (toZPt PgramTiling22.q2)
      (toZPt PgramTiling22.q4)) := by
    show d2x * d4y - d4x * d2y = _
    rw [← heq]
    simp only [Erdos634.CertCoord.det3, d2x, d2y, d4x, d4y]
  rw [hDdet]; ring

theorem hvol_pgram :
    ∑ i : Fin PgramTiling22.tiles.length, volume (pieceAt i).carrier = volume carrier := by
  have hstep : ∀ i, volume (pieceAt i).carrier
      = ENNReal.ofReal (Erdos634.AreaDet.detTri (pieceAt i)) * (1/2 : ENNReal) := by
    intro i
    rw [Erdos634.AreaDet.volume_eq_det_mul, Erdos634.AreaDet.volume_stdCarrier_half]
    congr 1
    rw [abs_of_pos]
    rw [detTri_pieceAt]
    exact toR_pos (all_pieces_pos _ (List.getElem_mem i.isLt))
  simp_rw [hstep]
  rw [← Finset.sum_mul]
  have hpos : ∀ i, 0 < Erdos634.AreaDet.detTri (pieceAt i) := fun i => by
    rw [detTri_pieceAt]; exact toR_pos (all_pieces_pos _ (List.getElem_mem i.isLt))
  have hsum : ∑ i : Fin PgramTiling22.tiles.length,
      ENNReal.ofReal (Erdos634.AreaDet.detTri (pieceAt i))
      = ENNReal.ofReal (∑ i, Erdos634.AreaDet.detTri (pieceAt i)) := by
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro i _
    exact (hpos i).le
  rw [hsum]
  have hsum2 : ∑ i : Fin PgramTiling22.tiles.length, Erdos634.AreaDet.detTri (pieceAt i)
      = toR PgramTiling22.area2target := by
    have habs := abs_detTri_sum_eq_target
    rw [Finset.sum_congr rfl (fun i _ => abs_of_pos (hpos i)),
      abs_of_pos (by apply toR_pos; decide)] at habs
    exact habs
  rw [hsum2, area2target_eq_two_Ddet, volume_carrier_eq_abs_Ddet]
  rw [abs_of_pos (by have := Ddet_pos; linarith)]
  rw [ENNReal.ofReal_mul (by norm_num)]
  rw [show (ENNReal.ofReal (2:ℝ)) = 2 by norm_num [ENNReal.ofReal_eq_ofNat]]
  rw [mul_right_comm, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

theorem tiles_getElem_inj : ∀ i j : Fin PgramTiling22.tiles.length, i ≠ j →
    PgramTiling22.tiles[i.val] ≠ PgramTiling22.tiles[j.val] := by decide

theorem pgram22_covers :
    (⋃ i : Fin PgramTiling22.tiles.length, (pieceAt i).carrier) = carrier :=
  covers_of_volume pieceAt
    (fun i => pieceTri_subset_carrier (List.getElem_mem i.isLt))
    (fun i j hij => pieces_interiors_disjoint (List.getElem_mem i.isLt) (List.getElem_mem j.isLt)
      (tiles_getElem_inj i j hij))
    hvol_pgram

end Erdos634.PgramTiling22Bridge
end PackMod_19_01

section PackMod_19_02
namespace Erdos634.RouteOne

open Erdos634.Geometry

theorem alpha_wall_figure {α β γ : ℝ} (hγ : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (p q r s u : ℕ)
    (hsum : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * γ + (s : ℝ) * Real.pi
      + (u : ℝ) * (2 * Real.pi) = 2 * Real.pi)
    (hp : 1 ≤ p) (hs : 1 ≤ s) :
    u = 0 ∧ s = 1 ∧ ((p = 3 ∧ q = 2 ∧ r = 0) ∨ (p = 1 ∧ q = 1 ∧ r = 1)) := by
  rcases Erdos634.VertexFigureReal.interior_figure_cases_gen hγ hrel hirr p q r s u hsum with
    ⟨hu, hp0, -, -, -⟩ | ⟨hu, hs2, hp0, -, -⟩ | ⟨hu, hs1, hcase⟩ | ⟨-, hs0, -⟩
  · omega
  · omega
  · exact ⟨hu, hs1, hcase⟩
  · omega

theorem alpha_wall_figure_real {N : ℕ} (D : Dissection N) {α β γ : ℝ}
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα2π : α ≠ 2 * Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ2π : β ≠ 2 * Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ2π : γ ≠ 2 * Real.pi) (hγ0 : γ ≠ 0)
    (hπ2π : Real.pi ≠ 2 * Real.pi) (hπ0 : Real.pi ≠ 0) (h2π0 : 2 * Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {v : Plane} (hv : v ∈ interior D.target.carrier)
    (hvals : ∀ i, (D.tile i).localAngle v ∈ ({α, β, γ, Real.pi, 2 * Real.pi, 0} : Finset ℝ))
    (iα : Fin N) (hiα : (D.tile iα).localAngle v = α)
    (iπ : Fin N) (hiπ : (D.tile iπ).localAngle v = Real.pi) :
    ({i | (D.tile i).localAngle v = 2 * Real.pi} : Finset (Fin N)).card = 0 ∧
    ({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card = 1 ∧
    ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 3 ∧
      ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 2 ∧
      ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 0) ∨
     (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 1 ∧
      ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 1 ∧
      ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 1)) := by
  classical
  have hsum := Erdos634.VertexFigureReal.interior_multiplicities_cards D α β γ
    hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0 hγπ hγ2π hγ0 hπ2π hπ0 h2π0 hv hvals
  have hppos : 1 ≤ ({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card :=
    Finset.card_pos.mpr ⟨iα, by simp [hiα]⟩
  have hspos : 1 ≤ ({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card :=
    Finset.card_pos.mpr ⟨iπ, by simp [hiπ]⟩
  obtain ⟨hu, hs, hcase⟩ := alpha_wall_figure hγdef hrel hirr _ _ _ _ _ hsum hppos hspos
  exact ⟨hu, hs, hcase⟩

theorem overshoot_dichotomy (f L : ℝ) (hf : 2 ≤ f)
    (hL : L = f ∨ L = f ^ 2 - 1 ∨ L = f ^ 2) :
    L = f ∨ f < L := by
  rcases hL with rfl | rfl | rfl
  · exact Or.inl rfl
  · right; nlinarith
  · right; nlinarith

theorem E_interior_of_long (f L t : ℝ) (hf : 0 < f) (hfL : f < L) (ht : t = f) :
    0 < t ∧ t < L := ⟨by linarith, by linarith⟩

theorem Tri.carrier_eq_closure_interior (T : Tri) :
    T.carrier = closure (interior T.carrier) := by
  have hconv : Convex ℝ T.carrier := by
    rw [Erdos634.Geometry.Tri.carrier]; exact convex_convexHull ℝ _
  have hne : (interior T.carrier).Nonempty := Erdos634.Geometry.Tri.interior_nonempty T
  have hclosed : IsClosed T.carrier := (Erdos634.Geometry.Tri.isCompact T).isClosed
  rw [hconv.closure_interior_eq_closure_of_nonempty_interior hne, hclosed.closure_eq]

theorem Dissection.not_mem_interior_of_mem {N : ℕ} (D : Dissection N) {i j : Fin N}
    (hij : i ≠ j) {x : Plane} (hx : x ∈ (D.tile i).carrier) :
    x ∉ interior (D.tile j).carrier := by
  intro hxj
  have hx' : x ∈ closure (interior (D.tile i).carrier) := by
    rw [← Tri.carrier_eq_closure_interior]; exact hx
  obtain ⟨y, hyi, hyj⟩ :=
    mem_closure_iff.mp hx' (interior (D.tile j).carrier) isOpen_interior hxj
  exact Set.disjoint_left.mp (D.interiors_disjoint hij) hyj hyi

theorem horizontal_flank (ux uy vx vy s t : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (huy : 0 ≤ uy) (hvy : 0 ≤ vy)
    (hx : s * ux + t * vx = 1) (hy : s * uy + t * vy = 0)
    (hnd : ¬ (uy = 0 ∧ vy = 0)) :
    (uy = 0 ∧ 0 < ux) ∨ (vy = 0 ∧ 0 < vx) := by
  have hsy : s * uy = 0 ∧ t * vy = 0 := by
    constructor <;> nlinarith [mul_nonneg hs huy, mul_nonneg ht hvy]
  rcases eq_or_lt_of_le huy with huy0 | huyp
  · 
    left
    refine ⟨huy0.symm, ?_⟩
    have hvyp : 0 < vy := by
      rcases eq_or_lt_of_le hvy with h | h
      · exact absurd ⟨huy0.symm, h.symm⟩ hnd
      · exact h
    have ht0 : t = 0 := by
      rcases mul_eq_zero.mp hsy.2 with h | h
      · exact h
      · exact absurd h (ne_of_gt hvyp)
    rw [ht0, zero_mul, add_zero] at hx
    rcases eq_or_lt_of_le hs with hs0 | hsp
    · rw [← hs0, zero_mul] at hx; norm_num at hx
    · nlinarith
  · 
    right
    have hs0 : s = 0 := by
      rcases mul_eq_zero.mp hsy.1 with h | h
      · exact h
      · exact absurd h (ne_of_gt huyp)
    rw [hs0, zero_mul, zero_add] at hx hy
    have hvy0 : vy = 0 := by
      rcases mul_eq_zero.mp hsy.2 with h | h
      · rw [h, zero_mul] at hx; norm_num at hx
      · exact h
    refine ⟨hvy0, ?_⟩
    rcases eq_or_lt_of_le ht with ht0 | htp
    · rw [← ht0, zero_mul] at hx; norm_num at hx
    · nlinarith

theorem affine_nonneg_at_zero (A B : ℝ)
    (h : ∀ ε₀ : ℝ, 0 < ε₀ → ∃ ε : ℝ, 0 < ε ∧ ε < ε₀ ∧ 0 ≤ A + B * ε) :
    0 ≤ A := by
  by_contra hA
  push_neg at hA
  rcases le_or_gt B 0 with hB | hB
  · obtain ⟨ε, hε, -, hval⟩ := h 1 one_pos
    nlinarith
  · have hpos : 0 < -A / (2 * B) := div_pos (by linarith) (by linarith)
    obtain ⟨ε, hε, hlt, hval⟩ := h (-A / (2 * B)) hpos
    have hkey : B * ε < -A := by
      have h2B : (0:ℝ) < 2 * B := by linarith
      have := (lt_div_iff₀ h2B).mp hlt
      nlinarith
    linarith

theorem lower_flank_horizontal (ax ay bx by' : ℝ)
    (hor : 0 < ax * by' - ay * bx)
    (hay : 0 ≤ ay) (hby : 0 ≤ by')
    (hcone : 0 ≤ ax * 0 - ay * 1) :
    ay = 0 ∧ 0 < ax := by
  have hay0 : ay = 0 := le_antisymm (by linarith [hcone]) hay
  refine ⟨hay0, ?_⟩
  rw [hay0] at hor
  simp only [zero_mul, sub_zero] at hor
  rcases lt_trichotomy by' 0 with h | h | h
  · linarith
  · rw [h, mul_zero] at hor; linarith
  · nlinarith

theorem cone_forces_horizontal (e1x e1y e2x e2y : ℝ)
    (h1y : 0 ≤ e1y) (h2y : 0 ≤ e2y) (hnd : ¬ (e1y = 0 ∧ e2y = 0))
    (hslim : ∀ δ : ℝ, 0 < δ → ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      0 < c₁ * e1x + c₂ * e2x ∧ c₁ * e1y + c₂ * e2y ≤ δ * (c₁ * e1x + c₂ * e2x)) :
    (e1y = 0 ∧ 0 < e1x) ∨ (e2y = 0 ∧ 0 < e2x) := by
  rcases eq_or_lt_of_le h1y with h1 | h1
  · 
    left
    refine ⟨h1.symm, ?_⟩
    by_contra hx
    push_neg at hx
    have h2pos : 0 < e2y := by
      rcases eq_or_lt_of_le h2y with h2 | h2
      · exact absurd ⟨h1.symm, h2.symm⟩ hnd
      · exact h2
    
    
    obtain ⟨c₁, c₂, hc₁, hc₂, hX, hY⟩ := hslim 1 one_pos
    have hc2e2x : 0 < c₂ * e2x := by nlinarith
    have he2x : 0 < e2x := by
      rcases lt_trichotomy e2x 0 with h | h | h
      · nlinarith
      · rw [h] at hc2e2x; nlinarith
      · exact h
    set δ := e2y / (2 * e2x) with hδ
    have hδpos : 0 < δ := div_pos h2pos (by linarith)
    obtain ⟨d₁, d₂, hd₁, hd₂, hX', hY'⟩ := hslim δ hδpos
    have hd2pos : 0 < d₂ := by
      by_contra hd
      push_neg at hd
      have : d₂ = 0 := le_antisymm hd hd₂
      rw [this] at hX'
      nlinarith
    have hXle : d₁ * e1x + d₂ * e2x ≤ d₂ * e2x := by nlinarith
    have hYval : d₁ * e1y + d₂ * e2y = d₂ * e2y := by rw [← h1]; ring
    rw [hYval] at hY'
    have : d₂ * e2y ≤ δ * (d₂ * e2x) := by nlinarith
    rw [hδ] at this
    have hrw : e2y / (2 * e2x) * (d₂ * e2x) = d₂ * e2y / 2 := by
      field_simp
    rw [hrw] at this
    nlinarith
  · 
    rcases eq_or_lt_of_le h2y with h2 | h2
    · right
      refine ⟨h2.symm, ?_⟩
      by_contra hx
      push_neg at hx
      obtain ⟨c₁, c₂, hc₁, hc₂, hX, hY⟩ := hslim 1 one_pos
      have hc1e1x : 0 < c₁ * e1x := by nlinarith
      have he1x : 0 < e1x := by
        rcases lt_trichotomy e1x 0 with h | h | h
        · nlinarith
        · rw [h] at hc1e1x; nlinarith
        · exact h
      set δ := e1y / (2 * e1x) with hδ
      have hδpos : 0 < δ := div_pos h1 (by linarith)
      obtain ⟨d₁, d₂, hd₁, hd₂, hX', hY'⟩ := hslim δ hδpos
      have hd1pos : 0 < d₁ := by
        by_contra hd
        push_neg at hd
        have : d₁ = 0 := le_antisymm hd hd₁
        rw [this] at hX'
        nlinarith
      have hYval : d₁ * e1y + d₂ * e2y = d₁ * e1y := by rw [← h2]; ring
      rw [hYval] at hY'
      have hXle : d₁ * e1x + d₂ * e2x ≤ d₁ * e1x := by nlinarith
      have : d₁ * e1y ≤ δ * (d₁ * e1x) := by
        nlinarith [mul_le_mul_of_nonneg_left hXle hδpos.le]
      rw [hδ] at this
      have hrw : e1y / (2 * e1x) * (d₁ * e1x) = d₁ * e1y / 2 := by
        field_simp
      rw [hrw] at this
      nlinarith
    · 
      exfalso
      set M := |e1x| + |e2x| + 1 with hM
      have hMpos : 0 < M := by rw [hM]; positivity
      set m := min e1y e2y with hm
      have hmpos : 0 < m := by rw [hm]; exact lt_min h1 h2
      obtain ⟨c₁, c₂, hc₁, hc₂, hX, hY⟩ := hslim (m / (2 * M)) (by positivity)
      have hsum : 0 < c₁ + c₂ := by
        by_contra hcs
        push_neg at hcs
        have : c₁ = 0 ∧ c₂ = 0 := by constructor <;> linarith
        rw [this.1, this.2] at hX; norm_num at hX
      have hXbound : c₁ * e1x + c₂ * e2x ≤ (c₁ + c₂) * M := by
        have h1' : c₁ * e1x ≤ c₁ * |e1x| := by
          apply mul_le_mul_of_nonneg_left (le_abs_self _) hc₁
        have h2' : c₂ * e2x ≤ c₂ * |e2x| := by
          apply mul_le_mul_of_nonneg_left (le_abs_self _) hc₂
        rw [hM]; nlinarith [abs_nonneg e1x, abs_nonneg e2x]
      have hYbound : (c₁ + c₂) * m ≤ c₁ * e1y + c₂ * e2y := by
        have := min_le_left e1y e2y
        have := min_le_right e1y e2y
        rw [hm]; nlinarith
      have hstep : m / (2 * M) * (c₁ * e1x + c₂ * e2x)
          ≤ m / (2 * M) * ((c₁ + c₂) * M) := by
        apply mul_le_mul_of_nonneg_left hXbound
        positivity
      have hrw2 : m / (2 * M) * ((c₁ + c₂) * M) = (c₁ + c₂) * m / 2 := by
        field_simp
      rw [hrw2] at hstep
      nlinarith [mul_pos hsum hmpos]

theorem wall_descent (S : ℕ → Prop) (hstep : ∀ n, S (n + 1) → S n) (hterm : ¬ S 0) :
    ∀ n, ¬ S n := by
  intro n
  induction n with
  | zero => exact hterm
  | succ k ih => exact fun h => ih (hstep k h)

theorem sub_vertex_eq_combo (T : Tri) (k : Fin 3) (q : Plane) :
    q - T.pts k
      = T.basis.coord (k + 1) q • (T.pts (k + 1) - T.pts k)
        + T.basis.coord (k + 2) q • (T.pts (k + 2) - T.pts k) := by
  have hsum : ∑ i, T.basis.coord i q = 1 := T.basis.sum_coord_apply_eq_one q
  have hq : ∑ i, T.basis.coord i q • T.pts i = q := T.basis.linear_combination_coord_eq_self q
  have hdec : q - T.pts k = ∑ i, T.basis.coord i q • (T.pts i - T.pts k) := by
    simp only [smul_sub, Finset.sum_sub_distrib, hq, ← Finset.sum_smul, hsum, one_smul]
  have hfin : ∀ j : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 := by
    have h : ∀ u v : Fin 3, v = u ∨ v = u + 1 ∨ v = u + 2 := by decide
    exact fun j => h k j
  have hne : ∀ x : Fin 3, (x + 1 ≠ x) ∧ (x + 2 ≠ x) ∧ (x + 1 ≠ x + 2) := by decide
  obtain ⟨hne1, hne2, hne12⟩ := hne k
  rw [hdec, Finset.sum_eq_add_of_mem (k + 1) (k + 2) (Finset.mem_univ _) (Finset.mem_univ _)
    hne12 ?_]
  intro j _ hj
  rcases hfin j with rfl | rfl | rfl
  · simp
  · exact absurd rfl (hj.1)
  · exact absurd rfl (hj.2)

theorem cone_hyp_of_tangential (T : Tri) (k : Fin 3)
    (h : ∀ δ : ℝ, 0 < δ → ∃ q : Plane, q ∈ T.carrier ∧
      0 < (q - T.pts k) 0 ∧ (q - T.pts k) 1 ≤ δ * ((q - T.pts k) 0)) :
    ∀ δ : ℝ, 0 < δ → ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      0 < c₁ * ((T.pts (k + 1) - T.pts k) 0) + c₂ * ((T.pts (k + 2) - T.pts k) 0) ∧
      c₁ * ((T.pts (k + 1) - T.pts k) 1) + c₂ * ((T.pts (k + 2) - T.pts k) 1)
        ≤ δ * (c₁ * ((T.pts (k + 1) - T.pts k) 0)
             + c₂ * ((T.pts (k + 2) - T.pts k) 0)) := by
  intro δ hδ
  obtain ⟨q, hq, hx, hy⟩ := h δ hδ
  have hnn : ∀ i, 0 ≤ T.basis.coord i q := by
    rw [T.carrier_eq_nonneg_coord] at hq; exact hq
  have h0 := congrArg (fun v : Plane => v 0) (sub_vertex_eq_combo T k q)
  have h1 := congrArg (fun v : Plane => v 1) (sub_vertex_eq_combo T k q)
  simp only at h0 h1
  rw [h0] at hx
  rw [h0, h1] at hy
  exact ⟨T.basis.coord (k + 1) q, T.basis.coord (k + 2) q, hnn _, hnn _, hx, hy⟩

theorem flank_along_line (T : Tri) (k : Fin 3)
    (h1y : 0 ≤ (T.pts (k + 1) - T.pts k) 1) (h2y : 0 ≤ (T.pts (k + 2) - T.pts k) 1)
    (hnd : ¬ ((T.pts (k + 1) - T.pts k) 1 = 0 ∧ (T.pts (k + 2) - T.pts k) 1 = 0))
    (htan : ∀ δ : ℝ, 0 < δ → ∃ q : Plane, q ∈ T.carrier ∧
      0 < (q - T.pts k) 0 ∧ (q - T.pts k) 1 ≤ δ * ((q - T.pts k) 0)) :
    ((T.pts (k + 1) - T.pts k) 1 = 0 ∧ 0 < (T.pts (k + 1) - T.pts k) 0) ∨
    ((T.pts (k + 2) - T.pts k) 1 = 0 ∧ 0 < (T.pts (k + 2) - T.pts k) 0) :=
  cone_forces_horizontal _ _ _ _ h1y h2y hnd (cone_hyp_of_tangential T k htan)

theorem pigeonhole_tangential {N : ℕ} (D : Dissection N) (V : Plane) (pick : ℕ → Plane)
    (g : ℕ → Fin N) (hg : ∀ n, pick n ∈ (D.tile (g n)).carrier)
    (hx : ∀ n, 0 < (pick n - V) 0)
    (hslope : ∀ n, (pick n - V) 1 ≤ (1 / (n + 1 : ℝ)) * ((pick n - V) 0)) :
    ∃ i : Fin N, ∀ δ : ℝ, 0 < δ → ∃ q : Plane, q ∈ (D.tile i).carrier ∧
      0 < (q - V) 0 ∧ (q - V) 1 ≤ δ * ((q - V) 0) := by
  classical
  obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber g
  refine ⟨i, ?_⟩
  intro δ hδ
  
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ)
  have hinf : (g ⁻¹' {i}).Infinite := Set.infinite_coe_iff.mp hi
  obtain ⟨n, hn, hnM⟩ := hinf.exists_gt M
  refine ⟨pick n, ?_, hx n, ?_⟩
  · have : g n = i := hn
    rw [← this]; exact hg n
  · refine le_trans (hslope n) ?_
    have hn1 : (0:ℝ) < n + 1 := by positivity
    have hle : 1 / (n + 1 : ℝ) ≤ δ := by
      rw [div_le_iff₀ hn1]
      have hMn : (M : ℝ) < n := by exact_mod_cast hnM
      have : 1 / δ < (n : ℝ) := lt_trans hM hMn
      rw [div_lt_iff₀ hδ] at this
      nlinarith
    exact mul_le_mul_of_nonneg_right hle (hx n).le

theorem edge_dir_nonneg_of_local (V W : Plane)
    (hloc : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ ((AffineMap.lineMap V W t : Plane) - V) 1) :
    0 ≤ (W - V) 1 := by
  have hval : ∀ t : ℝ, ((AffineMap.lineMap V W t : Plane) - V) 1 = t * ((W - V) 1) := by
    intro t
    have hlm : (AffineMap.lineMap V W t : Plane) - V = t • (W - V) := by
      simp [AffineMap.lineMap_apply, vsub_eq_sub]
    rw [hlm]; rfl
  by_contra hneg
  push_neg at hneg
  have := hloc (1/2) (by norm_num) (by norm_num)
  rw [hval] at this
  nlinarith

theorem no_downward_edge (T : Tri) (k : Fin 3)
    (h1 : ∀ t : ℝ, 0 < t → t < 1 →
      0 ≤ ((AffineMap.lineMap (T.pts k) (T.pts (k + 1)) t : Plane) - T.pts k) 1)
    (h2 : ∀ t : ℝ, 0 < t → t < 1 →
      0 ≤ ((AffineMap.lineMap (T.pts k) (T.pts (k + 2)) t : Plane) - T.pts k) 1) :
    0 ≤ (T.pts (k + 1) - T.pts k) 1 ∧ 0 ≤ (T.pts (k + 2) - T.pts k) 1 :=
  ⟨edge_dir_nonneg_of_local _ _ h1, edge_dir_nonneg_of_local _ _ h2⟩

theorem advance_count_bounded (a L : ℝ) (ha : 0 < a) (n : ℕ) (hfit : (n : ℝ) * a ≤ L) :
    (n : ℝ) ≤ L / a := by
  rw [le_div_iff₀ ha]; exact hfit

theorem exists_terminal_step (a L : ℝ) (ha : 0 < a) :
    ∃ n : ℕ, L < (n : ℝ) * a := by
  obtain ⟨n, hn⟩ := exists_nat_gt (L / a)
  refine ⟨n, ?_⟩
  rw [div_lt_iff₀ ha] at hn
  exact hn

theorem overshoot_leaves (y₀ slope t : ℝ) (hy : y₀ = 0) (hslope : slope < 0) (ht : 0 < t) :
    y₀ + slope * t < 0 := by
  rw [hy, zero_add]; exact mul_neg_of_neg_of_pos hslope ht

theorem advance_positions (x a : ℝ) (ha : 0 < a) :
    x < x + a ∧ (x + a) - x = a := ⟨by linarith, by ring⟩

theorem produced_edge_blocks (Vx Ex a : ℝ) (ha : 0 < a) (hE : Ex = Vx + a) :
    Ex - Vx = a ∧ Vx < Ex := by
  constructor
  · rw [hE]; ring
  · rw [hE]; linarith

theorem descent_step (S : ℕ → Prop) (fig : ℕ → Prop) (inWall : ℕ → Prop)
    (hfig : ∀ n, S (n + 1) → fig n) (hin : ∀ n, S (n + 1) → inWall n)
    (htri : ∀ n, fig n → inWall n → S (n + 1) → S n) :
    ∀ n, S (n + 1) → S n :=
  fun n h => htri n (hfig n h) (hin n h) h

theorem route_one_closes (S : ℕ → Prop) (fig inWall : ℕ → Prop)
    (hfig : ∀ n, S (n + 1) → fig n) (hin : ∀ n, S (n + 1) → inWall n)
    (htri : ∀ n, fig n → inWall n → S (n + 1) → S n) (hterm : ¬ S 0) :
    ∀ n, ¬ S n :=
  wall_descent S (descent_step S fig inWall hfig hin htri) hterm

theorem covered_of_mem_target {N : ℕ} (D : Dissection N) {q : Plane}
    (hq : q ∈ D.target.carrier) : ∃ i : Fin N, q ∈ (D.tile i).carrier := by
  have := D.covers
  rw [Set.ext_iff] at this
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ((this q).mpr hq)
  exact ⟨i, hi⟩

theorem approach_covered {N : ℕ} (D : Dissection N) {V : Plane}
    (hV : V ∈ interior D.target.carrier) :
    ∃ r : ℝ, 0 < r ∧ ∀ q : Plane, dist q V < r → ∃ i : Fin N, q ∈ (D.tile i).carrier := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp isOpen_interior V hV
  refine ⟨r, hr, fun q hq => ?_⟩
  exact covered_of_mem_target D (interior_subset (hsub (Metric.mem_ball.mpr hq)))

theorem above_line_of_below_tile {N : ℕ} (D : Dissection N) {i j : Fin N} (hij : i ≠ j)
    {q : Plane} (hq : q ∈ (D.tile i).carrier)
    (hbelow : q ∈ interior (D.tile j).carrier) : False :=
  Dissection.not_mem_interior_of_mem D hij hq hbelow

theorem fig_of_witnesses {N : ℕ} (D : Dissection N) {α β γ : ℝ}
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα2π : α ≠ 2 * Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ2π : β ≠ 2 * Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ2π : γ ≠ 2 * Real.pi) (hγ0 : γ ≠ 0)
    (hπ2π : Real.pi ≠ 2 * Real.pi) (hπ0 : Real.pi ≠ 0) (h2π0 : 2 * Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {E : Plane} (hE : E ∈ interior D.target.carrier)
    (hvals : ∀ i, (D.tile i).localAngle E ∈ ({α, β, γ, Real.pi, 2 * Real.pi, 0} : Finset ℝ))
    (iα iπ : Fin N) (hiα : (D.tile iα).localAngle E = α)
    (hiπ : (D.tile iπ).localAngle E = Real.pi) :
    ({i | (D.tile i).localAngle E = 2 * Real.pi} : Finset (Fin N)).card = 0 ∧
    ({i | (D.tile i).localAngle E = Real.pi} : Finset (Fin N)).card = 1 :=
  let h := alpha_wall_figure_real D hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0 hγπ hγ2π hγ0
    hπ2π hπ0 h2π0 hγdef hrel hirr hE hvals iα hiα iπ hiπ
  ⟨h.1, h.2.1⟩

theorem alpha_not_from_advancing (T : Tri) (j : Fin 3) {α β γ : ℝ}
    (h1 : Erdos634.TilePlacement.sideOpp T j < Erdos634.TilePlacement.sideOpp T (j + 1))
    (h2 : Erdos634.TilePlacement.sideOpp T (j + 1) < Erdos634.TilePlacement.sideOpp T (j + 2))
    (hapex : Erdos634.TilePlacement.angleAt T j = α)
    (hmem1 : Erdos634.TilePlacement.angleAt T (j + 1) = α ∨
      Erdos634.TilePlacement.angleAt T (j + 1) = β ∨
      Erdos634.TilePlacement.angleAt T (j + 1) = γ)
    (hmem2 : Erdos634.TilePlacement.angleAt T (j + 2) = α ∨
      Erdos634.TilePlacement.angleAt T (j + 2) = β ∨
      Erdos634.TilePlacement.angleAt T (j + 2) = γ)
    (hne : α ≠ β) (hne2 : α ≠ γ) :
    T.localAngle (T.pts (j + 1)) ≠ α ∧ T.localAngle (T.pts (j + 2)) ≠ α := by
  obtain ⟨g1, g2⟩ := Erdos634.MarchFlank.presents_beta_or_gamma T j h1 h2 hapex hmem1 hmem2
  constructor
  · rcases g1 with h | h <;> rw [h] <;> [exact fun hc => hne hc.symm; exact fun hc => hne2 hc.symm]
  · rcases g2 with h | h <;> rw [h] <;> [exact fun hc => hne hc.symm; exact fun hc => hne2 hc.symm]

theorem advance_injective (x a : ℝ) (ha : 0 < a) {m n : ℕ} (hmn : m ≠ n) :
    x + (m : ℝ) * a ≠ x + (n : ℝ) * a := by
  intro h
  have : (m : ℝ) = n := by
    have h' : (m : ℝ) * a = (n : ℝ) * a := by linarith
    exact mul_right_cancel₀ (ne_of_gt ha) h'
  exact hmn (Nat.cast_injective this)

theorem advance_count_le_run {L : ℕ} (steps : ℕ) (edge : Fin steps → Fin L)
    (hinj : Function.Injective edge) : steps ≤ L :=
  Fintype.card_fin steps ▸ Fintype.card_fin L ▸ Fintype.card_le_of_injective edge hinj

theorem terminus_of_run_length {L : ℕ} (S : ℕ → Prop)
    (hcount : ∀ n, S n → ∃ edge : Fin n → Fin L, Function.Injective edge) :
    ¬ S (L + 1) := by
  intro h
  obtain ⟨edge, hinj⟩ := hcount (L + 1) h
  have := advance_count_le_run (L + 1) edge hinj
  omega

theorem not_both_horizontal (T : Tri) (k : Fin 3) :
    ¬ ((T.pts (k + 1) - T.pts k) 1 = 0 ∧ (T.pts (k + 2) - T.pts k) 1 = 0) := by
  rintro ⟨h1, h2⟩
  have hcross : Erdos634.Geometry.cross (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k) = 0 := by
    unfold Erdos634.Geometry.cross
    rw [h1, h2]; ring
  rw [T.det_cyclic k] at hcross
  exact T.det_ne_zero hcross

theorem flank_along_line' (T : Tri) (k : Fin 3)
    (h1y : 0 ≤ (T.pts (k + 1) - T.pts k) 1) (h2y : 0 ≤ (T.pts (k + 2) - T.pts k) 1)
    (htan : ∀ δ : ℝ, 0 < δ → ∃ q : Plane, q ∈ T.carrier ∧
      0 < (q - T.pts k) 0 ∧ (q - T.pts k) 1 ≤ δ * ((q - T.pts k) 0)) :
    ((T.pts (k + 1) - T.pts k) 1 = 0 ∧ 0 < (T.pts (k + 1) - T.pts k) 0) ∨
    ((T.pts (k + 2) - T.pts k) 1 = 0 ∧ 0 < (T.pts (k + 2) - T.pts k) 0) :=
  flank_along_line T k h1y h2y (not_both_horizontal T k) htan

theorem route_one_closes' (S : ℕ → Prop) (inWall : ℕ → Prop)
    (hin : ∀ n, S (n + 1) → inWall n)
    (htri : ∀ n, inWall n → S (n + 1) → S n) (hterm : ¬ S 0) :
    ∀ n, ¬ S n :=
  wall_descent S (fun n h => htri n (hin n h) h) hterm

theorem approach_points_covered {N : ℕ} (D : Dissection N) {V : Plane}
    (hV : V ∈ interior D.target.carrier) (w : Plane) (hw : w ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t < r →
      ∃ i : Fin N, V + t • w ∈ (D.tile i).carrier := by
  obtain ⟨ρ, hρ, hsub⟩ := approach_covered D hV
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  refine ⟨ρ / ‖w‖, by positivity, ?_⟩
  intro t ht htr
  refine hsub (V + t • w) ?_
  rw [dist_eq_norm]
  have : V + t • w - V = t • w := by abel
  rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  calc t * ‖w‖ < (ρ / ‖w‖) * ‖w‖ := by exact mul_lt_mul_of_pos_right htr hwpos
    _ = ρ := div_mul_cancel₀ ρ (ne_of_gt hwpos)

theorem weakly_upward_of_above (T : Tri) (k : Fin 3)
    (habove : ∀ q : Plane, q ∈ T.carrier → 0 ≤ (q - T.pts k) 1) :
    0 ≤ (T.pts (k + 1) - T.pts k) 1 ∧ 0 ≤ (T.pts (k + 2) - T.pts k) 1 := by
  constructor
  · have hmem : T.pts (k + 1) ∈ T.carrier := by
      rw [Erdos634.Geometry.Tri.carrier]
      exact subset_convexHull ℝ _ ⟨k + 1, rfl⟩
    exact habove _ hmem
  · have hmem : T.pts (k + 2) ∈ T.carrier := by
      rw [Erdos634.Geometry.Tri.carrier]
      exact subset_convexHull ℝ _ ⟨k + 2, rfl⟩
    exact habove _ hmem

theorem escape_flank (T : Tri) (k : Fin 3)
    (habove : ∀ q : Plane, q ∈ T.carrier → 0 ≤ (q - T.pts k) 1)
    (htan : ∀ δ : ℝ, 0 < δ → ∃ q : Plane, q ∈ T.carrier ∧
      0 < (q - T.pts k) 0 ∧ (q - T.pts k) 1 ≤ δ * ((q - T.pts k) 0)) :
    ((T.pts (k + 1) - T.pts k) 1 = 0 ∧ 0 < (T.pts (k + 1) - T.pts k) 0) ∨
    ((T.pts (k + 2) - T.pts k) 1 = 0 ∧ 0 < (T.pts (k + 2) - T.pts k) 0) :=
  flank_along_line' T k (weakly_upward_of_above T k habove).1
    (weakly_upward_of_above T k habove).2 htan

theorem not_below_of_contains_above (T : Tri) {V q : Plane}
    (hq : q ∈ T.carrier) (hpos : 0 < (q - V) 1)
    (hbelow : ∀ y : Plane, y ∈ T.carrier → (y - V) 1 ≤ 0) : False :=
  absurd (hbelow q hq) (not_le.mpr hpos)

theorem serving_tile_is_upper {N : ℕ} (D : Dissection N) (V : Plane) (pick : ℕ → Plane)
    (g : ℕ → Fin N) (hg : ∀ n, pick n ∈ (D.tile (g n)).carrier)
    (hpos : ∀ n, 0 < (pick n - V) 1)
    (b : Fin N) (hb : ∀ y : Plane, y ∈ (D.tile b).carrier → (y - V) 1 ≤ 0) :
    ∀ n, g n ≠ b := by
  intro n hn
  exact not_below_of_contains_above (D.tile b) (hn ▸ hg n) (hpos n) hb

theorem route_one_flank_identified {N : ℕ} (D : Dissection N) (V : Plane)
    (pick : ℕ → Plane) (g : ℕ → Fin N) (hg : ∀ n, pick n ∈ (D.tile (g n)).carrier)
    (hposx : ∀ n, 0 < (pick n - V) 0)
    (hslope : ∀ n, (pick n - V) 1 ≤ (1 / (n + 1 : ℝ)) * ((pick n - V) 0))
    (i : Fin N) (k : Fin 3) (hvert : (D.tile i).pts k = V)
    (hserve : ∀ δ : ℝ, 0 < δ → ∃ q : Plane, q ∈ (D.tile i).carrier ∧
      0 < (q - V) 0 ∧ (q - V) 1 ≤ δ * ((q - V) 0))
    (habove : ∀ q : Plane, q ∈ (D.tile i).carrier → 0 ≤ (q - V) 1) :
    (((D.tile i).pts (k + 1) - V) 1 = 0 ∧ 0 < ((D.tile i).pts (k + 1) - V) 0) ∨
    (((D.tile i).pts (k + 2) - V) 1 = 0 ∧ 0 < ((D.tile i).pts (k + 2) - V) 0) := by
  have h := escape_flank (D.tile i) k (by rw [hvert]; exact habove) (by rw [hvert]; exact hserve)
  rw [hvert] at h
  exact h

theorem serving_has_vertex {N : ℕ} (D : Dissection N) (i : Fin N) (V : Plane)
    (hne0 : (D.tile i).localAngle V ≠ 0)
    (hne2pi : (D.tile i).localAngle V ≠ 2 * Real.pi)
    (hnepi : (D.tile i).localAngle V ≠ Real.pi) :
    ∃ k : Fin 3, (D.tile i).pts k = V := by
  rcases Erdos634.PinPlumbing.localAngle_cases (D.tile i) V with ⟨j, hj, -⟩ | h | h | h
  · exact ⟨j, hj.symm⟩
  · exact absurd h hne2pi
  · exact absurd h hnepi
  · exact absurd h hne0

theorem not_straight_of_unique {N : ℕ} (D : Dissection N) (V : Plane)
    (hcard : ({i | (D.tile i).localAngle V = Real.pi} : Finset (Fin N)).card = 1)
    (b : Fin N) (hb : (D.tile b).localAngle V = Real.pi)
    (i : Fin N) (hib : i ≠ b) :
    (D.tile i).localAngle V ≠ Real.pi := by
  classical
  intro hi
  have hsub : ({i, b} : Finset (Fin N))
      ⊆ ({j | (D.tile j).localAngle V = Real.pi} : Finset (Fin N)) := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl
    · simpa using hi
    · simpa using hb
  have h2 : ({i, b} : Finset (Fin N)).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simpa using hib), Finset.card_singleton]
  have := Finset.card_le_card hsub
  omega

theorem route_one_flank_composed {N : ℕ} (D : Dissection N) (V : Plane) (i b : Fin N)
    (hib : i ≠ b)
    (hcard : ({j | (D.tile j).localAngle V = Real.pi} : Finset (Fin N)).card = 1)
    (hb : (D.tile b).localAngle V = Real.pi)
    (hne0 : (D.tile i).localAngle V ≠ 0)
    (hne2pi : (D.tile i).localAngle V ≠ 2 * Real.pi)
    (hserve : ∀ δ : ℝ, 0 < δ → ∃ q : Plane, q ∈ (D.tile i).carrier ∧
      0 < (q - V) 0 ∧ (q - V) 1 ≤ δ * ((q - V) 0))
    (habove : ∀ q : Plane, q ∈ (D.tile i).carrier → 0 ≤ (q - V) 1) :
    ∃ k : Fin 3, (D.tile i).pts k = V ∧
      ((((D.tile i).pts (k + 1) - V) 1 = 0 ∧ 0 < ((D.tile i).pts (k + 1) - V) 0) ∨
       (((D.tile i).pts (k + 2) - V) 1 = 0 ∧ 0 < ((D.tile i).pts (k + 2) - V) 0)) := by
  obtain ⟨k, hk⟩ := serving_has_vertex D i V hne0 hne2pi
    (not_straight_of_unique D V hcard b hb i hib)
  refine ⟨k, hk, ?_⟩
  have h := escape_flank (D.tile i) k (by rw [hk]; exact habove) (by rw [hk]; exact hserve)
  rw [hk] at h
  exact h

structure EscapeData {N : ℕ} (D : Dissection N) where
  
  V : Plane
  
  i : Fin N
  
  b : Fin N
  
  hib : i ≠ b
  
  hV : V ∈ interior D.target.carrier
  
  hb : (D.tile b).localAngle V = Real.pi
  
  hcard : ({j | (D.tile j).localAngle V = Real.pi} : Finset (Fin N)).card = 1
  
  hne0 : (D.tile i).localAngle V ≠ 0
  
  hne2pi : (D.tile i).localAngle V ≠ 2 * Real.pi
  
  hserve : ∀ δ : ℝ, 0 < δ → ∃ q : Plane, q ∈ (D.tile i).carrier ∧
    0 < (q - V) 0 ∧ (q - V) 1 ≤ δ * ((q - V) 0)
  
  habove : ∀ q : Plane, q ∈ (D.tile i).carrier → 0 ≤ (q - V) 1

theorem escape_data_flank {N : ℕ} (D : Dissection N) (E : EscapeData D) :
    ∃ k : Fin 3, (D.tile E.i).pts k = E.V ∧
      ((((D.tile E.i).pts (k + 1) - E.V) 1 = 0 ∧ 0 < ((D.tile E.i).pts (k + 1) - E.V) 0) ∨
       (((D.tile E.i).pts (k + 2) - E.V) 1 = 0 ∧ 0 < ((D.tile E.i).pts (k + 2) - E.V) 0)) :=
  route_one_flank_composed D E.V E.i E.b E.hib E.hcard E.hb E.hne0 E.hne2pi E.hserve E.habove

theorem route_one_given_attachment {N : ℕ} (D : Dissection N)
    (attach : Nonempty (EscapeData D)) :
    ∃ (E : EscapeData D) (k : Fin 3), (D.tile E.i).pts k = E.V :=
  by
  obtain ⟨E⟩ := attach
  obtain ⟨k, hk, -⟩ := escape_data_flank D E
  exact ⟨E, k, hk⟩

theorem mem_of_approach (T : Tri) {V : Plane}
    (h : ∀ r : ℝ, 0 < r → ∃ q : Plane, q ∈ T.carrier ∧ dist q V < r) :
    V ∈ T.carrier := by
  have hclosed : IsClosed T.carrier := (Erdos634.Geometry.Tri.isCompact T).isClosed
  rw [← hclosed.closure_eq]
  exact Metric.mem_closure_iff.mpr (fun r hr => by
    obtain ⟨q, hq, hd⟩ := h r hr
    exact ⟨q, hq, by rwa [dist_comm]⟩)

theorem serving_ne_two_pi {N : ℕ} (D : Dissection N) {i b : Fin N} (hib : i ≠ b)
    {V : Plane} (hVb : V ∈ (D.tile b).carrier) :
    (D.tile i).localAngle V ≠ 2 * Real.pi := by
  classical
  intro h2
  rw [Erdos634.Geometry.Tri.localAngle] at h2
  split at h2
  · rename_i hv
    have hle := EuclideanGeometry.angle_le_pi ((D.tile i).pts (hv.choose + 1))
      ((D.tile i).pts hv.choose) ((D.tile i).pts (hv.choose + 2))
    have hpi := Real.pi_pos
    rw [Erdos634.Geometry.cornerAngle] at h2
    rw [h2] at hle; linarith
  · split at h2
    · rename_i hpos
      obtain ⟨r, hr, hsub⟩ := (D.tile i).ball_subset_of_pos hpos
      have hVi : V ∈ interior (D.tile i).carrier :=
        mem_interior.mpr ⟨Metric.ball V r, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
      exact Dissection.not_mem_interior_of_mem D (Ne.symm hib) hVb hVi
    · split at h2
      · have := Real.pi_pos; linarith
      · have := Real.pi_pos; linarith

theorem serving_ne_zero {N : ℕ} (D : Dissection N) (i : Fin N) {V : Plane}
    (h : ∀ r : ℝ, 0 < r → ∃ q : Plane, q ∈ (D.tile i).carrier ∧ dist q V < r) :
    (D.tile i).localAngle V ≠ 0 :=
  Erdos634.MarchFlank.localAngle_ne_zero_of_mem _ (mem_of_approach _ h)

theorem pigeonhole_wall {N : ℕ} (D : Dissection N) (V : Plane) (pick : ℕ → Plane)
    (g : ℕ → Fin N) (hg : ∀ n, pick n ∈ (D.tile (g n)).carrier)
    (hx : ∀ n, 0 < (pick n - V) 0)
    (hslope : ∀ n, (pick n - V) 1 ≤ (1 / (n + 1 : ℝ)) * ((pick n - V) 0))
    (hnear : ∀ n, dist (pick n) V < 1 / (n + 1 : ℝ))
    (hpos : ∀ n, 0 < (pick n - V) 1) :
    ∃ i : Fin N,
      (∀ δ : ℝ, 0 < δ → ∃ q : Plane, q ∈ (D.tile i).carrier ∧
        0 < (q - V) 0 ∧ (q - V) 1 ≤ δ * ((q - V) 0)) ∧
      (∀ r : ℝ, 0 < r → ∃ q : Plane, q ∈ (D.tile i).carrier ∧ dist q V < r) ∧
      (∃ q : Plane, q ∈ (D.tile i).carrier ∧ 0 < (q - V) 1) ∧ (∃ n, g n = i) := by
  classical
  obtain ⟨i, hi⟩ := Finite.exists_infinite_fiber g
  have hinf : (g ⁻¹' {i}).Infinite := Set.infinite_coe_iff.mp hi
  
  have key : ∀ ε : ℝ, 0 < ε → ∃ n, g n = i ∧ 1 / (n + 1 : ℝ) ≤ ε := by
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    obtain ⟨n, hn, hnM⟩ := hinf.exists_gt M
    refine ⟨n, hn, ?_⟩
    have hn1 : (0:ℝ) < n + 1 := by positivity
    rw [div_le_iff₀ hn1]
    have hMn : (M : ℝ) < n := by exact_mod_cast hnM
    have h1 : 1 / ε < (n : ℝ) := lt_trans hM hMn
    rw [div_lt_iff₀ hε] at h1
    nlinarith
  have hmem : ∀ n, g n = i → pick n ∈ (D.tile i).carrier := by
    intro n hn; rw [← hn]; exact hg n
  refine ⟨i, ?_, ?_, ?_, ?_⟩
  · intro δ hδ
    obtain ⟨n, hn, hle⟩ := key δ hδ
    exact ⟨pick n, hmem n hn, hx n, le_trans (hslope n)
      (mul_le_mul_of_nonneg_right hle (hx n).le)⟩
  · intro r hr
    obtain ⟨n, hn, hle⟩ := key r hr
    exact ⟨pick n, hmem n hn, lt_of_lt_of_le (hnear n) hle⟩
  · obtain ⟨n, hn, -⟩ := key 1 one_pos
    exact ⟨pick n, hmem n hn, hpos n⟩
  · obtain ⟨n, hn, -⟩ := key 1 one_pos
    exact ⟨n, hn⟩

theorem EscapeData.ofWall {N : ℕ} (D : Dissection N) (V : Plane) (b : Fin N)
    (hV : V ∈ interior D.target.carrier)
    (hVb : V ∈ (D.tile b).carrier)
    (hb : (D.tile b).localAngle V = Real.pi)
    (hcard : ({j | (D.tile j).localAngle V = Real.pi} : Finset (Fin N)).card = 1)
    (hbelow : ∀ q : Plane, q ∈ (D.tile b).carrier → (q - V) 1 ≤ 0)
    (pick : ℕ → Plane) (g : ℕ → Fin N) (hg : ∀ n, pick n ∈ (D.tile (g n)).carrier)
    (hx : ∀ n, 0 < (pick n - V) 0)
    (hslope : ∀ n, (pick n - V) 1 ≤ (1 / (n + 1 : ℝ)) * ((pick n - V) 0))
    (hnear : ∀ n, dist (pick n) V < 1 / (n + 1 : ℝ))
    (hpos : ∀ n, 0 < (pick n - V) 1)
    (habove : ∀ n : ℕ, ∀ q : Plane, q ∈ (D.tile (g n)).carrier → 0 ≤ (q - V) 1 ∨ g n = b) :
    Nonempty (EscapeData D) := by
  classical
  obtain ⟨i, hserve, hclose, ⟨q, hq, hqpos⟩, n0, hn0⟩ :=
    pigeonhole_wall D V pick g hg hx hslope hnear hpos
  have hib : i ≠ b := by
    intro h; rw [h] at hq; exact absurd (hbelow q hq) (not_le.mpr hqpos)
  refine ⟨?_⟩
  exact
    { V := V
      i := i
      b := b
      hib := hib
      hV := hV
      hb := hb
      hcard := hcard
      hne0 := serving_ne_zero D i hclose
      hne2pi := serving_ne_two_pi D hib hVb
      hserve := hserve
      habove := fun q hq =>
        (habove n0 q (by rw [hn0]; exact hq)).resolve_right (by rw [hn0]; exact hib) }

end Erdos634.RouteOne
end PackMod_19_02

section PackMod_19_03
namespace Erdos634.TPErdos

open Erdos634.Geometry Erdos634.CertCoord Set

theorem hle_redundant {N : ℕ} (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) :
    ∀ e ∈ D.lineChain f c, ∀ y ∈ (D.tile e.1).carrier, f y ≤ c := by
  intro e he
  exact Tri.carrier_subset_halfplane (D.tile e.1) f c (Dissection.mem_lineChain.mp he).2.2

theorem lineChain_covers_Icc' {N : ℕ} (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0)
    (c : ℝ) (u v : Plane) (huv : u ≠ v)
    (hS : segment ℝ u v ⊆ {y | f y = c})
    (hint : openSegment ℝ u v ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ u v, ∀ i, y ∉ interior (D.tile i).carrier) :
    (⋃ e ∈ D.lineChain f c,
        Icc (min (Erdos634.LineParam.edgeParam D f c u v e).1
              (Erdos634.LineParam.edgeParam D f c u v e).2)
          (max (Erdos634.LineParam.edgeParam D f c u v e).1
              (Erdos634.LineParam.edgeParam D f c u v e).2))
      = Icc (0:ℝ) 1 :=
  Erdos634.LineParam.lineChain_covers_Icc D f hf c u v huv hS hint hwall
    (hle_redundant D f c)

theorem detT : det3 0 0 2 0 0 2 = 4 := by norm_num [det3]
theorem detT1 : det3 0 0 1 1 2 0 = -2 := by norm_num [det3]
theorem detT2 : det3 0 0 0 2 1 1 = -2 := by norm_num [det3]

noncomputable def wallTarget : Tri := mkTri 0 0 2 0 0 2 (by rw [detT]; norm_num)

noncomputable def wallTileA : Tri := mkTri 0 0 1 1 2 0 (by rw [detT1]; norm_num)

noncomputable def wallTileB : Tri := mkTri 0 0 0 2 1 1 (by rw [detT2]; norm_num)

noncomputable def wallTiles : Fin 2 → Tri := ![wallTileA, wallTileB]

theorem mem_target {a b : ℝ}
    (h₀ : 0 ≤ det3 a b 2 0 0 2) (h₁ : 0 ≤ det3 0 0 a b 0 2) (h₂ : 0 ≤ det3 0 0 2 0 a b) :
    mkPt a b ∈ wallTarget.carrier :=
  mem_carrier_of_dets (show (0:ℝ) < det3 0 0 2 0 0 2 by rw [detT]; norm_num) h₀ h₁ h₂

theorem A_mem : mkPt 0 0 ∈ wallTarget.carrier :=
  mem_target (by norm_num [det3]) (by norm_num [det3]) (by norm_num [det3])

theorem B_mem : mkPt 2 0 ∈ wallTarget.carrier :=
  mem_target (by norm_num [det3]) (by norm_num [det3]) (by norm_num [det3])

theorem C_mem : mkPt 0 2 ∈ wallTarget.carrier :=
  mem_target (by norm_num [det3]) (by norm_num [det3]) (by norm_num [det3])

theorem M_mem : mkPt 1 1 ∈ wallTarget.carrier :=
  mem_target (by norm_num [det3]) (by norm_num [det3]) (by norm_num [det3])

theorem wallTiles_subset : ∀ i, (wallTiles i).carrier ⊆ wallTarget.carrier := by
  intro i
  refine Erdos634.CertGeom.carrier_subset_of_pts_mem ?_
  intro k
  fin_cases i <;> fin_cases k
  · exact A_mem
  · exact M_mem
  · exact B_mem
  · exact A_mem
  · exact C_mem
  · exact M_mem

theorem ge_of_forall_pts_ge {t : Tri} (g : Plane →ᵃ[ℝ] ℝ) {c : ℝ} (h : ∀ k, c ≤ g (t.pts k)) :
    ∀ x ∈ t.carrier, c ≤ g x := by
  have hconv : Convex ℝ (g ⁻¹' Set.Ici c) := (convex_Ici c).affine_preimage g
  have hsub : t.carrier ⊆ g ⁻¹' Set.Ici c :=
    convexHull_min (Set.range_subset_iff.mpr h) hconv
  exact fun x hx => hsub hx

noncomputable def sepFun : Plane →ᵃ[ℝ] ℝ := Erdos634.CertGeom.lineFun 0 0 1 1

theorem sepFun_ne : (sepFun).linear ≠ 0 :=
  Erdos634.CertGeom.lineFun_linear_ne_zero (Or.inl (by norm_num))

theorem sepFun_pt (x y : ℝ) : sepFun (mkPt x y) = y - x := by
  simp [sepFun, Erdos634.CertGeom.lineFun_apply]

theorem wallTiles_disjoint :
    Pairwise fun i j => Disjoint (interior (wallTiles i).carrier)
      (interior (wallTiles j).carrier) := by
  have hA : ∀ x ∈ wallTileA.carrier, sepFun x ≤ 0 := by
    refine Erdos634.CertGeom.le_of_forall_pts_le sepFun ?_
    intro k
    fin_cases k <;> simp [wallTileA, sepFun_pt]
  have hB : ∀ x ∈ wallTileB.carrier, (0:ℝ) ≤ sepFun x := by
    refine ge_of_forall_pts_ge sepFun ?_
    intro k
    fin_cases k <;> simp [wallTileB, sepFun_pt]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all
  · exact Erdos634.CertGeom.interiors_disjoint_of_separating sepFun sepFun_ne 0 hA hB
  · exact (Erdos634.CertGeom.interiors_disjoint_of_separating sepFun sepFun_ne 0 hA hB).symm

theorem wallTiles_det :
    ∑ i, |Erdos634.AreaDet.detTri (wallTiles i)| = |Erdos634.AreaDet.detTri wallTarget| := by
  have h1 : Erdos634.AreaDet.detTri wallTileA = -2 := by
    rw [wallTileA, detTri_mkTri, detT1]
  have h2 : Erdos634.AreaDet.detTri wallTileB = -2 := by
    rw [wallTileB, detTri_mkTri, detT2]
  have h0 : Erdos634.AreaDet.detTri wallTarget = 4 := by
    rw [wallTarget, detTri_mkTri, detT]
  rw [Fin.sum_univ_two, h0]
  show |Erdos634.AreaDet.detTri wallTileA| + |Erdos634.AreaDet.detTri wallTileB| = _
  rw [h1, h2]
  norm_num

noncomputable def wallDissection : Dissection 2 :=
  Erdos634.AreaDet.ofDetCertificate wallTarget wallTiles
    wallTiles_subset wallTiles_disjoint wallTiles_det

@[simp] theorem wallDissection_target : wallDissection.target = wallTarget := rfl
@[simp] theorem wallDissection_tile : wallDissection.tile = wallTiles := rfl

noncomputable def wallF : Plane →ₗ[ℝ] ℝ where
  toFun v := v 0 - v 1
  map_add' := by intro a b; simp only [PiLp.add_apply]; ring
  map_smul' := by intro c a; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] theorem wallF_apply (v : Plane) : wallF v = v 0 - v 1 := rfl

theorem wallF_pt (x y : ℝ) : wallF (mkPt x y) = x - y := by
  simp [wallF_apply]

theorem wallF_ne : wallF ≠ 0 := by
  intro h
  have h2 : wallF (mkPt 2 0) = 0 := by rw [h]; simp
  rw [wallF_pt] at h2
  norm_num at h2

noncomputable def wallU : Plane := mkPt 0 0

noncomputable def wallV : Plane := mkPt 1 1

theorem wallU_ne_wallV : wallU ≠ wallV := by
  intro h
  have := congrArg (fun p : Plane => p 0) h
  simp [wallU, wallV, mkPt_zero] at this

theorem wallF_u : wallF wallU = 0 := by rw [wallU, wallF_pt]; norm_num
theorem wallF_v : wallF wallV = 0 := by rw [wallV, wallF_pt]; norm_num

theorem wall_hS : segment ℝ wallU wallV ⊆ {y | wallF y = 0} := by
  rintro y ⟨a, b, ha, hb, hab, rfl⟩
  simp only [Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul, wallF_u, wallF_v]
  ring

theorem wall_hwall : ∀ y ∈ openSegment ℝ wallU wallV, ∀ i,
    y ∉ interior (wallDissection.tile i).carrier := by
  intro y hy
  have hedge : y ∈ (wallDissection.tile 0).edge 0 := by
    have : (wallDissection.tile 0).edge 0 = segment ℝ wallU wallV := by
      show segment ℝ ((wallTiles 0).pts 0) ((wallTiles 0).pts (0 + 1)) = _
      norm_num [wallTiles, wallTileA, mkTri, wallU, wallV]
    rw [this]
    exact openSegment_subset_segment ℝ _ _ hy
  exact wallDissection.edge_point_not_interior hedge

theorem wall_hint : openSegment ℝ wallU wallV ⊆ interior wallDissection.target.carrier := by
  have hlo : ∃ i, wallF (wallTarget.pts i) < 0 := by
    refine ⟨2, ?_⟩
    show wallF (mkPt 0 2) < 0
    rw [wallF_pt]; norm_num
  have hhi : ∃ j, (0:ℝ) < wallF (wallTarget.pts j) := by
    refine ⟨1, ?_⟩
    show (0:ℝ) < wallF (mkPt 2 0)
    rw [wallF_pt]; norm_num
  intro y hy
  rw [openSegment_eq_image_lineMap] at hy
  obtain ⟨s, hs, rfl⟩ := hy
  show AffineMap.lineMap wallU wallV s ∈ interior wallTarget.carrier
  exact Erdos634.ChordTraceReal.Tri.straddle_openSegment_interior wallTarget wallF 0 hlo hhi
    (show wallU ∈ wallTarget.carrier from A_mem) wallF_u
    (show wallV ∈ wallTarget.carrier from M_mem) wallF_v
    wallU_ne_wallV hs.1 hs.2

theorem wallWitness :
    wallF ≠ 0 ∧ wallU ≠ wallV ∧
    segment ℝ wallU wallV ⊆ {y | wallF y = 0} ∧
    openSegment ℝ wallU wallV ⊆ interior wallDissection.target.carrier ∧
    (∀ y ∈ openSegment ℝ wallU wallV, ∀ i, y ∉ interior (wallDissection.tile i).carrier) :=
  ⟨wallF_ne, wallU_ne_wallV, wall_hS, wall_hint, wall_hwall⟩

theorem lineChain_covers_Icc_witness :
    (⋃ e ∈ wallDissection.lineChain wallF 0,
        Icc (min (Erdos634.LineParam.edgeParam wallDissection wallF 0 wallU wallV e).1
              (Erdos634.LineParam.edgeParam wallDissection wallF 0 wallU wallV e).2)
          (max (Erdos634.LineParam.edgeParam wallDissection wallF 0 wallU wallV e).1
              (Erdos634.LineParam.edgeParam wallDissection wallF 0 wallU wallV e).2))
      = Icc (0:ℝ) 1 :=
  lineChain_covers_Icc' wallDissection wallF wallF_ne 0 wallU wallV
    wallU_ne_wallV wall_hS wall_hint wall_hwall

theorem wall_partition_witness :
    ∑ e ∈ wallDissection.lineChain wallF 0,
        (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)
          ((wallDissection.tile e.1).edge e.2 ∩ segment ℝ wallU wallV)
      = (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)
          (segment ℝ wallU wallV) :=
  wallDissection.wall_partition wallF 0 wallF_ne wallU_ne_wallV wall_hS wall_hint wall_hwall

theorem wall_two_sided_witness :
    (∑ e ∈ wallDissection.lineChain wallF 0,
        (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)
          ((wallDissection.tile e.1).edge e.2 ∩ segment ℝ wallU wallV)
      = (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)
          (segment ℝ wallU wallV))
    ∧ (∑ e ∈ wallDissection.lineChain (-wallF) (-0),
        (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)
          ((wallDissection.tile e.1).edge e.2 ∩ segment ℝ wallU wallV)
      = (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)
          (segment ℝ wallU wallV)) :=
  wallDissection.wall_two_sided wallF 0 wallF_ne wallU_ne_wallV wall_hS wall_hint wall_hwall

theorem lineChain_nonempty : (wallDissection.lineChain wallF 0).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hcov := lineChain_covers_Icc_witness
  rw [h] at hcov
  simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at hcov
  have : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_refl 0, zero_le_one⟩
  rw [← hcov] at this
  exact this

open Erdos634.Geometry in

theorem edge_dir_parallel_of_boundary_relint {N : ℕ} (D : Dissection N) {i : Fin N} {k : Fin 3}
    {x : Plane} (hx : x ∈ openSegment ℝ ((D.tile i).pts k) ((D.tile i).pts (k + 1)))
    (g : Plane →ₗ[ℝ] ℝ) (c : ℝ)
    (hbound : ∀ y ∈ D.target.carrier, g y ≤ c) (hgx : g x = c) :
    g ((D.tile i).pts (k + 1) - (D.tile i).pts k) = 0 := by
  obtain ⟨ε₀, hε₀, hmove⟩ := Erdos634.Geometry.openSegment_two_sided hx
  set d : Plane := (D.tile i).pts (k + 1) - (D.tile i).pts k with hd
  set ε : ℝ := ε₀ / 2 with hεdef
  have hεpos : 0 < ε := by rw [hεdef]; linarith
  have hεlt : ε < ε₀ := by rw [hεdef]; linarith
  have hin : ∀ t : ℝ, |t| < ε₀ → g (x + t • d) ≤ c := by
    intro t ht
    have h1 : x + t • d ∈ openSegment ℝ ((D.tile i).pts k) ((D.tile i).pts (k + 1)) := hmove t ht
    have h2 : x + t • d ∈ (D.tile i).edge k :=
      openSegment_subset_segment ℝ _ _ h1
    exact hbound _ (Erdos634.BaseSelection.tile_subset_target D i
      ((D.tile i).edge_subset_carrier k h2))
  have hplus := hin ε (by rw [abs_of_pos hεpos]; exact hεlt)
  have hminus := hin (-ε) (by rw [abs_neg, abs_of_pos hεpos]; exact hεlt)
  rw [map_add, map_smul, smul_eq_mul, hgx] at hplus hminus
  nlinarith [hplus, hminus, hεpos]

open Erdos634.Geometry in

theorem no_straddle_of_transversal {N : ℕ} (D : Dissection N) {i : Fin N} {k : Fin 3}
    {x w : Plane} (g : Plane →ₗ[ℝ] ℝ) (c : ℝ)
    (hbound : ∀ y ∈ D.target.carrier, g y ≤ c) (hgx : g x = c) (hw : g w ≠ 0)
    (hpar : ∃ t : ℝ, (D.tile i).pts (k + 1) - (D.tile i).pts k = t • w) :
    x ∉ openSegment ℝ ((D.tile i).pts k) ((D.tile i).pts (k + 1)) := by
  intro hx
  obtain ⟨t, ht⟩ := hpar
  have hzero := edge_dir_parallel_of_boundary_relint D hx g c hbound hgx
  rw [ht, map_smul, smul_eq_mul] at hzero
  rcases mul_eq_zero.mp hzero with h | h
  · 
    have hne : (D.tile i).pts k ≠ (D.tile i).pts (k + 1) := by
      intro heq
      have h1 : k = k + 1 := (D.tile i).indep.injective heq
      have h2 : ∀ m : Fin 3, m ≠ m + 1 := by decide
      exact h2 k h1
    apply hne
    have : (D.tile i).pts (k + 1) - (D.tile i).pts k = 0 := by rw [ht, h, zero_smul]
    exact (sub_eq_zero.mp this).symm
  · exact hw h

open Erdos634.Geometry in

theorem chord_endpoint_no_straddle {N : ℕ} (D : Dissection N) (j : Fin 3)
    {P Q : Plane} {i : Fin N} {k : Fin 3}
    (hPside : ∀ (g : Plane →ₗ[ℝ] ℝ) (c : ℝ), (∀ y ∈ D.target.carrier, g y ≤ c) →
      g (D.target.pts j) = c → g (D.target.pts (j + 1)) = c → g P = c)
    (htrans : ∀ (g : Plane →ₗ[ℝ] ℝ) (c : ℝ), (∀ y ∈ D.target.carrier, g y ≤ c) →
      g (D.target.pts j) = c → g (D.target.pts (j + 1)) = c → g (Q - P) ≠ 0)
    (hpar : ∃ t : ℝ, (D.tile i).pts (k + 1) - (D.tile i).pts k = t • (Q - P)) :
    P ∉ openSegment ℝ ((D.tile i).pts k) ((D.tile i).pts (k + 1)) := by
  obtain ⟨g, c, hg0, hbound, hj, hj1, -⟩ := Erdos634.Geometry.exists_supporting D.target j
  exact no_straddle_of_transversal D g c hbound (hPside g c hbound hj hj1)
    (htrans g c hbound hj hj1) hpar

noncomputable def gBase : Plane →ₗ[ℝ] ℝ where
  toFun v := -(v 1)
  map_add' := by intro a b; simp only [PiLp.add_apply]; ring
  map_smul' := by intro c a; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] theorem gBase_apply (v : Plane) : gBase v = -(v 1) := rfl

theorem gBase_pt (x y : ℝ) : gBase (mkPt x y) = -y := by simp [gBase_apply]

theorem gBase_bound : ∀ y ∈ wallTarget.carrier, gBase y ≤ 0 := by
  refine Tri.carrier_subset_halfplane wallTarget gBase 0 ?_
  intro i
  fin_cases i <;> simp [wallTarget, mkTri, gBase_pt] <;> norm_num

theorem gBase_bound_target : ∀ y ∈ wallDissection.target.carrier, gBase y ≤ 0 := gBase_bound

theorem mid_mem_openSegment :
    mkPt 1 0 ∈ openSegment ℝ ((wallDissection.tile 0).pts 2)
      ((wallDissection.tile 0).pts (2 + 1)) := by
  have h2 : (wallDissection.tile 0).pts 2 = mkPt 2 0 := rfl
  have h0 : (wallDissection.tile 0).pts (2 + 1) = mkPt 0 0 := rfl
  rw [h2, h0]
  refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
  refine PiLp.ext (fun i => ?_)
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;>
    simp [PiLp.add_apply, PiLp.smul_apply, mkPt_zero, mkPt_one]

theorem edge_dir_parallel_witness :
    gBase ((wallDissection.tile 0).pts (2 + 1) - (wallDissection.tile 0).pts 2) = 0 :=
  edge_dir_parallel_of_boundary_relint wallDissection mid_mem_openSegment gBase 0
    gBase_bound_target (by rw [gBase_pt]; norm_num)

theorem no_straddle_witness :
    mkPt 0 0 ∉ openSegment ℝ ((wallDissection.tile 0).pts 0)
      ((wallDissection.tile 0).pts (0 + 1)) := by
  refine no_straddle_of_transversal wallDissection (w := mkPt 1 1) gBase 0
    gBase_bound_target (by rw [gBase_pt]; norm_num) (by rw [gBase_pt]; norm_num) ⟨1, ?_⟩
  have h0 : (wallDissection.tile 0).pts 0 = mkPt 0 0 := rfl
  have h1 : (wallDissection.tile 0).pts (0 + 1) = mkPt 1 1 := rfl
  rw [h0, h1, one_smul]
  refine PiLp.ext (fun i => ?_)
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl <;> simp [PiLp.sub_apply, mkPt_zero, mkPt_one]

theorem hPside_of_mem_side {N : ℕ} (D : Dissection N) (j : Fin 3) {P : Plane}
    (hP : P ∈ segment ℝ (D.target.pts j) (D.target.pts (j + 1))) :
    ∀ (g : Plane →ₗ[ℝ] ℝ) (c : ℝ), (∀ y ∈ D.target.carrier, g y ≤ c) →
      g (D.target.pts j) = c → g (D.target.pts (j + 1)) = c → g P = c := by
  rintro g c - hj hj1
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hP
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hj, hj1, ← add_mul, hab, one_mul]

open Erdos634.Geometry in

theorem line_eq_lineMap (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) {P Q : Plane}
    (hP : f P = c) (hQ : f Q = c) (hPQ : P ≠ Q) {x : Plane} (hx : f x = c) :
    ∃ t : ℝ, x = AffineMap.lineMap P Q t := by
  set v : Plane := Q - P with hv
  have hvne : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hPQ)
  have hvker : v ∈ LinearMap.ker f := by
    simp only [LinearMap.mem_ker, hv, map_sub, hP, hQ, sub_self]
  have hle : Submodule.span ℝ {v} ≤ LinearMap.ker f := by
    rw [Submodule.span_le, Set.singleton_subset_iff]; exact hvker
  have h1 : Module.finrank ℝ (Submodule.span ℝ ({v} : Set Plane)) = 1 :=
    finrank_span_singleton hvne
  have h2 : Module.finrank ℝ (LinearMap.ker f) = 1 :=
    Erdos634.ChordTraceReal.ker_finrank_one f hf
  have heq : Submodule.span ℝ ({v} : Set Plane) = LinearMap.ker f :=
    Submodule.eq_of_le_of_finrank_le hle (by rw [h1, h2])
  have hxker : x - P ∈ LinearMap.ker f := by
    simp only [LinearMap.mem_ker, map_sub, hx, hP, sub_self]
  rw [← heq, Submodule.mem_span_singleton] at hxker
  obtain ⟨t, ht⟩ := hxker
  refine ⟨t, ?_⟩
  have : x = t • v + P := by rw [ht]; abel
  rw [this, hv]
  simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]

open Erdos634.Geometry in

theorem chord_clamp {S : Set Plane} (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ)
    {P Q : Plane} (hPQ : P ≠ Q) (hfP : f P = c) (hfQ : f Q = c)
    (g : Plane →ₗ[ℝ] ℝ) (cg : ℝ) (hg : ∀ y ∈ S, g y ≤ cg) (hgP : g P = cg) (hgQ : g Q < cg)
    (h : Plane →ₗ[ℝ] ℝ) (ch : ℝ) (hh : ∀ y ∈ S, h y ≤ ch) (hhQ : h Q = ch) (hhP : h P < ch)
    {x : Plane} (hxS : x ∈ S) (hfx : f x = c) :
    x ∈ segment ℝ P Q := by
  obtain ⟨t, rfl⟩ := line_eq_lineMap f hf c hfP hfQ hPQ hfx
  have hgx : g (AffineMap.lineMap P Q t) = cg + t * (g Q - cg) := by
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, map_add, map_smul, map_sub,
      smul_eq_mul, hgP]
    ring
  have hhx : h (AffineMap.lineMap P Q t) = h P + t * (ch - h P) := by
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, map_add, map_smul, map_sub,
      smul_eq_mul, hhQ]
    ring
  have hg' := hg _ hxS
  have hh' := hh _ hxS
  rw [hgx] at hg'
  rw [hhx] at hh'
  have ht0 : 0 ≤ t := by nlinarith
  have ht1 : t ≤ 1 := by nlinarith
  rw [segment_eq_image_lineMap]
  exact ⟨t, ⟨ht0, ht1⟩, rfl⟩

open Erdos634.Geometry in

theorem chain_edge_subset_chord {N : ℕ} (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0)
    (c : ℝ) {P Q : Plane} (hPQ : P ≠ Q) (hfP : f P = c) (hfQ : f Q = c)
    (g : Plane →ₗ[ℝ] ℝ) (cg : ℝ) (hg : ∀ y ∈ D.target.carrier, g y ≤ cg)
    (hgP : g P = cg) (hgQ : g Q < cg)
    (h : Plane →ₗ[ℝ] ℝ) (ch : ℝ) (hh : ∀ y ∈ D.target.carrier, h y ≤ ch)
    (hhQ : h Q = ch) (hhP : h P < ch)
    {e : Fin N × Fin 3} (he : e ∈ D.lineChain f c) :
    (D.tile e.1).edge e.2 ⊆ segment ℝ P Q := by
  intro y hy
  exact chord_clamp f hf c hPQ hfP hfQ g cg hg hgP hgQ h ch hh hhQ hhP
    (Erdos634.BaseSelection.tile_subset_target D e.1
      ((D.tile e.1).edge_subset_carrier e.2 hy))
    (D.lineChain_edge_subset he y hy)

open Erdos634.Geometry in

theorem chain_edge_lengths_sum {N : ℕ} (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0)
    (c : ℝ) {P Q : Plane} (hPQ : P ≠ Q) (hfP : f P = c) (hfQ : f Q = c)
    (g : Plane →ₗ[ℝ] ℝ) (cg : ℝ) (hg : ∀ y ∈ D.target.carrier, g y ≤ cg)
    (hgP : g P = cg) (hgQ : g Q < cg)
    (h : Plane →ₗ[ℝ] ℝ) (ch : ℝ) (hh : ∀ y ∈ D.target.carrier, h y ≤ ch)
    (hhQ : h Q = ch) (hhP : h P < ch)
    (hS : segment ℝ P Q ⊆ {y | f y = c})
    (hint : openSegment ℝ P Q ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ P Q, ∀ i, y ∉ interior (D.tile i).carrier) :
    ∑ e ∈ D.lineChain f c,
        ENNReal.ofReal (dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
      = ENNReal.ofReal (dist P Q) := by
  have hstep : ∀ e ∈ D.lineChain f c,
      (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)
          ((D.tile e.1).edge e.2 ∩ segment ℝ P Q)
        = ENNReal.ofReal (dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))) := by
    intro e he
    have hsub : (D.tile e.1).edge e.2 ⊆ segment ℝ P Q :=
      chain_edge_subset_chord D f hf c hPQ hfP hfQ g cg hg hgP hgQ h ch hh hhQ hhP he
    rw [Set.inter_eq_self_of_subset_left hsub]
    show (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)
        (segment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))) = _
    rw [MeasureTheory.hausdorffMeasure_segment, edist_dist]
  have hpart := D.wall_partition f c hf hPQ hS hint hwall
  rw [Finset.sum_congr rfl hstep] at hpart
  rw [hpart, MeasureTheory.hausdorffMeasure_segment, edist_dist]

noncomputable def hHyp : Plane →ₗ[ℝ] ℝ where
  toFun v := v 0 + v 1
  map_add' := by intro a b; simp only [PiLp.add_apply]; ring
  map_smul' := by intro c a; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] theorem hHyp_apply (v : Plane) : hHyp v = v 0 + v 1 := rfl

theorem hHyp_pt (x y : ℝ) : hHyp (mkPt x y) = x + y := by simp [hHyp_apply]

theorem hHyp_bound : ∀ y ∈ wallDissection.target.carrier, hHyp y ≤ 2 := by
  refine Tri.carrier_subset_halfplane wallTarget hHyp 2 ?_
  intro i
  fin_cases i <;> simp [wallTarget, mkTri, hHyp_pt] <;> norm_num

theorem chain_edge_lengths_sum_witness :
    ∑ e ∈ wallDissection.lineChain wallF 0,
        ENNReal.ofReal (dist ((wallDissection.tile e.1).pts e.2)
          ((wallDissection.tile e.1).pts (e.2 + 1)))
      = ENNReal.ofReal (dist wallU wallV) :=
  chain_edge_lengths_sum wallDissection wallF wallF_ne 0 wallU_ne_wallV wallF_u wallF_v
    gBase 0 gBase_bound_target (by rw [wallU, gBase_pt]; norm_num)
    (by rw [wallV, gBase_pt]; norm_num)
    hHyp 2 hHyp_bound (by rw [wallV, hHyp_pt]; norm_num)
    (by rw [wallU, hHyp_pt]; norm_num)
    wall_hS wall_hint wall_hwall

theorem chain_edge_subset_chord_witness (e : Fin 2 × Fin 3)
    (he : e ∈ wallDissection.lineChain wallF 0) :
    (wallDissection.tile e.1).edge e.2 ⊆ segment ℝ wallU wallV :=
  chain_edge_subset_chord wallDissection wallF wallF_ne 0 wallU_ne_wallV wallF_u wallF_v
    gBase 0 gBase_bound_target (by rw [wallU, gBase_pt]; norm_num)
    (by rw [wallV, gBase_pt]; norm_num)
    hHyp 2 hHyp_bound (by rw [wallV, hHyp_pt]; norm_num)
    (by rw [wallU, hHyp_pt]; norm_num) he

end Erdos634.TPErdos
end PackMod_19_03

section PackMod_19_04
open scoped Classical

namespace Erdos634.Geometry

variable {N : ℕ}

theorem Tri.lawSin (T : Tri) (i j : Fin 3) :
    Real.sin (T.angleAt i) * T.oppLen j = Real.sin (T.angleAt j) * T.oppLen i := by
  have h0 : Real.sin (T.angleAt 1) * T.oppLen 0 = Real.sin (T.angleAt 0) * T.oppLen 1 :=
    Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 0
  have h1 : Real.sin (T.angleAt 2) * T.oppLen 1 = Real.sin (T.angleAt 1) * T.oppLen 2 :=
    Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 1
  have h2 : Real.sin (T.angleAt 0) * T.oppLen 2 = Real.sin (T.angleAt 2) * T.oppLen 0 :=
    Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T 2
  fin_cases i <;> fin_cases j
  · rfl
  · exact h0.symm
  · exact h2
  · exact h0
  · rfl
  · exact h1.symm
  · exact h2.symm
  · exact h1
  · rfl

theorem Tri.angleAt_pos' (T : Tri) (j : Fin 3) : 0 < T.angleAt j :=
  Erdos634.MarchFlank.cornerAngle_pos T j

theorem Tri.oppLen_pos (T : Tri) (k : Fin 3) : 0 < T.oppLen k := by
  unfold Tri.oppLen
  have hne : k + 1 ≠ k + 2 := by fin_cases k <;> decide
  exact dist_pos.mpr fun h => hne (T.indep.injective h)

theorem threeAlpha_sin_table {α β : ℝ} (hrel : 3 * α + 2 * β = Real.pi) :
    Real.sin (2 * α + β) = Real.cos (α / 2)
    ∧ Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2)
    ∧ Real.sin β = Real.cos (α / 2) * (1 - 4 * Real.sin (α / 2) ^ 2)
    ∧ Real.sin (3 * α) = 2 * Real.sin (α / 2) * (3 - 4 * Real.sin (α / 2) ^ 2)
        * (Real.cos (α / 2) * (1 - 4 * Real.sin (α / 2) ^ 2)) := by
  obtain ⟨u, rfl⟩ : ∃ u, α = 2 * u := ⟨α / 2, by ring⟩
  rw [show 2 * u / 2 = u by ring]
  have pyth := Real.sin_sq_add_cos_sq u
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show 2 * (2 * u) + β = u + Real.pi / 2 by linarith, Real.sin_add_pi_div_two]
  · exact Real.sin_two_mul u
  · rw [show β = Real.pi / 2 - 3 * u by linarith, Real.sin_pi_div_two_sub, Real.cos_three_mul]
    linear_combination (4 * Real.cos u) * pyth
  · rw [show 3 * (2 * u) = 2 * (3 * u) by ring, Real.sin_two_mul, Real.sin_three_mul,
      Real.cos_three_mul]
    linear_combination (8 * Real.sin u * (3 - 4 * Real.sin u ^ 2) * Real.cos u) * pyth

noncomputable def chiAt (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (b : ZMod 2)
    (anc : Real.Angle) : GridChar ℝ :=
  GridChar.rank2 (α / 2 + Real.pi / 2) (theta_irr_of_alpha hα) b anc

theorem chiAt_anchor (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (b : ZMod 2)
    (anc : Real.Angle) : (chiAt α hα b anc).anchor = anc := rfl

theorem chiAt_sq (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (b : ZMod 2)
    (anc : Real.Angle) :
    ∀ l ∈ (chiAt α hα b anc).L, (chiAt α hα b anc).chi l * (chiAt α hα b anc).chi l = 1 :=
  GridChar.rank2_sq _ _ _ _

theorem chiAt_mem (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (b : ZMod 2)
    (anc : Real.Angle) (j k : ℤ) :
    (((j : ℝ) * Real.pi + (k : ℝ) * (α / 2 + Real.pi / 2) : ℝ) : Real.Angle)
      ∈ (chiAt α hα b anc).L :=
  GridChar.rank2_mem _ _ _ _ _ _

theorem chiAt_chi (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (b : ZMod 2)
    (anc : Real.Angle) (j k : ℤ) :
    (chiAt α hα b anc).chi (((j : ℝ) * Real.pi + (k : ℝ) * (α / 2 + Real.pi / 2) : ℝ) : Real.Angle)
      = if (j : ZMod 2) + b * (k : ZMod 2) = 0 then 1 else -1 :=
  GridChar.rank2_chi _ _ _ _ _ _

theorem chiAt_tileValue (α : ℝ) (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (b : ZMod 2)
    (anc : Real.Angle) (T : Tri) :
    (chiAt α hα b anc).tileValue T
      = (GridChar.rank2 (α / 2 + Real.pi / 2) (theta_irr_of_alpha hα) b 0).tileValue T := rfl

theorem Row12.flux_identities (D : CongruentDissection N) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = β) (hP1 : D.target.angleAt 1 = β)
    (hP2 : D.target.angleAt 2 = 3 * α) :
    ∃ K M : ℤ, (2 : ℤ) ∣ K - N ∧ (2 : ℤ) ∣ M - N ∧ |K| ≤ N ∧ |M| ≤ N ∧
      (K : ℝ) * (c + b - a) = D.target.oppLen 2 - D.target.oppLen 0 - D.target.oppLen 1 ∧
      (M : ℝ) * (a + b + c) = D.target.oppLen 2 + D.target.oppLen 0 + D.target.oppLen 1 := by
  set anc := (D.target.leftUnit 0).angle with hancdef
  have eβ : β = ((2 : ℤ) : ℝ) * Real.pi + ((-3 : ℤ) : ℝ) * (α / 2 + Real.pi / 2) := by
    push_cast; linarith
  have e3α : 3 * α = ((-3 : ℤ) : ℝ) * Real.pi + ((6 : ℤ) : ℝ) * (α / 2 + Real.pi / 2) := by
    push_cast; ring
  have htarget : ∀ b' : ZMod 2, ∀ k,
      ((D.target.angleAt k : ℝ) : Real.Angle) ∈ (chiAt α hα b' anc).L := by
    intro b' k
    fin_cases k
    · show ((D.target.angleAt 0 : ℝ) : Real.Angle) ∈ _
      rw [hP0, eβ]; exact chiAt_mem _ _ _ _ _ _
    · show ((D.target.angleAt 1 : ℝ) : Real.Angle) ∈ _
      rw [hP1, eβ]; exact chiAt_mem _ _ _ _ _ _
    · show ((D.target.angleAt 2 : ℝ) : Real.Angle) ∈ _
      rw [hP2, e3α]; exact chiAt_mem _ _ _ _ _ _
  have hmodel : ∀ b' : ZMod 2, ∀ k,
      ((D.model.angleAt k : ℝ) : Real.Angle) ∈ (chiAt α hα b' anc).L :=
    fun b' => D.model.threeAlpha_angles_mem hα hrel h b'
  
  have hPK : ∀ b' : ZMod 2, (chiAt α hα b' anc).paperK D.target
      = -((if ((2 : ℤ) : ZMod 2) + b' * ((-3 : ℤ) : ZMod 2) = 0 then 1 else -1)
            * (D.target.oppLen 0 + D.target.oppLen 1)
          + (if ((-3 : ℤ) : ZMod 2) + b' * ((6 : ℤ) : ZMod 2) = 0 then 1 else -1)
            * D.target.oppLen 2) := by
    intro b'
    unfold GridChar.paperK
    rw [Fin.sum_univ_three, hP0, hP1, hP2, eβ, e3α, chiAt_chi, chiAt_chi]
    ring
  
  have hchi2 : ∀ b' : ZMod 2,
      (chiAt α hα b' anc).chi ((D.target.angleAt (0 + 2) : ℝ) : Real.Angle) = -1 := by
    intro b'
    rw [show (0 : Fin 3) + 2 = 2 from rfl, hP2, e3α, chiAt_chi, if_neg]
    have h3 : ((-3 : ℤ) : ZMod 2) = 1 := by decide
    have h6 : ((6 : ℤ) : ZMod 2) = 0 := by decide
    rw [h3, h6, mul_zero, add_zero]
    decide
  
  have hMp : (chiAt α hα 0 anc).paperK D.model = -(c + b - a) := by
    rw [← GridChar.tileValue_eq_paperK _ (chiAt_sq _ _ _ _) _ (hmodel 0), chiAt_tileValue]
    exact threeAlpha_tileValue_plus D.model hα hrel h
  have hMm : (chiAt α hα 1 anc).paperK D.model = a + b + c := by
    rw [← GridChar.tileValue_eq_paperK _ (chiAt_sq _ _ _ _) _ (hmodel 1), chiAt_tileValue]
    exact threeAlpha_tileValue_minus D.model hα hrel h
  obtain ⟨S, hS2, hSN, hSe⟩ := D.triangle_boundary_anchor (chiAt α hα 0 anc) (chiAt_sq _ _ _ _)
    (hmodel 0) (htarget 0) 0 rfl
  obtain ⟨S', hS2', hSN', hSe'⟩ := D.triangle_boundary_anchor (chiAt α hα 1 anc)
    (chiAt_sq _ _ _ _) (hmodel 1) (htarget 1) 0 rfl
  rw [hMp, hchi2, hPK, if_pos (by decide), if_neg (by decide)] at hSe
  rw [hMm, hchi2, hPK, if_neg (by decide), if_neg (by decide)] at hSe'
  refine ⟨-S, S', ?_, hS2', ?_, hSN', ?_, ?_⟩
  · rw [show -S - (N : ℤ) = -(S - N) - 2 * N by ring]
    exact dvd_sub (dvd_neg.mpr hS2) (dvd_mul_right 2 _)
  · rw [abs_neg]; exact hSN
  · push_cast; linear_combination hSe
  · linear_combination hSe'

theorem Row12.ratio (D : CongruentDissection N) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = β) (hP1 : D.target.angleAt 1 = β)
    (hP2 : D.target.angleAt 2 = 3 * α) :
    ∃ K M : ℤ, (2 : ℤ) ∣ K - N ∧ (2 : ℤ) ∣ M - N ∧ |K| ≤ N ∧ |M| ≤ N ∧
      D.target.oppLen 1 = D.target.oppLen 0 ∧
      (K : ℝ) * (c + b - a) = D.target.oppLen 2 - 2 * D.target.oppLen 0 ∧
      (M : ℝ) * (a + b + c) = D.target.oppLen 2 + 2 * D.target.oppLen 0 ∧
      (K : ℝ) < 0 ∧ (0 : ℝ) < M ∧ a / c = ((M : ℝ) + K) / ((M : ℝ) - K) := by
  obtain ⟨K, M, hK2, hM2, hKN, hMN, hK, hM⟩ := Row12.flux_identities D hα hrel h hP0 hP1 hP2
  obtain ⟨σ, h0, o0, h1, o1, h2, o2⟩ := h
  obtain ⟨tγ, tα, tβ, t3α⟩ := threeAlpha_sin_table hrel
  
  have ls1 := D.model.lawSin (σ 0) (σ 2)
  have ls2 := D.model.lawSin (σ 1) (σ 2)
  rw [h0, o2, h2, o0, tα, tγ] at ls1
  rw [h1, o2, h2, o1, tβ, tγ] at ls2
  have lt0 := D.target.lawSin 0 2
  have lt1 := D.target.lawSin 1 2
  rw [hP0, hP2, tβ, t3α] at lt0
  rw [hP1, hP2, tβ, t3α] at lt1
  
  have hαpos : 0 < α := h0 ▸ D.model.angleAt_pos' (σ 0)
  have hβpos : 0 < β := h1 ▸ D.model.angleAt_pos' (σ 1)
  have hπ := Real.pi_pos
  have hco : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs0 : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs1 : Real.sin (α / 2) < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hc : 0 < c := o2 ▸ D.model.oppLen_pos (σ 2)
  have hX : 0 < D.target.oppLen 0 := D.target.oppLen_pos 0
  set u := Real.sin (α / 2) with hudef
  set co := Real.cos (α / 2) with hcodef
  set X := D.target.oppLen 0 with hXdef
  set X₁ := D.target.oppLen 1 with hX1def
  set Y := D.target.oppLen 2 with hYdef
  have hq : 0 < 1 - 4 * u ^ 2 := by nlinarith
  
  have ha : a = 2 * u * c :=
    mul_left_cancel₀ hco.ne' (by linear_combination (-1 : ℝ) * ls1)
  have hb : b = (1 - 4 * u ^ 2) * c :=
    mul_left_cancel₀ hco.ne' (by linear_combination (-1 : ℝ) * ls2)
  have hcq : co * (1 - 4 * u ^ 2) ≠ 0 := (mul_pos hco hq).ne'
  have hY : Y = 2 * u * (3 - 4 * u ^ 2) * X :=
    mul_left_cancel₀ hcq (by linear_combination lt0)
  have hY1 : Y = 2 * u * (3 - 4 * u ^ 2) * X₁ :=
    mul_left_cancel₀ hcq (by linear_combination lt1)
  have hr : 2 * u * (3 - 4 * u ^ 2) ≠ 0 := by
    have : 0 < 3 - 4 * u ^ 2 := by nlinarith
    exact (mul_pos (mul_pos two_pos hs0) this).ne'
  have hX1 : X₁ = X := mul_left_cancel₀ hr (by linear_combination hY - hY1)
  rw [hX1] at hK hM
  
  have f1 : (2 * (1 - 2 * u) * (1 + u)) ≠ 0 :=
    (mul_pos (mul_pos two_pos (by linarith)) (by linarith)).ne'
  have f2 : (2 * (1 + 2 * u) * (1 - u)) ≠ 0 :=
    (mul_pos (mul_pos two_pos (by linarith)) (by linarith)).ne'
  have hKc : (K : ℝ) * c = -X * (1 - 2 * u) := by
    refine mul_left_cancel₀ f1 ?_
    rw [ha, hb, hY] at hK
    linear_combination hK
  have hMc : (M : ℝ) * c = X * (1 + 2 * u) := by
    refine mul_left_cancel₀ f2 ?_
    rw [ha, hb, hY] at hM
    linear_combination hM
  have hp1 : 0 < X * (1 - 2 * u) := mul_pos hX (by linarith)
  have hp2 : 0 < X * (1 + 2 * u) := mul_pos hX (by linarith)
  have hKneg : (K : ℝ) < 0 := by
    by_contra hk; push Not at hk
    have := mul_nonneg hk hc.le
    linarith
  have hMpos : (0 : ℝ) < M := by
    by_contra hm; push Not at hm
    have := mul_nonneg (neg_nonneg.mpr hm) hc.le
    linarith
  have hMK : (0 : ℝ) < (M : ℝ) - K := by linarith
  refine ⟨K, M, hK2, hM2, hKN, hMN, hX1, ?_, ?_, hKneg, hMpos, ?_⟩
  · linear_combination hK
  · linear_combination hM
  · rw [div_eq_div_iff hc.ne' hMK.ne']
    linear_combination ((M : ℝ) - K) * ha + (2 * u - 1) * hMc - (2 * u + 1) * hKc

theorem Row12.rational (D : CongruentDissection N) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = β) (hP1 : D.target.angleAt 1 = β) :
    ∃ r : ℚ, a = (r : ℝ) * c := by
  have hP2 : D.target.angleAt 2 = 3 * α := by
    have := D.target.angleAt_sum; rw [hP0, hP1] at this; linarith
  obtain ⟨K, M, -, -, -, -, -, -, -, -, -, hs⟩ := Row12.ratio D hα hrel h hP0 hP1 hP2
  have hc : 0 < c := by
    obtain ⟨σ, -, -, -, -, -, o2⟩ := h
    exact o2 ▸ D.model.oppLen_pos (σ 2)
  refine ⟨((M : ℚ) + K) / ((M : ℚ) - K), ?_⟩
  push_cast
  rw [← hs, div_mul_cancel₀ _ hc.ne']

theorem Row12.rational_paper (D : CongruentDissection N) (α β : ℝ)
    (hB : 3 * α + 2 * β = Real.pi) (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hT : D.model.angleAt 0 = α ∧ D.model.angleAt 1 = β)
    (hABC : D.target.angleAt 0 = β ∧ D.target.angleAt 1 = β) :
    ∃ r : ℚ, D.model.oppLen 0 = (r : ℝ) * D.model.oppLen 2 := by
  have h2 : D.model.angleAt 2 = 2 * α + β := by
    have := D.model.angleAt_sum; rw [hT.1, hT.2] at this; linarith
  exact Row12.rational D hirr hB
    ⟨1, hT.1, rfl, hT.2, rfl, h2, rfl⟩ hABC.1 hABC.2

end Erdos634.Geometry
end PackMod_19_04

