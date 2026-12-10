import Mathlib
import Mathlib.NumberTheory.Niven
import Conjectures.Erdos.P634.Part02
import Conjectures.Erdos.P634.Part09
import Conjectures.Erdos.P634.Part11
import Conjectures.Erdos.P634.Part12
import Conjectures.Erdos.P634.Part13
import Conjectures.Erdos.P634.Part14
import Conjectures.Erdos.P634.Part15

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

section PackMod_17_01
namespace Erdos634.Tiling44Bridge

open Erdos634.Z15Real Erdos634.Geometry

def toZPt (p : Tiling44.Pt) : ZPt := p

theorem det3_eq_toR_cross (t : Tiling44.Tri) :
    Erdos634.CertCoord.det3
      (toR (zx (toZPt (Tiling44.t1 t)))) (toR (zy (toZPt (Tiling44.t1 t))))
      (toR (zx (toZPt (Tiling44.t2 t)))) (toR (zy (toZPt (Tiling44.t2 t))))
      (toR (zx (toZPt (Tiling44.t3 t)))) (toR (zy (toZPt (Tiling44.t3 t))))
    = toR (zcross (toZPt (Tiling44.t1 t)) (toZPt (Tiling44.t2 t)) (toZPt (Tiling44.t3 t))) :=
  toR_zcross _ _ _

theorem target_det_pos :
    (0:ℝ) < Erdos634.CertCoord.det3
      (toR (zx (toZPt (Tiling44.t1 Tiling44.target))))
      (toR (zy (toZPt (Tiling44.t1 Tiling44.target))))
      (toR (zx (toZPt (Tiling44.t2 Tiling44.target))))
      (toR (zy (toZPt (Tiling44.t2 Tiling44.target))))
      (toR (zx (toZPt (Tiling44.t3 Tiling44.target))))
      (toR (zy (toZPt (Tiling44.t3 Tiling44.target)))) := by
  rw [det3_eq_toR_cross]
  exact toR_pos (z := zcross (toZPt (Tiling44.t1 Tiling44.target))
    (toZPt (Tiling44.t2 Tiling44.target)) (toZPt (Tiling44.t3 Tiling44.target))) (by decide)

noncomputable def targetTri : Tri :=
  Erdos634.CertCoord.mkTri
    (toR (zx (toZPt (Tiling44.t1 Tiling44.target))))
    (toR (zy (toZPt (Tiling44.t1 Tiling44.target))))
    (toR (zx (toZPt (Tiling44.t2 Tiling44.target))))
    (toR (zy (toZPt (Tiling44.t2 Tiling44.target))))
    (toR (zx (toZPt (Tiling44.t3 Tiling44.target))))
    (toR (zy (toZPt (Tiling44.t3 Tiling44.target))))
    target_det_pos.ne'

theorem piece0_det_pos :
    (0:ℝ) < Erdos634.CertCoord.det3
      (toR (zx (toZPt (Tiling44.t1 (Tiling44.tiles.headI)))))
      (toR (zy (toZPt (Tiling44.t1 (Tiling44.tiles.headI)))))
      (toR (zx (toZPt (Tiling44.t2 (Tiling44.tiles.headI)))))
      (toR (zy (toZPt (Tiling44.t2 (Tiling44.tiles.headI)))))
      (toR (zx (toZPt (Tiling44.t3 (Tiling44.tiles.headI)))))
      (toR (zy (toZPt (Tiling44.t3 (Tiling44.tiles.headI))))) := by
  rw [det3_eq_toR_cross]
  exact toR_pos (z := zcross (toZPt (Tiling44.t1 (Tiling44.tiles.headI)))
    (toZPt (Tiling44.t2 (Tiling44.tiles.headI))) (toZPt (Tiling44.t3 (Tiling44.tiles.headI))))
    (by decide)

theorem all_pieces_pos :
    ∀ t ∈ Tiling44.tiles,
      zpos (zcross (toZPt (Tiling44.t1 t)) (toZPt (Tiling44.t2 t)) (toZPt (Tiling44.t3 t)))
        = true := by
  decide

noncomputable def pieceTri {t : Tiling44.Tri} (ht : t ∈ Tiling44.tiles) : Tri :=
  Erdos634.CertCoord.mkTri
    (toR (zx (toZPt (Tiling44.t1 t)))) (toR (zy (toZPt (Tiling44.t1 t))))
    (toR (zx (toZPt (Tiling44.t2 t)))) (toR (zy (toZPt (Tiling44.t2 t))))
    (toR (zx (toZPt (Tiling44.t3 t)))) (toR (zy (toZPt (Tiling44.t3 t))))
    (by
      rw [det3_eq_toR_cross]
      exact (toR_pos (all_pieces_pos t ht)).ne')

theorem lineFun_ne_zero_of_sq_ne {P Q : ZPt}
    (h : (zsub (zx P) (zx Q)).1 ^ 2 ≠ 15 * (zsub (zx P) (zx Q)).2 ^ 2
       ∨ (zsub (zy P) (zy Q)).1 ^ 2 ≠ 15 * (zsub (zy P) (zy Q)).2 ^ 2) :
    (Erdos634.CertGeom.lineFun (toR (zx P)) (toR (zy P)) (toR (zx Q)) (toR (zy Q))).linear ≠ 0 := by
  apply Erdos634.CertGeom.lineFun_linear_ne_zero
  rcases h with h | h
  · exact Or.inl (sub_ne_zero.mp (by rw [← toR_sub]; exact toR_ne_zero_of_sq_ne h))
  · exact Or.inr (sub_ne_zero.mp (by rw [← toR_sub]; exact toR_ne_zero_of_sq_ne h))

theorem affNeg_apply (g : Plane →ᵃ[ℝ] ℝ) (p : Plane) : (-g) p = -(g p) := by
  have := congrFun (AffineMap.coe_neg g) p
  simpa using this

theorem cross_eq_zcross (o a b : Tiling44.Pt) :
    Tiling44.cross o a b = zcross (toZPt o) (toZPt a) (toZPt b) := rfl

theorem dist2_eq_zdist2 (p q : Tiling44.Pt) :
    Tiling44.dist2 p q = zdist2 (toZPt p) (toZPt q) := rfl

def vertexOf (t : Tiling44.Tri) (i : Fin 3) : Tiling44.Pt :=
  ![Tiling44.t1 t, Tiling44.t2 t, Tiling44.t3 t] i

theorem pieceTri_pts (t : Tiling44.Tri) (ht : t ∈ Tiling44.tiles) (i : Fin 3) :
    (pieceTri ht).pts i
      = Erdos634.CertCoord.mkPt (toR (zx (toZPt (vertexOf t i)))) (toR (zy (toZPt (vertexOf t i)))) := by
  fin_cases i <;> rfl

theorem pieceTri_dist_sq (t : Tiling44.Tri) (ht : t ∈ Tiling44.tiles) (i j : Fin 3) :
    dist ((pieceTri ht).pts i) ((pieceTri ht).pts j) ^ 2 = toR (Tiling44.dist2 (vertexOf t i) (vertexOf t j)) := by
  rw [pieceTri_pts t ht i, pieceTri_pts t ht j, Erdos634.CertCoord.dist_sq_mkPt,
    dist2_eq_zdist2]
  exact toR_zdist2 _ _

theorem sep_of_sepBy {P Q : Tiling44.Pt} {A B : Tiling44.Tri}
    (hPQ : (zsub (zx (toZPt P)) (zx (toZPt Q))).1 ^ 2
             ≠ 15 * (zsub (zx (toZPt P)) (zx (toZPt Q))).2 ^ 2
         ∨ (zsub (zy (toZPt P)) (zy (toZPt Q))).1 ^ 2
             ≠ 15 * (zsub (zy (toZPt P)) (zy (toZPt Q))).2 ^ 2)
    (hsep : Tiling44.sepBy P Q A B = true) (hA : A ∈ Tiling44.tiles) (hB : B ∈ Tiling44.tiles) :
    ∃ (f : Plane →ᵃ[ℝ] ℝ) (_ : f.linear ≠ 0) (c : ℝ),
      (∀ x ∈ (pieceTri hA).carrier, f x ≤ c) ∧ (∀ x ∈ (pieceTri hB).carrier, c ≤ f x) := by
  set f : Plane →ᵃ[ℝ] ℝ :=
    Erdos634.CertGeom.lineFun (toR (zx (toZPt P))) (toR (zy (toZPt P)))
      (toR (zx (toZPt Q))) (toR (zy (toZPt Q))) with hfdef
  have hflin : f.linear ≠ 0 := lineFun_ne_zero_of_sq_ne hPQ
  have hfval : ∀ v : Tiling44.Pt,
      f (Erdos634.CertCoord.mkPt (toR (zx (toZPt v))) (toR (zy (toZPt v))))
        = toR (Tiling44.cross P Q v) := by
    intro v
    rw [hfdef, Erdos634.CertGeom.lineFun_apply, Erdos634.CertCoord.mkPt_zero,
      Erdos634.CertCoord.mkPt_one, cross_eq_zcross]
    exact toR_zcross _ _ _
  have hpts : ∀ (t : Tiling44.Tri) (ht : t ∈ Tiling44.tiles) (k : Fin 3),
      (pieceTri ht).pts k
        = Erdos634.CertCoord.mkPt (toR (zx (toZPt (![Tiling44.t1 t, Tiling44.t2 t, Tiling44.t3 t] k))))
            (toR (zy (toZPt (![Tiling44.t1 t, Tiling44.t2 t, Tiling44.t3 t] k)))) := by
    intro t ht k; fin_cases k <;> rfl
  simp only [Tiling44.sepBy, List.all_eq_true, List.mem_cons, Bool.and_eq_true,
    Bool.or_eq_true, List.map, forall_eq_or_imp] at hsep
  rcases hsep with ⟨hsA, hsB⟩ | ⟨hsA, hsB⟩
  · 
    refine ⟨-f, neg_ne_zero.mpr hflin, 0, ?_, ?_⟩
    · exact Erdos634.CertGeom.le_of_forall_pts_le (-f) (t := pieceTri hA) (c := 0)
        (fun k => by
          rw [affNeg_apply, hpts A hA k, hfval, neg_le, neg_zero]
          fin_cases k <;> first | exact Erdos634.Z15Real.toR_nonneg hsA.1 | exact Erdos634.Z15Real.toR_nonneg hsA.2.1 | exact Erdos634.Z15Real.toR_nonneg hsA.2.2.1)
    · intro x hx
      have hb := Erdos634.CertGeom.le_of_forall_pts_le f (t := pieceTri hB) (c := 0)
        (fun k => by
          rw [hpts B hB k, hfval]
          fin_cases k <;> first | exact Erdos634.Z15Real.toR_nonpos hsB.1 | exact Erdos634.Z15Real.toR_nonpos hsB.2.1 | exact Erdos634.Z15Real.toR_nonpos hsB.2.2.1)
      have := hb x hx
      rw [affNeg_apply]
      linarith
  · 
    refine ⟨f, hflin, 0, ?_, ?_⟩
    · exact Erdos634.CertGeom.le_of_forall_pts_le f (t := pieceTri hA) (c := 0)
        (fun k => by
          rw [hpts A hA k, hfval]
          fin_cases k <;> first | exact Erdos634.Z15Real.toR_nonpos hsA.1 | exact Erdos634.Z15Real.toR_nonpos hsA.2.1 | exact Erdos634.Z15Real.toR_nonpos hsA.2.2.1)
    · intro x hx
      have hb := Erdos634.CertGeom.le_of_forall_pts_le (-f) (t := pieceTri hB) (c := 0)
        (fun k => by
          rw [affNeg_apply, hpts B hB k, hfval, neg_le, neg_zero]
          fin_cases k <;> first | exact Erdos634.Z15Real.toR_nonneg hsB.1 | exact Erdos634.Z15Real.toR_nonneg hsB.2.1 | exact Erdos634.Z15Real.toR_nonneg hsB.2.2.1)
      have := hb x hx
      rw [affNeg_apply] at this
      linarith

def edgeCands (A B : Tiling44.Tri) : List (Tiling44.Pt × Tiling44.Pt) :=
  [Tiling44.edgeOf A 0, Tiling44.edgeOf A 1, Tiling44.edgeOf A 2,
   Tiling44.edgeOf B 0, Tiling44.edgeOf B 1, Tiling44.edgeOf B 2]

def sqCond (pq : Tiling44.Pt × Tiling44.Pt) : Bool :=
  decide ((zsub (zx (toZPt pq.1)) (zx (toZPt pq.2))).1 ^ 2
             ≠ 15 * (zsub (zx (toZPt pq.1)) (zx (toZPt pq.2))).2 ^ 2
         ∨ (zsub (zy (toZPt pq.1)) (zy (toZPt pq.2))).1 ^ 2
             ≠ 15 * (zsub (zy (toZPt pq.1)) (zy (toZPt pq.2))).2 ^ 2)

def pairOK (A B : Tiling44.Tri) : Bool :=
  (edgeCands A B).any (fun pq => Tiling44.sepBy pq.1 pq.2 A B && sqCond pq)

theorem all_pairs_ok : ∀ A ∈ Tiling44.tiles, ∀ B ∈ Tiling44.tiles, A ≠ B → pairOK A B = true := by
  decide

theorem sqCond_iff (pq : Tiling44.Pt × Tiling44.Pt) :
    sqCond pq = true ↔
      (zsub (zx (toZPt pq.1)) (zx (toZPt pq.2))).1 ^ 2 ≠ 15 * (zsub (zx (toZPt pq.1)) (zx (toZPt pq.2))).2 ^ 2
        ∨ (zsub (zy (toZPt pq.1)) (zy (toZPt pq.2))).1 ^ 2
            ≠ 15 * (zsub (zy (toZPt pq.1)) (zy (toZPt pq.2))).2 ^ 2 := by
  rw [sqCond, decide_eq_true_iff]

theorem pieces_interiors_disjoint {A B : Tiling44.Tri} (hA : A ∈ Tiling44.tiles)
    (hB : B ∈ Tiling44.tiles) (hne : A ≠ B) :
    Disjoint (interior (pieceTri hA).carrier) (interior (pieceTri hB).carrier) := by
  have hok := all_pairs_ok A hA B hB hne
  simp only [pairOK, List.any_eq_true] at hok
  obtain ⟨pq, hmem, hsep⟩ := hok
  rw [Bool.and_eq_true] at hsep
  obtain ⟨hsepBy, hsq⟩ := hsep
  obtain ⟨f, hf, c, h1, h2⟩ := sep_of_sepBy ((sqCond_iff pq).mp hsq) hsepBy hA hB
  exact Erdos634.CertGeom.interiors_disjoint_of_separating f hf c h1 h2

theorem headI_mem_tiles : Tiling44.tiles.headI ∈ Tiling44.tiles := by
  simp [Tiling44.tiles]

def congOK' (t : Tiling44.Tri) : Bool :=
  decide (∃ σ : Equiv.Perm (Fin 3), ∀ i j : Fin 3,
    Tiling44.dist2 (vertexOf t i) (vertexOf t j)
      = Tiling44.dist2 (vertexOf Tiling44.tiles.headI (σ i)) (vertexOf Tiling44.tiles.headI (σ j)))

theorem all_pieces_cong : ∀ t ∈ Tiling44.tiles, congOK' t = true := by decide

theorem pieceTri_congruent {t : Tiling44.Tri} (ht : t ∈ Tiling44.tiles) :
    (pieceTri ht).Congruent (pieceTri headI_mem_tiles) := by
  have hex := all_pieces_cong t ht
  simp only [congOK', decide_eq_true_eq] at hex
  obtain ⟨σ, hσ⟩ := hex
  refine Erdos634.SssCongruent.congruent_of_sq_dist_perm σ (fun i j => ?_)
  rw [pieceTri_dist_sq t ht, pieceTri_dist_sq Tiling44.tiles.headI headI_mem_tiles]
  exact congrArg Erdos634.Z15Real.toR (hσ i j)

theorem cross_cyclic (o a b : Tiling44.Pt) : Tiling44.cross o a b = Tiling44.cross a b o := by
  simp only [Tiling44.cross, Tiling44.zsub, Tiling44.zmul, Tiling44.px, Tiling44.py, Prod.ext_iff]
  constructor <;> ring

theorem all_pieces_inside : ∀ t ∈ Tiling44.tiles, Tiling44.insideOK t = true := by decide

theorem insideOK_vertex {t : Tiling44.Tri} (ht : t ∈ Tiling44.tiles) (i : Fin 3) :
    Tiling44.znonneg (Tiling44.cross (Tiling44.t1 Tiling44.target) (Tiling44.t2 Tiling44.target)
        (vertexOf t i)) = true
    ∧ Tiling44.znonneg (Tiling44.cross (Tiling44.t2 Tiling44.target) (Tiling44.t3 Tiling44.target)
        (vertexOf t i)) = true
    ∧ Tiling44.znonneg (Tiling44.cross (Tiling44.t3 Tiling44.target) (Tiling44.t1 Tiling44.target)
        (vertexOf t i)) = true := by
  have hins := all_pieces_inside t ht
  simp only [Tiling44.insideOK, Bool.and_eq_true, List.all_eq_true] at hins
  have hv : vertexOf t i ∈ ([Tiling44.t1 t, Tiling44.t2 t, Tiling44.t3 t] : List Tiling44.Pt) := by
    fin_cases i <;> simp [vertexOf]
  have h3 := hins.2 (vertexOf t i) hv
  exact ⟨h3.1.1, h3.1.2, h3.2⟩

theorem vertexOf_mem_targetTri {t : Tiling44.Tri} (ht : t ∈ Tiling44.tiles) (i : Fin 3) :
    Erdos634.CertCoord.mkPt (toR (zx (toZPt (vertexOf t i)))) (toR (zy (toZPt (vertexOf t i))))
      ∈ targetTri.carrier := by
  obtain ⟨h1, h2, h3⟩ := insideOK_vertex ht i
  refine Erdos634.CertCoord.mem_carrier_of_dets (x₀ := toR (zx (toZPt (Tiling44.t1 Tiling44.target))))
    (y₀ := toR (zy (toZPt (Tiling44.t1 Tiling44.target))))
    (x₁ := toR (zx (toZPt (Tiling44.t2 Tiling44.target))))
    (y₁ := toR (zy (toZPt (Tiling44.t2 Tiling44.target))))
    (x₂ := toR (zx (toZPt (Tiling44.t3 Tiling44.target))))
    (y₂ := toR (zy (toZPt (Tiling44.t3 Tiling44.target))))
    target_det_pos ?_ ?_ ?_
  · 
    rw [show Erdos634.CertCoord.det3 (toR (zx (toZPt (vertexOf t i)))) (toR (zy (toZPt (vertexOf t i))))
        (toR (zx (toZPt (Tiling44.t2 Tiling44.target)))) (toR (zy (toZPt (Tiling44.t2 Tiling44.target))))
        (toR (zx (toZPt (Tiling44.t3 Tiling44.target)))) (toR (zy (toZPt (Tiling44.t3 Tiling44.target))))
      = toR (zcross (toZPt (vertexOf t i)) (toZPt (Tiling44.t2 Tiling44.target))
          (toZPt (Tiling44.t3 Tiling44.target))) from toR_zcross _ _ _,
      ← cross_eq_zcross, cross_cyclic (vertexOf t i) (Tiling44.t2 Tiling44.target) (Tiling44.t3 Tiling44.target)]
    exact Erdos634.Z15Real.toR_nonneg h2
  · 
    rw [show Erdos634.CertCoord.det3 (toR (zx (toZPt (Tiling44.t1 Tiling44.target))))
        (toR (zy (toZPt (Tiling44.t1 Tiling44.target)))) (toR (zx (toZPt (vertexOf t i))))
        (toR (zy (toZPt (vertexOf t i)))) (toR (zx (toZPt (Tiling44.t3 Tiling44.target))))
        (toR (zy (toZPt (Tiling44.t3 Tiling44.target))))
      = toR (zcross (toZPt (Tiling44.t1 Tiling44.target)) (toZPt (vertexOf t i))
          (toZPt (Tiling44.t3 Tiling44.target))) from toR_zcross _ _ _,
      ← cross_eq_zcross,
      cross_cyclic (Tiling44.t1 Tiling44.target) (vertexOf t i) (Tiling44.t3 Tiling44.target),
      cross_cyclic (vertexOf t i) (Tiling44.t3 Tiling44.target) (Tiling44.t1 Tiling44.target)]
    exact Erdos634.Z15Real.toR_nonneg h3
  · 
    rw [show Erdos634.CertCoord.det3 (toR (zx (toZPt (Tiling44.t1 Tiling44.target))))
        (toR (zy (toZPt (Tiling44.t1 Tiling44.target)))) (toR (zx (toZPt (Tiling44.t2 Tiling44.target))))
        (toR (zy (toZPt (Tiling44.t2 Tiling44.target)))) (toR (zx (toZPt (vertexOf t i))))
        (toR (zy (toZPt (vertexOf t i))))
      = toR (zcross (toZPt (Tiling44.t1 Tiling44.target)) (toZPt (Tiling44.t2 Tiling44.target))
          (toZPt (vertexOf t i))) from toR_zcross _ _ _,
      ← cross_eq_zcross]
    exact Erdos634.Z15Real.toR_nonneg h1

theorem pieceTri_subset_target {t : Tiling44.Tri} (ht : t ∈ Tiling44.tiles) :
    (pieceTri ht).carrier ⊆ targetTri.carrier :=
  Erdos634.CertGeom.carrier_subset_of_pts_mem (fun k => by
    rw [pieceTri_pts t ht k]; exact vertexOf_mem_targetTri ht k)

noncomputable def pieceAt (i : Fin Tiling44.tiles.length) : Tri :=
  pieceTri (t := Tiling44.tiles[i.val]) (List.getElem_mem i.isLt)

theorem detTri_pieceAt (i : Fin Tiling44.tiles.length) :
    Erdos634.AreaDet.detTri (pieceAt i) = toR (Tiling44.area2 (Tiling44.tiles[i.val])) := by
  unfold pieceAt pieceTri
  rw [Erdos634.CertCoord.detTri_mkTri, det3_eq_toR_cross]
  rfl

theorem foldl_zadd_eq (l : List Tiling44.Z15) (acc : Tiling44.Z15) :
    l.foldl Tiling44.zadd acc = acc + l.sum := by
  induction l generalizing acc with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.sum_cons]
    rw [ih]; apply Prod.ext <;> simp [Tiling44.zadd] <;> ring

theorem zsum_eq_sum (l : List Tiling44.Z15) : Tiling44.zsum l = l.sum := by
  simp only [Tiling44.zsum]; rw [foldl_zadd_eq]; simp

theorem tiling44_zadd_eq_zreal (u v : Tiling44.Z15) : Tiling44.zadd u v = zadd u v := rfl

theorem toR_list_sum (l : List Tiling44.Z15) : toR l.sum = (l.map toR).sum := by
  induction l with
  | nil => simp [toR]
  | cons a t ih =>
    simp only [List.sum_cons, List.map_cons]
    show toR (a + t.sum) = toR a + (List.map toR t).sum
    rw [show (a + t.sum : Tiling44.Z15) = Tiling44.zadd a t.sum from rfl,
      tiling44_zadd_eq_zreal, toR_add, ih]

theorem area_sum_transfer :
    ∑ i : Fin Tiling44.tiles.length, toR (Tiling44.area2 (Tiling44.tiles[i.val]))
      = toR (Tiling44.zsum (Tiling44.tiles.map Tiling44.area2)) := by
  rw [zsum_eq_sum, toR_list_sum, List.map_map,
    ← List.ofFn_getElem_eq_map Tiling44.tiles (toR ∘ Tiling44.area2)]
  rfl

theorem area_sum_eq_target :
    ∑ i : Fin Tiling44.tiles.length, toR (Tiling44.area2 (Tiling44.tiles[i.val]))
      = toR (Tiling44.area2 Tiling44.target) := by
  rw [area_sum_transfer]
  apply congrArg toR
  have h := Tiling44.tiling44_certificate
  simp only [Tiling44.checkAll, Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

theorem abs_detTri_sum_eq_target :
    ∑ i : Fin Tiling44.tiles.length, |Erdos634.AreaDet.detTri (pieceAt i)|
      = |Erdos634.AreaDet.detTri targetTri| := by
  have htarget : Erdos634.AreaDet.detTri targetTri = toR (Tiling44.area2 Tiling44.target) := by
    unfold targetTri
    rw [Erdos634.CertCoord.detTri_mkTri, det3_eq_toR_cross]
    rfl
  have htpos : (0:ℝ) < Erdos634.AreaDet.detTri targetTri := by
    unfold targetTri; rw [Erdos634.CertCoord.detTri_mkTri]; exact target_det_pos
  rw [htarget, abs_of_pos (htarget ▸ htpos)]
  rw [← area_sum_eq_target]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [detTri_pieceAt]
  exact abs_of_pos (toR_pos (all_pieces_pos _ (List.getElem_mem i.isLt)))

theorem tiles_getElem_inj : ∀ i j : Fin Tiling44.tiles.length, i ≠ j →
    Tiling44.tiles[i.val] ≠ Tiling44.tiles[j.val] := by decide

noncomputable def dissection : CongruentDissection Tiling44.tiles.length where
  toDissection := Erdos634.AreaDet.ofDetCertificate targetTri pieceAt
    (fun i => pieceTri_subset_target (List.getElem_mem i.isLt))
    (fun i j hij => pieces_interiors_disjoint (List.getElem_mem i.isLt) (List.getElem_mem j.isLt)
      (tiles_getElem_inj i j hij))
    abs_detTri_sum_eq_target
  model := pieceTri headI_mem_tiles
  tiles_congruent := fun i => pieceTri_congruent (List.getElem_mem i.isLt)

theorem targetTri_pts_eq (k : Fin 3) :
    targetTri.pts k = Erdos634.CertCoord.mkPt
      (toR (zx (toZPt (![Tiling44.t1 Tiling44.target, Tiling44.t2 Tiling44.target,
        Tiling44.t3 Tiling44.target] k))))
      (toR (zy (toZPt (![Tiling44.t1 Tiling44.target, Tiling44.t2 Tiling44.target,
        Tiling44.t3 Tiling44.target] k)))) := by
  fin_cases k <;> rfl

theorem targetTri_dist_sq (i j : Fin 3) :
    dist (targetTri.pts i) (targetTri.pts j) ^ 2
      = toR (Tiling44.dist2
          (![Tiling44.t1 Tiling44.target, Tiling44.t2 Tiling44.target, Tiling44.t3 Tiling44.target] i)
          (![Tiling44.t1 Tiling44.target, Tiling44.t2 Tiling44.target, Tiling44.t3 Tiling44.target] j)) := by
  rw [targetTri_pts_eq i, targetTri_pts_eq j, Erdos634.CertCoord.dist_sq_mkPt, dist2_eq_zdist2]
  exact toR_zdist2 _ _

theorem targetTri_sides :
    dist (targetTri.pts 0) (targetTri.pts 1) ^ 2 = 30976
    ∧ dist (targetTri.pts 1) (targetTri.pts 2) ^ 2 = 16384
    ∧ dist (targetTri.pts 2) (targetTri.pts 0) ^ 2 = 16384 := by
  have e01 : Tiling44.dist2 (Tiling44.t1 Tiling44.target) (Tiling44.t2 Tiling44.target)
      = ((30976:ℤ),(0:ℤ)) := by decide
  have e12 : Tiling44.dist2 (Tiling44.t2 Tiling44.target) (Tiling44.t3 Tiling44.target)
      = ((16384:ℤ),(0:ℤ)) := by decide
  have e20 : Tiling44.dist2 (Tiling44.t3 Tiling44.target) (Tiling44.t1 Tiling44.target)
      = ((16384:ℤ),(0:ℤ)) := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [targetTri_dist_sq 0 1]; simp; rw [e01]; simp [toR]
  · rw [targetTri_dist_sq 1 2]; simp; rw [e12]; simp [toR]
  · rw [targetTri_dist_sq 2 0]; simp; rw [e20]; simp [toR]

theorem model_sides :
    (dist ((pieceTri headI_mem_tiles).pts 0) ((pieceTri headI_mem_tiles).pts 1) ^ 2 = 256
      ∨ dist ((pieceTri headI_mem_tiles).pts 0) ((pieceTri headI_mem_tiles).pts 1) ^ 2 = 576
      ∨ dist ((pieceTri headI_mem_tiles).pts 0) ((pieceTri headI_mem_tiles).pts 1) ^ 2 = 1024)
    ∧ (dist ((pieceTri headI_mem_tiles).pts 1) ((pieceTri headI_mem_tiles).pts 2) ^ 2 = 256
      ∨ dist ((pieceTri headI_mem_tiles).pts 1) ((pieceTri headI_mem_tiles).pts 2) ^ 2 = 576
      ∨ dist ((pieceTri headI_mem_tiles).pts 1) ((pieceTri headI_mem_tiles).pts 2) ^ 2 = 1024)
    ∧ (dist ((pieceTri headI_mem_tiles).pts 2) ((pieceTri headI_mem_tiles).pts 0) ^ 2 = 256
      ∨ dist ((pieceTri headI_mem_tiles).pts 2) ((pieceTri headI_mem_tiles).pts 0) ^ 2 = 576
      ∨ dist ((pieceTri headI_mem_tiles).pts 2) ((pieceTri headI_mem_tiles).pts 0) ^ 2 = 1024) := by
  have e01 : Tiling44.dist2 (vertexOf Tiling44.tiles.headI 0) (vertexOf Tiling44.tiles.headI 1)
      = ((256:ℤ),(0:ℤ)) := by decide
  have e12 : Tiling44.dist2 (vertexOf Tiling44.tiles.headI 1) (vertexOf Tiling44.tiles.headI 2)
      = ((576:ℤ),(0:ℤ)) := by decide
  have e20 : Tiling44.dist2 (vertexOf Tiling44.tiles.headI 2) (vertexOf Tiling44.tiles.headI 0)
      = ((1024:ℤ),(0:ℤ)) := by decide
  refine ⟨Or.inl ?_, Or.inr (Or.inl ?_), Or.inr (Or.inr ?_)⟩
  · rw [pieceTri_dist_sq _ headI_mem_tiles 0 1, e01]; simp [toR]
  · rw [pieceTri_dist_sq _ headI_mem_tiles 1 2, e12]; simp [toR]
  · rw [pieceTri_dist_sq _ headI_mem_tiles 2 0, e20]; simp [toR]

theorem model_sides_exact :
    dist ((pieceTri headI_mem_tiles).pts 0) ((pieceTri headI_mem_tiles).pts 1) ^ 2 = 256
    ∧ dist ((pieceTri headI_mem_tiles).pts 1) ((pieceTri headI_mem_tiles).pts 2) ^ 2 = 576
    ∧ dist ((pieceTri headI_mem_tiles).pts 2) ((pieceTri headI_mem_tiles).pts 0) ^ 2 = 1024 := by
  have e01 : Tiling44.dist2 (vertexOf Tiling44.tiles.headI 0) (vertexOf Tiling44.tiles.headI 1)
      = ((256:ℤ),(0:ℤ)) := by decide
  have e12 : Tiling44.dist2 (vertexOf Tiling44.tiles.headI 1) (vertexOf Tiling44.tiles.headI 2)
      = ((576:ℤ),(0:ℤ)) := by decide
  have e20 : Tiling44.dist2 (vertexOf Tiling44.tiles.headI 2) (vertexOf Tiling44.tiles.headI 0)
      = ((1024:ℤ),(0:ℤ)) := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [pieceTri_dist_sq _ headI_mem_tiles 0 1, e01]; simp [toR]
  · rw [pieceTri_dist_sq _ headI_mem_tiles 1 2, e12]; simp [toR]
  · rw [pieceTri_dist_sq _ headI_mem_tiles 2 0, e20]; simp [toR]

theorem targetTri_eq_mkTri :
    targetTri = Erdos634.CertCoord.mkTri
      (toR (zx (toZPt (Tiling44.t1 Tiling44.target)))) (toR (zy (toZPt (Tiling44.t1 Tiling44.target))))
      (toR (zx (toZPt (Tiling44.t2 Tiling44.target)))) (toR (zy (toZPt (Tiling44.t2 Tiling44.target))))
      (toR (zx (toZPt (Tiling44.t3 Tiling44.target)))) (toR (zy (toZPt (Tiling44.t3 Tiling44.target))))
      target_det_pos.ne' := rfl

theorem exists_dissection_mul_sq (m : ℕ) (hm : 0 < m) :
    ∃ E : CongruentDissection (m * m * Tiling44.tiles.length), E.model = pieceTri headI_mem_tiles :=
  ⟨(Erdos634.Ladder.ladder
      (A := Erdos634.CertCoord.mkPt (toR (zx (toZPt (Tiling44.t1 Tiling44.target))))
        (toR (zy (toZPt (Tiling44.t1 Tiling44.target)))))
      (B := Erdos634.CertCoord.mkPt (toR (zx (toZPt (Tiling44.t2 Tiling44.target))))
        (toR (zy (toZPt (Tiling44.t2 Tiling44.target)))))
      (C := Erdos634.CertCoord.mkPt (toR (zx (toZPt (Tiling44.t3 Tiling44.target))))
        (toR (zy (toZPt (Tiling44.t3 Tiling44.target)))))
      targetTri.indep dissection targetTri_eq_mkTri m hm).choose,
    (Erdos634.Ladder.ladder
      (A := Erdos634.CertCoord.mkPt (toR (zx (toZPt (Tiling44.t1 Tiling44.target))))
        (toR (zy (toZPt (Tiling44.t1 Tiling44.target)))))
      (B := Erdos634.CertCoord.mkPt (toR (zx (toZPt (Tiling44.t2 Tiling44.target))))
        (toR (zy (toZPt (Tiling44.t2 Tiling44.target)))))
      (C := Erdos634.CertCoord.mkPt (toR (zx (toZPt (Tiling44.t3 Tiling44.target))))
        (toR (zy (toZPt (Tiling44.t3 Tiling44.target)))))
      targetTri.indep dissection targetTri_eq_mkTri m hm).choose_spec.2⟩

theorem tiles_length_eq_44 : Tiling44.tiles.length = 44 := by decide

theorem exists_dissection_44_mul_sq (m : ℕ) (hm : 0 < m) :
    ∃ E : CongruentDissection (44 * m ^ 2), E.model = pieceTri headI_mem_tiles := by
  obtain ⟨E, hE⟩ := exists_dissection_mul_sq m hm
  have hnum : m * m * Tiling44.tiles.length = 44 * m ^ 2 := by
    rw [tiles_length_eq_44]; ring
  exact hnum ▸ ⟨E, hE⟩

end Erdos634.Tiling44Bridge
end PackMod_17_01

section PackMod_17_02
namespace Erdos634.Draft.CornerAdjacency

open Erdos634.Geometry Erdos634.CertCoord Erdos634.Draft.NearBaseVertex

theorem cross_self' (u : Plane) : cross u u = 0 := by rw [cross_apply]; ring

theorem cross_anti (u v : Plane) : cross v u = -cross u v := by rw [cross_apply, cross_apply]; ring

theorem cross_add_left' (u v w : Plane) : cross (u + v) w = cross u w + cross v w := by
  simp only [cross_apply, PiLp.add_apply]; ring

theorem cross_smul_left' (a : ℝ) (u w : Plane) : cross (a • u) w = a * cross u w := by
  simp only [cross_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem cross_sub_right' (u v w : Plane) : cross u (v - w) = cross u v - cross u w := by
  simp only [cross_apply, PiLp.sub_apply]; ring

theorem cramer (F1 F2 D : Plane) :
    cross F1 F2 • D = cross D F2 • F1 + cross F1 D • F2 := by
  ext l; fin_cases l <;> simp only [cross_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
    simp <;> ring

theorem smul_of_cross_zero {F U : Plane} {Δ : ℝ} (hΔ : Δ ≠ 0) (G : Plane)
    (hFG : cross F G = Δ) (h : cross F U = 0) : U = (cross U G / Δ) • F := by
  have hc := cramer F G U
  rw [hFG, h, zero_smul, add_zero] at hc
  rw [div_eq_inv_mul, mul_smul, ← hc, smul_smul, inv_mul_cancel₀ hΔ, one_smul]

theorem lim_nonneg {a b : ℝ} {S : Set ℕ} (hS : S.Infinite)
    (h : ∀ n ∈ S, 0 ≤ a - (1 / ((n : ℝ) + 1)) * b) : 0 ≤ a := by
  by_contra ha; push Not at ha
  obtain ⟨n, hnS, hn⟩ := hS.exists_gt ⌈|b| / (-a)⌉₊
  have h1 : |b| / (-a) < (n : ℝ) + 1 := by
    have := Nat.le_ceil (|b| / (-a))
    have : (⌈|b| / (-a)⌉₊ : ℝ) < n := by exact_mod_cast hn
    linarith
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h2 : |b| < -a * ((n : ℝ) + 1) := by rw [div_lt_iff₀ (by linarith)] at h1; linarith
  have h3 : (1 / ((n : ℝ) + 1)) * b ≥ -(|b| / ((n : ℝ) + 1)) := by
    rw [one_div_mul_eq_div, ge_iff_le, neg_le, ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith [neg_abs_le b]) hpos.le
  have h4 : |b| / ((n : ℝ) + 1) < -a := by rwa [div_lt_iff₀ hpos]
  have := h n hnS
  linarith

def IsFlankPair (T : Tri) (k : Fin 3) (x U W : Plane) : Prop :=
  (U = T.pts (k + 1) - x ∧ W = T.pts (k + 2) - x) ∨ (U = T.pts (k + 2) - x ∧ W = T.pts (k + 1) - x)

theorem open_dir_interior (T : Tri) (k : Fin 3) {x U W : Plane} (hk : T.pts k = x)
    (hUW : IsFlankPair T k x U W) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε * (s + t) < 1) : x + ε • (s • U + t • W) ∈ interior T.carrier := by
  rcases hUW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact corner_interior T k hk hs ht hε hε1
  · have := corner_interior T k hk ht hs hε (by linarith)
    rwa [add_comm (t • _)] at this

theorem no_common_open {N : ℕ} (T : Fin N → Tri) {x : Plane}
    (hdisj : Pairwise fun i j => Disjoint (interior (T i).carrier) (interior (T j).carrier))
    {i j : Fin N} (hij : i ≠ j) {k m : Fin 3} {U W U' W' : Plane} (hk : (T i).pts k = x)
    (hm : (T j).pts m = x) (hUW : IsFlankPair (T i) k x U W) (hUW' : IsFlankPair (T j) m x U' W')
    {s t s' t' : ℝ} (hs : 0 < s) (ht : 0 < t) (hs' : 0 < s') (ht' : 0 < t')
    (heq : s • U + t • W = s' • U' + t' • W') : False := by
  set ε := 1 / (2 * (s + t + s' + t') + 1) with hεdef
  have hε : 0 < ε := by positivity
  have hsum : 0 < 2 * (s + t + s' + t') + 1 := by positivity
  have hε1 : ε * (s + t) < 1 := by
    rw [hεdef, one_div_mul_eq_div, div_lt_one hsum]; linarith
  have hε2 : ε * (s' + t') < 1 := by
    rw [hεdef, one_div_mul_eq_div, div_lt_one hsum]; linarith
  have z1 := open_dir_interior (T i) k hk hUW hs ht hε hε1
  have z2 := open_dir_interior (T j) m hm hUW' hs' ht' hε hε2
  rw [heq] at z1
  exact Set.disjoint_left.mp (hdisj hij) z1 z2

theorem no_common_open_edge {N : ℕ} (T : Fin N → Tri) {x : Plane}
    (hdisj : Pairwise fun i j => Disjoint (interior (T i).carrier) (interior (T j).carrier))
    {i j : Fin N} (hij : i ≠ j) {k m : Fin 3} {U W : Plane} (hk : (T i).pts k = x)
    (hUW : IsFlankPair (T i) k x U W) (hm0 : (T j).basis.coord m x = 0)
    (hmpos : ∀ l, l ≠ m → 0 < (T j).basis.coord l x) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hc : 0 < sgn (T j) * cross ((T j).pts (m + 2) - (T j).pts (m + 1)) (s • U + t • W)) :
    False := by
  obtain ⟨ρ, hρ, hint⟩ := edge_open_interior (T j) m hm0 hmpos
  obtain ⟨ε, hε, hεB, hεV⟩ := small_eps (s • U + t • W) hρ (B := 1 / (s + t)) (by positivity)
  have hst : 0 < s + t := by linarith
  have z1 := open_dir_interior (T i) k hk hUW hs ht hε (by rw [lt_div_iff₀ hst] at hεB; linarith)
  have z2 := hint _ ε hε hεV hc
  exact Set.disjoint_left.mp (hdisj hij) z1 z2

theorem corner_cone_vec (T : Tri) (k : Fin 3) {x D : Plane} (hx : T.pts k = x) {ε : ℝ}
    (hε : 0 < ε) (hy : x + ε • D ∈ T.carrier) :
    ∃ s t : ℝ, 0 ≤ s ∧ 0 ≤ t ∧ D = s • (T.pts (k + 1) - x) + t • (T.pts (k + 2) - x) := by
  obtain ⟨s, t, hs, ht, h0, h1⟩ := corner_cone T k hx hε hy
  refine ⟨s, t, hs, ht, ?_⟩
  ext l; fin_cases l
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; simpa using h0
  · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]; simpa using h1

theorem cone_cross {F1 F2 D : Plane} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hD : D = s • F1 + t • F2) :
    0 ≤ cross F1 D * cross F1 F2 ∧ 0 ≤ cross D F2 * cross F1 F2 := by
  subst hD
  have e1 : cross F1 (s • F1 + t • F2) * cross F1 F2 = t * cross F1 F2 ^ 2 := by
    rw [cross_add_right, cross_smul_right, cross_smul_right, cross_self']; ring
  have e2 : cross (s • F1 + t • F2) F2 * cross F1 F2 = s * cross F1 F2 ^ 2 := by
    rw [cross_add_left', cross_smul_left', cross_smul_left', cross_self']; ring
  rw [e1, e2]; exact ⟨by positivity, by positivity⟩

set_option maxHeartbeats 1000000 in

theorem flank_neighbour {N : ℕ} (T : Fin N → Tri) (x : Plane) {r : ℝ} (hr : 0 < r)
    (hcov : Metric.ball x r ⊆ ⋃ i, (T i).carrier)
    (hdisj : Pairwise fun i j => Disjoint (interior (T i).carrier) (interior (T j).carrier))
    {i : Fin N} {k : Fin 3} (hk : (T i).pts k = x) {U W : Plane}
    (hUW : IsFlankPair (T i) k x U W) :
    ∃ j, j ≠ i ∧ x ∈ (T j).carrier ∧
      ((∃ m : Fin 3, (T j).pts m = x ∧ ∃ U' W' : Plane, IsFlankPair (T j) m x U' W' ∧
          ∃ S : ℝ, 0 < S ∧ U = S • U' ∧ cross U W' * cross U W < 0) ∨
       (∃ m : Fin 3, (T j).basis.coord m x = 0 ∧ (∀ l, l ≠ m → 0 < (T j).basis.coord l x) ∧
          cross ((T j).pts (m + 2) - (T j).pts (m + 1)) U = 0 ∧
          sgn (T j) * cross ((T j).pts (m + 2) - (T j).pts (m + 1)) W < 0)) := by
  classical
  have hn : 0 < N := Fin.pos i
  
  have hΔi : cross U W ≠ 0 := by
    have h := hind_h (T i) k hk
    rcases hUW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro h0; apply h; simp only [cross_apply, PiLp.sub_apply] at h0; linarith
    · intro h0; apply h; simp only [cross_apply, PiLp.sub_apply] at h0; linarith
  have hU0 : U ≠ 0 := by rintro rfl; apply hΔi; simp [cross_apply]
  
  set Dn : ℕ → Plane := fun n => U - (1 / ((n : ℝ) + 1)) • W with hDn
  have hDn0 : ∀ n, Dn n ≠ 0 := by
    intro n h
    apply hΔi
    have : cross (Dn n) W = cross U W := by
      simp only [hDn, cross_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [← this, h]; simp [cross_apply]
  have hcovn : ∀ n, ∃ j : Fin N, ∃ ε : ℝ, 0 < ε ∧ x ∈ (T j).carrier ∧ x + ε • Dn n ∈ (T j).carrier :=
    fun n => cover_tile T x hr hcov hn (hDn0 n)
  choose J ε hε hxJ hyJ using hcovn
  obtain ⟨j, hjinf0⟩ := Finite.exists_infinite_fiber J
  set S := J ⁻¹' {j} with hSdef
  have hjinf : S.Infinite := Set.infinite_coe_iff.mp hjinf0
  have hS : ∀ n ∈ S, J n = j := fun n hn => hn
  obtain ⟨n0, hn0⟩ := hjinf.nonempty
  have hxj : x ∈ (T j).carrier := by rw [← hS n0 hn0]; exact hxJ n0
  
  have hji : j ≠ i := by
    rintro rfl
    have hy := hyJ n0; rw [hS n0 hn0] at hy
    obtain ⟨s, t, hs, ht, hD⟩ := corner_cone_vec (T j) k hk (hε n0) hy
    have hD' : Dn n0 = s • U + t • W ∨ Dn n0 = t • U + s • W := by
      rcases hUW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hD
      · exact Or.inr (by rw [hD, add_comm])
    have hc : cross U (Dn n0) = -(1 / ((n0 : ℝ) + 1)) * cross U W := by
      simp only [hDn, cross_sub_right', cross_smul_right, cross_self']; ring
    have hpos : (0 : ℝ) < 1 / ((n0 : ℝ) + 1) := by positivity
    rcases hD' with h | h
    · rw [h, cross_add_right, cross_smul_right, cross_smul_right, cross_self'] at hc
      have : (t + 1 / ((n0 : ℝ) + 1)) * cross U W = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · linarith
      · exact hΔi h1
    · rw [h, cross_add_right, cross_smul_right, cross_smul_right, cross_self'] at hc
      have : (s + 1 / ((n0 : ℝ) + 1)) * cross U W = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · linarith
      · exact hΔi h1
  refine ⟨j, hji, hxj, ?_⟩
  by_cases hv : ∃ m, (T j).pts m = x
  · 
    left
    obtain ⟨m, hm⟩ := hv
    refine ⟨m, hm, ?_⟩
    set F1 := (T j).pts (m + 1) - x with hF1
    set F2 := (T j).pts (m + 2) - x with hF2
    have hΔj : cross F1 F2 ≠ 0 := by
      have h := hind_h (T j) m hm
      simpa [hF1, hF2, cross_apply] using h
    
    have hA : ∀ n ∈ S, 0 ≤ cross F1 (Dn n) * cross F1 F2 ∧ 0 ≤ cross (Dn n) F2 * cross F1 F2 := by
      intro n hnS
      have hy := hyJ n; rw [hS n hnS] at hy
      obtain ⟨s, t, hs, ht, hD⟩ := corner_cone_vec (T j) m hm (hε n) hy
      exact cone_cross hs ht hD
    have hL1 : 0 ≤ cross F1 U * cross F1 F2 := by
      apply lim_nonneg (b := cross F1 W * cross F1 F2) hjinf
      intro n hnS
      have := (hA n hnS).1
      simp only [hDn, cross_sub_right', cross_smul_right] at this
      linarith
    have hL2 : 0 ≤ cross U F2 * cross F1 F2 := by
      apply lim_nonneg (b := cross W F2 * cross F1 F2) hjinf
      intro n hnS
      have := (hA n hnS).2
      simp only [hDn] at this
      rw [sub_eq_add_neg, cross_add_left', ← neg_smul, cross_smul_left'] at this
      linarith
    
    have hnot : ¬ (0 < cross F1 U * cross F1 F2 ∧ 0 < cross U F2 * cross F1 F2) := by
      rintro ⟨h1, h2⟩
      
      set p := cross U F2 * cross F1 F2
      set q := cross F1 U * cross F1 F2
      set p' := cross W F2 * cross F1 F2
      set q' := cross F1 W * cross F1 F2
      set δ := min p q / (2 * (|p'| + |q'| + 1)) with hδ
      have hδ0 : 0 < δ := by
        have : 0 < min p q := lt_min h2 h1
        positivity
      have hmin1 : min p q ≤ p := min_le_left _ _
      have hmin2 : min p q ≤ q := min_le_right _ _
      have hδp : δ * |p'| < p := by
        have hden : 0 < 2 * (|p'| + |q'| + 1) := by positivity
        have : δ * (2 * (|p'| + |q'| + 1)) = min p q := by
          rw [hδ]; field_simp
        nlinarith [abs_nonneg p', abs_nonneg q']
      have hδq : δ * |q'| < q := by
        have hden : 0 < 2 * (|p'| + |q'| + 1) := by positivity
        have : δ * (2 * (|p'| + |q'| + 1)) = min p q := by
          rw [hδ]; field_simp
        nlinarith [abs_nonneg p', abs_nonneg q']
      set Dp := U + δ • W with hDp
      have hs' : 0 < cross Dp F2 * cross F1 F2 := by
        have : cross Dp F2 * cross F1 F2 = p + δ * p' := by
          simp only [hDp, cross_add_left', cross_smul_left', p, p']; ring
        rw [this]; nlinarith [neg_abs_le p']
      have ht' : 0 < cross F1 Dp * cross F1 F2 := by
        have : cross F1 Dp * cross F1 F2 = q + δ * q' := by
          simp only [hDp, cross_add_right, cross_smul_right, q, q']; ring
        rw [this]; nlinarith [neg_abs_le q']
      have hΔ2 : 0 < cross F1 F2 ^ 2 := by positivity
      have hs'' : 0 < cross Dp F2 / cross F1 F2 := by
        rw [show cross Dp F2 / cross F1 F2 = cross Dp F2 * cross F1 F2 / cross F1 F2 ^ 2 by
          field_simp]
        positivity
      have ht'' : 0 < cross F1 Dp / cross F1 F2 := by
        rw [show cross F1 Dp / cross F1 F2 = cross F1 Dp * cross F1 F2 / cross F1 F2 ^ 2 by
          field_simp]
        positivity
      have heq : (1 : ℝ) • U + δ • W
          = (cross Dp F2 / cross F1 F2) • F1 + (cross F1 Dp / cross F1 F2) • F2 := by
        have hc := cramer F1 F2 Dp
        rw [one_smul, ← hDp]
        rw [div_eq_inv_mul, div_eq_inv_mul, mul_smul, mul_smul, ← smul_add, ← hc, smul_smul,
          inv_mul_cancel₀ hΔj, one_smul]
      exact no_common_open T hdisj hji.symm hk hm hUW (Or.inl ⟨rfl, rfl⟩) one_pos hδ0 hs'' ht''
        heq
    
    have hF1pos : ∀ {a : ℝ}, 0 < a * cross F1 F2 ^ 2 → 0 < a := fun h =>
      pos_of_mul_pos_left h (by positivity)
    rcases not_and_or.mp hnot with h | h
    · 
      have h0 : cross F1 U = 0 := by
        have := le_antisymm (not_lt.mp h) hL1
        rcases mul_eq_zero.mp this with h' | h'
        · exact h'
        · exact absurd h' hΔj
      have hUe := smul_of_cross_zero hΔj F2 rfl h0
      set S0 := cross U F2 / cross F1 F2 with hS0
      have hS0ne : S0 ≠ 0 := by
        intro h'; rw [h', zero_smul] at hUe; exact hU0 hUe
      have hS0pos : 0 < S0 := by
        have : 0 ≤ S0 := by
          rw [hS0, show cross U F2 / cross F1 F2 = cross U F2 * cross F1 F2 / cross F1 F2 ^ 2 by
            field_simp]
          positivity
        exact lt_of_le_of_ne this (Ne.symm hS0ne)
      refine ⟨F1, F2, Or.inl ⟨rfl, rfl⟩, S0, hS0pos, hUe, ?_⟩
      
      have hW : cross F1 W * cross F1 F2 ≤ 0 := by
        have key : ∀ n ∈ S, 0 ≤ -(1 / ((n : ℝ) + 1)) * (cross F1 W * cross F1 F2) := by
          intro n hnS
          have := (hA n hnS).1
          simp only [hDn, cross_sub_right', cross_smul_right, h0] at this
          linarith
        by_contra hc; push Not at hc
        obtain ⟨n, hnS⟩ := hjinf.nonempty
        have := key n hnS
        have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        nlinarith
      have hW' : cross F1 W ≠ 0 := by
        intro h'
        apply hΔi
        rw [hUe, cross_smul_left', h', mul_zero]
      have e1 : cross U F2 = S0 * cross F1 F2 := by rw [hUe, cross_smul_left']
      have e2 : cross U W = S0 * cross F1 W := by rw [hUe, cross_smul_left']
      rw [e1, e2]
      have hlt : cross F1 W * cross F1 F2 < 0 :=
        lt_of_le_of_ne hW (mul_ne_zero hW' hΔj)
      have e3 : S0 * cross F1 F2 * (S0 * cross F1 W)
          = (S0 * S0) * (cross F1 W * cross F1 F2) := by ring
      rw [e3]; exact mul_neg_of_pos_of_neg (mul_pos hS0pos hS0pos) hlt
    · 
      have h0 : cross U F2 = 0 := by
        have := le_antisymm (not_lt.mp h) hL2
        rcases mul_eq_zero.mp this with h' | h'
        · exact h'
        · exact absurd h' hΔj
      have h0' : cross F2 U = 0 := by rw [cross_anti, h0, neg_zero]
      have hΔj' : cross F2 F1 ≠ 0 := by rw [cross_anti]; exact neg_ne_zero.mpr hΔj
      have hUe := smul_of_cross_zero hΔj' F1 rfl h0'
      set S0 := cross U F1 / cross F2 F1 with hS0
      have hS0ne : S0 ≠ 0 := by
        intro h'; rw [h', zero_smul] at hUe; exact hU0 hUe
      have hS0pos : 0 < S0 := by
        have : 0 ≤ S0 := by
          have e : S0 = cross F1 U * cross F1 F2 / cross F1 F2 ^ 2 := by
            rw [hS0, cross_anti F2 F1, cross_anti U F1]; field_simp
          rw [e]; positivity
        exact lt_of_le_of_ne this (Ne.symm hS0ne)
      refine ⟨F2, F1, Or.inr ⟨rfl, rfl⟩, S0, hS0pos, hUe, ?_⟩
      have hW : cross W F2 * cross F1 F2 ≤ 0 := by
        have key : ∀ n ∈ S, 0 ≤ -(1 / ((n : ℝ) + 1)) * (cross W F2 * cross F1 F2) := by
          intro n hnS
          have := (hA n hnS).2
          simp only [hDn] at this
          rw [sub_eq_add_neg, cross_add_left', ← neg_smul, cross_smul_left', h0] at this
          linarith
        by_contra hc; push Not at hc
        obtain ⟨n, hnS⟩ := hjinf.nonempty
        have := key n hnS
        have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        nlinarith
      have hW' : cross W F2 ≠ 0 := by
        intro h'
        apply hΔi
        rw [hUe, cross_smul_left', cross_anti, h', neg_zero, mul_zero]
      have e1 : cross U F1 = S0 * cross F2 F1 := by rw [hUe, cross_smul_left']
      have e2 : cross U W = S0 * cross F2 W := by rw [hUe, cross_smul_left']
      rw [e1, e2, cross_anti F1 F2, cross_anti W F2]
      have hlt : cross W F2 * cross F1 F2 < 0 :=
        lt_of_le_of_ne hW (mul_ne_zero hW' hΔj)
      have e3 : S0 * -cross F1 F2 * (S0 * -cross W F2)
          = (S0 * S0) * (cross W F2 * cross F1 F2) := by ring
      rw [e3]; exact mul_neg_of_pos_of_neg (mul_pos hS0pos hS0pos) hlt
  · 
    right
    push Not at hv
    rcases (T j).classify (fun m h => hv m h.symm) with hall | ⟨m, hm0, hmpos⟩ | ⟨m, hneg⟩
    · exfalso
      obtain ⟨ρ, hρ, hsub⟩ := (T j).ball_subset_of_pos hall
      obtain ⟨τ, hτ, hτB, hτV⟩ := small_eps ((1 : ℝ) • U + (1 : ℝ) • W) hρ (B := 1 / 2)
        (by norm_num)
      have hz1 := open_dir_interior (T i) k hk hUW one_pos one_pos hτ (by linarith)
      have hz2 : x + τ • ((1 : ℝ) • U + (1 : ℝ) • W) ∈ interior (T j).carrier := by
        apply interior_maximal hsub Metric.isOpen_ball
        rw [Metric.mem_ball, dist_add_smul _ _ hτ.le]; exact hτV
      exact Set.disjoint_left.mp (hdisj hji.symm) hz1 hz2
    · refine ⟨m, hm0, hmpos, ?_⟩
      set E := (T j).pts (m + 2) - (T j).pts (m + 1) with hE
      have hA : ∀ n ∈ S, 0 ≤ sgn (T j) * cross E (Dn n) := by
        intro n hnS
        have hy := hyJ n; rw [hS n hnS] at hy
        exact edge_cone_dir (T j) m hm0 (hε n) hy
      have hL : 0 ≤ sgn (T j) * cross E U := by
        apply lim_nonneg (b := sgn (T j) * cross E W) hjinf
        intro n hnS
        have := hA n hnS
        simp only [hDn, cross_sub_right', cross_smul_right] at this
        linarith
      have hnot : ¬ 0 < sgn (T j) * cross E U := by
        intro hpos
        set p := sgn (T j) * cross E U
        set p' := sgn (T j) * cross E W
        set δ := p / (2 * (|p'| + 1)) with hδ
        have hδ0 : 0 < δ := by positivity
        have hδp : δ * |p'| < p := by
          have : δ * (2 * (|p'| + 1)) = p := by rw [hδ]; field_simp
          nlinarith [abs_nonneg p']
        apply no_common_open_edge T hdisj hji.symm hk hUW hm0 hmpos one_pos hδ0
        have : sgn (T j) * cross E ((1 : ℝ) • U + δ • W) = p + δ * p' := by
          simp only [cross_add_right, cross_smul_right, p, p']; ring
        rw [this]; nlinarith [neg_abs_le p']
      have h0 : sgn (T j) * cross E U = 0 := le_antisymm (not_lt.mp hnot) hL
      have hsgn : sgn (T j) ≠ 0 := by
        have := sgn_sq (T j); intro h; rw [h] at this; norm_num at this
      have hEU : cross E U = 0 := by
        rcases mul_eq_zero.mp h0 with h | h
        · exact absurd h hsgn
        · exact h
      refine ⟨hEU, ?_⟩
      have hW : sgn (T j) * cross E W ≤ 0 := by
        by_contra hc; push Not at hc
        obtain ⟨n, hnS⟩ := hjinf.nonempty
        have := hA n hnS
        simp only [hDn, cross_sub_right', cross_smul_right, hEU] at this
        have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        nlinarith
      have hEne : E ≠ 0 := by
        intro h
        have := el_pos (T j) m
        rw [dist_eq_norm, ← hE, h, norm_zero] at this
        exact lt_irrefl _ this
      have hEW : cross E W ≠ 0 := by
        intro h'
        
        apply hΔi
        have hE2 : E 0 ^ 2 + E 1 ^ 2 ≠ 0 := by
          intro h2
          apply hEne
          have h0' : E 0 = 0 := by nlinarith [sq_nonneg (E 0), sq_nonneg (E 1)]
          have h1' : E 1 = 0 := by nlinarith [sq_nonneg (E 0), sq_nonneg (E 1)]
          ext l; fin_cases l <;> simp [h0', h1']
        simp only [cross_apply] at hEU h' ⊢
        have : (U 0 * W 1 - U 1 * W 0) * (E 0 ^ 2 + E 1 ^ 2) = 0 := by
          linear_combination -(W 1 * E 1 + W 0 * E 0) * hEU + (U 1 * E 1 + U 0 * E 0) * h'
        rcases mul_eq_zero.mp this with h3 | h3
        · exact h3
        · exact absurd h3 hE2
      exact lt_of_le_of_ne hW (mul_ne_zero hsgn hEW)
    · exfalso
      have := ((mem_carrier_iff _ _).mp hxj) m
      linarith

theorem flank_neighbour_dissection {N : ℕ} (D : Dissection N) {x : Plane}
    (hx : x ∈ interior D.target.carrier) {i : Fin N} {k : Fin 3} (hk : (D.tile i).pts k = x)
    {U W : Plane} (hUW : IsFlankPair (D.tile i) k x U W) :
    ∃ j, j ≠ i ∧ x ∈ (D.tile j).carrier ∧
      ((∃ m : Fin 3, (D.tile j).pts m = x ∧ ∃ U' W' : Plane, IsFlankPair (D.tile j) m x U' W' ∧
          ∃ S : ℝ, 0 < S ∧ U = S • U' ∧ cross U W' * cross U W < 0) ∨
       (∃ m : Fin 3, (D.tile j).basis.coord m x = 0 ∧
          (∀ l, l ≠ m → 0 < (D.tile j).basis.coord l x) ∧
          cross ((D.tile j).pts (m + 2) - (D.tile j).pts (m + 1)) U = 0 ∧
          sgn (D.tile j) * cross ((D.tile j).pts (m + 2) - (D.tile j).pts (m + 1)) W < 0)) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hcov : Metric.ball x r ⊆ ⋃ i, (D.tile i).carrier := by rw [D.covers]; exact hball
  exact flank_neighbour D.tile x hr hcov D.interiors_disjoint hk hUW

end Erdos634.Draft.CornerAdjacency
end PackMod_17_02

section PackMod_17_03
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSParity

open DirichletCharacter
open Erdos634.LemmaSGpp (sum_prim card_prim)
open Erdos634.LemmaSN (pred_dvd)
open Erdos634.DirichletCRT (isPrimitive_iff decomp)

theorem neg_one_eq_one_iff {N : ℕ} : (-1 : ZMod N) = 1 ↔ N ∣ 2 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro h; linear_combination -h
  · intro h; linear_combination -h

def EP (d : ℕ) : Prop := ∃ χ : DirichletCharacter ℂ d, χ.IsPrimitive ∧ χ (-1) = 1
def OP (d : ℕ) : Prop := ∃ χ : DirichletCharacter ℂ d, χ.IsPrimitive ∧ χ (-1) = -1

section PP
variable {q v : ℕ} [hq : Fact q.Prime]

theorem pp_counts (hv : 1 ≤ v) :
    ∃ E O : ℕ, (0 < E ↔ EP (q ^ v)) ∧ (0 < O ↔ OP (q ^ v)) ∧
      E + O + (q ^ (v - 1)).totient = (q ^ v).totient ∧
      (E : ℂ) - O = (if q ^ v ∣ 2 then ((q ^ v).totient : ℂ) else 0) -
        (if q ^ (v - 1) ∣ 2 then ((q ^ (v - 1)).totient : ℂ) else 0) := by
  classical
  haveI : NeZero (q ^ v) := ⟨pow_ne_zero _ hq.out.ne_zero⟩
  set Pr := univ.filter (fun χ : DirichletCharacter ℂ (q ^ v) => χ.IsPrimitive)
  set Ev := Pr.filter (fun χ => χ (-1) = 1)
  set Od := Pr.filter (fun χ => ¬ χ (-1) = 1)
  have hsplit := card_filter_add_card_filter_not (s := Pr) (fun χ => χ (-1) = 1)
  have hodd : ∀ χ ∈ Od, χ (-1) = -1 := by
    intro χ hχ
    exact (Erdos634.LemmaSG.val_neg_one χ).resolve_left (mem_filter.1 hχ).2
  refine ⟨Ev.card, Od.card, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h; obtain ⟨χ, hχ⟩ := card_pos.1 h
      exact ⟨χ, (mem_filter.1 (mem_filter.1 hχ).1).2, (mem_filter.1 hχ).2⟩
    · rintro ⟨χ, hp, he⟩
      exact card_pos.2 ⟨χ, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hp⟩, he⟩⟩
  · constructor
    · intro h; obtain ⟨χ, hχ⟩ := card_pos.1 h
      exact ⟨χ, (mem_filter.1 (mem_filter.1 hχ).1).2, hodd χ hχ⟩
    · rintro ⟨χ, hp, ho⟩
      refine card_pos.2 ⟨χ, mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hp⟩, ?_⟩⟩
      rw [ho]; norm_num
  · rw [hsplit]; exact card_prim hv
  · have hS := sum_prim hv (-1 : (ZMod (q ^ v))ˣ)
    rw [← sum_filter_add_sum_filter_not Pr (fun χ => χ (-1) = 1)] at hS
    simp only [Units.val_neg, Units.val_one] at hS
    rw [sum_congr rfl (fun χ hχ => (mem_filter.1 hχ).2),
      sum_congr rfl (fun χ hχ => hodd χ hχ), sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hS
    simp only [ZMod.cast_neg (pred_dvd q v), ZMod.cast_one (pred_dvd q v), neg_one_eq_one_iff] at hS
    linear_combination hS

theorem pp_parity (hv : 1 ≤ v) (h2 : q ^ v ≠ 2) :
    (EP (q ^ v) ↔ q ^ v ≠ 3 ∧ q ^ v ≠ 4) ∧ OP (q ^ v) := by
  obtain ⟨E, O, hE, hO, hsum, hdiff⟩ := pp_counts (q := q) hv
  have hq2 := hq.out.two_le
  have hqv : 2 ≤ q ^ v := le_trans hq2 (Nat.le_self_pow (by omega) q)
  rw [if_neg (fun h => h2 (le_antisymm (Nat.le_of_dvd (by norm_num) h) hqv))] at hdiff
  have hpow : q ^ v = q ^ (v - 1) * q := by rw [← pow_succ]; congr 1; omega
  have htot : (q ^ v).totient = q ^ (v - 1) * (q - 1) := by
    rw [Nat.totient_prime_pow hq.out (by omega)]
  by_cases hd2 : q ^ (v - 1) ∣ 2
  · rw [if_pos hd2] at hdiff
    have hN : q ^ (v - 1) = 1 ∨ q ^ (v - 1) = 2 := by
      have := Nat.le_of_dvd (by norm_num) hd2
      have := Nat.pos_of_ne_zero (pow_ne_zero (v - 1) hq.out.ne_zero)
      omega
    have hD : (q ^ (v - 1)).totient = 1 := by
      rcases hN with h | h <;> rw [h] <;> decide
    rw [hD] at hdiff hsum
    have hEO : E + 1 = O := by
      have : ((E + 1 : ℕ) : ℂ) = O := by push_cast; linear_combination hdiff
      exact_mod_cast this
    refine ⟨?_, hO.1 (by omega)⟩
    rw [← hE]
    rcases hN with h | h
    · rw [h, one_mul] at hpow htot
      rw [hpow]
      constructor
      · intro hE0; constructor <;> omega
      · rintro ⟨h3, h4⟩; omega
    · have hq2' : q = 2 := by
        have hv1 : 1 ≤ v - 1 := by
          by_contra hc; have : v - 1 = 0 := by omega
          rw [this, pow_zero] at h; omega
        have : q ∣ 2 := h ▸ dvd_pow_self q (by omega)
        exact (Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).1 this
      subst hq2'
      rw [h] at hpow htot
      rw [hpow]
      constructor
      · intro hE0; omega
      · rintro ⟨-, h4⟩; exact absurd rfl h4
  · rw [if_neg hd2, sub_zero] at hdiff
    have hEO : E = O := by exact_mod_cast (sub_eq_zero.1 hdiff)
    have hD0 : 0 < (q ^ (v - 1)).totient := Nat.totient_pos.2 (pow_pos hq.out.pos _)
    have hlt := Erdos634.LemmaSGpp.totient_lt (q := q) hv h2
    have hpos : 0 < E := by omega
    refine ⟨⟨fun _ => ⟨?_, ?_⟩, fun _ => hE.1 hpos⟩, hO.1 (by omega)⟩
    · intro h3
      have hq3 : q = 3 := (Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_three).1
        (h3 ▸ dvd_pow_self q (by omega))
      subst hq3
      have hv1 : v = 1 := Nat.pow_right_injective (by norm_num : 2 ≤ 3)
        (show 3 ^ v = 3 ^ 1 by rw [h3])
      subst hv1; exact hd2 (by simp)
    · intro h4
      have hq2' : q = 2 := by
        have : q ∣ 2 ^ 2 := by
          rw [show (2 : ℕ) ^ 2 = 4 by norm_num, ← h4]; exact dvd_pow_self q (by omega)
        exact (Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).1 (hq.out.dvd_of_dvd_pow this)
      subst hq2'
      have hv2 : v = 2 := Nat.pow_right_injective (le_refl 2)
        (show 2 ^ v = 2 ^ 2 by rw [h4])
      subst hv2; exact hd2 (by norm_num)

end PP

theorem prod_neg_one {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂] (ψ : DirichletCharacter ℂ m₁)
    (η : DirichletCharacter ℂ m₂) :
    (changeLevel (Nat.dvd_mul_right m₁ m₂) ψ * changeLevel (Nat.dvd_mul_left m₂ m₁) η) (-1) =
      ψ (-1) * η (-1) := by
  haveI : NeZero (m₁ * m₂) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  rw [MulChar.coeToFun_mul, Pi.mul_apply, Erdos634.LemmaSG2.changeLevel_neg_one,
    Erdos634.LemmaSG2.changeLevel_neg_one]

theorem EP_mul {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) :
    EP (a * b) ↔ (EP a ∧ EP b) ∨ (OP a ∧ OP b) := by
  haveI : NeZero (a * b) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  constructor
  · rintro ⟨χ, hp, he⟩
    have e := decomp h χ
    obtain ⟨p1, p2⟩ := (isPrimitive_iff h e).1 hp
    rw [e, prod_neg_one] at he
    rcases Erdos634.LemmaSG.val_neg_one (Erdos634.DirichletCRT.comp₁ h χ) with h1 | h1 <;>
      rcases Erdos634.LemmaSG.val_neg_one (Erdos634.DirichletCRT.comp₂ h χ) with h2 | h2 <;>
      rw [h1, h2] at he <;> norm_num at he
    · exact Or.inl ⟨⟨_, p1, h1⟩, ⟨_, p2, h2⟩⟩
    · exact Or.inr ⟨⟨_, p1, h1⟩, ⟨_, p2, h2⟩⟩
  · rintro (⟨⟨ψ, hψ, h1⟩, ⟨η, hη, h2⟩⟩ | ⟨⟨ψ, hψ, h1⟩, ⟨η, hη, h2⟩⟩)
    · exact ⟨_, (isPrimitive_iff h rfl).2 ⟨hψ, hη⟩, by rw [prod_neg_one, h1, h2, one_mul]⟩
    · exact ⟨_, (isPrimitive_iff h rfl).2 ⟨hψ, hη⟩, by rw [prod_neg_one, h1, h2]; norm_num⟩

theorem OP_mul {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b) :
    OP (a * b) ↔ (EP a ∧ OP b) ∨ (OP a ∧ EP b) := by
  haveI : NeZero (a * b) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  constructor
  · rintro ⟨χ, hp, ho⟩
    have e := decomp h χ
    obtain ⟨p1, p2⟩ := (isPrimitive_iff h e).1 hp
    rw [e, prod_neg_one] at ho
    rcases Erdos634.LemmaSG.val_neg_one (Erdos634.DirichletCRT.comp₁ h χ) with h1 | h1 <;>
      rcases Erdos634.LemmaSG.val_neg_one (Erdos634.DirichletCRT.comp₂ h χ) with h2 | h2 <;>
      rw [h1, h2] at ho <;> norm_num at ho
    · exact Or.inl ⟨⟨_, p1, h1⟩, ⟨_, p2, h2⟩⟩
    · exact Or.inr ⟨⟨_, p1, h1⟩, ⟨_, p2, h2⟩⟩
  · rintro (⟨⟨ψ, hψ, h1⟩, ⟨η, hη, h2⟩⟩ | ⟨⟨ψ, hψ, h1⟩, ⟨η, hη, h2⟩⟩)
    · exact ⟨_, (isPrimitive_iff h rfl).2 ⟨hψ, hη⟩, by rw [prod_neg_one, h1, h2, one_mul]⟩
    · exact ⟨_, (isPrimitive_iff h rfl).2 ⟨hψ, hη⟩, by rw [prod_neg_one, h1, h2, mul_one]⟩

theorem ne_twelve_of_pp {p n : ℕ} (hp : p.Prime) : p ^ n ≠ 12 := by
  intro h
  have h3 : 3 ∣ p := Nat.prime_three.dvd_of_dvd_pow (show 3 ∣ p ^ n by rw [h]; norm_num)
  have hp3 := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h3
  subst hp3
  have : 2 ∣ 3 := Nat.prime_two.dvd_of_dvd_pow (show 2 ∣ 3 ^ n by rw [h]; norm_num)
  norm_num at this

def Stmt (d : ℕ) : Prop :=
  d ≠ 0 → (HMod.hMod (d) (4)) ≠ 2 → (EP d ↔ d ≠ 3 ∧ d ≠ 4) ∧ (OP d ↔ d ≠ 1 ∧ d ≠ 12)

theorem mod4_left {a b : ℕ} (h : a.Coprime b) (hab : (HMod.hMod ((a * b)) (4)) ≠ 2) : (HMod.hMod (a) (4)) ≠ 2 :=
  Erdos634.LemmaSGprime.mod4_left h hab

theorem stmt_all (d : ℕ) : Stmt d := by
  induction d using Nat.recOnPosPrimePosCoprime with
  | zero => intro h; exact absurd rfl h
  | one =>
    intro _ _
    have h1 : ∀ χ : DirichletCharacter ℂ 1, χ (-1) = 1 := by
      intro χ; rw [show (-1 : ZMod 1) = 1 from Subsingleton.elim _ _, map_one]
    refine ⟨⟨fun _ => by norm_num, fun _ => ⟨1, isPrimitive_one_level_one, h1 1⟩⟩, ?_⟩
    constructor
    · rintro ⟨χ, -, h⟩; rw [h1 χ] at h; norm_num at h
    · rintro ⟨h, -⟩; exact absurd rfl h
  | prime_pow p n hp hn =>
    intro _ h4
    haveI : Fact p.Prime := ⟨hp⟩
    have h2 : p ^ n ≠ 2 := fun e => h4 (by rw [e])
    obtain ⟨hE, hO⟩ := pp_parity (q := p) (v := n) hn h2
    refine ⟨hE, ⟨fun _ => ⟨?_, ne_twelve_of_pp hp⟩, fun _ => hO⟩⟩
    exact (Nat.one_lt_pow hn.ne' hp.one_lt).ne'
  | coprime a b ha hb h IHa IHb =>
    intro _ h4
    haveI : NeZero a := ⟨by omega⟩
    haveI : NeZero b := ⟨by omega⟩
    obtain ⟨Ea, Oa⟩ := IHa (by omega) (mod4_left h h4)
    obtain ⟨Eb, Ob⟩ := IHb (by omega) (mod4_left h.symm (by rwa [mul_comm]))
    rw [EP_mul h, OP_mul h, Ea, Oa, Eb, Ob]
    have hcop : Nat.gcd a b = 1 := h
    have h6 : 6 ≤ a * b := by
      rcases Nat.lt_or_ge a 3 with h' | h'
      · obtain rfl : a = 2 := by omega
        rcases Nat.lt_or_ge b 3 with h'' | h''
        · obtain rfl : b = 2 := by omega
          norm_num at hcop
        · omega
      · nlinarith
    have k12 : a * b = 12 → (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) := by
      intro h12
      have ha12 : a ≤ 12 := Nat.le_of_dvd (by norm_num) ⟨b, h12.symm⟩
      have hb12 : b ≤ 12 := Nat.le_of_dvd (by norm_num) ⟨a, by rw [mul_comm]; exact h12.symm⟩
      interval_cases a <;> interval_cases b <;> first | omega | (norm_num at hcop)
    constructor
    · have hne : a * b ≠ 3 ∧ a * b ≠ 4 := by omega
      refine ⟨fun _ => hne, fun _ => ?_⟩
      by_cases ha : a = 3 ∨ a = 4
      · right; refine ⟨⟨by omega, by omega⟩, ⟨by omega, ?_⟩⟩
        rintro rfl; rcases ha with rfl | rfl <;> norm_num at hcop
      · by_cases hb' : b = 3 ∨ b = 4
        · right; refine ⟨⟨by omega, ?_⟩, ⟨by omega, by omega⟩⟩
          rintro rfl; rcases hb' with rfl | rfl <;> norm_num at hcop
        · left; omega
    · by_cases h12 : a * b = 12
      · rcases k12 h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      · refine ⟨fun _ => ⟨by omega, h12⟩, fun _ => ?_⟩
        by_cases ha : a = 3 ∨ a = 4
        · right; refine ⟨⟨by omega, by omega⟩, ?_⟩
          by_contra hb'
          have hb34 : b = 3 ∨ b = 4 := by omega
          apply h12
          rcases ha with rfl | rfl <;> rcases hb34 with rfl | rfl <;>
            first | (exfalso; norm_num at hcop; done) | norm_num
        · by_cases hb12 : b = 12
          · right; subst hb12; refine ⟨⟨by omega, ?_⟩, by omega⟩
            rintro rfl; norm_num at hcop
          · left; omega

theorem exists_even_primitive_iff {d : ℕ} (hd0 : d ≠ 0) (hd : (HMod.hMod (d) (4)) ≠ 2) :
    (∃ χ : DirichletCharacter ℂ d, χ.IsPrimitive ∧ χ.Even) ↔ d ≠ 3 ∧ d ≠ 4 :=
  (stmt_all d hd0 hd).1

theorem exists_odd_primitive_iff {d : ℕ} (hd0 : d ≠ 0) (hd : (HMod.hMod (d) (4)) ≠ 2) :
    (∃ χ : DirichletCharacter ℂ d, χ.IsPrimitive ∧ χ.Odd) ↔ d ≠ 1 ∧ d ≠ 12 :=
  (stmt_all d hd0 hd).2

theorem witness_even5 : ∃ χ : DirichletCharacter ℂ 5, χ.IsPrimitive ∧ χ.Even :=
  (exists_even_primitive_iff (by norm_num) (by norm_num)).2 (by norm_num)
theorem control_even3 : ¬ ∃ χ : DirichletCharacter ℂ 3, χ.IsPrimitive ∧ χ.Even := by
  rw [exists_even_primitive_iff (by norm_num) (by norm_num)]; norm_num
theorem control_even4 : ¬ ∃ χ : DirichletCharacter ℂ 4, χ.IsPrimitive ∧ χ.Even := by
  rw [exists_even_primitive_iff (by norm_num) (by norm_num)]; norm_num
theorem control_odd12 : ¬ ∃ χ : DirichletCharacter ℂ 12, χ.IsPrimitive ∧ χ.Odd := by
  rw [exists_odd_primitive_iff (by norm_num) (by norm_num)]; norm_num

end Erdos634.LemmaSParity
end PackMod_17_03

section PackMod_17_04
open scoped Classical

namespace Erdos634.Geometry.Row3

open Real Erdos634.Geometry

theorem isGridA_add_shift {α θ₀ : ℝ} {θ : Real.Angle} (h : IsGridA α θ₀ θ) (p q : ℤ) :
    IsGridA α θ₀ (θ + ((p : ℝ) * α + (q : ℝ) * (Real.pi / 2) : ℝ)) := by
  obtain ⟨k, j, hk⟩ := h
  refine ⟨k + p, j + q, ?_⟩
  rw [hk, ← Real.Angle.coe_add]
  congr 1
  push_cast
  ring

theorem gridK_add_shift {α θ₀ : ℝ} (hα : Irrational (α / Real.pi)) {θ : Real.Angle}
    (h : IsGridA α θ₀ θ) (p q : ℤ) :
    gridK α θ₀ (θ + ((p : ℝ) * α + (q : ℝ) * (Real.pi / 2) : ℝ)) = gridK α θ₀ θ + p := by
  obtain ⟨k, j, hk⟩ := h
  have hspec : θ + ((p : ℝ) * α + (q : ℝ) * (Real.pi / 2) : ℝ)
      = ((θ₀ + ((k + p : ℤ) : ℝ) * α + ((j + q : ℤ) : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle) := by
    rw [hk, ← Real.Angle.coe_add]; congr 1; push_cast; ring
  rw [gridK_eq_of_spec hα hspec, gridK_eq_of_spec hα hk]

theorem gridJ_add_shift {α θ₀ : ℝ} (hα : Irrational (α / Real.pi)) {θ : Real.Angle}
    (h : IsGridA α θ₀ θ) (p q : ℤ) :
    (4 : ℤ) ∣ (gridJ α θ₀ (θ + ((p : ℝ) * α + (q : ℝ) * (Real.pi / 2) : ℝ)) - (gridJ α θ₀ θ + q)) := by
  obtain ⟨k, j, hk⟩ := h
  have hspec : θ + ((p : ℝ) * α + (q : ℝ) * (Real.pi / 2) : ℝ)
      = ((θ₀ + ((k + p : ℤ) : ℝ) * α + ((j + q : ℤ) : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle) := by
    rw [hk, ← Real.Angle.coe_add]; congr 1; push_cast; ring
  have hd1 : (4 : ℤ) ∣ (gridJ α θ₀ (θ + ((p : ℝ) * α + (q : ℝ) * (Real.pi / 2) : ℝ)) - (j + q)) :=
    gridJ_eq_of_spec hα hspec
  have hd2 : (4 : ℤ) ∣ (gridJ α θ₀ θ - j) := gridJ_eq_of_spec hα hk
  have hring : gridJ α θ₀ (θ + ((p : ℝ) * α + (q : ℝ) * (Real.pi / 2) : ℝ)) - (gridJ α θ₀ θ + q)
      = (gridJ α θ₀ (θ + ((p : ℝ) * α + (q : ℝ) * (Real.pi / 2) : ℝ)) - (j + q))
        - (gridJ α θ₀ θ - j) := by ring
  rw [hring]
  exact dvd_sub hd1 hd2

theorem gaussWeightA_shift {α θ₀ : ℝ} (hα : Irrational (α / Real.pi)) {θ : Real.Angle}
    (h : IsGridA α θ₀ θ) (p q X : ℤ) :
    gaussWeightA α θ₀ X (θ + ((p : ℝ) * α + (q : ℝ) * (Real.pi / 2) : ℝ))
      = (Complex.I : ℂ) ^ q * gaussWeightA α θ₀ (X - p) θ := by
  have hgrid2 := isGridA_add_shift h p q
  have hk2 := gridK_add_shift hα h p q
  have hj2 := gridJ_add_shift hα h p q
  unfold gaussWeightA
  rw [dif_pos hgrid2, dif_pos h, hk2]
  by_cases hX : gridK α θ₀ θ + p = X
  · rw [if_pos hX]
    have hXp : gridK α θ₀ θ = X - p := by omega
    rw [if_pos hXp, Complex.I_zpow_eq_of_mod4 hj2, zpow_add₀ Complex.I_ne_zero]
    ring
  · have hXp : ¬ gridK α θ₀ θ = X - p := by omega
    rw [if_neg hX, if_neg hXp, mul_zero]

section TileValue

variable {α θ₀ : ℝ} (hα : Irrational (α / Real.pi)) (T : Tri)

theorem Tri.flux_gauss_direct (hα : Irrational (α / Real.pi)) (hT : 0 < T.det)
    (hβ : T.angleAt 1 = Real.pi / 2 - α) (hγ : T.angleAt 2 = Real.pi / 2)
    (hgrid : IsGridA α θ₀ (T.leftUnit 0).angle) (X : ℤ) :
    T.flux (gaussWeight α θ₀ X)
      = (Complex.I : ℂ) ^ (gridJ α θ₀ (T.leftUnit 0).angle) *
        ((if gridK α θ₀ (T.leftUnit 0).angle = X then (T.oppLen 2 : ℂ) else 0)
          - (if gridK α θ₀ (T.leftUnit 0).angle + 1 = X then
              ((T.oppLen 1 : ℂ) - (T.oppLen 0 : ℂ) * Complex.I) else 0)) := by
  set k := gridK α θ₀ (T.leftUnit 0).angle with hk_def
  set j := gridJ α θ₀ (T.leftUnit 0).angle with hj_def
  
  
  have hturn1 : (T.leftUnit 1).angle
      = ((T.leftUnit 0).angle + (((1 : ℝ) * α + (1 : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle)) := by
    have h := T.leftUnit_turn_of_pos hT 0
    simp only [show (0 : Fin 3) + 1 = 1 from rfl] at h
    have hcoe : ((Real.pi - T.angleAt 1 : ℝ) : Real.Angle)
        = (((1 : ℝ) * α + (1 : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle) := by
      rw [hβ]; congr 1; ring
    rw [h, hcoe]
  have hturn2 : (T.leftUnit 2).angle
      = ((T.leftUnit 0).angle + (((1 : ℝ) * α + (2 : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle)) := by
    have h := T.leftUnit_turn_of_pos hT 1
    simp only [show (1 : Fin 3) + 1 = 2 from rfl] at h
    have hcoe : ((Real.pi - T.angleAt 2 : ℝ) : Real.Angle) = ((Real.pi / 2 : ℝ) : Real.Angle) := by
      rw [hγ]; congr 1; ring
    rw [h, hcoe, hturn1, add_assoc]
    have hcoe2 : (((1 : ℝ) * α + (1 : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle)
        + ((Real.pi / 2 : ℝ) : Real.Angle)
        = (((1 : ℝ) * α + (2 : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle) := by
      rw [← Real.Angle.coe_add]; congr 1; ring
    rw [hcoe2]
  have hgw0 : gaussWeight α θ₀ X (T.leftUnit 0)
      = if k = X then (Complex.I : ℂ) ^ j else 0 := by
    unfold gaussWeight
    unfold gaussWeightA
    rw [dif_pos hgrid]
  have hgw1 : gaussWeight α θ₀ X (T.leftUnit 1)
      = if k + 1 = X then (Complex.I : ℂ) ^ (j + 1) else 0 := by
    unfold gaussWeight
    have hshift := gaussWeightA_shift hα hgrid 1 1 X
    push_cast at hshift
    rw [hturn1, hshift]
    unfold gaussWeightA
    rw [dif_pos hgrid]
    by_cases hX : k = X - 1
    · rw [if_pos hX, if_pos (by omega : k + 1 = X), zpow_add₀ Complex.I_ne_zero]; ring
    · rw [if_neg hX, if_neg (by omega : ¬ k + 1 = X), mul_zero]
  have hgw2 : gaussWeight α θ₀ X (T.leftUnit 2)
      = if k + 1 = X then -(Complex.I : ℂ) ^ j else 0 := by
    unfold gaussWeight
    have hshift := gaussWeightA_shift hα hgrid 1 2 X
    push_cast at hshift
    rw [hturn2, hshift]
    unfold gaussWeightA
    rw [dif_pos hgrid]
    by_cases hX : k = X - 1
    · rw [if_pos hX, if_pos (by omega : k + 1 = X)]
      have : (Complex.I : ℂ) ^ (2 : ℤ) = -1 := by
        rw [show (2:ℤ) = ((2:ℕ):ℤ) by norm_num, zpow_natCast]; simp [Complex.I_sq]
      rw [this]; ring
    · rw [if_neg hX, if_neg (by omega : ¬ k + 1 = X), mul_zero]
  
  have hflux : T.flux (gaussWeight α θ₀ X)
      = (T.oppLen 2 : ℝ) • gaussWeight α θ₀ X (T.leftUnit 0)
        + (T.oppLen 0 : ℝ) • gaussWeight α θ₀ X (T.leftUnit 1)
        + (T.oppLen 1 : ℝ) • gaussWeight α θ₀ X (T.leftUnit 2) := by
    unfold Tri.flux Tri.oppLen
    rw [Fin.sum_univ_three]
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  rw [hflux, hgw0, hgw1, hgw2, Complex.real_smul, Complex.real_smul, Complex.real_smul]
  by_cases h1 : k = X
  · have h2 : ¬ k + 1 = X := by omega
    simp only [if_pos h1, if_neg h2]
    ring
  · by_cases h2 : k + 1 = X
    · simp only [if_neg h1, if_pos h2]
      rw [zpow_add₀ Complex.I_ne_zero]
      simp only [zpow_one]
      ring
    · simp only [if_neg h1, if_neg h2]
      ring

theorem Tri.flux_gauss_reflected (hα : Irrational (α / Real.pi)) (hT : T.det < 0)
    (hβ : T.angleAt 1 = Real.pi / 2 - α) (hγ : T.angleAt 2 = Real.pi / 2)
    (hgrid : IsGridA α θ₀ (T.leftUnit 0).angle) (X : ℤ) :
    T.flux (gaussWeight α θ₀ X)
      = (Complex.I : ℂ) ^ (gridJ α θ₀ (T.leftUnit 0).angle) *
        ((if gridK α θ₀ (T.leftUnit 0).angle = X then (T.oppLen 2 : ℂ) else 0)
          - (if gridK α θ₀ (T.leftUnit 0).angle - 1 = X then
              ((T.oppLen 1 : ℂ) + (T.oppLen 0 : ℂ) * Complex.I) else 0)) := by
  set k := gridK α θ₀ (T.leftUnit 0).angle with hk_def
  set j := gridJ α θ₀ (T.leftUnit 0).angle with hj_def
  have hturn1 : (T.leftUnit 1).angle
      = ((T.leftUnit 0).angle + (((-1 : ℝ) * α + (-1 : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle)) := by
    have h := T.leftUnit_turn_of_neg hT 0
    simp only [show (0 : Fin 3) + 1 = 1 from rfl] at h
    rw [hβ] at h
    
    have hsub : (T.leftUnit 1).angle
        = (T.leftUnit 0).angle - ((Real.pi - (Real.pi / 2 - α) : ℝ) : Real.Angle) := by
      rw [h]; abel
    have hcoe : -((Real.pi - (Real.pi / 2 - α) : ℝ) : Real.Angle)
        = (((-1 : ℝ) * α + (-1 : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle) := by
      rw [← Real.Angle.coe_neg]; congr 1; ring
    rw [hsub, sub_eq_add_neg, hcoe]
  have hturn2 : (T.leftUnit 2).angle
      = ((T.leftUnit 0).angle + (((-1 : ℝ) * α + (-2 : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle)) := by
    have h := T.leftUnit_turn_of_neg hT 1
    simp only [show (1 : Fin 3) + 1 = 2 from rfl] at h
    rw [hγ] at h
    
    have hsub : (T.leftUnit 2).angle
        = (T.leftUnit 1).angle - ((Real.pi - Real.pi / 2 : ℝ) : Real.Angle) := by
      rw [h]; abel
    have hcoe : -((Real.pi - Real.pi / 2 : ℝ) : Real.Angle) = ((-(Real.pi / 2) : ℝ) : Real.Angle) := by
      rw [← Real.Angle.coe_neg]; congr 1; ring
    rw [hsub, sub_eq_add_neg, hcoe, hturn1, add_assoc]
    have hcoe2 : (((-1 : ℝ) * α + (-1 : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle)
        + ((-(Real.pi / 2) : ℝ) : Real.Angle)
        = (((-1 : ℝ) * α + (-2 : ℝ) * (Real.pi / 2) : ℝ) : Real.Angle) := by
      rw [← Real.Angle.coe_add]; congr 1; ring
    rw [hcoe2]
  have hgw0 : gaussWeight α θ₀ X (T.leftUnit 0)
      = if k = X then (Complex.I : ℂ) ^ j else 0 := by
    unfold gaussWeight gaussWeightA
    rw [dif_pos hgrid]
  have hgw1 : gaussWeight α θ₀ X (T.leftUnit 1)
      = if k = X + 1 then -(Complex.I : ℂ) ^ (j + 1) else 0 := by
    unfold gaussWeight
    have hshift := gaussWeightA_shift hα hgrid (-1) (-1) X
    push_cast at hshift
    rw [hturn1, hshift]
    unfold gaussWeightA
    rw [dif_pos hgrid]
    by_cases hX : k = X - (-1)
    · rw [if_pos hX, if_pos (by omega : k = X + 1)]
      have hI1 : (Complex.I : ℂ) ^ (-1 : ℤ) = -Complex.I := by
        rw [zpow_neg, zpow_one, Complex.inv_I]
      rw [hI1, zpow_add₀ Complex.I_ne_zero]; simp only [zpow_one]; ring
    · rw [if_neg hX, if_neg (by omega : ¬ k = X + 1), mul_zero]
  have hgw2 : gaussWeight α θ₀ X (T.leftUnit 2)
      = if k = X + 1 then -(Complex.I : ℂ) ^ j else 0 := by
    unfold gaussWeight
    have hshift := gaussWeightA_shift hα hgrid (-1) (-2) X
    push_cast at hshift
    rw [hturn2, hshift]
    unfold gaussWeightA
    rw [dif_pos hgrid]
    by_cases hX : k = X - (-1)
    · rw [if_pos hX, if_pos (by omega : k = X + 1)]
      have hI2 : (Complex.I : ℂ) ^ (-2 : ℤ) = -1 := by
        rw [show (-2:ℤ) = -(2:ℤ) by ring, zpow_neg,
          show (2:ℤ) = ((2:ℕ):ℤ) by norm_num, zpow_natCast, Complex.I_sq]
        norm_num
      rw [hI2]; ring
    · rw [if_neg hX, if_neg (by omega : ¬ k = X + 1), mul_zero]
  have hflux : T.flux (gaussWeight α θ₀ X)
      = (T.oppLen 2 : ℝ) • gaussWeight α θ₀ X (T.leftUnit 0)
        + (T.oppLen 0 : ℝ) • gaussWeight α θ₀ X (T.leftUnit 1)
        + (T.oppLen 1 : ℝ) • gaussWeight α θ₀ X (T.leftUnit 2) := by
    unfold Tri.flux Tri.oppLen
    rw [Fin.sum_univ_three]
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  rw [hflux, hgw0, hgw1, hgw2, Complex.real_smul, Complex.real_smul, Complex.real_smul]
  by_cases h1 : k = X
  · have h2 : ¬ k = X + 1 := by omega
    have h3 : ¬ k - 1 = X := by omega
    simp only [if_pos h1, if_neg h2, if_neg h3]
    ring
  · by_cases h2 : k = X + 1
    · have h3 : k - 1 = X := by omega
      simp only [if_neg h1, if_pos h2, if_pos h3]
      rw [zpow_add₀ Complex.I_ne_zero]
      simp only [zpow_one]
      ring
    · have h3 : ¬ k - 1 = X := by omega
      simp only [if_neg h1, if_neg h2, if_neg h3]
      ring

end TileValue

end Erdos634.Geometry.Row3
end PackMod_17_04

section PackMod_17_05
open scoped Classical
open Complex

namespace Erdos634.Geometry.Row3.Step6

def IsGI (z : ℂ) : Prop := ∃ a b : ℤ, z = (a : ℂ) + (b : ℂ) * I

theorem isGI_zero : IsGI 0 := ⟨0, 0, by simp⟩

theorem isGI_add {z w : ℂ} (hz : IsGI z) (hw : IsGI w) : IsGI (z + w) := by
  obtain ⟨a, b, rfl⟩ := hz; obtain ⟨c, d, rfl⟩ := hw
  exact ⟨a + c, b + d, by push_cast; ring⟩

theorem isGI_neg {z : ℂ} (hz : IsGI z) : IsGI (-z) := by
  obtain ⟨a, b, rfl⟩ := hz
  exact ⟨-a, -b, by push_cast; ring⟩

theorem isGI_sub {z w : ℂ} (hz : IsGI z) (hw : IsGI w) : IsGI (z - w) := by
  rw [sub_eq_add_neg]; exact isGI_add hz (isGI_neg hw)

theorem isGI_mul {z w : ℂ} (hz : IsGI z) (hw : IsGI w) : IsGI (z * w) := by
  obtain ⟨a, b, rfl⟩ := hz; obtain ⟨c, d, rfl⟩ := hw
  refine ⟨a * c - b * d, a * d + b * c, ?_⟩
  push_cast
  linear_combination ((b : ℂ) * (d : ℂ)) * I_mul_I

theorem isGI_I_zpow (n : ℤ) : IsGI (I ^ n) := by
  have h4 : (4 : ℤ) ∣ (n - (HMod.hMod (n) (4))) := ⟨n / 4, by omega⟩
  rw [Erdos634.Geometry.Row3.Complex.I_zpow_eq_of_mod4 h4]
  have hr : (HMod.hMod (n) (4)) = 0 ∨ (HMod.hMod (n) (4)) = 1 ∨ (HMod.hMod (n) (4)) = 2 ∨ (HMod.hMod (n) (4)) = 3 := by omega
  rcases hr with h | h | h | h <;> rw [h]
  · exact ⟨1, 0, by simp⟩
  · exact ⟨0, 1, by simp⟩
  · refine ⟨-1, 0, ?_⟩
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, I_sq]; simp
  · refine ⟨0, -1, ?_⟩
    rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, zpow_natCast, pow_succ, I_sq]; simp

theorem isGI_ite (p : Prop) [Decidable p] {z : ℂ} (hz : IsGI z) : IsGI (if p then z else 0) := by
  split
  · exact hz
  · exact isGI_zero

theorem isGI_sum {N : ℕ} (f : Fin N → ℂ) (hf : ∀ i, IsGI (f i)) : IsGI (∑ i, f i) :=
  Finset.sum_induction f IsGI (fun _ _ ha hb => isGI_add ha hb) isGI_zero (fun i _ => hf i)

noncomputable def vv (α : ℝ) : ℂ := (Real.cos α : ℂ) + (Real.sin α : ℂ) * I

noncomputable def uu (α : ℝ) : ℂ := (Real.cos α : ℂ) - (Real.sin α : ℂ) * I

theorem vv_mul_uu (α : ℝ) : vv α * uu α = 1 := by
  unfold vv uu
  have h := Real.sin_sq_add_cos_sq α
  have h' : ((Real.sin α : ℂ)) ^ 2 + ((Real.cos α : ℂ)) ^ 2 = 1 := by exact_mod_cast h
  linear_combination h' - ((Real.sin α : ℂ) ^ 2) * I_mul_I

theorem vv_ne_zero (α : ℝ) : vv α ≠ 0 := by
  intro h; have := vv_mul_uu α; rw [h, zero_mul] at this; exact zero_ne_one this

noncomputable def tileVal (α : ℝ) (g r : Prop) (k j X : ℤ) : ℂ :=
  if g then
    (if r then I ^ j * ((if k = X then 1 else 0) - (if k - 1 = X then vv α else 0))
     else I ^ j * ((if k = X then 1 else 0) - (if k + 1 = X then uu α else 0)))
  else 0

noncomputable def bdryVal (α lam : ℝ) (X : ℤ) : ℂ :=
  (if (0 : ℤ) = X then (2 * lam * Real.cos α : ℂ) else 0)
    - (if (-1 : ℤ) = X then (lam : ℂ) else 0) - (if (1 : ℤ) = X then (lam : ℂ) else 0)

variable {N : ℕ}

noncomputable def PP (g r : Fin N → Prop) (k j : Fin N → ℤ) (X : ℤ) : ℂ :=
  ∑ i, if g i ∧ r i ∧ k i = X then I ^ j i else 0

noncomputable def QQ (g r : Fin N → Prop) (k j : Fin N → ℤ) (X : ℤ) : ℂ :=
  ∑ i, if g i ∧ ¬ r i ∧ k i = X then I ^ j i else 0

theorem tileVal_split (α : ℝ) (g r : Prop) (k j X : ℤ) :
    tileVal α g r k j X
      = (if g ∧ r ∧ k = X then I ^ j else 0) + (if g ∧ ¬ r ∧ k = X then I ^ j else 0)
        - vv α * (if g ∧ r ∧ k = X + 1 then I ^ j else 0)
        - uu α * (if g ∧ ¬ r ∧ k = X - 1 then I ^ j else 0) := by
  unfold tileVal
  by_cases hg : g
  · by_cases hr : r
    · simp only [hg, hr, true_and, not_true_eq_false, false_and, if_true, if_false]
      by_cases h1 : k = X
      · have h2 : ¬ k - 1 = X := by omega
        have h3 : ¬ k = X + 1 := by omega
        simp only [if_pos h1, if_neg h2, if_neg h3]; ring
      · by_cases h2 : k - 1 = X
        · have h3 : k = X + 1 := by omega
          simp only [if_neg h1, if_pos h2, if_pos h3]; ring
        · have h3 : ¬ k = X + 1 := by omega
          simp only [if_neg h1, if_neg h2, if_neg h3]; ring
    · simp only [hg, hr, true_and, not_false_eq_true, false_and, if_true, if_false]
      by_cases h1 : k = X
      · have h2 : ¬ k + 1 = X := by omega
        have h3 : ¬ k = X - 1 := by omega
        simp only [if_pos h1, if_neg h2, if_neg h3]; ring
      · by_cases h2 : k + 1 = X
        · have h3 : k = X - 1 := by omega
          simp only [if_neg h1, if_pos h2, if_pos h3]; ring
        · have h3 : ¬ k = X - 1 := by omega
          simp only [if_neg h1, if_neg h2, if_neg h3]; ring
  · simp only [hg, false_and, if_false]; ring

theorem sum_tileVal (α : ℝ) (g r : Fin N → Prop) (k j : Fin N → ℤ) (X : ℤ) :
    ∑ i, tileVal α (g i) (r i) (k i) (j i) X
      = PP g r k j X + QQ g r k j X - vv α * PP g r k j (X + 1) - uu α * QQ g r k j (X - 1) := by
  simp only [tileVal_split, PP, QQ, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.mul_sum]

noncomputable def RR (α : ℝ) (g r : Fin N → Prop) (k j : Fin N → ℤ) (X : ℤ) : ℂ :=
  PP g r k j X - uu α * QQ g r k j (X - 1)

theorem RR_rec (α lam : ℝ) (g r : Fin N → Prop) (k j : Fin N → ℤ)
    (hsum : ∀ X, ∑ i, tileVal α (g i) (r i) (k i) (j i) X = bdryVal α lam X) (X : ℤ) :
    RR α g r k j X - vv α * RR α g r k j (X + 1) = bdryVal α lam X := by
  rw [← hsum X, sum_tileVal]
  unfold RR
  rw [show X + 1 - 1 = X by ring]
  linear_combination (QQ g r k j X) * vv_mul_uu α

theorem PP_eq_zero (g r : Fin N → Prop) (k j : Fin N → ℤ) (X : ℤ) (h : ∀ i, k i ≠ X) :
    PP g r k j X = 0 :=
  Finset.sum_eq_zero (fun i _ => by rw [if_neg (fun hc => h i hc.2.2)])

theorem QQ_eq_zero (g r : Fin N → Prop) (k j : Fin N → ℤ) (X : ℤ) (h : ∀ i, k i ≠ X) :
    QQ g r k j X = 0 :=
  Finset.sum_eq_zero (fun i _ => by rw [if_neg (fun hc => h i hc.2.2)])

theorem bdryVal_low (α lam : ℝ) (X : ℤ) (hX : X ≤ -2) : bdryVal α lam X = 0 := by
  unfold bdryVal
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; ring

theorem RR_neg_one (α lam : ℝ) (g r : Fin N → Prop) (k j : Fin N → ℤ)
    (hsum : ∀ X, ∑ i, tileVal α (g i) (r i) (k i) (j i) X = bdryVal α lam X) :
    RR α g r k j (-1) = 0 := by
  set M : ℤ := ∑ i, |k i| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hkM : ∀ i, -M ≤ k i := by
    intro i
    have h1 : |k i| ≤ M := Finset.single_le_sum (f := fun i => |k i|)
      (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := neg_abs_le (k i)
    linarith
  have hlow : ∀ X, X < -M → RR α g r k j X = 0 := by
    intro X hX
    unfold RR
    rw [PP_eq_zero g r k j X (fun i h => by have := hkM i; omega),
      QQ_eq_zero g r k j (X - 1) (fun i h => by have := hkM i; omega)]
    ring
  have key : ∀ n : ℕ, (n : ℤ) ≤ M + 1 → RR α g r k j (-M - 2 + n) = 0 := by
    intro n
    induction n with
    | zero => intro _; exact hlow _ (by push_cast; omega)
    | succ n ih =>
      intro hn
      have hprev := ih (by push_cast at hn ⊢; omega)
      have hrec := RR_rec α lam g r k j hsum (-M - 2 + n)
      rw [hprev, bdryVal_low α lam _ (by push_cast at hn; omega), zero_sub, neg_eq_zero] at hrec
      have := (mul_eq_zero.mp hrec).resolve_left (vv_ne_zero α)
      rw [show -M - 2 + ((n + 1 : ℕ) : ℤ) = -M - 2 + n + 1 by push_cast; ring]
      exact this
  have h := key (M + 1).toNat (by omega)
  rwa [show -M - 2 + ((M + 1).toNat : ℤ) = -1 by omega] at h

theorem RR_zero (α lam : ℝ) (g r : Fin N → Prop) (k j : Fin N → ℤ)
    (hsum : ∀ X, ∑ i, tileVal α (g i) (r i) (k i) (j i) X = bdryVal α lam X) :
    RR α g r k j 0 = uu α * lam := by
  have h := RR_rec α lam g r k j hsum (-1)
  rw [RR_neg_one α lam g r k j hsum, show (-1 : ℤ) + 1 = 0 by norm_num] at h
  have hb : bdryVal α lam (-1) = -(lam : ℂ) := by
    unfold bdryVal; rw [if_neg (by omega), if_pos rfl, if_neg (by omega)]; ring
  rw [hb] at h
  linear_combination (-(uu α)) * h - (RR α g r k j 0) * vv_mul_uu α

theorem RR_one (α lam : ℝ) (g r : Fin N → Prop) (k j : Fin N → ℤ)
    (hsum : ∀ X, ∑ i, tileVal α (g i) (r i) (k i) (j i) X = bdryVal α lam X) :
    RR α g r k j 1 = -(lam : ℂ) := by
  have h := RR_rec α lam g r k j hsum 0
  rw [RR_zero α lam g r k j hsum, show (0 : ℤ) + 1 = 1 by norm_num] at h
  have hb : bdryVal α lam 0 = (2 * lam * Real.cos α : ℂ) := by
    unfold bdryVal; rw [if_pos rfl, if_neg (by omega), if_neg (by omega)]; ring
  rw [hb] at h
  have hvu := vv_mul_uu α
  
  have hu : uu α * uu α - 2 * (Real.cos α : ℂ) * uu α = -1 := by
    unfold uu
    have h' : ((Real.sin α : ℂ)) ^ 2 + ((Real.cos α : ℂ)) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq α
    linear_combination (-1 : ℂ) * h' + ((Real.sin α : ℂ) ^ 2) * I_mul_I
  
  linear_combination (-(uu α)) * h - (RR α g r k j 1) * hvu + (lam : ℂ) * hu

theorem step6_quadratic (α lam : ℝ) (g r : Fin N → Prop) (k j : Fin N → ℤ)
    (hsum : ∀ X, ∑ i, tileVal α (g i) (r i) (k i) (j i) X = bdryVal α lam X) :
    ∃ a b c d : ℤ, (lam : ℂ) ^ 2 + ((a : ℂ) + (b : ℂ) * I) * (lam : ℂ)
      + ((c : ℂ) + (d : ℂ) * I) = 0 := by
  have e1 := RR_one α lam g r k j hsum
  have e0 := RR_zero α lam g r k j hsum
  unfold RR at e1 e0
  rw [show (1 : ℤ) - 1 = 0 by norm_num] at e1
  rw [show (0 : ℤ) - 1 = -1 by norm_num] at e0
  set P1 := PP g r k j 1
  set P0 := PP g r k j 0
  set Q0 := QQ g r k j 0
  set Qm := QQ g r k j (-1)
  have hGI : ∀ X, IsGI (PP g r k j X) ∧ IsGI (QQ g r k j X) := fun X =>
    ⟨isGI_sum _ (fun i => isGI_ite _ (isGI_I_zpow _)),
     isGI_sum _ (fun i => isGI_ite _ (isGI_I_zpow _))⟩
  obtain ⟨a, b, hab⟩ : IsGI (P1 + Qm) := isGI_add (hGI 1).1 (hGI (-1)).2
  obtain ⟨c, d, hcd⟩ : IsGI (P1 * Qm - P0 * Q0) :=
    isGI_sub (isGI_mul (hGI 1).1 (hGI (-1)).2) (isGI_mul (hGI 0).1 (hGI 0).2)
  refine ⟨a, b, c, d, ?_⟩
  rw [← hab, ← hcd]
  linear_combination ((lam : ℂ) + Qm) * e1 - Q0 * e0

theorem step6_even (N' : ℕ) (α lam : ℝ) (g r : Fin N → Prop) (k j : Fin N → ℤ)
    (hN : (N' : ℝ) = 2 * lam ^ 2)
    (hsum : ∀ X, ∑ i, tileVal α (g i) (r i) (k i) (j i) X = bdryVal α lam X) : Even N' := by
  obtain ⟨a, b, c, d, h⟩ := step6_quadratic α lam g r k j hsum
  exact Row3.step7_even N' a b c d lam hN h

end Erdos634.Geometry.Row3.Step6
end PackMod_17_05

section PackMod_17_06
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSIso

open DirichletCharacter
open Erdos634.LemmaSC (bracket eulerPrimes)
open Erdos634.LemmaSPhi (chi dm conductor_chi bracket_p_dvd bracket_unit cop_pr)

def fpc (d : ℕ) : ℕ := if (HMod.hMod (d) (4)) = 2 then d / 2 else d

theorem fpc_dvd (d : ℕ) : fpc d ∣ d := by
  unfold fpc; split_ifs with h
  · exact Nat.div_dvd_of_dvd (by omega)
  · exact dvd_rfl

theorem fpc_mod4 (d : ℕ) : (HMod.hMod (fpc d) (4)) ≠ 2 := by unfold fpc; split_ifs <;> omega

theorem fpc_ne_zero {d : ℕ} (hd : d ≠ 0) : fpc d ≠ 0 := by unfold fpc; split_ifs <;> omega

theorem euler_fpc {d ℓ : ℕ} (hl : ℓ ∈ eulerPrimes d (fpc d)) : ℓ = 2 := by
  simp only [eulerPrimes, mem_filter, Nat.mem_primeFactors] at hl
  obtain ⟨⟨hl, hld, -⟩, hn⟩ := hl
  unfold fpc at hn
  split_ifs at hn with h
  · have h2 : d = 2 * (d / 2) := by omega
    rw [h2] at hld
    rcases hl.dvd_mul.1 hld with h' | h'
    · exact (Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 h'
    · exact absurd h' hn
  · exact absurd hld hn

theorem conductor_changeLevel_of_isPrimitive {f m : ℕ} [NeZero m] [NeZero f] (h : f ∣ m)
    {η₀ : DirichletCharacter ℂ f} (hη₀ : η₀.IsPrimitive) : (changeLevel h η₀).conductor = f := by
  set η := changeLevel h η₀
  have hcf : η.conductor ∣ f := conductor_dvd_of_mem_conductorSet η ⟨h, η₀, rfl⟩
  refine Nat.dvd_antisymm hcf ?_
  have hft : η₀.FactorsThrough η.conductor := by
    rw [factorsThrough_iff_ker_unitsMap hcf]
    intro u hu
    obtain ⟨v, rfl⟩ := ZMod.unitsMap_surjective h u
    have hv : v ∈ (ZMod.unitsMap (dvd_trans hcf h)).ker := by
      rw [MonoidHom.mem_ker, ← ZMod.unitsMap_comp hcf h, MonoidHom.comp_apply]
      exact hu
    have := (factorsThrough_iff_ker_unitsMap (dvd_trans hcf h)).1 (factorsThrough_conductor η) hv
    rw [MonoidHom.mem_ker] at this ⊢
    rwa [changeLevel_toUnitHom, MonoidHom.comp_apply] at this
  have := conductor_dvd_of_mem_conductorSet η₀ hft
  rwa [show η₀.conductor = f from hη₀] at this

theorem primChar_ne_zero {N : ℕ} [NeZero N] (η : DirichletCharacter ℂ N) (b : ℕ)
    (hb : b.Coprime η.conductor) : η.primitiveCharacter (b : ZMod η.conductor) ≠ 0 := by
  haveI : NeZero η.conductor := ⟨conductor_ne_zero η⟩
  rw [← ZMod.coe_unitOfCoprime b hb]
  exact Erdos634.DirichletCRT.unit_val_ne_zero _ _

theorem two_ne_pm_one {P : ℕ} (hP : 7 ≤ P) :
    ((2 : ℕ) : ZMod P) ≠ 1 ∧ ((2 : ℕ) : ZMod P) ≠ -1 := by
  constructor
  · intro h
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at h
    unfold Nat.ModEq at h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    omega
  · intro h
    have h3 : ((3 : ℕ) : ZMod P) = 0 := by
      rw [show (3 : ℕ) = 2 + 1 by rfl, Nat.cast_add, h, Nat.cast_one]; ring
    rw [ZMod.natCast_eq_zero_iff] at h3
    exact absurd (Nat.le_of_dvd (by norm_num) h3) (by omega)

section Iso
variable {p r m : ℕ} [hp : Fact p.Prime] [NeZero m]

theorem lemmaIso (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) {ι : Type*} [Fintype ι]
    (a : ι → ℕ) (e : ι → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (j : ι) (hj : ¬ p ∣ a j)
    (hiso : ∀ k, k ≠ j → ¬ p ∣ a k → e k ≠ 0 → ¬ fpc (dm m (a j)) ∣ dm m (a k)) :
    e j = 0 := by
  by_contra hej
  have hP7 : 7 ≤ p ^ r := le_trans hp7 (Nat.le_self_pow (by omega) p)
  set d := dm m (a j) with hd
  set f := fpc d with hf
  have hdm : d ∣ m := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m (a j))
  have hd0 : d ≠ 0 := by
    intro h0
    have := Nat.div_mul_cancel (Nat.gcd_dvd_left m (a j))
    rw [show m / m.gcd (a j) = 0 from h0, zero_mul] at this
    exact NeZero.ne m this.symm
  have hfd : f ∣ d := fpc_dvd d
  have hfm : f ∣ m := dvd_trans hfd hdm
  haveI : NeZero f := ⟨fpc_ne_zero hd0⟩
  obtain ⟨η₀, hη₀⟩ := Erdos634.LemmaSGprime.exists_primitive (fpc_ne_zero hd0) (fpc_mod4 d)
  set η : DirichletCharacter ℂ m := changeLevel hfm η₀
  have hηc : η.conductor = f := conductor_changeLevel_of_isPrimitive hfm hη₀
  set ε : ℂ := -η (-1)
  have hε : ε = 1 ∨ ε = -1 := by
    rcases η.even_or_odd with h | h
    · right; simp only [ε, show η (-1) = 1 from h]
    · left; simp only [ε, show η (-1) = -1 from h, neg_neg]
  
  set b := a j / m.gcd (a j)
  have hgpos : 0 < m.gcd (a j) := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (NeZero.ne m))
  have hbd : d.Coprime b := Nat.coprime_div_gcd_div_gcd hgpos
  have hbf : b.Coprime η.conductor := by rw [hηc]; exact (hbd.coprime_dvd_left hfd).symm
  have hbP : b.Coprime (p ^ r) := by
    refine Nat.Coprime.pow_right r ((Nat.Prime.coprime_iff_not_dvd hp.out).2 ?_).symm
    exact fun h => hj (dvd_trans h (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right m (a j))))
  have key : ∀ ψ : DirichletCharacter ℂ (p ^ r), ψ.IsPrimitive → ψ (-1) = ε →
      ∏ ℓ ∈ eulerPrimes d η.conductor,
        (1 - ψ⁻¹ (ℓ : ZMod (p ^ r)) * η.primitiveCharacter⁻¹ (ℓ : ZMod η.conductor)) = 0 := by
    intro ψ hψ hψε
    have hη2 : η (-1) * η (-1) = 1 := by
      rcases η.even_or_odd with h | h
      · rw [show η (-1) = 1 from h]; ring
      · rw [show η (-1) = -1 from h]; ring
    have hodd : (chi ψ η).Odd := by
      show (chi ψ η) (-1) = -1
      rw [MulChar.coeToFun_mul, Pi.mul_apply,
        Erdos634.LemmaSG2.changeLevel_neg_one (Nat.dvd_mul_right (p ^ r) m) ψ,
        Erdos634.LemmaSG2.changeLevel_neg_one (Nat.dvd_mul_left m (p ^ r)) η, hψε]
      simp only [ε]
      linear_combination -hη2
    have hsum := hP (chi ψ η) hodd (by rw [conductor_chi hpm hψ η]; exact Nat.dvd_mul_right _ _)
    rw [sum_eq_single j] at hsum
    · rw [bracket_unit hpm hψ η (a j) hj, if_pos (by rw [hηc]; exact hfd)] at hsum
      have hw : (m.totient : ℂ) / (dm m (a j)).totient ≠ 0 :=
        div_ne_zero (by exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))).ne')
          (by exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero hd0)).ne')
      have hψb : ψ (b : ZMod (p ^ r)) ≠ 0 := by
        rw [← ZMod.coe_unitOfCoprime b hbP]; exact Erdos634.DirichletCRT.unit_val_ne_zero _ _
      have hηb := primChar_ne_zero η b hbf
      have he : (e j : ℂ) ≠ 0 := by exact_mod_cast hej
      rcases mul_eq_zero.1 hsum with h | h
      · exact absurd h he
      rcases mul_eq_zero.1 h with h | h
      · rcases mul_eq_zero.1 h with h | h
        · rcases mul_eq_zero.1 h with h | h
          · exact absurd h hw
          · exact absurd h hψb
        · exact absurd h hηb
      · exact h
    · intro k _ hk
      by_cases hpk : p ∣ a k
      · rw [bracket_p_dvd hr hpm hψ η _ hpk, mul_zero]
      by_cases hek : e k = 0
      · rw [hek]; simp
      rw [bracket_unit hpm hψ η (a k) hpk, if_neg (by rw [hηc]; exact hiso k hk hpk hek), mul_zero]
    · intro h; exact absurd (mem_univ j) h
  
  have hc2 : (2 : ℕ).Coprime (p ^ r) :=
    Nat.Coprime.pow_right r ((Nat.coprime_primes Nat.prime_two hp.out).2 (by omega))
  set g2 : (ZMod (p ^ r))ˣ := ZMod.unitOfCoprime 2 hc2
  have hg2 : (g2 : ZMod (p ^ r)) = ((2 : ℕ) : ZMod (p ^ r)) := ZMod.coe_unitOfCoprime 2 hc2
  have hE : eulerPrimes d η.conductor ⊆ {2} := by
    intro ℓ hl; rw [hηc] at hl; exact mem_singleton.2 (euler_fpc hl)
  obtain ⟨h21, h2m1⟩ := two_ne_pm_one hP7
  rcases subset_singleton_iff.1 hE with h0 | h2
  · have := Erdos634.LemmaSG2.lemmaG hp7 hr hε g2 0 (fun ψ hψ hψε => by
      have := key ψ hψ hψε
      rw [h0, prod_empty] at this
      exact absurd this one_ne_zero)
    rw [hg2] at this
    rcases this with h | h
    · exact h21 h
    · exact h2m1 h
  · set c' := η.primitiveCharacter⁻¹ ((2 : ℕ) : ZMod η.conductor)
    have := Erdos634.LemmaSG2.lemmaG hp7 hr hε g2 c' (fun ψ hψ hψε => by
      have h := key ψ hψ hψε
      rw [h2, prod_singleton] at h
      have hψ2 : ψ (g2 : ZMod (p ^ r)) ≠ 0 := Erdos634.DirichletCRT.unit_val_ne_zero _ _
      rw [hg2] at hψ2 ⊢
      rw [MulChar.inv_apply_eq_inv'] at h
      have h' : (ψ ((2 : ℕ) : ZMod (p ^ r)))⁻¹ * c' = 1 := by linear_combination -h
      calc ψ ((2 : ℕ) : ZMod (p ^ r))
          = ψ ((2 : ℕ) : ZMod (p ^ r)) * ((ψ ((2 : ℕ) : ZMod (p ^ r)))⁻¹ * c') := by rw [h', mul_one]
        _ = c' := by rw [← mul_assoc, mul_inv_cancel₀ hψ2, one_mul])
    rw [hg2] at this
    rcases this with h | h
    · exact h21 h
    · exact h2m1 h

end Iso

theorem witness_iso : (![0, 0, 1] : Fin 3 → ℚ) 0 = 0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine lemmaIso (p := 7) (r := 1) (m := 2) (by norm_num) le_rfl (by norm_num) ![2, 5, 7]
    ![0, 0, 1] ?_ 0 (by decide) ?_
  · intro χ ho _
    have := Erdos634.LemmaSC.crit_witness_14 χ ho
    simp [Fin.sum_univ_three, this]
  · intro k hk hpk hek
    fin_cases k
    · exact absurd rfl hk
    · exact absurd rfl hek
    · exact absurd (by decide) hpk

end Erdos634.LemmaSIso
end PackMod_17_06

section PackMod_17_07
namespace Erdos634.MarchFlank

open Erdos634.Geometry Erdos634.TilePlacement

theorem apex_angle_smallest (T : Tri) (j : Fin 3)
    (h1 : sideOpp T j < sideOpp T (j + 1)) (h2 : sideOpp T (j + 1) < sideOpp T (j + 2)) :
    angleAt T j < angleAt T (j + 1) ∧ angleAt T (j + 1) < angleAt T (j + 2) := by
  refine ⟨angleAt_lt T j h1, ?_⟩
  have hsh : ∀ x : Fin 3, x + 1 + 1 = x + 2 := by decide
  have h := angleAt_lt T (j + 1) (by rw [hsh]; exact h2)
  rwa [hsh] at h

theorem endpoints_ne_apex : ∀ j : Fin 3, j + 1 ≠ j ∧ j + 2 ≠ j := by decide

theorem beta_or_gamma {α β γ θ : ℝ} (hmem : θ = α ∨ θ = β ∨ θ = γ) (hne : θ ≠ α) :
    θ = β ∨ θ = γ := by
  rcases hmem with h | h | h
  · exact absurd h hne
  · exact Or.inl h
  · exact Or.inr h

theorem flank_is_beta_or_gamma (T : Tri) (j : Fin 3) {α β γ : ℝ}
    (h1 : sideOpp T j < sideOpp T (j + 1)) (h2 : sideOpp T (j + 1) < sideOpp T (j + 2))
    (hapex : angleAt T j = α)
    (hmem1 : angleAt T (j + 1) = α ∨ angleAt T (j + 1) = β ∨ angleAt T (j + 1) = γ)
    (hmem2 : angleAt T (j + 2) = α ∨ angleAt T (j + 2) = β ∨ angleAt T (j + 2) = γ) :
    (angleAt T (j + 1) = β ∨ angleAt T (j + 1) = γ)
      ∧ (angleAt T (j + 2) = β ∨ angleAt T (j + 2) = γ) := by
  obtain ⟨o1, o2⟩ := apex_angle_smallest T j h1 h2
  refine ⟨beta_or_gamma hmem1 ?_, beta_or_gamma hmem2 ?_⟩
  · rw [← hapex]; exact ne_of_gt o1
  · rw [← hapex]; exact ne_of_gt (lt_trans o1 o2)

theorem presents_beta_or_gamma (T : Tri) (j : Fin 3) {α β γ : ℝ}
    (h1 : sideOpp T j < sideOpp T (j + 1)) (h2 : sideOpp T (j + 1) < sideOpp T (j + 2))
    (hapex : angleAt T j = α)
    (hmem1 : angleAt T (j + 1) = α ∨ angleAt T (j + 1) = β ∨ angleAt T (j + 1) = γ)
    (hmem2 : angleAt T (j + 2) = α ∨ angleAt T (j + 2) = β ∨ angleAt T (j + 2) = γ) :
    (T.localAngle (T.pts (j + 1)) = β ∨ T.localAngle (T.pts (j + 1)) = γ)
      ∧ (T.localAngle (T.pts (j + 2)) = β ∨ T.localAngle (T.pts (j + 2)) = γ) := by
  obtain ⟨g1, g2⟩ := flank_is_beta_or_gamma T j h1 h2 hapex hmem1 hmem2
  constructor
  · rw [Erdos634.Geometry.Tri.localAngle_vertex]
    simpa [angleAt] using g1
  · rw [Erdos634.Geometry.Tri.localAngle_vertex]
    simpa [angleAt] using g2

theorem cornerAngle_pos (T : Tri) (j : Fin 3) :
    0 < cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) := by
  rcases eq_or_lt_of_le (EuclideanGeometry.angle_nonneg
    (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))) with h | h
  · exfalso
    have hz : cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) = 0 := h.symm
    rw [Erdos634.Geometry.cornerAngle] at hz
    have hdeg := EuclideanGeometry.dist_eq_abs_sub_dist_of_angle_eq_zero hz
    have hstrict := strict_triangle_pts T j
    rcases abs_cases (dist (T.pts (j + 1)) (T.pts j) - dist (T.pts (j + 2)) (T.pts j)) with
      ⟨he, _⟩ | ⟨he, _⟩
    · rw [he, dist_comm (T.pts (j + 1)) (T.pts j),
        dist_comm (T.pts (j + 2)) (T.pts j)] at hdeg
      linarith
    · 
      have h2 := strict_triangle_pts T (j + 2)
      have e1 : ∀ x : Fin 3, x + 2 + 1 = x := by decide
      have e2 : ∀ x : Fin 3, x + 2 + 2 = x + 1 := by decide
      rw [e1, e2] at h2
      rw [he, dist_comm (T.pts (j + 1)) (T.pts j),
        dist_comm (T.pts (j + 2)) (T.pts j)] at hdeg
      rw [dist_comm (T.pts (j + 2)) (T.pts j),
        dist_comm (T.pts (j + 2)) (T.pts (j + 1))] at h2
      linarith
  · exact h

private theorem third_index : ∀ j k : Fin 3, j ≠ k → ∃ m, m ≠ j ∧ m ≠ k := by decide

private theorem index_trichotomy :
    ∀ i j k m : Fin 3, j ≠ k → m ≠ j → m ≠ k → i ≠ m → i = j ∨ i = k := by decide

theorem localAngle_ne_zero_of_mem (T : Tri) {p : Plane} (hp : p ∈ T.carrier) :
    T.localAngle p ≠ 0 := by
  classical
  have hnn : ∀ i, 0 ≤ T.basis.coord i p := by
    rw [T.carrier_eq_nonneg_coord] at hp; exact hp
  rw [Tri.localAngle]
  split
  · exact ne_of_gt (cornerAngle_pos T _)
  · rename_i hv
    split
    · positivity
    · rename_i hpos
      
      push_neg at hpos
      obtain ⟨k, hk⟩ := hpos
      have hk0 : T.basis.coord k p = 0 := le_antisymm hk (hnn k)
      
      have huniq : ∀ j, j ≠ k → 0 < T.basis.coord j p := by
        intro j hj
        rcases lt_or_eq_of_le (hnn j) with h | h
        · exact h
        · exfalso
          have hsum := T.basis.sum_coord_apply_eq_one (k := ℝ) p
          obtain ⟨m, hmj, hmk⟩ := third_index j k hj
          have hm1 : T.basis.coord m p = 1 := by
            rw [Fin.sum_univ_three] at hsum
            fin_cases j <;> fin_cases k <;> fin_cases m <;> simp_all <;> linarith
          have hpm : p = T.pts m := by
            refine T.basis.ext_elem fun i => ?_
            have hci : T.basis.coord i (T.pts m) = if i = m then 1 else 0 :=
              AffineBasis.coord_apply T.basis i m
            rw [hci]
            by_cases him : i = m
            · subst him; simp [hm1]
            · have hz : T.basis.coord i p = 0 := by
                rcases index_trichotomy i j k m hj hmj hmk him with h' | h'
                · rw [h', ← h]
                · rw [h', hk0]
              simp [him, hz]
          exact hv ⟨m, hpm⟩
      split
      · exact Real.pi_ne_zero
      · rename_i hedge
        exact absurd ⟨k, hk0, huniq⟩ hedge

end Erdos634.MarchFlank
end PackMod_17_07

section PackMod_17_08
open scoped Classical

namespace Erdos634.Draft.FluxPaperWitness

open Erdos634.Geometry Erdos634.CertCoord

theorem cos_cornerAngle' {p q r : Plane} (hp : p ≠ q) (hr : r ≠ q) :
    Real.cos (cornerAngle p q r)
      = (dist p q ^ 2 + dist r q ^ 2 - dist p r ^ 2) / (2 * dist p q * dist r q) := by
  have hlaw :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle p q r
  have h1 : 0 < dist p q := dist_pos.mpr hp
  have h2 : 0 < dist r q := dist_pos.mpr hr
  unfold cornerAngle
  rw [eq_div_iff (by positivity)]
  linear_combination hlaw

theorem cornerAngle_mem' (p q r : Plane) : 0 ≤ cornerAngle p q r ∧ cornerAngle p q r ≤ Real.pi :=
  ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩

theorem dist_eq_of_sq {x y : Plane} {s : ℝ} (hs : 0 ≤ s) (h : dist x y ^ 2 = s ^ 2) :
    dist x y = s :=
  (pow_left_inj₀ dist_nonneg hs two_ne_zero).mp h

theorem ne_of_dist' {p q : Plane} {c : ℝ} (h : dist p q = c) (hc : c ≠ 0) : p ≠ q := by
  rintro rfl; rw [dist_self] at h; exact hc h.symm

theorem det357 : det3 5 0 (-3/2) (3 * Real.sqrt 3 / 2) 0 0 ≠ 0 := by
  rw [show det3 5 0 (-3/2) (3 * Real.sqrt 3 / 2) 0 0 = 15 * Real.sqrt 3 / 2 by unfold det3; ring]
  have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  positivity

noncomputable def T357 : Tri := mkTri 5 0 (-3/2) (3 * Real.sqrt 3 / 2) 0 0 det357

theorem s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

theorem d01 : dist (T357.pts 0) (T357.pts 1) = 7 := by
  apply dist_eq_of_sq (by norm_num)
  show dist (mkPt 5 0) (mkPt (-3/2) (3 * Real.sqrt 3 / 2)) ^ 2 = 7 ^ 2
  rw [dist_sq_mkPt]
  nlinarith [s3]

theorem d12 : dist (T357.pts 1) (T357.pts 2) = 3 := by
  apply dist_eq_of_sq (by norm_num)
  show dist (mkPt (-3/2) (3 * Real.sqrt 3 / 2)) (mkPt 0 0) ^ 2 = 3 ^ 2
  rw [dist_sq_mkPt]
  nlinarith [s3]

theorem d20 : dist (T357.pts 2) (T357.pts 0) = 5 := by
  apply dist_eq_of_sq (by norm_num)
  show dist (mkPt 0 0) (mkPt 5 0) ^ 2 = 5 ^ 2
  rw [dist_sq_mkPt]
  norm_num

noncomputable def α357 : ℝ := T357.angleAt 0

theorem cos_α357 : Real.cos α357 = 13 / 14 := by
  unfold α357 Tri.angleAt
  simp only [show (0:Fin 3) + 1 = 1 from rfl, show (0:Fin 3) + 2 = 2 from rfl]
  rw [cos_cornerAngle' (ne_of_dist' d01 (by norm_num)).symm (ne_of_dist' d20 (by norm_num)),
    dist_comm (T357.pts 1) (T357.pts 0), d01, d20, d12]
  norm_num

theorem α357_irr : ¬ ∃ r : ℚ, α357 = (r : ℝ) * Real.pi := by
  intro hr
  have hmem := niven hr ⟨13 / 14, by rw [cos_α357]; norm_num⟩
  rw [cos_α357] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h | h <;> norm_num at h

theorem angle2_357 : T357.angleAt 2 = 2 * Real.pi / 3 := by
  have hcos : Real.cos (T357.angleAt 2) = -1 / 2 := by
    unfold Tri.angleAt
    simp only [show (2:Fin 3) + 1 = 0 from rfl, show (2:Fin 3) + 2 = 1 from rfl]
    rw [cos_cornerAngle' (ne_of_dist' d20 (by norm_num)).symm (ne_of_dist' d12 (by norm_num)),
      dist_comm (T357.pts 0) (T357.pts 2), d20, d12, d01]
    norm_num
  have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    norm_num
  have hpi := Real.pi_pos
  exact Real.injOn_cos (cornerAngle_mem' _ _ _) ⟨by positivity, by linarith⟩ (hcos.trans hc.symm)

theorem angle1_357 : T357.angleAt 1 = Real.pi / 3 - α357 := by
  have h := T357.angleAt_sum
  rw [angle2_357] at h
  unfold α357
  linarith

theorem opp_357 : T357.oppLen 0 = 3 ∧ T357.oppLen 1 = 5 ∧ T357.oppLen 2 = 7 := by
  unfold Tri.oppLen
  simp only [show (0:Fin 3) + 1 = 1 from rfl, show (0:Fin 3) + 2 = 2 from rfl,
    show (1:Fin 3) + 1 = 2 from rfl, show (1:Fin 3) + 2 = 0 from rfl,
    show (2:Fin 3) + 1 = 0 from rfl, show (2:Fin 3) + 2 = 1 from rfl]
  exact ⟨d12, d20, d01⟩

theorem data357 : T357.TwoPiThreeData α357 3 5 7 :=
  ⟨Equiv.refl _, rfl, opp_357.1, angle1_357, opp_357.2.1, angle2_357, opp_357.2.2⟩

theorem lem_value_357 :
    T357.flux (fAlpha α357 α357_irr).weight = 7 + 3 - 5
      ∨ T357.flux (fAlpha α357 α357_irr).weight = -(7 + 3 - 5) :=
  Paper.lem_value_alpha T357 α357_irr data357

theorem lem_value_357_beta :
    T357.flux (fBeta α357 α357_irr).weight = 7 + 5 - 3
      ∨ T357.flux (fBeta α357 α357_irr).weight = -(7 + 5 - 3) :=
  Paper.lem_value_beta T357 α357_irr data357

noncomputable def D357 : CongruentDissection (2 * 2) where
  toDissection := Erdos634.Subdivision.ladderDissection (mkPt 5 0)
    (mkPt (-3/2) (3 * Real.sqrt 3 / 2)) (mkPt 0 0) T357.indep 2 (by norm_num)
  model := T357
  tiles_congruent := fun n => (Erdos634.Subdivision.ladderDissection_congruent (mkPt 5 0)
    (mkPt (-3/2) (3 * Real.sqrt 3 / 2)) (mkPt 0 0) T357.indep 2 (by norm_num) n).symm

theorem cor_int_357 : ∃ Mα Mβ : ℤ, (2 : ℤ) ∣ Mα - ((2 * 2 : ℕ) : ℤ) ∧ (2 : ℤ) ∣ Mβ - ((2 * 2 : ℕ) : ℤ) ∧
      D357.target.flux (fAlpha α357 α357_irr).weight = (Mα : ℝ) * (7 + 3 - 5) ∧
      D357.target.flux (fBeta α357 α357_irr).weight = (Mβ : ℝ) * (7 + 5 - 3) :=
  Paper.cor_int D357 α357_irr data357

end Erdos634.Draft.FluxPaperWitness
end PackMod_17_08

section PackMod_17_09
open scoped Classical

namespace Erdos634.Geometry

open MeasureTheory

variable {N : ℕ}

theorem dist_sq_coord' (x y : Plane) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem Tri.four_detTri_sq (T : Tri) :
    4 * Erdos634.AreaDet.detTri T ^ 2
      = 4 * T.oppLen 2 ^ 2 * T.oppLen 1 ^ 2 - (T.oppLen 2 ^ 2 + T.oppLen 1 ^ 2 - T.oppLen 0 ^ 2) ^ 2 := by
  rw [Erdos634.AreaDet.detTri_eq]
  unfold Tri.oppLen
  simp only [show (0:Fin 3) + 1 = 1 from rfl, show (0:Fin 3) + 2 = 2 from rfl,
    show (1:Fin 3) + 1 = 2 from rfl, show (1:Fin 3) + 2 = 0 from rfl,
    show (2:Fin 3) + 1 = 0 from rfl, show (2:Fin 3) + 2 = 1 from rfl]
  rw [dist_sq_coord' (T.pts 0) (T.pts 1), dist_sq_coord' (T.pts 2) (T.pts 0),
    dist_sq_coord' (T.pts 1) (T.pts 2)]
  simp only [PiLp.sub_apply]
  ring

theorem Tri.detTri_eq_det (T : Tri) : Erdos634.AreaDet.detTri T = T.det := by
  rw [Erdos634.AreaDet.detTri_eq]
  unfold Tri.det
  ring

theorem CongruentDissection.abs_detTri_target (D : CongruentDissection N) :
    |Erdos634.AreaDet.detTri D.target| = N * |Erdos634.AreaDet.detTri D.model| := by
  have h := Erdos634.CongruentArea.congruentDissection_volume_target D
  have hm := D.model.volume_pos
  have hmt := D.model.volume_ne_top
  rw [Erdos634.AreaDet.volume_eq_det_mul, Erdos634.AreaDet.volume_eq_det_mul] at h
  rw [Erdos634.AreaDet.volume_eq_det_mul] at hm hmt
  set V := volume Erdos634.AreaDet.stdCarrier with hVdef
  have hV0 : V ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hm; exact lt_irrefl _ hm
  have hd0 : ENNReal.ofReal |Erdos634.AreaDet.detTri D.model| ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hm; exact lt_irrefl _ hm
  have hVt : V ≠ ⊤ := by
    intro ht; apply hmt; rw [ht, ENNReal.mul_top hd0]
  rw [← mul_assoc, ← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)] at h
  have h2 := (ENNReal.mul_left_inj hV0 hVt).mp h
  exact (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (by positivity)).mp h2

theorem Row2.area_scale (D : CongruentDissection N) (μ : ℝ)
    (hside : ∀ k, D.target.oppLen k = μ * D.model.oppLen k) : (N : ℝ) = μ ^ 2 := by
  have hA := D.abs_detTri_target
  have hT := D.target.four_detTri_sq
  have hM := D.model.four_detTri_sq
  rw [hside 0, hside 1, hside 2] at hT
  have hdm : Erdos634.AreaDet.detTri D.model ≠ 0 := by
    rw [Tri.detTri_eq_det]; exact D.model.det_ne_zero
  have hsq : Erdos634.AreaDet.detTri D.target ^ 2 = (N : ℝ) ^ 2 * Erdos634.AreaDet.detTri D.model ^ 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hA
    simp only [mul_pow, sq_abs] at h
    exact h
  
  have h4 : Erdos634.AreaDet.detTri D.target ^ 2 = (μ ^ 2) ^ 2 * Erdos634.AreaDet.detTri D.model ^ 2 := by
    linear_combination (1/4 : ℝ) * hT - (μ ^ 4 / 4) * hM
  have hd2 : Erdos634.AreaDet.detTri D.model ^ 2 ≠ 0 := pow_ne_zero 2 hdm
  have hN2 : (N : ℝ) ^ 2 = (μ ^ 2) ^ 2 := by
    have := hsq.symm.trans h4
    exact mul_right_cancel₀ hd2 this
  have hNpos : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hμpos : (0 : ℝ) ≤ μ ^ 2 := sq_nonneg μ
  exact (pow_left_inj₀ hNpos hμpos two_ne_zero).mp hN2

theorem Row2.lemmaW_square (D : CongruentDissection N) (μ : ℝ)
    (hsim : ∀ k, D.target.angleAt k = D.model.angleAt k
      ∧ D.target.oppLen k = μ * D.model.oppLen k)
    (hπ : ∀ y ∈ AddSubgroup.closure ({D.model.angleAt 0, D.model.angleAt 1, Real.pi} : Set ℝ),
      Real.pi ≠ 2 * y) :
    ∃ m : ℕ, N = m ^ 2 ∧ μ = m := by
  obtain ⟨S, hS, -⟩ := Row2.lemmaW D μ hsim hπ
  have hN := Row2.area_scale D μ (fun k => (hsim k).2)
  
  have hμ : 0 < μ := by
    have ht : 0 < D.target.oppLen 0 := by
      unfold Tri.oppLen
      have hne : (0 : Fin 3) + 1 ≠ 0 + 2 := by decide
      exact dist_pos.mpr fun h => hne (D.target.indep.injective h)
    have hmo : 0 < D.model.oppLen 0 := by
      unfold Tri.oppLen
      have hne : (0 : Fin 3) + 1 ≠ 0 + 2 := by decide
      exact dist_pos.mpr fun h => hne (D.model.indep.injective h)
    rw [(hsim 0).2] at ht
    by_contra hc
    push Not at hc
    nlinarith
  have hS0 : 0 ≤ S := by
    have : (0 : ℝ) < S := by rw [← hS]; exact hμ
    exact_mod_cast this.le
  have hcast : ((S.toNat : ℕ) : ℝ) = (S : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hS0]
  refine ⟨S.toNat, ?_, ?_⟩
  · have : (N : ℝ) = ((S.toNat ^ 2 : ℕ) : ℝ) := by
      rw [hN, hS, Nat.cast_pow, hcast]
    exact_mod_cast this
  · rw [hS, hcast]

theorem Row2.lemmaW_not_prime (D : CongruentDissection N) (μ : ℝ)
    (hsim : ∀ k, D.target.angleAt k = D.model.angleAt k
      ∧ D.target.oppLen k = μ * D.model.oppLen k)
    (hπ : ∀ y ∈ AddSubgroup.closure ({D.model.angleAt 0, D.model.angleAt 1, Real.pi} : Set ℝ),
      Real.pi ≠ 2 * y) :
    ¬ Nat.Prime N := by
  obtain ⟨m, hm, -⟩ := Row2.lemmaW_square D μ hsim hπ
  intro hp
  exact hp.prime.not_isSquare ⟨m, by rw [hm]; ring⟩

end Erdos634.Geometry
end PackMod_17_09

