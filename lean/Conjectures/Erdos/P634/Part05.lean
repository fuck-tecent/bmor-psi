import Mathlib
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Tactic
import Conjectures.Erdos.P634.Part02
import Conjectures.Erdos.P634.Part03
import Conjectures.Erdos.P634.Part04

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

section PackMod_05_01
open scoped ENNReal

namespace Erdos634.Geometry

open MeasureTheory Set

abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

structure Tri where
  
  pts : Fin 3 → Plane
  
  indep : AffineIndependent ℝ pts

namespace Tri

def carrier (T : Tri) : Set Plane := convexHull ℝ (Set.range T.pts)

theorem convex (T : Tri) : Convex ℝ T.carrier := convex_convexHull ℝ _

theorem isCompact (T : Tri) : IsCompact T.carrier :=
  (Set.finite_range _).isCompact_convexHull ℝ

theorem measurableSet (T : Tri) : MeasurableSet T.carrier := T.isCompact.measurableSet

theorem nullMeasurableSet (T : Tri) : NullMeasurableSet T.carrier volume :=
  T.measurableSet.nullMeasurableSet

theorem volume_frontier (T : Tri) : volume (frontier T.carrier) = 0 :=
  T.convex.addHaar_frontier volume

theorem interior_ae_eq (T : Tri) : interior T.carrier =ᵐ[volume] T.carrier :=
  interior_ae_eq_of_null_frontier T.volume_frontier

theorem affineSpan_eq_top (T : Tri) : affineSpan ℝ T.carrier = ⊤ := by
  
  
  have h : affineSpan ℝ T.carrier = affineSpan ℝ (Set.range T.pts) :=
    affineSpan_convexHull _
  rw [h]
  
  
  exact T.indep.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)

theorem interior_nonempty (T : Tri) : (interior T.carrier).Nonempty :=
  T.convex.interior_nonempty_iff_affineSpan_eq_top.mpr T.affineSpan_eq_top

theorem volume_pos (T : Tri) : 0 < volume T.carrier :=
  (isOpen_interior.measure_pos volume T.interior_nonempty).trans_le
    (measure_mono interior_subset)

theorem volume_ne_top (T : Tri) : volume T.carrier ≠ ⊤ := T.isCompact.measure_lt_top.ne

end Tri

structure Dissection (N : ℕ) where
  
  target : Tri
  
  tile : Fin N → Tri
  
  covers : (⋃ i, (tile i).carrier) = target.carrier
  
  interiors_disjoint :
    Pairwise fun i j => Disjoint (interior (tile i).carrier) (interior (tile j).carrier)

namespace Dissection

variable {N : ℕ}

theorem aedisjoint (D : Dissection N) {i j : Fin N} (hij : i ≠ j) :
    AEDisjoint volume (D.tile i).carrier (D.tile j).carrier := by
  
  have hsub : (D.tile i).carrier ∩ (D.tile j).carrier ⊆
      frontier (D.tile i).carrier ∪ frontier (D.tile j).carrier := by
    rintro x ⟨hxi, hxj⟩
    by_cases h1 : x ∈ interior (D.tile i).carrier
    · by_cases h2 : x ∈ interior (D.tile j).carrier
      · exfalso
        have hd : Disjoint (interior (D.tile i).carrier) (interior (D.tile j).carrier) :=
          D.interiors_disjoint hij
        exact Set.disjoint_left.mp hd h1 h2
      · exact Or.inr ⟨subset_closure hxj, h2⟩
    · exact Or.inl ⟨subset_closure hxi, h1⟩
  refine measure_mono_null hsub ?_
  exact measure_union_null (D.tile i).volume_frontier (D.tile j).volume_frontier

theorem volume_target (D : Dissection N) :
    volume D.target.carrier = ∑ i, volume (D.tile i).carrier := by
  have h := measure_biUnion_finset₀ (μ := volume)
    (s := (Finset.univ : Finset (Fin N))) (f := fun i => (D.tile i).carrier)
    (fun _ _ _ _ hij => D.aedisjoint hij)
    (fun i _ => (D.tile i).nullMeasurableSet)
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin N)), (D.tile i).carrier) = D.target.carrier := by
    rw [← D.covers]; simp
  rw [hU] at h
  exact h

theorem volume_target_of_congruent (D : Dissection N) (v : ℝ≥0∞)
    (hv : ∀ i, volume (D.tile i).carrier = v) :
    volume D.target.carrier = (N : ℝ≥0∞) * v := by
  rw [D.volume_target]
  simp [hv]

theorem pos (D : Dissection N) : 0 < N := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    have hz := D.volume_target
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hz
    exact absurd hz D.target.volume_pos.ne'
  · exact h

end Dissection

noncomputable def cornerAngle (p q r : Plane) : ℝ :=
  EuclideanGeometry.angle (V := Plane) p q r

theorem cornerAngle_sum (T : Tri) :
    cornerAngle (T.pts 1) (T.pts 0) (T.pts 2)
      + cornerAngle (T.pts 2) (T.pts 1) (T.pts 0)
      + cornerAngle (T.pts 0) (T.pts 2) (T.pts 1) = Real.pi := by
  have h10 : T.pts 1 ≠ T.pts 0 := by
    intro h
    have : (1 : Fin 3) = 0 := T.indep.injective h
    exact absurd this (by decide)
  have key := EuclideanGeometry.angle_add_angle_add_angle_eq_pi
    (V := Plane) (p₁ := T.pts 0) (p₂ := T.pts 1) (T.pts 2) h10
  unfold cornerAngle
  rw [EuclideanGeometry.angle_comm (V := Plane) (T.pts 1) (T.pts 0) (T.pts 2),
      EuclideanGeometry.angle_comm (V := Plane) (T.pts 2) (T.pts 1) (T.pts 0),
      EuclideanGeometry.angle_comm (V := Plane) (T.pts 0) (T.pts 2) (T.pts 1)]
  linarith [key]

theorem angle_indep {α : ℝ} (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (A B : ℤ)
    (h : (A : ℝ) * α + (B : ℝ) * Real.pi = 0) : A = 0 ∧ B = 0 := by
  have hA : A = 0 := by
    by_contra hA0
    apply hirr
    have hAR : (A : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hA0
    refine ⟨((-B : ℤ) : ℚ) / ((A : ℤ) : ℚ), ?_⟩
    push_cast
    field_simp
    linarith
  refine ⟨hA, ?_⟩
  have h' : (B : ℝ) * Real.pi = 0 := by
    rw [hA] at h
    push_cast at h
    linarith
  rcases mul_eq_zero.mp h' with hb | hpi
  · exact_mod_cast hb
  · exact absurd hpi Real.pi_ne_zero

theorem vertex_multiplicities {α β : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (x y z : ℕ) (s t : ℤ)
    (hsum : (x : ℝ) * α + (y : ℝ) * β + (z : ℝ) * (2 * α + β) = (s : ℝ) * α + (t : ℝ) * β) :
    (x : ℤ) + 2 * z = s ∧ (y : ℤ) + z = t := by
  have hβ : β = (Real.pi - 3 * α) / 2 := by linarith
  have hkey : ((2 * ((x : ℤ) + 2 * z - s) - 3 * ((y : ℤ) + z - t) : ℤ) : ℝ) * α
      + (((y : ℤ) + z - t : ℤ) : ℝ) * Real.pi = 0 := by
    rw [hβ] at hsum
    push_cast
    linear_combination 2 * hsum
  obtain ⟨hA, hB⟩ := angle_indep hirr
    (2 * ((x : ℤ) + 2 * z - s) - 3 * ((y : ℤ) + z - t)) ((y : ℤ) + z - t) hkey
  omega

theorem vertex_pi_multiplicities {α β : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (x y z : ℕ)
    (hsum : (x : ℝ) * α + (y : ℝ) * β + (z : ℝ) * (2 * α + β) = Real.pi) :
    y + z = 2 ∧ 2 * x + z = 3 * y := by
  have h : (x : ℝ) * α + (y : ℝ) * β + (z : ℝ) * (2 * α + β)
      = ((3 : ℤ) : ℝ) * α + ((2 : ℤ) : ℝ) * β := by
    push_cast
    linear_combination hsum - hrel
  obtain ⟨h1, h2⟩ := vertex_multiplicities hrel hirr x y z 3 2 h
  omega

theorem vertex_beta_corner_multiplicities {α β : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (x y z : ℕ)
    (hsum : (x : ℝ) * α + (y : ℝ) * β + (z : ℝ) * (2 * α + β) = β) :
    y + z = 1 ∧ 2 * x + z + 3 = 3 * y := by
  have h : (x : ℝ) * α + (y : ℝ) * β + (z : ℝ) * (2 * α + β)
      = ((0 : ℤ) : ℝ) * α + ((1 : ℤ) : ℝ) * β := by
    push_cast
    linear_combination hsum
  obtain ⟨h1, h2⟩ := vertex_multiplicities hrel hirr x y z 0 1 h
  omega

theorem vertex_apex_multiplicities {α β : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (x y z : ℕ)
    (hsum : (x : ℝ) * α + (y : ℝ) * β + (z : ℝ) * (2 * α + β) = 3 * α) :
    y + z = 0 ∧ 2 * x + z = 3 * y + 6 := by
  have h : (x : ℝ) * α + (y : ℝ) * β + (z : ℝ) * (2 * α + β)
      = ((3 : ℤ) : ℝ) * α + ((0 : ℤ) : ℝ) * β := by
    push_cast
    linear_combination hsum
  obtain ⟨h1, h2⟩ := vertex_multiplicities hrel hirr x y z 3 0 h
  omega

def HasAngleSums {N : ℕ} (D : Dissection N) (angleAt : Plane → Fin N → ℝ) : Prop :=
  (∀ v ∈ interior D.target.carrier, ∑ i, angleAt v i = 2 * Real.pi) ∧
  (∀ v ∈ frontier D.target.carrier, v ∉ Set.range D.target.pts →
    ∑ i, angleAt v i = Real.pi) ∧
  (∀ k : Fin 3, ∑ i, angleAt (D.target.pts k) i
    = cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)))

def HasEdgeChains {N : ℕ} (D : Dissection N) (edgeOf : Fin N → Fin 3 → Set Plane) : Prop :=
  ∀ i : Fin 3, ∃ (part : Finset (Fin N × Fin 3)),
    (⋃ e ∈ part, edgeOf e.1 e.2) = segment ℝ (D.target.pts i) (D.target.pts (i + 1))

def Tri.edge (T : Tri) (i : Fin 3) : Set Plane := segment ℝ (T.pts i) (T.pts (i + 1))

theorem tile_contact_face (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ)
    (hle : ∀ x ∈ T.carrier, f x ≤ c) :
    {x ∈ T.carrier | f x = c}
      = convexHull ℝ (((Finset.univ.image T.pts).filter (fun v => f v = c) : Finset Plane) :
          Set Plane) := by
  classical
  have hmem : ∀ v ∈ (Finset.univ.image T.pts), f v ≤ c := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact hle _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
  have hcar : T.carrier = convexHull ℝ ((Finset.univ.image T.pts : Finset Plane) : Set Plane) := by
    rw [Tri.carrier]; congr 1
    ext x; constructor
    · rintro ⟨i, rfl⟩; exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    · intro hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact ⟨i, rfl⟩
  rw [hcar]
  exact Erdos634.SupportFace.contact_eq_face f c _ hmem

theorem two_vertices_on_line (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hall : ∀ i, f (T.pts i) = c) : False := by
  have hsub : T.carrier ⊆ {x | f x = c} := by
    rw [Tri.carrier]
    refine convexHull_min ?_ ?_
    · rintro x ⟨i, rfl⟩; exact hall i
    · intro a ha b hb ta tb hta htb htab
      simp only [Set.mem_setOf_eq] at *
      rw [map_add, map_smul, map_smul, ha, hb, smul_eq_mul, smul_eq_mul]
      linear_combination c * htab
  obtain ⟨x, hx⟩ := T.interior_nonempty
  have hxc : f x = c := hsub (interior_subset hx)
  
  obtain ⟨y, hy⟩ : ∃ y, f y ≠ 0 := by
    by_contra h
    push_neg at h
    exact hf (LinearMap.ext fun z => by simp [h z])
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  set t : ℝ := ε / (2 * ‖y‖) with ht
  have hynorm : 0 < ‖y‖ := by
    rcases eq_or_ne y 0 with rfl | hy0
    · simp at hy
    · exact norm_pos_iff.mpr hy0
  have htpos : 0 < t := by positivity
  have hdist : dist (x + t • y) x = t * ‖y‖ := by
    rw [dist_eq_norm]
    have hxy : x + t • y - x = t • y := by abel
    rw [hxy, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
  have hmemball : x + t • y ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, hdist]
    have hhalf : t * ‖y‖ = ε / 2 := by rw [ht]; field_simp
    rw [hhalf]; linarith
  have : f (x + t • y) = c := hsub (interior_subset (hball hmemball))
  rw [map_add, map_smul, hxc, smul_eq_mul] at this
  have : t * f y = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h (ne_of_gt htpos)
  · exact hy h

theorem tile_subset_target {N : ℕ} (D : Dissection N) (j : Fin N) :
    (D.tile j).carrier ⊆ D.target.carrier := by
  rw [← D.covers]; exact Set.subset_iUnion (fun i => (D.tile i).carrier) j

theorem contacts_cover_side {N : ℕ} (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) :
    (⋃ j, {x ∈ (D.tile j).carrier | f x = c}) = {x ∈ D.target.carrier | f x = c} := by
  ext x
  constructor
  · intro hx
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hx
    exact ⟨tile_subset_target D j hxj.1, hxj.2⟩
  · rintro ⟨hxt, hfx⟩
    rw [← D.covers] at hxt
    obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxt
    exact Set.mem_iUnion.mpr ⟨j, hxj, hfx⟩

theorem Tri.isClosed_edge (T : Tri) (k : Fin 3) : IsClosed (T.edge k) := by
  have hc : IsCompact (T.edge k) := by
    rw [Tri.edge, segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  exact hc.isClosed

theorem Tri.pair_eq_edge (T : Tri) {p q : Fin 3} (hpq : p ≠ q) :
    ∃ k, segment ℝ (T.pts p) (T.pts q) = T.edge k := by
  simp only [Tri.edge]
  fin_cases p <;> fin_cases q <;> simp_all <;>
    [ exact ⟨0, rfl⟩;
      exact ⟨2, segment_symm ℝ _ _⟩;
      exact ⟨0, segment_symm ℝ _ _⟩;
      exact ⟨1, rfl⟩;
      exact ⟨2, rfl⟩;
      exact ⟨1, segment_symm ℝ _ _⟩ ]

noncomputable def Tri.basis (T : Tri) : AffineBasis (Fin 3) ℝ Plane :=
  AffineBasis.mk T.pts T.indep (by
    have := T.affineSpan_eq_top
    rwa [Tri.carrier, affineSpan_convexHull] at this)

theorem exists_supporting (T : Tri) (i : Fin 3) :
    ∃ (f : Plane →ₗ[ℝ] ℝ) (c : ℝ), f ≠ 0 ∧ (∀ x ∈ T.carrier, f x ≤ c) ∧
      f (T.pts i) = c ∧ f (T.pts (i + 1)) = c ∧ f (T.pts (i + 2)) < c := by
  classical
  set g : Plane →ᵃ[ℝ] ℝ := T.basis.coord (i + 2) with hg
  have hdecomp : ∀ x, g x = g.linear x + g 0 := by
    intro x; simpa using congrFun (AffineMap.decomp g) x
  have hb : ∀ j, g (T.pts j) = if i + 2 = j then 1 else 0 := by
    intro j; exact AffineBasis.coord_apply T.basis (i + 2) j
  have hne1 : i + 2 ≠ i := by fin_cases i <;> decide
  have hne2 : i + 2 ≠ i + 1 := by fin_cases i <;> decide
  have h0 : g (T.pts i) = 0 := by rw [hb]; simp [hne1]
  have h1 : g (T.pts (i + 1)) = 0 := by rw [hb]; simp [hne2]
  have h2 : g (T.pts (i + 2)) = 1 := by rw [hb]; simp
  have hnonneg : ∀ j, (0:ℝ) ≤ g (T.pts j) := by
    intro j; rw [hb]; split <;> norm_num
  refine ⟨-g.linear, g 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro hzero
    have hlin0 : g.linear = 0 := by
      have := congrArg Neg.neg hzero; simpa using this
    have ha := hdecomp (T.pts i)
    have hc := hdecomp (T.pts (i + 2))
    rw [hlin0] at ha hc
    simp only [LinearMap.zero_apply, zero_add] at ha hc
    rw [h0] at ha; rw [h2] at hc
    linarith
  · intro x hx
    rw [Tri.carrier] at hx
    show x ∈ {y : Plane | (-g.linear) y ≤ g 0}
    refine convexHull_min ?_ ?_ hx
    · rintro y ⟨j, rfl⟩
      simp only [Set.mem_setOf_eq, LinearMap.neg_apply]
      linarith [hdecomp (T.pts j), hnonneg j]
    · intro a ha b hb ta tb hta htb htab
      simp only [Set.mem_setOf_eq, LinearMap.neg_apply] at ha hb ⊢
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      have key : -(ta * g.linear a + tb * g.linear b)
               = ta * (-g.linear a) + tb * (-g.linear b) := by ring
      rw [key]
      calc ta * (-g.linear a) + tb * (-g.linear b)
          ≤ ta * g 0 + tb * g 0 := add_le_add (mul_le_mul_of_nonneg_left ha hta) (mul_le_mul_of_nonneg_left hb htb)
        _ = g 0 := by rw [← add_mul, htab, one_mul]
  · simp only [LinearMap.neg_apply]; linarith [hdecomp (T.pts i), h0]
  · simp only [LinearMap.neg_apply]; linarith [hdecomp (T.pts (i + 1)), h1]
  · simp only [LinearMap.neg_apply]; linarith [hdecomp (T.pts (i + 2)), h2]

theorem contact_is_edge (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hle : ∀ x ∈ T.carrier, f x ≤ c) {x : Plane} (hx : x ∈ T.carrier) (hfx : f x = c)
    (hxv : ∀ k, x ≠ T.pts k) :
    ∃ k, {y ∈ T.carrier | f y = c} = T.edge k := by
  classical
  set V : Finset (Fin 3) := Finset.univ.filter (fun k => f (T.pts k) = c) with hV
  have himg : (((Finset.univ.image T.pts).filter (fun v => f v = c) : Finset Plane) : Set Plane)
            = T.pts '' (V : Set (Fin 3)) := by
    ext v
    constructor
    · intro hv
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at hv
      obtain ⟨⟨k, _, hk⟩, hfv⟩ := hv
      refine ⟨k, ?_, hk⟩
      rw [Finset.mem_coe, hV, Finset.mem_filter]
      exact ⟨Finset.mem_univ k, by rw [hk]; exact hfv⟩
    · rintro ⟨k, hkV, rfl⟩
      rw [Finset.mem_coe, hV, Finset.mem_filter] at hkV
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨k, Finset.mem_univ k, rfl⟩, hkV.2⟩
  have hcontact : {y ∈ T.carrier | f y = c} = convexHull ℝ (T.pts '' (V : Set (Fin 3))) := by
    rw [tile_contact_face T f c hle, himg]
  have hxc : x ∈ convexHull ℝ (T.pts '' (V : Set (Fin 3))) := by
    rw [← hcontact]; exact ⟨hx, hfx⟩
  have hcard3 : V.card ≤ 3 := by
    have := Finset.card_le_card (Finset.subset_univ V)
    simpa using this
  interval_cases h : V.card
  · 
    rw [Finset.card_eq_zero] at h
    rw [h] at hxc; simp at hxc
  · 
    obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h
    rw [hk] at hxc
    simp only [Finset.coe_singleton, Set.image_singleton, convexHull_singleton,
      Set.mem_singleton_iff] at hxc
    exact absurd hxc (hxv k)
  · 
    obtain ⟨p, q, hpq, hV2⟩ := Finset.card_eq_two.mp h
    obtain ⟨k, hk⟩ := T.pair_eq_edge hpq
    refine ⟨k, ?_⟩
    rw [hcontact, hV2]
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
    rw [convexHull_pair, hk]
  · 
    exfalso
    have hall : ∀ k, f (T.pts k) = c := by
      intro k
      have hmem : k ∈ V := by
        have : V = Finset.univ := Finset.eq_univ_of_card V (by simpa using h)
        rw [this]; exact Finset.mem_univ k
      simpa [hV, Finset.mem_filter] using hmem
    exact two_vertices_on_line T f c hf hall

theorem target_contact_side (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) {i : Fin 3}
    (hle : ∀ x ∈ T.carrier, f x ≤ c) (hi : f (T.pts i) = c) (hi1 : f (T.pts (i + 1)) = c)
    (hi2 : f (T.pts (i + 2)) < c) :
    {x ∈ T.carrier | f x = c} = segment ℝ (T.pts i) (T.pts (i + 1)) := by
  classical
  set V : Finset (Fin 3) := Finset.univ.filter (fun k => f (T.pts k) = c) with hV
  have hexh : ∀ k : Fin 3, k = i ∨ k = i + 1 ∨ k = i + 2 := by
    intro k; fin_cases i <;> fin_cases k <;> decide
  have hVeq : V = {i, i + 1} := by
    apply Finset.Subset.antisymm
    · intro k hk
      rw [hV, Finset.mem_filter] at hk
      rcases hexh k with rfl | rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact absurd hk.2 (by linarith)
    · intro k hk
      rw [hV, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hi
      · rw [Finset.mem_singleton.mp hk']; exact hi1
  have himg : (((Finset.univ.image T.pts).filter (fun v => f v = c) : Finset Plane) : Set Plane)
            = T.pts '' (V : Set (Fin 3)) := by
    ext v
    constructor
    · intro hv
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image] at hv
      obtain ⟨⟨k, _, hk⟩, hfv⟩ := hv
      refine ⟨k, ?_, hk⟩
      rw [Finset.mem_coe, hV, Finset.mem_filter]
      exact ⟨Finset.mem_univ k, by rw [hk]; exact hfv⟩
    · rintro ⟨k, hkV, rfl⟩
      rw [Finset.mem_coe, hV, Finset.mem_filter] at hkV
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_image]
      exact ⟨⟨k, Finset.mem_univ k, rfl⟩, hkV.2⟩
  rw [tile_contact_face T f c hle, himg, hVeq]
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton]
  rw [convexHull_pair]

theorem hasEdgeChains_edge {N : ℕ} (D : Dissection N) :
    HasEdgeChains D (fun j k => (D.tile j).edge k) := by
  classical
  intro i
  obtain ⟨f, c, hf, hle, hi, hi1, hi2⟩ := exists_supporting D.target i
  set S : Set Plane := segment ℝ (D.target.pts i) (D.target.pts (i + 1)) with hSdef
  have hS : {x ∈ D.target.carrier | f x = c} = S :=
    target_contact_side D.target f c hle hi hi1 hi2
  set part : Finset (Fin N × Fin 3) :=
    Finset.univ.filter (fun e : Fin N × Fin 3 => (D.tile e.1).edge e.2 ⊆ S) with hpart
  refine ⟨part, ?_⟩
  apply Set.Subset.antisymm
  · 
    intro x hx
    obtain ⟨e, he, hxe⟩ := Set.mem_iUnion₂.mp hx
    have : (D.tile e.1).edge e.2 ⊆ S := by
      rw [hpart, Finset.mem_filter] at he; exact he.2
    exact this hxe
  · 
    have hFfin : (Set.range fun (jk : Fin N × Fin 3) => (D.tile jk.1).pts jk.2).Finite :=
      Set.finite_range _
    have hUclosed : IsClosed (⋃ e ∈ part, (D.tile e.1).edge e.2) :=
      Set.Finite.isClosed_biUnion (Finset.finite_toSet part)
        (fun e _ => (D.tile e.1).isClosed_edge e.2)
    have hnd : D.target.pts i ≠ D.target.pts (i + 1) := by
      intro h
      have hij : i = i + 1 := D.target.indep.injective h
      fin_cases i <;> exact absurd hij (by decide)
    have hkey : S \ (Set.range fun (jk : Fin N × Fin 3) => (D.tile jk.1).pts jk.2)
              ⊆ ⋃ e ∈ part, (D.tile e.1).edge e.2 := by
      rintro x ⟨hxS, hxF⟩
      have hxt : x ∈ D.target.carrier ∧ f x = c := by rw [← hS] at hxS; exact hxS
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp (by rw [D.covers]; exact hxt.1)
      have hlej : ∀ y ∈ (D.tile j).carrier, f y ≤ c :=
        fun y hy => hle y (tile_subset_target D j hy)
      have hxv : ∀ k, x ≠ (D.tile j).pts k := by
        intro k hk; exact hxF ⟨(j, k), hk.symm⟩
      obtain ⟨k, hk⟩ := contact_is_edge (D.tile j) f c hf hlej hxj hxt.2 hxv
      have hsub : (D.tile j).edge k ⊆ S := by
        rw [← hk, ← hS]
        rintro y ⟨hy1, hy2⟩
        exact ⟨tile_subset_target D j hy1, hy2⟩
      refine Set.mem_iUnion₂.mpr ⟨(j, k), ?_, ?_⟩
      · rw [hpart, Finset.mem_filter]; exact ⟨Finset.mem_univ _, hsub⟩
      · rw [← hk]; exact ⟨hxj, hxt.2⟩
    calc S ⊆ closure (S \ (Set.range fun (jk : Fin N × Fin 3) => (D.tile jk.1).pts jk.2)) :=
          Erdos634.SegmentDense.subset_closure_diff_finite hnd hFfin
      _ ⊆ closure (⋃ e ∈ part, (D.tile e.1).edge e.2) := closure_mono hkey
      _ = _ := hUclosed.closure_eq

theorem Tri.hausdorff_edge (T : Tri) (k : Fin 3) :
    (MeasureTheory.Measure.hausdorffMeasure 1) (T.edge k) = edist (T.pts k) (T.pts (k + 1)) := by
  rw [Tri.edge]
  exact MeasureTheory.hausdorffMeasure_segment _ _

theorem Tri.carrier_eq_nonneg_coord (T : Tri) :
    T.carrier = {y | ∀ i, 0 ≤ T.basis.coord i y} := by
  have h : Set.range T.pts = Set.range (T.basis : Fin 3 → Plane) := rfl
  rw [Tri.carrier, h]
  exact T.basis.convexHull_eq_nonneg_coord

theorem Tri.inter_ball_eq_halfplane (T : Tri) (k : Fin 3) {x : Plane}
    (h1 : 0 < T.basis.coord (k + 1) x) (h2 : 0 < T.basis.coord (k + 2) x) :
    ∃ r > 0, T.carrier ∩ Metric.ball x r
           = {y | 0 ≤ T.basis.coord k y} ∩ Metric.ball x r := by
  
  have hfin : ∀ j i : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 2 := by decide
  
  have hc1 : Continuous (T.basis.coord (k + 1)) := AffineMap.continuous_of_finiteDimensional _
  have hc2 : Continuous (T.basis.coord (k + 2)) := AffineMap.continuous_of_finiteDimensional _
  have hopen : IsOpen ({y | 0 < T.basis.coord (k + 1) y} ∩ {y | 0 < T.basis.coord (k + 2) y}) :=
    (isOpen_lt continuous_const hc1).inter (isOpen_lt continuous_const hc2)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x ⟨h1, h2⟩
  refine ⟨r, hr, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_setOf_eq, T.carrier_eq_nonneg_coord]
  constructor
  · rintro ⟨hy, hyb⟩; exact ⟨hy k, hyb⟩
  · rintro ⟨hyk, hyb⟩
    refine ⟨fun i => ?_, hyb⟩
    obtain ⟨hp1, hp2⟩ := hball hyb
    rcases hfin k i with rfl | rfl | rfl
    · exact hyk
    · exact hp1.le
    · exact hp2.le

theorem Tri.ball_subset_of_pos (T : Tri) {x : Plane}
    (hpos : ∀ i, 0 < T.basis.coord i x) :
    ∃ r > 0, Metric.ball x r ⊆ T.carrier := by
  have hopen : IsOpen {y : Plane | ∀ i, 0 < T.basis.coord i y} := by
    have : {y : Plane | ∀ i, 0 < T.basis.coord i y} = ⋂ i, {y | 0 < T.basis.coord i y} := by
      ext y; simp [Set.mem_iInter]
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt continuous_const (AffineMap.continuous_of_finiteDimensional _)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hpos
  refine ⟨r, hr, fun y hy => ?_⟩
  rw [T.carrier_eq_nonneg_coord]
  exact fun i => (hball hy i).le

theorem Tri.ball_disjoint_of_neg (T : Tri) {x : Plane} {k : Fin 3}
    (hneg : T.basis.coord k x < 0) :
    ∃ r > 0, Metric.ball x r ∩ T.carrier = ∅ := by
  have hopen : IsOpen {y : Plane | T.basis.coord k y < 0} :=
    isOpen_lt (AffineMap.continuous_of_finiteDimensional _) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hneg
  refine ⟨r, hr, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro y ⟨hy1, hy2⟩
  rw [T.carrier_eq_nonneg_coord] at hy2
  exact absurd (hy2 k) (not_le.mpr (hball hy1))

theorem volume_halfspace_inter_ball (L : Plane →ₗ[ℝ] ℝ) (hL : L ≠ 0) (r : ℝ) :
    2 * volume ({v : Plane | 0 ≤ L v} ∩ Metric.ball 0 r) = volume (Metric.ball (0 : Plane) r) := by
  classical
  have hcont : Continuous L := L.continuous_of_finiteDimensional
  set A : Set Plane := {v | 0 ≤ L v} ∩ Metric.ball 0 r with hAdef
  set B : Set Plane := {v | L v ≤ 0} ∩ Metric.ball 0 r with hBdef
  have hBmeas : MeasurableSet B :=
    ((isClosed_le hcont continuous_const).measurableSet).inter Metric.isOpen_ball.measurableSet
  
  
  have hBA : B = (fun v : Plane => (-1 : ℝ) • v) ⁻¹' A := by
    ext v
    simp only [hAdef, hBdef, Set.mem_preimage, Set.mem_inter_iff, Set.mem_setOf_eq,
      Metric.mem_ball, dist_zero_right, neg_one_smul, map_neg, norm_neg, neg_nonneg]
  
  have hvolB : volume B = volume A := by
    rw [hBA, Measure.addHaar_preimage_smul volume (by norm_num : (-1 : ℝ) ≠ 0)]
    simp
  
  have hunion : A ∪ B = Metric.ball (0 : Plane) r := by
    ext v
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · intro hv
      rcases le_total (0 : ℝ) (L v) with h | h
      · exact Or.inl ⟨h, hv⟩
      · exact Or.inr ⟨h, hv⟩
  
  have hker : LinearMap.ker L ≠ ⊤ := fun h => hL (LinearMap.ker_eq_top.mp h)
  have hinter : volume (A ∩ B) = 0 := by
    refine measure_mono_null (fun v hv => ?_) (Measure.addHaar_submodule volume _ hker)
    exact le_antisymm hv.2.1 hv.1.1
  have hie := measure_union_add_inter (μ := volume) A hBmeas
  rw [hunion, hinter, hvolB, add_zero] at hie
  rw [hie, two_mul]

theorem volume_halfplane_inter_ball_at (g : Plane →ᵃ[ℝ] ℝ) (hL : g.linear ≠ 0)
    {x : Plane} (hx : g x = 0) (r : ℝ) :
    2 * volume ({y : Plane | 0 ≤ g y} ∩ Metric.ball x r) = volume (Metric.ball x r) := by
  have hg : ∀ v : Plane, g (x + v) = g.linear v := by
    intro v
    have h := g.map_vadd x v
    simpa [add_comm, hx] using h
  have hballpre : (fun v : Plane => x + v) ⁻¹' Metric.ball x r = Metric.ball 0 r := by
    ext v; simp [Metric.mem_ball, dist_eq_norm, dist_zero_right]
  have hpre : (fun v : Plane => x + v) ⁻¹' ({y : Plane | 0 ≤ g y} ∩ Metric.ball x r)
            = {v : Plane | 0 ≤ g.linear v} ∩ Metric.ball 0 r := by
    rw [Set.preimage_inter, hballpre]
    congr 1
    ext v; simp only [Set.mem_preimage, Set.mem_setOf_eq, hg]
  calc 2 * volume ({y : Plane | 0 ≤ g y} ∩ Metric.ball x r)
      = 2 * volume ((fun v : Plane => x + v) ⁻¹' ({y : Plane | 0 ≤ g y} ∩ Metric.ball x r)) := by
        rw [measure_preimage_add]
    _ = 2 * volume ({v : Plane | 0 ≤ g.linear v} ∩ Metric.ball 0 r) := by rw [hpre]
    _ = volume (Metric.ball (0 : Plane) r) := volume_halfspace_inter_ball _ hL r
    _ = volume (Metric.ball x r) := by rw [← hballpre, measure_preimage_add]

theorem Tri.coord_linear_ne_zero (T : Tri) (k : Fin 3) : (T.basis.coord k).linear ≠ 0 := by
  intro h
  have hne : ∀ j : Fin 3, j ≠ j + 1 := by decide
  have e1 : T.basis.coord k (T.pts k) = 1 := T.basis.coord_apply_eq k
  have e2 : T.basis.coord k (T.pts (k + 1)) = 0 := T.basis.coord_apply_ne (hne k)
  have hdiff : T.basis.coord k (T.pts k) - T.basis.coord k (T.pts (k + 1)) = 0 := by
    have hv := (T.basis.coord k).linearMap_vsub (T.pts k) (T.pts (k + 1))
    rw [h] at hv
    simpa using hv.symm
  rw [e1, e2] at hdiff
  norm_num at hdiff

theorem inter_ball_mono {A B : Set Plane} {x : Plane} {r : ℝ}
    (h : A ∩ Metric.ball x r = B ∩ Metric.ball x r) {r' : ℝ} (hr' : r' ≤ r) :
    A ∩ Metric.ball x r' = B ∩ Metric.ball x r' := by
  have hsub : Metric.ball x r' ⊆ Metric.ball x r := Metric.ball_subset_ball hr'
  ext y
  simp only [Set.mem_inter_iff]
  constructor
  · rintro ⟨hy, hb⟩; exact ⟨((Set.ext_iff.mp h y).mp ⟨hy, hsub hb⟩).1, hb⟩
  · rintro ⟨hy, hb⟩; exact ⟨((Set.ext_iff.mp h y).mpr ⟨hy, hsub hb⟩).1, hb⟩

theorem Tri.volume_inter_ball_edge (T : Tri) (k : Fin 3) {x : Plane}
    (h0 : T.basis.coord k x = 0)
    (h1 : 0 < T.basis.coord (k + 1) x) (h2 : 0 < T.basis.coord (k + 2) x) :
    ∃ r > 0, ∀ r', 0 < r' → r' ≤ r →
      2 * volume (T.carrier ∩ Metric.ball x r') = volume (Metric.ball x r') := by
  obtain ⟨r, hr, hEq⟩ := T.inter_ball_eq_halfplane k h1 h2
  refine ⟨r, hr, fun r' _ hle => ?_⟩
  rw [inter_ball_mono hEq hle]
  exact volume_halfplane_inter_ball_at (T.basis.coord k) (T.coord_linear_ne_zero k) h0 r'

theorem Tri.volume_inter_ball_interior (T : Tri) {x : Plane}
    (hpos : ∀ i, 0 < T.basis.coord i x) :
    ∃ r > 0, ∀ r', 0 < r' → r' ≤ r →
      volume (T.carrier ∩ Metric.ball x r') = volume (Metric.ball x r') := by
  obtain ⟨r, hr, hsub⟩ := T.ball_subset_of_pos hpos
  refine ⟨r, hr, fun r' _ hle => ?_⟩
  congr 1
  exact Set.inter_eq_self_of_subset_right
    (fun y hy => hsub (Metric.ball_subset_ball hle hy))

theorem Tri.volume_inter_ball_exterior (T : Tri) {x : Plane} {k : Fin 3}
    (hneg : T.basis.coord k x < 0) :
    ∃ r > 0, ∀ r', 0 < r' → r' ≤ r →
      volume (T.carrier ∩ Metric.ball x r') = 0 := by
  obtain ⟨r, hr, hemp⟩ := T.ball_disjoint_of_neg hneg
  refine ⟨r, hr, fun r' _ hle => ?_⟩
  have : T.carrier ∩ Metric.ball x r' = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨hy1, hy2⟩
    have : y ∈ Metric.ball x r ∩ T.carrier := ⟨Metric.ball_subset_ball hle hy2, hy1⟩
    rw [hemp] at this
    exact this
  rw [this, measure_empty]

theorem Dissection.volume_ball_eq_sum {N : ℕ} (D : Dissection N) {x : Plane} {r : ℝ}
    (hball : Metric.ball x r ⊆ D.target.carrier) :
    volume (Metric.ball x r) = ∑ i, volume ((D.tile i).carrier ∩ Metric.ball x r) := by
  have h := measure_biUnion_finset₀ (μ := volume)
    (s := (Finset.univ : Finset (Fin N)))
    (f := fun i => (D.tile i).carrier ∩ Metric.ball x r)
    (fun i _ j _ hij => measure_mono_null
      (Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left) (D.aedisjoint hij))
    (fun i _ => ((D.tile i).nullMeasurableSet).inter
      Metric.isOpen_ball.measurableSet.nullMeasurableSet)
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin N)), ((D.tile i).carrier ∩ Metric.ball x r))
          = Metric.ball x r := by
    simp only [Finset.mem_univ, Set.iUnion_true]
    rw [← Set.iUnion_inter, D.covers]
    exact Set.inter_eq_self_of_subset_right hball
  rw [hU] at h
  exact h

theorem local_degree_eq {V : ℝ≥0∞} (hV0 : V ≠ 0) (hVt : V ≠ ⊤) {k m : ℕ}
    (h : (k : ℝ≥0∞) * V + (m : ℝ≥0∞) * (2 * V) = 2 * V) :
    k + 2 * m = 2 := by
  have hcast : ((k + 2 * m : ℕ) : ℝ≥0∞) * V = ((2 : ℕ) : ℝ≥0∞) * V := by
    push_cast
    rw [← h]; ring
  exact_mod_cast (ENNReal.mul_left_inj hV0 hVt).mp hcast

theorem local_degree_two {k m : ℕ} (hk : 1 ≤ k) (h : k + 2 * m = 2) : k = 2 ∧ m = 0 := by
  omega

theorem Tri.eq_vertex_of_two_coords_zero (T : Tri) {x : Plane} {j k : Fin 3} (hjk : j ≠ k)
    (hj : T.basis.coord j x = 0) (hk : T.basis.coord k x = 0) :
    ∃ m, x = T.pts m := by
  classical
  have key : ∀ u v : Fin 3, u ≠ v →
      ∃ m : Fin 3, m ≠ u ∧ m ≠ v ∧ ∀ b : Fin 3, b ≠ m → b = u ∨ b = v := by decide
  obtain ⟨m, hmj, hmk, hall⟩ := key j k hjk
  have hzero : ∀ b : Fin 3, b ≠ m → T.basis.coord b x = 0 := by
    intro b hb; rcases hall b hb with rfl | rfl
    · exact hj
    · exact hk
  
  have hm : T.basis.coord m x = 1 := by
    rw [← T.basis.sum_coord_apply_eq_one x]
    exact (Finset.sum_eq_single_of_mem m (Finset.mem_univ m)
      (fun b _ hb => hzero b hb)).symm
  refine ⟨m, T.basis.ext_elem (fun i => ?_)⟩
  by_cases hi : i = m
  · rw [hi, hm]; exact (T.basis.coord_apply_eq m).symm
  · rw [hzero i hi]; exact (T.basis.coord_apply_ne hi).symm

theorem Tri.classify (T : Tri) {x : Plane} (hx : ∀ k, x ≠ T.pts k) :
    (∀ i, 0 < T.basis.coord i x)
  ∨ (∃ k, T.basis.coord k x = 0 ∧ ∀ j, j ≠ k → 0 < T.basis.coord j x)
  ∨ (∃ k, T.basis.coord k x < 0) := by
  classical
  by_cases hneg : ∃ k, T.basis.coord k x < 0
  · exact Or.inr (Or.inr hneg)
  push_neg at hneg
  by_cases hpos : ∀ i, 0 < T.basis.coord i x
  · exact Or.inl hpos
  push_neg at hpos
  obtain ⟨k, hk⟩ := hpos
  have hk0 : T.basis.coord k x = 0 := le_antisymm hk (hneg k)
  refine Or.inr (Or.inl ⟨k, hk0, fun j hj => ?_⟩)
  rcases (hneg j).lt_or_eq with h | h
  · exact h
  · 
    exact absurd (T.eq_vertex_of_two_coords_zero hj h.symm hk0) (by
      rintro ⟨m, rfl⟩; exact hx m rfl)

theorem exists_common_radius {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ r > 0, ∀ i, r ≤ f i := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' hne f, ?_, fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
  rw [gt_iff_lt, Finset.lt_inf'_iff]
  exact fun i _ => hf i

theorem Dissection.local_balance {N : ℕ} (D : Dissection N) {x : Plane} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball x r ⊆ D.target.carrier)
    (E I : Finset (Fin N)) (hdisj : Disjoint E I)
    (hE : ∀ i ∈ E, 2 * volume ((D.tile i).carrier ∩ Metric.ball x r) = volume (Metric.ball x r))
    (hI : ∀ i ∈ I, volume ((D.tile i).carrier ∩ Metric.ball x r) = volume (Metric.ball x r))
    (hrest : ∀ i ∈ (Finset.univ : Finset (Fin N)), i ∉ E ∪ I →
      volume ((D.tile i).carrier ∩ Metric.ball x r) = 0)
    (hEne : E.Nonempty) :
    E.card = 2 ∧ I.card = 0 := by
  classical
  set V : ℝ≥0∞ := volume (Metric.ball x r) with hV
  have hV0 : V ≠ 0 := (Metric.measure_ball_pos volume x hr).ne'
  have hVt : V ≠ ⊤ := measure_ball_lt_top.ne
  
  have hsum : ∑ i ∈ E ∪ I, volume ((D.tile i).carrier ∩ Metric.ball x r) = V := by
    rw [Finset.sum_subset (Finset.subset_univ (E ∪ I)) hrest]
    exact (D.volume_ball_eq_sum hball).symm
  
  have hsplit : ∑ i ∈ E ∪ I, volume ((D.tile i).carrier ∩ Metric.ball x r)
      = (∑ i ∈ E, volume ((D.tile i).carrier ∩ Metric.ball x r))
        + ∑ i ∈ I, volume ((D.tile i).carrier ∩ Metric.ball x r) :=
    Finset.sum_union hdisj
  have hEsum : 2 * ∑ i ∈ E, volume ((D.tile i).carrier ∩ Metric.ball x r) = (E.card : ℝ≥0∞) * V := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hE, Finset.sum_const, nsmul_eq_mul]
  have hIsum : ∑ i ∈ I, volume ((D.tile i).carrier ∩ Metric.ball x r) = (I.card : ℝ≥0∞) * V := by
    rw [Finset.sum_congr rfl hI, Finset.sum_const, nsmul_eq_mul]
  
  rw [hsplit] at hsum
  have hkey : (E.card : ℝ≥0∞) * V + (I.card : ℝ≥0∞) * (2 * V) = 2 * V := by
    have h1 : (I.card : ℝ≥0∞) * (2 * V) = 2 * ((I.card : ℝ≥0∞) * V) := by ring
    rw [h1, ← hEsum, ← hIsum, ← mul_add, hsum]
  have hcount : E.card + 2 * I.card = 2 := local_degree_eq hV0 hVt hkey
  exact local_degree_two (Finset.card_pos.mpr hEne) hcount

def OnEdge {N : ℕ} (D : Dissection N) (x : Plane) (i : Fin N) : Prop :=
  ∃ k, (D.tile i).basis.coord k x = 0 ∧ ∀ j, j ≠ k → 0 < (D.tile i).basis.coord j x

def Inside {N : ℕ} (D : Dissection N) (x : Plane) (i : Fin N) : Prop :=
  ∀ j, 0 < (D.tile i).basis.coord j x

theorem Dissection.local_contribution {N : ℕ} (D : Dissection N) {x : Plane} (i : Fin N)
    (hxv : ∀ k, x ≠ (D.tile i).pts k) :
    ∃ ri > 0, ∀ r', 0 < r' → r' ≤ ri →
      (OnEdge D x i →
        2 * volume ((D.tile i).carrier ∩ Metric.ball x r') = volume (Metric.ball x r'))
    ∧ (Inside D x i →
        volume ((D.tile i).carrier ∩ Metric.ball x r') = volume (Metric.ball x r'))
    ∧ (¬ OnEdge D x i → ¬ Inside D x i →
        volume ((D.tile i).carrier ∩ Metric.ball x r') = 0) := by
  classical
  rcases (D.tile i).classify hxv with hpos | ⟨k, hk0, hkpos⟩ | ⟨k, hkneg⟩
  · 
    obtain ⟨r, hr, h⟩ := (D.tile i).volume_inter_ball_interior hpos
    refine ⟨r, hr, fun r' h1 h2 => ⟨fun hE => ?_, fun _ => h r' h1 h2, fun _ hI => absurd hpos hI⟩⟩
    obtain ⟨m, hm, -⟩ := hE
    exact absurd hm (ne_of_gt (hpos m))
  · 
    have hne : ∀ j : Fin 3, j + 1 ≠ j ∧ j + 2 ≠ j := by decide
    obtain ⟨r, hr, h⟩ := (D.tile i).volume_inter_ball_edge k hk0
      (hkpos _ (hne k).1) (hkpos _ (hne k).2)
    refine ⟨r, hr, fun r' h1 h2 => ⟨fun _ => h r' h1 h2, fun hI => ?_, fun hE _ => ?_⟩⟩
    · exact absurd hk0 (ne_of_gt (hI k))
    · exact absurd ⟨k, hk0, hkpos⟩ hE
  · 
    obtain ⟨r, hr, h⟩ := (D.tile i).volume_inter_ball_exterior hkneg
    refine ⟨r, hr, fun r' h1 h2 => ⟨fun hE => ?_, fun hI => ?_, fun _ _ => h r' h1 h2⟩⟩
    · obtain ⟨m, hm, hrest⟩ := hE
      by_cases hmk : k = m
      · rw [hmk] at hkneg; exact absurd hm (ne_of_lt hkneg)
      · exact absurd (hrest k hmk) (not_lt.mpr hkneg.le)
    · exact absurd (hI k) (not_lt.mpr hkneg.le)

open scoped Classical in

theorem Dissection.two_tiles_at_edge_point {N : ℕ} (D : Dissection N) (hN : 0 < N) {x : Plane}
    (hxv : ∀ i k, x ≠ (D.tile i).pts k)
    {R : ℝ} (hR : 0 < R) (hRt : Metric.ball x R ⊆ D.target.carrier)
    (hEne : (Finset.univ.filter (fun i => OnEdge D x i)).Nonempty) :
    (Finset.univ.filter (fun i => OnEdge D x i)).card = 2
      ∧ (Finset.univ.filter (fun i => Inside D x i)).card = 0 := by
  classical
  choose ri hri hcontrib using fun i => D.local_contribution i (hxv i)
  
  obtain ⟨r0, hr0, hr0le⟩ := exists_common_radius hN ri hri
  refine D.local_balance (x := x) (r := min R r0) (lt_min hR hr0) ?_ _ _ ?_ ?_ ?_ ?_ hEne
  · exact (Metric.ball_subset_ball (min_le_left _ _)).trans hRt
  · 
    rw [Finset.disjoint_left]
    intro i hiE hiI
    obtain ⟨m, hm, -⟩ := (Finset.mem_filter.mp hiE).2
    exact absurd hm (ne_of_gt ((Finset.mem_filter.mp hiI).2 m))
  · exact fun i hi => (hcontrib i _ (lt_min hR hr0)
      ((min_le_right R r0).trans (hr0le i))).1 (Finset.mem_filter.mp hi).2
  · exact fun i hi => (hcontrib i _ (lt_min hR hr0)
      ((min_le_right R r0).trans (hr0le i))).2.1 (Finset.mem_filter.mp hi).2
  · intro i _ hi
    rw [Finset.mem_union, not_or] at hi
    exact (hcontrib i _ (lt_min hR hr0) ((min_le_right R r0).trans (hr0le i))).2.2
      (fun h => hi.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
      (fun h => hi.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))

theorem length_sum_of_cover {n : ℕ} (σ : Set Plane) (E : Fin n → Set Plane) (F : Set Plane)
    (hF : F.Finite)
    (hmeas : ∀ i, MeasurableSet (E i))
    (hdisj : Pairwise (Function.onFun (MeasureTheory.AEDisjoint
      (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)) E))
    (hsub : ∀ i, E i ⊆ σ)
    (hcov : σ \ F ⊆ ⋃ i, E i) :
    ∑ i, (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane) (E i)
      = (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane) σ := by
  classical
  haveI : MeasureTheory.NullSingletonClass
      (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane) :=
    MeasureTheory.Measure.noAtoms_hausdorff Plane (by norm_num)
  set μ := (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane) with hμ
  
  have hUsub : (⋃ i, E i) ⊆ σ := Set.iUnion_subset hsub
  have hFnull : μ F = 0 := hF.measure_zero μ
  have hle₁ : μ (⋃ i, E i) ≤ μ σ := measure_mono hUsub
  have hle₂ : μ σ ≤ μ (⋃ i, E i) := by
    have hsplit : σ ⊆ (⋃ i, E i) ∪ F := by
      intro x hx
      by_cases hxF : x ∈ F
      · exact Or.inr hxF
      · exact Or.inl (hcov ⟨hx, hxF⟩)
    calc μ σ ≤ μ ((⋃ i, E i) ∪ F) := measure_mono hsplit
      _ ≤ μ (⋃ i, E i) + μ F := measure_union_le _ _
      _ = μ (⋃ i, E i) := by rw [hFnull, add_zero]
  have hUeq : μ (⋃ i, E i) = μ σ := le_antisymm hle₁ hle₂
  
  have hadd := MeasureTheory.measure_biUnion_finset₀ (μ := μ)
    (s := (Finset.univ : Finset (Fin n))) (f := E)
    (fun i _ j _ hij => hdisj hij) (fun i _ => (hmeas i).nullMeasurableSet)
  have hUuniv : (⋃ i ∈ (Finset.univ : Finset (Fin n)), E i) = ⋃ i, E i := by
    simp
  rw [hUuniv, hUeq] at hadd
  exact hadd.symm

theorem side_totals_agree {m n : ℕ} (σ : Set Plane) (E : Fin m → Set Plane) (E' : Fin n → Set Plane)
    (F F' : Set Plane) (hF : F.Finite) (hF' : F'.Finite)
    (hmeas : ∀ i, MeasurableSet (E i)) (hmeas' : ∀ j, MeasurableSet (E' j))
    (hdisj : Pairwise (Function.onFun (MeasureTheory.AEDisjoint
      (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)) E))
    (hdisj' : Pairwise (Function.onFun (MeasureTheory.AEDisjoint
      (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)) E'))
    (hsub : ∀ i, E i ⊆ σ) (hsub' : ∀ j, E' j ⊆ σ)
    (hcov : σ \ F ⊆ ⋃ i, E i) (hcov' : σ \ F' ⊆ ⋃ j, E' j) :
    ∑ i, (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane) (E i)
      = ∑ j, (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane) (E' j) :=
  (length_sum_of_cover σ E F hF hmeas hdisj hsub hcov).trans
    (length_sum_of_cover σ E' F' hF' hmeas' hdisj' hsub' hcov').symm

def InteriorBalancedReal {Dir : Type*} (neg : Dir → Dir) (Lint : Dir → ℝ) : Prop :=
  ∀ d, Lint (neg d) = Lint d

theorem interiorBalancedReal_of_segments {Dir Seg : Type*} [Fintype Seg] [DecidableEq Dir]
    (neg : Dir → Dir) (hinv : Function.Involutive neg)
    (dirOf : Seg → Dir) (len : Seg → ℝ) (cov : Seg → Dir → ℝ)
    (hpos : ∀ σ, cov σ (dirOf σ) = len σ)
    (hneg : ∀ σ, cov σ (neg (dirOf σ)) = len σ)
    (hoff : ∀ σ d, d ≠ dirOf σ → d ≠ neg (dirOf σ) → cov σ d = 0) :
    InteriorBalancedReal neg (fun d => ∑ σ, cov σ d) := by
  intro d
  refine Finset.sum_congr rfl ?_
  intro σ _
  by_cases h1 : d = dirOf σ
  · subst h1; rw [hneg σ, hpos σ]
  · by_cases h2 : d = neg (dirOf σ)
    · subst h2; rw [hinv (dirOf σ), hpos σ, hneg σ]
    · have hn1 : neg d ≠ dirOf σ := fun h => h2 (by rw [← h, hinv d])
      have hn2 : neg d ≠ neg (dirOf σ) := fun h => h1 (hinv.injective h)
      rw [hoff σ (neg d) hn1 hn2, hoff σ d h1 h2]

noncomputable def Tri.det (T : Tri) : ℝ :=
  (T.pts 1 - T.pts 0) 0 * (T.pts 2 - T.pts 0) 1 - (T.pts 1 - T.pts 0) 1 * (T.pts 2 - T.pts 0) 0

noncomputable def Tri.leftDir (T : Tri) (k : Fin 3) : Plane :=
  if 0 < T.det then T.pts (k + 1) - T.pts k else T.pts k - T.pts (k + 1)

theorem Tri.leftDir_ne_zero (T : Tri) (k : Fin 3) : T.leftDir k ≠ 0 := by
  have hsucc : ∀ j : Fin 3, j ≠ j + 1 := by decide
  have hne : T.pts k ≠ T.pts (k + 1) := fun h => hsucc k (T.indep.injective h)
  unfold Tri.leftDir
  split
  · exact sub_ne_zero.mpr (Ne.symm hne)
  · exact sub_ne_zero.mpr hne

theorem Tri.leftDir_reverse (T : Tri) (k : Fin 3) :
    (if 0 < T.det then T.pts k - T.pts (k + 1) else T.pts (k + 1) - T.pts k) = - T.leftDir k := by
  unfold Tri.leftDir; split <;> simp

def cross (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

@[simp] theorem cross_neg_left (u v : Plane) : cross (-u) v = - cross u v := by
  simp only [cross]; simp; ring

@[simp] theorem cross_self (u : Plane) : cross u u = 0 := by simp only [cross]; ring

@[simp] theorem cross_zero_right (u : Plane) : cross u 0 = 0 := by simp only [cross]; simp

theorem cross_add_right (u v w : Plane) : cross u (v + w) = cross u v + cross u w := by
  simp only [cross]; simp; ring

theorem cross_smul_right (t : ℝ) (u v : Plane) : cross u (t • v) = t * cross u v := by
  simp only [cross]; simp; ring

theorem cross_sum_right {n : ℕ} (u : Plane) (g : Fin n → Plane) :
    cross u (∑ i, g i) = ∑ i, cross u (g i) := by
  classical
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Fin.sum_univ_castSucc, cross_add_right, ih, Fin.sum_univ_castSucc]

theorem Tri.det_cyclic (T : Tri) (k : Fin 3) :
    cross (T.pts (k + 1) - T.pts k) (T.pts (k + 2) - T.pts k) = T.det := by
  fin_cases k <;> simp [cross, Tri.det] <;> ring

theorem Tri.coord_mul_det (T : Tri) (k : Fin 3) (y : Plane) :
    T.basis.coord (k + 2) y * T.det = cross (T.pts (k + 1) - T.pts k) (y - T.pts k) := by
  have hsum : ∑ i, T.basis.coord i y = 1 := T.basis.sum_coord_apply_eq_one y
  have hy : ∑ i, T.basis.coord i y • T.pts i = y := T.basis.linear_combination_coord_eq_self y
  have hdec : y - T.pts k = ∑ i, T.basis.coord i y • (T.pts i - T.pts k) := by
    simp only [smul_sub, Finset.sum_sub_distrib, hy, ← Finset.sum_smul, hsum, one_smul]
  rw [hdec, cross_sum_right]
  have hk   : cross (T.pts (k + 1) - T.pts k) (T.pts k - T.pts k) = 0 := by simp
  have hk1  : cross (T.pts (k + 1) - T.pts k) (T.pts (k + 1) - T.pts k) = 0 := cross_self _
  have hk2  := T.det_cyclic k
  have hfin : ∀ j : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 := by
    have : ∀ u v : Fin 3, v = u ∨ v = u + 1 ∨ v = u + 2 := by decide
    exact fun j => this k j
  rw [Finset.sum_eq_single (k + 2)]
  · rw [cross_smul_right, hk2]
  · intro j _ hj
    rcases hfin j with rfl | rfl | rfl
    · rw [cross_smul_right, hk, mul_zero]
    · rw [cross_smul_right, hk1, mul_zero]
    · exact absurd rfl hj
  · intro h; exact absurd (Finset.mem_univ _) h

theorem opposite_sides_opposite_dir (u : Plane) {p y₁ y₂ : Plane}
    (h₁ : 0 < cross u (y₁ - p)) (h₂ : cross u (y₂ - p) < 0) :
    0 < cross u (y₁ - p) ∧ 0 < cross (-u) (y₂ - p) := by
  refine ⟨h₁, ?_⟩
  rw [cross_neg_left]
  linarith

theorem Tri.leftDir_eq_or (T : Tri) (k : Fin 3) :
    T.leftDir k = T.pts (k + 1) - T.pts k ∨ T.leftDir k = -(T.pts (k + 1) - T.pts k) := by
  unfold Tri.leftDir; split
  · exact Or.inl rfl
  · right; abel

theorem Tri.det_ne_zero (T : Tri) : T.det ≠ 0 := by
  intro h
  have hall : ∀ w : Plane, cross (T.pts 1 - T.pts 0) w = 0 := by
    intro w
    have hid := T.coord_mul_det 0 (T.pts 0 + w)
    simp only [h, mul_zero, add_sub_cancel_left] at hid
    exact hid.symm
  have h0 : (T.pts 1 - T.pts 0) 0 = 0 := by
    have hw := hall (EuclideanSpace.single 1 (1 : ℝ))
    simpa [cross] using hw
  have h1 : (T.pts 1 - T.pts 0) 1 = 0 := by
    have hw := hall (EuclideanSpace.single 0 (1 : ℝ))
    simp [cross] at hw
    simp only [PiLp.sub_apply]
    linarith
  have hzero : T.pts 1 - T.pts 0 = 0 := by
    ext i; fin_cases i
    · simpa using h0
    · simpa using h1
  have hne : (0 : Fin 3) ≠ 1 := by decide
  exact hne (T.indep.injective (sub_eq_zero.mp hzero).symm)

theorem Tri.interior_left_of_leftDir (T : Tri) (k : Fin 3) {y : Plane}
    (hy : ∀ i, 0 < T.basis.coord i y) :
    0 < cross (T.leftDir k) (y - T.pts k) := by
  have hdet : T.det ≠ 0 := T.det_ne_zero
  have hid := T.coord_mul_det k y
  have hc : 0 < T.basis.coord (k + 2) y := hy _
  unfold Tri.leftDir
  split
  · rename_i hpos
    rw [← hid]; exact mul_pos hc hpos
  · rename_i hnpos
    have hneg : T.det < 0 := lt_of_le_of_ne (not_lt.mp hnpos) hdet
    have hflip : T.pts k - T.pts (k + 1) = -(T.pts (k + 1) - T.pts k) := (neg_sub _ _).symm
    rw [hflip, cross_neg_left, ← hid]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg hc hneg)

theorem leftDir_opposite_of_opposite_sides {u : Plane} {p y₁ y₂ : Plane}
    (h₁ : 0 < cross u (y₁ - p)) (h₂ : 0 < cross (-u) (y₂ - p)) :
    cross u (y₁ - p) > 0 ∧ cross u (y₂ - p) < 0 := by
  refine ⟨h₁, ?_⟩
  rw [cross_neg_left] at h₂
  linarith

theorem interiorBalanced_of_null_symm {Dir : Type*}
    (neg : Dir → Dir) (S : Dir → Set Plane) (F : Set Plane) (hF : F.Finite)
    (hsym : ∀ d, S d \ F = S (neg d) \ F) (d : Dir) :
    (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane) (S (neg d))
      = (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane) (S d) := by
  haveI : MeasureTheory.NullSingletonClass
      (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane) :=
    MeasureTheory.Measure.noAtoms_hausdorff Plane (by norm_num)
  set μ := (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane) with hμ
  have hFnull : μ F = 0 := hF.measure_zero μ
  have hdrop : ∀ A : Set Plane, μ (A \ F) = μ A := fun A =>
    MeasureTheory.measure_diff_null hFnull
  calc μ (S (neg d)) = μ (S (neg d) \ F) := (hdrop _).symm
    _ = μ (S d \ F) := by rw [hsym d]
    _ = μ (S d) := hdrop _

theorem g4_assembled {Dir : Type*} (neg : Dir → Dir)
    (S : Dir → Set Plane) (F : Set Plane) (hF : F.Finite)
    (horient : ∀ d, S d \ F = S (neg d) \ F) :
    InteriorBalancedReal neg
      (fun d => ((MeasureTheory.Measure.hausdorffMeasure 1 :
        MeasureTheory.Measure Plane) (S d)).toReal) := by
  intro d
  exact congrArg ENNReal.toReal (interiorBalanced_of_null_symm neg S F hF horient d)

def Dir : Type := {v : Plane // ‖v‖ = 1}

def Dir.neg (d : Dir) : Dir := ⟨-d.1, by rw [norm_neg]; exact d.2⟩

theorem Dir.neg_involutive : Function.Involutive Dir.neg := by
  intro d; apply Subtype.ext; simp [Dir.neg]

noncomputable def Tri.leftUnit (T : Tri) (k : Fin 3) : Dir :=
  ⟨‖T.leftDir k‖⁻¹ • T.leftDir k, by
    rw [norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (T.leftDir_ne_zero k))⟩

theorem g4 (S : Dir → Set Plane) (F : Set Plane) (hF : F.Finite)
    (horient : ∀ d, S d \ F = S (Dir.neg d) \ F) :
    InteriorBalancedReal Dir.neg
      (fun d => ((MeasureTheory.Measure.hausdorffMeasure 1 :
        MeasureTheory.Measure Plane) (S d)).toReal) :=
  g4_assembled Dir.neg S F hF horient

theorem proportional_of_ker_le (f g : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0)
    (h : ∀ v, f v = 0 → g v = 0) : ∃ c : ℝ, ∀ w, g w = c * f w := by
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra hcon
    push_neg at hcon
    exact hf (LinearMap.ext fun w => by simpa using hcon w)
  refine ⟨g v / f v, fun w => ?_⟩
  have hker : f (w - (f w / f v) • v) = 0 := by
    simp [map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  have := h _ hker
  simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at this
  rw [this]
  field_simp

theorem proportional_of_disjoint_pos (L₁ L₂ : Plane →ₗ[ℝ] ℝ) (h₁ : L₁ ≠ 0) (h₂ : L₂ ≠ 0)
    (hdisj : ∀ v, ¬(0 < L₁ v ∧ 0 < L₂ v)) :
    ∃ c : ℝ, c < 0 ∧ ∀ v, L₂ v = c * L₁ v := by
  obtain ⟨u, hu⟩ : ∃ u, 0 < L₁ u := by
    obtain ⟨w, hw⟩ : ∃ w, L₁ w ≠ 0 := by
      by_contra hc; push_neg at hc
      exact h₁ (LinearMap.ext fun w => by simpa using hc w)
    rcases lt_or_gt_of_ne hw with hneg | hpos
    · exact ⟨-w, by simpa using hneg⟩
    · exact ⟨w, hpos⟩
  
  have hker : ∀ v, L₁ v = 0 → L₂ v = 0 := by
    intro v hv
    by_contra hne
    
    obtain ⟨v', hv1, hv2⟩ : ∃ v', L₁ v' = 0 ∧ 0 < L₂ v' := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨-v, by simpa using hv, by simpa using hlt⟩
      · exact ⟨v, hv, hgt⟩
    by_cases hpos : 0 ≤ L₂ u
    · refine hdisj (u + v') ⟨?_, ?_⟩
      · rw [map_add, hv1, add_zero]; exact hu
      · rw [map_add]; linarith
    · have hnegu : L₂ u < 0 := not_le.mp hpos
      have hepos : 0 < L₂ v' / (-2 * L₂ u) := div_pos hv2 (by linarith)
      refine hdisj ((L₂ v' / (-2 * L₂ u)) • u + v') ⟨?_, ?_⟩
      · rw [map_add, map_smul, hv1, smul_eq_mul, add_zero]
        exact mul_pos hepos hu
      · rw [map_add, map_smul, smul_eq_mul]
        have hune : L₂ u ≠ 0 := ne_of_lt hnegu
        have hcalc : L₂ v' / (-2 * L₂ u) * L₂ u = -(L₂ v') / 2 := by
          field_simp
        rw [hcalc]; linarith
  obtain ⟨c, hc⟩ := proportional_of_ker_le L₁ L₂ h₁ hker
  have hcne : c ≠ 0 := by
    intro h; subst h
    exact h₂ (LinearMap.ext fun v => by simpa using hc v)
  refine ⟨c, ?_, hc⟩
  rcases lt_or_gt_of_ne hcne with hlt | hgt
  · exact hlt
  · exact absurd ⟨hu, by rw [hc u]; exact mul_pos hgt hu⟩ (hdisj u)

theorem Tri.mem_interior_of_cross_pos (T : Tri) {x : Plane} {m : Fin 3}
    (hm : T.basis.coord m x = 0) (hother : ∀ j, j ≠ m → 0 < T.basis.coord j x)
    {v : Plane} (hv : 0 < cross (T.leftDir (m + 1)) v) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ → x + ε • v ∈ interior T.carrier := by
  have hidx : (m + 1) + 2 = m := by fin_cases m <;> rfl
  set w : Plane := T.pts ((m + 1) + 1) - T.pts (m + 1) with hw
  
  have hcoord : ∀ ε : ℝ, T.basis.coord m (x + ε • v) * T.det = ε * cross w v := by
    intro ε
    have h1 := T.coord_mul_det (m + 1) (x + ε • v)
    have h2 := T.coord_mul_det (m + 1) x
    rw [hidx] at h1 h2
    rw [hm, zero_mul] at h2
    have hsplit : x + ε • v - T.pts (m + 1) = (x - T.pts (m + 1)) + ε • v := by abel
    rw [hsplit, cross_add_right, cross_smul_right, ← hw, ← h2, zero_add] at h1
    exact h1
  
  have hvne : v ≠ 0 := by rintro rfl; simp at hv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
  
  have hmpos : ∀ ε : ℝ, 0 < ε → 0 < T.basis.coord m (x + ε • v) := by
    intro ε hε
    have hdet := T.det_ne_zero
    rcases lt_or_gt_of_ne hdet with hneg | hpos
    · have hlv : T.leftDir (m + 1) = -w := by
        unfold Tri.leftDir; rw [if_neg (not_lt.mpr hneg.le), hw]; abel
      rw [hlv, cross_neg_left] at hv
      have hcw : cross w v < 0 := by linarith
      have := hcoord ε
      nlinarith [mul_pos hε (neg_pos.mpr hcw)]
    · have hlv : T.leftDir (m + 1) = w := by
        unfold Tri.leftDir; rw [if_pos hpos, hw]
      rw [hlv] at hv
      have := hcoord ε
      nlinarith [mul_pos hε hv]
  
  have hopen : IsOpen {y : Plane | ∀ j, j ≠ m → 0 < T.basis.coord j y} := by
    have heq : {y : Plane | ∀ j, j ≠ m → 0 < T.basis.coord j y}
        = ⋂ j : Fin 3, {y : Plane | j ≠ m → 0 < T.basis.coord j y} := by
      ext y; simp [Set.mem_iInter]
    rw [heq]
    refine isOpen_iInter_of_finite fun j => ?_
    by_cases hj : j = m
    · have : {y : Plane | j ≠ m → 0 < T.basis.coord j y} = Set.univ := by ext y; simp [hj]
      rw [this]; exact isOpen_univ
    · have : {y : Plane | j ≠ m → 0 < T.basis.coord j y} = {y | 0 < T.basis.coord j y} := by
        ext y; simp [hj]
      rw [this]
      exact isOpen_lt continuous_const (AffineMap.continuous_of_finiteDimensional _)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hother
  refine ⟨r / ‖v‖, div_pos hr hvpos, fun ε hε hlt => ?_⟩
  
  have hin : x + ε • v ∈ Metric.ball x r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : x + ε • v - x = ε • v := by abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    calc ε * ‖v‖ < (r / ‖v‖) * ‖v‖ := by
          exact mul_lt_mul_of_pos_right hlt hvpos
      _ = r := div_mul_cancel₀ r (ne_of_gt hvpos)
  have hallpos : ∀ j, 0 < T.basis.coord j (x + ε • v) := by
    intro j
    by_cases hj : j = m
    · rw [hj]; exact hmpos ε hε
    · exact hball hin j hj
  obtain ⟨ρ, hρ, hρsub⟩ := T.ball_subset_of_pos hallpos
  exact mem_interior.mpr ⟨Metric.ball (x + ε • v) ρ, hρsub, Metric.isOpen_ball,
    Metric.mem_ball_self hρ⟩

theorem Dissection.cross_disjoint_of_onEdge {N : ℕ} (D : Dissection N)
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) {x : Plane} {m₁ m₂ : Fin 3}
    (hm₁ : (D.tile i₁).basis.coord m₁ x = 0)
    (ho₁ : ∀ j, j ≠ m₁ → 0 < (D.tile i₁).basis.coord j x)
    (hm₂ : (D.tile i₂).basis.coord m₂ x = 0)
    (ho₂ : ∀ j, j ≠ m₂ → 0 < (D.tile i₂).basis.coord j x)
    (v : Plane) :
    ¬(0 < cross ((D.tile i₁).leftDir (m₁ + 1)) v
      ∧ 0 < cross ((D.tile i₂).leftDir (m₂ + 1)) v) := by
  rintro ⟨hv₁, hv₂⟩
  obtain ⟨ε₁, hε₁, h₁⟩ := (D.tile i₁).mem_interior_of_cross_pos hm₁ ho₁ hv₁
  obtain ⟨ε₂, hε₂, h₂⟩ := (D.tile i₂).mem_interior_of_cross_pos hm₂ ho₂ hv₂
  set ε := min ε₁ ε₂ / 2 with hεdef
  have hεpos : 0 < ε := by
    rw [hεdef]; exact half_pos (lt_min hε₁ hε₂)
  have hlt₁ : ε < ε₁ := by
    rw [hεdef]; have := min_le_left ε₁ ε₂; linarith
  have hlt₂ : ε < ε₂ := by
    rw [hεdef]; have := min_le_right ε₁ ε₂; linarith
  exact Set.disjoint_left.mp (D.interiors_disjoint hne)
    (h₁ ε hεpos hlt₁) (h₂ ε hεpos hlt₂)

noncomputable def crossL (u : Plane) : Plane →ₗ[ℝ] ℝ where
  toFun := cross u
  map_add' := cross_add_right u
  map_smul' := fun t v => cross_smul_right t u v

@[simp] theorem crossL_apply (u v : Plane) : crossL u v = cross u v := rfl

theorem eq_zero_of_cross_eq_zero {u : Plane} (h : ∀ v, cross u v = 0) : u = 0 := by
  have h0 : u 0 = 0 := by
    have := h (EuclideanSpace.single 1 (1 : ℝ)); simpa [cross] using this
  have h1 : u 1 = 0 := by
    have := h (EuclideanSpace.single 0 (1 : ℝ))
    simp [cross] at this
    linarith
  ext i; fin_cases i
  · simpa using h0
  · simpa using h1

theorem crossL_ne_zero {u : Plane} (hu : u ≠ 0) : crossL u ≠ 0 := by
  intro h
  exact hu (eq_zero_of_cross_eq_zero fun v => by
    have := LinearMap.congr_fun h v; simpa using this)

theorem Dissection.leftDir_antiparallel {N : ℕ} (D : Dissection N)
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) {x : Plane} {m₁ m₂ : Fin 3}
    (hm₁ : (D.tile i₁).basis.coord m₁ x = 0)
    (ho₁ : ∀ j, j ≠ m₁ → 0 < (D.tile i₁).basis.coord j x)
    (hm₂ : (D.tile i₂).basis.coord m₂ x = 0)
    (ho₂ : ∀ j, j ≠ m₂ → 0 < (D.tile i₂).basis.coord j x) :
    ∃ c : ℝ, c < 0 ∧ (D.tile i₂).leftDir (m₂ + 1) = c • (D.tile i₁).leftDir (m₁ + 1) := by
  obtain ⟨c, hcneg, hc⟩ := proportional_of_disjoint_pos
    (crossL ((D.tile i₁).leftDir (m₁ + 1))) (crossL ((D.tile i₂).leftDir (m₂ + 1)))
    (crossL_ne_zero ((D.tile i₁).leftDir_ne_zero _))
    (crossL_ne_zero ((D.tile i₂).leftDir_ne_zero _))
    (fun v => by
      simpa using D.cross_disjoint_of_onEdge hne hm₁ ho₁ hm₂ ho₂ v)
  refine ⟨c, hcneg, ?_⟩
  have hzero : ∀ v, cross ((D.tile i₂).leftDir (m₂ + 1) - c • (D.tile i₁).leftDir (m₁ + 1)) v = 0 := by
    intro v
    have h1 : cross ((D.tile i₂).leftDir (m₂ + 1)) v = c * cross ((D.tile i₁).leftDir (m₁ + 1)) v := by
      simpa using hc v
    simp only [cross, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    simp only [cross] at h1
    linarith [h1]
  exact sub_eq_zero.mp (eq_zero_of_cross_eq_zero hzero)

theorem exists_second_of_card_two {α : Type*} {s : Finset α} (h : s.card = 2) (a : α) :
    ∃ b ∈ s, b ≠ a :=
  Finset.exists_mem_ne (by omega) a

theorem Dissection.second_tile_at_edge_point {N : ℕ} (D : Dissection N) (hN : 0 < N) {x : Plane}
    (hxv : ∀ i k, x ≠ (D.tile i).pts k)
    {R : ℝ} (hR : 0 < R) (hRt : Metric.ball x R ⊆ D.target.carrier)
    {i₀ : Fin N} (hi₀ : OnEdge D x i₀) :
    ∃ i₁, i₁ ≠ i₀ ∧ OnEdge D x i₁ := by
  classical
  have hmem : i₀ ∈ Finset.univ.filter (fun i => OnEdge D x i) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
  have hcard := (D.two_tiles_at_edge_point hN hxv hR hRt ⟨i₀, hmem⟩).1
  obtain ⟨i₁, hi₁mem, hne⟩ := exists_second_of_card_two hcard i₀
  exact ⟨i₁, hne, (Finset.mem_filter.mp hi₁mem).2⟩

noncomputable def Dissection.dirSet {N : ℕ} (D : Dissection N) (d : Dir) : Set Plane :=
  (⋃ i : Fin N, ⋃ k : Fin 3, ⋃ (_ : (D.tile i).leftUnit k = d), (D.tile i).edge k)
    ∩ interior D.target.carrier

theorem Dissection.dirSet_subset_interior {N : ℕ} (D : Dissection N) (d : Dir) :
    D.dirSet d ⊆ interior D.target.carrier := Set.inter_subset_right

theorem Dissection.mem_dirSet {N : ℕ} (D : Dissection N) (d : Dir) {x : Plane}
    (hx : x ∈ D.dirSet d) :
    ∃ i k, (D.tile i).leftUnit k = d ∧ x ∈ (D.tile i).edge k := by
  obtain ⟨hu, -⟩ := hx
  simp only [Set.mem_iUnion] at hu
  obtain ⟨i, k, hik, hmem⟩ := hu
  exact ⟨i, k, hik, hmem⟩

def InteriorBalanced {Dir : Type*} (neg : Dir → Dir) (Lint : Dir → ℤ) : Prop :=
  ∀ d, Lint (neg d) = Lint d

theorem interiorBalanced_of_segments {Dir Seg : Type*} [Fintype Seg] [DecidableEq Dir]
    (neg : Dir → Dir) (hinv : Function.Involutive neg)
    (dirOf : Seg → Dir) (len : Seg → ℤ) (cov : Seg → Dir → ℤ)
    (hpos : ∀ σ, cov σ (dirOf σ) = len σ)
    (hneg : ∀ σ, cov σ (neg (dirOf σ)) = len σ)
    (hoff : ∀ σ d, d ≠ dirOf σ → d ≠ neg (dirOf σ) → cov σ d = 0) :
    InteriorBalanced neg (fun d => ∑ σ, cov σ d) := by
  intro d
  refine Finset.sum_congr rfl ?_
  intro σ _
  by_cases h1 : d = dirOf σ
  · subst h1; rw [hneg σ, hpos σ]
  · by_cases h2 : d = neg (dirOf σ)
    · subst h2; rw [hinv (dirOf σ), hpos σ, hneg σ]
    · 
      have hn1 : neg d ≠ dirOf σ := by
        intro h; exact h2 (by rw [← h, hinv d])
      have hn2 : neg d ≠ neg (dirOf σ) := by
        intro h; exact h1 (hinv.injective h)
      rw [hoff σ (neg d) hn1 hn2, hoff σ d h1 h2]

theorem Tri.edge_subset_carrier (T : Tri) (k : Fin 3) : T.edge k ⊆ T.carrier := by
  refine (convex_convexHull ℝ _).segment_subset ?_ ?_ <;>
    exact subset_convexHull ℝ _ ⟨_, rfl⟩

theorem Tri.coord_eq_zero_of_mem_edge (T : Tri) (k : Fin 3) {x : Plane} (hx : x ∈ T.edge k) :
    T.basis.coord (k + 2) x = 0 := by
  have hne1 : (k + 2) ≠ k := by fin_cases k <;> decide
  have hne2 : (k + 2) ≠ (k + 1) := by fin_cases k <;> decide
  have hconv : Convex ℝ ((T.basis.coord (k + 2)) ⁻¹' {(0 : ℝ)}) :=
    (convex_singleton (0 : ℝ)).affine_preimage _
  have hb : ∀ i : Fin 3, T.pts i = (T.basis : Fin 3 → Plane) i := fun _ => rfl
  refine hconv.segment_subset ?_ ?_ hx
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, hb, AffineBasis.coord_apply]
    simp [hne1]
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, hb, AffineBasis.coord_apply]
    simp [hne2]

theorem Tri.onEdge_data (T : Tri) {k : Fin 3} {x : Plane} (hx : x ∈ T.edge k)
    (hxv : ∀ m, x ≠ T.pts m) :
    T.basis.coord (k + 2) x = 0 ∧ ∀ j, j ≠ k + 2 → 0 < T.basis.coord j x := by
  refine ⟨T.coord_eq_zero_of_mem_edge k hx, fun j hj => ?_⟩
  have hnn : 0 ≤ T.basis.coord j x := by
    have := T.edge_subset_carrier k hx
    rw [T.carrier_eq_nonneg_coord] at this; exact this j
  refine lt_of_le_of_ne hnn (Ne.symm fun hzero => ?_)
  obtain ⟨m, hm⟩ := T.eq_vertex_of_two_coords_zero hj hzero (T.coord_eq_zero_of_mem_edge k hx)
  exact hxv m hm

theorem Tri.mem_edge_of_coord_zero (T : Tri) {m : Fin 3} {x : Plane}
    (hm : T.basis.coord m x = 0) (ho : ∀ j, j ≠ m → 0 < T.basis.coord j x) :
    x ∈ T.edge (m + 1) := by
  have hsum := T.basis.sum_coord_apply_eq_one x
  have hcomb := T.basis.linear_combination_coord_eq_self x
  have h1 : (m + 1) ≠ m := by fin_cases m <;> decide
  have h2 : (m + 2) ≠ m := by fin_cases m <;> decide
  refine ⟨T.basis.coord (m + 1) x, T.basis.coord (m + 1 + 1) x,
    (ho _ h1).le, ?_, ?_, ?_⟩
  · have : (m + 1 + 1) = m + 2 := by fin_cases m <;> rfl
    rw [this]; exact (ho _ h2).le
  · have hthree : ∀ c : Fin 3 → ℝ, ∑ i, c i = c m + c (m + 1) + c (m + 1 + 1) := by
      intro c; fin_cases m <;> simp [Fin.sum_univ_three] <;> ring
    rw [hthree] at hsum; rw [hm, zero_add] at hsum; exact hsum
  · have hthree : ∀ c : Fin 3 → Plane, ∑ i, c i = c m + c (m + 1) + c (m + 1 + 1) := by
      intro c; fin_cases m <;> simp [Fin.sum_univ_three] <;> abel
    rw [hthree] at hcomb
    have hba : ∀ i, T.basis i = T.pts i := fun _ => rfl
    simpa [hm, zero_smul, hba] using hcomb

theorem unit_smul_of_neg {u v : Plane} {c : ℝ} (hc : c < 0) (hu : u ≠ 0) (hv : v = c • u) :
    ‖v‖⁻¹ • v = -(‖u‖⁻¹ • u) := by
  have hun : (0 : ℝ) < ‖u‖ := norm_pos_iff.mpr hu
  have hcne : c ≠ 0 := ne_of_lt hc
  have hune : ‖u‖ ≠ 0 := ne_of_gt hun
  subst hv
  have hnv : ‖c • u‖ = -c * ‖u‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_neg hc]
  rw [hnv, smul_smul, ← neg_smul]
  congr 1
  field_simp

theorem Dissection.leftUnit_neg {N : ℕ} (D : Dissection N)
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) {x : Plane} {m₁ m₂ : Fin 3}
    (hm₁ : (D.tile i₁).basis.coord m₁ x = 0)
    (ho₁ : ∀ j, j ≠ m₁ → 0 < (D.tile i₁).basis.coord j x)
    (hm₂ : (D.tile i₂).basis.coord m₂ x = 0)
    (ho₂ : ∀ j, j ≠ m₂ → 0 < (D.tile i₂).basis.coord j x) :
    (D.tile i₂).leftUnit (m₂ + 1) = Dir.neg ((D.tile i₁).leftUnit (m₁ + 1)) := by
  obtain ⟨c, hcneg, hc⟩ := D.leftDir_antiparallel hne hm₁ ho₁ hm₂ ho₂
  apply Subtype.ext
  simpa [Tri.leftUnit, Dir.neg] using
    unit_smul_of_neg hcneg ((D.tile i₁).leftDir_ne_zero (m₁ + 1)) hc

def Dissection.vertexSet {N : ℕ} (D : Dissection N) : Set Plane :=
  ⋃ i : Fin N, ⋃ k : Fin 3, {(D.tile i).pts k}

theorem Dissection.vertexSet_finite {N : ℕ} (D : Dissection N) : D.vertexSet.Finite :=
  Set.finite_iUnion fun _ => Set.finite_iUnion fun _ => Set.finite_singleton _

theorem Dissection.notMem_vertexSet {N : ℕ} (D : Dissection N) {x : Plane}
    (hx : x ∉ D.vertexSet) : ∀ i k, x ≠ (D.tile i).pts k := by
  intro i k h
  exact hx (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨k, by simp [h]⟩⟩)

theorem Dissection.dirSet_sub {N : ℕ} (D : Dissection N) (hN : 0 < N) (d : Dir) :
    D.dirSet d \ D.vertexSet ⊆ D.dirSet (Dir.neg d) \ D.vertexSet := by
  rintro x ⟨hxd, hxv⟩
  refine ⟨?_, hxv⟩
  have hxint : x ∈ interior D.target.carrier := hxd.2
  obtain ⟨i₀, k₀, hk₀, hmem⟩ := D.mem_dirSet d hxd
  have hnv := D.notMem_vertexSet hxv
  obtain ⟨hz₀, hp₀⟩ := (D.tile i₀).onEdge_data hmem (hnv i₀)
  
  obtain ⟨R, hR, hRt⟩ := Metric.isOpen_iff.mp isOpen_interior x hxint
  have hRt' : Metric.ball x R ⊆ D.target.carrier := hRt.trans interior_subset
  
  obtain ⟨i₁, hne, hi₁⟩ := D.second_tile_at_edge_point hN hnv hR hRt' ⟨k₀ + 2, hz₀, hp₀⟩
  obtain ⟨m₁, hz₁, hp₁⟩ := hi₁
  have hkey := D.leftUnit_neg (Ne.symm hne) hz₀ hp₀ hz₁ hp₁
  have hshift : (k₀ + 2 + 1 : Fin 3) = k₀ := by fin_cases k₀ <;> rfl
  rw [hshift, hk₀] at hkey
  refine ⟨?_, hxint⟩
  exact Set.mem_iUnion.mpr ⟨i₁, Set.mem_iUnion.mpr ⟨m₁ + 1, Set.mem_iUnion.mpr
    ⟨hkey, (D.tile i₁).mem_edge_of_coord_zero hz₁ hp₁⟩⟩⟩

theorem Dissection.dirSet_horient {N : ℕ} (D : Dissection N) (hN : 0 < N) (d : Dir) :
    D.dirSet d \ D.vertexSet = D.dirSet (Dir.neg d) \ D.vertexSet := by
  refine Set.Subset.antisymm (D.dirSet_sub hN d) ?_
  have h := D.dirSet_sub hN (Dir.neg d)
  rwa [Dir.neg_involutive d] at h

theorem Dissection.g4_final {N : ℕ} (D : Dissection N) (hN : 0 < N) :
    InteriorBalancedReal Dir.neg
      (fun d => ((MeasureTheory.Measure.hausdorffMeasure 1 :
        MeasureTheory.Measure Plane) (D.dirSet d)).toReal) :=
  g4 D.dirSet D.vertexSet D.vertexSet_finite (D.dirSet_horient hN)

end Erdos634.Geometry
end PackMod_05_01

section PackMod_05_02
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSC

open Erdos634.LemmaS (saw)

noncomputable def sN (M x : ℕ) : ℂ := ((saw ((x : ℚ) / M) : ℚ) : ℂ)

theorem saw_add_nat (t : ℚ) (m : ℕ) : saw (t + m) = saw t := by
  unfold saw; rw [Int.fract_add_natCast]

theorem sN_mod (M x : ℕ) : sN M x = sN M ((HMod.hMod (x) (M))) := by
  unfold sN
  congr 1
  rcases Nat.eq_zero_or_pos M with h | h
  · subst h; simp
  · have hM : (M : ℚ) ≠ 0 := by exact_mod_cast h.ne'
    have hq : (x : ℚ) = (((HMod.hMod (x) (M)) : ℕ) : ℚ) + (M : ℚ) * ((x / M : ℕ) : ℚ) := by
      exact_mod_cast (Nat.mod_add_div x M).symm
    rw [hq, add_div, mul_div_cancel_left₀ _ hM, saw_add_nat]

theorem sN_mul {d : ℕ} (hd : 0 < d) (M y : ℕ) : sN (d * M) (d * y) = sN M y := by
  unfold sN
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  rw [mul_div_mul_left _ _ hd']

theorem sN_lt {M x : ℕ} (hx : x < M) :
    sN M x = if x = 0 then 0 else (x : ℂ) / M - 1 / 2 := by
  unfold sN saw
  have hM : (0 : ℚ) < M := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le x) hx)
  have hf : Int.fract ((x : ℚ) / M) = (x : ℚ) / M := by
    rw [Int.fract_eq_self]
    exact ⟨by positivity, (div_lt_one hM).mpr (by exact_mod_cast hx)⟩
  rw [hf]
  by_cases h0 : x = 0
  · subst h0; simp
  · have hne : (x : ℚ) / M ≠ 0 := div_ne_zero (by exact_mod_cast h0) hM.ne'
    rw [if_neg hne, if_neg h0]
    push_cast; ring

theorem sum_range_mul_block (G : ℕ → ℂ) (f k : ℕ) :
    ∑ x ∈ range (f * k), G x = ∑ t ∈ range k, ∑ y ∈ range f, G (f * t + y) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

theorem sum_range_cast_mul_two (m : ℕ) : (∑ t ∈ range m, (t : ℂ)) * 2 = m * ((m : ℂ) - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, add_mul, ih]; push_cast; ring

theorem dist {f k y : ℕ} (hk : 0 < k) (hy : y < f) :
    ∑ t ∈ range k, sN (f * k) (f * t + y) = sN f y := by
  have hf : 0 < f := lt_of_le_of_lt (Nat.zero_le y) hy
  have hlt : ∀ t ∈ range k, f * t + y < f * k := by
    intro t ht
    have := mem_range.1 ht
    calc f * t + y < f * t + f := by omega
      _ = f * (t + 1) := by ring
      _ ≤ f * k := Nat.mul_le_mul_left f this
  have hfC : (f : ℂ) ≠ 0 := by exact_mod_cast hf.ne'
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hS := sum_range_cast_mul_two k
  by_cases hy0 : y = 0
  · subst hy0
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [sum_range_succ']
    have hterm : ∀ t ∈ range k', sN (f * (k' + 1)) (f * (t + 1) + 0)
        = (t : ℂ) * (1 / ((k' : ℂ) + 1)) + (1 / ((k' : ℂ) + 1) - 1 / 2) := by
      intro t ht
      rw [sN_lt (hlt (t + 1) (by simp at ht ⊢; omega)), if_neg (by positivity)]
      have hk1 : (k' : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k')
      push_cast; field_simp; ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul,
      show f * 0 + 0 = 0 by simp, sN_lt (show 0 < f * (k' + 1) by positivity), if_pos rfl,
      sN_lt hy, if_pos rfl, add_zero]
    have hS' := sum_range_cast_mul_two k'
    have hk1 : (k' : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k')
    have : (∑ t ∈ range k', (t : ℂ)) = k' * ((k' : ℂ) - 1) / 2 := by
      rw [eq_div_iff (two_ne_zero)]; exact hS'
    rw [this]; field_simp; ring
  · have hterm : ∀ t ∈ range k, sN (f * k) (f * t + y)
        = (t : ℂ) * (1 / k) + ((y : ℂ) / (f * k) - 1 / 2) := by
      intro t ht
      rw [sN_lt (hlt t ht), if_neg (by omega)]
      push_cast; field_simp; ring
    rw [sum_congr rfl hterm, sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul,
      sN_lt hy, if_neg hy0]
    have : (∑ t ∈ range k, (t : ℂ)) = k * ((k : ℂ) - 1) / 2 := by
      rw [eq_div_iff (two_ne_zero)]; exact hS
    rw [this]; field_simp; ring

noncomputable def B {f : ℕ} [NeZero f] (ω : DirichletCharacter ℂ f) : ℂ :=
  ∑ y : ZMod f, ω y * ((saw ((y.val : ℚ) / f) : ℚ) : ℂ)

theorem sum_zmod_eq_range {f : ℕ} [NeZero f] (G : ZMod f → ℂ) :
    ∑ y : ZMod f, G y = ∑ i ∈ range f, G (i : ZMod f) := by
  refine Finset.sum_nbij' (fun y => y.val) (fun i => (i : ZMod f)) ?_ ?_ ?_ ?_ ?_
  · intro y _; simp [ZMod.val_lt]
  · intro i _; simp
  · intro y _; simp
  · intro i hi; simp [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.1 hi)]
  · intro y _; simp

theorem B_eq_range {f : ℕ} [NeZero f] (ω : DirichletCharacter ℂ f) :
    B ω = ∑ i ∈ range f, ω (i : ZMod f) * sN f i := by
  unfold B
  rw [sum_zmod_eq_range]
  refine sum_congr rfl (fun i hi => ?_)
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (mem_range.1 hi)]
  rfl

noncomputable def A {f : ℕ} (ω : DirichletCharacter ℂ f) (M : ℕ) : ℂ :=
  ∑ x ∈ range M, ω (x : ZMod f) * sN M x

theorem A_eq {f k : ℕ} [NeZero f] (ω : DirichletCharacter ℂ f) (hk : 0 < k) :
    A ω (f * k) = B ω := by
  unfold A
  rw [sum_range_mul_block, sum_comm, B_eq_range]
  refine sum_congr rfl (fun y hy => ?_)
  have hω : ∀ t, ω (((f * t + y : ℕ)) : ZMod f) = ω (y : ZMod f) := by
    intro t; push_cast; rw [ZMod.natCast_self, zero_mul, zero_add]
  simp_rw [hω, ← mul_sum]
  rw [dist hk (mem_range.1 hy)]

theorem prod_one_sub (P : Finset ℕ) (c : ℕ → ℂ) :
    ∏ ℓ ∈ P, (1 - c ℓ) = ∑ D ∈ P.powerset, (-1 : ℂ) ^ D.card * ∏ ℓ ∈ D, c ℓ := by
  have h := Finset.prod_add (fun ℓ => -c ℓ) (fun _ => (1 : ℂ)) P
  simp only [prod_const_one, mul_one] at h
  rw [show ∏ ℓ ∈ P, (1 - c ℓ) = ∏ ℓ ∈ P, (-c ℓ + 1) from prod_congr rfl (fun _ _ => by ring), h]
  refine sum_congr rfl (fun D _ => ?_)
  rw [show ∏ ℓ ∈ D, -c ℓ = ∏ ℓ ∈ D, ((-1) * c ℓ) from prod_congr rfl (fun _ _ => by ring),
    prod_mul_distrib, prod_const]

theorem prod_ind {D : Finset ℕ} (hD : ∀ ℓ ∈ D, ℓ.Prime) (x : ℕ) :
    ∏ ℓ ∈ D, (if ℓ ∣ x then (1 : ℂ) else 0) = if (∏ ℓ ∈ D, ℓ) ∣ x then 1 else 0 := by
  by_cases h : ∀ ℓ ∈ D, ℓ ∣ x
  · rw [prod_eq_one (fun ℓ hℓ => if_pos (h ℓ hℓ)), if_pos]
    exact Finset.prod_primes_dvd x (fun ℓ hℓ => (hD ℓ hℓ).prime) h
  · push Not at h
    obtain ⟨ℓ, hℓ, hn⟩ := h
    rw [prod_eq_zero hℓ (if_neg hn), if_neg]
    exact fun hd => hn (dvd_trans (dvd_prod_of_mem _ hℓ) hd)

theorem inner {f d M : ℕ} [NeZero f] (ω : DirichletCharacter ℂ f) (hd : 0 < d) (hdM : d ∣ M)
    (hcop : d.Coprime f) (hfM : f ∣ M) (hM : 0 < M) :
    ∑ x ∈ range M, (if d ∣ x then (1 : ℂ) else 0) * ω (x : ZMod f) * sN M x
      = ω (d : ZMod f) * B ω := by
  obtain ⟨M', rfl⟩ := hdM
  have hfM' : f ∣ M' := hcop.symm.dvd_of_dvd_mul_left hfM
  obtain ⟨k, rfl⟩ := hfM'
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp at hM
    · exact h
  rw [sum_range_mul_block]
  have hin : ∀ t ∈ range (f * k), ∑ r ∈ range d,
      (if d ∣ d * t + r then (1 : ℂ) else 0) * ω ((d * t + r : ℕ) : ZMod f) * sN (d * (f * k)) (d * t + r)
      = ω (d : ZMod f) * (ω (t : ZMod f) * sN (f * k) t) := by
    intro t _
    rw [Finset.sum_eq_single 0]
    · rw [add_zero, if_pos (dvd_mul_right d t), one_mul, sN_mul hd]
      push_cast; rw [map_mul]; ring
    · intro r hr hr0
      rw [if_neg, zero_mul, zero_mul]
      intro hdv
      have : d ∣ r := (Nat.dvd_add_right (dvd_mul_right d t)).mp hdv
      exact hr0 (Nat.eq_zero_of_dvd_of_lt this (mem_range.1 hr))
    · intro h; exact absurd (mem_range.2 hd) h
  rw [sum_congr rfl hin, ← mul_sum]
  change ω (d : ZMod f) * A ω (f * k) = _
  rw [A_eq ω hk]

def eulerPrimes (M f : ℕ) : Finset ℕ := M.primeFactors.filter (fun ℓ => ¬ ℓ ∣ f)

theorem T_eq {f M : ℕ} [NeZero f] (ω : DirichletCharacter ℂ f) (hfM : f ∣ M) (hM : 0 < M) :
    ∑ x ∈ range M, (if x.Coprime M then ω (x : ZMod f) else 0) * sN M x
      = B ω * ∏ ℓ ∈ eulerPrimes M f, (1 - ω (ℓ : ZMod f)) := by
  set P := eulerPrimes M f with hP
  have hPmem : ∀ ℓ ∈ P, ℓ.Prime ∧ ℓ ∣ M ∧ ¬ ℓ ∣ f := by
    intro ℓ hℓ
    obtain ⟨h1, h2⟩ := mem_filter.1 hℓ
    exact ⟨Nat.prime_of_mem_primeFactors h1, Nat.dvd_of_mem_primeFactors h1, h2⟩
  have key : ∀ x, (if x.Coprime M then ω (x : ZMod f) else 0)
      = (∏ ℓ ∈ P, (1 - if ℓ ∣ x then (1 : ℂ) else 0)) * ω (x : ZMod f) := by
    intro x
    by_cases hc : x.Coprime M
    · rw [if_pos hc, prod_eq_one, one_mul]
      intro ℓ hℓ
      obtain ⟨hp, hℓM, _⟩ := hPmem ℓ hℓ
      rw [if_neg, sub_zero]
      intro hdx
      have := Nat.dvd_gcd hdx hℓM
      rw [Nat.Coprime.gcd_eq_one hc] at this
      exact hp.not_dvd_one this
    · rw [if_neg hc]
      have hg : Nat.gcd x M ≠ 1 := hc
      have hp := Nat.minFac_prime hg
      have hℓx : (Nat.gcd x M).minFac ∣ x := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left x M)
      have hℓM : (Nat.gcd x M).minFac ∣ M := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right x M)
      by_cases hℓf : (Nat.gcd x M).minFac ∣ f
      · rw [MulChar.map_nonunit ω, mul_zero]
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        have := Nat.dvd_gcd hℓx hℓf
        rw [Nat.Coprime.gcd_eq_one hcop] at this
        exact hp.not_dvd_one this
      · rw [prod_eq_zero (i := (Nat.gcd x M).minFac), zero_mul]
        · exact mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp, hℓM, hM.ne'⟩, hℓf⟩
        · rw [if_pos hℓx, sub_self]
  have hDprops : ∀ D ∈ P.powerset, 0 < ∏ ℓ ∈ D, ℓ ∧ (∏ ℓ ∈ D, ℓ) ∣ M ∧ (∏ ℓ ∈ D, ℓ).Coprime f
      ∧ ∀ ℓ ∈ D, ℓ.Prime := by
    intro D hD
    have hsub := mem_powerset.1 hD
    have hpr : ∀ ℓ ∈ D, ℓ.Prime := fun ℓ hℓ => (hPmem ℓ (hsub hℓ)).1
    refine ⟨prod_pos (fun ℓ hℓ => (hpr ℓ hℓ).pos), ?_, ?_, hpr⟩
    · exact Finset.prod_primes_dvd M (fun ℓ hℓ => (hpr ℓ hℓ).prime)
        (fun ℓ hℓ => (hPmem ℓ (hsub hℓ)).2.1)
    · exact Nat.Coprime.prod_left (fun ℓ hℓ =>
        (Nat.Prime.coprime_iff_not_dvd (hpr ℓ hℓ)).2 (hPmem ℓ (hsub hℓ)).2.2)
  calc ∑ x ∈ range M, (if x.Coprime M then ω (x : ZMod f) else 0) * sN M x
      = ∑ x ∈ range M, ∑ D ∈ P.powerset, (-1 : ℂ) ^ D.card *
          ((if (∏ ℓ ∈ D, ℓ) ∣ x then (1 : ℂ) else 0) * ω (x : ZMod f) * sN M x) := by
        refine sum_congr rfl (fun x _ => ?_)
        rw [key, prod_one_sub, sum_mul, sum_mul]
        refine sum_congr rfl (fun D hD => ?_)
        rw [prod_ind (hDprops D hD).2.2.2]
        ring
    _ = ∑ D ∈ P.powerset, (-1 : ℂ) ^ D.card * ∑ x ∈ range M,
          (if (∏ ℓ ∈ D, ℓ) ∣ x then (1 : ℂ) else 0) * ω (x : ZMod f) * sN M x := by
        rw [sum_comm]
        refine sum_congr rfl (fun D _ => ?_)
        rw [mul_sum]
    _ = ∑ D ∈ P.powerset, (-1 : ℂ) ^ D.card * (ω ((∏ ℓ ∈ D, ℓ : ℕ) : ZMod f) * B ω) := by
        refine sum_congr rfl (fun D hD => ?_)
        obtain ⟨h1, h2, h3, _⟩ := hDprops D hD
        rw [inner ω h1 h2 h3 hfM hM]
    _ = B ω * ∏ ℓ ∈ P, (1 - ω (ℓ : ZMod f)) := by
        rw [prod_one_sub, mul_sum]
        refine sum_congr rfl (fun D _ => ?_)
        rw [Nat.cast_prod, map_prod]
        ring

theorem sum_units_eq_sum {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (F : ZMod M → ℂ) :
    ∑ u : (ZMod M)ˣ, χ u * F u = ∑ x : ZMod M, χ x * F x := by
  symm
  rw [← Finset.sum_subset (Finset.subset_univ
    (Finset.univ.map ⟨(Units.val : (ZMod M)ˣ → ZMod M), Units.val_injective⟩))]
  · rw [Finset.sum_map]; rfl
  · intro x _ hx
    have : ¬ IsUnit x := by
      rintro ⟨u, rfl⟩
      exact hx (by simp)
    rw [MulChar.map_nonunit χ this, zero_mul]

theorem sum_units_changeLevel {f M : ℕ} [NeZero f] [NeZero M] (ω : DirichletCharacter ℂ f)
    (hfM : f ∣ M) :
    ∑ u : (ZMod M)ˣ, DirichletCharacter.changeLevel hfM ω (u : ZMod M) * sN M (u : ZMod M).val
      = B ω * ∏ ℓ ∈ eulerPrimes M f, (1 - ω (ℓ : ZMod f)) := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  rw [sum_units_eq_sum (DirichletCharacter.changeLevel hfM ω) (fun x => sN M x.val),
    sum_zmod_eq_range, ← T_eq ω hfM hM]
  refine sum_congr rfl (fun i hi => ?_)
  have hi' := mem_range.1 hi
  simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hi']
  congr 1
  by_cases hc : i.Coprime M
  · rw [if_pos hc]
    have hu : IsUnit (i : ZMod M) := (ZMod.isUnit_iff_coprime i M).2 hc
    have := DirichletCharacter.changeLevel_eq_cast_of_dvd ω hfM hu.unit
    rw [IsUnit.unit_spec] at this
    rw [this, ZMod.cast_natCast hfM]
  · rw [if_neg hc]
    exact MulChar.map_nonunit _ (fun h => hc ((ZMod.isUnit_iff_coprime i M).1 h))

example : ∑ x ∈ range 6, (if x.Coprime 6 then (1 : DirichletCharacter ℂ 1) (x : ZMod 1) else 0) * sN 6 x
      = B (1 : DirichletCharacter ℂ 1) * ∏ ℓ ∈ eulerPrimes 6 1, (1 - (1 : DirichletCharacter ℂ 1) (ℓ : ZMod 1)) :=
  T_eq _ (one_dvd 6) (by norm_num)

end Erdos634.LemmaSC
end PackMod_05_02

section PackMod_05_03
namespace Erdos634.MarchCoords

noncomputable def dGB (f : ℝ) : ℝ := (1 - f ^ 2) / (2 * f)

noncomputable def dBG (f : ℝ) : ℝ := (3 * f ^ 2 - 1) / (2 * f)

noncomputable def h2 (f : ℝ) : ℝ := (f ^ 2 - 1) ^ 2 * (4 * f ^ 2 - 1) / (4 * f ^ 2)

theorem gb_left (f : ℝ) (hf : f ≠ 0) : dGB f ^ 2 + h2 f = (f ^ 2 - 1) ^ 2 := by
  unfold dGB h2; field_simp; ring

theorem gb_right (f : ℝ) (hf : f ≠ 0) : (dGB f - f) ^ 2 + h2 f = (f ^ 2) ^ 2 := by
  unfold dGB h2; field_simp; ring

theorem bg_left (f : ℝ) (hf : f ≠ 0) : dBG f ^ 2 + h2 f = (f ^ 2) ^ 2 := by
  unfold dBG h2; field_simp; ring

theorem bg_right (f : ℝ) (hf : f ≠ 0) : (dBG f - f) ^ 2 + h2 f = (f ^ 2 - 1) ^ 2 := by
  unfold dBG h2; field_simp; ring

theorem apex_height_common (f : ℝ) (hf : f ≠ 0) :
    (f ^ 2 - 1) ^ 2 - dGB f ^ 2 = (f ^ 2) ^ 2 - dBG f ^ 2 := by
  have h := gb_left f hf
  have h' := bg_left f hf
  linarith

theorem spacing_same (f t : ℝ) :
    ((t + f) + dGB f) - (t + dGB f) = f ∧ ((t + f) + dBG f) - (t + dBG f) = f := by
  constructor <;> ring

theorem spacing_gb_bg (f t : ℝ) (hf : f ≠ 0) :
    ((t + f) + dBG f) - (t + dGB f) = (3 * f ^ 2 - 1) / f := by
  unfold dGB dBG; field_simp; ring

theorem transition_not_a_side (f : ℤ) (hf : 2 ≤ f) :
    3 * f ^ 2 - 1 ≠ f * f ∧ 3 * f ^ 2 - 1 ≠ f * (f ^ 2 - 1) ∧ 3 * f ^ 2 - 1 ≠ f * f ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; nlinarith
  · intro h
    have hd : f ∣ 1 := ⟨3 * f + 1 - f ^ 2, by linarith [h]⟩
    have := Int.le_of_dvd one_pos hd; omega
  · intro h
    have hd : f ∣ 1 := ⟨3 * f - f ^ 2, by linarith [h]⟩
    have := Int.le_of_dvd one_pos hd; omega

theorem offsets_complementary (f : ℝ) (hf : f ≠ 0) : dGB f + dBG f = f := by
  unfold dGB dBG; field_simp; ring

theorem junction_to_apex_bg (f : ℝ) (hf : f ≠ 0) :
    (f - dBG f) ^ 2 + h2 f = (f ^ 2 - 1) ^ 2 := by
  have h : f - dBG f = dGB f := by
    have := offsets_complementary f hf; linarith
  rw [h]; exact gb_left f hf

theorem junction_to_apex_gb (f : ℝ) (hf : f ≠ 0) :
    (f - dGB f) ^ 2 + h2 f = (f ^ 2) ^ 2 := by
  have h : f - dGB f = dBG f := by
    have := offsets_complementary f hf; linarith
  rw [h]; exact bg_left f hf

theorem chirality_swaps_sides (f : ℝ) (hf : f ≠ 0) :
    ((f - dBG f) ^ 2 + h2 f = (f ^ 2 - 1) ^ 2 ∧ dBG f ^ 2 + h2 f = (f ^ 2) ^ 2)
    ∧ ((f - dGB f) ^ 2 + h2 f = (f ^ 2) ^ 2 ∧ dGB f ^ 2 + h2 f = (f ^ 2 - 1) ^ 2) :=
  ⟨⟨junction_to_apex_bg f hf, bg_left f hf⟩, ⟨junction_to_apex_gb f hf, gb_left f hf⟩⟩

theorem filler_congruent_bg (f : ℝ) (hf : f ≠ 0) :
    ({(f - dBG f) ^ 2 + h2 f, dBG f ^ 2 + h2 f, f ^ 2} : Multiset ℝ)
      = {(f ^ 2 - 1) ^ 2, (f ^ 2) ^ 2, f ^ 2} := by
  rw [junction_to_apex_bg f hf, bg_left f hf]

theorem filler_congruent_gb (f : ℝ) (hf : f ≠ 0) :
    ({(f - dGB f) ^ 2 + h2 f, dGB f ^ 2 + h2 f, f ^ 2} : Multiset ℝ)
      = {(f ^ 2) ^ 2, (f ^ 2 - 1) ^ 2, f ^ 2} := by
  rw [junction_to_apex_gb f hf, gb_left f hf]

theorem filler_forced (f : ℝ) (hf : f ≠ 0) :
    ({(f - dBG f) ^ 2 + h2 f, dBG f ^ 2 + h2 f, f ^ 2} : Multiset ℝ)
      = ({(f ^ 2 - 1) ^ 2, (f ^ 2) ^ 2, f ^ 2} : Multiset ℝ)
    ∧ ({(f - dGB f) ^ 2 + h2 f, dGB f ^ 2 + h2 f, f ^ 2} : Multiset ℝ)
      = ({(f ^ 2 - 1) ^ 2, (f ^ 2) ^ 2, f ^ 2} : Multiset ℝ) := by
  refine ⟨filler_congruent_bg f hf, ?_⟩
  rw [filler_congruent_gb f hf]
  exact Multiset.cons_swap _ _ _

theorem derived_run_shift (f : ℝ) (hf : f ≠ 0) : dBG f - dGB f = 2 * f - 1 / f := by
  unfold dGB dBG; field_simp; ring

theorem derived_shift_defect (f : ℝ) (hf : f ≠ 0) :
    2 * f - (dBG f - dGB f) = 1 / f := by
  rw [derived_run_shift f hf]; ring

theorem defect_scales_to_one (f : ℝ) (hf : f ≠ 0) :
    f * (2 * f - (dBG f - dGB f)) = 1 := by
  rw [derived_shift_defect f hf]; field_simp

theorem spacing_bg_gb (f t : ℝ) (hf : f ≠ 0) :
    ((t + f) + dGB f) - (t + dBG f) = (1 - f ^ 2) / f := by
  unfold dGB dBG; field_simp; ring

theorem bg_gb_not_a_side (f : ℤ) (hf : 2 ≤ f) :
    f ^ 2 - 1 ≠ f * f ∧ f ^ 2 - 1 ≠ f * (f ^ 2 - 1) ∧ f ^ 2 - 1 ≠ f * f ^ 2 := by
  refine ⟨?_, ?_, by intro h; nlinarith⟩
  · intro h; rw [show f * f = f ^ 2 by ring] at h; omega
  · intro h
    have hd : f ∣ 1 := ⟨f + 1 - f ^ 2, by linarith [h]⟩
    have := Int.le_of_dvd one_pos hd; omega

theorem model_matches_trace_f12 :
    dBG 12 = 431 / 24 ∧ h2 12 = (143 : ℝ) ^ 2 * 575 / 576 ∧ (4 : ℝ) * 12 ^ 2 - 1 = 575 := by
  refine ⟨?_, ?_, by norm_num⟩
  · unfold dBG; norm_num
  · unfold h2; norm_num

theorem second_apex_f12 : (12 : ℝ) + dBG 12 = 719 / 24 := by unfold dBG; norm_num

structure Config where
  
  t : ℝ
  
  f : ℝ

namespace Config
variable (C : Config)

def junctionX : ℝ := C.t + C.f

noncomputable def apex1X : ℝ := C.t + dBG C.f

noncomputable def apex2X : ℝ := C.t + C.f + dBG C.f

def next : Config := ⟨C.t + C.f, C.f⟩

theorem next_junction : (C.next).junctionX = C.junctionX + C.f := by
  unfold next junctionX; ring

theorem shared_apex : (C.next).apex1X = C.apex2X := by
  unfold next apex1X apex2X; ring

theorem next_is_translate :
    (C.next).junctionX = C.junctionX + C.f ∧
    (C.next).apex1X = C.apex1X + C.f ∧
    (C.next).apex2X = C.apex2X + C.f := by
  refine ⟨C.next_junction, ?_, ?_⟩
  · simp only [next, apex1X]; ring
  · simp only [next, apex2X]; ring

theorem next_next_junction : (C.next.next).junctionX = C.junctionX + 2 * C.f := by
  unfold next junctionX; ring

end Config

theorem bg_then_gb_straddles (f : ℝ) (hf : 1 < f) :
    0 < dBG f - f ∧ dGB f < 0 ∧ 0 < h2 f := by
  have hf0 : 0 < f := lt_trans zero_lt_one hf
  have hsq : (0:ℝ) < f ^ 2 - 1 := by nlinarith
  have h4 : (0:ℝ) < 4 * f ^ 2 - 1 := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have hrw : dBG f - f = (f ^ 2 - 1) / (2 * f) := by unfold dBG; field_simp; ring
    rw [hrw]; positivity
  · unfold dGB; apply div_neg_of_neg_of_pos <;> nlinarith
  · unfold h2
    have : (0:ℝ) < (f ^ 2 - 1) ^ 2 * (4 * f ^ 2 - 1) := by positivity
    apply div_pos this; positivity

theorem gb_then_bg_separates (f : ℝ) (hf : 1 < f) :
    dGB f - f < 0 ∧ 0 < dBG f := by
  have hf0 : 0 < f := lt_trans zero_lt_one hf
  constructor
  · unfold dGB; have : (1 - f ^ 2) / (2 * f) < 0 := by
      apply div_neg_of_neg_of_pos <;> nlinarith
    linarith
  · unfold dBG; apply div_pos <;> nlinarith

theorem transition_asymmetric (f : ℝ) (hf : 1 < f) :
    (0 < dBG f - f ∧ dGB f < 0) ∧ ¬ (0 < dGB f - f ∧ dBG f < 0) := by
  refine ⟨⟨(bg_then_gb_straddles f hf).1, (bg_then_gb_straddles f hf).2.1⟩, ?_⟩
  rintro ⟨h1, -⟩
  exact absurd h1 (not_lt.mpr (le_of_lt (gb_then_bg_separates f hf).1))

theorem vertical_in_bg_gb_wedges (f h : ℝ) (hf : 1 < f) (hh : 0 < h) :
    (∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α * (-f) + β * (dBG f - f) = 0 ∧ β * h = 1)
    ∧ (∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α * f + β * (dGB f) = 0 ∧ β * h = 1) := by
  have hf0 : 0 < f := lt_trans zero_lt_one hf
  have hb := (bg_then_gb_straddles f hf).1      
  have hg := (bg_then_gb_straddles f hf).2.1    
  constructor
  · refine ⟨(dBG f - f) / (f * h), 1 / h,
      div_pos hb (by positivity), by positivity, ?_, by field_simp⟩
    field_simp
    ring
  · refine ⟨-(dGB f) / (f * h), 1 / h,
      div_pos (neg_pos.mpr hg) (by positivity), by positivity, ?_, by field_simp⟩
    field_simp
    ring

theorem vertical_not_in_gb_wedge (f h : ℝ) (hf : 1 < f) (hh : 0 < h) :
    ¬ ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α * (-f) + β * (dGB f - f) = 0 ∧ β * h = 1 := by
  rintro ⟨α, β, hα, hβ, hzero, -⟩
  have hf0 : 0 < f := lt_trans zero_lt_one hf
  have hg : dGB f - f < 0 := by
    have := (gb_then_bg_separates f hf).1; linarith
  nlinarith [mul_pos hα hf0, mul_pos hβ (neg_pos.mpr hg)]

noncomputable def dB1 (e f : ℝ) : ℝ := -(e ^ 2) / 2

noncomputable def dB2 (e f : ℝ) : ℝ := f ^ 2 - e ^ 2 / 2

noncomputable def hB2 (e f : ℝ) : ℝ := e ^ 2 * (4 * f ^ 2 - e ^ 2) / 4

theorem dB_complementary (e f : ℝ) : dB1 e f + dB2 e f = f ^ 2 - e ^ 2 := by
  unfold dB1 dB2; ring

theorem b1_left (e f : ℝ) : dB1 e f ^ 2 + hB2 e f = (e * f) ^ 2 := by
  unfold dB1 hB2; ring

theorem b1_right (e f : ℝ) :
    (dB1 e f - (f ^ 2 - e ^ 2)) ^ 2 + hB2 e f = (f ^ 2) ^ 2 := by
  unfold dB1 hB2; ring

theorem b2_left (e f : ℝ) : dB2 e f ^ 2 + hB2 e f = (f ^ 2) ^ 2 := by
  unfold dB2 hB2; ring

theorem b2_right (e f : ℝ) :
    (dB2 e f - (f ^ 2 - e ^ 2)) ^ 2 + hB2 e f = (e * f) ^ 2 := by
  unfold dB2 hB2; ring

theorem b_apex_height_common (e f : ℝ) :
    (e * f) ^ 2 - dB1 e f ^ 2 = (f ^ 2) ^ 2 - dB2 e f ^ 2 := by
  have h1 := b1_left e f
  have h2 := b2_left e f
  linarith

theorem model_matches_e2b8_N83 :
    dB1 5 6 = -(25 : ℝ) / 2 ∧ hB2 5 6 = (743.75 : ℝ) ∧ (4 : ℝ) * 6 ^ 2 - 5 ^ 2 = 119 := by
  refine ⟨?_, ?_, by norm_num⟩
  · unfold dB1; norm_num
  · unfold hB2; norm_num

noncomputable def bApexX (t e f : ℝ) (orient1 : Bool) : ℝ :=
  t + if orient1 then dB1 e f else dB2 e f

theorem overhang_position_independent (t₁ t₂ e f : ℝ) (orient : Bool) :
    bApexX t₂ e f orient - t₂ = bApexX t₁ e f orient - t₁ := by
  unfold bApexX; cases orient <;> ring

theorem crossedB_straddles (e f : ℝ) (he : 0 < e) (hef : e < f) :
    0 < dB2 e f - (f ^ 2 - e ^ 2) ∧ dB1 e f < 0 ∧ 0 < hB2 e f := by
  refine ⟨?_, ?_, ?_⟩
  · unfold dB2; nlinarith
  · unfold dB1; nlinarith
  · unfold hB2
    have h4 : (0:ℝ) < 4 * f ^ 2 - e ^ 2 := by nlinarith
    have hesq : (0:ℝ) < e ^ 2 := by positivity
    positivity

theorem vertical_in_crossedB_wedges (e f h : ℝ) (he : 0 < e) (hef : e < f) (hh : 0 < h) :
    (∃ α β : ℝ, 0 < α ∧ 0 < β ∧
        α * (-(f ^ 2 - e ^ 2)) + β * (dB2 e f - (f ^ 2 - e ^ 2)) = 0 ∧ β * h = 1)
    ∧ (∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α * (f ^ 2 - e ^ 2) + β * (dB1 e f) = 0 ∧ β * h = 1) := by
  have hb : 0 < f ^ 2 - e ^ 2 := by nlinarith
  have hs := crossedB_straddles e f he hef
  have hpos : 0 < dB2 e f - (f ^ 2 - e ^ 2) := hs.1
  have hneg : dB1 e f < 0 := hs.2.1
  constructor
  · refine ⟨(dB2 e f - (f ^ 2 - e ^ 2)) / ((f ^ 2 - e ^ 2) * h), 1 / h,
      div_pos hpos (by positivity), by positivity, ?_, by field_simp⟩
    field_simp; ring
  · refine ⟨-(dB1 e f) / ((f ^ 2 - e ^ 2) * h), 1 / h,
      div_pos (neg_pos.mpr hneg) (by positivity), by positivity, ?_, by field_simp⟩
    field_simp; ring

theorem vertical_not_in_sameB_wedge (e f h : ℝ) (he : 0 < e) (hef : e < f) (hh : 0 < h) :
    ¬ ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ α * (f ^ 2 - e ^ 2) + β * (dB2 e f) = 0 ∧ β * h = 1 := by
  rintro ⟨α, β, hα, hβ, hzero, -⟩
  have hb : 0 < f ^ 2 - e ^ 2 := by nlinarith
  have hd2 : 0 < dB2 e f := by unfold dB2; nlinarith
  nlinarith [mul_pos hα hb, mul_pos hβ hd2]

end Erdos634.MarchCoords
end PackMod_05_03

section PackMod_05_04
namespace Erdos634.Geometry.CaseA.LemmaV

open Complex NumberField

noncomputable def zeta (n : ℕ) : ℂ := Complex.exp (2 * Real.pi * I / (4 * n : ℕ))

theorem zeta_prim {n : ℕ} (hn : 0 < n) : IsPrimitiveRoot (zeta n) (4 * n) :=
  Complex.isPrimitiveRoot_exp (4 * n) (by omega)

theorem zeta_pow (n k : ℕ) : zeta n ^ k = Complex.exp (k * (2 * Real.pi * I / (4 * n : ℕ))) := by
  rw [zeta, ← Complex.exp_nat_mul]

theorem zeta_pow_n {n : ℕ} (hn : 0 < n) : zeta n ^ n = I := by
  rw [zeta_pow]
  have : (n : ℂ) * (2 * Real.pi * I / (4 * n : ℕ)) = (Real.pi / 2 : ℝ) * I := by
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    push_cast; field_simp; ring
  rw [this, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

theorem zeta_pow_two_mul {n : ℕ} (hn : 0 < n) (j : ℕ) :
    zeta n ^ (2 * j) = Complex.exp (((j : ℝ) * Real.pi / n : ℝ) * I) := by
  rw [zeta_pow]; congr 1
  have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast; field_simp; ring

theorem two_sin_eq {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : 2 * j ≤ 4 * n) :
    ((2 * Real.sin ((j : ℝ) * Real.pi / n) : ℝ) : ℂ)
      = zeta n ^ (3 * n) * zeta n ^ (4 * n - 2 * j) * (zeta n ^ (4 * j) - 1) := by
  set θ : ℝ := (j : ℝ) * Real.pi / n
  have hE := zeta_pow_two_mul hn j
  have h1 : zeta n ^ (4 * n - 2 * j) * zeta n ^ (2 * j) = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hj]; exact (zeta_prim hn).pow_eq_one
  have hinv : zeta n ^ (4 * n - 2 * j) = Complex.exp (-(θ : ℂ) * I) := by
    have h2 : Complex.exp (-(θ : ℂ) * I) * Complex.exp ((θ : ℂ) * I) = 1 := by
      rw [← Complex.exp_add]; simp
    rw [hE] at h1
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) (h1.trans h2.symm)
  have h3n : zeta n ^ (3 * n) = -I := by
    rw [mul_comm, pow_mul, zeta_pow_n hn]; simp [pow_three, Complex.I_mul_I]
  have h4j : zeta n ^ (4 * j) = Complex.exp ((θ : ℂ) * I) ^ 2 := by
    rw [← hE, ← pow_mul]; ring_nf
  rw [h3n, hinv, h4j]
  push_cast
  rw [Complex.sin]
  have h2 : Complex.exp (-(θ : ℂ) * I) * Complex.exp ((θ : ℂ) * I) = 1 := by
    rw [← Complex.exp_add]; simp
  linear_combination (I * Complex.exp ((θ : ℂ) * I)) * h2

section Field

variable {n : ℕ} [NeZero n]

noncomputable abbrev Kf (n : ℕ) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {zeta n}

instance : NeZero (4 * n) := ⟨by have := NeZero.ne n; omega⟩

instance cyc : IsCyclotomicExtension {4 * n} ℚ (Kf n) := by
  have hζ := zeta_prim (Nat.pos_of_ne_zero (NeZero.ne n))
  change IsCyclotomicExtension {4 * n} ℚ (Kf n).toSubalgebra
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
    ((hζ.isIntegral (by have := NeZero.ne n; omega)).tower_top.isAlgebraic)]
  exact hζ.adjoin_isCyclotomicExtension ℚ

instance nf : NumberField (Kf n) := IsCyclotomicExtension.numberField {4 * n} ℚ (Kf n)

theorem zetaK_prim : IsPrimitiveRoot (⟨zeta n, IntermediateField.mem_adjoin_simple_self ℚ _⟩ :
    Kf n) (4 * n) := by
  have hζ := zeta_prim (Nat.pos_of_ne_zero (NeZero.ne n))
  exact (IsPrimitiveRoot.coe_submonoidClass_iff).mp hζ

noncomputable def z (n : ℕ) [NeZero n] : 𝓞 (Kf n) := (zetaK_prim (n := n)).toInteger

noncomputable def φ (n : ℕ) : 𝓞 (Kf n) →+* ℂ :=
  (algebraMap (Kf n) ℂ).comp (algebraMap (𝓞 (Kf n)) (Kf n))

omit [NeZero n] in
theorem φ_inj : Function.Injective (φ n) :=
  (algebraMap (Kf n) ℂ).injective.comp RingOfIntegers.coe_injective

theorem φ_z : φ n (z n) = zeta n := rfl

noncomputable def Sint (n : ℕ) [NeZero n] (j : ℕ) : 𝓞 (Kf n) :=
  z n ^ (3 * n) * z n ^ (4 * n - 2 * j) * (z n ^ (4 * j) - 1)

theorem φ_Sint {j : ℕ} (hj : 2 * j ≤ 4 * n) :
    φ n (Sint n j) = ((2 * Real.sin ((j : ℝ) * Real.pi / n) : ℝ) : ℂ) := by
  rw [two_sin_eq (Nat.pos_of_ne_zero (NeZero.ne n)) hj, Sint]
  simp [map_mul, map_pow, map_sub, φ_z]

theorem Sint_lunit {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓn : ¬ ℓ ∣ n) {j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    LUnit ℓ (Sint n j) := by
  have hz : IsPrimitiveRoot (z n) (4 * n) := (zetaK_prim (n := n)).toInteger_isPrimitiveRoot
  have hzu : IsUnit (z n) := hz.isUnit (by have := NeZero.ne n; omega)
  have hω : (z n ^ (4 * j)) ^ n = 1 := by
    rw [← pow_mul, show 4 * j * n = (4 * n) * j by ring, pow_mul, hz.pow_eq_one, one_pow]
  have hω1 : z n ^ (4 * j) ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have h1 := LUnit.one_sub hω hω1 hℓn
  have h2 : z n ^ (4 * j) - 1 = (-1) * (1 - z n ^ (4 * j)) := by ring
  rw [Sint, h2]
  refine ((LUnit.of_isUnit hℓ ((hzu.pow _).mul (hzu.pow _))).mul hℓ
    ((LUnit.of_isUnit hℓ isUnit_one.neg).mul hℓ h1))

end Field

theorem even_of_sine_identity {n : ℕ} (hn : 0 < n) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ¬ ℓ ∣ 2 * n)
    {N : ℕ} (hN : N ≠ 0) (a : Fin 3 → ℕ) (ha0 : ∀ k, 0 < a k) (han : ∀ k, a k < n)
    (b : Fin 3 → ℕ) (hb0 : ∀ k, 0 < b k) (hbn : ∀ k, b k < n) (c : Fin 3 → ℕ)
    (h : (N : ℝ) * Real.sin (a 0 * Real.pi / n) * Real.sin (a 1 * Real.pi / n) *
        Real.sin (a 2 * Real.pi / n) * Real.sin (b 0 * Real.pi / n)
      = (∑ k, (c k : ℝ) * Real.sin (a k * Real.pi / n)) ^ 2 *
        Real.sin (b 1 * Real.pi / n) * Real.sin (b 2 * Real.pi / n)) :
    Even (multiplicity ℓ N) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓn : ¬ ℓ ∣ n := fun hd => hℓ2 (dvd_mul_of_dvd_right hd 2)
  have hℓ4n : ¬ ℓ ∣ 4 * n := by
    intro hd
    rcases (Nat.Prime.dvd_mul hℓ).mp hd with h4 | h4
    · have : ℓ ∣ 2 * 2 := h4
      rcases (Nat.Prime.dvd_mul hℓ).mp this with h2 | h2 <;>
        exact hℓ2 (dvd_mul_of_dvd_left h2 n)
    · exact hℓn h4
  have hle : ∀ j, j < n → 2 * j ≤ 4 * n := fun j hj => by omega
  apply even_padicValNat (K := Kf n) (m := 4 * n) hℓ4n hN
    (A := Sint n (a 0) * Sint n (a 1) * Sint n (a 2) * Sint n (b 0))
    (B := Sint n (b 1) * Sint n (b 2)) (Y := ∑ k, ((c k : ℤ) : 𝓞 (Kf n)) * Sint n (a k))
  · exact (((Sint_lunit hℓ hℓn (ha0 0) (han 0)).mul hℓ (Sint_lunit hℓ hℓn (ha0 1) (han 1))).mul hℓ
      (Sint_lunit hℓ hℓn (ha0 2) (han 2))).mul hℓ (Sint_lunit hℓ hℓn (hb0 0) (hbn 0))
  · exact (Sint_lunit hℓ hℓn (hb0 1) (hbn 1)).mul hℓ (Sint_lunit hℓ hℓn (hb0 2) (hbn 2))
  · apply φ_inj
    simp only [map_mul, map_pow, map_sum, map_intCast]
    rw [φ_Sint (hle _ (han 0)), φ_Sint (hle _ (han 1)), φ_Sint (hle _ (han 2)),
      φ_Sint (hle _ (hbn 0)), φ_Sint (hle _ (hbn 1)), φ_Sint (hle _ (hbn 2))]
    simp only [Fin.sum_univ_three] at h ⊢
    rw [φ_Sint (hle _ (han 0)), φ_Sint (hle _ (han 1)), φ_Sint (hle _ (han 2))]
    have h' := congrArg (fun x : ℝ => ((16 * x : ℝ) : ℂ)) h
    push_cast at h' ⊢
    linear_combination h'

example : Even (multiplicity 5 4) :=
  even_of_sine_identity (n := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ![1, 1, 1] (by decide) (by decide) ![1, 1, 1] (by decide) (by decide) ![2, 0, 0]
    (by simp [Fin.sum_univ_three]; ring)

end Erdos634.Geometry.CaseA.LemmaV
end PackMod_05_04

section PackMod_05_05
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSR

open Erdos634.LemmaS

theorem class_zero {M : Type*} [AddCommGroup M] [Module ℚ M] (I : Finset (Fin 3)) (a : Fin 3 → ℕ)
    (e : Fin 3 → ℚ) (hcl : ∀ j ∈ I, ∑ k ∈ I.filter (fun k => a k = a j), e k = 0)
    (w : Fin 3 → M) (hw : ∀ j k, a j = a k → w j = w k) :
    ∑ j ∈ I, e j • w j = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem a hx)]
  refine sum_eq_zero (fun v hv => ?_)
  obtain ⟨j0, hj0, rfl⟩ := mem_image.1 hv
  rw [sum_congr rfl (fun j hj => by rw [hw j j0 (mem_filter.1 hj).2]), ← sum_smul, hcl j0 hj0,
    zero_smul]

theorem saw_eq_zero_imp {n m : ℕ} (hm : 0 < m) (hmn : m < n) (h : saw ((m : ℚ) / n) = 0) :
    2 * m = n := by
  unfold saw at h
  have hn : (0 : ℚ) < n := by exact_mod_cast (lt_trans hm hmn)
  have hf : Int.fract ((m : ℚ) / n) = (m : ℚ) / n := by
    rw [Int.fract_eq_self]
    exact ⟨by positivity, (div_lt_one hn).mpr (by exact_mod_cast hmn)⟩
  have hne : (m : ℚ) / n ≠ 0 := div_ne_zero (by exact_mod_cast hm.ne') hn.ne'
  rw [hf, if_neg hne] at h
  have : (2 * m : ℚ) = n := by field_simp at h; linarith
  exact_mod_cast this

theorem lemmaR {n p : ℕ} (a : Fin 3 → ℕ) (hpos : ∀ i, 0 < a i) (hsum : ∑ i, a i = n)
    (hgcd : Nat.gcd (a 0) (Nat.gcd (a 1) (a 2)) = 1) (hp : p.Prime) (hpn : p ∣ n)
    (hP : ∀ e ∈ relSpace n a, ∀ j, ¬ p ∣ a j →
      ∑ k ∈ (univ.filter (fun k => ¬ p ∣ a k)).filter (fun k => a k = a j), e k = 0) :
    relSpace n a = trivSpace n a := by
  classical
  refine le_antisymm ?_ (trivSpace_le n a)
  intro e he
  set I := univ.filter (fun j : Fin 3 => ¬ p ∣ a j) with hI
  have hcl : ∀ j ∈ I, ∑ k ∈ I.filter (fun k => a k = a j), e k = 0 :=
    fun j hj => hP e he j (mem_filter.1 hj).2
  have hs3 : a 0 + a 1 + a 2 = n := by simpa [Fin.sum_univ_three] using hsum
  have hlt : ∀ i, a i < n := by
    intro i; have := hpos 0; have := hpos 1; have := hpos 2
    fin_cases i <;> simp <;> omega
  
  have hatmost : ∀ l l', l ∉ I → l' ∉ I → l = l' := by
    intro l l' hl hl'
    by_contra hne
    have hl1 : p ∣ a l := by simpa [hI] using hl
    have hl2 : p ∣ a l' := by simpa [hI] using hl'
    have hall : ∀ i, p ∣ a i := by
      intro i
      by_cases h1 : i = l
      · rw [h1]; exact hl1
      by_cases h2 : i = l'
      · rw [h2]; exact hl2
      have huniv : ({l, l', i} : Finset (Fin 3)) = univ := by
        apply Finset.eq_univ_of_card
        rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        all_goals first
          | rfl
          | (simp only [mem_insert, mem_singleton, not_or]
             (try constructor) <;> intro h <;> subst h <;> simp_all)
      have hsum' : a l + a l' + a i = n := by
        rw [← hsum, ← huniv, sum_insert, sum_insert, sum_singleton]
        · ring
        all_goals first
          | rfl
          | (simp only [mem_insert, mem_singleton, not_or]
             (try constructor) <;> intro h <;> subst h <;> simp_all)
      have : p ∣ a l + a l' + a i := hsum' ▸ hpn
      exact (Nat.dvd_add_right (dvd_add hl1 hl2)).1 this
    have : p ∣ Nat.gcd (a 0) (Nat.gcd (a 1) (a 2)) :=
      Nat.dvd_gcd (hall 0) (Nat.dvd_gcd (hall 1) (hall 2))
    rw [hgcd] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  
  let repv : ℕ → Fin 3 := fun v =>
    if h : (I.filter (fun m => a m = v)).Nonempty then (I.filter (fun m => a m = v)).min' h else 0
  have hrep : ∀ j ∈ I, repv (a j) ∈ I ∧ a (repv (a j)) = a j := by
    intro j hj
    have hne : (I.filter (fun m => a m = a j)).Nonempty := ⟨j, mem_filter.2 ⟨hj, rfl⟩⟩
    have := min'_mem _ hne
    simp only [repv, dif_pos hne]
    exact mem_filter.1 this
  
  have hdec : e = ∑ j ∈ I, e j • ((Pi.single j 1 : Fin 3 → ℚ) - Pi.single (repv (a j)) 1)
      + ∑ j ∈ I, e j • (Pi.single (repv (a j)) 1 : Fin 3 → ℚ)
      + ∑ j ∈ univ.filter (fun j => ¬ ¬ p ∣ a j), e j • (Pi.single j 1 : Fin 3 → ℚ) := by
    rw [← sum_add_distrib]
    simp only [smul_sub, sub_add_cancel]
    rw [hI, sum_filter_add_sum_filter_not]
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have hmid : ∑ j ∈ I, e j • (Pi.single (repv (a j)) 1 : Fin 3 → ℚ) = 0 :=
    class_zero I a e hcl (fun j => (Pi.single (repv (a j)) 1 : Fin 3 → ℚ))
      (fun j k hjk => by simp only [hjk])
  rw [hdec, hmid, add_zero]
  refine Submodule.add_mem _ (Submodule.sum_mem _ (fun j hj => ?_)) (Submodule.sum_mem _ (fun j hj => ?_))
  · 
    obtain ⟨_, hra⟩ := hrep j hj
    by_cases hjr : j = repv (a j)
    · rw [← hjr, sub_self, smul_zero]; exact Submodule.zero_mem _
    · exact pair_mem hjr hra.symm (e j)
  · 
    have hjI : j ∉ I := by simpa [hI] using hj
    have hsing : univ.filter (fun m : Fin 3 => ¬ ¬ p ∣ a m) = {j} := by
      rw [eq_singleton_iff_unique_mem]
      exact ⟨hj, fun x hx => hatmost x j (by simpa [hI] using hx) hjI⟩
    have hk1 := (mem_relSpace.1 he) 1 (Nat.coprime_one_left n)
    simp only [one_mul] at hk1
    have hIpart : ∑ i ∈ I, e i • saw ((a i : ℕ) / (n : ℚ)) = 0 :=
      class_zero I a e hcl (fun i => saw ((a i : ℕ) / (n : ℚ))) (fun i k hik => by simp only [hik])
    have hsplit := sum_filter_add_sum_filter_not univ (fun m : Fin 3 => ¬ p ∣ a m)
      (fun i => saw ((a i : ℕ) / (n : ℚ)) * e i)
    rw [hk1, hsing, sum_singleton, ← hI] at hsplit
    have hI' : ∑ i ∈ I, saw ((a i : ℕ) / (n : ℚ)) * e i = 0 := by
      rw [← hIpart]; exact sum_congr rfl (fun i _ => by rw [smul_eq_mul, mul_comm])
    rw [hI', zero_add] at hsplit
    rcases mul_eq_zero.1 hsplit with h0 | h0
    · exact half_mem (saw_eq_zero_imp (hpos j) (hlt j) h0) (e j)
    · rw [h0, zero_smul]; exact Submodule.zero_mem _

theorem lemmaR_witness : relSpace 21 ![1, 6, 14] = trivSpace 21 ![1, 6, 14] := by
  have hpos : ∀ i, 0 < (![1, 6, 14] : Fin 3 → ℕ) i := by intro i; fin_cases i <;> decide
  have hsum : ∑ i, (![1, 6, 14] : Fin 3 → ℕ) i = 21 := by simp [Fin.sum_univ_three]
  have hgcd : Nat.gcd ((![1, 6, 14] : Fin 3 → ℕ) 0)
      (Nat.gcd ((![1, 6, 14] : Fin 3 → ℕ) 1) ((![1, 6, 14] : Fin 3 → ℕ) 2)) = 1 := by decide
  refine lemmaR _ hpos hsum hgcd (by norm_num : Nat.Prime 7) (by norm_num) ?_
  
  intro e he j _
  have hR := lemmaS_finite (Or.inl rfl) _ hpos hsum hgcd
  rw [hR] at he
  have h0 : e = 0 := by
    have hspan : trivSpace 21 ![1, 6, 14] = ⊥ := by
      unfold trivSpace
      rw [Submodule.span_eq_bot]
      rintro v (⟨i, k, hik, h, rfl⟩ | ⟨i, h, rfl⟩)
      · exfalso; fin_cases i <;> fin_cases k <;> simp_all
      · exfalso; fin_cases i <;> simp_all
    rw [hspan, Submodule.mem_bot] at he
    exact he
  simp [h0]

end Erdos634.LemmaSR
end PackMod_05_05

