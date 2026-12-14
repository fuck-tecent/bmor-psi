import Mathlib
import Conjectures.Erdos.P1083.Part065

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackC.AxisFrame
noncomputable section
namespace DistinctDistances.TrackC
private theorem spatial_isometry_det_sign (R : E 3 ≃ₗᵢ[ℝ] E 3) :
    LinearMap.det R.toLinearMap = 1 ∨ LinearMap.det R.toLinearMap = -1 := by
  have horth := congrArg Matrix.det (spatialIsometryMatrix_orthogonal R)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at horth
  have hdet := LinearMap.det_toMatrix homRotationStdBasis R.toLinearMap
  have hdet' : Matrix.det (spatialIsometryMatrix R) = LinearMap.det R.toLinearMap := by
    simp [spatialIsometryMatrix, hdet]
  have hmatSq : (Matrix.det (spatialIsometryMatrix R))^2 = 1 := by
    simpa [pow_two] using horth
  have hsquare : (LinearMap.det R.toLinearMap)^2 = 1 := by
    rw [← hdet']
    exact hmatSq
  have hfactor : (LinearMap.det R.toLinearMap - 1) *
      (LinearMap.det R.toLinearMap + 1) = 0 := by nlinarith [hsquare]
  rcases mul_eq_zero.mp hfactor with h | h
  · left
    linarith
  · right
    linarith
theorem spatial_axis_frame (A : Submodule ℝ (E 3)) (hA : Module.finrank ℝ A = 1) :
    ∃ R : E 3 ≃ₗᵢ[ℝ] E 3,
      LinearMap.det R.toLinearMap = 1 ∧
      A.map R.toLinearMap = Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)} := by
  obtain ⟨v, hvA, hv0⟩ := A.ne_bot_iff.mp (by
    intro hbot
    rw [hbot, finrank_bot] at hA
    norm_num at hA)
  have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let n : E 3 := ‖v‖⁻¹ • v
  have hn : ‖n‖ = 1 := by simp [n, norm_smul, hpos.ne']
  have hn0 : n ≠ 0 := by
    intro hn0
    rw [hn0] at hn
    norm_num at hn
  have hnA : n ∈ A := by
    dsimp [n]
    exact A.smul_mem _ hvA
  have hspan_le : Submodule.span ℝ ({n} : Set (E 3)) ≤ A :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hnA)
  have hspanA : Submodule.span ℝ ({n} : Set (E 3)) = A :=
    Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [finrank_span_singleton hn0, hA])
  have horth : Orthonormal ℝ (({2} : Set (Fin 3)).domRestrict (fun _ => n)) := by
    rw [orthonormal_subsingleton_iff]
    intro i
    exact hn
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq
    (show Module.finrank ℝ (E 3) = Fintype.card (Fin 3) by simp [E])
  let R₀ : E 3 ≃ₗᵢ[ℝ] E 3 := b.repr
  let e : E 3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hR₀n : R₀ n = e := by
    dsimp [R₀, e]
    have hx : n = b.repr.symm (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
      rw [b.repr_symm_single, hb 2 (by simp)]
    rw [hx, b.repr.apply_symm_apply]
  let bStd : OrthonormalBasis (Fin 3) ℝ (E 3) := EuclideanSpace.basisFun (Fin 3) ℝ
  let σ : Fin 3 ≃ Fin 3 := Equiv.swap 0 1
  let P : E 3 ≃ₗᵢ[ℝ] E 3 := bStd.equiv bStd σ
  have hPe : P e = e := by
    have he : bStd 2 = e := by simp [bStd, e]
    rw [← he]
    change (bStd.equiv bStd σ) (bStd 2) = bStd 2
    rw [OrthonormalBasis.equiv_apply_basis]
    have hσ : σ (2 : Fin 3) = 2 := by decide
    rw [hσ]
  have hdetP : LinearMap.det P.toLinearMap = -1 := by
    rw [← LinearMap.det_toMatrix homRotationStdBasis P.toLinearMap]
    have hmat : LinearMap.toMatrix homRotationStdBasis homRotationStdBasis P.toLinearMap =
        !![0, 1, 0; 1, 0, 0; 0, 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [P, bStd, σ, homRotationStdBasis, LinearMap.toMatrix_apply,
          OrthonormalBasis.equiv_apply, EuclideanSpace.basisFun_repr,
          EuclideanSpace.basisFun_apply, Equiv.swap_apply_def]
    rw [hmat]
    norm_num [Matrix.det_fin_three]
  let R : E 3 ≃ₗᵢ[ℝ] E 3 :=
    if LinearMap.det R₀.toLinearMap = 1 then R₀ else R₀.trans P
  have hRn : R n = e := by
    by_cases hR₀det : LinearMap.det R₀.toLinearMap = 1
    · simp [R, hR₀det, hR₀n]
    · simp [R, hR₀det, hR₀n, hPe]
  have hRdet : LinearMap.det R.toLinearMap = 1 := by
    by_cases hR₀det : LinearMap.det R₀.toLinearMap = 1
    · simp [R, hR₀det]
    · have hR₀neg := (spatial_isometry_det_sign R₀).resolve_left hR₀det
      have hcomp : LinearMap.det (R₀.trans P).toLinearMap = 1 := by
        change LinearMap.det (P.toLinearMap.comp R₀.toLinearMap) = 1
        rw [LinearMap.det_comp, hdetP, hR₀neg]
        norm_num
      simpa [R, hR₀det] using hcomp
  refine ⟨R, hRdet, ?_⟩
  rw [← hspanA, Submodule.map_span]
  simp [hRn, e]
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.CanonicalPhysical
noncomputable section
namespace DistinctDistances.TrackC
theorem canonical_physical_equiv (g : Motion 3)
    (haxis : axis g = Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)}) :
    ∃ T : E 3 ≃ᵃ[ℝ] E 3, ∀ x : E 3, T x = canonicalPhysicalPoint g x := by
  let S := g.linearIsometryEquiv
  let e₂ : E 3 := EuclideanSpace.single (2 : Fin 3) 1
  let b : E 3 := g 0
  have hg (x : E 3) : g x = S x + b := by
    calc
      g x = g (x +ᵥ (0 : E 3)) := by simp
      _ = g.linearIsometryEquiv x +ᵥ g 0 := g.map_vadd 0 x
      _ = S x + b := rfl
  have he₂axis : e₂ ∈ axis g := by
    rw [haxis]
    exact Submodule.subset_span (by simp [e₂])
  have hSe₂ : S e₂ = -e₂ := by
    have h := he₂axis
    change g.toAffineEquiv.linear.toLinearMap e₂ + e₂ = 0 at h
    have h' : S e₂ + e₂ = 0 := by
      simpa [S, AffineIsometryEquiv.linear_eq_linear_isometry] using h
    exact eq_neg_of_add_eq_zero_left h'
  have hS2 (v : E 3) : (S v) 2 = -v 2 := by
    have h := S.inner_map_map v e₂
    rw [hSe₂] at h
    have h' : -((S v) 2) = v 2 := by
      simpa [e₂, PiLp.inner_apply, Fin.sum_univ_three,
        PiLp.single_apply] using h
    linarith
  let L : E 3 →ₗ[ℝ] E 3 := {
    toFun := fun x => WithLp.toLp 2 ![
      ((x + g.linearIsometryEquiv x) 0) / 2,
      ((x + g.linearIsometryEquiv x) 1) / 2,
      ((x - g.linearIsometryEquiv x) 2) / 2]
    map_add' := by
      intro x y
      ext i
      fin_cases i <;> simp <;> ring
    map_smul' := by
      intro c x
      ext i
      fin_cases i <;> simp <;> ring
  }
  have hLinj : Function.Injective L := by
    intro x y hxy
    let v : E 3 := x - y
    have hv : L v = 0 := by
      dsimp [v]
      rw [map_sub, hxy, sub_self]
    have hplus : v + S v = 0 := by
      ext i
      fin_cases i
      · have h := congrArg (fun q : E 3 => q 0) hv
        change ((v + S v) 0) / 2 = 0 at h
        simp only [WithLp.ofLp_add, PiLp.add_apply] at h
        change (v + S v) 0 = 0
        change v 0 + (S v) 0 = 0
        linarith
      · have h := congrArg (fun q : E 3 => q 1) hv
        change ((v + S v) 1) / 2 = 0 at h
        simp only [WithLp.ofLp_add, PiLp.add_apply] at h
        change (v + S v) 1 = 0
        change v 1 + (S v) 1 = 0
        linarith
      · have h := hS2 v
        change (v + S v).ofLp 2 = 0
        simp only [WithLp.ofLp_add, PiLp.add_apply]
        rw [h]
        ring
    have hvaxis : v ∈ axis g := by
      change v ∈ LinearMap.ker (g.toAffineEquiv.linear.toLinearMap + LinearMap.id)
      rw [LinearMap.mem_ker]
      simpa [S, AffineIsometryEquiv.linear_eq_linear_isometry, add_comm] using hplus
    rw [haxis] at hvaxis
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hvaxis
    have hv₂ : v 2 = 0 := by
      have h := congrArg (fun q : E 3 => q 2) hv
      change ((v - S v) 2) / 2 = 0 at h
      simp only [WithLp.ofLp_sub, PiLp.sub_apply] at h
      rw [hS2 v] at h
      nlinarith
    have htzero : t = 0 := by
      have h := congrArg (fun q : E 3 => q 2) ht
      simpa [e₂, hv₂] using h
    have hvzero : v = 0 := by simpa [htzero] using ht.symm
    dsimp [v] at hvzero
    exact sub_eq_zero.mp hvzero
  let LE : E 3 ≃ₗ[ℝ] E 3 :=
    LinearEquiv.ofBijective L ⟨hLinj, LinearMap.injective_iff_surjective.mp hLinj⟩
  have hpoint (x : E 3) :
      canonicalPhysicalPoint g x = L x + canonicalPhysicalPoint g 0 := by
    ext i
    fin_cases i <;> simp [canonicalPhysicalPoint, L, S, b, hg x] <;> ring
  refine ⟨AffineEquiv.ofLinearEquiv LE 0 (canonicalPhysicalPoint g 0), ?_⟩
  intro x
  simp only [AffineEquiv.ofLinearEquiv_apply, vsub_eq_sub, sub_zero, zero_vadd,
    LE, LinearEquiv.ofBijective_apply]
  change L x + canonicalPhysicalPoint g 0 = canonicalPhysicalPoint g x
  exact (hpoint x).symm
private theorem vsub_pair_independent_iff_not_collinear_local {d : ℕ} {x y z : E d} :
    LinearIndependent ℝ ![y - x, z - x] ↔
      ¬ Collinear ℝ ({x, y, z} : Set (E d)) := by
  let p : Fin 3 → E d := ![x, y, z]
  let f : Fin 2 → {i : Fin 3 // i ≠ 0} := fun i => ⟨i.succ, Fin.succ_ne_zero _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      apply Fin.succ_injective 2
      exact congrArg Subtype.val hij
    · intro i
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero i.2
      exact ⟨j, Subtype.ext hj⟩
  let e : Fin 2 ≃ {i : Fin 3 // i ≠ 0} := Equiv.ofBijective f hf
  have hfun :
      (fun i : Fin 2 => p (e i).1 -ᵥ p 0) = ![y - x, z - x] := by
    funext i
    fin_cases i <;> simp [p, e, f]
  calc
    LinearIndependent ℝ ![y - x, z - x] ↔
        LinearIndependent ℝ (fun i : {i : Fin 3 // i ≠ 0} => p i.1 -ᵥ p 0) :=
      linearIndependent_equiv' (e := e)
        (f := fun i : {i : Fin 3 // i ≠ 0} => p i.1 -ᵥ p 0)
        (g := ![y - x, z - x]) hfun
    _ ↔ AffineIndependent ℝ p :=
      (affineIndependent_iff_linearIndependent_vsub (k := ℝ) p 0).symm
    _ ↔ ¬ Collinear ℝ ({x, y, z} : Set (E d)) := by
      simpa [p] using (affineIndependent_iff_not_collinear_set (k := ℝ)
        (p₁ := x) (p₂ := y) (p₃ := z))
theorem canonical_projection_triples (g : Motion 3) (S : Finset (E 3))
    (haxis : axis g = Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)})
    (havoid : axisAvoidsTriples g S) :
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ Collinear ℝ ({x,y,z} : Set (E 3)) →
      ¬ Collinear ℝ ({WithLp.toLp 2 ![(canonicalPhysicalPoint g x) 0,(canonicalPhysicalPoint g x) 1],
        WithLp.toLp 2 ![(canonicalPhysicalPoint g y) 0,(canonicalPhysicalPoint g y) 1],
        WithLp.toLp 2 ![(canonicalPhysicalPoint g z) 0,(canonicalPhysicalPoint g z) 1]} : Set (E 2)) := by
  intro x hx y hy z hz hncol hproj
  let project (x : E 3) : E 2 :=
    WithLp.toLp 2 ![(canonicalPhysicalPoint g x) 0, (canonicalPhysicalPoint g x) 1]
  have hproj' : Collinear ℝ ({project x, project y, project z} : Set (E 2)) := by
    simpa [project] using hproj
  have hsource : LinearIndependent ℝ ![y - x, z - x] :=
    (vsub_pair_independent_iff_not_collinear_local).2 hncol
  have hdep : ¬ LinearIndependent ℝ ![project y - project x, project z - project x] := by
    intro hli
    exact (vsub_pair_independent_iff_not_collinear_local.mp hli) hproj'
  let p : Fin 2 → E 2 := ![project y - project x, project z - project x]
  obtain ⟨a, hsum, i, hi⟩ :=
    Fintype.not_linearIndependent_iff.mp (by simpa [p] using hdep)
  let Rg := g.linearIsometryEquiv
  let b : E 3 := g 0
  have hg (u : E 3) : g u = Rg u + b := by
    calc
      g u = g (u +ᵥ (0 : E 3)) := by simp
      _ = g.linearIsometryEquiv u +ᵥ g 0 := g.map_vadd 0 u
      _ = Rg u + b := rfl
  let Lp : E 3 →ₗ[ℝ] E 2 := {
    toFun := fun u => WithLp.toLp 2 ![
      ((u + Rg u) 0) / 2,
      ((u + Rg u) 1) / 2]
    map_add' := by
      intro u v
      ext j
      fin_cases j <;> simp <;> ring
    map_smul' := by
      intro c u
      ext j
      fin_cases j <;> simp <;> ring
  }
  have hprojectDiff (u v : E 3) : project v - project u = Lp (v - u) := by
    ext j
    fin_cases j <;>
      simp [project, canonicalPhysicalPoint, Lp, hg, map_sub] <;> ring
  let v : E 3 := a 0 • (y - x) + a 1 • (z - x)
  have hLpv : Lp v = 0 := by
    have hrel : a 0 • (project y - project x) + a 1 • (project z - project x) = 0 := by
      simpa [p, Fin.sum_univ_two] using hsum
    calc
      Lp v = a 0 • (project y - project x) + a 1 • (project z - project x) := by
        simp [v, map_add, map_smul, hprojectDiff]
      _ = 0 := hrel
  let e₂ : E 3 := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have he₂axis : e₂ ∈ axis g := by
    rw [haxis]
    exact Submodule.subset_span (by simp [e₂])
  have hRge₂ : Rg e₂ = -e₂ := by
    have h := he₂axis
    change g.toAffineEquiv.linear.toLinearMap e₂ + e₂ = 0 at h
    have h' : Rg e₂ + e₂ = 0 := by
      simpa [Rg, AffineIsometryEquiv.linear_eq_linear_isometry] using h
    exact eq_neg_of_add_eq_zero_left h'
  have hRg2 (u : E 3) : (Rg u) 2 = -u 2 := by
    have h := Rg.inner_map_map u e₂
    rw [hRge₂] at h
    have h' : -((Rg u) 2) = u 2 := by
      simpa [e₂, PiLp.inner_apply, Fin.sum_univ_three,
        PiLp.single_apply] using h
    linarith
  have hLp0 : (v + Rg v) 0 = 0 := by
    have h := congrArg (fun q : E 2 => q 0) hLpv
    change ((v + Rg v) 0) / 2 = 0 at h
    nlinarith
  have hLp1 : (v + Rg v) 1 = 0 := by
    have h := congrArg (fun q : E 2 => q 1) hLpv
    change ((v + Rg v) 1) / 2 = 0 at h
    nlinarith
  have hplus : v + Rg v = 0 := by
    ext j
    fin_cases j
    · exact hLp0
    · exact hLp1
    · have h := hRg2 v
      have h' : v 2 + (Rg v) 2 = 0 := by linarith
      change v 2 + (Rg v) 2 = 0
      exact h'
  have hvaxis : v ∈ axis g := by
    change v ∈ LinearMap.ker (g.toAffineEquiv.linear.toLinearMap + LinearMap.id)
    rw [LinearMap.mem_ker]
    simpa [Rg, AffineIsometryEquiv.linear_eq_linear_isometry, add_comm] using hplus
  have hyx : y - x ∈ vectorSpan ℝ ({x, y, z} : Set (E 3)) := by
    simpa using vsub_mem_vectorSpan ℝ (by simp : y ∈ ({x, y, z} : Set (E 3)))
      (by simp : x ∈ ({x, y, z} : Set (E 3)))
  have hzx : z - x ∈ vectorSpan ℝ ({x, y, z} : Set (E 3)) := by
    simpa using vsub_mem_vectorSpan ℝ (by simp : z ∈ ({x, y, z} : Set (E 3)))
      (by simp : x ∈ ({x, y, z} : Set (E 3)))
  have hvspan : v ∈ vectorSpan ℝ ({x, y, z} : Set (E 3)) := by
    dsimp [v]
    exact (vectorSpan ℝ ({x, y, z} : Set (E 3))).add_mem
      ((vectorSpan ℝ ({x, y, z} : Set (E 3))).smul_mem (a 0) hyx)
      ((vectorSpan ℝ ({x, y, z} : Set (E 3))).smul_mem (a 1) hzx)
  have hvIntersection : v ∈ axis g ⊓ vectorSpan ℝ ({x, y, z} : Set (E 3)) :=
    ⟨hvaxis, hvspan⟩
  have hvzero : v = 0 := by
    rw [havoid x hx y hy z hz hncol] at hvIntersection
    simpa only [Submodule.mem_bot] using hvIntersection
  have hsourceRel : ∑ j : Fin 2, a j • (![y - x, z - x] j) = 0 := by
    simpa [Fin.sum_univ_two, v] using hvzero
  have hallzero : ∀ j : Fin 2, a j = 0 :=
    (Fintype.linearIndependent_iff.mp hsource) a hsourceRel
  exact hi (hallzero i)
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.MotionRotationTransport
noncomputable section
namespace DistinctDistances.TrackC
theorem pair_flat_rotate (R : E 3 ≃ₗᵢ[ℝ] E 3) (hR : LinearMap.det R.toLinearMap = 1)
    (x y : E 3) :
    pairFlatSet (R x) (R y) = sixRotate R '' pairFlatSet x y := by
  have hcross_symm (u v : E 3) :
      R.symm (cross3 u v) = cross3 (R.symm u) (R.symm v) := by
    apply R.injective
    simpa using (cross3_rotation R hR (R.symm u) (R.symm v)).symm
  ext z
  constructor
  · intro hz
    change (1 / 2 : ℝ) • (R x - R y) =
      cross3 (wCoord z) ((1 / 2 : ℝ) • (R x + R y)) + cCoord z at hz
    have hz' : sixRotate R.symm z ∈ pairFlatSet x y := by
      change (1 / 2 : ℝ) • (x - y) =
        cross3 (wCoord (sixRotate R.symm z)) ((1 / 2 : ℝ) • (x + y)) +
          cCoord (sixRotate R.symm z)
      have h := congrArg R.symm hz
      simpa [map_smul, map_sub, map_add, hcross_symm] using h
    refine ⟨sixRotate R.symm z, hz', ?_⟩
    calc
      sixRotate R (sixRotate R.symm z) = sixRotate R ((sixRotate R).symm z) := by
        rw [← sixRotate_symm]
      _ = z := (sixRotate R).apply_symm_apply z
  · rintro ⟨z₀, hz₀, rfl⟩
    change (1 / 2 : ℝ) • (x - y) =
      cross3 (wCoord z₀) ((1 / 2 : ℝ) • (x + y)) + cCoord z₀ at hz₀
    change (1 / 2 : ℝ) • (R x - R y) =
      cross3 (wCoord (sixRotate R z₀)) ((1 / 2 : ℝ) • (R x + R y)) +
        cCoord (sixRotate R z₀)
    have h := congrArg R hz₀
    simpa [map_smul, map_sub, map_add, cross3_rotation R hR] using h
theorem motion_flat_model_rotate (R : E 3 ≃ₗᵢ[ℝ] E 3)
    (hR : LinearMap.det R.toLinearMap = 1) (g : Motion 3) (S : Finset (E 3))
    (G : Flat 6 3) (hmodel : MotionFlatModel g S G) :
    ∃ G' : Flat 6 3,
      (G'.1 : Set (E 6)) = sixRotate R '' (G.1 : Set (E 6)) ∧
      MotionFlatModel (motionConjugate R g) (S.image R) G' := by
  classical
  rcases hmodel with ⟨hnull, T, φ, hφ, hrange, hinter, hnoncol⟩
  let A : E 6 ≃ᵃ[ℝ] E 6 := (sixRotate R).toAffineEquiv
  let RA : E 3 ≃ᵃ[ℝ] E 3 := R.toLinearEquiv.toAffineEquiv
  let T' : E 3 ≃ᵃ[ℝ] E 3 := RA.symm.trans T
  let φ' : E 3 →ᵃ[ℝ] E 6 := A.toAffineMap.comp φ
  let H : AffineSubspace ℝ (E 6) := G.1.map A.toAffineMap
  have hHne : (H : Set (E 6)).Nonempty := by
    rcases G.2.1 with ⟨z, hz⟩
    exact ⟨A z, AffineSubspace.mem_map_of_mem A.toAffineMap hz⟩
  have hHrank : Module.finrank ℝ H.direction = 3 := by
    rw [AffineSubspace.map_direction]
    exact (A.linear.finrank_map_eq G.1.direction).trans G.2.2
  let G' : Flat 6 3 := ⟨H, hHne, hHrank⟩
  have hGcoe : (G'.1 : Set (E 6)) = sixRotate R '' (G.1 : Set (E 6)) := by
    change ((G.1.map A.toAffineMap : AffineSubspace ℝ (E 6)) : Set (E 6)) = _
    rw [AffineSubspace.coe_map]
    rfl
  have hdir : G'.1.direction = Submodule.map (sixRotate R).toLinearMap G.1.direction := by
    change (G.1.map A.toAffineMap).direction = _
    rw [AffineSubspace.map_direction]
    rfl
  have hnull' : maximalNull G' := by
    intro z hz
    rw [hdir] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := Submodule.mem_map.mp hz
    have hq : splitQuadratic ((sixRotate R).toLinearMap z₀) = splitQuadratic z₀ := by
      simpa only [LinearEquiv.coe_toLinearMap] using sixRotate_quadratic R z₀
    exact hq.trans (hnull z₀ hz₀)
  have hφ' : Function.Injective φ' := by
    intro u v huv
    apply hφ
    exact A.injective (by simpa [φ'] using huv)
  have hrange' : Set.range φ' = (G'.1 : Set (E 6)) := by
    calc
      Set.range φ' = sixRotate R '' Set.range φ := by
        change Set.range (A.toAffineMap ∘ φ) = sixRotate R '' Set.range φ
        rw [Set.range_comp]
        rfl
      _ = sixRotate R '' (G.1 : Set (E 6)) := congrArg (fun U : Set (E 6) => sixRotate R '' U) hrange
      _ = (G'.1 : Set (E 6)) := hGcoe.symm
  have hT' (x : E 3) : T' (R x) = T x := by
    change T (RA.symm (RA x)) = T x
    simp
  have hinter' : ∀ x ∈ S.image R,
      pairFlatSet x ((motionConjugate R g) x) ∩ (G'.1 : Set (E 6)) =
        φ' '' graphDualPlane (T' x) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
    rw [motionConjugate_apply, R.symm_apply_apply]
    rw [hGcoe]
    calc
      pairFlatSet (R x₀) (R (g x₀)) ∩
          (sixRotate R '' (G.1 : Set (E 6))) =
          sixRotate R '' (pairFlatSet x₀ (g x₀) ∩ (G.1 : Set (E 6))) := by
        rw [pair_flat_rotate R hR x₀ (g x₀)]
        rw [← Set.image_inter (sixRotate R).injective]
      _ = sixRotate R '' (φ '' graphDualPlane (T x₀)) := by
        rw [hinter x₀ hx₀]
      _ = φ' '' graphDualPlane (T' (R x₀)) := by
        rw [hT']
        simp [φ', A, Set.image_image]
  have hnoncol' : ∀ x ∈ S.image R, ∀ y ∈ S.image R, ∀ z ∈ S.image R,
      ¬ Collinear ℝ ({x, y, z} : Set (E 3)) →
        ¬ Collinear ℝ
          ({WithLp.toLp 2 ![T' x 0, T' x 1], WithLp.toLp 2 ![T' y 0, T' y 1],
            WithLp.toLp 2 ![T' z 0, T' z 1]} : Set (E 2)) := by
    intro x hx y hy z hz hncol
    rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨y₀, hy₀, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨z₀, hz₀, rfl⟩
    have hAIimage : AffineIndependent ℝ ![R x₀, R y₀, R z₀] := by
      simpa using (affineIndependent_iff_not_collinear_set (k := ℝ)
        (p₁ := R x₀) (p₂ := R y₀) (p₃ := R z₀)).2 hncol
    have hcomp : RA ∘ ![x₀, y₀, z₀] = ![R x₀, R y₀, R z₀] := by
      funext i
      fin_cases i <;> rfl
    have hAIcomp : AffineIndependent ℝ (RA ∘ ![x₀, y₀, z₀]) := by
      rw [hcomp]
      exact hAIimage
    have hAIsource : AffineIndependent ℝ ![x₀, y₀, z₀] :=
      (RA.affineIndependent_iff (p := ![x₀, y₀, z₀])).mp hAIcomp
    have hncolsource : ¬ Collinear ℝ ({x₀, y₀, z₀} : Set (E 3)) := by
      simpa using (affineIndependent_iff_not_collinear_set (k := ℝ)
        (p₁ := x₀) (p₂ := y₀) (p₃ := z₀)).mp hAIsource
    have hprojected := hnoncol x₀ hx₀ y₀ hy₀ z₀ hz₀ hncolsource
    simpa only [hT'] using hprojected
  exact ⟨G', hGcoe, ⟨hnull', T', φ', hφ', hrange', hinter', hnoncol'⟩⟩
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.CanonicalModelRange
noncomputable section
open Classical
noncomputable section
namespace DistinctDistances.TrackC
theorem canonical_motion_flat_model_with_range (g : Motion 3) (S : Finset (E 3)) (s ω d₀ d₁ : ℝ)
    (T : E 3 ≃ᵃ[ℝ] E 3)
    (hT : ∀ x ∈ S,T x = WithLp.toLp 2 ![((x+g x) 0)/2,((x+g x) 1)/2,((x-g x) 2)/2])
    (hgraph : ∀ x ∈ S,((x+g x) 2)/2 = s ∧
      ((x-g x) 0)/2 = d₀-ω*((x+g x) 1)/2 ∧
      ((x-g x) 1)/2 = d₁+ω*((x+g x) 0)/2)
    (hproj : ∀ x ∈ S,∀ y ∈ S,∀ z ∈ S,¬Collinear ℝ ({x,y,z}:Set (E 3)) →
      ¬Collinear ℝ ({WithLp.toLp 2 ![T x 0,T x 1],WithLp.toLp 2 ![T y 0,T y 1],
        WithLp.toLp 2 ![T z 0,T z 1]}:Set (E 2))) :
    ∃ G : Flat 6 3,(G.1 : Set (E 6)) = Set.range (canonicalMotionParameter s ω d₀ d₁) ∧
      MotionFlatModel g S G := by
  obtain ⟨G,hRange,hNull⟩ := canonical_motion_null_flat s ω d₀ d₁
  let φ := canonicalMotionParameter s ω d₀ d₁
  have hφ : Function.Injective φ := canonicalMotionParameter_injective s ω d₀ d₁
  have hnull : maximalNull G := by
    intro v hv
    exact hNull v hv
  refine ⟨G,hRange,hnull,T,φ,hφ,hRange.symm,?_,hproj⟩
  intro x hx
  let v : E 3 := (1/2:ℝ) • (x+g x)
  let b : E 3 := (1/2:ℝ) • (x-g x)
  obtain ⟨hv,hb₀,hb₁⟩ := hgraph x hx
  have hv' : v 2 = s := by
    dsimp [v]
    convert hv using 1 <;> simp only [PiLp.smul_apply,PiLp.add_apply,smul_eq_mul] <;> ring
  have hb₀' : b 0 = d₀-ω*v 1 := by
    dsimp [v,b]
    convert hb₀ using 1 <;> simp only [PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul] <;> ring
  have hb₁' : b 1 = d₁+ω*v 0 := by
    dsimp [v,b]
    convert hb₁ using 1 <;> simp only [PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul] <;> ring
  have hpair : ∀ u : E 3,φ u ∈ pairFlatSet x (g x) ↔ u ∈ graphDualPlane (T x) := by
    intro u
    have heq := canonical_motion_pair_equation s ω d₀ d₁ v b u hv' hb₀' hb₁'
    have hleft : φ u ∈ pairFlatSet x (g x) ↔
        b 0 = (φ u) 1*v 2-(φ u) 2*v 1+(φ u) 3 ∧
        b 1 = (φ u) 2*v 0-(φ u) 0*v 2+(φ u) 4 ∧
        b 2 = (φ u) 0*v 1-(φ u) 1*v 0+(φ u) 5 := by
      change b = cross3 (wCoord (φ u)) v+cCoord (φ u) ↔ _
      constructor
      · intro h
        have h₀ := congrArg (fun y : E 3 => y 0) h
        have h₁ := congrArg (fun y : E 3 => y 1) h
        have h₂ := congrArg (fun y : E 3 => y 2) h
        simpa [wCoord,cCoord,cross3] using And.intro h₀ (And.intro h₁ h₂)
      · rintro ⟨h₀,h₁,h₂⟩
        ext i
        fin_cases i
        · simpa [wCoord,cCoord,cross3] using h₀
        · simpa [wCoord,cCoord,cross3] using h₁
        · simpa [wCoord,cCoord,cross3] using h₂
    have hright : u 2+u 0*v 0+u 1*v 1 = b 2 ↔ u ∈ graphDualPlane (T x) := by
      rw [hT x hx]
      change _ ↔ u 2+u 0*((x+g x) 0/2)+u 1*((x+g x) 1/2) = (x-g x) 2/2
      simp only [v,b,PiLp.smul_apply,PiLp.add_apply,PiLp.sub_apply,smul_eq_mul]
      constructor <;> intro h <;> nlinarith
    exact hleft.trans (heq.trans hright)
  ext z
  constructor
  · intro hz
    have hzG : z ∈ Set.range φ := by rw [hRange] at hz;exact hz.2
    obtain ⟨u,rfl⟩ := hzG
    exact ⟨u,(hpair u).mp hz.1,rfl⟩
  · rintro ⟨u,hu,rfl⟩
    refine ⟨(hpair u).mpr hu,?_⟩
    rw [hRange]
    exact Set.mem_range_self u
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.IntrinsicMotionCoordinates
noncomputable section
open scoped BigOperators
noncomputable section
namespace DistinctDistances.TrackC
def motionChartAxis (R : E 3 ≃ₗᵢ[ℝ] E 3) : E 3 :=
  R.symm (EuclideanSpace.single (2 : Fin 3) 1)
def motionOrthogonalPart (a : E 3) : E 3 →ₗ[ℝ] E 3 :=
  LinearMap.id - (innerSL ℝ a).toLinearMap.smulRight a
def motionChartOffset (R : E 3 ≃ₗᵢ[ℝ] E 3) (d₀ d₁ : ℝ) : E 3 :=
  R.symm (WithLp.toLp 2 ![d₀,d₁,0])
@[simp] theorem motionOrthogonalPart_apply (a x : E 3) :
    motionOrthogonalPart a x = x-inner ℝ a x • a := rfl
@[simp] theorem motionChartAxis_map (R : E 3 ≃ₗᵢ[ℝ] E 3) :
    R (motionChartAxis R) = EuclideanSpace.single (2 : Fin 3) 1 := by
  simp [motionChartAxis]
theorem motionChartAxis_unit (R : E 3 ≃ₗᵢ[ℝ] E 3) : ‖motionChartAxis R‖ = 1 := by
  simp [motionChartAxis]
theorem motionChartAxis_inner (R : E 3 ≃ₗᵢ[ℝ] E 3) (x : E 3) :
    inner ℝ (motionChartAxis R) x = (R x) 2 := by
  have h := R.inner_map_map (motionChartAxis R) x
  rw [motionChartAxis_map] at h
  simpa [PiLp.inner_apply,Fin.sum_univ_three,PiLp.single_apply] using h.symm
theorem motionChartOffset_perp (R : E 3 ≃ₗᵢ[ℝ] E 3) (d₀ d₁ : ℝ) :
    inner ℝ (motionChartAxis R) (motionChartOffset R d₀ d₁) = 0 := by
  rw [motionChartAxis_inner]
  simp [motionChartOffset]
theorem motionChartOrthogonalPart (R : E 3 ≃ₗᵢ[ℝ] E 3) (x : E 3) :
    motionOrthogonalPart (motionChartAxis R) x = R.symm (WithLp.toLp 2 ![(R x) 0,(R x) 1,0]) := by
  apply R.injective
  rw [motionOrthogonalPart_apply,map_sub,map_smul,motionChartAxis_map,
    motionChartAxis_inner,R.apply_symm_apply]
  ext i
  fin_cases i <;> simp [PiLp.single_apply]
theorem cross3_sub_right (a x y : E 3) : cross3 a (x-y) = cross3 a x-cross3 a y := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring
theorem cross3_inner_self_right (a x : E 3) : inner ℝ x (cross3 a x) = 0 := by
  simp [cross3,PiLp.inner_apply,Fin.sum_univ_three]
  ring
theorem canonical_rotated_w_projection (R : E 3 ≃ₗᵢ[ℝ] E 3) (s ω d₀ d₁ : ℝ) :
    wCoord '' (sixRotate R.symm '' Set.range (canonicalMotionParameter s ω d₀ d₁)) =
      {w : E 3 | inner ℝ (motionChartAxis R) w = ω} := by
  ext w
  constructor
  · rintro ⟨z,⟨z₀,⟨u,rfl⟩,rfl⟩,rfl⟩
    change inner ℝ (motionChartAxis R)
      (wCoord (sixRotate R.symm (canonicalMotionParameter s ω d₀ d₁ u))) = ω
    rw [wCoord_sixRotate,motionChartAxis_inner]
    simp [canonicalMotionParameter,wCoord]
  · intro hw
    change inner ℝ (motionChartAxis R) w = ω at hw
    rw [motionChartAxis_inner] at hw
    let u : E 3 := WithLp.toLp 2 ![-(R w) 1,(R w) 0,0]
    refine ⟨sixRotate R.symm (canonicalMotionParameter s ω d₀ d₁ u),
      ⟨canonicalMotionParameter s ω d₀ d₁ u,Set.mem_range_self u,rfl⟩,?_⟩
    rw [wCoord_sixRotate]
    apply R.injective
    rw [R.apply_symm_apply]
    ext i
    fin_cases i
    · simp [canonicalMotionParameter,wCoord,u]
    · simp [canonicalMotionParameter,wCoord,u]
    · simpa [canonicalMotionParameter,wCoord,u] using hw.symm
theorem intrinsic_graph_point_unique (a : E 3) (ω : ℝ) (x y y' : E 3)
    (haxis : inner ℝ a (x+y) = inner ℝ a (x+y'))
    (hperp : motionOrthogonalPart a (x-y)-ω • cross3 a (x+y) =
      motionOrthogonalPart a (x-y')-ω • cross3 a (x+y')) : y = y' := by
  have horth : inner ℝ a (y-y') = 0 := by
    rw [inner_sub_right]
    apply sub_eq_zero.mpr
    simpa only [inner_add_right,add_right_inj] using haxis
  have hpart : motionOrthogonalPart a (y-y') = y-y' := by simp [horth]
  have hdir : (y-y')+ω • cross3 a (y-y') = 0 := by
    have hdiff : motionOrthogonalPart a ((x-y)-(x-y'))-
        ω • cross3 a ((x+y)-(x+y')) = 0 := by
      rw [map_sub,cross3_sub_right,smul_sub]
      rw [← sub_sub_sub_comm]
      exact sub_eq_zero.mpr hperp
    have hxsub : (x-y)-(x-y') = -(y-y') := by abel
    have hxadd : (x+y)-(x+y') = y-y' := by abel
    rw [hxsub,hxadd,map_neg,hpart] at hdiff
    have hneg : -((y-y')+ω • cross3 a (y-y')) = 0 := by
      calc
        -((y-y')+ω • cross3 a (y-y')) = -(y-y')-ω • cross3 a (y-y') := by abel
        _ = 0 := hdiff
    exact neg_eq_zero.mp hneg
  have hinner := congrArg (fun v : E 3 => inner ℝ (y-y') v) hdir
  simp only [inner_add_right,inner_smul_right,cross3_inner_self_right,mul_zero,
    (add_zero),inner_zero_right] at hinner
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hinner)
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.CanonicalChartIntrinsic
noncomputable section
namespace DistinctDistances.TrackC
theorem canonical_flat_intrinsic (R : E 3 ≃ₗᵢ[ℝ] E 3)
    (hR : LinearMap.det R.toLinearMap = 1) (s ω d₀ d₁ : ℝ) :
    sixRotate R.symm '' Set.range (canonicalMotionParameter s ω d₀ d₁) =
      {z : E 6 | inner ℝ (motionChartAxis R) (wCoord z) = ω ∧
        motionOrthogonalPart (motionChartAxis R) (cCoord z) =
          motionChartOffset R d₀ d₁+s • cross3 (motionChartAxis R) (wCoord z)} := by
  let a := motionChartAxis R
  let e₂ : E 3 := EuclideanSpace.single (2 : Fin 3) 1
  have hrot (w c : E 3) :
      motionOrthogonalPart a (R.symm c) =
          motionChartOffset R d₀ d₁ + s • cross3 a (R.symm w) ↔
        WithLp.toLp 2 ![c 0, c 1, 0] =
          WithLp.toLp 2 ![d₀, d₁, 0] + s • cross3 e₂ w := by
    constructor
    · intro h
      have h' := congrArg R h
      rw [motionChartOrthogonalPart] at h'
      simp only [map_add, map_smul, motionChartOffset, motionChartAxis_map,
        cross3_rotation R hR, R.apply_symm_apply, a] at h'
      simpa [e₂] using h'
    · intro h
      apply R.injective
      calc
        R (motionOrthogonalPart a (R.symm c)) = WithLp.toLp 2 ![c 0, c 1, 0] := by
          rw [motionChartOrthogonalPart]
          simp [a]
        _ = WithLp.toLp 2 ![d₀, d₁, 0] + s • cross3 e₂ w := h
        _ = R (motionChartOffset R d₀ d₁ + s • cross3 a (R.symm w)) := by
          rw [map_add, map_smul, motionChartOffset, cross3_rotation R hR,
            motionChartAxis_map]
          simp [a, e₂]
  ext z
  constructor
  · rintro ⟨z₀, hz₀, rfl⟩
    rcases hz₀ with ⟨u, rfl⟩
    constructor
    · rw [wCoord_sixRotate, motionChartAxis_inner]
      simp [canonicalMotionParameter, wCoord]
    · rw [cCoord_sixRotate, wCoord_sixRotate]
      apply (hrot (wCoord (canonicalMotionParameter s ω d₀ d₁ u))
        (cCoord (canonicalMotionParameter s ω d₀ d₁ u))).2
      ext i
      fin_cases i <;> simp [canonicalMotionParameter, wCoord, cCoord, cross3, e₂] <;> ring
  · rintro ⟨haxis, horth⟩
    have haxis' : (R (wCoord z)) 2 = ω := by
      simpa only [motionChartAxis_inner] using haxis
    have hcoord :
        WithLp.toLp 2 ![(R (cCoord z)) 0, (R (cCoord z)) 1, 0] =
          WithLp.toLp 2 ![d₀, d₁, 0] +
            s • cross3 e₂ (R (wCoord z)) := by
      apply (hrot (R (wCoord z)) (R (cCoord z))).1
      simpa [a] using horth
    let u : E 3 := WithLp.toLp 2
      ![-(R (wCoord z)) 1, (R (wCoord z)) 0, (R (cCoord z)) 2]
    have hw : wCoord (canonicalMotionParameter s ω d₀ d₁ u) = R (wCoord z) := by
      ext i
      fin_cases i
      · simp [canonicalMotionParameter, wCoord, u]
      · simp [canonicalMotionParameter, wCoord, u]
      · simpa [canonicalMotionParameter, wCoord, u] using haxis'.symm
    have hc : cCoord (canonicalMotionParameter s ω d₀ d₁ u) = R (cCoord z) := by
      ext i
      fin_cases i
      · have h := congrArg (fun c : E 3 => c 0) hcoord
        simpa [canonicalMotionParameter, cCoord, u, cross3, e₂] using h.symm
      · have h := congrArg (fun c : E 3 => c 1) hcoord
        simpa [canonicalMotionParameter, cCoord, u, cross3, e₂] using h.symm
      · simp [canonicalMotionParameter, cCoord, u]
    refine ⟨canonicalMotionParameter s ω d₀ d₁ u, ⟨u, rfl⟩, ?_⟩
    apply six_ext
    · rw [wCoord_sixRotate, hw, R.symm_apply_apply]
    · rw [cCoord_sixRotate, hc, R.symm_apply_apply]
theorem canonical_graph_intrinsic (R : E 3 ≃ₗᵢ[ℝ] E 3)
    (hR : LinearMap.det R.toLinearMap = 1) (g : Motion 3) (s ω d₀ d₁ : ℝ)
    (hgraph : ∀ x : E 3, ((x+motionConjugate R g x) 2)/2 = s ∧
      ((x-motionConjugate R g x) 0)/2 = d₀-ω*((x+motionConjugate R g x) 1)/2 ∧
      ((x-motionConjugate R g x) 1)/2 = d₁+ω*((x+motionConjugate R g x) 0)/2) :
    ∀ x : E 3,
      inner ℝ (motionChartAxis R) (x+g x) = 2*s ∧
      motionOrthogonalPart (motionChartAxis R) (x-g x) =
        ω • cross3 (motionChartAxis R) (x+g x)+2 • motionChartOffset R d₀ d₁ := by
  intro x
  let e₂ : E 3 := EuclideanSpace.single (2 : Fin 3) 1
  have hconj : motionConjugate R g (R x) = R (g x) := by
    simp
  rcases hgraph (R x) with ⟨hmeanCoord, hdelta₀, hdelta₁⟩
  rw [hconj] at hmeanCoord hdelta₀ hdelta₁
  have hmean : (R (x + g x)) 2 = 2 * s := by
    rw [map_add]
    change ((R x + R (g x)) 2) / 2 = s at hmeanCoord
    nlinarith
  have hdelta₀' : (R (x - g x)) 0 = 2 * d₀ - ω * (R (x + g x)) 1 := by
    rw [map_sub, map_add]
    change ((R x - R (g x)) 0) / 2 =
      d₀ - ω * ((R x + R (g x)) 1) / 2 at hdelta₀
    nlinarith
  have hdelta₁' : (R (x - g x)) 1 = 2 * d₁ + ω * (R (x + g x)) 0 := by
    rw [map_sub, map_add]
    change ((R x - R (g x)) 1) / 2 =
      d₁ + ω * ((R x + R (g x)) 0) / 2 at hdelta₁
    nlinarith
  have hdelta₀'' : (R x - R (g x)) 0 =
      2 * d₀ - ω * ((R x + R (g x)) 1) := by
    simpa only [map_sub, map_add] using hdelta₀'
  have hdelta₁'' : (R x - R (g x)) 1 =
      2 * d₁ + ω * ((R x + R (g x)) 0) := by
    simpa only [map_sub, map_add] using hdelta₁'
  refine ⟨?_, ?_⟩
  · rw [motionChartAxis_inner]
    exact hmean
  · have hrot :
      WithLp.toLp 2 ![(R (x - g x)) 0, (R (x - g x)) 1, 0] =
          ω • cross3 e₂ (R (x + g x)) +
            2 • WithLp.toLp 2 ![d₀, d₁, 0] := by
      ext i
      fin_cases i <;> simp [cross3, e₂, hdelta₀'', hdelta₁''] <;> ring
    apply R.injective
    calc
      R (motionOrthogonalPart (motionChartAxis R) (x - g x)) =
          WithLp.toLp 2 ![(R (x - g x)) 0, (R (x - g x)) 1, 0] := by
        rw [motionChartOrthogonalPart]
        simp
      _ = ω • cross3 e₂ (R (x + g x)) +
          2 • WithLp.toLp 2 ![d₀, d₁, 0] := hrot
      _ = R (ω • cross3 (motionChartAxis R) (x + g x)) +
          R (2 • motionChartOffset R d₀ d₁) := by
        rw [map_smul, map_nsmul, cross3_rotation R hR,
          motionChartAxis_map, motionChartOffset]
        simp [e₂]
      _ = R (ω • cross3 (motionChartAxis R) (x + g x) +
          2 • motionChartOffset R d₀ d₁) := by rw [map_add]
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.NullFlatCalculus
noncomputable section
open scoped BigOperators
open Classical
noncomputable section
namespace DistinctDistances.TrackC
theorem pair_flat_geometry (x y : E 3) :
    ∃ F : Flat 6 3, (F.1 : Set (E 6)) = pairFlatSet x y ∧ maximalNull F := by
  classical
  let a : E 3 := (1 / 2 : ℝ) • (x - y)
  let b : E 3 := (1 / 2 : ℝ) • (x + y)
  let z0 : E 6 := WithLp.toLp 2 (Fin.addCases (motive := fun _ : Fin 6 => ℝ)
    (fun _ => 0) (fun i : Fin 3 => a i))
  let L : E 3 →ₗ[ℝ] E 6 :=
    { toFun := fun w => WithLp.toLp 2 (Fin.addCases (motive := fun _ : Fin 6 => ℝ)
        (fun i : Fin 3 => w i) (fun i : Fin 3 => -cross3 w b i))
      map_add' := by
        intro u v
        apply (WithLp.ext_iff 2).2
        funext i
        cases i using (Fin.addCases (m := 3) (n := 3)) with
        | left i => simp [Fin.addCases_left, cross3] <;> ring_nf
        | right i =>
            simp only [WithLp.ofLp_toLp, WithLp.ofLp_add]
            simp only [Pi.add_apply, Fin.addCases_right]
            fin_cases i <;> simp [cross3] <;> ring_nf
      map_smul' := by
        intro t u
        apply (WithLp.ext_iff 2).2
        funext i
        cases i using (Fin.addCases (m := 3) (n := 3)) with
        | left i => simp [Fin.addCases_left, cross3] <;> ring_nf
        | right i =>
            simp only [WithLp.ofLp_toLp, WithLp.ofLp_smul]
            simp only [Pi.smul_apply, Fin.addCases_right, RingHom.id_apply]
            fin_cases i <;> simp [cross3] <;> ring_nf }
  have hw0 : wCoord z0 = 0 := by
    ext i
    change Fin.addCases (motive := fun _ : Fin 6 => ℝ)
      (fun _ : Fin 3 => 0) (fun j : Fin 3 => a j) (Fin.castAdd 3 i) = 0
    exact Fin.addCases_left i
  have hc0 : cCoord z0 = a := by
    ext i
    change Fin.addCases (motive := fun _ : Fin 6 => ℝ)
      (fun _ : Fin 3 => 0) (fun j : Fin 3 => a j) (Fin.natAdd 3 i) = a i
    exact Fin.addCases_right i
  have hwL (w : E 3) : wCoord (L w) = w := by
    ext i
    change Fin.addCases (motive := fun _ : Fin 6 => ℝ)
      (fun j : Fin 3 => w j) (fun j : Fin 3 => -cross3 w b j) (Fin.castAdd 3 i) = w i
    exact Fin.addCases_left i
  have hcL (w : E 3) : cCoord (L w) = -cross3 w b := by
    ext i
    change Fin.addCases (motive := fun _ : Fin 6 => ℝ)
      (fun j : Fin 3 => w j) (fun j : Fin 3 => -cross3 w b j) (Fin.natAdd 3 i) =
        -cross3 w b i
    exact Fin.addCases_right i
  have hwAdd (u v : E 6) : wCoord (u + v) = wCoord u + wCoord v := by
    ext i
    simp [wCoord]
  have hcAdd (u v : E 6) : cCoord (u + v) = cCoord u + cCoord v := by
    ext i
    simp [cCoord]
  have hwSub (u v : E 6) : wCoord (u - v) = wCoord u - wCoord v := by
    ext i
    simp [wCoord]
  have hcSub (u v : E 6) : cCoord (u - v) = cCoord u - cCoord v := by
    ext i
    simp [cCoord]
  have hsplitExt {u v : E 6} (hw : wCoord u = wCoord v) (hc : cCoord u = cCoord v) :
      u = v := by
    apply (WithLp.ext_iff 2).2
    funext i
    cases i using (Fin.addCases (m := 3) (n := 3)) with
    | left i => simpa [wCoord] using congrArg (fun q : E 3 => q i) hw
    | right i => simpa [cCoord] using congrArg (fun q : E 3 => q i) hc
  have hLinj : Function.Injective L := by
    intro u v huv
    have h := congrArg wCoord huv
    rw [hwL, hwL] at h
    exact h
  let D : Submodule ℝ (E 6) := LinearMap.range L
  let Aflat : AffineSubspace ℝ (E 6) := AffineSubspace.mk' z0 D
  have hDfin : Module.finrank ℝ D = 3 := by
    dsimp [D]
    rw [LinearMap.finrank_range_of_inj hLinj]
    simp [E]
  have hAflatfin : Module.finrank ℝ Aflat.direction = 3 := by
    rw [AffineSubspace.direction_mk']
    exact hDfin
  let F : Flat 6 3 := ⟨Aflat, AffineSubspace.mk'_nonempty z0 D, hAflatfin⟩
  have hset : (F.1 : Set (E 6)) = pairFlatSet x y := by
    ext z
    constructor
    · intro hz
      have hzD : z -ᵥ z0 ∈ D := by
        change z ∈ Aflat at hz
        simpa [Aflat] using hz
      obtain ⟨w, hw⟩ := LinearMap.mem_range.mp hzD
      have hzEq : z = L w +ᵥ z0 := by
        calc
          z = (z -ᵥ z0) +ᵥ z0 := by rw [vsub_vadd]
          _ = L w +ᵥ z0 := by rw [hw]
      have hwz : wCoord z = w := by
        rw [hzEq, vadd_eq_add, hwAdd, hwL, hw0]
        simp
      have hcz : cCoord z = a - cross3 w b := by
        rw [hzEq, vadd_eq_add, hcAdd, hcL, hc0]
        abel
      change a = cross3 (wCoord z) b + cCoord z
      rw [hwz, hcz]
      abel
    · intro hz
      change a = cross3 (wCoord z) b + cCoord z at hz
      let w := wCoord z
      have hwz : wCoord (z -ᵥ z0) = w := by
        rw [vsub_eq_sub, hwSub, hw0]
        simp [w]
      have hcz : cCoord (z -ᵥ z0) = -cross3 w b := by
        rw [vsub_eq_sub, hcSub, hc0]
        have haux : cCoord z = a - cross3 w b := by
          calc
            cCoord z = (cross3 w b + cCoord z) - cross3 w b := by abel
            _ = a - cross3 w b := by rw [← hz]
        rw [haux]
        abel
      have hL : L w = z -ᵥ z0 := by
        apply hsplitExt
        · rw [hwL, hwz]
        · rw [hcL, hcz]
      change z ∈ Aflat
      rw [AffineSubspace.mem_mk']
      exact LinearMap.mem_range.mpr ⟨w, hL⟩
  have hcrossDot (w : E 3) :
      ∑ i : Fin 3, w i * cross3 w b i = 0 := by
    simp [cross3, Fin.sum_univ_succ]
    ring_nf
  have hnull : maximalNull F := by
    intro z hz
    rw [AffineSubspace.direction_mk'] at hz
    change z ∈ LinearMap.range L at hz
    obtain ⟨w, rfl⟩ := LinearMap.mem_range.mp hz
    simp [splitQuadratic, hwL, hcL, hcrossDot]
  exact ⟨F, hset, hnull⟩
private def affineLinePolynomial {n : ℕ} (x v : E n) (f : Poly n) : Polynomial ℝ :=
  MvPolynomial.eval₂Hom (algebraMap ℝ (Polynomial ℝ))
    (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i)) f
private theorem affineLinePolynomial_eval {n : ℕ} (x v : E n) (f : Poly n) (t : ℝ) :
    (affineLinePolynomial x v f).eval t = evalR f (x + t • v) := by
  let q : Polynomial ℝ →+* ℝ := Polynomial.evalRingHom t
  let vars : Fin n → Polynomial ℝ := fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i)
  change q (MvPolynomial.eval₂ (algebraMap ℝ (Polynomial ℝ)) vars f) = _
  rw [MvPolynomial.eval₂_comp_right q (algebraMap ℝ (Polynomial ℝ)) vars f]
  rw [MvPolynomial.eval₂_eq_eval_map]
  rw [MvPolynomial.map_map]
  have hcoeff : q.comp (algebraMap ℝ (Polynomial ℝ)) = RingHom.id ℝ := by
    ext a
    simp [q]
  rw [hcoeff, MvPolynomial.map_id]
  have hvars : q ∘ vars = fun i => (x + t • v) i := by
    funext i
    simp [vars, q, E, Pi.add_apply, Pi.smul_apply]
    ring
  rw [hvars]
  rfl
private theorem affineLinePolynomial_monomial_degree {n : ℕ} (x v : E n)
    (s : Fin n →₀ ℕ) (a : ℝ) :
    (MvPolynomial.eval₂Hom (algebraMap ℝ (Polynomial ℝ))
      (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i))
      (MvPolynomial.monomial s a)).natDegree ≤ s.sum fun _ e => e := by
  rw [MvPolynomial.eval₂Hom_monomial]
  let vars : Fin n → Polynomial ℝ := fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i)
  have hvars (i : Fin n) : (vars i).natDegree ≤ 1 := by
    dsimp [vars]
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    apply max_le
    · simp
    · exact (Polynomial.natDegree_mul_le).trans (by simp)
  have hprod : (s.prod fun i e => vars i ^ e).natDegree ≤ s.sum fun _ e => e := by
    rw [Finsupp.prod]
    calc
      (∏ i ∈ s.support, vars i ^ s i).natDegree ≤
          ∑ i ∈ s.support, (vars i ^ s i).natDegree :=
            Polynomial.natDegree_prod_le s.support (fun i => vars i ^ s i)
      _ ≤ ∑ i ∈ s.support, s i := by
        apply Finset.sum_le_sum
        intro i hi
        exact (Polynomial.natDegree_pow_le_of_le _ (hvars i)).trans_eq (Nat.mul_one _)
      _ = s.sum fun _ e => e := by simp [Finsupp.sum]
  have hconst : (algebraMap ℝ (Polynomial ℝ) a).natDegree ≤ 0 := by
    simp
  calc
    (algebraMap ℝ (Polynomial ℝ) a * s.prod fun i e => vars i ^ e).natDegree ≤
        (algebraMap ℝ (Polynomial ℝ) a).natDegree + (s.prod fun i e => vars i ^ e).natDegree :=
          Polynomial.natDegree_mul_le
    _ ≤ 0 + (s.sum fun _ e => e) := Nat.add_le_add hconst hprod
    _ = s.sum fun _ e => e := by simp
private theorem affineLinePolynomial_natDegree_le {n : ℕ} (x v : E n) (f : Poly n) :
    (affineLinePolynomial x v f).natDegree ≤ f.totalDegree := by
  have hrepr : affineLinePolynomial x v f =
      ∑ s ∈ f.support, MvPolynomial.eval₂Hom (algebraMap ℝ (Polynomial ℝ))
        (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i))
        (MvPolynomial.monomial s (f.coeff s)) := by
    change MvPolynomial.eval₂Hom (algebraMap ℝ (Polynomial ℝ))
        (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (v i)) f = _
    conv_lhs => rw [f.as_sum]
    simp only [map_sum]
  rw [hrepr]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs =>
    (affineLinePolynomial_monomial_degree x v s (f.coeff s)).trans
      (MvPolynomial.le_totalDegree hs)
private theorem exists_generic_flat_direction {n k : ℕ} (H : Flat n (k + 1))
    (P : Finset (Flat n k)) (hsub : ∀ h ∈ P, h.1 ≤ H.1) (x : E n) (hx : x ∈ H.1)
    (hxnone : ∀ h ∈ P, x ∉ h.1) :
    ∃ v ∈ H.1.direction,
  (∀ h ∈ P, v ∉ h.1.direction) ∧
      (∀ h₁ ∈ P, ∀ h₂ ∈ P, h₁ ≠ h₂ → ∀ t : ℝ,
        ¬ (x + t • v ∈ h₁.1 ∧ x + t • v ∈ h₂.1)) := by
  classical
  let I := Sum (↥P) (↥P.offDiag)
  let bad : I → Submodule ℝ H.1.direction := fun i =>
    match i with
    | .inl h => Submodule.comap H.1.direction.subtype h.1.1.direction
    | .inr q => Submodule.comap H.1.direction.subtype
        (vectorSpan ℝ
          (insert x ((q.1.1.1 ⊓ q.1.2.1 : AffineSubspace ℝ (E n)) : Set (E n))))
  have hbad : ∀ i, bad i ≠ ⊤ := by
    intro i
    cases i with
    | inl h =>
        intro htop
        have hle : H.1.direction ≤ h.1.1.direction :=
          (Submodule.comap_subtype_eq_top.mp htop)
        have hdirle : h.1.1.direction ≤ H.1.direction :=
          AffineSubspace.direction_le (hsub h.1 h.2)
        have heq : h.1.1.direction = H.1.direction := le_antisymm hdirle hle
        have hrank := congrArg (fun V : Submodule ℝ (E n) => Module.finrank ℝ V) heq
        rw [h.1.2.2, H.2.2] at hrank
        omega
    | inr q =>
        let a : Flat n k := q.1.1
        let b : Flat n k := q.1.2
        let J : AffineSubspace ℝ (E n) := a.1 ⊓ b.1
        let W : Submodule ℝ (E n) :=
          vectorSpan ℝ (insert x (J : Set (E n)))
        have hq := Finset.mem_offDiag.mp q.2
        rcases hq with ⟨ha, hb, hab⟩
        have haH : a.1 ≤ H.1 := hsub a ha
        have hbH : b.1 ≤ H.1 := hsub b hb
        have hJH : J ≤ H.1 := le_trans inf_le_left haH
        have hsubW : insert x (J : Set (E n)) ⊆ (H.1 : Set (E n)) := by
          intro y hy
          rcases Set.mem_insert_iff.mp hy with rfl | hy
          · exact hx
          · exact hJH hy
        have hWle : W ≤ H.1.direction := by
          change vectorSpan ℝ (insert x (J : Set (E n))) ≤ H.1.direction
          rw [← direction_affineSpan]
          exact AffineSubspace.direction_le (affineSpan_le_of_subset_coe hsubW)
        have hWrank : Module.finrank ℝ W ≤ k := by
          by_cases hJ : (J : Set (E n)).Nonempty
          · have hJlt : J < a.1 := by
              refine lt_of_le_of_ne inf_le_left ?_
              intro hEq
              have hable : a.1 ≤ b.1 := by
                intro y hy
                have hyJ : y ∈ J := by simpa [hEq] using hy
                exact (AffineSubspace.mem_inf_iff y a.1 b.1).mp hyJ |>.2
              have hdirle : a.1.direction ≤ b.1.direction :=
                AffineSubspace.direction_le hable
              have hdireq : a.1.direction = b.1.direction :=
                Submodule.eq_of_le_of_finrank_eq hdirle (by rw [a.2.2, b.2.2])
              obtain ⟨y, hy⟩ := a.2.1
              have hab' : a.1 = b.1 :=
                AffineSubspace.ext_of_direction_eq hdireq ⟨y, hy, hable hy⟩
              have hab'' : a = b := Subtype.ext hab'
              exact hab hab''
            have hJdir : J.direction < a.1.direction :=
              AffineSubspace.direction_lt_of_nonempty hJlt hJ
            have hJrank : Module.finrank ℝ J.direction < k := by
              calc
                Module.finrank ℝ J.direction < Module.finrank ℝ a.1.direction :=
                  Submodule.finrank_lt_finrank_of_lt hJdir
                _ = k := a.2.2
            calc
              Module.finrank ℝ W ≤ Module.finrank ℝ J.direction + 1 :=
                finrank_vectorSpan_insert_le J x
              _ ≤ k := by omega
          · have hJempty : (J : Set (E n)) = ∅ := Set.not_nonempty_iff_eq_empty.mp hJ
            have hWbot : W = ⊥ := by
              simp [W, hJempty, vectorSpan_def]
            rw [hWbot, finrank_bot]
            exact Nat.zero_le _
        intro htop
        have hVleW : H.1.direction ≤ W := Submodule.comap_subtype_eq_top.mp htop
        have hVW : W = H.1.direction := le_antisymm hWle hVleW
        have hrank := congrArg (fun V : Submodule ℝ (E n) => Module.finrank ℝ V) hVW
        rw [H.2.2] at hrank
        omega
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hbad
  refine ⟨v, v.property, ?_, ?_⟩
  · intro h hh
    have := hv (Sum.inl ⟨h, hh⟩)
    simpa [bad] using this
  · intro h₁ hh₁ h₂ hh₂ hne t hboth
    let q : ↥P.offDiag :=
      ⟨(h₁, h₂), Finset.mem_offDiag.mpr ⟨hh₁, hh₂, hne⟩⟩
    let J : AffineSubspace ℝ (E n) := h₁.1 ⊓ h₂.1
    let W : Submodule ℝ (E n) :=
      vectorSpan ℝ (insert x (J : Set (E n)))
    have hnotW : (v : E n) ∉ W := by
      have h := hv (Sum.inr q)
      simpa [bad, q, J, W] using h
    have hJ : x + t • (v : E n) ∈ J :=
      (AffineSubspace.mem_inf_iff _ _ _).2 hboth
    by_cases ht : t = 0
    · subst t
      exact hxnone h₁ hh₁ (by simpa using hboth.1)
    · have hdiff : (x + t • (v : E n)) -ᵥ x ∈ W :=
        vsub_mem_vectorSpan ℝ (Set.mem_insert_of_mem x hJ)
          (Set.mem_insert x (J : Set (E n)))
      have hmul : t • (v : E n) ∈ W := by
        simpa [W, vectorSpan_def, vsub_eq_sub] using hdiff
      have hvW : (v : E n) ∈ W := (W.smul_mem_iff ht).mp hmul
      exact hnotW hvW
theorem polynomial_many_hyperplanes (n k : ℕ) (H : Flat n (k + 1))
    (P : Finset (Flat n k)) (f : Poly n)
    (hP : ∀ h ∈ P, h.1 ≤ H.1 ∧ onPolynomial f h) (hdeg : f.totalDegree < P.card) :
    onPolynomial f H := by
  classical
  intro x hx
  by_cases hxP : ∃ h ∈ P, x ∈ h.1
  · rcases hxP with ⟨h, hh, hx⟩
    exact (hP h hh).2 x hx
  · have hxnone : ∀ h ∈ P, x ∉ h.1 := by
      intro h hh hx
      exact hxP ⟨h, hh, hx⟩
    have hsub : ∀ h ∈ P, h.1 ≤ H.1 := fun h hh => (hP h hh).1
    obtain ⟨v, hvH, hvflat, hvpair⟩ :=
      exists_generic_flat_direction H P hsub x hx hxnone
    let L : AffineSubspace ℝ (E n) :=
      AffineSubspace.mk' x (Submodule.span ℝ {(v : E n)})
    have hspanH : Submodule.span ℝ {(v : E n)} ≤ H.1.direction := by
      refine Submodule.span_le.2 ?_
      intro w hw
      have hw' : w = (v : E n) := by simpa using hw
      rw [hw']
      exact hvH
    have hLle : L ≤ H.1 := by
      change AffineSubspace.mk' x (Submodule.span ℝ {(v : E n)}) ≤ H.1
      rw [← AffineSubspace.mk'_eq hx]
      exact (AffineSubspace.mk'_le_mk'_iff x).2 hspanH
    have hlineInter (h : Flat n k) (hh : h ∈ P) :
        ((h.1 : Set (E n)) ∩ (L : Set (E n))).Nonempty := by
      have hdirle : h.1.direction ≤ H.1.direction :=
        AffineSubspace.direction_le (hsub h hh)
      have hnot : (v : E n) ∉ h.1.direction := hvflat h hh
      have hsupdim := Submodule.finrank_sup_span_singleton hnot
      rw [h.2.2] at hsupdim
      have hsup_le : h.1.direction ⊔ Submodule.span ℝ {(v : E n)} ≤ H.1.direction :=
        sup_le hdirle hspanH
      have hsup_eq : h.1.direction ⊔ Submodule.span ℝ {(v : E n)} = H.1.direction := by
        apply Submodule.eq_of_le_of_finrank_eq hsup_le
        rw [hsupdim, H.2.2]
      have hjoin_le : h.1 ⊔ L ≤ H.1 := sup_le (hsub h hh) hLle
      have hdir_join : (h.1 ⊔ L).direction = H.1.direction := by
        apply le_antisymm (AffineSubspace.direction_le hjoin_le)
        calc
          H.1.direction = h.1.direction ⊔ L.direction := by
            simpa [L, AffineSubspace.direction_mk'] using hsup_eq.symm
          _ ≤ (h.1 ⊔ L).direction := AffineSubspace.sup_direction_le _ _
      have hjoin_nonempty : ((h.1 ⊔ L : AffineSubspace ℝ (E n)) : Set (E n)).Nonempty := by
        obtain ⟨y, hy⟩ := h.2.1
        exact ⟨y, (le_sup_left : h.1 ≤ h.1 ⊔ L) hy⟩
      have hjoin_eq : h.1 ⊔ L = H.1 :=
        AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdir_join hjoin_nonempty hjoin_le
      by_contra hdis
      have hempty : ((h.1 : Set (E n)) ∩ (L : Set (E n))) = ∅ :=
        Set.not_nonempty_iff_eq_empty.mp hdis
      have hlt := AffineSubspace.sup_direction_lt_of_nonempty_of_inter_empty
        h.2.1 (AffineSubspace.mk'_nonempty x _) hempty
      rw [hjoin_eq] at hlt
      have hlt' : h.1.direction ⊔ Submodule.span ℝ {(v : E n)} < H.1.direction := by
        simpa [L, AffineSubspace.direction_mk'] using hlt
      rw [hsup_eq] at hlt'
      exact (lt_irrefl _) hlt'
    let linePoint : ℝ → E n := fun t => x + t • (v : E n)
    have hparameter (h : ↥P) : ∃ t : ℝ, linePoint t ∈ h.1.1 := by
      obtain ⟨y, hy⟩ := hlineInter h.1 h.2
      have hyline : y -ᵥ x ∈ Submodule.span ℝ {(v : E n)} := by
        simpa [L, AffineSubspace.mem_mk'] using hy.2
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hyline
      refine ⟨t, ?_⟩
      have hyEq : y = x + t • (v : E n) := by
        calc
          y = (y -ᵥ x) +ᵥ x := (vsub_vadd y x).symm
          _ = t • (v : E n) +ᵥ x := by rw [ht]
          _ = x + t • (v : E n) := by simp [vadd_eq_add, add_comm]
      simpa [linePoint, hyEq] using hy.1
    let τ : ↥P → ℝ := fun h => Classical.choose (hparameter h)
    have hτmem (h : ↥P) : linePoint (τ h) ∈ h.1.1 :=
      Classical.choose_spec (hparameter h)
    have hτinj : Function.Injective τ := by
      intro h₁ h₂ heq
      by_contra hne
      have hflatne : h₁.1 ≠ h₂.1 := by
        intro hflat
        exact hne (Subtype.ext hflat)
      have havoid := hvpair h₁.1 h₁.2 h₂.1 h₂.2 hflatne (τ h₁)
      apply havoid
      refine ⟨hτmem h₁, ?_⟩
      simpa [linePoint, heq] using hτmem h₂
    let roots : Finset ℝ := Finset.univ.image τ
    have hroot : ∀ r ∈ roots, (affineLinePolynomial x v f).eval r = 0 := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨h, -, rfl⟩
      rw [affineLinePolynomial_eval]
      exact (hP h.1 h.2).2 (linePoint (τ h)) (hτmem h)
    have hrootsCard : roots.card = P.card := by
      dsimp [roots]
      rw [Finset.card_image_of_injective _ hτinj]
      simp
    have hdegree : (affineLinePolynomial x v f).natDegree < roots.card := by
      rw [hrootsCard]
      exact (affineLinePolynomial_natDegree_le x v f).trans_lt hdeg
    have hpzero : affineLinePolynomial x v f = 0 :=
      Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero'
        (affineLinePolynomial x v f) roots hroot hdegree
    have hzeroEval : (affineLinePolynomial x v f).eval 0 = 0 := by
      simpa using congrArg (fun p : Polynomial ℝ => p.eval 0) hpzero
    rw [affineLinePolynomial_eval] at hzeroEval
    simpa using hzeroEval
theorem raised_gradient_null_flat (H : Flat 6 3) (hnull : maximalNull H)
    (f : Poly 6) (hf : onPolynomial f H) (z : E 6) (hz : z ∈ H.1) :
    raisedGradient f z ∈ H.1.direction := by
  classical
  let D : Submodule ℝ (E 6) := H.1.direction
  have hDfin : Module.finrank ℝ D = 3 := H.2.2
  let gradVec : E 6 := WithLp.toLp 2 (fun i => evalR (MvPolynomial.pderiv i f) z)
  let σ : Fin 6 → Fin 6 := Fin.addCases (motive := fun _ : Fin 6 => Fin 6)
    (fun i : Fin 3 => i.natAdd 3) (fun i : Fin 3 => i.castAdd 3)
  have hσleft (i : Fin 3) : σ (i.castAdd 3) = i.natAdd 3 := by
    change Fin.addCases (motive := fun _ : Fin 6 => Fin 6)
      (fun j : Fin 3 => j.natAdd 3) (fun j : Fin 3 => j.castAdd 3) (i.castAdd 3) = _
    exact Fin.addCases_left i
  have hσright (i : Fin 3) : σ (i.natAdd 3) = i.castAdd 3 := by
    change Fin.addCases (motive := fun _ : Fin 6 => Fin 6)
      (fun j : Fin 3 => j.natAdd 3) (fun j : Fin 3 => j.castAdd 3) (i.natAdd 3) = _
    exact Fin.addCases_right i
  have hAddNat (i : Fin 3) : i.addNat 3 = i.natAdd 3 := by
    apply Fin.ext
    simp
  have hcasesRightNat (i : Fin 3) :
      Fin.addCases (motive := fun _ : Fin 6 => Fin 6)
        (fun j : Fin 3 => j.addNat 3) (fun j : Fin 3 => j.castAdd 3) (i.natAdd 3) =
        i.castAdd 3 := Fin.addCases_right i
  have hcasesRightAdd (i : Fin 3) :
      Fin.addCases (motive := fun _ : Fin 6 => Fin 6)
        (fun j : Fin 3 => j.addNat 3) (fun j : Fin 3 => j.castAdd 3) (i.addNat 3) =
        i.castAdd 3 := by
    have h := hcasesRightNat i
    rw [← hAddNat i] at h
    exact h
  let J : E 6 →ₗ[ℝ] E 6 :=
    { toFun := fun x => WithLp.toLp 2 (fun i => x (σ i))
      map_add' := by
        intro x y
        apply (WithLp.ext_iff 2).2
        funext i
        simp [σ]
      map_smul' := by
        intro r x
        apply (WithLp.ext_iff 2).2
        funext i
        simp [σ] }
  have hJw (x : E 6) : wCoord (J x) = cCoord x := by
    ext i
    change x (σ (i.castAdd 3)) = x (i.natAdd 3)
    rw [hσleft]
  have hJc (x : E 6) : cCoord (J x) = wCoord x := by
    ext i
    change x (σ (i.natAdd 3)) = x (i.castAdd 3)
    rw [hσright]
  have hsplitExt {a b : E 6} (hw : wCoord a = wCoord b) (hc : cCoord a = cCoord b) : a = b := by
    apply (WithLp.ext_iff 2).2
    funext i
    cases i using (Fin.addCases (m := 3) (n := 3)) with
    | left i => simpa [wCoord] using congrArg (fun q : E 3 => q i) hw
    | right i => simpa [cCoord] using congrArg (fun q : E 3 => q i) hc
  have hJinvol (x : E 6) : J (J x) = x := by
    apply hsplitExt
    · rw [hJw, hJc]
    · rw [hJc, hJw]
  have hRaised : raisedGradient f z = J gradVec := by
    apply hsplitExt
    · ext i
      simp [wCoord, cCoord, raisedGradient, gradVec, J, σ, Fin.addCases_left,
        Fin.addCases_right, WithLp.ofLp_toLp]
    · ext i
      simp [cCoord, wCoord, raisedGradient, gradVec, J, σ, Fin.addCases_left,
        Fin.addCases_right, WithLp.ofLp_toLp]
      rw [hAddNat i, Fin.addCases_right]
      rw [hcasesRightNat i]
  have hwAdd (a b : E 6) : wCoord (a + b) = wCoord a + wCoord b := by
    ext i
    simp [wCoord]
  have hcAdd (a b : E 6) : cCoord (a + b) = cCoord a + cCoord b := by
    ext i
    simp [cCoord]
  have hquad (a b : E 6) : splitQuadratic (a + b) = splitQuadratic a + splitQuadratic b +
      ∑ i : Fin 3, (wCoord a i * cCoord b i + cCoord a i * wCoord b i) := by
    simp only [splitQuadratic, hwAdd, hcAdd]
    calc
      (∑ i : Fin 3, (wCoord a i + wCoord b i) * (cCoord a i + cCoord b i)) =
          ∑ i : Fin 3, (wCoord a i * cCoord a i + wCoord b i * cCoord b i +
            (wCoord a i * cCoord b i + cCoord a i * wCoord b i)) := by
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = _ := by simp [Finset.sum_add_distrib, add_assoc]
  have hinnerJ (a b : E 6) :
      inner ℝ (J a) b = ∑ i : Fin 3, (wCoord a i * cCoord b i + cCoord a i * wCoord b i) := by
    rw [PiLp.inner_apply]
    change (∑ i : Fin (3 + 3), inner ℝ ((J a) i) (b i)) = _
    simp only [Fin.sum_univ_add]
    rw [← Finset.sum_add_distrib]
    simp [J, σ, hσleft, hσright, wCoord, cCoord, Fin.addCases_left, Fin.addCases_right,
      WithLp.ofLp_toLp, mul_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hcasesRightAdd]
    ring
  have horth (a b : E 6) (ha : a ∈ D) (hb : b ∈ D) : inner ℝ (J a) b = 0 := by
    rw [hinnerJ]
    have ha0 : splitQuadratic a = 0 := hnull a ha
    have hb0 : splitQuadratic b = 0 := hnull b hb
    have hab0 : splitQuadratic (a + b) = 0 := hnull (a + b) (D.add_mem ha hb)
    rw [hquad a b] at hab0
    linarith
  have hMapLe : D.map J ≤ Dᗮ := by
    intro x hx
    rcases Submodule.mem_map.mp hx with ⟨a, ha, rfl⟩
    rw [Submodule.mem_orthogonal']
    intro b hb
    exact horth a b ha hb
  let JEquiv : E 6 ≃ₗ[ℝ] E 6 := LinearEquiv.ofInvolutive J hJinvol
  have hJLin : (JEquiv : E 6 →ₗ[ℝ] E 6) = J := rfl
  have hMapFin : Module.finrank ℝ (D.map J) = 3 := by
    calc
      Module.finrank ℝ (D.map J) = Module.finrank ℝ D := by
        rw [← hJLin, LinearEquiv.finrank_map_eq JEquiv D]
      _ = 3 := hDfin
  have hOrthFin : Module.finrank ℝ Dᗮ = 3 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal D
    have hE : Module.finrank ℝ (E 6) = 6 := by simp [E]
    rw [hDfin, hE] at hsum
    omega
  have hMapEq : D.map J = Dᗮ :=
    Submodule.eq_of_le_of_finrank_eq hMapLe (by rw [hMapFin, hOrthFin])
  have hDirectionDerivative (u : E 6) (hu : u ∈ D) :
      ∑ i : Fin 6, u i * evalR (MvPolynomial.pderiv i f) z = 0 := by
    let subst : Fin 6 → Polynomial ℝ := fun i =>
      Polynomial.C (z i) + Polynomial.C (u i) * Polynomial.X
    let φ : Poly 6 →ₐ[ℝ] Polynomial ℝ := MvPolynomial.aeval subst
    letI : Algebra (Poly 6) (Polynomial ℝ) := φ.toRingHom.toAlgebra
    let Ddir : Derivation ℝ (Poly 6) (Poly 6) :=
      MvPolynomial.mkDerivation ℝ (fun i => MvPolynomial.C (u i))
    let φlin : Poly 6 →ₗ[Poly 6] Polynomial ℝ :=
      { toFun := φ
        map_add' := map_add φ
        map_smul' := by
          intro a p
          change φ (a * p) = φ a * φ p
          exact map_mul φ a p }
    let Dpush : Derivation ℝ (Poly 6) (Polynomial ℝ) := φlin.compDer Ddir
    let Dsub : Derivation ℝ (Poly 6) (Polynomial ℝ) :=
      { toLinearMap :=
          { toFun := fun p => Polynomial.derivative (φ p)
            map_add' := by intro p q; simp
            map_smul' := by intro r p; simp }
        map_one_eq_zero' := by simp
        leibniz' := by
          intro p q
          change Polynomial.derivative (φ (p * q)) =
            φ p * Polynomial.derivative (φ q) + φ q * Polynomial.derivative (φ p)
          rw [map_mul φ, Polynomial.derivative_mul]
          ring }
    have hDsubX (i : Fin 6) : Dsub (MvPolynomial.X i) = Polynomial.C (u i) := by
      simp [Dsub, φ, subst, Polynomial.derivative_add]
    have hDpushX (i : Fin 6) : Dpush (MvPolynomial.X i) = Polynomial.C (u i) := by
      simp [Dpush, φlin, Ddir]
    have hDsub : Dsub = Dpush := by
      apply MvPolynomial.derivation_ext
      intro i
      exact (hDsubX i).trans (hDpushX i).symm
    have hchain : Polynomial.derivative (φ f) = φ (Ddir f) := by
      have h := congrArg (fun d : Derivation ℝ (Poly 6) (Polynomial ℝ) => d f) hDsub
      simpa [Dsub, Dpush, φlin] using h
    have hDdir : Ddir f = ∑ i : Fin 6, u i • MvPolynomial.pderiv i f := by
      have hder : Ddir = ∑ i : Fin 6, u i • MvPolynomial.pderiv i := by
        apply MvPolynomial.derivation_ext
        intro j
        simp [Ddir, Pi.single_apply, Finset.sum_ite_eq', MvPolynomial.C_eq_smul_one]
      exact congrArg (fun d : Derivation ℝ (Poly 6) (Poly 6) => d f) hder
    have hEvalSubst (t : ℝ) (p : Poly 6) :
        Polynomial.eval t (φ p) = evalR p (z + t • u) := by
      change Polynomial.eval t (MvPolynomial.aeval subst p) =
        MvPolynomial.eval (fun i => (z + t • u) i) p
      rw [MvPolynomial.aeval_def]
      change (Polynomial.evalRingHom t) (MvPolynomial.eval₂
        (algebraMap ℝ (Polynomial ℝ)) subst p) = _
      rw [MvPolynomial.eval₂_comp_right, MvPolynomial.eval₂_map]
      have hk : (Polynomial.evalRingHom t).comp (algebraMap ℝ (Polynomial ℝ)) =
          RingHom.id ℝ := by
        ext r
        simp
      rw [hk]
      have hvars : (Polynomial.evalRingHom t ∘ subst) = fun i => (z + t • u) i := by
        funext i
        change Polynomial.eval t
          (Polynomial.C (z i) + Polynomial.C (u i) * Polynomial.X) = (z + t • u) i
        have hcoord : (z + t • u) i = z i + t * u i := by simp
        rw [hcoord]
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
          Polynomial.eval_X]
        ring
      rw [hvars, MvPolynomial.eval₂_eq_eval_map]
      rw [MvPolynomial.map_id]
    have hpath (t : ℝ) : Polynomial.eval t (φ f) = 0 := by
      have hpoint : z + t • u ∈ H.1 := by
        have hu' : t • u ∈ H.1.direction := Submodule.smul_mem _ _ hu
        have h := AffineSubspace.vadd_mem_of_mem_direction hu' hz
        simpa [vadd_eq_add, add_comm] using h
      have hvan := hf (z + t • u) hpoint
      rw [hEvalSubst t f]
      exact hvan
    have hderivConst : deriv (fun t : ℝ => Polynomial.eval t (φ f)) 0 = 0 := by
      rw [show (fun t : ℝ => Polynomial.eval t (φ f)) = fun _ => (0 : ℝ) from funext hpath]
      simp
    have hderivEval : Polynomial.eval 0 (Polynomial.derivative (φ f)) = 0 := by
      have h := (φ f).hasDerivAt (0 : ℝ)
      calc
        Polynomial.eval 0 (Polynomial.derivative (φ f)) = deriv (fun t : ℝ => Polynomial.eval t (φ f)) 0 :=
          h.deriv.symm
        _ = 0 := hderivConst
    have hEvalD : Polynomial.eval 0 (φ (Ddir f)) =
        ∑ i : Fin 6, u i * evalR (MvPolynomial.pderiv i f) z := by
      rw [hDdir, hEvalSubst]
      simp [evalR]
    rw [hchain, hEvalD] at hderivEval
    exact hderivEval
  have hgradOrth : gradVec ∈ Dᗮ := by
    rw [Submodule.mem_orthogonal']
    intro u hu
    have h := hDirectionDerivative u hu
    simpa [gradVec, PiLp.inner_apply, mul_comm] using h
  have hgradMap : gradVec ∈ D.map J := by rw [hMapEq]; exact hgradOrth
  obtain ⟨v, hvD, hvEq⟩ := Submodule.mem_map.mp hgradMap
  have hJraised : J (raisedGradient f z) = gradVec := by
    rw [hRaised]
    exact hJinvol gradVec
  have hEq : raisedGradient f z = v := by
    apply JEquiv.injective
    calc
      J (raisedGradient f z) = gradVec := hJraised
      _ = J v := hvEq.symm
  rw [hEq]
  exact hvD
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.MappedPolynomialPropagation
noncomputable section
open Classical
noncomputable section
namespace DistinctDistances.TrackC
theorem polynomial_on_mapped_line (φ : E 3 →ᵃ[ℝ] E 6)
    (hφ : Function.Injective φ) (l : Line 3) (Z : Finset (E 3)) (f : Poly 6)
    (hZ : ∀ u ∈ Z, u ∈ l.1 ∧ evalR f (φ u) = 0)
    (hdeg : f.totalDegree < Z.card) :
    onPolynomial f (mapped_parameter_flat φ hφ l) := by
  apply polynomial_line_zeros 6 f (mapped_parameter_flat φ hφ l) (Z.image φ)
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
    refine ⟨?_,(hZ u hu).2⟩
    change φ u ∈ ((mapped_parameter_flat φ hφ l).1 : Set (E 6))
    rw [mapped_parameter_flat_coe]
    exact Set.mem_image_of_mem φ (hZ u hu).1
  · rwa [Finset.card_image_of_injective _ hφ]
theorem polynomial_on_mapped_anchor (φ : E 3 →ᵃ[ℝ] E 6)
    (hφ : Function.Injective φ) (H : Plane 3) (Z : Finset (E 3))
    (L : Finset (Line 3)) (f : Poly 6) (ℓ ρ : ℝ)
    (hℓ : 0 < ℓ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hZcard : ρ*ℓ^2 ≤ (Z.card : ℝ)) (hLcard : (L.card : ℝ) ≤ 2*ℓ)
    (hLplane : ∀ l ∈ L, (l.1 : Set (E 3)) ⊆ H.1)
    (hleft : ∀ u ∈ Z, 2 ≤ (L.filter (fun l => u ∈ l.1)).card)
    (hright : ∀ l ∈ L, ((Z.filter (fun u => u ∈ l.1)).card : ℝ) ≤ 2*ℓ)
    (hzero : ∀ u ∈ Z, evalR f (φ u) = 0)
    (hdeg : (f.totalDegree : ℝ) < ρ*ℓ/4) :
    onPolynomial f (mapped_parameter_flat φ hφ H) := by
  obtain ⟨L',hL'sub,hL'card,hL'rich⟩ := arrangement_rich_members Z L
    (fun u l => u ∈ l.1) ℓ ρ hℓ hρ hρ1 hZcard hLcard hleft hright
  let Q := L'.image (mapped_parameter_flat φ hφ)
  have hQcard : Q.card = L'.card := by
    dsimp [Q]
    rw [Finset.card_image_of_injective _ (mapped_parameter_flat_injective φ hφ)]
  apply polynomial_many_hyperplanes 6 1 (mapped_parameter_flat φ hφ H) Q f
  · intro m hm
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hm
    refine ⟨?_,?_⟩
    · intro z hz
      change z ∈ ((mapped_parameter_flat φ hφ l).1 : Set (E 6)) at hz
      rw [mapped_parameter_flat_coe] at hz
      obtain ⟨u,hu,rfl⟩ := hz
      change φ u ∈ ((mapped_parameter_flat φ hφ H).1 : Set (E 6))
      rw [mapped_parameter_flat_coe]
      exact Set.mem_image_of_mem φ (hLplane l (hL'sub hl) hu)
    · apply polynomial_on_mapped_line φ hφ l (Z.filter (fun u => u ∈ l.1)) f
      · intro u hu
        obtain ⟨huZ,hul⟩ := Finset.mem_filter.mp hu
        exact ⟨hul,hzero u huZ⟩
      · exact_mod_cast hdeg.trans_le (hL'rich l hl)
  · rw [hQcard]
    exact_mod_cast hdeg.trans_le hL'card
private def chosenAnchorPlane (x : E 3) : Plane 3 :=
  Classical.choose (graph_dual_plane_geometry x)
private theorem chosenAnchorPlane_coe (x : E 3) :
    ((chosenAnchorPlane x).1 : Set (E 3)) = graphDualPlane x :=
  Classical.choose_spec (graph_dual_plane_geometry x)
private theorem chosenAnchorPlane_injective : Function.Injective chosenAnchorPlane := by
  intro x y hxy
  apply graph_dual_plane_set_injective
  rw [← chosenAnchorPlane_coe x, ← chosenAnchorPlane_coe y, hxy]
theorem polynomial_on_mapped_anchor_family (φ : E 3 →ᵃ[ℝ] E 6)
    (hφ : Function.Injective φ) (G : Flat 6 3)
    (hrange : Set.range φ = (G.1 : Set (E 6))) (A : Finset (E 3))
    (f : Poly 6) (ℓ ρ : ℝ) (hℓ : 0 < ℓ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hA : ρ*ℓ ≤ (A.card : ℝ))
    (hcert : ∀ x ∈ A, ∃ (Z : Finset (E 3)) (L : Finset (Line 3)),
      ρ*ℓ^2 ≤ (Z.card : ℝ) ∧ (L.card : ℝ) ≤ 2*ℓ ∧
      (∀ l ∈ L, (l.1 : Set (E 3)) ⊆ graphDualPlane x) ∧
      (∀ u ∈ Z, 2 ≤ (L.filter (fun l => u ∈ l.1)).card) ∧
      (∀ l ∈ L, ((Z.filter (fun u => u ∈ l.1)).card : ℝ) ≤ 2*ℓ) ∧
      (∀ u ∈ Z, evalR f (φ u) = 0))
    (hdeg : (f.totalDegree : ℝ) < ρ*ℓ/4) : onPolynomial f G := by
  let planeOf := fun x : E 3 => mapped_parameter_flat φ hφ (chosenAnchorPlane x)
  let Q := A.image planeOf
  have hinj : Function.Injective planeOf :=
    (mapped_parameter_flat_injective φ hφ).comp chosenAnchorPlane_injective
  have hQcard : Q.card = A.card := Finset.card_image_of_injective A hinj
  apply polynomial_many_hyperplanes 6 2 G Q f
  · intro H hH
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hH
    refine ⟨?_,?_⟩
    · intro z hz
      change z ∈ ((mapped_parameter_flat φ hφ (chosenAnchorPlane x)).1 : Set (E 6)) at hz
      rw [mapped_parameter_flat_coe] at hz
      obtain ⟨u,hu,rfl⟩ := hz
      change φ u ∈ (G.1 : Set (E 6))
      rw [← hrange]
      exact Set.mem_range_self u
    · obtain ⟨Z,L,hZ,hL,hplane,hleft,hright,hzero⟩ := hcert x hx
      apply polynomial_on_mapped_anchor φ hφ (chosenAnchorPlane x) Z L f ℓ ρ
        hℓ hρ hρ1 hZ hL _ hleft hright hzero hdeg
      intro l hl
      rw [chosenAnchorPlane_coe]
      exact hplane l hl
  · rw [hQcard]
    have hquarter : ρ*ℓ/4 ≤ ρ*ℓ := by nlinarith [mul_pos hρ hℓ]
    exact_mod_cast (hdeg.trans_le hquarter).trans_le hA
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.DirectionBeckInputs
noncomputable section
open Classical
namespace DistinctDistances.TrackC
private noncomputable def anchorLine (x y : E 3) (hxy : x ≠ y) : Line 3 := by
  refine ⟨affineSpan ℝ ({x, y} : Set (E 3)), ?_, ?_⟩
  · exact ⟨x, left_mem_affineSpan_pair ℝ x y⟩
  · rw [direction_affineSpan, vectorSpan_pair_rev]
    apply finrank_span_singleton
    intro hv
    exact hxy.symm (vsub_eq_zero_iff_eq.mp hv)
private theorem anchorLine_left (x y : E 3) (hxy : x ≠ y) :
    x ∈ (anchorLine x y hxy).1 := by
  change x ∈ affineSpan ℝ ({x, y} : Set (E 3))
  exact left_mem_affineSpan_pair ℝ x y
private theorem anchorLine_right (x y : E 3) (hxy : x ≠ y) :
    y ∈ (anchorLine x y hxy).1 := by
  change y ∈ affineSpan ℝ ({x, y} : Set (E 3))
  exact right_mem_affineSpan_pair ℝ x y
private theorem lines_eq_of_two_mem {l l' : Line 3} {x y : E 3}
    (hx : x ∈ l.1) (hx' : x ∈ l'.1) (hy : y ∈ l.1) (hy' : y ∈ l'.1)
    (hxy : x ≠ y) : l = l' := by
  have hv : y -ᵥ x ≠ 0 := by
    intro hv
    exact hxy.symm (vsub_eq_zero_iff_eq.mp hv)
  have hs : ℝ ∙ (y -ᵥ x) ≤ l.1.direction := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact AffineSubspace.vsub_mem_direction hy hx
  have hs' : ℝ ∙ (y -ᵥ x) ≤ l'.1.direction := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact AffineSubspace.vsub_mem_direction hy' hx'
  have hd : ℝ ∙ (y -ᵥ x) = l.1.direction := by
    apply Submodule.eq_of_le_of_finrank_eq hs
    rw [finrank_span_singleton hv, l.2.2]
  have hd' : ℝ ∙ (y -ᵥ x) = l'.1.direction := by
    apply Submodule.eq_of_le_of_finrank_eq hs'
    rw [finrank_span_singleton hv, l'.2.2]
  apply Subtype.ext
  exact AffineSubspace.ext_of_direction_eq (hd.symm.trans hd') ⟨x, hx, hx'⟩
private noncomputable def lineDirectionProjective (l : Line 3) : PFlat ℝ 3 1 :=
  ⟨l.1.direction.map (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap, by
    calc
      Module.finrank ℝ
          (l.1.direction.map (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap) =
        Module.finrank ℝ l.1.direction := LinearEquiv.finrank_map_eq _ _
      _ = 1 := l.2.2⟩
private theorem lineDirectionProjective_span (l : Line 3) {x y : E 3}
    (hx : x ∈ l.1) (hy : y ∈ l.1) (hyx : y ≠ x) :
    (lineDirectionProjective l).1 =
      Submodule.span ℝ {WithLp.ofLp (y-x)} := by
  have hvec : y - x ≠ 0 := sub_ne_zero.mpr hyx
  have hmem : y - x ∈ l.1.direction := by
    simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hy hx
  have hspan : l.1.direction = ℝ ∙ (y-x) :=
    eq_span_singleton_of_mem_of_finrank_eq_one l.2.2 hmem hvec
  change l.1.direction.map (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap = _
  rw [hspan, Submodule.map_span]
  simp
private theorem exists_other_point {X : Finset (E 3)} {x : E 3}
    (hcard : 2 ≤ X.card) : ∃ y ∈ X, y ≠ x := by
  obtain ⟨y, z, hy, hz, hyz⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < X.card)
  by_cases hyx : y = x
  · subst y
    exact ⟨z, hz, fun hzx => hyz hzx.symm⟩
  · exact ⟨y, hy, hyx⟩
theorem anchor_direction_cloud (S : Finset (E 3)) (x : E 3) (hx : x ∈ S) :
    ∃ D : Finset (PFlat ℝ 3 1),
      D.card = {l : Line 3 | l ∈ spannedLines S ∧ x ∈ l.1}.ncard ∧
      ∀ u ∈ D, ∃ y ∈ S, y ≠ x ∧
        u.1 = Submodule.span ℝ {WithLp.ofLp (y-x)} := by
  classical
  let A : Set (Line 3) := {l | l ∈ spannedLines S ∧ x ∈ l.1}
  let F : Finset (Line 3) := (S.erase x).attach.image fun q =>
    anchorLine x q.1 (Finset.mem_erase.mp q.2).1.symm
  have hcover : A ⊆ (F : Set (Line 3)) := by
    intro l hl
    have hreal : (2 : ℝ) ≤ ((pointsOn S l).card : ℝ) := by
      simpa [spannedLines, richLines] using hl.1
    have hcard : 2 ≤ (pointsOn S l).card := by exact_mod_cast hreal
    obtain ⟨y, hyOn, hyx⟩ := exists_other_point hcard
    rcases Finset.mem_filter.mp hyOn with ⟨hyS, hyl⟩
    let q : {q : E 3 // q ∈ S.erase x} :=
      ⟨y, Finset.mem_erase.mpr ⟨hyx, hyS⟩⟩
    have hline : anchorLine x y hyx.symm = l :=
      lines_eq_of_two_mem (anchorLine_left x y hyx.symm) hl.2
        (anchorLine_right x y hyx.symm) hyl hyx.symm
    change l ∈ (S.erase x).attach.image
      (fun q => anchorLine x q.1 (Finset.mem_erase.mp q.2).1.symm)
    exact Finset.mem_image.mpr ⟨q, Finset.mem_attach _ q, hline⟩
  have hAfinite : A.Finite := (Finset.finite_toSet F).subset hcover
  let AFin := hAfinite.toFinset
  have hdirInj : Set.InjOn lineDirectionProjective (AFin : Set (Line 3)) := by
    intro l hl l' hl' heq
    have hmaps :
        l.1.direction.map (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap =
          l'.1.direction.map (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap :=
      congrArg Subtype.val heq
    have hdir := Submodule.map_injective_of_injective
      (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).injective hmaps
    have hlA := hAfinite.mem_toFinset.mp hl
    have hl'A := hAfinite.mem_toFinset.mp hl'
    apply Subtype.ext
    exact AffineSubspace.ext_of_direction_eq hdir ⟨x, hlA.2, hl'A.2⟩
  let D := AFin.image lineDirectionProjective
  refine ⟨D, ?_, ?_⟩
  · calc
      D.card = AFin.card := Finset.card_image_of_injOn hdirInj
      _ = A.ncard := (Set.ncard_eq_toFinset_card A hAfinite).symm
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨l, hl, rfl⟩
    have hlA := hAfinite.mem_toFinset.mp hl
    have hreal : (2 : ℝ) ≤ ((pointsOn S l).card : ℝ) := by
      simpa [spannedLines, richLines] using hlA.1
    have hcard : 2 ≤ (pointsOn S l).card := by exact_mod_cast hreal
    obtain ⟨y, hyOn, hyx⟩ := exists_other_point hcard
    rcases Finset.mem_filter.mp hyOn with ⟨hyS, hyl⟩
    exact ⟨y, hyS, hyx, lineDirectionProjective_span l hlA.2 hyl hyx⟩
theorem anchor_direction_plane_cap (S : Finset (E 3)) (x : E 3)
    (D : Finset (PFlat ℝ 3 1))
    (hD : ∀ u ∈ D, ∃ y ∈ S, y ≠ x ∧ u.1 = Submodule.span ℝ {WithLp.ofLp (y-x)})
    (B : ℝ) (hcap : ∀ H : Plane 3, ((pointsOn S H).card : ℝ) < B) :
    ∀ V : PFlat ℝ 3 2, ((D.filter (fun u => u.1 ≤ V.1)).card : ℝ) < B := by
  classical
  intro V
  let e : E 3 ≃ₗ[ℝ] (Fin 3 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  let W : Submodule ℝ (E 3) := V.1.map e.symm.toLinearMap
  have hWrank : Module.finrank ℝ W = 2 := by
    exact (LinearEquiv.finrank_map_eq e.symm V.1).trans V.2
  let H : Plane 3 := ⟨AffineSubspace.mk' x W,
    ⟨x, AffineSubspace.self_mem_mk' x W⟩, by
      rw [AffineSubspace.direction_mk']
      exact hWrank⟩
  let F := D.filter (fun u => u.1 ≤ V.1)
  let partner : {u : PFlat ℝ 3 1 // u ∈ F} → E 3 := fun u =>
    Classical.choose (hD u.1 (Finset.mem_filter.mp u.2).1)
  have hpartner (u : {u : PFlat ℝ 3 1 // u ∈ F}) :
      partner u ∈ S ∧ partner u ≠ x ∧
        u.1.1 = Submodule.span ℝ {WithLp.ofLp (partner u-x)} :=
    Classical.choose_spec (hD u.1 (Finset.mem_filter.mp u.2).1)
  have hpartner_injective : Function.Injective partner := by
    intro u v huv
    apply Subtype.ext
    apply Subtype.ext
    calc
      u.1.1 = Submodule.span ℝ {WithLp.ofLp (partner u-x)} := (hpartner u).2.2
      _ = Submodule.span ℝ {WithLp.ofLp (partner v-x)} := by rw [huv]
      _ = v.1.1 := (hpartner v).2.2.symm
  have hpartner_mem (u : {u : PFlat ℝ 3 1 // u ∈ F}) :
      partner u ∈ pointsOn S H := by
    have huD := Finset.mem_filter.mp u.2
    rcases hpartner u with ⟨hyS, hyx, hyspan⟩
    have hvec : WithLp.ofLp (partner u-x) ∈ V.1 := by
      apply huD.2
      rw [hyspan]
      exact Submodule.subset_span (by simp)
    have hWmem : partner u-x ∈ W := by
      change partner u-x ∈ V.1.map e.symm.toLinearMap
      exact Submodule.mem_map.mpr ⟨WithLp.ofLp (partner u-x), hvec, by simp [e]⟩
    have hHmem : partner u ∈ H.1 := by
      change partner u ∈ AffineSubspace.mk' x W
      rw [AffineSubspace.mem_mk']
      simpa [vsub_eq_sub] using hWmem
    exact Finset.mem_filter.mpr ⟨hyS, hHmem⟩
  let Image := F.attach.image partner
  have hImage : Image ⊆ pointsOn S H := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    exact hpartner_mem u
  have hcardNat : F.card ≤ (pointsOn S H).card := by
    calc
      F.card = F.attach.card := by rw [Finset.card_attach]
      _ = Image.card := (Finset.card_image_of_injective _ hpartner_injective).symm
      _ ≤ (pointsOn S H).card := Finset.card_le_card hImage
  have hcardReal : (F.card : ℝ) ≤ ((pointsOn S H).card : ℝ) := by
    exact_mod_cast hcardNat
  have hbound : (F.card : ℝ) < B := lt_of_le_of_lt hcardReal (hcap H)
  simpa [F] using hbound
private def euclideanCoordEquiv : E 3 ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
private def projectivePlaneDirection (V : PFlat ℝ 3 2) : Submodule ℝ (E 3) :=
  V.1.map euclideanCoordEquiv.symm.toLinearMap
private noncomputable def projectivePlaneThrough (x : E 3) (V : PFlat ℝ 3 2) :
    Plane 3 := by
  let W := projectivePlaneDirection V
  have hWrank : Module.finrank ℝ W = 2 := by
    exact (LinearEquiv.finrank_map_eq euclideanCoordEquiv.symm V.1).trans V.2
  refine ⟨AffineSubspace.mk' x W, ⟨x, AffineSubspace.self_mem_mk' x W⟩, ?_⟩
  rw [AffineSubspace.direction_mk']
  exact hWrank
private theorem projectivePlaneThrough_anchor (x : E 3) (V : PFlat ℝ 3 2) :
    x ∈ (projectivePlaneThrough x V).1 := by
  change x ∈ AffineSubspace.mk' x (projectivePlaneDirection V)
  exact AffineSubspace.self_mem_mk' x _
private theorem projectivePlaneThrough_mem (x : E 3) (V : PFlat ℝ 3 2)
    {y : E 3} (hyV : WithLp.ofLp (y-x) ∈ V.1) :
    y ∈ (projectivePlaneThrough x V).1 := by
  have hW : y-x ∈ projectivePlaneDirection V := by
    exact Submodule.mem_map.mpr ⟨WithLp.ofLp (y-x), hyV, by simp [euclideanCoordEquiv]⟩
  change y ∈ AffineSubspace.mk' x (projectivePlaneDirection V)
  rw [AffineSubspace.mem_mk']
  simpa [vsub_eq_sub] using hW
private theorem projectivePlaneThrough_injective (x : E 3) :
    Function.Injective (projectivePlaneThrough x) := by
  intro V V' h
  have hdir :
      (projectivePlaneThrough x V).1.direction =
        (projectivePlaneThrough x V').1.direction := congrArg (fun H : Plane 3 => H.1.direction) h
  have hmap : projectivePlaneDirection V = projectivePlaneDirection V' := by
    simpa [projectivePlaneThrough, projectivePlaneDirection, AffineSubspace.direction_mk'] using hdir
  have hsub := Submodule.map_injective_of_injective euclideanCoordEquiv.symm.injective hmap
  exact Subtype.ext hsub
private theorem noncollinear_of_distinct_projective_directions {x y z : E 3}
    (U V : PFlat ℝ 3 1)
    (hU : U.1 = Submodule.span ℝ {WithLp.ofLp (y-x)})
    (hV : V.1 = Submodule.span ℝ {WithLp.ofLp (z-x)}) (hUV : U ≠ V) :
    ¬ Collinear ℝ ({x,y,z} : Set (E 3)) := by
  intro hcol
  let Q := vectorSpan ℝ ({x,y,z} : Set (E 3))
  have hQrank : Module.finrank ℝ Q ≤ 1 := by
    exact hcol.finrank_le_one
  have hyQ : y-x ∈ Q := by
    simpa [Q, vsub_eq_sub] using
      (vsub_mem_vectorSpan ℝ (show y ∈ ({x,y,z} : Set (E 3)) by simp)
        (show x ∈ ({x,y,z} : Set (E 3)) by simp))
  have hzQ : z-x ∈ Q := by
    simpa [Q, vsub_eq_sub] using
      (vsub_mem_vectorSpan ℝ (show z ∈ ({x,y,z} : Set (E 3)) by simp)
        (show x ∈ ({x,y,z} : Set (E 3)) by simp))
  let Qc := Q.map euclideanCoordEquiv.toLinearMap
  have hyQc : WithLp.ofLp (y-x) ∈ Qc :=
    Submodule.mem_map.mpr ⟨y-x, hyQ, rfl⟩
  have hzQc : WithLp.ofLp (z-x) ∈ Qc :=
    Submodule.mem_map.mpr ⟨z-x, hzQ, rfl⟩
  have hUle : U.1 ≤ Qc := by
    rw [hU]
    rw [Submodule.span_singleton_le_iff_mem]
    exact hyQc
  have hVle : V.1 ≤ Qc := by
    rw [hV]
    rw [Submodule.span_singleton_le_iff_mem]
    exact hzQc
  have hQcrank : Module.finrank ℝ Qc ≤ 1 := by
    calc
      Module.finrank ℝ Qc = Module.finrank ℝ Q :=
        LinearEquiv.finrank_map_eq euclideanCoordEquiv Q
      _ ≤ 1 := hQrank
  have hUeq : U.1 = Qc := by
    apply Submodule.eq_of_le_of_finrank_eq hUle
    have hmono := Submodule.finrank_mono hUle
    have hUr : Module.finrank ℝ U.1 = 1 := U.2
    omega
  have hVeq : V.1 = Qc := by
    apply Submodule.eq_of_le_of_finrank_eq hVle
    have hmono := Submodule.finrank_mono hVle
    have hVr : Module.finrank ℝ V.1 = 1 := V.2
    omega
  apply hUV
  exact Subtype.ext (hUeq.trans hVeq.symm)
theorem projective_spanned_physical_planes (S : Finset (E 3)) (x : E 3)
    (D : Finset (PFlat ℝ 3 1))
    (hD : ∀ u ∈ D, ∃ y ∈ S, y ≠ x ∧ u.1 = Submodule.span ℝ {WithLp.ofLp (y-x)})
    (L : Finset (PFlat ℝ 3 2))
    (hL : ∀ V ∈ L, 2 ≤ (D.filter (fun u => u.1 ≤ V.1)).card) :
    ∃ P : Finset (Plane 3), P.card = L.card ∧
      ∀ H ∈ P, x ∈ H.1 ∧ ∃ y ∈ S, ∃ z ∈ S,
        y ∈ H.1 ∧ z ∈ H.1 ∧ ¬ Collinear ℝ ({x,y,z} : Set (E 3)) := by
  classical
  let planeOf := projectivePlaneThrough x
  let P := L.attach.image (fun q => planeOf q.1)
  have hplaneOfInj : Function.Injective planeOf := projectivePlaneThrough_injective x
  have himageInj : Function.Injective (fun q : {V : PFlat ℝ 3 2 // V ∈ L} => planeOf q.1) := by
    intro q q' h
    apply Subtype.ext
    exact hplaneOfInj h
  have hPcard : P.card = L.card := by
    calc
      P.card = L.attach.card := Finset.card_image_of_injective _ himageInj
      _ = L.card := by rw [Finset.card_attach]
  refine ⟨P, hPcard, ?_⟩
  intro H hH
  rcases Finset.mem_image.mp hH with ⟨V, _, hVH⟩
  have hVL : V.1 ∈ L := V.2
  subst H
  let F := D.filter (fun u => u.1 ≤ V.1.1)
  have hFcard : 2 ≤ F.card := by
    simpa [F] using hL V.1 hVL
  obtain ⟨u, v, hu, hv, huv⟩ :=
    Finset.one_lt_card_iff.mp (by omega : 1 < F.card)
  rcases hD u (Finset.mem_filter.mp hu).1 with ⟨y, hyS, hyx, hUy⟩
  rcases hD v (Finset.mem_filter.mp hv).1 with ⟨z, hzS, hzx, hVz⟩
  have hyV : WithLp.ofLp (y-x) ∈ V.1.1 := by
    apply (Finset.mem_filter.mp hu).2
    rw [hUy]
    exact Submodule.subset_span (by simp)
  have hzV : WithLp.ofLp (z-x) ∈ V.1.1 := by
    apply (Finset.mem_filter.mp hv).2
    rw [hVz]
    exact Submodule.subset_span (by simp)
  have hnoncol := noncollinear_of_distinct_projective_directions u v hUy hVz huv
  refine ⟨projectivePlaneThrough_anchor x V.1, ?_⟩
  exact ⟨y, hyS, z, hzS, projectivePlaneThrough_mem x V.1 hyV,
    projectivePlaneThrough_mem x V.1 hzV, hnoncol⟩
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.BeckAnchorPlanes
noncomputable section
open Classical
noncomputable section
namespace DistinctDistances.TrackC
set_option maxHeartbeats 2000000 in
theorem beck_anchor_planes (δ γ δp γp : ℝ) (hδ : 0 < δ) (hγ : 0 < γ)
    (hδp : 0 < δp) (hγp : 0 < γp)
    (hBeck : ∀ S : Finset (E 3), 2 ≤ S.card → cloudLineCap S (δ*S.card) →
      γ*S.card ≤ (anchors S γ).card)
    (hProj : ∀ D : Finset (PFlat ℝ 3 1), 2 ≤ D.card →
      (∀ V : PFlat ℝ 3 2, ((D.filter (fun u => u.1 ≤ V.1)).card : ℝ) ≤ δp*D.card) →
      let Q : Set (PFlat ℝ 3 2) := {V | 2 ≤ (D.filter (fun u => u.1 ≤ V.1)).card}
      Q.Finite ∧ γp*(D.card : ℝ)^2 ≤ Q.ncard) :
    ∃ η₁ η₂ ρ : ℝ, 0 < η₁ ∧ 0 < η₂ ∧ 0 < ρ ∧ η₁ ≤ η₂/100 ∧ η₂ < 1 ∧ ρ ≤ 1 ∧
      ∀ (S : Finset (E 3)) (ℓ : ℝ), 8+8/γ ≤ ℓ →
        ℓ/4 ≤ (S.card : ℝ) →
        (∀ l : Line 3, ((pointsOn S l).card : ℝ) < η₁*ℓ) →
        (∀ H : Plane 3, ((pointsOn S H).card : ℝ) < η₂*ℓ) →
        ∃ A : Finset (E 3), A ⊆ S ∧ ρ*ℓ ≤ (A.card : ℝ) ∧
          ∀ x ∈ A, ∃ P : Finset (Plane 3), ρ*ℓ^2 ≤ (P.card : ℝ) ∧
            ∀ H ∈ P, x ∈ H.1 ∧ ∃ y ∈ S, ∃ z ∈ S,
              y ∈ H.1 ∧ z ∈ H.1 ∧ ¬ Collinear ℝ ({x,y,z} : Set (E 3)) := by
  let η₂ := min (1/2 : ℝ) (δp*γ/16)
  let η₁ := min (δ/8) (η₂/100)
  let ρ := min (1 : ℝ) (min (γ/4) (γp*γ^2/16))
  have hη₂ : 0 < η₂ := by dsimp [η₂]; positivity
  have hη₁ : 0 < η₁ := by dsimp [η₁]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρa : ρ ≤ γ/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hρp : ρ ≤ γp*γ^2/16 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨η₁,η₂,ρ,hη₁,hη₂,hρ,min_le_right _ _,?_,hρ1,?_⟩
  · have h := min_le_left (1/2 : ℝ) (δp*γ/16)
    dsimp [η₂]
    linarith
  intro S ℓ hlarge hS hline hplane
  have hℓ8 : 8 ≤ ℓ := by
    have hq : 0 ≤ 8/γ := by positivity
    linarith
  have hℓ : 0 < ℓ := by linarith
  have hS2 : 2 ≤ S.card := by exact_mod_cast (show (2 : ℝ) ≤ S.card by linarith)
  have hcap : cloudLineCap S (δ*S.card) := by
    intro l
    apply (hline l).le.trans
    calc
      η₁*ℓ ≤ (δ/8)*ℓ := mul_le_mul_of_nonneg_right (min_le_left _ _) hℓ.le
      _ ≤ δ*(ℓ/4) := by nlinarith [mul_pos hδ hℓ]
      _ ≤ δ*(S.card : ℝ) := mul_le_mul_of_nonneg_left hS hδ.le
  let A := anchors S γ
  have hA : γ*(S.card : ℝ) ≤ A.card := hBeck S hS2 hcap
  have hAρ : ρ*ℓ ≤ (A.card : ℝ) := by
    calc
      ρ*ℓ ≤ (γ/4)*ℓ := mul_le_mul_of_nonneg_right hρa hℓ.le
      _ = γ*(ℓ/4) := by ring
      _ ≤ γ*(S.card : ℝ) := mul_le_mul_of_nonneg_left hS hγ.le
      _ ≤ A.card := hA
  refine ⟨A,Finset.filter_subset _ _,hAρ,?_⟩
  intro x hx
  obtain ⟨hxS,hxD⟩ := Finset.mem_filter.mp hx
  obtain ⟨D,hDcard,hD⟩ := anchor_direction_cloud S x hxS
  have hDγ : γ*(S.card : ℝ) ≤ D.card := by rw [hDcard];exact hxD
  have hDlower : γ*(ℓ/4) ≤ (D.card : ℝ) :=
    (mul_le_mul_of_nonneg_left hS hγ.le).trans hDγ
  have hγℓ : 8 ≤ γ*ℓ := by
    have hl : 8/γ ≤ ℓ := by linarith
    have h := (div_le_iff₀ hγ).mp hl
    simpa [mul_comm] using h
  have hD2 : 2 ≤ D.card := by exact_mod_cast (show (2 : ℝ) ≤ D.card by linarith)
  have hDcap : ∀ V : PFlat ℝ 3 2,
      ((D.filter (fun u => u.1 ≤ V.1)).card : ℝ) ≤ δp*D.card := by
    intro V
    apply (anchor_direction_plane_cap S x D hD (η₂*ℓ) hplane V).le.trans
    calc
      η₂*ℓ ≤ (δp*γ/16)*ℓ := mul_le_mul_of_nonneg_right (min_le_right _ _) hℓ.le
      _ ≤ δp*(γ*(ℓ/4)) := by nlinarith [mul_pos hδp (mul_pos hγ hℓ)]
      _ ≤ δp*(D.card : ℝ) := mul_le_mul_of_nonneg_left hDlower hδp.le
  let Q : Set (PFlat ℝ 3 2) := {V | 2 ≤ (D.filter (fun u => u.1 ≤ V.1)).card}
  obtain ⟨hQ,hQlower⟩ := hProj D hD2 hDcap
  let L := hQ.toFinset
  have hLcard : L.card = Q.ncard := (Set.ncard_eq_toFinset_card Q hQ).symm
  obtain ⟨P,hPcard,hP⟩ := projective_spanned_physical_planes S x D hD L
    (by intro V hV;simpa [L] using hV)
  have hscale : ρ*ℓ^2 ≤ γp*(D.card : ℝ)^2 := by
    have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ γ*(ℓ/4)) hDlower 2
    calc
      ρ*ℓ^2 ≤ (γp*γ^2/16)*ℓ^2 := mul_le_mul_of_nonneg_right hρp (sq_nonneg ℓ)
      _ = γp*(γ*(ℓ/4))^2 := by ring
      _ ≤ γp*(D.card : ℝ)^2 := mul_le_mul_of_nonneg_left hpow hγp.le
  refine ⟨P,?_,hP⟩
  rw [hPcard,hLcard]
  exact hscale.trans hQlower
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.GraphDualCounting
noncomputable section
open Classical
namespace DistinctDistances.TrackC
private def projectedPoint (p : E 3) : E 2 := WithLp.toLp 2 ![p 0, p 1]
private theorem aux1216_vsub_pair_independent_iff_not_collinear {d : ℕ} {x y z : E d} :
    LinearIndependent ℝ ![y-x, z-x] ↔
      ¬ Collinear ℝ ({x,y,z} : Set (E d)) := by
  let p : Fin 3 → E d := ![x, y, z]
  let f : Fin 2 → {i : Fin 3 // i ≠ 0} := fun i => ⟨i.succ, Fin.succ_ne_zero _⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      apply Fin.succ_injective 2
      exact congrArg Subtype.val hij
    · intro i
      obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero i.2
      exact ⟨j, Subtype.ext hj⟩
  let e : Fin 2 ≃ {i : Fin 3 // i ≠ 0} := Equiv.ofBijective f hf
  have hfun :
      (fun i : Fin 2 => p (e i).1 -ᵥ p 0) = ![y-x, z-x] := by
    funext i
    fin_cases i <;> simp [p, e, f]
  calc
    LinearIndependent ℝ ![y-x, z-x] ↔
        LinearIndependent ℝ (fun i : {i : Fin 3 // i ≠ 0} => p i.1 -ᵥ p 0) :=
      linearIndependent_equiv' (e := e)
        (f := fun i : {i : Fin 3 // i ≠ 0} => p i.1 -ᵥ p 0)
        (g := ![y-x, z-x]) hfun
    _ ↔ AffineIndependent ℝ p :=
      (affineIndependent_iff_linearIndependent_vsub (k := ℝ) p 0).symm
    _ ↔ ¬ Collinear ℝ ({x,y,z} : Set (E d)) := by
      simpa [p] using (affineIndependent_iff_not_collinear_set (k := ℝ)
        (p₁ := x) (p₂ := y) (p₃ := z))
private def graphPrimalLinear (u : E 3) : E 2 →ₗ[ℝ] E 3 where
  toFun q := WithLp.toLp 2 ![q 0, q 1, u 0 * q 0 + u 1 * q 1]
  map_add' q r := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' a q := by
    ext i
    fin_cases i <;> simp <;> ring
private theorem graphPrimalLinear_injective (u : E 3) :
    Function.Injective (graphPrimalLinear u) := by
  intro q r h
  ext i
  fin_cases i
  · have h0 := congrArg (fun p : E 3 => p 0) h
    simpa [graphPrimalLinear] using h0
  · have h1 := congrArg (fun p : E 3 => p 1) h
    simpa [graphPrimalLinear] using h1
private def graphPrimalBase (u : E 3) : E 3 := WithLp.toLp 2 ![0, 0, u 2]
private noncomputable def graphPrimalSubspace (u : E 3) : AffineSubspace ℝ (E 3) :=
  AffineSubspace.mk' (graphPrimalBase u) (LinearMap.range (graphPrimalLinear u))
private noncomputable def graphPrimalPlane (u : E 3) : Plane 3 := by
  refine ⟨graphPrimalSubspace u, ?_, ?_⟩
  · exact ⟨graphPrimalBase u, AffineSubspace.self_mem_mk' _ _⟩
  · rw [graphPrimalSubspace, AffineSubspace.direction_mk']
    change Module.finrank ℝ (LinearMap.range (graphPrimalLinear u)) = 2
    rw [LinearMap.finrank_range_of_inj (graphPrimalLinear_injective u)]
    simp [E]
private theorem graphPrimalPlane_mem (u p : E 3) (hp : u ∈ graphDualPlane p) :
    p ∈ (graphPrimalPlane u).1 := by
  let q : E 2 := WithLp.toLp 2 ![p 0, p 1]
  have hq : graphPrimalLinear u q = p - graphPrimalBase u := by
    apply (WithLp.ext_iff 2).2
    funext i
    fin_cases i
    · simp [graphPrimalLinear, graphPrimalBase, q, vsub_eq_sub]
    · simp [graphPrimalLinear, graphPrimalBase, q, vsub_eq_sub]
    · change u 0 * p 0 + u 1 * p 1 = p 2 - u 2
      change u 2 + u 0 * p 0 + u 1 * p 1 = p 2 at hp
      linarith
  have hpRange : p -ᵥ graphPrimalBase u ∈ LinearMap.range (graphPrimalLinear u) := by
    rw [vsub_eq_sub, ← hq]
    exact LinearMap.mem_range.mpr ⟨q, rfl⟩
  change p ∈ AffineSubspace.mk' (graphPrimalBase u) (LinearMap.range (graphPrimalLinear u))
  rw [AffineSubspace.mem_mk']
  exact hpRange
private theorem planes_eq_of_shared_noncollinear_triple {H K : Plane 3}
    {x y z : E 3} (hxH : x ∈ H.1) (hyH : y ∈ H.1) (hzH : z ∈ H.1)
    (hxK : x ∈ K.1) (hyK : y ∈ K.1) (hzK : z ∈ K.1)
    (hnoncol : ¬ Collinear ℝ ({x,y,z} : Set (E 3))) : H = K := by
  have hLI : LinearIndependent ℝ ![y-x, z-x] :=
    aux1216_vsub_pair_independent_iff_not_collinear.mpr hnoncol
  let W : Submodule ℝ (E 3) := Submodule.span ℝ ({y-x,z-x} : Set (E 3))
  have hWrank : Module.finrank ℝ W = 2 := by
    change Module.finrank ℝ (Submodule.span ℝ ({y-x,z-x} : Set (E 3))) = 2
    rw [← Matrix.range_cons_cons_empty (y-x) (z-x) ![]]
    simp [finrank_span_eq_card hLI]
  have hWH : W ≤ H.1.direction := by
    apply Submodule.span_le.2
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hyH hxH
    · simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hzH hxH
  have hWK : W ≤ K.1.direction := by
    apply Submodule.span_le.2
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl
    · simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hyK hxK
    · simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hzK hxK
  have hdirH : H.1.direction = W := by
    have h := Submodule.eq_of_le_of_finrank_eq hWH
      (by rw [hWrank, H.2.2])
    exact h.symm
  have hdirK : K.1.direction = W := by
    have h := Submodule.eq_of_le_of_finrank_eq hWK
      (by rw [hWrank, K.2.2])
    exact h.symm
  apply Subtype.ext
  exact AffineSubspace.ext_of_direction_eq (hdirH.trans hdirK.symm) ⟨x, hxH, hxK⟩
private theorem exists_graph_dual_triple_point (x y z : E 3)
    (hproj : ¬ Collinear ℝ
      ({projectedPoint x, projectedPoint y, projectedPoint z} : Set (E 2))) :
    ∃ u : E 3, u ∈ graphDualPlane x ∧ u ∈ graphDualPlane y ∧ u ∈ graphDualPlane z := by
  let dy := projectedPoint y - projectedPoint x
  let dz := projectedPoint z - projectedPoint x
  let a₀ : ℝ := y 0 - x 0
  let a₁ : ℝ := y 1 - x 1
  let b₀ : ℝ := z 0 - x 0
  let b₁ : ℝ := z 1 - x 1
  let vY : E 2 := WithLp.toLp 2 ![a₀,a₁]
  let vZ : E 2 := WithLp.toLp 2 ![b₀,b₁]
  have hLI : LinearIndependent ℝ ![dy,dz] :=
    aux1216_vsub_pair_independent_iff_not_collinear.mpr hproj
  have hdy : dy = vY := by
    apply (WithLp.ext_iff 2).2
    funext i
    fin_cases i <;> simp [dy, vY, projectedPoint, a₀, a₁]
  have hdz : dz = vZ := by
    apply (WithLp.ext_iff 2).2
    funext i
    fin_cases i <;> simp [dz, vZ, projectedPoint, b₀, b₁]
  have hLI2 : LinearIndependent ℝ ![vY,vZ] := by
    rw [← hdy, ← hdz]
    exact hLI
  have hvY : vY ≠ 0 := by
    intro hzero
    have h := (LinearIndependent.pair_iff.mp hLI2) 1 0 (by simp [hzero])
    norm_num at h
  have hcoord : a₀ ≠ 0 ∨ a₁ ≠ 0 := by
    by_cases ha₀ : a₀ = 0
    · right
      intro ha₁
      apply hvY
      ext i
      fin_cases i <;> simp [vY, ha₀, ha₁]
    · exact Or.inl ha₀
  let Δ : ℝ := a₀*b₁-a₁*b₀
  have hΔ : Δ ≠ 0 := by
    by_cases ha₀ : a₀ = 0
    · have ha₁ : a₁ ≠ 0 := by
        rcases hcoord with h | h
        · exact (h ha₀).elim
        · exact h
      intro hbad
      have hb₀ : b₀ = 0 := by
        have hmul : a₁*b₀ = 0 := by
          dsimp [Δ] at hbad
          rw [ha₀] at hbad
          nlinarith
        rcases mul_eq_zero.mp hmul with h | h
        · exact (ha₁ h).elim
        · exact h
      have hrel : b₁ • vY + (-a₁) • vZ = 0 := by
        ext i
        fin_cases i <;> simp [vY,vZ,ha₀,hb₀] <;> ring
      have h := (LinearIndependent.pair_iff.mp hLI2) b₁ (-a₁) hrel
      exact ha₁ (by linarith [h.2])
    · intro hbad
      have hrel : b₀ • vY + (-a₀) • vZ = 0 := by
        ext i
        fin_cases i <;> simp [vY,vZ] <;> nlinarith [hbad]
      have h := (LinearIndependent.pair_iff.mp hLI2) b₀ (-a₀) hrel
      exact ha₀ (by linarith [h.2])
  let c₀ : ℝ := ((y 2-x 2)*b₁-(z 2-x 2)*a₁)/Δ
  let c₁ : ℝ := (a₀*(z 2-x 2)-b₀*(y 2-x 2))/Δ
  have hsolveY : c₀*a₀+c₁*a₁ = y 2-x 2 := by
    dsimp [c₀,c₁]
    field_simp [hΔ]
    <;> ring
  have hsolveZ : c₀*b₀+c₁*b₁ = z 2-x 2 := by
    dsimp [c₀,c₁]
    field_simp [hΔ]
    <;> ring
  let c₂ : ℝ := x 2-c₀*x 0-c₁*x 1
  let u : E 3 := WithLp.toLp 2 ![c₀,c₁,c₂]
  have huX : u ∈ graphDualPlane x := by
    change u 2 + u 0*x 0 + u 1*x 1 = x 2
    simp [u,c₂]
    ring
  have hy0 : y 0 = x 0+a₀ := by dsimp [a₀]; ring
  have hy1 : y 1 = x 1+a₁ := by dsimp [a₁]; ring
  have hz0 : z 0 = x 0+b₀ := by dsimp [b₀]; ring
  have hz1 : z 1 = x 1+b₁ := by dsimp [b₁]; ring
  have huYscalar : c₂+c₀*y 0+c₁*y 1 = y 2 := by
    rw [hy0,hy1]
    calc
      _ = x 2+(c₀*a₀+c₁*a₁) := by dsimp [c₂]; ring
      _ = y 2 := by dsimp [a₀,a₁] at hsolveY; linarith
  have huZscalar : c₂+c₀*z 0+c₁*z 1 = z 2 := by
    rw [hz0,hz1]
    calc
      _ = x 2+(c₀*b₀+c₁*b₁) := by dsimp [c₂]; ring
      _ = z 2 := by dsimp [b₀,b₁] at hsolveZ; linarith
  have huY : u ∈ graphDualPlane y := by
    change u 2+u 0*y 0+u 1*y 1=y 2
    simpa [u] using huYscalar
  have huZ : u ∈ graphDualPlane z := by
    change u 2+u 0*z 0+u 1*z 1=z 2
    simpa [u] using huZscalar
  exact ⟨u,huX,huY,huZ⟩
theorem graph_dual_spanned_points (S : Finset (E 3)) (x : E 3) (hx : x ∈ S)
    (hproj : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      ¬ Collinear ℝ ({a,b,c} : Set (E 3)) →
        ¬ Collinear ℝ ({WithLp.toLp 2 ![a 0,a 1], WithLp.toLp 2 ![b 0,b 1],
          WithLp.toLp 2 ![c 0,c 1]} : Set (E 2)))
    (P : Finset (Plane 3)) (hP : ∀ H ∈ P, x ∈ H.1 ∧ ∃ y ∈ S, ∃ z ∈ S,
      y ∈ H.1 ∧ z ∈ H.1 ∧ ¬ Collinear ℝ ({x,y,z} : Set (E 3))) :
    ∃ Z : Finset (E 3), Z.card = P.card ∧
      ∀ u ∈ Z, u ∈ graphDualPlane x ∧ ∃ y ∈ S, ∃ z ∈ S,
        ¬ Collinear ℝ ({x,y,z} : Set (E 3)) ∧
          u ∈ graphDualPlane y ∧ u ∈ graphDualPlane z := by
  classical
  let yOf (q : {H : Plane 3 // H ∈ P}) : E 3 := Classical.choose (hP q.1 q.2).2
  have ySpec (q : {H : Plane 3 // H ∈ P}) :
      yOf q ∈ S ∧ ∃ z ∈ S, yOf q ∈ q.1.1 ∧ z ∈ q.1.1 ∧
        ¬ Collinear ℝ ({x,yOf q,z} : Set (E 3)) :=
    Classical.choose_spec (hP q.1 q.2).2
  let zOf (q : {H : Plane 3 // H ∈ P}) : E 3 := Classical.choose (ySpec q).2
  have zSpec (q : {H : Plane 3 // H ∈ P}) :
      zOf q ∈ S ∧ yOf q ∈ q.1.1 ∧ zOf q ∈ q.1.1 ∧
        ¬ Collinear ℝ ({x,yOf q,zOf q} : Set (E 3)) :=
    Classical.choose_spec (ySpec q).2
  have tripleSpec (q : {H : Plane 3 // H ∈ P}) :
      yOf q ∈ S ∧ zOf q ∈ S ∧ yOf q ∈ q.1.1 ∧ zOf q ∈ q.1.1 ∧
        ¬ Collinear ℝ ({x,yOf q,zOf q} : Set (E 3)) :=
    ⟨(ySpec q).1, (zSpec q).1, (zSpec q).2.1, (zSpec q).2.2.1, (zSpec q).2.2.2⟩
  have hprojQ (q : {H : Plane 3 // H ∈ P}) :
      ¬ Collinear ℝ
        ({projectedPoint x,projectedPoint (yOf q),projectedPoint (zOf q)} : Set (E 2)) :=
    hproj x hx (yOf q) (tripleSpec q).1 (zOf q) (tripleSpec q).2.1
      (tripleSpec q).2.2.2.2
  let dualOf (q : {H : Plane 3 // H ∈ P}) : E 3 :=
    Classical.choose (exists_graph_dual_triple_point x (yOf q) (zOf q) (hprojQ q))
  have dualSpec (q : {H : Plane 3 // H ∈ P}) :
      dualOf q ∈ graphDualPlane x ∧ dualOf q ∈ graphDualPlane (yOf q) ∧
        dualOf q ∈ graphDualPlane (zOf q) :=
    Classical.choose_spec (exists_graph_dual_triple_point x (yOf q) (zOf q) (hprojQ q))
  have hplaneEq (q : {H : Plane 3 // H ∈ P}) : q.1 = graphPrimalPlane (dualOf q) := by
    apply planes_eq_of_shared_noncollinear_triple
      (H := q.1) (K := graphPrimalPlane (dualOf q))
    · exact (hP q.1 q.2).1
    · exact (tripleSpec q).2.2.1
    · exact (tripleSpec q).2.2.2.1
    · exact graphPrimalPlane_mem (dualOf q) x (dualSpec q).1
    · exact graphPrimalPlane_mem (dualOf q) (yOf q) (dualSpec q).2.1
    · exact graphPrimalPlane_mem (dualOf q) (zOf q) (dualSpec q).2.2
    · exact (tripleSpec q).2.2.2.2
  have hdualInj : Function.Injective dualOf := by
    intro q q' heq
    apply Subtype.ext
    calc
      q.1 = graphPrimalPlane (dualOf q) := hplaneEq q
      _ = graphPrimalPlane (dualOf q') := by rw [heq]
      _ = q'.1 := (hplaneEq q').symm
  let Z := P.attach.image dualOf
  have hZcard : Z.card = P.card := by
    dsimp [Z]
    rw [Finset.card_image_of_injective _ hdualInj, Finset.card_attach]
  refine ⟨Z, hZcard, ?_⟩
  intro u hu
  rcases Finset.mem_image.mp hu with ⟨q, hq, rfl⟩
  exact ⟨(dualSpec q).1, yOf q, (tripleSpec q).1, zOf q, (tripleSpec q).2.1,
    (tripleSpec q).2.2.2.2, (dualSpec q).2.1, (dualSpec q).2.2⟩
private def graphDualParam (x : E 3) (s t : ℝ) : E 3 :=
  WithLp.toLp 2 ![s, t, x 2 - s * x 0 - t * x 1]
private theorem graphDualParam_mem (x : E 3) (s t : ℝ) :
    graphDualParam x s t ∈ graphDualPlane x := by
  change (graphDualParam x s t) 2 + (graphDualParam x s t) 0 * x 0 +
    (graphDualParam x s t) 1 * x 1 = x 2
  simp [graphDualParam]
  ring
private theorem graphDualParam_mem_iff (x y : E 3) (s t : ℝ) :
    graphDualParam x s t ∈ graphDualPlane y ↔
      x 2 + s * (y 0 - x 0) + t * (y 1 - x 1) = y 2 := by
  change (graphDualParam x s t) 2 + (graphDualParam x s t) 0 * y 0 +
    (graphDualParam x s t) 1 * y 1 = y 2 ↔ _
  simp [graphDualParam]
  constructor <;> intro h <;> nlinarith [h]
private noncomputable def graphDualPlaneWitness (x : E 3) : Plane 3 :=
  Classical.choose (graph_dual_plane_geometry x)
private theorem graphDualPlaneWitness_coe (x : E 3) :
    (graphDualPlaneWitness x).1 = graphDualPlane x :=
  Classical.choose_spec (graph_dual_plane_geometry x)
private theorem graphDualPlaneWitness_eq_imp_projected_eq (x y : E 3)
    (h : graphDualPlaneWitness x = graphDualPlaneWitness y) :
    projectedPoint x = projectedPoint y := by
  have hsets : graphDualPlane x = graphDualPlane y := by
    calc
      graphDualPlane x = (graphDualPlaneWitness x).1 :=
        (graphDualPlaneWitness_coe x).symm
      _ = (graphDualPlaneWitness y).1 :=
        congrArg (fun H : Plane 3 => (H.1 : Set (E 3))) h
      _ = graphDualPlane y := graphDualPlaneWitness_coe y
  have h00 : x 2 = y 2 := by
    have hh : graphDualParam x 0 0 ∈ graphDualPlane y := by
      rw [← hsets]
      exact graphDualParam_mem x 0 0
    change (graphDualParam x 0 0) 2 + (graphDualParam x 0 0) 0 * y 0 +
      (graphDualParam x 0 0) 1 * y 1 = y 2 at hh
    simp [graphDualParam] at hh
    exact hh
  have h10 : x 2 - x 0 + y 0 = y 2 := by
    have hh : graphDualParam x 1 0 ∈ graphDualPlane y := by
      rw [← hsets]
      exact graphDualParam_mem x 1 0
    change (graphDualParam x 1 0) 2 + (graphDualParam x 1 0) 0 * y 0 +
      (graphDualParam x 1 0) 1 * y 1 = y 2 at hh
    simp [graphDualParam] at hh
    nlinarith [hh]
  have h01 : x 2 - x 1 + y 1 = y 2 := by
    have hh : graphDualParam x 0 1 ∈ graphDualPlane y := by
      rw [← hsets]
      exact graphDualParam_mem x 0 1
    change (graphDualParam x 0 1) 2 + (graphDualParam x 0 1) 0 * y 0 +
      (graphDualParam x 0 1) 1 * y 1 = y 2 at hh
    simp [graphDualParam] at hh
    nlinarith [hh]
  apply (WithLp.ext_iff 2).2
  funext i
  fin_cases i
  · simp [projectedPoint, h00, h10]
    linarith
  · simp [projectedPoint, h00, h01]
    linarith
private theorem graphDualPlane_intersection_neempty (x y : E 3)
    (hxy : projectedPoint y ≠ projectedPoint x) :
    (((graphDualPlaneWitness x).1 : Set (E 3)) ∩
      ((graphDualPlaneWitness y).1 : Set (E 3))).Nonempty := by
  have hcoord : y 0 ≠ x 0 ∨ y 1 ≠ x 1 := by
    by_contra h
    push_neg at h
    apply hxy
    apply (WithLp.ext_iff 2).2
    funext i
    fin_cases i <;> simp [projectedPoint, h.1, h.2]
  let c : ℝ := y 2 - x 2
  rcases hcoord with h0 | h1
  · let p := graphDualParam x (c / (y 0 - x 0)) 0
    refine ⟨p, ?_⟩
    constructor
    · rw [graphDualPlaneWitness_coe]
      exact graphDualParam_mem x _ _
    · rw [graphDualPlaneWitness_coe]
      apply (graphDualParam_mem_iff x y _ _).2
      dsimp [c]
      field_simp [sub_ne_zero.mpr h0]
      ring
  · let p := graphDualParam x 0 (c / (y 1 - x 1))
    refine ⟨p, ?_⟩
    constructor
    · rw [graphDualPlaneWitness_coe]
      exact graphDualParam_mem x _ _
    · rw [graphDualPlaneWitness_coe]
      apply (graphDualParam_mem_iff x y _ _).2
      dsimp [c]
      field_simp [sub_ne_zero.mpr h1]
      ring
private theorem plane_intersection_is_line (H H' : Plane 3) (hne : H ≠ H')
    (hinter : ((H.1 : Set (E 3)) ∩ (H'.1 : Set (E 3))).Nonempty) :
    ∃ l : Line 3, (l.1 : Set (E 3)) = (H.1 : Set (E 3)) ∩ (H'.1 : Set (E 3)) := by
  rcases hinter with ⟨x, hx⟩
  have hxH : x ∈ H.1 := hx.1
  have hxH' : x ∈ H'.1 := hx.2
  let V : Submodule ℝ (E 3) := H.1.direction
  let W : Submodule ℝ (E 3) := H'.1.direction
  let I : AffineSubspace ℝ (E 3) := H.1 ⊓ H'.1
  have hdir : I.direction = (V ⊓ W : Submodule ℝ (E 3)) := by
    exact AffineSubspace.direction_inf_of_mem hxH hxH'
  have hHdim : Module.finrank ℝ V = 2 := H.2.2
  have hH'dim : Module.finrank ℝ W = 2 := H'.2.2
  have hsup : Module.finrank ℝ (V ⊔ W : Submodule ℝ (E 3)) ≤ 3 := by
    calc
      Module.finrank ℝ (V ⊔ W : Submodule ℝ (E 3)) ≤
          Module.finrank ℝ (⊤ : Submodule ℝ (E 3)) := Submodule.finrank_mono le_top
      _ = 3 := by simp [E]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W
  rw [hHdim, hH'dim] at hsum
  have hIlo : 1 ≤ Module.finrank ℝ I.direction := by
    rw [hdir]
    omega
  have hIhi : Module.finrank ℝ I.direction ≤ 1 := by
    by_contra hnot
    have hIge2 : 2 ≤ Module.finrank ℝ I.direction := by omega
    have hIeq2 : Module.finrank ℝ (V ⊓ W : Submodule ℝ (E 3)) = 2 := by
      apply le_antisymm
      · exact le_trans (Submodule.finrank_mono inf_le_left) (by rw [hHdim])
      · rw [← hdir]
        exact hIge2
    have hsubeqH : (V ⊓ W : Submodule ℝ (E 3)) = V :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [hIeq2, hHdim])
    have hsubeqH' : (V ⊓ W : Submodule ℝ (E 3)) = W :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [hIeq2, hH'dim])
    have hdirs : H.1.direction = H'.1.direction := by
      change V = W
      exact hsubeqH.symm.trans hsubeqH'
    have hplanes : H.1 = H'.1 :=
      (AffineSubspace.eq_iff_direction_eq_of_mem hxH hxH').2 hdirs
    exact hne (Subtype.ext hplanes)
  have hIdim : Module.finrank ℝ I.direction = 1 := by omega
  refine ⟨⟨I, ⟨?_, hIdim⟩⟩, ?_⟩
  · exact ⟨x, (AffineSubspace.mem_inf_iff x H.1 H'.1).2 ⟨hxH, hxH'⟩⟩
  · change (I : Set (E 3)) = (H.1 : Set (E 3)) ∩ (H'.1 : Set (E 3))
    exact AffineSubspace.coe_inf H.1 H'.1
private noncomputable def dualArrangementLine (x y : E 3)
    (hxy : projectedPoint y ≠ projectedPoint x) : Line 3 :=
  Classical.choose (plane_intersection_is_line (graphDualPlaneWitness x)
    (graphDualPlaneWitness y)
    (by
      intro h
      exact hxy (graphDualPlaneWitness_eq_imp_projected_eq x y h).symm)
    (graphDualPlane_intersection_neempty x y hxy))
private theorem dualArrangementLine_spec (x y : E 3)
    (hxy : projectedPoint y ≠ projectedPoint x) :
    (dualArrangementLine x y hxy).1 =
      ((graphDualPlaneWitness x).1 : Set (E 3)) ∩
        ((graphDualPlaneWitness y).1 : Set (E 3)) := by
  exact Classical.choose_spec (plane_intersection_is_line (graphDualPlaneWitness x)
    (graphDualPlaneWitness y)
    (by
      intro h
      exact hxy (graphDualPlaneWitness_eq_imp_projected_eq x y h).symm)
    (graphDualPlane_intersection_neempty x y hxy))
private theorem dualArrangementLine_mem_iff (x y : E 3)
    (hxy : projectedPoint y ≠ projectedPoint x) (u : E 3) :
    u ∈ (dualArrangementLine x y hxy).1 ↔
      u ∈ graphDualPlane x ∧ u ∈ graphDualPlane y := by
  change u ∈ ((dualArrangementLine x y hxy).1 : Set (E 3)) ↔ _
  rw [dualArrangementLine_spec, graphDualPlaneWitness_coe, graphDualPlaneWitness_coe]
  exact Set.mem_inter_iff u _ _
private theorem projectedTriple_y_ne (x y z : E 3)
    (hproj : ¬ Collinear ℝ
      ({projectedPoint x, projectedPoint y, projectedPoint z} : Set (E 2))) :
    projectedPoint y ≠ projectedPoint x := by
  intro heq
  have hLI : LinearIndependent ℝ
      ![projectedPoint y - projectedPoint x, projectedPoint z - projectedPoint x] :=
    aux1216_vsub_pair_independent_iff_not_collinear.mpr hproj
  have hzero : projectedPoint y - projectedPoint x = 0 := sub_eq_zero.mpr heq
  have h := (LinearIndependent.pair_iff.mp hLI) 1 0 (by simp [hzero])
  norm_num at h
private theorem projectedTriple_z_ne (x y z : E 3)
    (hproj : ¬ Collinear ℝ
      ({projectedPoint x, projectedPoint y, projectedPoint z} : Set (E 2))) :
    projectedPoint z ≠ projectedPoint x := by
  intro heq
  have hLI : LinearIndependent ℝ
      ![projectedPoint y - projectedPoint x, projectedPoint z - projectedPoint x] :=
    aux1216_vsub_pair_independent_iff_not_collinear.mpr hproj
  have hzero : projectedPoint z - projectedPoint x = 0 := sub_eq_zero.mpr heq
  have h := (LinearIndependent.pair_iff.mp hLI) 0 1 (by simp [hzero])
  norm_num at h
private theorem projectedTriple_det_ne (x y z : E 3)
    (hproj : ¬ Collinear ℝ
      ({projectedPoint x, projectedPoint y, projectedPoint z} : Set (E 2))) :
    ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) ≠ 0 := by
  let a : ℝ := y 0 - x 0
  let b : ℝ := y 1 - x 1
  let c : ℝ := z 0 - x 0
  let d : ℝ := z 1 - x 1
  let vY : E 2 := WithLp.toLp 2 ![a,b]
  let vZ : E 2 := WithLp.toLp 2 ![c,d]
  have hLI : LinearIndependent ℝ ![vY,vZ] := by
    have h := aux1216_vsub_pair_independent_iff_not_collinear.mpr hproj
    have hdy : projectedPoint y - projectedPoint x = vY := by
      apply (WithLp.ext_iff 2).2
      funext i
      fin_cases i <;> simp [projectedPoint, vY, a, b]
    have hdz : projectedPoint z - projectedPoint x = vZ := by
      apply (WithLp.ext_iff 2).2
      funext i
      fin_cases i <;> simp [projectedPoint, vZ, c, d]
    rw [← hdy, ← hdz]
    exact h
  have hvY : vY ≠ 0 := by
    intro hzero
    have h := (LinearIndependent.pair_iff.mp hLI) 1 0 (by simp [hzero])
    norm_num at h
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_cases ha : a = 0
    · right
      intro hb
      apply hvY
      ext i
      fin_cases i <;> simp [vY, ha, hb]
    · exact Or.inl ha
  intro hdet
  have hdet' : a * d - b * c = 0 := by simpa [a, b, c, d] using hdet
  by_cases ha : a = 0
  · have hb : b ≠ 0 := by
      rcases hab with ha' | hb'
      · exact (ha' ha).elim
      · exact hb'
    have hc : c = 0 := by
      have hmul : b * c = 0 := by
        rw [ha] at hdet'
        nlinarith [hdet']
      exact (mul_eq_zero.mp hmul).resolve_left hb
    have hrel : d • vY + (-b) • vZ = 0 := by
      ext i
      fin_cases i <;> simp [vY, vZ, ha, hc] <;> ring
    have h := (LinearIndependent.pair_iff.mp hLI) d (-b) hrel
    exact hb (by linarith [h.2])
  · have hrel : c • vY + (-a) • vZ = 0 := by
      ext i
      fin_cases i
      · simp [vY, vZ] <;> ring
      · simp [vY, vZ]
        nlinarith [hdet']
    have h := (LinearIndependent.pair_iff.mp hLI) c (-a) hrel
    exact ha (by linarith [h.2])
private theorem graphDual_direction_condition (x : E 3) (H : Plane 3)
    (hH : (H.1 : Set (E 3)) = graphDualPlane x) {v : E 3}
    (hv : v ∈ H.1.direction) :
    v 2 + v 0 * x 0 + v 1 * x 1 = 0 := by
  let p := graphDualParam x 0 0
  have hp : p ∈ H.1 := by
    change p ∈ (H.1 : Set (E 3))
    rw [hH]
    exact graphDualParam_mem x 0 0
  have hvadd : v +ᵥ p ∈ H.1 := H.1.vadd_mem_of_mem_direction hv hp
  have hpGraph : p ∈ graphDualPlane x := graphDualParam_mem x 0 0
  have hvGraph : v +ᵥ p ∈ graphDualPlane x := by
    change v +ᵥ p ∈ (H.1 : Set (E 3)) at hvadd
    rw [hH] at hvadd
    exact hvadd
  change p 2 + p 0 * x 0 + p 1 * x 1 = x 2 at hpGraph
  change (v +ᵥ p) 2 + (v +ᵥ p) 0 * x 0 + (v +ᵥ p) 1 * x 1 = x 2 at hvGraph
  simp [graphDualParam, vadd_eq_add] at hpGraph hvGraph
  nlinarith [hpGraph, hvGraph]
private theorem dualArrangementLines_ne_of_projectedTriple (x y z : E 3)
    (hproj : ¬ Collinear ℝ
      ({projectedPoint x, projectedPoint y, projectedPoint z} : Set (E 2))) :
    dualArrangementLine x y (projectedTriple_y_ne x y z hproj) ≠
      dualArrangementLine x z (projectedTriple_z_ne x y z hproj) := by
  let hyx := projectedTriple_y_ne x y z hproj
  let hzx := projectedTriple_z_ne x y z hproj
  let ly := dualArrangementLine x y hyx
  let lz := dualArrangementLine x z hzx
  intro hEq
  have hflatEq : ly.1 = lz.1 := congrArg Subtype.val hEq
  have hsubX : ly.1 ≤ (graphDualPlaneWitness x).1 := by
    intro p hp
    have hpSet : p ∈ (ly.1 : Set (E 3)) := hp
    rw [dualArrangementLine_spec] at hpSet
    change p ∈ ((graphDualPlaneWitness x).1 : Set (E 3))
    exact hpSet.1
  have hsubY : ly.1 ≤ (graphDualPlaneWitness y).1 := by
    intro p hp
    have hpSet : p ∈ (ly.1 : Set (E 3)) := hp
    rw [dualArrangementLine_spec] at hpSet
    change p ∈ ((graphDualPlaneWitness y).1 : Set (E 3))
    exact hpSet.2
  have hsubZ : ly.1 ≤ (graphDualPlaneWitness z).1 := by
    intro p hp
    have hpLz : p ∈ lz.1 := by simpa [hflatEq] using hp
    have hpSet : p ∈ (lz.1 : Set (E 3)) := hpLz
    rw [dualArrangementLine_spec] at hpSet
    change p ∈ ((graphDualPlaneWitness z).1 : Set (E 3))
    exact hpSet.2
  have hdirNe : ly.1.direction ≠ ⊥ := by
    intro hbot
    have hfin : Module.finrank ℝ ly.1.direction = 0 := by simp [hbot]
    rw [ly.2.2] at hfin
    norm_num at hfin
  obtain ⟨v, hv, hvne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdirNe
  have hvx := graphDual_direction_condition x (graphDualPlaneWitness x)
    (graphDualPlaneWitness_coe x) ((AffineSubspace.direction_le hsubX) hv)
  have hvy := graphDual_direction_condition y (graphDualPlaneWitness y)
    (graphDualPlaneWitness_coe y) ((AffineSubspace.direction_le hsubY) hv)
  have hvz := graphDual_direction_condition z (graphDualPlaneWitness z)
    (graphDualPlaneWitness_coe z) ((AffineSubspace.direction_le hsubZ) hv)
  have heqY : v 0 * (y 0 - x 0) + v 1 * (y 1 - x 1) = 0 := by
    nlinarith [hvx, hvy]
  have heqZ : v 0 * (z 0 - x 0) + v 1 * (z 1 - x 1) = 0 := by
    nlinarith [hvx, hvz]
  have hdet := projectedTriple_det_ne x y z hproj
  have hprod0 :
      ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) * v 0 = 0 := by
    calc
      _ = (z 1 - x 1) *
          (v 0 * (y 0 - x 0) + v 1 * (y 1 - x 1)) -
          (y 1 - x 1) * (v 0 * (z 0 - x 0) + v 1 * (z 1 - x 1)) := by ring
      _ = 0 := by rw [heqY, heqZ]; ring
  have hprod1 :
      ((y 0 - x 0) * (z 1 - x 1) - (y 1 - x 1) * (z 0 - x 0)) * v 1 = 0 := by
    calc
      _ = (y 0 - x 0) *
          (v 0 * (z 0 - x 0) + v 1 * (z 1 - x 1)) -
          (z 0 - x 0) * (v 0 * (y 0 - x 0) + v 1 * (y 1 - x 1)) := by ring
      _ = 0 := by rw [heqY, heqZ]; ring
  have hv0 : v 0 = 0 := (mul_eq_zero.mp hprod0).resolve_left hdet
  have hv1 : v 1 = 0 := (mul_eq_zero.mp hprod1).resolve_left hdet
  have hv2 : v 2 = 0 := by rw [hv0, hv1] at hvx; linarith
  apply hvne
  apply (WithLp.ext_iff 2).2
  funext i
  fin_cases i
  · exact hv0
  · exact hv1
  · exact hv2
private theorem dualArrangementLine_designated_cap (S : Finset (E 3)) (x : E 3)
    (Z : Finset (E 3))
    (hZ : ∀ u ∈ Z, u ∈ graphDualPlane x ∧ ∃ y ∈ S, ∃ z ∈ S,
      ¬ Collinear ℝ ({WithLp.toLp 2 ![x 0,x 1], WithLp.toLp 2 ![y 0,y 1],
        WithLp.toLp 2 ![z 0,z 1]} : Set (E 2)) ∧
        u ∈ graphDualPlane y ∧ u ∈ graphDualPlane z)
    (w : E 3) (hw : projectedPoint w ≠ projectedPoint x) :
    (Z.filter (fun u => u ∈ (dualArrangementLine x w hw).1)).card ≤ S.card := by
  classical
  let l := dualArrangementLine x w hw
  let T := Z.filter (fun u => u ∈ l.1)
  let hmemZ (q : {u // u ∈ T}) : q.1 ∈ Z := (Finset.mem_filter.mp q.2).1
  let yOf (q : {u // u ∈ T}) : E 3 := Classical.choose (hZ q.1 (hmemZ q)).2
  have ySpec (q : {u // u ∈ T}) :
      yOf q ∈ S ∧ ∃ z ∈ S,
        ¬ Collinear ℝ ({WithLp.toLp 2 ![x 0,x 1], WithLp.toLp 2 ![yOf q 0,yOf q 1],
          WithLp.toLp 2 ![z 0,z 1]} : Set (E 2)) ∧
          q.1 ∈ graphDualPlane (yOf q) ∧ q.1 ∈ graphDualPlane z :=
    Classical.choose_spec (hZ q.1 (hmemZ q)).2
  let zOf (q : {u // u ∈ T}) : E 3 := Classical.choose (ySpec q).2
  have zSpec (q : {u // u ∈ T}) :
      zOf q ∈ S ∧
        ¬ Collinear ℝ ({WithLp.toLp 2 ![x 0,x 1], WithLp.toLp 2 ![yOf q 0,yOf q 1],
          WithLp.toLp 2 ![zOf q 0,zOf q 1]} : Set (E 2)) ∧
          q.1 ∈ graphDualPlane (yOf q) ∧ q.1 ∈ graphDualPlane (zOf q) :=
    Classical.choose_spec (ySpec q).2
  have hproj (q : {u // u ∈ T}) :
      ¬ Collinear ℝ
        ({projectedPoint x, projectedPoint (yOf q), projectedPoint (zOf q)} : Set (E 2)) := by
    simpa [projectedPoint] using (zSpec q).2.1
  let arrangementLine (q : {p : E 3 // projectedPoint p ≠ projectedPoint x}) :=
    dualArrangementLine x q.1 q.2
  let lineY (q : {u // u ∈ T}) :=
    arrangementLine ⟨yOf q, projectedTriple_y_ne x (yOf q) (zOf q) (hproj q)⟩
  let lineZ (q : {u // u ∈ T}) :=
    arrangementLine ⟨zOf q, projectedTriple_z_ne x (yOf q) (zOf q) (hproj q)⟩
  let partner (q : {u // u ∈ T}) : E 3 := if lineY q = l then zOf q else yOf q
  have partner_mem (q : {u // u ∈ T}) : partner q ∈ S := by
    by_cases hEq : lineY q = l
    · simpa [partner, hEq] using (zSpec q).1
    · simpa [partner, hEq] using (ySpec q).1
  have partner_valid (q : {u // u ∈ T}) :
      projectedPoint (partner q) ≠ projectedPoint x := by
    by_cases hEq : lineY q = l
    · simpa [partner, hEq] using
        (projectedTriple_z_ne x (yOf q) (zOf q) (hproj q))
    · simpa [partner, hEq] using
        (projectedTriple_y_ne x (yOf q) (zOf q) (hproj q))
  let partnerLine (q : {u // u ∈ T}) :=
    arrangementLine ⟨partner q, partner_valid q⟩
  have partnerLine_ne (q : {u // u ∈ T}) : partnerLine q ≠ l := by
    by_cases hEq : lineY q = l
    · have hYZ : lineY q ≠ lineZ q :=
        dualArrangementLines_ne_of_projectedTriple x (yOf q) (zOf q) (hproj q)
      have hpartnerIsZ : partnerLine q = lineZ q := by
        apply congrArg arrangementLine
        apply Subtype.ext
        simp [partner, hEq]
      intro hbad
      have hzEq : lineZ q = l := hpartnerIsZ.symm.trans hbad
      exact hYZ (hEq.trans hzEq.symm)
    · have hpartnerIsY : partnerLine q = lineY q := by
        apply congrArg arrangementLine
        apply Subtype.ext
        simp [partner, hEq]
      intro hbad
      exact hEq (hpartnerIsY.symm.trans hbad)
  have partner_inc (q : {u // u ∈ T}) : q.1 ∈ (partnerLine q).1 := by
    apply (dualArrangementLine_mem_iff x (partner q) (partner_valid q) q.1).2
    constructor
    · exact (hZ q.1 (hmemZ q)).1
    · by_cases hEq : lineY q = l
      · simpa [partner, hEq] using (zSpec q).2.2.2
      · simpa [partner, hEq] using (zSpec q).2.2.1
  have hcard : T.card ≤ S.card := by
    calc
      T.card = T.attach.card := by simp
      _ ≤ S.card := Finset.card_le_card_of_injOn partner
        (by
          intro q hq
          exact partner_mem q)
        (by
          intro q hq r hr hpr
          have hvalidEq :
              (⟨partner q, partner_valid q⟩ :
                {p : E 3 // projectedPoint p ≠ projectedPoint x}) =
              ⟨partner r, partner_valid r⟩ := Subtype.ext hpr
          have hlineEq : partnerLine q = partnerLine r := congrArg arrangementLine hvalidEq
          have hbound := affine_lines_intersection_bound 3 l (partnerLine q)
            (partnerLine_ne q).symm
          have hboundNat : ((l.1 : Set (E 3)) ∩
              ((partnerLine q).1 : Set (E 3))).ncard ≤ 1 := by
            exact_mod_cast hbound.2
          have hsub := (Set.ncard_le_one hbound.1).mp hboundNat
          apply Subtype.ext
          apply hsub
          · exact ⟨(Finset.mem_filter.mp q.2).2, partner_inc q⟩
          · have hrinc : r.1 ∈ (partnerLine q).1 := by
              rw [hlineEq]
              exact partner_inc r
            exact ⟨(Finset.mem_filter.mp r.2).2, hrinc⟩)
  exact hcard
theorem graph_dual_anchor_lines (S : Finset (E 3)) (x : E 3) (Z : Finset (E 3))
    (hZ : ∀ u ∈ Z, u ∈ graphDualPlane x ∧ ∃ y ∈ S, ∃ z ∈ S,
      ¬ Collinear ℝ ({WithLp.toLp 2 ![x 0,x 1], WithLp.toLp 2 ![y 0,y 1],
        WithLp.toLp 2 ![z 0,z 1]} : Set (E 2)) ∧
        u ∈ graphDualPlane y ∧ u ∈ graphDualPlane z) :
    ∃ L : Finset (Line 3), L.card ≤ S.card ∧
      (∀ l ∈ L, (l.1 : Set (E 3)) ⊆ graphDualPlane x) ∧
      (∀ u ∈ Z, 2 ≤ (L.filter (fun l => u ∈ l.1)).card) ∧
      (∀ l ∈ L, (Z.filter (fun u => u ∈ l.1)).card ≤ S.card) := by
  classical
  let I := S.filter (fun y => projectedPoint y ≠ projectedPoint x)
  let lineFor (q : {y : E 3 // y ∈ I}) : Line 3 :=
    dualArrangementLine x q.1 (Finset.mem_filter.mp q.2).2
  let L : Finset (Line 3) := I.attach.image lineFor
  have hLcard : L.card ≤ S.card := by
    calc
      L.card ≤ I.attach.card := Finset.card_image_le
      _ = I.card := by simp
      _ ≤ S.card := Finset.card_filter_le S _
  refine ⟨L, hLcard, ?_, ?_, ?_⟩
  · intro l hl u hu
    rcases Finset.mem_image.mp hl with ⟨q, hq, rfl⟩
    change u ∈ (dualArrangementLine x q.1 (Finset.mem_filter.mp q.2).2).1 at hu
    exact (dualArrangementLine_mem_iff x q.1 (Finset.mem_filter.mp q.2).2 u).mp hu |>.1
  · intro u hu
    rcases hZ u hu with ⟨huX, y, hyS, z, hzS, hprojRaw, huY, huZ⟩
    have hproj : ¬ Collinear ℝ
        ({projectedPoint x, projectedPoint y, projectedPoint z} : Set (E 2)) := by
      simpa [projectedPoint] using hprojRaw
    have hyx := projectedTriple_y_ne x y z hproj
    have hzx := projectedTriple_z_ne x y z hproj
    let qy : {a : E 3 // a ∈ I} := ⟨y, Finset.mem_filter.mpr ⟨hyS, hyx⟩⟩
    let qz : {a : E 3 // a ∈ I} := ⟨z, Finset.mem_filter.mpr ⟨hzS, hzx⟩⟩
    let ly := dualArrangementLine x y hyx
    let lz := dualArrangementLine x z hzx
    have hlymem : ly ∈ L := by
      change ly ∈ I.attach.image lineFor
      apply Finset.mem_image.mpr
      refine ⟨qy, Finset.mem_attach _ _, ?_⟩
      dsimp [ly, lineFor, qy]
    have hlzmem : lz ∈ L := by
      change lz ∈ I.attach.image lineFor
      apply Finset.mem_image.mpr
      refine ⟨qz, Finset.mem_attach _ _, ?_⟩
      dsimp [lz, lineFor, qz]
    have huLy : u ∈ ly.1 :=
      (dualArrangementLine_mem_iff x y hyx u).2 ⟨huX, huY⟩
    have huLz : u ∈ lz.1 :=
      (dualArrangementLine_mem_iff x z hzx u).2 ⟨huX, huZ⟩
    have hlyz : ly ≠ lz := by
      simpa [ly, lz] using dualArrangementLines_ne_of_projectedTriple x y z hproj
    have hpairSub : ({ly, lz} : Finset (Line 3)) ⊆
        L.filter (fun l => u ∈ l.1) := by
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hlymem, huLy⟩
      · exact Finset.mem_filter.mpr ⟨hlzmem, huLz⟩
    calc
      2 = ({ly, lz} : Finset (Line 3)).card := by simp [hlyz]
      _ ≤ (L.filter (fun l => u ∈ l.1)).card := Finset.card_le_card hpairSub
  · intro l hl
    rcases Finset.mem_image.mp hl with ⟨q, hq, rfl⟩
    exact dualArrangementLine_designated_cap S x Z hZ q.1
      (Finset.mem_filter.mp q.2).2
end DistinctDistances.TrackC
end
