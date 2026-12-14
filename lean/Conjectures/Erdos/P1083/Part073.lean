import Mathlib
import Conjectures.Erdos.P1083.Part065

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackC.NormalPlaneUniqueness
noncomputable section
namespace DistinctDistances.TrackC
theorem unit_normal_planes_eq (a b : E 3) (ω ω' : ℝ) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hplane : {w : E 3 | inner ℝ w a = ω} = {w : E 3 | inner ℝ w b = ω'}) :
    (a = b ∧ ω = ω') ∨ (a = -b ∧ ω = -ω') := by
  let t : ℝ := inner ℝ b a
  let v : E 3 := b - t • a
  have hva : inner ℝ v a = 0 := by
    simp [v, t, inner_sub_left, inner_smul_left, inner_self_eq_norm_sq_to_K, ha]
  have hbaseA : inner ℝ (ω • a) a = ω := by
    simp [inner_smul_left, inner_self_eq_norm_sq_to_K, ha]
  have hbaseB : inner ℝ (ω • a) b = ω' := by
    have hmA : ω • a ∈ {w : E 3 | inner ℝ w a = ω} := hbaseA
    have hmB : ω • a ∈ {w : E 3 | inner ℝ w b = ω'} := by
      rw [← hplane]
      exact hmA
    exact hmB
  have hshiftA : inner ℝ (ω • a + v) a = ω := by
    simp [inner_add_left, inner_smul_left, inner_self_eq_norm_sq_to_K, ha, hva]
  have hshiftB : inner ℝ (ω • a + v) b = ω' := by
    have hmA : ω • a + v ∈ {w : E 3 | inner ℝ w a = ω} := hshiftA
    have hmB : ω • a + v ∈ {w : E 3 | inner ℝ w b = ω'} := by
      rw [← hplane]
      exact hmA
    exact hmB
  have hvb : inner ℝ v b = 0 := by
    have hshift := hshiftB
    rw [inner_add_left, inner_smul_left] at hshift
    have hbase := hbaseB
    rw [inner_smul_left] at hbase
    linarith
  have hvv : inner ℝ v v = 0 := by
    calc
      inner ℝ v v = inner ℝ v (b - t • a) := by rfl
      _ = inner ℝ v b - inner ℝ v (t • a) := by rw [inner_sub_right]
      _ = 0 := by rw [inner_smul_right, hvb, hva]; ring
  have hvzero : v = 0 := inner_self_eq_zero.mp hvv
  have hba : b = t • a := by
    have h : b - t • a = 0 := by simpa [v] using hvzero
    exact sub_eq_zero.mp h
  have hbb : inner ℝ b b = 1 := by
    simpa [inner_self_eq_norm_sq_to_K, hb]
  have hscaled : inner ℝ (t • a) (t • a) = 1 := by
    simpa [hba] using hbb
  have htsq : t^2 = 1 := by
    have h := hscaled
    rw [inner_smul_left, inner_smul_right] at h
    rw [inner_self_eq_norm_sq_to_K] at h
    simp [ha] at h
    nlinarith
  have htsign : t = 1 ∨ t = -1 := by
    rcases lt_trichotomy t 0 with ht | ht | ht
    · right
      nlinarith
    · exfalso
      rw [ht] at htsq
      norm_num at htsq
    · left
      nlinarith
  have hω : ω * t = ω' := by
    have h := hbaseB
    simp [hba, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, ha] at h
    nlinarith
  rcases htsign with ht | ht
  · left
    exact ⟨by simpa [ht] using hba.symm, by simpa [ht] using hω⟩
  · right
    have hab : a = -b := by
      calc
        a = -(t • a) := by simp [ht]
        _ = -b := congrArg Neg.neg hba.symm
    have hω' : ω = -ω' := by
      have h := hω
      rw [ht] at h
      linarith
    exact ⟨hab, hω'⟩
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.MotionConjugation
noncomputable section
namespace DistinctDistances.TrackC
theorem motionConjugate_linear (R : E 3 ≃ₗᵢ[ℝ] E 3) (g : Motion 3) :
    (motionConjugate R g).toAffineEquiv.linear.toLinearMap =
      R.toLinearMap.comp (g.toAffineEquiv.linear.toLinearMap.comp R.symm.toLinearMap) := rfl
theorem proper_rotation_symm (R : E 3 ≃ₗᵢ[ℝ] E 3) (hR : LinearMap.det R.toLinearMap = 1) :
    LinearMap.det R.symm.toLinearMap = 1 := by
  have heq : R.toLinearMap.comp R.symm.toLinearMap = LinearMap.id := by
    ext x
    simp
  have h := congrArg LinearMap.det heq
  rw [LinearMap.det_comp,hR,LinearMap.det_id,one_mul] at h
  exact h
theorem reverse_motion_conjugate (R : E 3 ≃ₗᵢ[ℝ] E 3)
    (hR : LinearMap.det R.toLinearMap = 1) (g : Motion 3) (hg : reverseMotion g) :
    reverseMotion (motionConjugate R g) := by
  unfold reverseMotion at hg ⊢
  rw [motionConjugate_linear,LinearMap.det_comp,LinearMap.det_comp,hR,hg,
    proper_rotation_symm R hR]
  norm_num
theorem axis_motionConjugate (R : E 3 ≃ₗᵢ[ℝ] E 3) (g : Motion 3) :
    axis (motionConjugate R g) = (axis g).map R.toLinearMap := by
  ext x
  constructor
  · intro hx
    change R (g.linearIsometryEquiv (R.symm x))+x = 0 at hx
    have hy : R.symm x ∈ axis g := by
      change g.linearIsometryEquiv (R.symm x)+R.symm x = 0
      apply R.injective
      simpa only [map_add,map_zero,R.apply_symm_apply] using hx
    exact Submodule.mem_map.mpr ⟨R.symm x,hy,R.apply_symm_apply x⟩
  · rintro ⟨y,hy,rfl⟩
    change g.linearIsometryEquiv y+y = 0 at hy
    change R (g.linearIsometryEquiv (R.symm (R y)))+R y = 0
    rw [R.symm_apply_apply,← map_add,hy,map_zero]
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.AxisAvoidanceTransport
noncomputable section
namespace DistinctDistances.TrackC
theorem axis_avoidance_conjugate (R : E 3 ≃ₗᵢ[ℝ] E 3) (g : Motion 3) (S : Finset (E 3))
    (havoid : axisAvoidsTriples g S) :
    axisAvoidsTriples (motionConjugate R g) (S.image R) := by
  intro x hx y hy z hz hncol
  rcases Finset.mem_image.mp hx with ⟨x₀, hx₀, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨y₀, hy₀, rfl⟩
  rcases Finset.mem_image.mp hz with ⟨z₀, hz₀, rfl⟩
  have hAI_image : AffineIndependent ℝ ![R x₀, R y₀, R z₀] := by
    simpa using (affineIndependent_iff_not_collinear_set (k := ℝ)
      (p₁ := R x₀) (p₂ := R y₀) (p₃ := R z₀)).2 hncol
  have hcomp : R.toLinearEquiv.toAffineEquiv ∘ ![x₀, y₀, z₀] = ![R x₀, R y₀, R z₀] := by
    funext i
    fin_cases i <;> rfl
  have hAI_comp : AffineIndependent ℝ
      (R.toLinearEquiv.toAffineEquiv ∘ ![x₀, y₀, z₀]) := by
    rw [hcomp]
    exact hAI_image
  have hAI_source : AffineIndependent ℝ ![x₀, y₀, z₀] := by
    exact (R.toLinearEquiv.toAffineEquiv.affineIndependent_iff
      (p := ![x₀, y₀, z₀])).mp hAI_comp
  have hncol_source : ¬ Collinear ℝ ({x₀, y₀, z₀} : Set (E 3)) := by
    simpa using (affineIndependent_iff_not_collinear_set (k := ℝ)
      (p₁ := x₀) (p₂ := y₀) (p₃ := z₀)).mp hAI_source
  have hRlin : R.toAffineIsometryEquiv.toAffineEquiv.linear.toLinearMap =
      R.toLinearMap := by
    ext v
    rfl
  have hspan :
      (vectorSpan ℝ ({x₀, y₀, z₀} : Set (E 3))).map
          R.toAffineIsometryEquiv.toAffineEquiv.linear.toLinearMap =
        vectorSpan ℝ ({R x₀, R y₀, R z₀} : Set (E 3)) := by
    simpa using (AffineMap.map_vectorSpan
      (f := R.toAffineIsometryEquiv.toAffineEquiv.toAffineMap)
      (s := ({x₀, y₀, z₀} : Set (E 3))))
  have hmap :
      (axis g ⊓ vectorSpan ℝ ({x₀, y₀, z₀} : Set (E 3))).map
          R.toAffineIsometryEquiv.toAffineEquiv.linear.toLinearMap =
        (axis g).map R.toAffineIsometryEquiv.toAffineEquiv.linear.toLinearMap ⊓
          (vectorSpan ℝ ({x₀, y₀, z₀} : Set (E 3))).map
            R.toAffineIsometryEquiv.toAffineEquiv.linear.toLinearMap := by
    apply le_antisymm
    · exact le_inf (Submodule.map_mono inf_le_left) (Submodule.map_mono inf_le_right)
    · intro v hv
      rcases Submodule.mem_map.mp hv.1 with ⟨u, hu, huv⟩
      rcases Submodule.mem_map.mp hv.2 with ⟨w, hw, hwv⟩
      have huw : u = w := by
        apply R.toLinearEquiv.injective
        simpa only [hRlin, LinearEquiv.coe_toLinearMap] using huv.trans hwv.symm
      subst w
      exact Submodule.mem_map.mpr ⟨u, ⟨hu, hw⟩, huv⟩
  have havoid_source := havoid x₀ hx₀ y₀ hy₀ z₀ hz₀ hncol_source
  rw [axis_motionConjugate, hRlin.symm, ← hspan, ← hmap, havoid_source]
  simp
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.CanonicalCayley
noncomputable section
open scoped BigOperators
open Classical
noncomputable section
namespace DistinctDistances.TrackC
set_option maxHeartbeats 2000000 in
theorem canonical_reversing_block (g : Motion 3) (hrev : reverseMotion g)
    (haxis : axis g = Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)}) :
    ∃ a b : ℝ, a ^ 2 + b ^ 2 = 1 ∧ 1 + a ≠ 0 ∧
      ∀ x : E 3, g.linearIsometryEquiv x =
        WithLp.toLp 2 ![a*x 0-b*x 1,b*x 0+a*x 1,-x 2] := by
  let S := g.linearIsometryEquiv
  let e₀ : E 3 := EuclideanSpace.single (0 : Fin 3) 1
  let e₁ : E 3 := EuclideanSpace.single (1 : Fin 3) 1
  let e₂ : E 3 := EuclideanSpace.single (2 : Fin 3) 1
  have he₂axis : e₂ ∈ axis g := by
    rw [haxis]
    exact Submodule.subset_span (Set.mem_singleton _)
  have hSe₂ : S e₂ = -e₂ := by
    have h := he₂axis
    change g.toAffineEquiv.linear.toLinearMap e₂ + e₂ = 0 at h
    have h' : S e₂ + e₂ = 0 := by
      simpa [S, AffineIsometryEquiv.linear_eq_linear_isometry] using h
    exact eq_neg_of_add_eq_zero_left h'
  have hthird₀ : (S e₀) 2 = 0 := by
    have h := S.inner_map_map e₀ e₂
    rw [hSe₂] at h
    simpa [e₀,e₂,PiLp.inner_apply,Fin.sum_univ_three,PiLp.single_apply] using h
  have hthird₁ : (S e₁) 2 = 0 := by
    have h := S.inner_map_map e₁ e₂
    rw [hSe₂] at h
    simpa [e₁,e₂,PiLp.inner_apply,Fin.sum_univ_three,PiLp.single_apply] using h
  let a : ℝ := (S e₀) 0
  let b : ℝ := (S e₀) 1
  let c : ℝ := (S e₁) 0
  let d : ℝ := (S e₁) 1
  have hnorm : a ^ 2 + b ^ 2 = 1 := by
    have h := S.inner_map_map e₀ e₀
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Fin.sum_univ_three] at h
    simpa [a,b,e₀,PiLp.inner_apply,Fin.sum_univ_three,hthird₀,pow_two] using h
  have hdot : a*c+b*d = 0 := by
    have h := S.inner_map_map e₀ e₁
    simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,Fin.sum_univ_three] at h
    simpa [a,b,c,d,e₀,e₁,PiLp.inner_apply,Fin.sum_univ_three,hthird₀,hthird₁,mul_comm] using h
  have hmat : spatialIsometryMatrix S = !![a,c,0;b,d,0;0,0,-1] := by
    ext i j
    fin_cases i <;> fin_cases j
    all_goals simp [spatialIsometryMatrix,LinearMap.toMatrix_apply,homRotationStdBasis,
      EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,a,b,c,d,e₀,e₁,e₂,
      hthird₀,hthird₁,hSe₂]
  have hdetS : LinearMap.det S.toLinearMap = -1 := by
    simpa [S,reverseMotion,AffineIsometryEquiv.linear_eq_linear_isometry] using hrev
  have hdet : a*d-b*c = 1 := by
    have h := (LinearMap.det_toMatrix homRotationStdBasis S.toLinearMap).trans hdetS
    change Matrix.det (spatialIsometryMatrix S) = -1 at h
    rw [hmat] at h
    simp only [Matrix.det_fin_three] at h
    norm_num at h
    linarith
  have hc : c = -b := by
    calc
      c = c*(a^2+b^2) := by rw [hnorm,mul_one]
      _ = a*(a*c+b*d)-b*(a*d-b*c) := by ring
      _ = -b := by rw [hdot,hdet];ring
  have hd : d = a := by
    calc
      d = d*(a^2+b^2) := by rw [hnorm,mul_one]
      _ = b*(a*c+b*d)+a*(a*d-b*c) := by ring
      _ = a := by rw [hdot,hdet];ring
  have hS₀ : S e₀ = WithLp.toLp 2 ![a,b,0] := by
    ext i
    fin_cases i <;> simp [a,b,hthird₀]
  have hS₁ : S e₁ = WithLp.toLp 2 ![-b,a,0] := by
    ext i
    fin_cases i
    · simpa [c] using hc
    · simpa [d] using hd
    · simpa using hthird₁
  have hSapply (x : E 3) : S x = WithLp.toLp 2 ![a*x 0-b*x 1,b*x 0+a*x 1,-x 2] := by
    have hx : x = x 0 • e₀ + x 1 • e₁ + x 2 • e₂ := by
      ext i
      fin_cases i <;> simp [e₀,e₁,e₂,PiLp.single_apply]
    calc
      S x = S (x 0 • e₀ + x 1 • e₁ + x 2 • e₂) := congrArg S hx
      _ = _ := by
        rw [map_add,map_add,map_smul,map_smul,map_smul,hS₀,hS₁,hSe₂]
        ext i
        fin_cases i <;> simp [e₂,PiLp.single_apply] <;> ring
  have hden : 1+a ≠ 0 := by
    intro hzero
    have ha : a = -1 := by linarith
    have hb : b = 0 := by nlinarith [hnorm]
    have he₀axis : e₀ ∈ axis g := by
      change g.toAffineEquiv.linear.toLinearMap e₀ + e₀ = 0
      change S e₀+e₀ = 0
      rw [hSapply,ha,hb]
      ext i
      fin_cases i <;> simp [e₀,PiLp.single_apply]
    rw [haxis] at he₀axis
    obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp he₀axis
    have h := congrArg (fun v : E 3 => v 0) ht
    norm_num [e₀,PiLp.single_apply] at h
  exact ⟨a,b,hnorm,hden,hSapply⟩
set_option maxHeartbeats 1000000 in
theorem canonical_reversing_graph (g : Motion 3) (hrev : reverseMotion g)
    (haxis : axis g = Submodule.span ℝ {EuclideanSpace.single (2 : Fin 3) (1 : ℝ)}) :
    ∃ s ω d₀ d₁ : ℝ, ∀ x : E 3,
      ((x+g x) 2)/2 = s ∧
      ((x-g x) 0)/2 = d₀-ω*((x+g x) 1)/2 ∧
      ((x-g x) 1)/2 = d₁+ω*((x+g x) 0)/2 := by
  obtain ⟨a,b,hnorm,hden,hS⟩ := canonical_reversing_block g hrev haxis
  let ω : ℝ := -b/(1+a)
  let h := g 0
  have hcoef₀ : 1-a = -ω*b := by
    dsimp [ω]
    field_simp [hden]
    nlinarith [hnorm]
  have hcoef₁ : b = -ω*(1+a) := by
    dsimp [ω]
    field_simp [hden]
  have hg (x : E 3) : g x = WithLp.toLp 2 ![a*x 0-b*x 1,b*x 0+a*x 1,-x 2]+h := by
    calc
      g x = g (x +ᵥ (0 : E 3)) := by simp
      _ = g.linearIsometryEquiv x +ᵥ g 0 := g.map_vadd 0 x
      _ = _ := by rw [hS];rfl
  refine ⟨h 2/2,ω,(-h 0+ω*h 1)/2,(-h 1-ω*h 0)/2,?_⟩
  intro x
  rw [hg]
  change (x 2+(-x 2+h 2))/2 = h 2/2 ∧
    (x 0-(a*x 0-b*x 1+h 0))/2 = (-h 0+ω*h 1)/2-ω*(x 1+(b*x 0+a*x 1+h 1))/2 ∧
    (x 1-(b*x 0+a*x 1+h 1))/2 = (-h 1-ω*h 0)/2+ω*(x 0+(a*x 0-b*x 1+h 0))/2
  refine ⟨by ring,?_,?_⟩
  · have h₀ := congrArg (fun q : ℝ => q*x 0) hcoef₀
    have h₁ := congrArg (fun q : ℝ => q*x 1) hcoef₁
    nlinarith only [h₀,h₁]
  · have h₀ := congrArg (fun q : ℝ => q*x 1) hcoef₀
    have h₁ := congrArg (fun q : ℝ => q*x 0) hcoef₁
    nlinarith only [h₀,h₁]
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.DualCloudTransport
noncomputable section
namespace DistinctDistances.TrackC
private theorem aux1217_affineMap_linear_injective (φ : E 3 →ᵃ[ℝ] E 3)
    (hφ : Function.Injective φ) : Function.Injective φ.linear := by
  intro u v huv
  have hpoints : φ (u +ᵥ (0 : E 3)) = φ (v +ᵥ (0 : E 3)) := by
    calc
      φ (u +ᵥ (0 : E 3)) = φ.linear u +ᵥ φ 0 := φ.map_vadd 0 u
      _ = φ.linear v +ᵥ φ 0 := by rw [huv]
      _ = φ (v +ᵥ (0 : E 3)) := (φ.map_vadd 0 v).symm
  have h := hφ hpoints
  simpa using h
private theorem affineMap_finrank_direction (φ : E 3 →ᵃ[ℝ] E 3)
    (hφ : Function.Injective φ) (s : AffineSubspace ℝ (E 3)) :
    Module.finrank ℝ (s.map φ).direction = Module.finrank ℝ s.direction := by
  rw [AffineSubspace.map_direction]
  let g : s.direction →ₗ[ℝ] E 3 := φ.linear.comp s.direction.subtype
  have hginj : Function.Injective g := by
    intro u v huv
    apply Subtype.ext
    exact aux1217_affineMap_linear_injective φ hφ (by simpa [g] using huv)
  have hrange : LinearMap.range g = s.direction.map φ.linear := by
    ext z
    constructor
    · intro hz
      obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hz
      exact Submodule.mem_map.mpr ⟨u.1, u.2, rfl⟩
    · intro hz
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hz
      exact LinearMap.mem_range.mpr ⟨⟨u, hu⟩, rfl⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hginj]
private noncomputable def affineMapFlat {k : ℕ} (φ : E 3 →ᵃ[ℝ] E 3)
    (hφ : Function.Injective φ) (H : Flat 3 k) : Flat 3 k := by
  refine ⟨H.1.map φ, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := H.2.1
    exact ⟨φ x, AffineSubspace.mem_map.mpr ⟨x, hx, rfl⟩⟩
  · rw [affineMap_finrank_direction φ hφ H.1]
    exact H.2.2
private theorem affine_image_pointsOn_card {k : ℕ}
    (T : E 3 ≃ᵃ[ℝ] E 3) (S : Finset (E 3)) (H : Flat 3 k) :
    (pointsOn (S.image T) H).card =
      (pointsOn S (affineMapFlat T.symm.toAffineMap T.symm.injective H)).card := by
  classical
  let H' := affineMapFlat T.symm.toAffineMap T.symm.injective H
  have hmem (x : E 3) : x ∈ H'.1 ↔ T x ∈ H.1 := by
    change x ∈ H.1.map T.symm.toAffineMap ↔ T x ∈ H.1
    simpa using
      (AffineSubspace.mem_map_iff_mem_of_injective
        (f := T.symm.toAffineMap) (x := T x) (s := H.1) T.symm.injective)
  have hfilter : pointsOn (S.image T) H = (pointsOn S H').image T := by
    ext y
    constructor
    · intro hy
      rcases Finset.mem_filter.mp hy with ⟨hyS, hyH⟩
      rcases Finset.mem_image.mp hyS with ⟨x, hxS, rfl⟩
      exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxS, (hmem x).2 hyH⟩, rfl⟩
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rcases Finset.mem_filter.mp hx with ⟨hxS, hxH⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨x, hxS, rfl⟩, (hmem x).1 hxH⟩
  rw [hfilter, Finset.card_image_of_injective _ T.injective]
theorem affine_cloud_caps (T : E 3 ≃ᵃ[ℝ] E 3) (S : Finset (E 3)) (L B : ℝ)
    (hline : ∀ l : Line 3, ((pointsOn S l).card : ℝ) < L)
    (hplane : ∀ H : Plane 3, ((pointsOn S H).card : ℝ) < B) :
    (S.image T).card = S.card ∧
      (∀ l : Line 3, ((pointsOn (S.image T) l).card : ℝ) < L) ∧
      (∀ H : Plane 3, ((pointsOn (S.image T) H).card : ℝ) < B) := by
  refine ⟨Finset.card_image_of_injective _ T.injective, ?_, ?_⟩
  · intro l
    rw [affine_image_pointsOn_card T S l]
    exact hline (affineMapFlat T.symm.toAffineMap T.symm.injective l)
  · intro H
    rw [affine_image_pointsOn_card T S H]
    exact hplane (affineMapFlat T.symm.toAffineMap T.symm.injective H)
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.ModelDirectionTransverse
noncomputable section
namespace DistinctDistances.TrackC
theorem motion_model_direction_transverse (g : Motion 3) (S : Finset (E 3))
    (G : Flat 6 3) (hmodel : MotionFlatModel g S G) (z v : E 6)
    (hz : z ∈ G.1) (hv : v ∈ G.1.direction)
    (x₀ x₁ x₂ : E 3) (hx₀ : x₀ ∈ S) (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S)
    (htri : ¬ Collinear ℝ ({x₀,x₁,x₂} : Set (E 3)))
    (hz₀ : z ∈ pairFlatSet x₀ (g x₀)) (hz₁ : z ∈ pairFlatSet x₁ (g x₁))
    (hz₂ : z ∈ pairFlatSet x₂ (g x₂))
    (hv₀ : v+z ∈ pairFlatSet x₀ (g x₀)) (hv₁ : v+z ∈ pairFlatSet x₁ (g x₁))
    (hv₂ : v+z ∈ pairFlatSet x₂ (g x₂)) : v = 0 := by
  classical
  rcases hmodel with ⟨_, T, φ, hφ, hrange, hsection, hprojected⟩
  have hflat : G.1 = (⊤ : AffineSubspace ℝ (E 3)).map φ := by
    apply SetLike.coe_injective
    change (G.1 : Set (E 6)) = φ '' (Set.univ : Set (E 3))
    rw [Set.image_univ, hrange]
  have hdir : G.1.direction = LinearMap.range φ.linear := by
    rw [hflat, AffineSubspace.map_direction, AffineSubspace.direction_top,
      Submodule.map_top]
  have hvRange : v ∈ LinearMap.range φ.linear := by
    rw [← hdir]
    exact hv
  obtain ⟨q, hq⟩ := LinearMap.mem_range.mp hvRange
  have hzRange : z ∈ Set.range φ := by
    rw [hrange]
    exact hz
  obtain ⟨u, hu⟩ := hzRange
  have hzG' : v + z ∈ G.1 := by
    exact G.1.vadd_mem_of_mem_direction hv hz
  have hplanes (x : E 3) (hx : x ∈ S) (hpair : z ∈ pairFlatSet x (g x))
      (hpair' : v + z ∈ pairFlatSet x (g x)) :
      u ∈ graphDualPlane (T x) ∧ q +ᵥ u ∈ graphDualPlane (T x) := by
    have himage : z ∈ φ '' graphDualPlane (T x) := by
      rw [← hsection x hx]
      exact ⟨hpair, hz⟩
    obtain ⟨u₀, hu₀, hφu₀⟩ := himage
    have huu₀ : u₀ = u := hφ (hφu₀.trans hu.symm)
    subst u₀
    have himage' : v + z ∈ φ '' graphDualPlane (T x) := by
      rw [← hsection x hx]
      exact ⟨hpair', hzG'⟩
    obtain ⟨u₁, hu₁, hφu₁⟩ := himage'
    have hφqu : φ (q +ᵥ u) = v + z := by
      rw [φ.map_vadd, hq, hu]
      simp
    have huu₁ : u₁ = q +ᵥ u := hφ (hφu₁.trans hφqu.symm)
    have hqu₁ : q +ᵥ u ∈ graphDualPlane (T x) := by
      rw [← huu₁]
      exact hu₁
    exact ⟨hu₀, hqu₁⟩
  have hp0 := hplanes x₀ hx₀ hz₀ hv₀
  have hp1 := hplanes x₁ hx₁ hz₁ hv₁
  have hp2 := hplanes x₂ hx₂ hz₂ hv₂
  have hq0 : q 2 + q 0 * (T x₀) 0 + q 1 * (T x₀) 1 = 0 := by
    have h₀ := hp0.1
    have h₁ := hp0.2
    change u 2 + u 0 * (T x₀) 0 + u 1 * (T x₀) 1 = (T x₀) 2 at h₀
    change (q +ᵥ u) 2 + (q +ᵥ u) 0 * (T x₀) 0 +
      (q +ᵥ u) 1 * (T x₀) 1 = (T x₀) 2 at h₁
    simp only [vadd_eq_add, PiLp.add_apply] at h₁
    linarith
  have hq1 : q 2 + q 0 * (T x₁) 0 + q 1 * (T x₁) 1 = 0 := by
    have h₀ := hp1.1
    have h₁ := hp1.2
    change u 2 + u 0 * (T x₁) 0 + u 1 * (T x₁) 1 = (T x₁) 2 at h₀
    change (q +ᵥ u) 2 + (q +ᵥ u) 0 * (T x₁) 0 +
      (q +ᵥ u) 1 * (T x₁) 1 = (T x₁) 2 at h₁
    simp only [vadd_eq_add, PiLp.add_apply] at h₁
    linarith
  have hq2 : q 2 + q 0 * (T x₂) 0 + q 1 * (T x₂) 1 = 0 := by
    have h₀ := hp2.1
    have h₁ := hp2.2
    change u 2 + u 0 * (T x₂) 0 + u 1 * (T x₂) 1 = (T x₂) 2 at h₀
    change (q +ᵥ u) 2 + (q +ᵥ u) 0 * (T x₂) 0 +
      (q +ᵥ u) 1 * (T x₂) 1 = (T x₂) 2 at h₁
    simp only [vadd_eq_add, PiLp.add_apply] at h₁
    linarith
  let P (x : E 3) : E 2 := WithLp.toLp 2 ![(T x) 0, (T x) 1]
  let p : Fin 3 → E 2 := ![P x₀, P x₁, P x₂]
  have hnoncol : ¬ Collinear ℝ ({p 0, p 1, p 2} : Set (E 2)) := by
    simpa [p, P] using hprojected x₀ hx₀ x₁ hx₁ x₂ hx₂ htri
  have hAI : AffineIndependent ℝ p := by
    simpa [p] using (affineIndependent_iff_not_collinear_set (k := ℝ)
      (p₁ := p 0) (p₂ := p 1) (p₃ := p 2)).2 hnoncol
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![p 0 0, p 0 1, 1; p 1 0, p 1 1, 1; p 2 0, p 2 1, 1]
  have hrows : LinearIndependent ℝ M.row := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    have h0 := congrArg (fun r : Fin 3 → ℝ => r 0) ha
    have h1 := congrArg (fun r : Fin 3 → ℝ => r 1) ha
    have h2 := congrArg (fun r : Fin 3 → ℝ => r 2) ha
    simp [M, Fin.sum_univ_three] at h0 h1 h2
    have hsum : ∑ j : Fin 3, a j = 0 := by
      simpa [Fin.sum_univ_three] using h2
    have hpoints : ∑ j : Fin 3, a j • p j = 0 := by
      ext k
      fin_cases k
      · simpa [Fin.sum_univ_three] using h0
      · simpa [Fin.sum_univ_three] using h1
    have hweighted : Finset.univ.weightedVSub p a = 0 := by
      calc
        Finset.univ.weightedVSub p a =
            ∑ j : Fin 3, a j • (p j -ᵥ p 0) := by
          rw [Finset.univ.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero
            a p hsum (p 0), Finset.weightedVSubOfPoint_apply]
        _ = (∑ j : Fin 3, a j • p j) - (∑ j : Fin 3, a j) • p 0 := by
          simp only [vsub_eq_sub, smul_sub]
          rw [Finset.sum_sub_distrib, Finset.sum_smul]
        _ = 0 := by rw [hpoints, hsum]; simp
    have haAll : ∀ j : Fin 3, a j = 0 :=
      (affineIndependent_iff_of_fintype ℝ p).mp hAI a hsum hweighted
    exact haAll i
  have hMunit : IsUnit M := Matrix.linearIndependent_rows_iff_isUnit.mp hrows
  have hq0' : q 2 + q 0 * p 0 0 + q 1 * p 0 1 = 0 := by simpa [p, P] using hq0
  have hq1' : q 2 + q 0 * p 1 0 + q 1 * p 1 1 = 0 := by simpa [p, P] using hq1
  have hq2' : q 2 + q 0 * p 2 0 + q 1 * p 2 1 = 0 := by simpa [p, P] using hq2
  have hMmul : M.mulVec ![q 0, q 1, q 2] = 0 := by
    ext i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct, M, Fin.sum_univ_three]
      nlinarith [hq0']
    · simp [Matrix.mulVec, dotProduct, M, Fin.sum_univ_three]
      nlinarith [hq1']
    · simp [Matrix.mulVec, dotProduct, M, Fin.sum_univ_three]
      nlinarith [hq2']
  have hqvec : ![q 0, q 1, q 2] = 0 := by
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hMunit)
    simpa using hMmul
  have hqzero : q = 0 := by
    ext i
    fin_cases i
    · have h := congrArg (fun w : Fin 3 → ℝ => w 0) hqvec
      simpa using h
    · have h := congrArg (fun w : Fin 3 → ℝ => w 1) hqvec
      simpa using h
    · have h := congrArg (fun w : Fin 3 → ℝ => w 2) hqvec
      simpa using h
  rw [← hq]
  simp [hqzero]
end DistinctDistances.TrackC
end
