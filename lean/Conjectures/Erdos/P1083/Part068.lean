import Mathlib
import Conjectures.Erdos.P1083.Part061
import Conjectures.Erdos.P1083.Part062

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackB.ParameterDifferentialSupport
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
open scoped BigOperators
def rulingGraphDifferential {e : ℕ} (C : SkewCoordinates e) (w : Point (skewDim e + e)) :
    Point (skewDim e + e) →ₗ[ℂ] Point (e + e) :=
  LinearMap.pi (fun i => differential (rulingGraphPolynomials C i) w)
theorem bflat_pdiff_X {n : ℕ} (k : Fin n) (w δ : Point n) :
    differential (MvPolynomial.X k : Poly n) w δ = δ k := by
  simp only [differential, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, MvPolynomial.pderiv_X]
  simp [Pi.single_apply]
theorem bflat_pdiff_C {n : ℕ} (c : ℂ) (w δ : Point n) :
    differential (MvPolynomial.C c : Poly n) w δ = 0 := by
  simp only [differential, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, MvPolynomial.pderiv_C, map_zero, zero_mul,
    Finset.sum_const_zero]
theorem bflat_pdiff_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Poly n) (w δ : Point n) :
    differential (∑ i ∈ s, f i) w δ = ∑ i ∈ s, differential (f i) w δ := by
  classical
  simp only [differential, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  simp_rw [map_sum, Finset.sum_mul]
  exact Finset.sum_comm
theorem bflat_pdiff_C_mul_X_mul_X {n : ℕ} (c : ℂ) (a b : Fin n) (w δ : Point n) :
    differential (MvPolynomial.C c * MvPolynomial.X a * MvPolynomial.X b) w δ =
      c * (δ a * w b + w a * δ b) := by
  have hCa : differential (MvPolynomial.C c * MvPolynomial.X a : Poly n) w δ =
      c * δ a := by
    rw [differential_mul_X, bflat_pdiff_C]
    simp only [mul_zero, zero_add, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply]
  calc differential (MvPolynomial.C c * MvPolynomial.X a * MvPolynomial.X b) w δ
        = w b * differential (MvPolynomial.C c * MvPolynomial.X a : Poly n) w δ +
          MvPolynomial.aeval w (MvPolynomial.C c * MvPolynomial.X a) * δ b :=
        differential_mul_X _ _ _ _
      _ = w b * (c * δ a) + (c * w a) * δ b := by
        rw [hCa]
        simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          Algebra.algebraMap_self, RingHom.id_apply]
      _ = c * (δ a * w b + w a * δ b) := by ring
theorem rulingGraphDifferential_coordinates {e : ℕ} (C : SkewCoordinates e)
    (z dz : Point (skewDim e)) (v dv : Point e) :
    rulingGraphDifferential C (joinPoints z v) (joinPoints dz dv) =
      joinPoints dv (pointOfCovector ((C.decode dz).val v + (C.decode z).val dv)) := by
  ext i
  simp only [rulingGraphDifferential, LinearMap.pi_apply]
  cases i using Fin.addCases with
  | left j =>
      simp only [rulingGraphPolynomials, Fin.addCases_left]
      rw [bflat_pdiff_X]
      simp only [joinPoints, Fin.addCases_right, Fin.addCases_left]
  | right j =>
      simp only [rulingGraphPolynomials, Fin.addCases_right, bflat_pdiff_finset_sum]
      have hexpand (p : Point (skewDim e)) (r : Point e) :
          ((C.decode p).val r) (Pi.single j 1) =
            ∑ k : Fin (skewDim e), ∑ l : Fin e,
              (((C.decode (Pi.single k 1)).val (Pi.single l 1)) (Pi.single j 1)) *
              (p k * r l) := by
        have hp : p = ∑ k : Fin (skewDim e), p k • (Pi.single k (1 : ℂ) : Point (skewDim e)) := by
          simpa using ((Pi.basisFun ℂ (Fin (skewDim e))).sum_repr p).symm
        have hr : r = ∑ l : Fin e, r l • (Pi.single l (1 : ℂ) : Point e) := by
          simpa using ((Pi.basisFun ℂ (Fin e)).sum_repr r).symm
        conv_lhs => rw [hp, hr]
        simp only [map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul,
          LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        apply Finset.sum_congr rfl
        intro l _
        ring
      have hcov : pointOfCovector ((C.decode dz).val v + (C.decode z).val dv) j =
          ((C.decode dz).val v) (Pi.single j 1) + ((C.decode z).val dv) (Pi.single j 1) := by
        simp [pointOfCovector, LinearMap.add_apply]
      have hrhs : joinPoints dv (pointOfCovector ((C.decode dz).val v + (C.decode z).val dv))
          (Fin.natAdd e j) =
          ((C.decode dz).val v) (Pi.single j 1) + ((C.decode z).val dv) (Pi.single j 1) := by
        simp only [joinPoints, Fin.addCases_right]
        exact hcov
      rw [hrhs, hexpand dz v, hexpand z dv]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      rw [bflat_pdiff_C_mul_X_mul_X]
      simp only [joinPoints, Fin.addCases_left, Fin.addCases_right]
      ring
theorem alternating_hyperplane_evaluation_rank {e : ℕ} (he : 3 ≤ e)
    (v : Point e) (hv : v ≠ 0) (W : Submodule ℂ (alternatingForms (U := Point e)))
    (hdim : Module.finrank ℂ W + 1 = skewDim e)
    (hker : LinearMap.ker (alternatingEvaluation v) ≤ W) :
    Module.finrank ℂ (W.map (alternatingEvaluation v)) + 1 = e - 1 := by
  have hrange : W.map (alternatingEvaluation v) =
      LinearMap.range ((alternatingEvaluation v).domRestrict W) :=
    (LinearMap.range_domRestrict W _).symm
  have hkerW : Module.finrank ℂ (LinearMap.ker ((alternatingEvaluation v).domRestrict W)) =
      Module.finrank ℂ (LinearMap.ker (alternatingEvaluation v)) := by
    rw [LinearMap.ker_domRestrict]
    exact (Submodule.comapSubtypeEquivOfLe hker).finrank_eq
  letI : AddCommGroup ↥W := Module.addCommMonoidToAddCommGroup ℂ
  haveI : FiniteDimensional ℂ ↥W := Module.Finite.of_injective W.subtype Subtype.val_injective
  have hrn := LinearMap.finrank_range_add_finrank_ker ((alternatingEvaluation v).domRestrict W)
  have h1 : Module.finrank ℂ (W.map (alternatingEvaluation v)) +
      Module.finrank ℂ (LinearMap.ker (alternatingEvaluation v)) = Module.finrank ℂ W := by
    rw [hrange, ← hkerW]
    exact hrn
  have h2 := alternatingEvaluation_kernel_finrank v hv
  rw [Module.finrank_fin_fun] at h2
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hchoose : (k + 1).choose 2 = k.choose 1 + k.choose 2 := Nat.choose_succ_succ k 1
  rw [Nat.choose_one_right] at hchoose
  rw [Nat.add_sub_cancel] at h2 ⊢
  unfold skewDim at hdim
  omega
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.TangentQuotientSupport
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
open scoped BigOperators
def directionQuotientSection {e : ℕ} (v : Point e) :
    (Point e ⧸ Submodule.span ℂ {v}) →ₗ[ℂ] Point e :=
  (Submodule.span ℂ {v}).mkQ.exists_rightInverse_of_surjective
    (Submodule.range_mkQ _ ) |>.choose
theorem directionQuotientSection_rightInverse {e : ℕ} (v : Point e) :
    (Submodule.span ℂ {v}).mkQ.comp (directionQuotientSection v) = LinearMap.id :=
  ((Submodule.span ℂ {v}).mkQ.exists_rightInverse_of_surjective
    (Submodule.range_mkQ _)).choose_spec
theorem directionQuotientSection_covector {e : ℕ} (v : Point e)
    (f : Module.Dual ℂ (Point e)) (hf : f v = 0) (w : Point e) :
    f (directionQuotientSection v ((Submodule.span ℂ {v}).mkQ w)) = f w := by
  let S := Submodule.span ℂ {v}
  have hq : S.mkQ (directionQuotientSection v (S.mkQ w) - w) = 0 := by
    rw [map_sub]
    have h := congrArg (fun L => L (S.mkQ w)) (directionQuotientSection_rightInverse v)
    apply sub_eq_zero.mpr
    simpa only [S, LinearMap.comp_apply, LinearMap.id_apply] using h
  have hm : directionQuotientSection v (S.mkQ w) - w ∈ S := by
    have hk : directionQuotientSection v (S.mkQ w) - w ∈ LinearMap.ker S.mkQ :=
      LinearMap.mem_ker.mpr hq
    simpa only [Submodule.ker_mkQ] using hk
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hm
  have hz : f (directionQuotientSection v (S.mkQ w) - w) = 0 := by
    rw [← ht, map_smul, hf, smul_zero]
  exact sub_eq_zero.mp (by simpa only [map_sub] using hz)
def firstBlockLinear (e : ℕ) : Point (e + e) →ₗ[ℂ] Point e :=
  LinearMap.pi (fun k => LinearMap.proj (Fin.castAdd e k))
def tangentCoordinateLinear {e : ℕ} (C : SkewCoordinates e)
    (p : ProjectivePoint (e + e)) (z0 : Point (skewDim e)) :
    Point (e + e) →ₗ[ℂ]
      ((Point e ⧸ Submodule.span ℂ {firstPoint p.rep}) ×
        Module.Dual ℂ (Point e ⧸ Submodule.span ℂ {firstPoint p.rep})) :=
  ((Submodule.span ℂ {firstPoint p.rep}).mkQ.comp (firstBlockLinear e)).prod
    ((directionQuotientSection (firstPoint p.rep)).dualMap.comp
      ((pointCovectorLinear e).comp (secondBlockLinear e) -
        LinearMap.comp (C.decode z0).val (firstBlockLinear e)))
theorem tangentCoordinateLinear_first {e : ℕ} (C : SkewCoordinates e)
    (p : ProjectivePoint (e + e)) (z0 : Point (skewDim e)) (u : Point (e + e)) :
    (tangentCoordinateLinear C p z0 u).1 =
      (Submodule.span ℂ {firstPoint p.rep}).mkQ (firstPoint u) := rfl
theorem tangentCoordinateLinear_second {e : ℕ} (C : SkewCoordinates e)
    (p : ProjectivePoint (e + e)) (z0 : Point (skewDim e)) (u : Point (e + e))
    (hann : (covectorOfPoint (secondPoint u) - (C.decode z0).val (firstPoint u))
      (firstPoint p.rep) = 0) (w : Point e) :
    (tangentCoordinateLinear C p z0 u).2
      ((Submodule.span ℂ {firstPoint p.rep}).mkQ w) =
      covectorOfPoint (secondPoint u) w - (C.decode z0).val (firstPoint u) w := by
  change (covectorOfPoint (secondPoint u) - (C.decode z0).val (firstPoint u))
      (directionQuotientSection (firstPoint p.rep)
        ((Submodule.span ℂ {firstPoint p.rep}).mkQ w)) = _
  exact directionQuotientSection_covector (firstPoint p.rep)
    (covectorOfPoint (secondPoint u) - (C.decode z0).val (firstPoint u)) hann w
theorem differential_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → Poly n) (x u : Point n) :
    differential (∑ i ∈ s, f i) x u = ∑ i ∈ s, differential (f i) x u := by
  classical
  simp only [differential, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  simp_rw [map_sum, Finset.sum_mul]
  exact Finset.sum_comm
theorem differential_parameterQuadricPolynomial {e : ℕ} (x u : Point (e + e)) :
    differential (parameterQuadricPolynomial e) x u =
      covectorOfPoint (secondPoint u) (firstPoint x) +
        covectorOfPoint (secondPoint x) (firstPoint u) := by
  classical
  rw [parameterQuadricPolynomial, differential_finset_sum]
  simp only [differential_mul_X]
  have hX (i : Fin (e + e)) : differential (MvPolynomial.X i : Poly (e + e)) x u = u i := by
    simp [differential, Pi.single_apply]
  simp only [hX, MvPolynomial.aeval_X]
  simp only [covectorOfPoint, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, firstPoint, secondPoint]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  ring
theorem parameter_quadric_tangent_annihilates {e : ℕ} (C : SkewCoordinates e)
    (Y : ProjectiveVariety (e + e)) (hQ : Y.points ⊆ parameterQuadric e)
    (p : ProjectivePoint (e + e)) (hpY : p ∈ Y.points)
    (z0 : Point (skewDim e)) (hz0 : z0 ∈ evaluationFlat C p)
    (u : Point (e + e)) (hu : u ∈ Y.affineCone.tangentSpace p.rep) :
    (covectorOfPoint (secondPoint u) - (C.decode z0).val (firstPoint u))
      (firstPoint p.rep) = 0 := by
  have hf : parameterQuadricPolynomial e ∈ Y.ideal := by
    rw [← Y.vanishingIdeal_points]
    exact parameterQuadricPolynomial_mem_closure Y.points hQ
  have ht : differential (parameterQuadricPolynomial e) p.rep u = 0 :=
    LinearMap.mem_ker.mp (((Submodule.mem_iInf _).mp hu) ⟨_, hf⟩)
  rw [differential_parameterQuadricPolynomial] at ht
  have hskew : (C.decode z0).val (firstPoint u) (firstPoint p.rep) =
      - (C.decode z0).val (firstPoint p.rep) (firstPoint u) :=
    ((C.decode z0).property.neg_eq _ _).symm
  rw [LinearMap.sub_apply, hskew, hz0]
  linear_combination ht
theorem skewPencil_singular_of_covector_image {e : ℕ} (v : Point e)
    (Θ : Submodule ℂ ((Point e ⧸ Submodule.span ℂ {v}) ×
      Module.Dual ℂ (Point e ⧸ Submodule.span ℂ {v})))
    (B : LinearMap.BilinForm ℂ (Point e ⧸ Submodule.span ℂ {v}))
    (A : Submodule ℂ (Module.Dual ℂ (Point e)))
    (hrank : Module.finrank ℂ A < Module.finrank ℂ (Point e ⧸ Submodule.span ℂ {v}))
    (himage : ∀ x : Θ, (skewPencil Θ B x).comp (Submodule.span ℂ {v}).mkQ ∈ A) :
    ¬ Function.Bijective (skewPencil Θ B) := by
  intro hbij
  let S := Submodule.span ℂ {v}
  let f := S.mkQ.dualMap
  have hf : Function.Injective f := by
    intro β γ h
    apply LinearMap.ext
    intro q
    obtain ⟨w, rfl⟩ := S.mkQ_surjective q
    exact congrArg (fun F : Module.Dual ℂ (Point e) => F w) h
  have hle : LinearMap.range f ≤ A := by
    rintro y ⟨β, rfl⟩
    obtain ⟨x, hx⟩ := hbij.2 β
    change β.comp S.mkQ ∈ A
    rw [← hx]
    exact himage x
  have hdim := Submodule.finrank_mono hle
  rw [LinearMap.finrank_range_of_inj hf, Subspace.dual_finrank_eq] at hdim
  exact (not_le_of_gt hrank) hdim
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.BFlatAux
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
open scoped BigOperators
theorem bflat_differential_apply_sum {n : ℕ} (f : Poly n) (x d : Point n) :
    differential f x d = ∑ i : Fin n, MvPolynomial.aeval x (MvPolynomial.pderiv i f) * d i := by
  simp [differential, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
theorem bflat_differential_X_apply {n : ℕ} (i : Fin n) (x d : Point n) :
    differential (MvPolynomial.X i : Poly n) x d = d i := by
  simp [bflat_differential_apply_sum, MvPolynomial.pderiv_X, Pi.single_apply]
theorem bflat_differential_C_apply {n : ℕ} (c : ℂ) (x d : Point n) :
    differential (MvPolynomial.C c : Poly n) x d = 0 := by
  simp [bflat_differential_apply_sum, MvPolynomial.pderiv_C]
theorem bflat_differential_sub_apply {n : ℕ} (f g : Poly n) (x d : Point n) :
    differential (f - g : Poly n) x d = differential f x d - differential g x d := by
  simp [bflat_differential_apply_sum, map_sub, sub_mul, Finset.sum_sub_distrib]
theorem bflat_differential_X_sub_C_apply {n : ℕ} (a : Fin n) (c : ℂ) (x d : Point n) :
    differential (MvPolynomial.X a - MvPolynomial.C c : Poly n) x d = d a := by
  rw [bflat_differential_sub_apply, bflat_differential_X_apply, bflat_differential_C_apply,
    sub_zero]
theorem bflat_differential_C {n : ℕ} (c : ℂ) (x : Point n) :
    differential (MvPolynomial.C c : Poly n) x = 0 := by
  apply LinearMap.ext
  intro d
  exact bflat_differential_C_apply c x d
end
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.MBRecAux
noncomputable section
namespace DistinctDistances.TrackB.MBRec
noncomputable section
open scoped BigOperators Classical
local instance ddLocal894x1926z0part1 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
theorem kernelDirectionNumerator_coefficients {e D : ℕ} (C : SkewCoordinates e)
    (w : Fin e → Fin e → Poly (skewDim e)) (hw : ∀ i j, (w i j).totalDegree ≤ D)
    (a b i j : Fin e) (m : Fin (skewDim e)) :
    AmbientCoefficientBound D (kernelDirectionNumerator C w a b i j m) := by
  have hc (u v : Fin e) : AmbientCoefficientBound (n := skewDim e) 0
      (Polynomial.C (MvPolynomial.C ((C.decode.symm (coordinateSkewPair e u v)) m))) :=
    AmbientCoefficientBound.C (by simp)
  have h0 := (AmbientCoefficientBound.C (hw a b)).mul (hc i j)
  have h1 := (directionNumerator_coefficients w hw a b j).mul (hc i a)
  have h2 := (directionNumerator_coefficients w hw a b i).mul (hc a j)
  simpa only [kernelDirectionNumerator, Nat.add_zero, max_self] using (h0.sub h1).sub h2
theorem directionDerivativeNumerator_degree {n e : ℕ} (w : Fin e → Fin e → Poly n)
    (a b l : Fin e) (m : Fin n) :
    (directionDerivativeNumerator w a b l m).natDegree ≤ 1 := affineParameter_natDegree_le _ _
theorem directionDerivativeNumerator_coefficients {n e D : ℕ} (w : Fin e → Fin e → Poly n)
    (hw : ∀ i j, (w i j).totalDegree ≤ D) (a b l : Fin e) (m : Fin n) :
    AmbientCoefficientBound (2 * D) (directionDerivativeNumerator w a b l m) := by
  have hd (i j : Fin e) : (MvPolynomial.pderiv m (w i j)).totalDegree ≤ D :=
    (OAI.QuarticPowerFree.pderiv_degree_le_sub_one _ _ (hw i j) m).trans (Nat.sub_le _ _)
  have h (f g : Poly n) (hf : f.totalDegree ≤ D) (hg : g.totalDegree ≤ D) :
      (MvPolynomial.pderiv m f * g - f * MvPolynomial.pderiv m g).totalDegree ≤ 2 * D := by
    apply (MvPolynomial.totalDegree_sub _ _).trans
    apply max_le
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      have := OAI.QuarticPowerFree.pderiv_degree_le_sub_one f D hf m
      omega
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      have := OAI.QuarticPowerFree.pderiv_degree_le_sub_one g D hg m
      omega
  simpa only [directionDerivativeNumerator, max_self] using
    (AmbientCoefficientBound.C (h _ _ (hw l b) (hw a b))).add
      ((AmbientCoefficientBound.C (h _ _ (hw a l) (hw a b))).mul_X)
theorem firstHorizontalTest_degree {e : ℕ} (C : SkewCoordinates e)
    (w : Fin e → Fin e → Poly (skewDim e)) (a b i j l : Fin e) :
    (firstHorizontalTest C w a b i j l).natDegree ≤ 2 := by
  unfold firstHorizontalTest
  apply Polynomial.natDegree_sum_le_of_forall_le _
  intro m hm
  exact Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add (kernelDirectionNumerator_degree C w a b i j m)
      (directionDerivativeNumerator_degree w a b l m))
theorem firstHorizontalTest_coefficients {e D : ℕ} (C : SkewCoordinates e)
    (w : Fin e → Fin e → Poly (skewDim e)) (hw : ∀ i j, (w i j).totalDegree ≤ D)
    (a b i j l : Fin e) : AmbientCoefficientBound (3 * D) (firstHorizontalTest C w a b i j l) := by
  unfold firstHorizontalTest
  apply AmbientCoefficientBound.sum
  intro m hm
  simpa only [show D + 2 * D = 3 * D by omega] using
    (kernelDirectionNumerator_coefficients C w hw a b i j m).mul
      (directionDerivativeNumerator_coefficients w hw a b l m)
theorem eval_directionNumerator {n e : ℕ} (w : Fin e → Fin e → Poly n)
    (a b i : Fin e) (x : Point n) (t : ℂ) :
    (directionNumerator w a b i).eval₂ (MvPolynomial.aeval x).toRingHom t =
      MvPolynomial.aeval x (w i b) + t * MvPolynomial.aeval x (w a i) := by
  simp only [directionNumerator, Polynomial.eval₂_add, Polynomial.eval₂_C,
    Polynomial.eval₂_mul, Polynomial.eval₂_X]
  exact congrArg₂ (· + ·) rfl (mul_comm _ _)
theorem eval_kernelDirectionNumerator {e : ℕ} (C : SkewCoordinates e)
    (w : Fin e → Fin e → Poly (skewDim e)) (a b i j : Fin e)
    (x : Point (skewDim e)) (v : Point e)
    (hv : ∀ l, MvPolynomial.aeval x (w l b) + v b * MvPolynomial.aeval x (w a l) =
      MvPolynomial.aeval x (w a b) * v l) (m : Fin (skewDim e)) :
    (kernelDirectionNumerator C w a b i j m).eval₂ (MvPolynomial.aeval x).toRingHom (v b) =
      MvPolynomial.aeval x (w a b) * (C.decode.symm (normalizedKernelPair a v i j)) m := by
  simp only [kernelDirectionNumerator, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, eval_directionNumerator, hv]
  change MvPolynomial.aeval x (w a b) *
      MvPolynomial.aeval x (MvPolynomial.C ((C.decode.symm (coordinateSkewPair e i j)) m)) -
    MvPolynomial.aeval x (w a b) * v j *
      MvPolynomial.aeval x (MvPolynomial.C ((C.decode.symm (coordinateSkewPair e i a)) m)) -
    MvPolynomial.aeval x (w a b) * v i *
      MvPolynomial.aeval x (MvPolynomial.C ((C.decode.symm (coordinateSkewPair e a j)) m)) = _
  simp only [MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
  let α := (LinearMap.proj m : Point (skewDim e) →ₗ[ℂ] ℂ).comp C.decode.symm.toLinearMap
  change _ = MvPolynomial.aeval x (w a b) * α (normalizedKernelPair a v i j)
  rw [normalizedKernelPair_expansion, normal_map_sub, normal_map_sub, α.map_smul, α.map_smul]
  dsimp [α]
  ring
theorem eval_directionDerivativeNumerator {n e : ℕ} (w : Fin e → Fin e → Poly n)
    (a b l : Fin e) (m : Fin n) (x : Point n) (t : ℂ) :
    (directionDerivativeNumerator w a b l m).eval₂ (MvPolynomial.aeval x).toRingHom t =
      (MvPolynomial.aeval x (MvPolynomial.pderiv m (w l b)) * MvPolynomial.aeval x (w a b) -
        MvPolynomial.aeval x (w l b) * MvPolynomial.aeval x (MvPolynomial.pderiv m (w a b))) +
      t * (MvPolynomial.aeval x (MvPolynomial.pderiv m (w a l)) * MvPolynomial.aeval x (w a b) -
        MvPolynomial.aeval x (w a l) * MvPolynomial.aeval x (MvPolynomial.pderiv m (w a b))) := by
  simp only [directionDerivativeNumerator, Polynomial.eval₂_add, Polynomial.eval₂_C,
    Polynomial.eval₂_mul, Polynomial.eval₂_X]
  change MvPolynomial.aeval x (_ - _) + MvPolynomial.aeval x (_ - _) * t = _
  simp only [map_sub, map_mul]
  ring
theorem eval_firstHorizontalTest {e : ℕ} (C : SkewCoordinates e)
    (w : Fin e → Fin e → Poly (skewDim e)) (a b i j l : Fin e)
    (x : Point (skewDim e)) (v : Point e)
    (hv : ∀ q, MvPolynomial.aeval x (w q b) + v b * MvPolynomial.aeval x (w a q) =
      MvPolynomial.aeval x (w a b) * v q) :
    (firstHorizontalTest C w a b i j l).eval₂ (MvPolynomial.aeval x).toRingHom (v b) =
      (MvPolynomial.aeval x (w a b)) ^ 2 *
        differential (w l b + MvPolynomial.C (v b) * w a l -
          MvPolynomial.C (v l) * w a b) x (C.decode.symm (normalizedKernelPair a v i j)) := by
  let d := C.decode.symm (normalizedKernelPair a v i j)
  unfold firstHorizontalTest
  rw [Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_mul, eval_kernelDirectionNumerator C w a b i j x v hv]
  rw [differential_apply_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [eval_directionDerivativeNumerator]
  simp only [map_sub, map_add, Derivation.leibniz, MvPolynomial.pderiv_C,
    zero_smul, zero_add, smul_eq_mul, map_zero, map_mul, MvPolynomial.aeval_C,
    Algebra.algebraMap_self, RingHom.id_apply]
  have h := hv l
  dsimp [d]
  simp only [MvPolynomial.aeval_eq_eval] at h ⊢
  linear_combination -(MvPolynomial.eval x (MvPolynomial.pderiv m (w a b)) *
    (C.decode.symm (normalizedKernelPair a v i j)) m * MvPolynomial.eval x (w a b)) * h
theorem contained_flat_firstHorizontalTest {e : ℕ} (C : SkewCoordinates e)
    (p : ProjectivePoint (e + e)) (V : AffineVariety (skewDim e))
    (hflat : evaluationFlat C p ⊆ V.points) (f : Poly (skewDim e)) (hf : f ∈ V.ideal)
    (x : Point (skewDim e)) (hx : x ∈ evaluationFlat C p)
    (v : Point e) (a : Fin e) (hva : v a = 1) (s : ℂ)
    (hs : firstPoint p.rep = s • v) (b i j l : Fin e) :
    (firstHorizontalTest C (normalPolynomial C f) a b i j l).eval₂
      (MvPolynomial.aeval x).toRingHom (v b) = 0 := by
  let w := normalPolynomial C f
  have hrelation (y : Point (skewDim e)) (hy : y ∈ evaluationFlat C p) (q : Fin e) :
      MvPolynomial.aeval y (w q b) + v b * MvPolynomial.aeval y (w a q) =
        MvPolynomial.aeval y (w a b) * v q := by
    have hc := contained_flat_normal_constraints C p V hflat y hy f hf v a hva s hs q b
    change MvPolynomial.aeval y (w q b) =
      v q * MvPolynomial.aeval y (w a b) - v b * MvPolynomial.aeval y (w a q) at hc
    linear_combination hc
  rw [eval_firstHorizontalTest C w a b i j l x v (hrelation x hx)]
  let d := C.decode.symm (normalizedKernelPair a v i j)
  have hd : alternatingEvaluation (firstPoint p.rep) (C.decode d) = 0 := by
    rw [hs, LinearEquiv.apply_symm_apply]
    change (normalizedKernelPair a v i j).val (s • v) = 0
    rw [map_smul]
    have hz := normalizedDirectionPullback_eval_zero a v hva (coordinateSkewPair e i j)
    change (normalizedKernelPair a v i j).val v = 0 at hz
    rw [hz, smul_zero]
  have hline (t : ℂ) : x + t • d ∈ evaluationFlat C p := by
    change alternatingEvaluation (firstPoint p.rep) (C.decode (x + t • d)) =
      covectorOfPoint (secondPoint p.rep)
    rw [map_add, map_smul, map_add, map_smul, hd, smul_zero, add_zero]
    exact hx
  have hder : differential (w l b + MvPolynomial.C (v b) * w a l -
      MvPolynomial.C (v l) * w a b) x d = 0 := by
    apply polynomial_line_differential_zero
    intro t
    simp only [map_sub, map_add, map_mul, MvPolynomial.aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply]
    exact sub_eq_zero.mpr ((hrelation _ (hline t) l).trans (mul_comm _ _))
  rw [hder, mul_zero]
def residualParameterPolynomial {n e : ℕ} (w u : Fin e → Fin e → Poly n)
    (a b i j : Fin e) : Polynomial (Poly n) :=
  Polynomial.C (u i j * w a b - w i b * u a j + w j b * u a i) +
    Polynomial.C (w a j * u a i - w a i * u a j) * Polynomial.X
theorem residualParameterPolynomial_degree {n e : ℕ} (w u : Fin e → Fin e → Poly n)
    (a b i j : Fin e) : (residualParameterPolynomial w u a b i j).natDegree ≤ 1 :=
  affineParameter_natDegree_le _ _
theorem residualParameterPolynomial_coefficients {n e D : ℕ} (w u : Fin e → Fin e → Poly n)
    (hw : ∀ i j, (w i j).totalDegree ≤ D) (hu : ∀ i j, (u i j).totalDegree ≤ D)
    (a b i j : Fin e) : AmbientCoefficientBound (2 * D) (residualParameterPolynomial w u a b i j) := by
  have hm (f g : Poly n) (hf : f.totalDegree ≤ D) (hg : g.totalDegree ≤ D) :
      (f * g).totalDegree ≤ 2 * D :=
    (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have h0 : (u i j * w a b - w i b * u a j + w j b * u a i).totalDegree ≤ 2 * D := by
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · exact (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (hm _ _ (hu i j) (hw a b)) (hm _ _ (hw i b) (hu a j)))
    · exact hm _ _ (hw j b) (hu a i)
  have h1 : (w a j * u a i - w a i * u a j).totalDegree ≤ 2 * D :=
    (MvPolynomial.totalDegree_sub _ _).trans
      (max_le (hm _ _ (hw a j) (hu a i)) (hm _ _ (hw a i) (hu a j)))
  simpa only [residualParameterPolynomial, max_self] using
    (AmbientCoefficientBound.C h0).add ((AmbientCoefficientBound.C h1).mul_X)
theorem eval_residualParameterPolynomial {n e : ℕ} (w u : Fin e → Fin e → Poly n)
    (a b i j : Fin e) (x : Point n) (t : ℂ) :
    (residualParameterPolynomial w u a b i j).eval₂ (MvPolynomial.aeval x).toRingHom t =
      directionResidualConstant (fun k l => MvPolynomial.aeval x (w k l))
        (fun k l => MvPolynomial.aeval x (u k l)) a b i j +
      t * directionResidualLinear (fun k l => MvPolynomial.aeval x (w k l))
        (fun k l => MvPolynomial.aeval x (u k l)) a b i j := by
  simp only [residualParameterPolynomial, Polynomial.eval₂_add, Polynomial.eval₂_mul,
    Polynomial.eval₂_C, Polynomial.eval₂_X]
  change MvPolynomial.aeval x (_ + _) + MvPolynomial.aeval x (_ - _) * t = _
  simp only [map_add, map_sub, map_mul, directionResidualConstant, directionResidualLinear]
  ring
theorem contained_flat_residualParameterPolynomial {e : ℕ} (C : SkewCoordinates e)
    (p : ProjectivePoint (e + e)) (V : AffineVariety (skewDim e))
    (hflat : evaluationFlat C p ⊆ V.points) (f g : Poly (skewDim e))
    (hf : f ∈ V.ideal) (hg : g ∈ V.ideal) (x : Point (skewDim e))
    (hx : x ∈ evaluationFlat C p) (v : Point e) (a : Fin e) (hva : v a = 1)
    (s : ℂ) (hs : firstPoint p.rep = s • v) (b i j : Fin e)
    (hpivot : MvPolynomial.aeval x (normalPolynomial C f a b) ≠ 0) :
    (residualParameterPolynomial (normalPolynomial C f) (normalPolynomial C g) a b i j).eval₂
      (MvPolynomial.aeval x).toRingHom (v b) = 0 := by
  rw [eval_residualParameterPolynomial]
  have hw := contained_flat_normal_constraints C p V hflat x hx f hf v a hva s hs
  have hu := contained_flat_normal_constraints C p V hflat x hx g hg v a hva s hs
  have hv := directionGraph_of_constraints _ a b hpivot v hw
  rw [hv] at hu
  have hres := (directionGraph_constraints_iff _ _ a b hpivot (v b)).mp hu
  exact hres i j
def parameterPartialDerivative {n : ℕ} (m : Fin n) (Q : Polynomial (Poly n)) :
    Polynomial (Poly n) := Q.sum fun r f => Polynomial.monomial r (MvPolynomial.pderiv m f)
theorem parameterPartialDerivative_coeff {n : ℕ} (m : Fin n) (Q : Polynomial (Poly n)) (r : ℕ) :
    (parameterPartialDerivative m Q).coeff r = MvPolynomial.pderiv m (Q.coeff r) := by
  classical
  unfold parameterPartialDerivative Polynomial.sum
  rw [Polynomial.finsetSum_coeff]
  by_cases hr : r ∈ Q.support
  · simp [Polynomial.coeff_monomial_apply, Finsupp.single_apply, hr]
  · have hzero : Q.coeff r = 0 := by simpa only [Polynomial.mem_support_iff, not_not] using hr
    simp [Polynomial.coeff_monomial_apply, Finsupp.single_apply, hr, hzero]
theorem parameterPartialDerivative_degree {n : ℕ} (m : Fin n) (Q : Polynomial (Poly n)) :
    (parameterPartialDerivative m Q).natDegree ≤ Q.natDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro r hr
  rw [parameterPartialDerivative_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt hr, map_zero]
theorem parameterPartialDerivative_coefficients {n D : ℕ} (m : Fin n)
    (Q : Polynomial (Poly n)) (hQ : AmbientCoefficientBound D Q) :
    AmbientCoefficientBound D (parameterPartialDerivative m Q) := by
  intro r
  rw [parameterPartialDerivative_coeff]
  exact (OAI.QuarticPowerFree.pderiv_degree_le_sub_one _ _ (hQ r) m).trans (Nat.sub_le _ _)
theorem parameterPartialDerivative_add {n : ℕ} (m : Fin n) (Q R : Polynomial (Poly n)) :
    parameterPartialDerivative m (Q + R) = parameterPartialDerivative m Q + parameterPartialDerivative m R := by
  ext r
  simp only [parameterPartialDerivative_coeff, Polynomial.coeff_add, map_add]
theorem parameterPartialDerivative_monomial {n : ℕ} (m : Fin n) (r : ℕ) (f : Poly n) :
    parameterPartialDerivative m (Polynomial.monomial r f) = Polynomial.monomial r (MvPolynomial.pderiv m f) := by
  ext s
  rw [parameterPartialDerivative_coeff]
  by_cases h : r = s <;> simp [Polynomial.coeff_monomial_apply, Finsupp.single_apply, h]
theorem parameterPartialDerivative_eval {n : ℕ} (m : Fin n) (Q : Polynomial (Poly n)) (t : ℂ) :
    (parameterPartialDerivative m Q).eval (MvPolynomial.C t) =
      MvPolynomial.pderiv m (Q.eval (MvPolynomial.C t)) := by
  induction Q using Polynomial.induction_on' with
  | add Q R hQ hR =>
      rw [parameterPartialDerivative_add, Polynomial.eval_add, Polynomial.eval_add, map_add, hQ, hR]
  | monomial r f =>
      rw [parameterPartialDerivative_monomial, Polynomial.eval_monomial, Polynomial.eval_monomial]
      simp only [Derivation.leibniz, MvPolynomial.pderiv_C, Derivation.leibniz_pow,
        smul_eq_mul, mul_zero, zero_add, zero_mul, add_zero]
      ring
theorem eval_parameterPolynomial {n : ℕ} (Q : Polynomial (Poly n)) (x : Point n) (t : ℂ) :
    MvPolynomial.aeval x (Q.eval (MvPolynomial.C t)) = Q.eval₂ (MvPolynomial.aeval x).toRingHom t := by
  induction Q using Polynomial.induction_on' with
  | add Q R hQ hR => simp only [Polynomial.eval_add, map_add, Polynomial.eval₂_add, hQ, hR]
  | monomial r f =>
      simp only [Polynomial.eval_monomial, Polynomial.eval₂_monomial, map_mul, map_pow,
        MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
      rfl
def secondHorizontalTest {e : ℕ} (C : SkewCoordinates e)
    (w : Fin e → Fin e → Poly (skewDim e)) (a b i j : Fin e)
    (Q : Polynomial (Poly (skewDim e))) : Polynomial (Poly (skewDim e)) :=
  ∑ m : Fin (skewDim e), kernelDirectionNumerator C w a b i j m * parameterPartialDerivative m Q
theorem secondHorizontalTest_degree {e : ℕ} (C : SkewCoordinates e)
    (w : Fin e → Fin e → Poly (skewDim e)) (a b i j : Fin e)
    (Q : Polynomial (Poly (skewDim e))) :
    (secondHorizontalTest C w a b i j Q).natDegree ≤ Q.natDegree + 1 := by
  unfold secondHorizontalTest
  apply Polynomial.natDegree_sum_le_of_forall_le _
  intro m hm
  exact Polynomial.natDegree_mul_le.trans
    ((Nat.add_le_add (kernelDirectionNumerator_degree C w a b i j m)
      (parameterPartialDerivative_degree m Q)).trans (by omega))
theorem secondHorizontalTest_coefficients {e D E : ℕ} (C : SkewCoordinates e)
    (w : Fin e → Fin e → Poly (skewDim e)) (hw : ∀ i j, (w i j).totalDegree ≤ D)
    (a b i j : Fin e) (Q : Polynomial (Poly (skewDim e))) (hQ : AmbientCoefficientBound E Q) :
    AmbientCoefficientBound (D + E) (secondHorizontalTest C w a b i j Q) := by
  unfold secondHorizontalTest
  apply AmbientCoefficientBound.sum
  intro m hm
  exact (kernelDirectionNumerator_coefficients C w hw a b i j m).mul
    (parameterPartialDerivative_coefficients m Q hQ)
theorem eval_secondHorizontalTest {e : ℕ} (C : SkewCoordinates e)
    (w : Fin e → Fin e → Poly (skewDim e)) (a b i j : Fin e)
    (Q : Polynomial (Poly (skewDim e))) (x : Point (skewDim e)) (v : Point e)
    (hv : ∀ q, MvPolynomial.aeval x (w q b) + v b * MvPolynomial.aeval x (w a q) =
      MvPolynomial.aeval x (w a b) * v q) :
    (secondHorizontalTest C w a b i j Q).eval₂ (MvPolynomial.aeval x).toRingHom (v b) =
      MvPolynomial.aeval x (w a b) * differential (Q.eval (MvPolynomial.C (v b))) x
        (C.decode.symm (normalizedKernelPair a v i j)) := by
  unfold secondHorizontalTest
  rw [Polynomial.eval₂_finsetSum, differential_apply_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [Polynomial.eval₂_mul, eval_kernelDirectionNumerator C w a b i j x v hv,
    ← eval_parameterPolynomial, parameterPartialDerivative_eval]
  ring
theorem contained_flat_secondHorizontalTest {e : ℕ} (C : SkewCoordinates e)
    (p : ProjectivePoint (e + e)) (V : AffineVariety (skewDim e))
    (hflat : evaluationFlat C p ⊆ V.points) (f : Poly (skewDim e)) (hf : f ∈ V.ideal)
    (x : Point (skewDim e)) (hx : x ∈ evaluationFlat C p)
    (v : Point e) (a : Fin e) (hva : v a = 1) (s : ℂ)
    (hs : firstPoint p.rep = s • v) (b i j : Fin e) (Q : Polynomial (Poly (skewDim e)))
    (hQ : ∀ y ∈ evaluationFlat C p, Q.eval₂ (MvPolynomial.aeval y).toRingHom (v b) = 0) :
    (secondHorizontalTest C (normalPolynomial C f) a b i j Q).eval₂
      (MvPolynomial.aeval x).toRingHom (v b) = 0 := by
  have hrelation (q : Fin e) :
      MvPolynomial.aeval x (normalPolynomial C f q b) + v b * MvPolynomial.aeval x (normalPolynomial C f a q) =
        MvPolynomial.aeval x (normalPolynomial C f a b) * v q := by
    have hc := contained_flat_normal_constraints C p V hflat x hx f hf v a hva s hs q b
    linear_combination hc
  rw [eval_secondHorizontalTest C _ a b i j Q x v hrelation]
  let d := C.decode.symm (normalizedKernelPair a v i j)
  have hd : alternatingEvaluation (firstPoint p.rep) (C.decode d) = 0 := by
    rw [hs, LinearEquiv.apply_symm_apply]
    change (normalizedKernelPair a v i j).val (s • v) = 0
    rw [map_smul]
    have hz := normalizedDirectionPullback_eval_zero a v hva (coordinateSkewPair e i j)
    change (normalizedKernelPair a v i j).val v = 0 at hz
    rw [hz, smul_zero]
  have hder : differential (Q.eval (MvPolynomial.C (v b))) x d = 0 := by
    apply polynomial_line_differential_zero
    intro t
    rw [eval_parameterPolynomial]
    apply hQ
    change alternatingEvaluation (firstPoint p.rep) (C.decode (x + t • d)) =
      covectorOfPoint (secondPoint p.rep)
    rw [map_add, map_smul, map_add, map_smul, hd, smul_zero, add_zero]
    exact hx
  rw [hder, mul_zero]
namespace CoefficientBound
variable {n : ℕ} {V : AffineVariety n} [V.ideal.IsPrime]
theorem normalization {D : ℕ} {p : Polynomial (CarrierField V)} (hp : CoefficientBound V D p) :
    CoefficientBound V (2 * D) (normalize p) := by
  classical
  by_cases h0 : p = 0
  · subst p
    simpa using zero (V := V) (2 * D)
  rw [normalize_apply, Polynomial.coe_normUnit_of_ne_zero h0]
  have hlc : FractionBound V D p.leadingCoeff := hp p.natDegree
  simpa only [two_mul] using hp.mul_C (hlc.inv (Polynomial.leadingCoeff_ne_zero.mpr h0))
theorem euclidean_bezout {D : ℕ} {p q : Polynomial (CarrierField V)}
    (hp : CoefficientBound V D p) (hq : CoefficientBound V D q)
    (d : ℕ) (hpd : p.natDegree ≤ d) (hqd : q.natDegree ≤ d) :
    ∃ u v : Polynomial (CarrierField V),
      EuclideanDomain.gcd p q = p * u + q * v ∧
      u.natDegree ≤ p.natDegree * d ∧ v.natDegree ≤ p.natDegree * d ∧
      CoefficientBound V (((2 * (d * (d + 1)) + 2) *
        (2 * 3 ^ (d + 1) + 3 * 4 ^ (d + 1) + 1)) ^ (p.natDegree + 1) * D) u ∧
      CoefficientBound V (((2 * (d * (d + 1)) + 2) *
        (2 * 3 ^ (d + 1) + 3 * 4 ^ (d + 1) + 1)) ^ (p.natDegree + 1) * D) v := by
  classical
  let R := 2 * 3 ^ (d + 1)
  let S := 3 * 4 ^ (d + 1)
  let J := 2 * (d * (d + 1)) + 1
  let T := (J + 1) * (R + S + 1)
  have hR : 1 ≤ R := by dsimp [R]; have h := one_le_pow₀ (by norm_num : 1 ≤ (3 : ℕ)) (n := d + 1); omega
  have hT : 1 ≤ T := by
    exact (show (1 : ℕ) * 1 ≤ (J + 1) * (R + S + 1) from
      Nat.mul_le_mul (by omega) (by omega))
  have hone (E : ℕ) : CoefficientBound V E (1 : Polynomial (CarrierField V)) := by
    simpa using C (FractionBound.natCast (V := V) 1 E)
  change ∃ u v, _ ∧ _ ∧ _ ∧ CoefficientBound V (T ^ (p.natDegree + 1) * D) u ∧
    CoefficientBound V (T ^ (p.natDegree + 1) * D) v
  generalize hm : p.natDegree = m
  induction m using Nat.strong_induction_on generalizing p q D with
  | ind m ih =>
    by_cases hp0 : p = 0
    · refine ⟨0, 1, ?_, by simp, by simp, zero _, hone _⟩
      simp [hp0]
    by_cases hr0 : q % p = 0
    · refine ⟨1, 0, ?_, by simp, by simp, hone _, zero _⟩
      rw [EuclideanDomain.gcd_val, hr0, EuclideanDomain.gcd_zero_left]
      ring
    have hrbound : CoefficientBound V (R * D) (q % p) := hq.remainder hp d hqd
    have hpbound : CoefficientBound V (R * D) p := hp.mono (by nlinarith)
    have hdegree : (q % p).degree < p.degree := Polynomial.degree_mod_lt q hp0
    have hnat : (q % p).natDegree < p.natDegree := by
      rw [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hp0] at hdegree
      exact_mod_cast hdegree
    obtain ⟨u, v, heq, hudeg, hvdeg, hubound, hvbound⟩ :=
      ih (q % p).natDegree (by omega) hrbound hpbound (by omega) hpd rfl
    have hquotdeg : (q / p).natDegree ≤ d :=
      (Polynomial.natDegree_le_natDegree (Polynomial.degree_div_le q p)).trans hqd
    have hquotbound : CoefficientBound V (S * D) (q / p) := hq.quotient hp d hqd
    let E := T ^ m * (R * D)
    let F := T ^ m * (S * D)
    have hub : CoefficientBound V E u := hubound.mono
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hT (by omega)))
    have hvb : CoefficientBound V E v := hvbound.mono
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hT (by omega)))
    have hqb : CoefficientBound V F (q / p) := hquotbound.mono (by
      dsimp [F]
      simpa only [one_mul] using Nat.mul_le_mul_right (S * D) (one_le_pow₀ hT (n := m)))
    have hucap : u.natDegree ≤ d * (d + 1) := hudeg.trans (by nlinarith)
    have hqcap : (q / p).natDegree ≤ d * (d + 1) := hquotdeg.trans (by nlinarith)
    have hprod : CoefficientBound V (J * (E + F)) (u * (q / p)) := hub.mul hqb _ hucap hqcap
    have hnew : CoefficientBound V (T ^ (m + 1) * D) (v - u * (q / p)) := by
      apply (hvb.sub hprod).mono
      have hscalar : R + J * (R + S) ≤ T := by dsimp [T]; nlinarith
      calc
        E + J * (E + F) = T ^ m * (R + J * (R + S)) * D := by dsimp [E, F]; ring
        _ ≤ T ^ m * T * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left _ hscalar)
        _ = T ^ (m + 1) * D := by rw [pow_succ]
    have hud : u.natDegree ≤ m * d := hudeg.trans (Nat.mul_le_mul_right d (by omega))
    have hvd : (v - u * (q / p)).natDegree ≤ m * d := by
      apply (Polynomial.natDegree_sub_le _ _).trans
      apply max_le
      · exact hvdeg.trans (Nat.mul_le_mul_right d (by omega))
      · apply Polynomial.natDegree_mul_le.trans
        have ha := Nat.add_le_add hudeg hquotdeg
        have hb := Nat.mul_le_mul_right d (show (q % p).natDegree + 1 ≤ m by omega)
        nlinarith
    refine ⟨v - u * (q / p), u, ?_, hvd, hud, hnew, ?_⟩
    · rw [EuclideanDomain.gcd_val, heq, EuclideanDomain.mod_eq_sub_mul_div]
      ring
    · apply hub.mono
      have hRT : R ≤ T := by dsimp [T]; nlinarith
      calc
        E = T ^ m * R * D := by dsimp [E]; ring
        _ ≤ T ^ m * T * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_left _ hRT)
        _ = T ^ (m + 1) * D := by rw [pow_succ]
end CoefficientBound
theorem AmbientCoefficientBound.monomial {n D : ℕ} (r : ℕ) (f : Poly n) (hf : f.totalDegree ≤ D) :
    AmbientCoefficientBound D (Polynomial.monomial r f) := by
  intro s
  by_cases hrs : r = s <;> simp [Polynomial.coeff_monomial_apply, Finsupp.single_apply, hrs, hf]
theorem clear_parameter_coefficients {n D : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (p : Polynomial (CarrierField V)) (hp : CoefficientBound V D p)
    (d : ℕ) (hpd : p.natDegree ≤ d) :
    ∃ (H : Poly n) (Q : Polynomial (Poly n)), H ∉ V.ideal ∧
      H.totalDegree ≤ (d + 1) * D ∧ Q.natDegree ≤ d ∧
      AmbientCoefficientBound ((d + 1) * D) Q ∧
      Q.map (coordinateMap V) = Polynomial.C (coordinateMap V H) * p := by
  classical
  choose F hF using fun i : Fin (d + 1) => hp i.val
  let H := ∏ i : Fin (d + 1), (F i).denominator
  let N (i : Fin (d + 1)) := (F i).numerator *
    ∏ j ∈ (Finset.univ : Finset (Fin (d + 1))).erase i, (F j).denominator
  let Q := ∑ i : Fin (d + 1), Polynomial.monomial i.val (N i)
  have hprod (s : Finset (Fin (d + 1))) :
      (∏ i ∈ s, (F i).denominator).totalDegree ≤ s.card * D := by
    apply (MvPolynomial.totalDegree_finsetProd _ _).trans
    exact (Finset.sum_le_sum (fun i hi => (F i).denominator_degree)).trans_eq (by simp)
  have hN (i : Fin (d + 1)) : (N i).totalDegree ≤ (d + 1) * D := by
    apply (MvPolynomial.totalDegree_mul _ _).trans
    have ht := hprod ((Finset.univ : Finset (Fin (d + 1))).erase i)
    simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel] at ht
    have hn := (F i).numerator_degree
    nlinarith
  have hH : H ∉ V.ideal := by
    intro hmem
    have hz := (coordinateMap_eq_zero_iff V H).mpr hmem
    have hn : coordinateMap V H ≠ 0 := by
      dsimp [H]
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun i hi => (F i).value_denominator_ne_zero)
    exact hn hz
  refine ⟨H, Q, hH, ?_, ?_, ?_, ?_⟩
  · simpa only [Finset.card_univ, Fintype.card_fin] using hprod Finset.univ
  · apply Polynomial.natDegree_sum_le_of_forall_le _
    intro i hi
    exact (Polynomial.natDegree_monomial_le _).trans (by omega)
  · apply AmbientCoefficientBound.sum
    intro i hi
    exact AmbientCoefficientBound.monomial _ _ (hN i)
  · ext r
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    by_cases hr : r ≤ d
    · let i : Fin (d + 1) := ⟨r, by omega⟩
      have hcoeff : Q.coeff r = N i := by
        dsimp [Q]
        rw [Polynomial.finsetSum_coeff]
        rw [Finset.sum_eq_single i]
        · simp [Polynomial.coeff_monomial_apply, Finsupp.single_apply, i]
        · intro j hj hji
          have hval : j.val ≠ r := by intro h; apply hji; apply Fin.ext; exact h
          simp [Polynomial.coeff_monomial_apply, Finsupp.single_apply, hval]
        · intro hi
          exact (hi (Finset.mem_univ _)).elim
      rw [hcoeff, ← hF i]
      have hfactor : H = (F i).denominator *
          ∏ j ∈ (Finset.univ : Finset (Fin (d + 1))).erase i, (F j).denominator :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
      rw [hfactor]
      dsimp [N, PolynomialFraction.value]
      simp only [map_mul]
      field_simp [(F i).value_denominator_ne_zero]
    · have hpzero : p.coeff r = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hpzero, mul_zero]
      have hQzero : Q.coeff r = 0 := by
        dsimp [Q]
        rw [Polynomial.finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro i hi
        have hval : i.val ≠ r := by omega
        simp [Polynomial.coeff_monomial_apply, Finsupp.single_apply, hval]
      rw [hQzero, map_zero]
theorem parameterPolynomial_specialization {n : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (Q R : Polynomial (Poly n)) (hQR : Q.map (coordinateMap V) = R.map (coordinateMap V))
    (x : Point n) (hx : x ∈ V.points) (t : ℂ) :
    Q.eval₂ (MvPolynomial.aeval x).toRingHom t = R.eval₂ (MvPolynomial.aeval x).toRingHom t := by
  have hcoeff (r : ℕ) : MvPolynomial.aeval x (Q.coeff r) = MvPolynomial.aeval x (R.coeff r) := by
    have h := congrArg (fun p : Polynomial (CarrierField V) => p.coeff r) hQR
    simp only [Polynomial.coeff_map] at h
    have hmem : Q.coeff r - R.coeff r ∈ V.ideal := by
      apply (coordinateMap_eq_zero_iff V _).mp
      rw [map_sub, h, sub_self]
    exact sub_eq_zero.mp (by simpa only [map_sub] using hx _ hmem)
  have hmap : Q.map (MvPolynomial.aeval x).toRingHom = R.map (MvPolynomial.aeval x).toRingHom := by
    ext r
    simp only [Polynomial.coeff_map]
    change MvPolynomial.aeval x (Q.coeff r) = MvPolynomial.aeval x (R.coeff r)
    exact hcoeff r
  rw [← Polynomial.eval_map, ← Polynomial.eval_map, hmap]
instance carrierFieldCharZero {n : ℕ} (V : AffineVariety n) [V.ideal.IsPrime] : CharZero (CarrierField V) :=
  (RingHom.charZero_iff (ϕ := (coordinateMap V).comp (MvPolynomial.C : ℂ →+* Poly n))
    (RingHom.injective _)).mp inferInstance
theorem monic_quadratic_expansion {K : Type*} [Field K] (p : Polynomial K)
    (hp : p.Monic) (hdeg : p.natDegree = 2) :
    p = Polynomial.X ^ 2 + Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
  ext r
  have hlead : p.coeff 2 = 1 := by simpa only [hdeg] using hp.coeff_natDegree
  by_cases h0 : r = 0
  · subst r; simp
  by_cases h1 : r = 1
  · subst r; simp
  by_cases h2 : r = 2
  · subst r; simp [hlead]
  have hr : p.natDegree < r := by omega
  simp [Polynomial.coeff_eq_zero_of_natDegree_lt hr, Polynomial.coeff_X_pow, Polynomial.coeff_X,
    Polynomial.coeff_C, h0, h1, h2, Ne.symm h0, Ne.symm h1, Ne.symm h2]
theorem monic_quadratic_separable {K : Type*} [Field K] [CharZero K]
    (p : Polynomial K) (hp : p.Monic) (hdeg : p.natDegree = 2)
    (hdelta : 4 * p.coeff 0 - (p.coeff 1) ^ 2 ≠ 0) : p.Separable := by
  let b := p.coeff 1
  let c := p.coeff 0
  let δ := 4 * c - b ^ 2
  have hδ : δ ≠ 0 := hdelta
  have hraw : Polynomial.C (4 : K) * p -
      (Polynomial.C (2 : K) * Polynomial.X + Polynomial.C b) * p.derivative = Polynomial.C δ := by
    rw [monic_quadratic_expansion p hp hdeg]
    change Polynomial.C (4 : K) * (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c) -
      (Polynomial.C (2 : K) * Polynomial.X + Polynomial.C b) *
        (Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).derivative = _
    simp only [Polynomial.derivative_add, Polynomial.derivative_pow, Polynomial.derivative_X,
      Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, mul_zero, zero_add,
      (add_zero), mul_one, pow_one, Nat.cast_ofNat]
    simp only [δ, map_sub, map_mul, map_pow, map_ofNat]
    ring
  rw [Polynomial.separable_def']
  refine ⟨Polynomial.C δ⁻¹ * Polynomial.C 4,
    -(Polynomial.C δ⁻¹ * (Polynomial.C 2 * Polynomial.X + Polynomial.C b)), ?_⟩
  calc
    _ = Polynomial.C δ⁻¹ * (Polynomial.C 4 * p -
        (Polynomial.C 2 * Polynomial.X + Polynomial.C b) * p.derivative) := by ring
    _ = Polynomial.C δ⁻¹ * Polynomial.C δ := by rw [hraw]
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hδ, map_one]
theorem monic_quadratic_double_root {K : Type*} [Field K] [CharZero K]
    (p : Polynomial K) (hp : p.Monic) (hdeg : p.natDegree = 2)
    (hdelta : 4 * p.coeff 0 - (p.coeff 1) ^ 2 = 0) :
    p = (Polynomial.X + Polynomial.C (p.coeff 1 / 2)) ^ 2 := by
  have hc : p.coeff 0 = (p.coeff 1 / 2) ^ 2 := by
    field_simp
    linear_combination hdelta
  have hb : Polynomial.C (p.coeff 1) =
      2 * Polynomial.C (p.coeff 1 / 2) := by
    have h : (p.coeff 1 / 2) * (2 : K) = p.coeff 1 := by field_simp
    have h' := congrArg (fun x : K => Polynomial.C x) h
    simpa only [map_mul, map_ofNat, mul_comm] using h'.symm
  conv_lhs => rw [monic_quadratic_expansion p hp hdeg]
  rw [hc, map_pow, hb]
  ring
namespace CoefficientBound
variable {n : ℕ} {V : AffineVariety n} [V.ideal.IsPrime]
theorem X (D : ℕ) : CoefficientBound V D (Polynomial.X : Polynomial (CarrierField V)) := by
  intro r
  by_cases h : r = 1
  · subst r
    simpa using FractionBound.natCast (V := V) 1 D
  · simpa [Polynomial.coeff_X, h, Ne.symm h] using FractionBound.zero (V := V) D
theorem quadratic_squarefree {D : ℕ} (p : Polynomial (CarrierField V))
    (hp : p.Monic) (hdeg : p.natDegree ≤ 2) (hbound : CoefficientBound V D p) :
    ∃ G : Polynomial (CarrierField V), G.Monic ∧ G.Separable ∧ G.natDegree ≤ 2 ∧
      CoefficientBound V (3 * D) G ∧ G ∣ p ∧ p ∣ G ^ 2 := by
  classical
  by_cases h0 : p.natDegree = 0
  · have heq : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp h0
    subst p
    refine ⟨1, Polynomial.monic_one, Polynomial.separable_one, by simp, ?_, dvd_rfl, by simp⟩
    exact hbound.mono (by omega)
  by_cases h1 : p.natDegree = 1
  · refine ⟨p, hp, ?_, hdeg, hbound.mono (by omega), dvd_rfl, dvd_pow_self _ (by decide)⟩
    rw [hp.eq_X_add_C h1]
    exact Polynomial.separable_X_add_C _
  have h2 : p.natDegree = 2 := by omega
  by_cases hδ : 4 * p.coeff 0 - (p.coeff 1) ^ 2 = 0
  · let G := Polynomial.X + Polynomial.C (p.coeff 1 / 2)
    have hrep : p = G ^ 2 := monic_quadratic_double_root p hp h2 hδ
    have hGbound : CoefficientBound V (3 * D) G := by
      have htwo : FractionBound V D (2 : CarrierField V) := FractionBound.natCast 2 D
      have hdiv := (hbound 1).div htwo (by norm_num)
      simpa only [G, show D + (D + D) = 3 * D by omega] using (X D).add (C hdiv)
    refine ⟨G, Polynomial.monic_X_add_C _, Polynomial.separable_X_add_C _, ?_, hGbound, ?_, ?_⟩
    · change (Polynomial.X + Polynomial.C _).natDegree ≤ 2
      simpa using (Polynomial.natDegree_X_add_C (p.coeff 1 / 2)).le.trans (by decide : 1 ≤ 2)
    · rw [hrep]
      exact dvd_pow_self _ (by decide)
    · rw [hrep]
  · refine ⟨p, hp, monic_quadratic_separable p hp h2 hδ, hdeg,
      hbound.mono (by omega), dvd_rfl, dvd_pow_self _ (by decide)⟩
end CoefficientBound
theorem bounded_family_bezout (m d : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ {n : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
      (D : ℕ) (f : Fin m → Polynomial (CarrierField V)),
      (∀ i, CoefficientBound V D (f i)) → (∀ i, (f i).natDegree ≤ d) →
      ∃ (g : Polynomial (CarrierField V)) (U : Fin m → Polynomial (CarrierField V)),
        g.natDegree ≤ d ∧ (∀ i, (U i).natDegree ≤ m * d ^ 2) ∧
        CoefficientBound V (B * D) g ∧ (∀ i, CoefficientBound V (B * D) (U i)) ∧
        (∀ i, g ∣ f i) ∧ g = ∑ i, f i * U i := by
  classical
  induction m with
  | zero =>
      refine ⟨1, le_rfl, ?_⟩
      intro n V inst D f hb hd
      refine ⟨0, Fin.elim0, by simp, (fun i => Fin.elim0 i), ?_,
        (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), by simp⟩
      exact CoefficientBound.zero _
  | succ m ih =>
      obtain ⟨B, hB, hprevious⟩ := ih
      let E := max B 1
      let R := (2 * 3 ^ (d + 1)) ^ (d + 1)
      let S := ((2 * (d * (d + 1)) + 2) *
        (2 * 3 ^ (d + 1) + 3 * 4 ^ (d + 1) + 1)) ^ (d + 1)
      let J := 2 * ((m + 1) * d ^ 2) + 1
      let B' := 1 + R * E + S * E + J * (B + S * E)
      have hbase : 1 ≤ (2 * (d * (d + 1)) + 2) *
          (2 * 3 ^ (d + 1) + 3 * 4 ^ (d + 1) + 1) :=
        (show (1 : ℕ) * 1 ≤ (2 * (d * (d + 1)) + 2) *
          (2 * 3 ^ (d + 1) + 3 * 4 ^ (d + 1) + 1) from Nat.mul_le_mul (by omega) (by omega))
      refine ⟨B', by dsimp [B']; omega, ?_⟩
      intro n V inst D f hb hd
      obtain ⟨g, U, hgdeg, hUdeg, hgbound, hUbound, hdiv, heq⟩ :=
        hprevious V D (fun i => f i.succ) (fun i => hb i.succ) (fun i => hd i.succ)
      have hgb : CoefficientBound V (E * D) g :=
        hgbound.mono (Nat.mul_le_mul_right _ (le_max_left _ _))
      have hfb : CoefficientBound V (E * D) (f 0) :=
        (hb 0).mono (by simpa only [one_mul] using Nat.mul_le_mul_right D (le_max_right B 1))
      obtain ⟨u, v, hbez, hud, hvd, hub, hvb⟩ :=
        CoefficientBound.euclidean_bezout hgb hfb d hgdeg (hd 0)
      let P := EuclideanDomain.gcd g (f 0)
      let W : Fin (m + 1) → Polynomial (CarrierField V) := Fin.cons v (fun i => U i * u)
      have hude : u.natDegree ≤ d ^ 2 := hud.trans (by simpa only [pow_two] using Nat.mul_le_mul_right d hgdeg)
      have hvde : v.natDegree ≤ d ^ 2 := hvd.trans (by simpa only [pow_two] using Nat.mul_le_mul_right d hgdeg)
      have hub' : CoefficientBound V ((S * E) * D) u := by
        apply hub.mono
        dsimp [S]
        simpa only [mul_assoc] using Nat.mul_le_mul_right (E * D)
          (Nat.pow_le_pow_right hbase (Nat.add_le_add_right hgdeg 1))
      have hvb' : CoefficientBound V ((S * E) * D) v := by
        apply hvb.mono
        dsimp [S]
        simpa only [mul_assoc] using Nat.mul_le_mul_right (E * D)
          (Nat.pow_le_pow_right hbase (Nat.add_le_add_right hgdeg 1))
      have hPdeg : P.natDegree ≤ d := by
        by_cases hg0 : g = 0
        · simpa only [P, hg0, EuclideanDomain.gcd_zero_left] using hd 0
        · exact (Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left g (f 0)) hg0).trans hgdeg
      have hPbound : CoefficientBound V (B' * D) P := by
        have hraw := CoefficientBound.euclidean_gcd hgb hfb d hgdeg (hd 0)
        apply hraw.mono
        have hpow := Nat.pow_le_pow_right
          (show 1 ≤ 2 * 3 ^ (d + 1) by have h := one_le_pow₀ (by norm_num : 1 ≤ (3 : ℕ)) (n := d + 1); omega)
          (Nat.add_le_add_right hgdeg 1)
        have hR : R * E ≤ B' := by dsimp [B']; omega
        exact (Nat.mul_le_mul_right _ hpow).trans (by
          simpa only [mul_assoc] using Nat.mul_le_mul_right D hR)
      refine ⟨P, W, hPdeg, ?_, hPbound, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [W, Fin.cons_zero] using hvde.trans
            (by simpa only [one_mul] using Nat.mul_le_mul_right (d ^ 2) (by omega : 1 ≤ m + 1))
        · simpa only [W, Fin.cons_succ] using Polynomial.natDegree_mul_le.trans
            ((Nat.add_le_add (hUdeg j) hude).trans_eq (by ring))
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · change CoefficientBound V (B' * D) v
          exact hvb'.mono (Nat.mul_le_mul_right D (by dsimp [B']; omega))
        · change CoefficientBound V (B' * D) (U j * u)
          have hu : u.natDegree ≤ (m + 1) * d ^ 2 := hude.trans
            (by simpa only [one_mul] using Nat.mul_le_mul_right (d ^ 2) (by omega : 1 ≤ m + 1))
          have hU : (U j).natDegree ≤ (m + 1) * d ^ 2 := (hUdeg j).trans
            (Nat.mul_le_mul_right _ (by omega))
          have hmul := (hUbound j).mul hub' _ hU hu
          apply hmul.mono
          have hc : J * (B + S * E) ≤ B' := by dsimp [B']; omega
          convert Nat.mul_le_mul_right D hc using 1 <;> dsimp [J] <;> ring
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact EuclideanDomain.gcd_dvd_right g (f 0)
        · exact (EuclideanDomain.gcd_dvd_left g (f 0)).trans (hdiv j)
      · dsimp [P]
        rw [hbez, heq, Fin.sum_univ_succ]
        simp only [W, Fin.cons_zero, Fin.cons_succ]
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul]
        ring
theorem bounded_family_gcd (m d : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ {n : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
      (D : ℕ) (f : Fin m → Polynomial (CarrierField V)),
      (∀ i, CoefficientBound V D (f i)) → (∀ i, (f i).natDegree ≤ d) →
      ∃ (P : Polynomial (CarrierField V)) (U Q : Fin m → Polynomial (CarrierField V)),
        (P = 0 ∨ P.Monic) ∧ P.natDegree ≤ d ∧
        (∀ i, (U i).natDegree ≤ m * d ^ 2) ∧ (∀ i, (Q i).natDegree ≤ d) ∧
        CoefficientBound V (B * D) P ∧
        (∀ i, CoefficientBound V (B * D) (U i)) ∧
        (∀ i, CoefficientBound V (B * D) (Q i)) ∧
        (∀ i, f i = P * Q i) ∧ P = ∑ i, f i * U i := by
  classical
  obtain ⟨B, hB, hraw⟩ := bounded_family_bezout m d
  let E := max 1 (2 * B)
  let T := 3 * 4 ^ (d + 1)
  let B' := 1 + 2 * B + T * E
  refine ⟨B', by dsimp [B']; omega, ?_⟩
  intro n V inst D f hb hd
  obtain ⟨g, U, hgdeg, hUdeg, hgb, hUb, hdiv, heq⟩ := hraw V D f hb hd
  have hBB : 2 * B ≤ B' := by dsimp [B']; omega
  by_cases hg0 : g = 0
  · have hfzero (i : Fin m) : f i = 0 := by
      have h := hdiv i
      rw [hg0, zero_dvd_iff] at h
      exact h
    refine ⟨0, (fun _ => 0), (fun _ => 0), Or.inl rfl, by simp,
      (fun _ => by simp), (fun _ => by simp), CoefficientBound.zero _,
      (fun _ => CoefficientBound.zero _), (fun _ => CoefficientBound.zero _), ?_, by simp⟩
    intro i
    simp only [hfzero i, zero_mul]
  let P := normalize g
  have hPmonic : P.Monic := Polynomial.monic_normalize hg0
  have hPzero : P ≠ 0 := hPmonic.ne_zero
  have hPdeg : P.natDegree ≤ d := by simpa only [P, Polynomial.natDegree_normalize] using hgdeg
  let a := g.leadingCoeff⁻¹
  have hab : FractionBound V (B * D) a := by
    have hlead : FractionBound V (B * D) g.leadingCoeff := hgb g.natDegree
    exact hlead.inv (Polynomial.leadingCoeff_ne_zero.mpr hg0)
  let W := fun i => U i * Polynomial.C a
  let Q := fun i => f i / P
  have hPdiv (i : Fin m) : P ∣ f i := (normalize_dvd_iff).mpr (hdiv i)
  have hPbound : CoefficientBound V ((2 * B) * D) P := by
    simpa only [P, mul_assoc] using hgb.normalization
  have hWeq : P = ∑ i, f i * W i := by
    dsimp [P, W, a]
    rw [normalize_apply, Polynomial.coe_normUnit_of_ne_zero hg0, heq, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  refine ⟨P, W, Q, Or.inr hPmonic, hPdeg, ?_, ?_, ?_, ?_, ?_, ?_, hWeq⟩
  · intro i
    exact Polynomial.natDegree_mul_le.trans (by simpa only [Polynomial.natDegree_C, Nat.add_zero] using hUdeg i)
  · intro i
    exact (Polynomial.natDegree_le_natDegree (Polynomial.degree_div_le (f i) P)).trans (hd i)
  · exact hPbound.mono (Nat.mul_le_mul_right D hBB)
  · intro i
    have h := (hUb i).mul_C hab
    apply h.mono
    simpa only [← two_mul, mul_assoc] using Nat.mul_le_mul_right D hBB
  · intro i
    have hp : CoefficientBound V (E * D) P := hPbound.mono
      (Nat.mul_le_mul_right D (le_max_right _ _))
    have hf : CoefficientBound V (E * D) (f i) := (hb i).mono
      (by simpa only [one_mul] using Nat.mul_le_mul_right D (le_max_left 1 (2 * B)))
    have h := hf.quotient hp d (hd i)
    apply h.mono
    simpa only [T, mul_assoc] using Nat.mul_le_mul_right D (show T * E ≤ B' by dsimp [B']; omega)
  · intro i
    exact (EuclideanDomain.mul_div_cancel' hPzero (hPdiv i)).symm
structure ParameterFraction {n : ℕ} (V : AffineVariety n) (D : ℕ) where
  numerator : Polynomial (Poly n)
  denominator : Poly n
  denominator_proper : denominator ∉ V.ideal
  numerator_degree : AmbientCoefficientBound D numerator
  denominator_degree : denominator.totalDegree ≤ D
namespace ParameterFraction
variable {n D E : ℕ} {V : AffineVariety n} [V.ideal.IsPrime]
def value (F : ParameterFraction V D) : Polynomial (CarrierField V) :=
  F.numerator.map (coordinateMap V) * Polynomial.C (coordinateMap V F.denominator)⁻¹
def eval (F : ParameterFraction V D) (x : Point n) (t : ℂ) : ℂ :=
  F.numerator.eval₂ (MvPolynomial.aeval x).toRingHom t / MvPolynomial.aeval x F.denominator
theorem value_denominator_ne_zero (F : ParameterFraction V D) : coordinateMap V F.denominator ≠ 0 :=
  fun h => F.denominator_proper ((coordinateMap_eq_zero_iff V _).mp h)
theorem coeff_value (F : ParameterFraction V D) (r : ℕ) :
    F.value.coeff r = coordinateMap V (F.numerator.coeff r) / coordinateMap V F.denominator := by
  simp only [value, Polynomial.coeff_mul_C, Polynomial.coeff_map, div_eq_mul_inv]
def ofPolynomial (Q : Polynomial (Poly n)) (hQ : AmbientCoefficientBound D Q) : ParameterFraction V D where
  numerator := Q
  denominator := 1
  denominator_proper := (inferInstance : V.ideal.IsPrime).one_notMem
  numerator_degree := hQ
  denominator_degree := by simp
theorem value_ofPolynomial (Q : Polynomial (Poly n)) (hQ : AmbientCoefficientBound D Q) :
    (ofPolynomial (V := V) Q hQ).value = Q.map (coordinateMap V) := by
  simp [value, ofPolynomial]
def add (F : ParameterFraction V D) (G : ParameterFraction V E) : ParameterFraction V (D + E) where
  numerator := F.numerator * Polynomial.C G.denominator + G.numerator * Polynomial.C F.denominator
  denominator := F.denominator * G.denominator
  denominator_proper := fun h => ((inferInstance : V.ideal.IsPrime).mem_or_mem h).elim F.denominator_proper G.denominator_proper
  numerator_degree := by
    have hF := F.numerator_degree.mul (AmbientCoefficientBound.C G.denominator_degree)
    have hG := G.numerator_degree.mul (AmbientCoefficientBound.C F.denominator_degree)
    simpa only [Nat.add_comm E D, max_self] using hF.add hG
  denominator_degree := (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add F.denominator_degree G.denominator_degree)
def mul (F : ParameterFraction V D) (G : ParameterFraction V E) : ParameterFraction V (D + E) where
  numerator := F.numerator * G.numerator
  denominator := F.denominator * G.denominator
  denominator_proper := fun h => ((inferInstance : V.ideal.IsPrime).mem_or_mem h).elim F.denominator_proper G.denominator_proper
  numerator_degree := F.numerator_degree.mul G.numerator_degree
  denominator_degree := (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add F.denominator_degree G.denominator_degree)
def neg (F : ParameterFraction V D) : ParameterFraction V D where
  numerator := -F.numerator
  denominator := F.denominator
  denominator_proper := F.denominator_proper
  numerator_degree := by intro r; simpa only [Polynomial.coeff_neg, MvPolynomial.totalDegree_neg] using F.numerator_degree r
  denominator_degree := F.denominator_degree
theorem value_add (F : ParameterFraction V D) (G : ParameterFraction V E) :
    (F.add G).value = F.value + G.value := by
  ext r
  simp only [coeff_value, add, Polynomial.coeff_add, Polynomial.coeff_mul_C, map_add, map_mul]
  field_simp [F.value_denominator_ne_zero, G.value_denominator_ne_zero] <;> ring
theorem value_mul (F : ParameterFraction V D) (G : ParameterFraction V E) :
    (F.mul G).value = F.value * G.value := by
  simp only [value, mul, Polynomial.map_mul, map_mul, mul_inv_rev, map_mul]
  ring
theorem eval_add (F : ParameterFraction V D) (G : ParameterFraction V E)
    (x : Point n) (t : ℂ) (hF : MvPolynomial.aeval x F.denominator ≠ 0)
    (hG : MvPolynomial.aeval x G.denominator ≠ 0) : (F.add G).eval x t = F.eval x t + G.eval x t := by
  simp only [eval, add, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, map_mul]
  change (_ * MvPolynomial.aeval x G.denominator + _ * MvPolynomial.aeval x F.denominator) / _ = _
  simp only [MvPolynomial.aeval_eq_eval] at hF hG ⊢
  field_simp [hF, hG] <;> ring
theorem eval_mul (F : ParameterFraction V D) (G : ParameterFraction V E) (x : Point n) (t : ℂ) :
    (F.mul G).eval x t = F.eval x t * G.eval x t := by
  simp only [eval, mul, Polynomial.eval₂_mul, map_mul, mul_div_mul_comm]
theorem eval_eq_of_value_eq (F : ParameterFraction V D) (G : ParameterFraction V E)
    (hFG : F.value = G.value) (x : Point n) (hx : x ∈ V.points) (t : ℂ)
    (hF : MvPolynomial.aeval x F.denominator ≠ 0) (hG : MvPolynomial.aeval x G.denominator ≠ 0) :
    F.eval x t = G.eval x t := by
  have hcross : (F.numerator * Polynomial.C G.denominator).map (coordinateMap V) =
      (G.numerator * Polynomial.C F.denominator).map (coordinateMap V) := by
    ext r
    have hc := congrArg (fun p : Polynomial (CarrierField V) => p.coeff r) hFG
    rw [F.coeff_value, G.coeff_value] at hc
    have h := (div_eq_div_iff F.value_denominator_ne_zero G.value_denominator_ne_zero).mp hc
    simpa only [Polynomial.coeff_map, Polynomial.coeff_mul_C, map_mul] using h
  have h := parameterPolynomial_specialization V _ _ hcross x hx t
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C] at h
  change F.numerator.eval₂ (MvPolynomial.aeval x).toRingHom t * MvPolynomial.aeval x G.denominator =
    G.numerator.eval₂ (MvPolynomial.aeval x).toRingHom t * MvPolynomial.aeval x F.denominator at h
  exact (div_eq_div_iff hF hG).mpr h
end ParameterFraction
theorem parameterFraction_of_coefficients {n D : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (p : Polynomial (CarrierField V)) (hp : CoefficientBound V D p) (d : ℕ) (hpd : p.natDegree ≤ d) :
    ∃ F : ParameterFraction V ((d + 1) * D), F.value = p ∧ F.numerator.natDegree ≤ d := by
  obtain ⟨H, Q, hH, hHd, hQd, hQ, hmap⟩ := clear_parameter_coefficients V p hp d hpd
  let F : ParameterFraction V ((d + 1) * D) := ⟨Q, H, hH, hQ, hHd⟩
  refine ⟨F, ?_, hQd⟩
  dsimp [F, ParameterFraction.value]
  rw [hmap]
  have hHne : coordinateMap V H ≠ 0 := fun h => hH ((coordinateMap_eq_zero_iff V H).mp h)
  calc
    _ = p * (Polynomial.C (coordinateMap V H) * Polynomial.C (coordinateMap V H)⁻¹) := by ring
    _ = p := by rw [← map_mul, mul_inv_cancel₀ hHne, map_one, mul_one]
namespace ParameterFraction
variable {n D E : ℕ} {V : AffineVariety n} [V.ideal.IsPrime]
def mono (F : ParameterFraction V D) (hDE : D ≤ E) : ParameterFraction V E :=
  { F with numerator_degree := fun r => (F.numerator_degree r).trans hDE
           denominator_degree := F.denominator_degree.trans hDE }
theorem value_mono (F : ParameterFraction V D) (hDE : D ≤ E) : (F.mono hDE).value = F.value := rfl
theorem eval_mono (F : ParameterFraction V D) (hDE : D ≤ E) (x : Point n) (t : ℂ) :
    (F.mono hDE).eval x t = F.eval x t := rfl
def derivative (F : ParameterFraction V D) : ParameterFraction V D where
  numerator := F.numerator.derivative
  denominator := F.denominator
  denominator_proper := F.denominator_proper
  numerator_degree := by
    intro r
    rw [Polynomial.coeff_derivative]
    apply (MvPolynomial.totalDegree_mul _ _).trans
    have hc : (((r + 1 : ℕ) : Poly n)).totalDegree = 0 := by
      change (MvPolynomial.C ((r + 1 : ℕ) : ℂ)).totalDegree = 0
      exact MvPolynomial.totalDegree_C _
    simp only [Nat.cast_add, Nat.cast_one] at hc
    simpa only [hc, Nat.add_zero] using F.numerator_degree (r + 1)
  denominator_degree := F.denominator_degree
theorem value_derivative (F : ParameterFraction V D) : F.derivative.value = F.value.derivative := by
  simp only [value, derivative, Polynomial.derivative_mul, Polynomial.derivative_C,
    mul_zero, add_zero, Polynomial.derivative_map]
theorem eval_derivative (F : ParameterFraction V D) (x : Point n) (t : ℂ) :
    F.derivative.eval x t = (F.numerator.map (MvPolynomial.aeval x).toRingHom).derivative.eval t /
      MvPolynomial.aeval x F.denominator := by
  simp only [eval, derivative, Polynomial.derivative_map, Polynomial.eval_map]
theorem separable_specialization {J : ℕ} (F : ParameterFraction V D)
    (U : ParameterFraction V E) (W : ParameterFraction V J)
    (hbez : U.value * F.value + W.value * F.derivative.value = 1)
    (x : Point n) (hx : x ∈ V.points) (t : ℂ)
    (hF : MvPolynomial.aeval x F.denominator ≠ 0)
    (hU : MvPolynomial.aeval x U.denominator ≠ 0)
    (hW : MvPolynomial.aeval x W.denominator ≠ 0) (hroot : F.eval x t = 0) :
    (F.numerator.map (MvPolynomial.aeval x).toRingHom).derivative.eval t ≠ 0 := by
  let T := (U.mul F).add (W.mul F.derivative)
  let O := ofPolynomial (V := V) (1 : Polynomial (Poly n)) (D := 0)
    (by
      simpa only [Polynomial.C_1] using
        (AmbientCoefficientBound.C (n := n) (D := 0) (f := 1) MvPolynomial.totalDegree_one.le))
  have hOvalue : O.value = 1 := by
    simp only [O, value, ofPolynomial, Polynomial.map_one, map_one, inv_one, mul_one]
  have hT : T.value = O.value := by
    rw [hOvalue]
    simpa only [T, value_add, value_mul] using hbez
  have hdenT : MvPolynomial.aeval x T.denominator ≠ 0 := by
    simp only [T, add, mul, derivative, map_mul]
    exact mul_ne_zero (mul_ne_zero hU hF) (mul_ne_zero hW hF)
  have h := T.eval_eq_of_value_eq O hT x hx t hdenT (by simp [O, ofPolynomial])
  have hUF : MvPolynomial.aeval x (U.mul F).denominator ≠ 0 := by
    simpa only [mul, map_mul] using mul_ne_zero hU hF
  have hWF : MvPolynomial.aeval x (W.mul F.derivative).denominator ≠ 0 := by
    simpa only [mul, derivative, map_mul] using mul_ne_zero hW hF
  simp only [T, eval_add _ _ x t hUF hWF, eval_mul, hroot, mul_zero, zero_add] at h
  have hone : O.eval x t = 1 := by simp [O, ofPolynomial, eval]
  rw [hone, eval_derivative] at h
  intro hz
  rw [hz, zero_div, mul_zero] at h
  exact zero_ne_one h
end ParameterFraction
theorem exclude_parameter_poles {n m D : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (F : Fin m → ParameterFraction V D) :
    ∃ H : Poly n, H ∉ V.ideal ∧ H.totalDegree ≤ m * D ∧
      ∀ x : Point n, MvPolynomial.aeval x H ≠ 0 →
        ∀ i, MvPolynomial.aeval x (F i).denominator ≠ 0 := by
  let H := ∏ i : Fin m, (F i).denominator
  have hH : H ∉ V.ideal := by
    intro hmem
    have hz := (coordinateMap_eq_zero_iff V H).mpr hmem
    have hn : coordinateMap V H ≠ 0 := by
      dsimp [H]
      rw [map_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun i hi => (F i).value_denominator_ne_zero)
    exact hn hz
  refine ⟨H, hH, ?_, ?_⟩
  · apply (MvPolynomial.totalDegree_finsetProd _ _).trans
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin m))) => (F i).denominator_degree)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] using h
  · intro x hx i
    have h : (∏ j : Fin m, MvPolynomial.aeval x (F j).denominator) ≠ 0 := by
      simpa only [H, map_prod] using hx
    exact Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ _)
namespace ParameterFraction
variable {n D : ℕ} {V : AffineVariety n} [V.ideal.IsPrime]
def sum : {m : ℕ} → (Fin m → ParameterFraction V D) → ParameterFraction V (m * D)
  | 0, _ => ofPolynomial (V := V) (0 : Polynomial (Poly n)) (by intro r; simp)
  | m + 1, F => ((F 0).add (sum (fun i : Fin m => F i.succ))).mono
      (by simp only [Nat.add_mul, one_mul]; omega)
termination_by m _ => m
theorem value_sum {m : ℕ} (F : Fin m → ParameterFraction V D) :
    (sum F).value = ∑ i, (F i).value := by
  induction m with
  | zero =>
      rw [sum]
      simp only [value, ofPolynomial, Polynomial.map_zero, zero_mul, Fin.sum_univ_zero]
  | succ m ih =>
      rw [sum, value_mono, value_add, ih, Fin.sum_univ_succ]
theorem sum_denominator_nonzero {m : ℕ} (F : Fin m → ParameterFraction V D) (x : Point n)
    (hF : ∀ i, MvPolynomial.aeval x (F i).denominator ≠ 0) :
    MvPolynomial.aeval x (sum F).denominator ≠ 0 := by
  induction m with
  | zero => rw [sum]; change MvPolynomial.aeval x (1 : Poly n) ≠ 0; simp
  | succ m ih =>
      rw [sum]
      change MvPolynomial.aeval x ((F 0).denominator * (sum (fun i : Fin m => F i.succ)).denominator) ≠ 0
      rw [map_mul]
      exact mul_ne_zero (hF 0) (ih _ (fun i => hF i.succ))
theorem eval_sum {m : ℕ} (F : Fin m → ParameterFraction V D) (x : Point n) (t : ℂ)
    (hF : ∀ i, MvPolynomial.aeval x (F i).denominator ≠ 0) :
    (sum F).eval x t = ∑ i, (F i).eval x t := by
  induction m with
  | zero =>
      rw [sum]
      simp only [eval, ofPolynomial, Polynomial.eval₂_zero, zero_div, Fin.sum_univ_zero]
  | succ m ih =>
      rw [sum, eval_mono, eval_add _ _ x t (hF 0) (sum_denominator_nonzero _ x (fun i => hF i.succ)),
        ih _ (fun i => hF i.succ), Fin.sum_univ_succ]
theorem common_roots_of_gcd_identities {m E J : ℕ}
    (F : Fin m → ParameterFraction V D) (P : ParameterFraction V E)
    (Q U : Fin m → ParameterFraction V J)
    (hquot : ∀ i, (F i).value = P.value * (Q i).value)
    (hbez : P.value = ∑ i, (F i).value * (U i).value)
    (x : Point n) (hx : x ∈ V.points) (t : ℂ)
    (hF : ∀ i, MvPolynomial.aeval x (F i).denominator ≠ 0)
    (hP : MvPolynomial.aeval x P.denominator ≠ 0)
    (hQ : ∀ i, MvPolynomial.aeval x (Q i).denominator ≠ 0)
    (hU : ∀ i, MvPolynomial.aeval x (U i).denominator ≠ 0) :
    P.eval x t = 0 ↔ ∀ i, (F i).eval x t = 0 := by
  constructor
  · intro hroot i
    have hden : MvPolynomial.aeval x (P.mul (Q i)).denominator ≠ 0 := by
      simpa only [mul, map_mul] using mul_ne_zero hP (hQ i)
    have h := (F i).eval_eq_of_value_eq (P.mul (Q i))
      ((hquot i).trans (value_mul _ _).symm) x hx t (hF i) hden
    simpa only [eval_mul, hroot, zero_mul] using h
  · intro hroot
    let S := sum (fun i => (F i).mul (U i))
    have hS : P.value = S.value := by simpa only [S, value_sum, value_mul] using hbez
    have hden (i : Fin m) : MvPolynomial.aeval x ((F i).mul (U i)).denominator ≠ 0 := by
      simpa only [mul, map_mul] using mul_ne_zero (hF i) (hU i)
    have h := P.eval_eq_of_value_eq S hS x hx t hP (sum_denominator_nonzero _ x hden)
    rw [h]
    dsimp [S]
    rw [eval_sum _ x t hden]
    apply Finset.sum_eq_zero
    intro i hi
    rw [eval_mul, hroot i, zero_mul]
end ParameterFraction
theorem bounded_separability_bezout (d : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ {n : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
      (D : ℕ) (p : Polynomial (CarrierField V)), CoefficientBound V D p →
      p.natDegree ≤ d → p.Separable →
      ∃ U W : Polynomial (CarrierField V),
        U * p + W * p.derivative = 1 ∧
        U.natDegree ≤ 2 * d ^ 2 ∧ W.natDegree ≤ 2 * d ^ 2 ∧
        CoefficientBound V (B * D) U ∧ CoefficientBound V (B * D) W := by
  classical
  obtain ⟨B, hB, hfamily⟩ := bounded_family_gcd 2 d
  refine ⟨2 * B, by omega, ?_⟩
  intro n V inst D p hb hd hs
  let f : Fin 2 → Polynomial (CarrierField V) := fun i => if i = 0 then p else p.derivative
  have hfb (i : Fin 2) : CoefficientBound V (2 * D) (f i) := by
    by_cases hi : i = 0
    · simpa only [f, if_pos hi] using hb.mono (show D ≤ 2 * D by omega)
    · simpa only [f, if_neg hi] using hb.derivative.mono (show D ≤ 2 * D by omega)
  have hfd (i : Fin 2) : (f i).natDegree ≤ d := by
    by_cases hi : i = 0
    · simpa only [f, if_pos hi] using hd
    · simpa only [f, if_neg hi] using
        ((Polynomial.natDegree_derivative_le p).trans (Nat.sub_le _ _)).trans hd
  obtain ⟨P, U, Q, hmono, hPd, hUd, hQd, hPb, hUb, hQb, hquot, heq⟩ := hfamily V (2 * D) f hfb hfd
  have hquot0 : p = P * Q 0 := by simpa only [f, if_pos rfl] using hquot 0
  have hquot1 : p.derivative = P * Q 1 := by simpa [f] using hquot 1
  have hPzero : P ≠ 0 := by intro h; exact hs.ne_zero (by simpa only [h, zero_mul] using hquot0)
  have hPmonic : P.Monic := hmono.resolve_left hPzero
  have hPunit : IsUnit P := by
    obtain ⟨a, b, hab⟩ := hs
    apply isUnit_of_dvd_one
    rw [← hab]
    exact dvd_add (dvd_mul_of_dvd_right ⟨Q 0, hquot0⟩ a) (dvd_mul_of_dvd_right ⟨Q 1, hquot1⟩ b)
  have hPone : P = 1 := Polynomial.eq_one_of_monic_natDegree_zero hPmonic
    (Polynomial.natDegree_eq_zero_of_isUnit hPunit)
  refine ⟨U 0, U 1, ?_, hUd 0, hUd 1, ?_, ?_⟩
  · rw [hPone, Fin.sum_univ_two] at heq
    simp [f] at heq
    linear_combination -heq
  · simpa only [mul_assoc, mul_left_comm] using hUb 0
  · simpa only [mul_assoc, mul_left_comm] using hUb 1
namespace ParameterFraction
variable {n D : ℕ} {V : AffineVariety n} [V.ideal.IsPrime]
theorem specialized_monic_coefficient (F : ParameterFraction V D) (hF : F.value.Monic)
    (x : Point n) (hx : x ∈ V.points) :
    (F.numerator.map (MvPolynomial.aeval x).toRingHom).coeff F.value.natDegree =
      MvPolynomial.aeval x F.denominator := by
  have hlead := hF.coeff_natDegree
  rw [coeff_value] at hlead
  have hcoeff : coordinateMap V (F.numerator.coeff F.value.natDegree) = coordinateMap V F.denominator := by
    simpa only [one_mul] using (div_eq_iff F.value_denominator_ne_zero).mp hlead
  have hmem : F.numerator.coeff F.value.natDegree - F.denominator ∈ V.ideal := by
    apply (coordinateMap_eq_zero_iff V _).mp
    rw [map_sub, hcoeff, sub_self]
  have heval := hx _ hmem
  rw [map_sub] at heval
  rw [Polynomial.coeff_map]
  exact sub_eq_zero.mp heval
theorem specialized_nonzero (F : ParameterFraction V D) (hF : F.value.Monic)
    (x : Point n) (hx : x ∈ V.points) (hden : MvPolynomial.aeval x F.denominator ≠ 0) :
    F.numerator.map (MvPolynomial.aeval x).toRingHom ≠ 0 := by
  intro hzero
  have h := congrArg (fun Q : Polynomial ℂ => Q.coeff F.value.natDegree) hzero
  rw [F.specialized_monic_coefficient hF x hx, Polynomial.coeff_zero] at h
  exact hden h
theorem specialized_degree (F : ParameterFraction V D) (hF : F.value.Monic)
    (hdegree : F.numerator.natDegree ≤ F.value.natDegree) (x : Point n) (hx : x ∈ V.points)
    (hden : MvPolynomial.aeval x F.denominator ≠ 0) :
    (F.numerator.map (MvPolynomial.aeval x).toRingHom).natDegree = F.value.natDegree := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero (Polynomial.natDegree_map_le.trans hdegree)
  rw [F.specialized_monic_coefficient hF x hx]
  exact hden
end ParameterFraction
theorem bounded_simple_root_fraction (d : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ {n : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
      (D : ℕ) (p : Polynomial (CarrierField V)), CoefficientBound V D p →
      p.natDegree ≤ d → p.Monic → p.Separable →
      ∃ (H : Poly n) (F : ParameterFraction V (M * D)), H ∉ V.ideal ∧
        H.totalDegree ≤ M * D ∧ F.value = p ∧ F.numerator.natDegree ≤ p.natDegree ∧
        ∀ x ∈ V.points, MvPolynomial.aeval x H ≠ 0 →
          MvPolynomial.aeval x F.denominator ≠ 0 ∧
          (F.numerator.map (MvPolynomial.aeval x).toRingHom).natDegree = p.natDegree ∧
          F.numerator.map (MvPolynomial.aeval x).toRingHom ≠ 0 ∧
          ∀ t : ℂ, (F.numerator.map (MvPolynomial.aeval x).toRingHom).eval t = 0 →
            (F.numerator.map (MvPolynomial.aeval x).toRingHom).derivative.eval t ≠ 0 := by
  classical
  obtain ⟨B, hB, hbezout⟩ := bounded_separability_bezout d
  let E := d + 1 + (2 * d ^ 2 + 1) * B
  refine ⟨3 * E, by dsimp [E]; omega, ?_⟩
  intro n V inst D p hb hd hm hs
  obtain ⟨u, w, hbez, hud, hwd, hub, hwb⟩ := hbezout V D p hb hd hs
  obtain ⟨F₀, hF₀, hFdegree⟩ := parameterFraction_of_coefficients V p hb p.natDegree le_rfl
  obtain ⟨U₀, hU₀, hUdegree⟩ := parameterFraction_of_coefficients V u hub (2 * d ^ 2) hud
  obtain ⟨W₀, hW₀, hWdegree⟩ := parameterFraction_of_coefficients V w hwb (2 * d ^ 2) hwd
  have hFbudget : (p.natDegree + 1) * D ≤ E * D :=
    Nat.mul_le_mul_right D (by dsimp [E]; omega)
  have hUbudget : (2 * d ^ 2 + 1) * (B * D) ≤ E * D := by
    simpa only [mul_assoc] using Nat.mul_le_mul_right D (show (2 * d ^ 2 + 1) * B ≤ E by dsimp [E]; omega)
  let F := F₀.mono hFbudget
  let U := U₀.mono hUbudget
  let W := W₀.mono hUbudget
  have hF : F.value = p := hF₀
  have hU : U.value = u := hU₀
  have hW : W.value = w := hW₀
  let T : Fin 3 → ParameterFraction V (E * D) := fun i => if i = 0 then F else if i = 1 then U else W
  obtain ⟨H, hH, hHdeg, hpoles⟩ := exclude_parameter_poles V T
  have hbudget : E * D ≤ (3 * E) * D := Nat.mul_le_mul_right D (by omega : E ≤ 3 * E)
  let F' := F.mono hbudget
  refine ⟨H, F', hH, ?_, hF, hFdegree, ?_⟩
  · simpa only [mul_assoc] using hHdeg
  · intro x hx hxH
    change MvPolynomial.aeval x F.denominator ≠ 0 ∧
      (F.numerator.map (MvPolynomial.aeval x).toRingHom).natDegree = p.natDegree ∧
      F.numerator.map (MvPolynomial.aeval x).toRingHom ≠ 0 ∧
      ∀ t : ℂ, (F.numerator.map (MvPolynomial.aeval x).toRingHom).eval t = 0 →
        (F.numerator.map (MvPolynomial.aeval x).toRingHom).derivative.eval t ≠ 0
    have hFp : MvPolynomial.aeval x F.denominator ≠ 0 := by simpa [T] using hpoles x hxH 0
    have hUp : MvPolynomial.aeval x U.denominator ≠ 0 := by simpa [T] using hpoles x hxH 1
    have hWp : MvPolynomial.aeval x W.denominator ≠ 0 := by simpa [T] using hpoles x hxH 2
    have hFm : F.value.Monic := hF.symm ▸ hm
    have hnum : F.numerator.natDegree ≤ F.value.natDegree := by
      rw [hF]
      change F₀.numerator.natDegree ≤ p.natDegree
      exact hFdegree
    refine ⟨hFp, by simpa only [hF] using F.specialized_degree hFm hnum x hx hFp,
      F.specialized_nonzero hFm x hx hFp, ?_⟩
    intro t hroot
    have hFroot : F.eval x t = 0 := by
      change F.numerator.eval₂ (MvPolynomial.aeval x).toRingHom t / MvPolynomial.aeval x F.denominator = 0
      rw [← Polynomial.eval_map, hroot, zero_div]
    have hSF : U.value * F.value + W.value * F.derivative.value = 1 := by
      rw [ParameterFraction.value_derivative, hF, hU, hW]
      exact hbez
    exact F.separable_specialization U W hSF x hx t hFp hUp hWp hFroot
theorem complex_root_fiber (q : Polynomial ℂ) (hq : q ≠ 0) :
    {t : ℂ | q.eval t = 0}.Finite ∧ {t : ℂ | q.eval t = 0}.ncard ≤ q.natDegree ∧
      (0 < q.natDegree → {t : ℂ | q.eval t = 0}.Nonempty) := by
  classical
  have hset : {t : ℂ | q.eval t = 0} = (q.roots.toFinset : Set ℂ) := by
    ext t
    simp only [Set.mem_setOf_eq, Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq,
      Polynomial.IsRoot]
  refine ⟨by rw [hset]; exact Finset.finite_toSet _, ?_, ?_⟩
  · rw [hset, Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' q)
  · intro hpos
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root q (by
      rw [Polynomial.degree_eq_natDegree hq]
      exact_mod_cast ne_of_gt hpos)
    exact ⟨t, ht⟩
theorem affine_dimension_eq_trdeg {n : ℕ} (V : AffineVariety n) [V.ideal.IsPrime] :
    (V.dimension : Cardinal) = Algebra.trdeg ℂ (Poly n ⧸ V.ideal) := by
  exact OAI.QuarticPowerFree.hilbert_natDegree_eq_trdeg V.ideal
    (OAI.QuarticPowerFree.coordinateHilbert V.ideal)
    (OAI.QuarticPowerFree.coordinateHilbert_eventually V.ideal)
theorem flat_minimal_prime_under_eq_bot {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [Algebra R S] [Module.Flat R S]
    (Q : Ideal S) (hQ : Q ∈ minimalPrimes S) : Q.under R = ⊥ := by
  letI : Q.IsPrime := hQ.isPrime
  obtain ⟨P, hPQ, hP, hPover⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal R))
      (q := Q.under R) Q bot_le
  have hQP : Q ≤ P := hQ.2 ⟨hP, bot_le⟩ hPQ
  have hEq : P = Q := le_antisymm hPQ hQP
  subst P
  exact hPover.over.symm
theorem monic_root_minimal_prime_under_eq_bot {R : Type*} [CommRing R] [IsDomain R]
    (q : Polynomial R) (hq : q.Monic) (Q : Ideal (AdjoinRoot q))
    (hQ : Q ∈ minimalPrimes (AdjoinRoot q)) : Q.under R = ⊥ := by
  letI : Module.Free R (AdjoinRoot q) := hq.free_adjoinRoot
  exact flat_minimal_prime_under_eq_bot Q hQ
theorem integral_point_extension {k R S : Type*} [Field k] [IsAlgClosed k]
    [CommRing R] [CommRing S] [Algebra k R] [Algebra k S] [Algebra R S]
    [IsScalarTower k R S] [Algebra.IsIntegral R S]
    (f : R →ₐ[k] k) (Q : Ideal S) [Q.IsPrime]
    (hQ : Q.under R ≤ RingHom.ker f.toRingHom) :
    ∃ g : S →ₐ[k] k, (∀ r, g (algebraMap R S r) = f r) ∧
      Q ≤ RingHom.ker g.toRingHom := by
  classical
  let P := RingHom.ker f.toRingHom
  letI : P.IsPrime := RingHom.ker_isPrime f.toRingHom
  obtain ⟨T, hQT, hT, hTP⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime P Q hQ
  letI : T.IsPrime := hT
  let h : R →ₐ[k] S ⧸ T :=
    (Ideal.Quotient.mkₐ k T).comp (IsScalarTower.toAlgHom k R S)
  have hf : Function.Surjective f := fun x => ⟨algebraMap k R x, f.commutes x⟩
  have hker : RingHom.ker f.toRingHom ≤ RingHom.ker h.toRingHom := by
    intro r hr
    change Ideal.Quotient.mk T (algebraMap R S r) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change r ∈ T.under R
    rw [hTP]
    exact hr
  let hbar : k →ₐ[k] S ⧸ T := AlgHom.liftOfSurjective f hf h hker
  have hbase (r : R) : algebraMap k (S ⧸ T) (f r) = algebraMap R (S ⧸ T) r := by
    have hh := AlgHom.liftOfSurjective_apply f hf h hker r
    have hc := hbar.commutes (f r)
    simpa only [Algebra.algebraMap_self, RingHom.id_apply, hbar, h, AlgHom.comp_apply,
      Ideal.Quotient.mkₐ_eq_mk, IsScalarTower.toAlgHom_apply,
      Ideal.Quotient.mk_algebraMap] using hc.symm.trans hh
  have hcomp : (algebraMap k (S ⧸ T)).comp f.toRingHom = algebraMap R (S ⧸ T) :=
    RingHom.ext hbase
  letI : Algebra.IsIntegral k (S ⧸ T) := ⟨fun x => by
    have hx : (algebraMap R (S ⧸ T)).IsIntegralElem x := Algebra.IsIntegral.isIntegral x
    rw [← hcomp] at hx
    exact hx.of_comp⟩
  let E : k ≃ₐ[k] S ⧸ T := AlgEquiv.ofBijective (Algebra.ofId k (S ⧸ T))
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let g : S →ₐ[k] k := E.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k T)
  refine ⟨g, ?_, ?_⟩
  · intro r
    change E.symm (algebraMap R (S ⧸ T) r) = f r
    rw [← hbase]
    exact E.symm.commutes (f r)
  · intro s hs
    change E.symm (Ideal.Quotient.mk T s) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hQT hs), map_zero]
theorem monic_root_component_point {k R : Type*} [Field k] [IsAlgClosed k]
    [CommRing R] [IsDomain R] [Algebra k R]
    (q : Polynomial R) (hq : q.Monic) (Q : Ideal (AdjoinRoot q))
    (hQ : Q ∈ minimalPrimes (AdjoinRoot q)) (f : R →ₐ[k] k) :
    ∃ g : AdjoinRoot q →ₐ[k] k, (∀ r, g (algebraMap R (AdjoinRoot q) r) = f r) ∧
      Q ≤ RingHom.ker g.toRingHom := by
  letI : Q.IsPrime := hQ.isPrime
  letI : Algebra.IsIntegral R (AdjoinRoot q) := AdjoinRoot.isIntegral_of_monic hq
  exact integral_point_extension f Q
    (by rw [monic_root_minimal_prime_under_eq_bot q hq Q hQ]; exact bot_le)
theorem quotient_algebraMap_injective_of_under_eq_bot {R S : Type*}
    [CommRing R] [CommRing S] [Algebra R S] (Q : Ideal S) (hQ : Q.under R = ⊥) :
    Function.Injective (algebraMap R (S ⧸ Q)) := by
  apply (RingHom.injective_iff_ker_eq_bot _).mpr
  ext r
  simp only [RingHom.mem_ker, ← Ideal.Quotient.mk_algebraMap,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_bot]
  change r ∈ Q.under R ↔ r = 0
  rw [hQ]
  exact Ideal.mem_bot
theorem integral_component_trdeg {k R S : Type} [Field k]
    [CommRing R] [IsDomain R] [CommRing S] [Algebra k R] [Algebra k S]
    [Algebra R S] [IsScalarTower k R S] [Algebra.IsIntegral R S]
    (Q : Ideal S) [Q.IsPrime] (hQ : Q.under R = ⊥) :
    Algebra.trdeg k (S ⧸ Q) = Algebra.trdeg k R := by
  letI : FaithfulSMul R (S ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective R (S ⧸ Q)).mpr
      (quotient_algebraMap_injective_of_under_eq_bot Q hQ)
  have htower := trdeg_add_eq k R (A := S ⧸ Q)
  rw [trdeg_eq_zero (R := R) (A := S ⧸ Q), add_zero] at htower
  exact htower.symm
theorem monic_root_component_trdeg {k R : Type} [Field k]
    [CommRing R] [IsDomain R] [Algebra k R]
    (q : Polynomial R) (hq : q.Monic) (Q : Ideal (AdjoinRoot q))
    (hQ : Q ∈ minimalPrimes (AdjoinRoot q)) :
    Algebra.trdeg k (AdjoinRoot q ⧸ Q) = Algebra.trdeg k R := by
  letI : Q.IsPrime := hQ.isPrime
  letI : Algebra.IsIntegral R (AdjoinRoot q) := AdjoinRoot.isIntegral_of_monic hq
  exact integral_component_trdeg (k := k) Q (monic_root_minimal_prime_under_eq_bot q hq Q hQ)
def kernelGraphVariety {m : ℕ} {T : Type} [CommRing T] [IsDomain T] [Algebra ℂ T]
    (φ : Poly m →ₐ[ℂ] T) : AffineVariety m :=
  ⟨RingHom.ker φ.toRingHom, (RingHom.ker_isPrime φ.toRingHom).isRadical⟩
theorem kernelGraphVariety_irreducible {m : ℕ} {T : Type} [CommRing T]
    [IsDomain T] [Algebra ℂ T] (φ : Poly m →ₐ[ℂ] T) :
    (kernelGraphVariety φ).IsIrreducible := RingHom.ker_isPrime φ.toRingHom
theorem kernelGraphVariety_point {m : ℕ} {T : Type} [CommRing T]
    [IsDomain T] [Algebra ℂ T] (φ : Poly m →ₐ[ℂ] T) (g : T →ₐ[ℂ] ℂ) :
    (fun i => g (φ (MvPolynomial.X i))) ∈ (kernelGraphVariety φ).points := by
  intro f hf
  have hmap : MvPolynomial.aeval (fun i => g (φ (MvPolynomial.X i))) = g.comp φ := by
    exact (MvPolynomial.aeval_unique (g.comp φ)).symm
  rw [hmap]
  change g (φ f) = 0
  rw [show φ f = 0 from hf, map_zero]
theorem kernelGraphVariety_dimension {n m : ℕ} {T : Type} [CommRing T]
    [IsDomain T] [Algebra ℂ T] (V : AffineVariety n) [V.ideal.IsPrime]
    (φ : Poly m →ₐ[ℂ] T) (ι : Poly n →ₐ[ℂ] Poly m)
    (hbase : RingHom.ker (φ.comp ι).toRingHom = V.ideal)
    (htrdeg : Algebra.trdeg ℂ T = Algebra.trdeg ℂ (Poly n ⧸ V.ideal)) :
    (kernelGraphVariety φ).dimension = V.dimension := by
  let Γ := kernelGraphVariety φ
  letI : Γ.ideal.IsPrime := kernelGraphVariety_irreducible φ
  have hcomap : Γ.ideal.comap ι.toRingHom = V.ideal := hbase
  let b : (Poly n ⧸ V.ideal) →ₐ[ℂ] Poly m ⧸ Γ.ideal :=
    Ideal.quotientMapₐ Γ.ideal ι (le_of_eq hcomap.symm)
  have hb : Function.Injective b := Ideal.quotientMap_injective'
    (H := le_of_eq hcomap.symm) (le_of_eq hcomap)
  have hlower := trdeg_le_of_injective b hb
  have hupper := trdeg_le_of_injective (Ideal.kerLiftAlg φ) (Ideal.kerLiftAlg_injective φ)
  have heq : Algebra.trdeg ℂ (Poly m ⧸ Γ.ideal) = Algebra.trdeg ℂ (Poly n ⧸ V.ideal) :=
    le_antisymm (hupper.trans_eq htrdeg) hlower
  rw [← affine_dimension_eq_trdeg Γ, ← affine_dimension_eq_trdeg V] at heq
  exact_mod_cast heq
abbrev PrincipalCoordinateRing {n : ℕ} (V : AffineVariety n) (H : Poly n) :=
  Localization.Away (Ideal.Quotient.mk V.ideal H)
def principalCoordinateMap {n : ℕ} (V : AffineVariety n) (H : Poly n) :
    Poly n →ₐ[ℂ] PrincipalCoordinateRing V H :=
  (IsScalarTower.toAlgHom ℂ (Poly n ⧸ V.ideal) (PrincipalCoordinateRing V H)).comp
    (Ideal.Quotient.mkₐ ℂ V.ideal)
theorem principalCoordinateRing_isDomain {n : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) : IsDomain (PrincipalCoordinateRing V H) :=
  Localization.Away.isDomain (by
    intro h
    exact hH (Ideal.Quotient.eq_zero_iff_mem.mp h))
theorem principalCoordinateMap_ker {n : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) :
    RingHom.ker (principalCoordinateMap V H).toRingHom = V.ideal := by
  have hne : Ideal.Quotient.mk V.ideal H ≠ 0 :=
    fun h => hH (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hinj := IsLocalization.injective (PrincipalCoordinateRing V H)
    (powers_le_nonZeroDivisors_of_noZeroDivisors hne)
  ext f
  change algebraMap (Poly n ⧸ V.ideal) (PrincipalCoordinateRing V H)
    (Ideal.Quotient.mk V.ideal f) = 0 ↔ f ∈ V.ideal
  rw [← map_zero (algebraMap (Poly n ⧸ V.ideal) (PrincipalCoordinateRing V H)), hinj.eq_iff]
  exact Ideal.Quotient.eq_zero_iff_mem
def coordinatePoint {n : ℕ} (V : AffineVariety n) (z : Point n) (hz : z ∈ V.points) :
    (Poly n ⧸ V.ideal) →ₐ[ℂ] ℂ :=
  Ideal.Quotient.liftₐ V.ideal (MvPolynomial.aeval z) hz
def principalCoordinatePoint {n : ℕ} (V : AffineVariety n) (H : Poly n)
    (z : Point n) (hz : z ∈ V.points) (hzH : MvPolynomial.eval z H ≠ 0) :
    PrincipalCoordinateRing V H →ₐ[ℂ] ℂ :=
  IsLocalization.Away.liftAlgHom (Ideal.Quotient.mk V.ideal H)
    (f := coordinatePoint V z hz) (isUnit_iff_ne_zero.mpr hzH)
theorem principalCoordinatePoint_map {n : ℕ} (V : AffineVariety n) (H : Poly n)
    (z : Point n) (hz : z ∈ V.points) (hzH : MvPolynomial.eval z H ≠ 0) (f : Poly n) :
    principalCoordinatePoint V H z hz hzH (principalCoordinateMap V H f) =
      MvPolynomial.aeval z f := by
  simp only [principalCoordinateMap, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
    principalCoordinatePoint, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq]
  rfl
theorem principalCoordinateRing_trdeg {n : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) :
    Algebra.trdeg ℂ (PrincipalCoordinateRing V H) = Algebra.trdeg ℂ (Poly n ⧸ V.ideal) := by
  letI : IsDomain (PrincipalCoordinateRing V H) := principalCoordinateRing_isDomain V H hH
  letI : FaithfulSMul (Poly n ⧸ V.ideal) (PrincipalCoordinateRing V H) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (IsLocalization.injective
      (PrincipalCoordinateRing V H) (powers_le_nonZeroDivisors_of_noZeroDivisors
        (fun h => hH (Ideal.Quotient.eq_zero_iff_mem.mp h))))
  letI : Algebra.IsAlgebraic (Poly n ⧸ V.ideal) (PrincipalCoordinateRing V H) :=
    IsLocalization.isAlgebraic (PrincipalCoordinateRing V H)
      (Submonoid.powers (Ideal.Quotient.mk V.ideal H))
  have htower := trdeg_add_eq ℂ (Poly n ⧸ V.ideal) (A := PrincipalCoordinateRing V H)
  rw [trdeg_eq_zero (R := Poly n ⧸ V.ideal) (A := PrincipalCoordinateRing V H), add_zero] at htower
  exact htower.symm
def rootGraphMap {n e : ℕ} (V : AffineVariety n) (H : Poly n)
    (q : Polynomial (PrincipalCoordinateRing V H)) (v : Fin e → AdjoinRoot q)
    (Q : Ideal (AdjoinRoot q)) [Q.IsPrime] : Poly (n + e) →ₐ[ℂ] AdjoinRoot q ⧸ Q :=
  MvPolynomial.aeval (Fin.addCases
    (fun i => algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q ⧸ Q)
      (principalCoordinateMap V H (MvPolynomial.X i)))
    (fun i => Ideal.Quotient.mk Q (v i)))
def rootGraphVariety {n e : ℕ} (V : AffineVariety n) (H : Poly n)
    (q : Polynomial (PrincipalCoordinateRing V H)) (v : Fin e → AdjoinRoot q)
    (Q : Ideal (AdjoinRoot q)) [Q.IsPrime] : AffineVariety (n + e) :=
  kernelGraphVariety (rootGraphMap V H q v Q)
theorem rootGraphMap_base {n e : ℕ} (V : AffineVariety n) (H : Poly n)
    (q : Polynomial (PrincipalCoordinateRing V H)) (v : Fin e → AdjoinRoot q)
    (Q : Ideal (AdjoinRoot q)) [Q.IsPrime] (f : Poly n) :
    rootGraphMap V H q v Q (MvPolynomial.rename (Fin.castAdd e) f) =
      algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q ⧸ Q)
        (principalCoordinateMap V H f) := by
  have hm : (rootGraphMap V H q v Q).comp (MvPolynomial.rename (Fin.castAdd e)) =
      (IsScalarTower.toAlgHom ℂ (PrincipalCoordinateRing V H) (AdjoinRoot q ⧸ Q)).comp
        (principalCoordinateMap V H) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [rootGraphMap]
  exact DFunLike.congr_fun hm f
theorem rootGraphVariety_dimension {n e : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal)
    (q : Polynomial (PrincipalCoordinateRing V H)) (hq : q.Monic)
    (v : Fin e → AdjoinRoot q) (Q : Ideal (AdjoinRoot q)) [Q.IsPrime]
    (hQ : Q ∈ minimalPrimes (AdjoinRoot q)) :
    (rootGraphVariety V H q v Q).dimension = V.dimension := by
  letI : IsDomain (PrincipalCoordinateRing V H) := principalCoordinateRing_isDomain V H hH
  have hunder := monic_root_minimal_prime_under_eq_bot q hq Q hQ
  have hinj := quotient_algebraMap_injective_of_under_eq_bot Q hunder
  have hbase : RingHom.ker ((rootGraphMap V H q v Q).comp
      (MvPolynomial.rename (Fin.castAdd e))).toRingHom = V.ideal := by
    ext f
    change rootGraphMap V H q v Q (MvPolynomial.rename (Fin.castAdd e) f) = 0 ↔ _
    rw [rootGraphMap_base, ← map_zero (algebraMap (PrincipalCoordinateRing V H)
      (AdjoinRoot q ⧸ Q)), hinj.eq_iff]
    change f ∈ RingHom.ker (principalCoordinateMap V H).toRingHom ↔ f ∈ V.ideal
    rw [principalCoordinateMap_ker V H hH]
  exact kernelGraphVariety_dimension V (rootGraphMap V H q v Q)
    (MvPolynomial.rename (Fin.castAdd e)) hbase
    ((monic_root_component_trdeg (k := ℂ) q hq Q hQ).trans
      (principalCoordinateRing_trdeg V H hH))
theorem rootGraphVariety_point_of_hom {n e : ℕ} (V : AffineVariety n) (H : Poly n)
    (q : Polynomial (PrincipalCoordinateRing V H)) (v : Fin e → AdjoinRoot q)
    (Q : Ideal (AdjoinRoot q)) [Q.IsPrime]
    (z : Point n) (g : AdjoinRoot q →ₐ[ℂ] ℂ)
    (hbase : ∀ f : Poly n, g (algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)
      (principalCoordinateMap V H f)) = MvPolynomial.aeval z f)
    (hQg : Q ≤ RingHom.ker g.toRingHom) :
    joinPoints z (fun i => g (v i)) ∈ (rootGraphVariety V H q v Q).points := by
  let gbar : (AdjoinRoot q ⧸ Q) →ₐ[ℂ] ℂ := Ideal.Quotient.liftₐ Q g hQg
  have hp := kernelGraphVariety_point (rootGraphMap V H q v Q) gbar
  have heq : (fun i => gbar (rootGraphMap V H q v Q (MvPolynomial.X i))) =
      joinPoints z (fun i => g (v i)) := by
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simp only [rootGraphMap, MvPolynomial.aeval_X, Fin.addCases_left, gbar,
        ← Ideal.Quotient.mk_algebraMap, joinPoints]
      change g (algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)
        (principalCoordinateMap V H (MvPolynomial.X j))) = z j
      simpa only [MvPolynomial.aeval_X, Fin.addCases_left] using hbase (MvPolynomial.X j)
    · simp only [rootGraphMap, MvPolynomial.aeval_X, Fin.addCases_right, gbar, joinPoints]
      rfl
  rw [heq] at hp
  exact hp
theorem rootGraphVariety_dominant {n e : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal)
    (q : Polynomial (PrincipalCoordinateRing V H)) (hq : q.Monic)
    (v : Fin e → AdjoinRoot q) (Q : Ideal (AdjoinRoot q)) [Q.IsPrime]
    (hQ : Q ∈ minimalPrimes (AdjoinRoot q))
    (z : Point n) (hz : z ∈ V.points) (hzH : MvPolynomial.eval z H ≠ 0) :
    ∃ d : Point e, joinPoints z d ∈ (rootGraphVariety V H q v Q).points := by
  letI : IsDomain (PrincipalCoordinateRing V H) := principalCoordinateRing_isDomain V H hH
  obtain ⟨g, hgbase, hgQ⟩ := monic_root_component_point q hq Q hQ
    (principalCoordinatePoint V H z hz hzH)
  refine ⟨fun i => g (v i), rootGraphVariety_point_of_hom V H q v Q z g ?_ hgQ⟩
  intro f
  rw [hgbase, principalCoordinatePoint_map]
theorem rootGraphVariety_root_coverage {n e : ℕ} (V : AffineVariety n) (H : Poly n)
    (q : Polynomial (PrincipalCoordinateRing V H)) (v : Fin e → AdjoinRoot q)
    (z : Point n) (hz : z ∈ V.points) (hzH : MvPolynomial.eval z H ≠ 0)
    (t : ℂ) (ht : q.eval₂ (principalCoordinatePoint V H z hz hzH) t = 0) :
    ∃ (Q : Ideal (AdjoinRoot q)) (hQprime : Q.IsPrime),
      Q ∈ minimalPrimes (AdjoinRoot q) ∧
        joinPoints z (fun i => AdjoinRoot.liftAlgHom q
          (principalCoordinatePoint V H z hz hzH) t ht (v i)) ∈
          (@rootGraphVariety n e V H q v Q hQprime).points := by
  let g := AdjoinRoot.liftAlgHom q (principalCoordinatePoint V H z hz hzH) t ht
  letI : (RingHom.ker g.toRingHom).IsPrime := RingHom.ker_isPrime g.toRingHom
  obtain ⟨Q, hQ, hQg⟩ := Ideal.exists_minimalPrimes_le
    (show (⊥ : Ideal (AdjoinRoot q)) ≤ RingHom.ker g.toRingHom from bot_le)
  letI : Q.IsPrime := hQ.isPrime
  refine ⟨Q, inferInstance, hQ, rootGraphVariety_point_of_hom V H q v Q z g ?_ hQg⟩
  intro f
  simp only [g, AdjoinRoot.algebraMap_eq, AdjoinRoot.liftAlgHom_of]
  exact principalCoordinatePoint_map V H z hz hzH f
theorem kernelGraphVariety_coordinate_eq {m : ℕ} {T : Type} [CommRing T]
    [IsDomain T] [Algebra ℂ T] (φ : Poly m →ₐ[ℂ] T) (i : Fin m) (c : ℂ)
    (hφ : φ (MvPolynomial.X i) = algebraMap ℂ T c)
    (w : Point m) (hw : w ∈ (kernelGraphVariety φ).points) : w i = c := by
  have hf : MvPolynomial.X i - MvPolynomial.C c ∈ (kernelGraphVariety φ).ideal := by
    change φ (MvPolynomial.X i - MvPolynomial.C c) = 0
    rw [map_sub, hφ, MvPolynomial.algHom_C, sub_self]
  have heval := hw _ hf
  simpa only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, sub_eq_zero,
    Algebra.algebraMap_self, RingHom.id_apply] using heval
theorem rootGraphVariety_normalized {n e : ℕ} (V : AffineVariety n) (H : Poly n)
    (q : Polynomial (PrincipalCoordinateRing V H)) (v : Fin e → AdjoinRoot q)
    (Q : Ideal (AdjoinRoot q)) [Q.IsPrime] (a : Fin e) (hva : v a = 1)
    (w : Point (n + e)) (hw : w ∈ (rootGraphVariety V H q v Q).points) :
    secondPoint w a = 1 := by
  exact kernelGraphVariety_coordinate_eq (rootGraphMap V H q v Q) (Fin.natAdd n a) 1
    (by simp [rootGraphMap, hva]) w hw
theorem rootGraphVariety_point_containment {n e : ℕ} (V : AffineVariety n)
    [V.ideal.IsPrime] (H : Poly n) (hH : H ∉ V.ideal)
    (q : Polynomial (PrincipalCoordinateRing V H)) (hq : q.Monic)
    (v : Fin e → AdjoinRoot q) (Q : Ideal (AdjoinRoot q)) [Q.IsPrime]
    (w : Point (n + e)) (hw : w ∈ (rootGraphVariety V H q v Q).points) :
    firstPoint w ∈ V.points := by
  intro f hf
  have hmap : principalCoordinateMap V H f = 0 := by
    change f ∈ RingHom.ker (principalCoordinateMap V H).toRingHom
    rwa [principalCoordinateMap_ker V H hH]
  have hf' : MvPolynomial.rename (Fin.castAdd e) f ∈ (rootGraphVariety V H q v Q).ideal := by
    change rootGraphMap V H q v Q (MvPolynomial.rename (Fin.castAdd e) f) = 0
    rw [rootGraphMap_base, hmap, map_zero]
  have h := hw _ hf'
  rw [MvPolynomial.aeval_rename] at h
  exact h
theorem pure_family_unique_at_minor {m k : ℕ} (F : AffineFamily.Family m)
    (hk : k ≤ m) (hF : AffineFamily.IsPure F k) (E : List (Poly m))
    (hE : ∀ f ∈ E, f ∈ (AffineFamily.locus F).ideal)
    (x : Point m) (hx : x ∈ (AffineFamily.locus F).points)
    (hm : ∃ M ∈ TrackA.jacobianMinors E (m - k), MvPolynomial.eval x M ≠ 0) :
    ∀ Γ ∈ F, ∀ Δ ∈ F, x ∈ Γ.points → x ∈ Δ.points → Γ = Δ := by
  exact (TrackA.request_pure_family_jacobian_germ F k hk hF E hE x hx hm).2.2.2
theorem dominant_family_card_le_fiber {n e N : ℕ}
    (F : Finset (AffineVariety (n + e))) (z : Point n) (T : Set (Point e))
    (hT : T.Finite) (hN : T.ncard ≤ N)
    (hdominant : ∀ Γ ∈ F, ∃ v, joinPoints z v ∈ Γ.points)
    (hcontained : ∀ Γ ∈ F, ∀ v, joinPoints z v ∈ Γ.points → v ∈ T)
    (hunique : ∀ Γ ∈ F, ∀ Δ ∈ F, ∀ v,
      joinPoints z v ∈ Γ.points → joinPoints z v ∈ Δ.points → Γ = Δ) : F.card ≤ N := by
  classical
  choose d hd using fun Γ : F => hdominant Γ.val Γ.property
  have hdinj : Function.Injective d := by
    intro Γ Δ hEq
    apply Subtype.ext
    apply hunique Γ.val Γ.property Δ.val Δ.property (d Γ) (hd Γ)
    rw [hEq]
    exact hd Δ
  have hsubset : Set.range d ⊆ T := by
    rintro v ⟨Γ, rfl⟩
    exact hcontained Γ.val Γ.property (d Γ) (hd Γ)
  have hcard : F.card = (Set.range d).ncard := by
    rw [Set.ncard_range_of_injective hdinj, Nat.card_eq_fintype_card, Fintype.card_coe]
  rw [hcard]
  exact (Set.ncard_le_ncard hsubset hT).trans hN
def rootGraphFamily {n e : ℕ} (V : AffineVariety n) (H : Poly n)
    (q : Polynomial (PrincipalCoordinateRing V H)) (v : Fin e → AdjoinRoot q) :
    AffineFamily.Family (n + e) :=
  let F := (Ideal.finite_minimalPrimes_of_isNoetherianRing (AdjoinRoot q) ⊥).toFinset
  F.attach.image fun Q => @rootGraphVariety n e V H q v Q.val
    ((Ideal.finite_minimalPrimes_of_isNoetherianRing (AdjoinRoot q) ⊥).mem_toFinset.mp
      Q.property).isPrime
theorem mem_rootGraphFamily {n e : ℕ} (V : AffineVariety n) (H : Poly n)
    (q : Polynomial (PrincipalCoordinateRing V H)) (v : Fin e → AdjoinRoot q)
    (Γ : AffineVariety (n + e)) :
    Γ ∈ rootGraphFamily V H q v ↔
      ∃ (Q : Ideal (AdjoinRoot q)) (hQprime : Q.IsPrime),
        Q ∈ minimalPrimes (AdjoinRoot q) ∧ Γ = @rootGraphVariety n e V H q v Q hQprime := by
  classical
  let hf := Ideal.finite_minimalPrimes_of_isNoetherianRing (AdjoinRoot q) (⊥ : Ideal (AdjoinRoot q))
  constructor
  · intro hΓ
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hΓ
    have hQmin := hf.mem_toFinset.mp Q.property
    exact ⟨Q.val, hQmin.isPrime, hQmin, rfl⟩
  · rintro ⟨Q, hQprime, hQmin, rfl⟩
    refine Finset.mem_image.mpr ⟨⟨Q, hf.mem_toFinset.mpr hQmin⟩, Finset.mem_attach _ _, ?_⟩
    rfl
theorem rootGraphFamily_pure {n e : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal)
    (q : Polynomial (PrincipalCoordinateRing V H)) (hq : q.Monic)
    (v : Fin e → AdjoinRoot q) : AffineFamily.IsPure (rootGraphFamily V H q v) V.dimension := by
  intro Γ hΓ
  obtain ⟨Q, hQprime, hQ, rfl⟩ := (mem_rootGraphFamily V H q v Γ).mp hΓ
  letI : Q.IsPrime := hQprime
  exact ⟨kernelGraphVariety_irreducible (rootGraphMap V H q v Q),
    rootGraphVariety_dimension V H hH q hq v Q hQ⟩
theorem rootGraphFamily_dominant {n e : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal)
    (q : Polynomial (PrincipalCoordinateRing V H)) (hq : q.Monic)
    (v : Fin e → AdjoinRoot q) (z : Point n) (hz : z ∈ V.points)
    (hzH : MvPolynomial.eval z H ≠ 0) :
    ∀ Γ ∈ rootGraphFamily V H q v, ∃ d, joinPoints z d ∈ Γ.points := by
  intro Γ hΓ
  obtain ⟨Q, hQprime, hQ, rfl⟩ := (mem_rootGraphFamily V H q v Γ).mp hΓ
  letI : Q.IsPrime := hQprime
  exact rootGraphVariety_dominant V H hH q hq v Q hQ z hz hzH
theorem rootGraphFamily_root_coverage {n e : ℕ} (V : AffineVariety n) (H : Poly n)
    (q : Polynomial (PrincipalCoordinateRing V H)) (v : Fin e → AdjoinRoot q)
    (z : Point n) (hz : z ∈ V.points) (hzH : MvPolynomial.eval z H ≠ 0)
    (t : ℂ) (ht : q.eval₂ (principalCoordinatePoint V H z hz hzH) t = 0) :
    ∃ Γ ∈ rootGraphFamily V H q v,
      joinPoints z (fun i => AdjoinRoot.liftAlgHom q
        (principalCoordinatePoint V H z hz hzH) t ht (v i)) ∈ Γ.points := by
  obtain ⟨Q, hQprime, hQ, hp⟩ := rootGraphVariety_root_coverage V H q v z hz hzH t ht
  letI : Q.IsPrime := hQprime
  refine ⟨rootGraphVariety V H q v Q, ?_, hp⟩
  exact (mem_rootGraphFamily V H q v _).mpr ⟨Q, hQprime, hQ, rfl⟩
theorem rootGraphVariety_section_nonzero {n e : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal)
    (q : Polynomial (PrincipalCoordinateRing V H)) (hq : q.Monic)
    (v : Fin e → AdjoinRoot q) (Q : Ideal (AdjoinRoot q)) [Q.IsPrime]
    (hQ : Q ∈ minimalPrimes (AdjoinRoot q)) :
    MvPolynomial.rename (Fin.castAdd e) H ∉ (rootGraphVariety V H q v Q).ideal := by
  letI : IsDomain (PrincipalCoordinateRing V H) := principalCoordinateRing_isDomain V H hH
  have hinj := quotient_algebraMap_injective_of_under_eq_bot Q
    (monic_root_minimal_prime_under_eq_bot q hq Q hQ)
  intro hmem
  change rootGraphMap V H q v Q (MvPolynomial.rename (Fin.castAdd e) H) = 0 at hmem
  rw [rootGraphMap_base, ← map_zero (algebraMap (PrincipalCoordinateRing V H)
    (AdjoinRoot q ⧸ Q)), hinj.eq_iff] at hmem
  have hHmem : H ∈ RingHom.ker (principalCoordinateMap V H).toRingHom := hmem
  rw [principalCoordinateMap_ker V H hH] at hHmem
  exact hH hHmem
theorem map_ring_inverse_of_isUnit {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (r : R) (hr : IsUnit r) :
    f (Ring.inverse r) = Ring.inverse (f r) := by
  apply (hr.map f).mul_left_cancel
  rw [← map_mul, Ring.mul_inverse_cancel r hr, map_one,
    Ring.mul_inverse_cancel (f r) (hr.map f)]
def principalCarrierMap {n : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) : PrincipalCoordinateRing V H →ₐ[ℂ] CarrierField V :=
  IsLocalization.Away.liftAlgHom (Ideal.Quotient.mk V.ideal H)
    (f := IsScalarTower.toAlgHom ℂ (Poly n ⧸ V.ideal) (CarrierField V))
    (isUnit_iff_ne_zero.mpr (by
      intro h
      exact hH ((coordinateMap_eq_zero_iff V H).mp h)))
theorem principalCarrierMap_apply {n : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) (f : Poly n) :
    principalCarrierMap V H hH (principalCoordinateMap V H f) = coordinateMap V f := by
  simp only [principalCarrierMap, principalCoordinateMap, AlgHom.comp_apply,
    IsScalarTower.toAlgHom_apply, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq]
  rfl
theorem principalCarrierMap_injective {n : ℕ} (V : AffineVariety n) [V.ideal.IsPrime]
    (H : Poly n) (hH : H ∉ V.ideal) : Function.Injective (principalCarrierMap V H hH) := by
  have hlocal := IsLocalization.injective (PrincipalCoordinateRing V H)
    (powers_le_nonZeroDivisors_of_noZeroDivisors
      (show Ideal.Quotient.mk V.ideal H ≠ 0 from
        fun h => hH (Ideal.Quotient.eq_zero_iff_mem.mp h)))
  have hfrac := IsFractionRing.injective (Poly n ⧸ V.ideal) (CarrierField V)
  apply (IsLocalization.injective_iff_map_algebraMap_eq
    (Submonoid.powers (Ideal.Quotient.mk V.ideal H))
    (principalCarrierMap V H hH).toRingHom).mpr
  intro x y
  simp only [principalCarrierMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq,
    IsScalarTower.toAlgHom_apply]
  exact hlocal.eq_iff.trans hfrac.eq_iff.symm
theorem principalCoordinateMap_isUnit_of_dvd {n : ℕ} (V : AffineVariety n)
    (H δ : Poly n) (hδ : δ ∣ H) : IsUnit (principalCoordinateMap V H δ) := by
  exact IsLocalization.Away.isUnit_of_dvd (S := PrincipalCoordinateRing V H)
    (Ideal.Quotient.mk V.ideal H) (map_dvd (Ideal.Quotient.mk V.ideal) hδ)
namespace ParameterFraction
def localPolynomial {n D : ℕ} {V : AffineVariety n} (F : ParameterFraction V D) (H : Poly n) :
    Polynomial (PrincipalCoordinateRing V H) :=
  F.numerator.map (principalCoordinateMap V H).toRingHom *
    Polynomial.C (Ring.inverse (principalCoordinateMap V H F.denominator))
theorem map_localPolynomial {n D : ℕ} {V : AffineVariety n} [V.ideal.IsPrime]
    (F : ParameterFraction V D) (H : Poly n) (hH : H ∉ V.ideal)
    (hden : F.denominator ∣ H) :
    (F.localPolynomial H).map (principalCarrierMap V H hH).toRingHom = F.value := by
  have hunit := principalCoordinateMap_isUnit_of_dvd V H F.denominator hden
  have hcomp : (principalCarrierMap V H hH).toRingHom.comp
      (principalCoordinateMap V H).toRingHom = coordinateMap V :=
    RingHom.ext (principalCarrierMap_apply V H hH)
  have hinv : principalCarrierMap V H hH (Ring.inverse (principalCoordinateMap V H F.denominator)) =
      (coordinateMap V F.denominator)⁻¹ := by
    have hi := map_ring_inverse_of_isUnit (principalCarrierMap V H hH).toRingHom _ hunit
    change principalCarrierMap V H hH (Ring.inverse (principalCoordinateMap V H F.denominator)) =
      Ring.inverse (principalCarrierMap V H hH (principalCoordinateMap V H F.denominator)) at hi
    rwa [principalCarrierMap_apply, Ring.inverse_eq_inv] at hi
  rw [localPolynomial, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, hcomp]
  change F.numerator.map (coordinateMap V) *
    Polynomial.C (principalCarrierMap V H hH (Ring.inverse (principalCoordinateMap V H F.denominator))) = F.value
  rw [hinv]
  rfl
theorem localPolynomial_monic {n D : ℕ} {V : AffineVariety n} [V.ideal.IsPrime]
    (F : ParameterFraction V D) (H : Poly n) (hH : H ∉ V.ideal)
    (hden : F.denominator ∣ H) (hm : F.value.Monic) : (F.localPolynomial H).Monic := by
  apply Polynomial.monic_of_injective (principalCarrierMap_injective V H hH)
  rwa [F.map_localPolynomial H hH hden]
theorem localPolynomial_degree {n D : ℕ} {V : AffineVariety n} [V.ideal.IsPrime]
    (F : ParameterFraction V D) (H : Poly n) (hH : H ∉ V.ideal)
    (hden : F.denominator ∣ H) : (F.localPolynomial H).natDegree = F.value.natDegree := by
  rw [← F.map_localPolynomial H hH hden]
  exact (Polynomial.natDegree_map_eq_of_injective (principalCarrierMap_injective V H hH) _).symm
theorem localPolynomial_point {n D : ℕ} {V : AffineVariety n}
    (F : ParameterFraction V D) (H : Poly n) (hden : F.denominator ∣ H)
    (z : Point n) (hz : z ∈ V.points) (hzH : MvPolynomial.eval z H ≠ 0) :
    (F.localPolynomial H).map (principalCoordinatePoint V H z hz hzH).toRingHom =
      F.numerator.map (MvPolynomial.aeval z).toRingHom *
        Polynomial.C (MvPolynomial.aeval z F.denominator)⁻¹ := by
  have hunit := principalCoordinateMap_isUnit_of_dvd V H F.denominator hden
  have hcomp : (principalCoordinatePoint V H z hz hzH).toRingHom.comp
      (principalCoordinateMap V H).toRingHom = (MvPolynomial.aeval z).toRingHom :=
    RingHom.ext (principalCoordinatePoint_map V H z hz hzH)
  have hinv : principalCoordinatePoint V H z hz hzH (Ring.inverse (principalCoordinateMap V H F.denominator)) =
      (MvPolynomial.aeval z F.denominator)⁻¹ := by
    have hi := map_ring_inverse_of_isUnit (principalCoordinatePoint V H z hz hzH).toRingHom _ hunit
    change principalCoordinatePoint V H z hz hzH (Ring.inverse (principalCoordinateMap V H F.denominator)) =
      Ring.inverse (principalCoordinatePoint V H z hz hzH (principalCoordinateMap V H F.denominator)) at hi
    rwa [principalCoordinatePoint_map, Ring.inverse_eq_inv] at hi
  rw [localPolynomial, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map, hcomp]
  change F.numerator.map (MvPolynomial.aeval z).toRingHom *
    Polynomial.C (principalCoordinatePoint V H z hz hzH (Ring.inverse (principalCoordinateMap V H F.denominator))) = _
  rw [hinv]
end ParameterFraction
def rootEquationPolynomial {n e : ℕ} (R : Polynomial (Poly n)) (b : Fin e) : Poly (n + e) :=
  R.eval₂ (MvPolynomial.rename (Fin.castAdd e)).toRingHom (MvPolynomial.X (Fin.natAdd n b))
theorem eval_rootEquationPolynomial {n e : ℕ} (R : Polynomial (Poly n)) (b : Fin e)
    (w : Point (n + e)) :
    MvPolynomial.aeval w (rootEquationPolynomial R b) =
      R.eval₂ (MvPolynomial.aeval (firstPoint w)).toRingHom (secondPoint w b) := by
  change (MvPolynomial.aeval w).toRingHom (rootEquationPolynomial R b) = _
  rw [rootEquationPolynomial, Polynomial.hom_eval₂]
  have hcomp : (MvPolynomial.aeval (R := ℂ) w).toRingHom.comp
      (MvPolynomial.rename (R := ℂ) (Fin.castAdd e)).toRingHom =
      (MvPolynomial.aeval (R := ℂ) (firstPoint w)).toRingHom := by
    apply RingHom.ext
    intro f
    change MvPolynomial.aeval w (MvPolynomial.rename (Fin.castAdd e) f) =
      MvPolynomial.aeval (firstPoint w) f
    exact MvPolynomial.aeval_rename (Fin.castAdd e) w f
  rw [hcomp]
  have hcoord : (MvPolynomial.aeval (R := ℂ) w).toRingHom (MvPolynomial.X (Fin.natAdd n b)) = secondPoint w b := by
    change MvPolynomial.aeval w (MvPolynomial.X (Fin.natAdd n b)) = _
    rw [MvPolynomial.aeval_X]
    rfl
  rw [hcoord]
theorem rootGraphVariety_root_condition {n e : ℕ} (V : AffineVariety n) (H : Poly n)
    (q : Polynomial (PrincipalCoordinateRing V H)) (v : Fin e → AdjoinRoot q)
    (Q : Ideal (AdjoinRoot q)) [Q.IsPrime] (R : Polynomial (Poly n)) (b : Fin e)
    (hR : R.eval₂ ((algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)).comp
      (principalCoordinateMap V H).toRingHom) (v b) = 0)
    (w : Point (n + e)) (hw : w ∈ (rootGraphVariety V H q v Q).points) :
    R.eval₂ (MvPolynomial.aeval (firstPoint w)).toRingHom (secondPoint w b) = 0 := by
  have hcomp : (rootGraphMap V H q v Q).toRingHom.comp
      (MvPolynomial.rename (Fin.castAdd e)).toRingHom =
      (Ideal.Quotient.mk Q).comp ((algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)).comp
        (principalCoordinateMap V H).toRingHom) := by
    apply RingHom.ext
    intro f
    change rootGraphMap V H q v Q (MvPolynomial.rename (Fin.castAdd e) f) = _
    rw [rootGraphMap_base]
    rfl
  have hmem : rootEquationPolynomial R b ∈ (rootGraphVariety V H q v Q).ideal := by
    change (rootGraphMap V H q v Q).toRingHom (rootEquationPolynomial R b) = 0
    rw [rootEquationPolynomial, Polynomial.hom_eval₂, hcomp]
    have hcoord : (rootGraphMap V H q v Q).toRingHom (MvPolynomial.X (Fin.natAdd n b)) =
        Ideal.Quotient.mk Q (v b) := by
      change MvPolynomial.aeval _ (MvPolynomial.X (Fin.natAdd n b)) = _
      rw [MvPolynomial.aeval_X]
      simp only [Fin.addCases_right]
    rw [hcoord]
    rw [← Polynomial.hom_eval₂, hR, map_zero]
  have hx := hw _ hmem
  rwa [eval_rootEquationPolynomial] at hx
def graphEquationPolynomial {n e : ℕ} (δ B A : Poly n) (b i : Fin e) : Poly (n + e) :=
  MvPolynomial.rename (Fin.castAdd e) δ * MvPolynomial.X (Fin.natAdd n i) -
    MvPolynomial.rename (Fin.castAdd e) B -
      MvPolynomial.rename (Fin.castAdd e) A * MvPolynomial.X (Fin.natAdd n b)
theorem rootGraphVariety_graph_coordinate {n e : ℕ} (V : AffineVariety n) (H : Poly n)
    (q : Polynomial (PrincipalCoordinateRing V H)) (v : Fin e → AdjoinRoot q)
    (Q : Ideal (AdjoinRoot q)) [Q.IsPrime] (δ B A : Poly n) (b i : Fin e)
    (hv : algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q)
        (principalCoordinateMap V H δ) * v i =
      algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H B) +
        algebraMap (PrincipalCoordinateRing V H) (AdjoinRoot q) (principalCoordinateMap V H A) * v b)
    (w : Point (n + e)) (hw : w ∈ (rootGraphVariety V H q v Q).points) :
    MvPolynomial.aeval (firstPoint w) δ * secondPoint w i =
      MvPolynomial.aeval (firstPoint w) B +
        MvPolynomial.aeval (firstPoint w) A * secondPoint w b := by
  have hmem : graphEquationPolynomial δ B A b i ∈ (rootGraphVariety V H q v Q).ideal := by
    change rootGraphMap V H q v Q (graphEquationPolynomial δ B A b i) = 0
    have h := congrArg (Ideal.Quotient.mk Q) hv
    simp only [map_mul, map_add, Ideal.Quotient.mk_algebraMap] at h
    simp only [graphEquationPolynomial, map_sub, map_mul]
    simp only [rootGraphMap_base]
    simp only [rootGraphMap, MvPolynomial.aeval_X, Fin.addCases_right]
    linear_combination h
  have h := hw _ hmem
  simp only [graphEquationPolynomial, map_sub, map_mul, MvPolynomial.aeval_rename,
    MvPolynomial.aeval_X] at h
  change MvPolynomial.aeval (firstPoint w) δ * secondPoint w i -
    MvPolynomial.aeval (firstPoint w) B -
      MvPolynomial.aeval (firstPoint w) A * secondPoint w b = 0 at h
  linear_combination h
theorem graph_root_fiber_bound {n e : ℕ} (Γ : AffineVariety (n + e))
    (z : Point n) (δ : ℂ) (hδ : δ ≠ 0) (B A : Fin e → ℂ) (b : Fin e)
    (r : Polynomial ℂ) (hr : r ≠ 0)
    (hgraph : ∀ d, joinPoints z d ∈ Γ.points → ∀ i,
      δ * d i = B i + A i * d b)
    (hroot : ∀ d, joinPoints z d ∈ Γ.points → r.eval (d b) = 0) :
    {d : Point e | joinPoints z d ∈ Γ.points}.Finite ∧
      {d : Point e | joinPoints z d ∈ Γ.points}.ncard ≤ r.natDegree := by
  let F := {d : Point e | joinPoints z d ∈ Γ.points}
  let f : Point e → ℂ := fun d => d b
  have hfin := (complex_root_fiber r hr).1
  have hsubset : f '' F ⊆ {t : ℂ | r.eval t = 0} := by
    rintro t ⟨d, hd, rfl⟩
    exact hroot d hd
  have hinj : Set.InjOn f F := by
    intro d hd d' hd' heq
    funext i
    apply mul_left_cancel₀ hδ
    rw [hgraph d hd i, hgraph d' hd' i, show d b = d' b from heq]
  refine ⟨(hfin.subset hsubset).of_finite_image hinj, ?_⟩
  have hcard := (Set.ncard_le_ncard hsubset hfin).trans (complex_root_fiber r hr).2.1
  rwa [hinj.ncard_image] at hcard
end
end MBRec
end TrackB
end DistinctDistances
end
