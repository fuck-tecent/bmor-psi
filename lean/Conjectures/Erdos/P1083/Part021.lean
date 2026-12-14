import Mathlib
import Conjectures.Erdos.P1083.Part005

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackC.PartitionHolder
noncomputable section
open scoped BigOperators
open Classical
namespace DistinctDistances.TrackC
theorem partition_two_thirds_sum {α : Type*} (I : Finset α) (a b : α → ℝ)
    (p D n m r : ℝ) (hp : 0 ≤ p) (hD : 0 ≤ D) (hn : 0 ≤ n) (hm : 0 ≤ m) (hr : 0 < r)
    (ha : ∀ i ∈ I, 0 ≤ a i ∧ a i ≤ p*n/r^2)
    (hb : ∀ i ∈ I, 0 ≤ b i)
    (hI : (I.card:ℝ) ≤ p*r^2) (hsum : (∑ i ∈ I, b i) ≤ D*m*r) :
    (∑ i ∈ I, a i*(b i)^((2:ℝ)/3)) ≤
      (p*D^((2:ℝ)/3)*p^((1:ℝ)/3))*n*m^((2:ℝ)/3)/r^((2:ℝ)/3) := by
  have hs : (∑ i ∈ I, (b i)^((2:ℝ)/3)) ≤ (D*m*r)^((2:ℝ)/3)*(p*r^2)^((1:ℝ)/3) := by
    calc
      _ ≤ (∑ i ∈ I, b i)^((2:ℝ)/3)*(I.card:ℝ)^((1:ℝ)/3) := sum_two_thirds_le I b hb
      _ ≤ _ := by
        apply mul_le_mul
        · exact Real.rpow_le_rpow (Finset.sum_nonneg hb) hsum (by norm_num)
        · exact Real.rpow_le_rpow (Nat.cast_nonneg _) hI (by norm_num)
        · positivity
        · positivity
  have hrcube : (r^((2:ℝ)/3))^3 = r^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
    norm_num
  have hrroot : 0 < r^((2:ℝ)/3) := Real.rpow_pos_of_pos hr _
  calc
    _ ≤ ∑ i ∈ I, (p*n/r^2)*(b i)^((2:ℝ)/3) :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (ha i hi).2 (Real.rpow_nonneg (hb i hi) _))
    _ = (p*n/r^2)*(∑ i ∈ I, (b i)^((2:ℝ)/3)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (p*n/r^2)*((D*m*r)^((2:ℝ)/3)*(p*r^2)^((1:ℝ)/3)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (mul_nonneg hD hm) hr.le, Real.mul_rpow hD hm,
        Real.mul_rpow hp (sq_nonneg r)]
      have hsquare : (r^2)^((1:ℝ)/3) = r^((2:ℝ)/3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr.le]
        norm_num
      rw [hsquare, ← hrcube]
      field_simp [hrroot.ne']
      <;> ring
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.HomogeneousRotation
noncomputable section
open scoped BigOperators
open Classical
noncomputable section
namespace DistinctDistances.TrackC
def homRotationDenominator (a : ℝ) (w : E 3) : ℝ := a^2+w 0^2+w 1^2+w 2^2
theorem homRotationDenominator_nonneg (a : ℝ) (w : E 3) : 0 ≤ homRotationDenominator a w := by
  dsimp [homRotationDenominator]
  positivity
def homRotationNumerator (a : ℝ) (w : E 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a^2+w 0^2-w 1^2-w 2^2, 2*(w 0*w 1+a*w 2), 2*(w 0*w 2-a*w 1);
     2*(w 0*w 1-a*w 2), a^2-w 0^2+w 1^2-w 2^2, 2*(w 1*w 2+a*w 0);
     2*(w 0*w 2+a*w 1), 2*(w 1*w 2-a*w 0), a^2-w 0^2-w 1^2+w 2^2]
def homRotationMatrix (a : ℝ) (w : E 3) : Matrix (Fin 3) (Fin 3) ℝ := (homRotationDenominator a w)⁻¹ • homRotationNumerator a w
def homRationalRotationLinear (a : ℝ) (w : E 3) : E 3 →ₗ[ℝ] E 3 where
  toFun v := WithLp.toLp 2 (fun i => ∑ j : Fin 3,homRotationMatrix a w i j*v j)
  map_add' v u := by ext i;simp [mul_add,Finset.sum_add_distrib]
  map_smul' a v := by ext i;simp [Finset.mul_sum,mul_left_comm,mul_assoc]
set_option maxHeartbeats 2000000 in
theorem homRationalRotation_norm_sq (a : ℝ) (w v : E 3) (hd : 0 < homRotationDenominator a w) : ‖homRationalRotationLinear a w v‖^2 = ‖v‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ),PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ)]
  simp [homRationalRotationLinear,homRotationMatrix,homRotationNumerator,Fin.sum_univ_three,Real.norm_eq_abs,sq_abs]
  field_simp [ne_of_gt hd]
  dsimp [homRotationDenominator]
  ring
def homRationalRotationIsometry (a : ℝ) (w : E 3) (hd : 0 < homRotationDenominator a w) : E 3 →ₗᵢ[ℝ] E 3 :=
  { homRationalRotationLinear a w with
    norm_map' := by intro v;nlinarith [homRationalRotation_norm_sq a w v hd,norm_nonneg (homRationalRotationLinear a w v),norm_nonneg v] }
def homRationalRotation (a : ℝ) (w : E 3) (hd : 0 < homRotationDenominator a w) : E 3 ≃ₗᵢ[ℝ] E 3 :=
  LinearIsometryEquiv.ofSurjective (homRationalRotationIsometry a w hd)
    (LinearMap.surjective_of_injective (homRationalRotationIsometry a w hd).injective)
theorem homRotationNumerator_det (a : ℝ) (w : E 3) : Matrix.det (homRotationNumerator a w) = homRotationDenominator a w^3 := by
  simp [homRotationNumerator,Matrix.det_fin_three,homRotationDenominator]
  ring
theorem homRotationMatrix_det (a : ℝ) (w : E 3) (hd : 0 < homRotationDenominator a w) : Matrix.det (homRotationMatrix a w) = 1 := by
  rw [homRotationMatrix,Matrix.det_smul,homRotationNumerator_det]
  simp only [Fintype.card_fin]
  field_simp [ne_of_gt hd]
def homRotationStdBasis : Module.Basis (Fin 3) ℝ (E 3) := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
theorem homRationalRotation_toMatrix (a : ℝ) (w : E 3) :
    LinearMap.toMatrix homRotationStdBasis homRotationStdBasis (homRationalRotationLinear a w) = homRotationMatrix a w := by
  ext i j
  simp [LinearMap.toMatrix_apply,homRotationStdBasis,EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply,homRationalRotationLinear]
theorem homRationalRotation_det (a : ℝ) (w : E 3) (hd : 0 < homRotationDenominator a w) : LinearMap.det (homRationalRotation a w hd).toLinearEquiv.toLinearMap = 1 := by
  change LinearMap.det (homRationalRotationLinear a w) = 1
  rw [← LinearMap.det_toMatrix homRotationStdBasis,homRationalRotation_toMatrix,homRotationMatrix_det a w hd]
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.RotationDetWitness
noncomputable section
open scoped BigOperators
open Classical
noncomputable section
namespace DistinctDistances.TrackC
def coordinateEvenSigns (j : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  match j.val with
  | 0 => !![1,0,0;0,1,0;0,0,1]
  | 1 => !![1,0,0;0,-1,0;0,0,-1]
  | 2 => !![-1,0,0;0,1,0;0,0,-1]
  | _ => !![-1,0,0;0,-1,0;0,0,1]
def normalOuterMatrix (v : E 3) : Matrix (Fin 3) (Fin 3) ℝ := fun i j => v i*v j
set_option maxHeartbeats 2000000 in
theorem coordinate_rotation_det_sum (S : Matrix (Fin 3) (Fin 3) ℝ) (v : E 3) :
    (∑ j : Fin 4,Matrix.det (1+coordinateEvenSigns j*S+normalOuterMatrix v)) =
      4*(1+Matrix.det S+∑ i : Fin 3,v i^2) := by
  simp [coordinateEvenSigns,normalOuterMatrix,Matrix.det_fin_three,Matrix.mul_apply,
    Fin.sum_univ_four,Fin.sum_univ_three,Matrix.one_apply]
  ring
theorem coordinate_rotation_det_witness (S : Matrix (Fin 3) (Fin 3) ℝ)
    (hS : Matrix.det S = -1) (v : E 3) (hv : v ≠ 0) :
    ∃ j : Fin 4,Matrix.det (1+coordinateEvenSigns j*S+normalOuterMatrix v) ≠ 0 := by
  have hsumpos : (0:ℝ) < ∑ i : Fin 3,v i^2 := by
    have hi : ∃ i : Fin 3,v i ≠ 0 := by
      by_contra! h
      apply hv
      ext i
      exact h i
    obtain ⟨i,hi⟩ := hi
    have hsq : 0 < v i^2 := sq_pos_of_ne_zero hi
    exact hsq.trans_le (Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i))
  by_contra! hzero
  have h := coordinate_rotation_det_sum S v
  simp only [hzero,Finset.sum_const_zero,hS] at h
  linarith
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.RotationAvoidPolynomial
noncomputable section
open scoped BigOperators
open Classical
noncomputable section
namespace DistinctDistances.TrackC
def rotationParameterVector (u : Fin 4 → ℝ) : E 3 := WithLp.toLp 2 (fun i => u i.succ)
def rotationDenominatorPolynomial : Poly 4 :=
  MvPolynomial.X 0^2+MvPolynomial.X 1^2+MvPolynomial.X 2^2+MvPolynomial.X 3^2
def rotationNumeratorPolynomial : Matrix (Fin 3) (Fin 3) (Poly 4) :=
  let a := MvPolynomial.X (0:Fin 4)
  let w₀ := MvPolynomial.X (1:Fin 4)
  let w₁ := MvPolynomial.X (2:Fin 4)
  let w₂ := MvPolynomial.X (3:Fin 4)
  !![a^2+w₀^2-w₁^2-w₂^2,2*(w₀*w₁+a*w₂),2*(w₀*w₂-a*w₁);
     2*(w₀*w₁-a*w₂),a^2-w₀^2+w₁^2-w₂^2,2*(w₁*w₂+a*w₀);
     2*(w₀*w₂+a*w₁),2*(w₁*w₂-a*w₀),a^2-w₀^2-w₁^2+w₂^2]
def rotationNormalPolynomial (S : Matrix (Fin 3) (Fin 3) ℝ) (n : E 3) : Poly 4 :=
  Matrix.det (rotationDenominatorPolynomial • ((1+normalOuterMatrix n).map MvPolynomial.C)+
    rotationNumeratorPolynomial*S.map MvPolynomial.C)
set_option maxHeartbeats 2000000 in
theorem rotationNormalPolynomial_eval (S : Matrix (Fin 3) (Fin 3) ℝ) (n : E 3) (u : Fin 4 → ℝ) :
    MvPolynomial.eval u (rotationNormalPolynomial S n) =
      Matrix.det (homRotationDenominator (u 0) (rotationParameterVector u) • (1+normalOuterMatrix n)+
        homRotationNumerator (u 0) (rotationParameterVector u)*S) := by
  simp [rotationNormalPolynomial,rotationDenominatorPolynomial,rotationNumeratorPolynomial,
    rotationParameterVector,homRotationDenominator,homRotationNumerator,normalOuterMatrix,
    Matrix.det_fin_three,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_three,Matrix.one_apply]
  ring
set_option maxHeartbeats 2000000 in
theorem rotationNormalPolynomial_basis (S : Matrix (Fin 3) (Fin 3) ℝ) (n : E 3) (j : Fin 4) :
    MvPolynomial.eval (Pi.single j (1:ℝ)) (rotationNormalPolynomial S n) =
      Matrix.det (1+coordinateEvenSigns j*S+normalOuterMatrix n) := by
  rw [rotationNormalPolynomial_eval]
  have hD : homRotationDenominator ((Pi.single j (1:ℝ) : Fin 4 → ℝ) 0) (rotationParameterVector (Pi.single j 1)) = 1 := by
    fin_cases j <;> simp [homRotationDenominator,rotationParameterVector]
  have hM : homRotationNumerator ((Pi.single j (1:ℝ) : Fin 4 → ℝ) 0) (rotationParameterVector (Pi.single j 1)) = coordinateEvenSigns j := by
    ext i k
    fin_cases j <;> fin_cases i <;> fin_cases k
    all_goals simp [homRotationNumerator,rotationParameterVector,coordinateEvenSigns]
  rw [hD,hM,one_smul]
  congr 1
  abel
theorem rotationNormalPolynomial_ne_zero (S : Matrix (Fin 3) (Fin 3) ℝ)
    (hS : Matrix.det S = -1) (n : E 3) (hn : n ≠ 0) : rotationNormalPolynomial S n ≠ 0 := by
  obtain ⟨j,hj⟩ := coordinate_rotation_det_witness S hS n hn
  intro hz
  have h := rotationNormalPolynomial_basis S n j
  rw [hz,map_zero] at h
  exact hj h.symm
set_option maxHeartbeats 2000000 in
theorem rotationNormalPolynomial_certificate (S : Matrix (Fin 3) (Fin 3) ℝ) (n : E 3) (u : Fin 4 → ℝ)
    (hD : homRotationDenominator (u 0) (rotationParameterVector u) ≠ 0)
    (hP : MvPolynomial.eval u (rotationNormalPolynomial S n) ≠ 0) :
    Matrix.det (1+homRotationMatrix (u 0) (rotationParameterVector u)*S+normalOuterMatrix n) ≠ 0 := by
  intro hz
  have heq : homRotationDenominator (u 0) (rotationParameterVector u) • (1+normalOuterMatrix n)+
      homRotationNumerator (u 0) (rotationParameterVector u)*S =
      homRotationDenominator (u 0) (rotationParameterVector u) •
        (1+homRotationMatrix (u 0) (rotationParameterVector u)*S+normalOuterMatrix n) := by
    ext i j
    simp [homRotationMatrix,Matrix.mul_apply,Fin.sum_univ_three]
    field_simp [hD]
    ring
  apply hP
  rw [rotationNormalPolynomial_eval,heq,Matrix.det_smul,hz,mul_zero]
theorem finite_rotation_normal_certificates {ι : Type*} (I : Finset ι)
    (S : ι → Matrix (Fin 3) (Fin 3) ℝ) (N : ι → Finset (E 3))
    (hS : ∀ i ∈ I,Matrix.det (S i) = -1) (hN : ∀ i ∈ I,∀ n ∈ N i,n ≠ 0) :
    ∃ u : Fin 4 → ℝ,0 < homRotationDenominator (u 0) (rotationParameterVector u) ∧
      ∀ i ∈ I,∀ n ∈ N i,
        Matrix.det (1+homRotationMatrix (u 0) (rotationParameterVector u)*S i+normalOuterMatrix n) ≠ 0 := by
  have hDen : rotationDenominatorPolynomial ≠ 0 := by
    intro hz
    have h := congrArg (MvPolynomial.eval (Pi.single (0:Fin 4) (1:ℝ))) hz
    norm_num [rotationDenominatorPolynomial] at h
  let P := rotationDenominatorPolynomial*(∏ i ∈ I,∏ n ∈ N i,rotationNormalPolynomial (S i) n)
  have hP : P ≠ 0 := mul_ne_zero hDen (Finset.prod_ne_zero_iff.mpr (fun i hi =>
    Finset.prod_ne_zero_iff.mpr (fun n hn => rotationNormalPolynomial_ne_zero (S i) (hS i hi) n (hN i hi n hn))))
  have hex : ∃ u : Fin 4 → ℝ,MvPolynomial.eval u P ≠ 0 := by
    by_contra! hzero
    apply hP
    apply MvPolynomial.funext
    intro u
    simpa using hzero u
  obtain ⟨u,hu⟩ := hex
  change MvPolynomial.eval u (rotationDenominatorPolynomial*(∏ i ∈ I,∏ n ∈ N i,rotationNormalPolynomial (S i) n)) ≠ 0 at hu
  rw [map_mul,map_prod] at hu
  obtain ⟨hDu,hProd⟩ := mul_ne_zero_iff.mp hu
  have hD : homRotationDenominator (u 0) (rotationParameterVector u) ≠ 0 := by
    simpa [rotationDenominatorPolynomial,homRotationDenominator,rotationParameterVector] using hDu
  refine ⟨u,lt_of_le_of_ne (homRotationDenominator_nonneg _ _) hD.symm,?_⟩
  intro i hi n hn
  have hp := Finset.prod_ne_zero_iff.mp hProd i hi
  rw [map_prod] at hp
  exact rotationNormalPolynomial_certificate (S i) n u hD (Finset.prod_ne_zero_iff.mp hp n hn)
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.RotationAxisCertificate
noncomputable section
open scoped BigOperators
open Classical
noncomputable section
namespace DistinctDistances.TrackC
def spatialIsometryMatrix (S : E 3 ≃ₗᵢ[ℝ] E 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix homRotationStdBasis homRotationStdBasis S.toLinearMap
theorem spatialIsometryMatrix_orthogonal (S : E 3 ≃ₗᵢ[ℝ] E 3) :
    (spatialIsometryMatrix S).transpose*spatialIsometryMatrix S = 1 := by
  ext i j
  have h := S.inner_map_map (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial] at h
  simp only [spatialIsometryMatrix,Matrix.mul_apply,Matrix.transpose_apply]
  simp [LinearMap.toMatrix_apply,homRotationStdBasis,EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply,Matrix.one_apply]
  simpa [PiLp.single_apply,mul_comm,eq_comm] using h
theorem reversing_matrix_add_one_det_zero (A : Matrix (Fin 3) (Fin 3) ℝ)
    (hA : A.transpose*A = 1) (hdet : Matrix.det A = -1) : Matrix.det (1+A) = 0 := by
  have hrow : A*A.transpose = 1 := (mul_eq_one_comm).mp hA
  have hprod : A*(1+A.transpose) = 1+A := by rw [Matrix.mul_add,Matrix.mul_one,hrow];abel
  have h := congrArg Matrix.det hprod
  rw [Matrix.det_mul,hdet] at h
  have ht : Matrix.det (1+A.transpose) = Matrix.det (1+A) := by
    have ht : (1+A).transpose = 1+A.transpose := by ext i j;simp [Matrix.transpose_apply,Matrix.one_apply,eq_comm]
    rw [← ht,Matrix.det_transpose]
  rw [ht] at h
  linarith
def spatialNormalFunctional (n : E 3) : E 3 →ₗ[ℝ] ℝ := (innerSL ℝ n).toLinearMap
def spatialAxisPerturbation (S : E 3 ≃ₗᵢ[ℝ] E 3) (n : E 3) : E 3 →ₗ[ℝ] E 3 :=
  S.toLinearMap+(LinearMap.id : E 3 →ₗ[ℝ] E 3)+(spatialNormalFunctional n).smulRight n
theorem spatialAxisPerturbation_toMatrix (S : E 3 ≃ₗᵢ[ℝ] E 3) (n : E 3) :
    LinearMap.toMatrix homRotationStdBasis homRotationStdBasis (spatialAxisPerturbation S n) =
      1+spatialIsometryMatrix S+normalOuterMatrix n := by
  ext i j
  simp [spatialAxisPerturbation,spatialIsometryMatrix,LinearMap.toMatrix_apply,
    homRotationStdBasis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,
    spatialNormalFunctional,normalOuterMatrix,PiLp.inner_apply,Matrix.one_apply,mul_comm]
  ring
theorem reversing_axis_certificate (S : E 3 ≃ₗᵢ[ℝ] E 3) (hS : LinearMap.det S.toLinearMap = -1)
    (n : E 3) (hM : Matrix.det (1+spatialIsometryMatrix S+normalOuterMatrix n) ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (S.toLinearMap+(LinearMap.id : E 3 →ₗ[ℝ] E 3))) = 1 ∧
      LinearMap.ker (S.toLinearMap+(LinearMap.id : E 3 →ₗ[ℝ] E 3)) ⊓ LinearMap.ker (spatialNormalFunctional n) = ⊥ := by
  let A := LinearMap.ker (S.toLinearMap+(LinearMap.id : E 3 →ₗ[ℝ] E 3))
  let N := spatialNormalFunctional n
  have hMatS : Matrix.det (spatialIsometryMatrix S) = -1 :=
    (LinearMap.det_toMatrix homRotationStdBasis S.toLinearMap).trans hS
  have hzero : LinearMap.det (S.toLinearMap+(LinearMap.id : E 3 →ₗ[ℝ] E 3)) = 0 := by
    rw [← LinearMap.det_toMatrix homRotationStdBasis,map_add,LinearMap.toMatrix_id]
    simpa [spatialIsometryMatrix,add_comm] using
      reversing_matrix_add_one_det_zero _ (spatialIsometryMatrix_orthogonal S) hMatS
  have hAne : A ≠ ⊥ := LinearMap.det_eq_zero_iff_ker_ne_bot.mp hzero
  have hPert : LinearMap.det (spatialAxisPerturbation S n) ≠ 0 := by
    rw [← LinearMap.det_toMatrix homRotationStdBasis,spatialAxisPerturbation_toMatrix]
    exact hM
  have hKpert : LinearMap.ker (spatialAxisPerturbation S n) = ⊥ := by
    by_contra hn
    exact hPert (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)
  have hinj : Function.Injective (spatialAxisPerturbation S n) := LinearMap.ker_eq_bot.mp hKpert
  have hInf : A ⊓ LinearMap.ker N = ⊥ := by
    apply le_antisymm _ bot_le
    intro v hv
    change v = 0
    have hA : (S.toLinearMap+(LinearMap.id : E 3 →ₗ[ℝ] E 3)) v = 0 := hv.1
    have hN : N v = 0 := hv.2
    apply hinj
    rw [map_zero]
    change (S.toLinearMap+(LinearMap.id : E 3 →ₗ[ℝ] E 3)) v+N v • n = 0
    rw [hA,hN,zero_smul,add_zero]
  have hNinj : Function.Injective (N.domRestrict A) := by
    intro x y hxy
    apply Subtype.ext
    have hz : (x:E 3)-(y:E 3) ∈ A ⊓ LinearMap.ker N := by
      refine ⟨A.sub_mem x.property y.property,?_⟩
      change N ((x:E 3)-(y:E 3)) = 0
      rw [map_sub]
      change N x-N y = 0
      exact sub_eq_zero.mpr hxy
    rw [hInf] at hz
    exact sub_eq_zero.mp (by simpa using hz)
  have hupper : Module.finrank ℝ A ≤ 1 := by
    have h := LinearMap.finrank_le_finrank_of_injective hNinj
    simpa using h
  have hlower : 1 ≤ Module.finrank ℝ A := Submodule.one_le_finrank_iff.mpr hAne
  refine ⟨?_,hInf⟩
  change Module.finrank ℝ A = 1
  omega
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.FiniteSpatialRotation
noncomputable section
open Classical
noncomputable section
namespace DistinctDistances.TrackC
theorem finite_spatial_rotation_normals {ι : Type*} (I : Finset ι)
    (S : ι → E 3 ≃ₗᵢ[ℝ] E 3) (N : ι → Finset (E 3))
    (hS : ∀ i ∈ I,LinearMap.det (S i).toLinearMap = -1)
    (hN : ∀ i ∈ I,∀ n ∈ N i,n ≠ 0) (hne : ∀ i ∈ I,(N i).Nonempty) :
    ∃ R : E 3 ≃ₗᵢ[ℝ] E 3,LinearMap.det R.toLinearMap = 1 ∧
      ∀ i ∈ I,Module.finrank ℝ (LinearMap.ker (((S i).trans R).toLinearMap+LinearMap.id)) = 1 ∧
        ∀ n ∈ N i,LinearMap.ker (((S i).trans R).toLinearMap+LinearMap.id) ⊓
          LinearMap.ker (spatialNormalFunctional n) = ⊥ := by
  obtain ⟨u,hD,hcert⟩ := finite_rotation_normal_certificates I (fun i => spatialIsometryMatrix (S i)) N
    (fun i hi => (LinearMap.det_toMatrix homRotationStdBasis (S i).toLinearMap).trans (hS i hi)) hN
  let R := homRationalRotation (u 0) (rotationParameterVector u) hD
  have hR : LinearMap.det R.toLinearMap = 1 := homRationalRotation_det _ _ hD
  have hmat : ∀ i,spatialIsometryMatrix ((S i).trans R) =
      homRotationMatrix (u 0) (rotationParameterVector u)*spatialIsometryMatrix (S i) := by
    intro i
    change LinearMap.toMatrix homRotationStdBasis homRotationStdBasis
      ((homRationalRotationLinear (u 0) (rotationParameterVector u)).comp (S i).toLinearMap) = _
    rw [LinearMap.toMatrix_comp homRotationStdBasis homRotationStdBasis homRotationStdBasis,homRationalRotation_toMatrix]
    rfl
  refine ⟨R,hR,?_⟩
  intro i hi
  have hSi : LinearMap.det ((S i).trans R).toLinearMap = -1 := by
    change LinearMap.det (R.toLinearMap.comp (S i).toLinearMap) = -1
    rw [LinearMap.det_comp,hR,hS i hi,one_mul]
  have hc : ∀ n ∈ N i,
      Module.finrank ℝ (LinearMap.ker (((S i).trans R).toLinearMap+LinearMap.id)) = 1 ∧
      LinearMap.ker (((S i).trans R).toLinearMap+LinearMap.id) ⊓ LinearMap.ker (spatialNormalFunctional n) = ⊥ := by
    intro n hn
    apply reversing_axis_certificate ((S i).trans R) hSi n
    rw [hmat]
    exact hcert i hi n hn
  obtain ⟨n,hn⟩ := hne i hi
  exact ⟨(hc n hn).1,fun n hn => (hc n hn).2⟩
theorem triple_direction_normal (x y z : E 3) :
    ∃ n : E 3,n ≠ 0 ∧ vectorSpan ℝ ({x,y,z}:Set (E 3)) ≤ LinearMap.ker (spatialNormalFunctional n) := by
  let V := vectorSpan ℝ ({x,y,z}:Set (E 3))
  have hdim : Module.finrank ℝ V ≤ 2 := by
    have h := finrank_vectorSpan_range_le ℝ (![x,y,z]:Fin 3 → E 3) (by norm_num : Fintype.card (Fin 3) = 2+1)
    have hr : Set.range (![x,y,z]:Fin 3 → E 3) = ({x,y,z}:Set (E 3)) := by
      ext a
      constructor
      · rintro ⟨i,rfl⟩
        fin_cases i <;> simp
      · simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
        rintro (rfl | rfl | rfl)
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
        · exact ⟨2,rfl⟩
    rw [hr] at h
    exact h
  have hOrth : Vᗮ ≠ ⊥ := by
    intro hz
    have h := V.finrank_add_finrank_orthogonal
    rw [hz] at h
    have hE3 : Module.finrank ℝ (E 3) = 3 := by simp [E]
    rw [hE3] at h
    norm_num at h
    omega
  have hex : ∃ n ∈ Vᗮ,n ≠ 0 := by
    by_contra! hz
    apply hOrth
    apply le_antisymm _ bot_le
    intro n hn
    change n = 0
    exact hz n hn
  obtain ⟨n,hn,hn0⟩ := hex
  refine ⟨n,hn0,?_⟩
  intro v hv
  change inner ℝ n v = 0
  exact (V.mem_orthogonal' n).mp hn v hv
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.CanonicalNullFlat
noncomputable section
open scoped BigOperators
open Classical
noncomputable section
namespace DistinctDistances.TrackC
def canonicalMotionLinear (s : ℝ) : E 3 →ₗ[ℝ] E 6 where
  toFun u := WithLp.toLp 2 ![u 1,-u 0,0,s*u 0,s*u 1,u 2]
  map_add' u v := by ext i;fin_cases i <;> simp [mul_add] <;> ring
  map_smul' a u := by ext i;fin_cases i <;> simp [mul_comm,mul_left_comm,mul_assoc]
def canonicalMotionParameter (s ω d₀ d₁ : ℝ) : E 3 →ᵃ[ℝ] E 6 where
  toFun u := WithLp.toLp 2 ![u 1,-u 0,ω,d₀+s*u 0,d₁+s*u 1,u 2]
  linear := canonicalMotionLinear s
  map_vadd' u v := by ext i;fin_cases i <;> simp [canonicalMotionLinear,mul_add] <;> ring
theorem canonicalMotionLinear_injective (s : ℝ) : Function.Injective (canonicalMotionLinear s) := by
  intro u v huv
  have h₀ := congrArg (fun z : E 6 => z 1) huv
  have h₁ := congrArg (fun z : E 6 => z 0) huv
  have h₂ := congrArg (fun z : E 6 => z 5) huv
  simp [canonicalMotionLinear] at h₀ h₁ h₂
  ext i
  fin_cases i <;> assumption
theorem canonicalMotionParameter_injective (s ω d₀ d₁ : ℝ) : Function.Injective (canonicalMotionParameter s ω d₀ d₁) := by
  exact (canonicalMotionParameter s ω d₀ d₁).linear_injective_iff.mp (canonicalMotionLinear_injective s)
theorem canonical_motion_null_flat (s ω d₀ d₁ : ℝ) :
    ∃ G : Flat 6 3,(G.1:Set (E 6)) = Set.range (canonicalMotionParameter s ω d₀ d₁) ∧
      ∀ z ∈ G.1.direction,(∑ i : Fin 3,z (i.castAdd 3)*z (i.natAdd 3)) = 0 := by
  let φ := canonicalMotionParameter s ω d₀ d₁
  let G := (⊤:AffineSubspace ℝ (E 3)).map φ
  have hGne : (G:Set (E 6)).Nonempty := ⟨φ 0,Set.mem_image_of_mem φ (by simp)⟩
  have hdim : Module.finrank ℝ G.direction = 3 := by
    rw [AffineSubspace.map_direction,AffineSubspace.direction_top,Submodule.map_top]
    exact (LinearMap.finrank_range_of_inj (canonicalMotionLinear_injective s)).trans (by simp [E])
  refine ⟨⟨G,hGne,hdim⟩,?_,?_⟩
  · change φ '' (Set.univ:Set (E 3)) = Set.range φ
    exact Set.image_univ
  · intro z hz
    change z ∈ G.direction at hz
    rw [AffineSubspace.map_direction,AffineSubspace.direction_top,Submodule.map_top] at hz
    obtain ⟨u,rfl⟩ := hz
    simp [φ,canonicalMotionParameter,canonicalMotionLinear,Fin.sum_univ_three]
    ring
theorem canonical_motion_pair_equation (s ω d₀ d₁ : ℝ) (v b u : E 3)
    (hV : v 2 = s) (hB₀ : b 0 = d₀-ω*v 1) (hB₁ : b 1 = d₁+ω*v 0) :
    let z := canonicalMotionParameter s ω d₀ d₁ u
    (b 0 = z 1*v 2-z 2*v 1+z 3 ∧
      b 1 = z 2*v 0-z 0*v 2+z 4 ∧
      b 2 = z 0*v 1-z 1*v 0+z 5) ↔ u 2+u 0*v 0+u 1*v 1 = b 2 := by
  dsimp [canonicalMotionParameter]
  rw [hV,hB₀,hB₁]
  constructor <;> intro h
  · nlinarith [h.2.2]
  · refine ⟨by ring,by ring,?_⟩
    nlinarith
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.ArrangementCounting
noncomputable section
open Classical
namespace DistinctDistances.TrackC
theorem arrangement_rich_members {α β : Type*} (A : Finset α) (B : Finset β)
    (e : α → β → Prop) (ℓ c : ℝ) (hℓ : 0 < ℓ) (hc : 0 < c) (hc1 : c ≤ 1)
    (hA : c*ℓ^2 ≤ (A.card : ℝ)) (hB : (B.card : ℝ) ≤ 2*ℓ)
    (hleft : ∀ a ∈ A, 2 ≤ (B.filter (e a)).card)
    (hright : ∀ b ∈ B, ((A.filter (fun a => e a b)).card : ℝ) ≤ 2*ℓ) :
    ∃ B' : Finset β, B' ⊆ B ∧ c*ℓ/4 ≤ (B'.card : ℝ) ∧
      ∀ b ∈ B', c*ℓ/4 ≤ ((A.filter (fun a => e a b)).card : ℝ) := by
  classical
  let deg : β → ℝ := fun b => ((A.filter (fun a => e a b)).card : ℝ)
  let rich : β → Prop := fun b => c*ℓ/4 ≤ deg b
  let B' : Finset β := B.filter rich
  have hmass_lower : 2*c*ℓ^2 ≤ relationMass A B e := by
    have hsum_lower : 2*(A.card : ℝ) ≤
        ∑ a ∈ A, ((B.filter (e a)).card : ℝ) := by
      calc
        2*(A.card : ℝ) = ∑ a ∈ A, (2 : ℝ) := by simp [mul_comm]
        _ ≤ ∑ a ∈ A, ((B.filter (e a)).card : ℝ) :=
          Finset.sum_le_sum (fun a ha => by exact_mod_cast hleft a ha)
    rw [relationMass_sum_card]
    nlinarith [hA, hsum_lower]
  have hmass_as_degrees : relationMass A B e = ∑ b ∈ B, deg b := by
    rw [relationMass_swap, relationMass_sum_card]
  have hsplit : (∑ b ∈ B, deg b) =
      (∑ b ∈ B.filter rich, deg b) +
      (∑ b ∈ B.filter (fun b => ¬ rich b), deg b) := by
    exact (Finset.sum_filter_add_sum_filter_not B rich deg).symm
  have hrich_upper : (∑ b ∈ B.filter rich, deg b) ≤
      (2*ℓ) * ((B.filter rich).card : ℝ) := by
    calc
      (∑ b ∈ B.filter rich, deg b) ≤
          ∑ b ∈ B.filter rich, (2*ℓ : ℝ) :=
        Finset.sum_le_sum (fun b hb => hright b (Finset.mem_filter.mp hb).1)
      _ = (2*ℓ) * ((B.filter rich).card : ℝ) := by simp [mul_comm]
  have hpoor_upper : (∑ b ∈ B.filter (fun b => ¬ rich b), deg b) ≤
      (c*ℓ/4) * ((B.filter (fun b => ¬ rich b)).card : ℝ) := by
    calc
      (∑ b ∈ B.filter (fun b => ¬ rich b), deg b) ≤
          ∑ b ∈ B.filter (fun b => ¬ rich b), (c*ℓ/4 : ℝ) :=
        Finset.sum_le_sum (fun b hb => by
          have hnot : ¬ c*ℓ/4 ≤ deg b := Finset.mem_filter.mp hb |>.2
          exact le_of_lt (lt_of_not_ge hnot))
      _ = (c*ℓ/4) * ((B.filter (fun b => ¬ rich b)).card : ℝ) := by
        simp [mul_comm]
  have hpoor_card : ((B.filter (fun b => ¬ rich b)).card : ℝ) ≤ 2*ℓ := by
    calc
      ((B.filter (fun b => ¬ rich b)).card : ℝ) ≤ (B.card : ℝ) := by
        exact_mod_cast (Finset.card_filter_le B (fun b => ¬ rich b))
      _ ≤ 2*ℓ := hB
  have hpoor_mass : (∑ b ∈ B.filter (fun b => ¬ rich b), deg b) ≤
      c*ℓ^2/2 := by
    have hmul := mul_le_mul_of_nonneg_left hpoor_card (by positivity : 0 ≤ c*ℓ/4)
    have hupper := hpoor_upper.trans hmul
    nlinarith
  have hcount : c*ℓ/4 ≤ ((B.filter rich).card : ℝ) := by
    have hmass_rich : 2*c*ℓ^2 ≤
        (2*ℓ) * ((B.filter rich).card : ℝ) + c*ℓ^2/2 := by
      calc
        2*c*ℓ^2 ≤ relationMass A B e := hmass_lower
        _ = (∑ b ∈ B.filter rich, deg b) +
            (∑ b ∈ B.filter (fun b => ¬ rich b), deg b) := by
          rw [hmass_as_degrees, hsplit]
        _ ≤ (2*ℓ) * ((B.filter rich).card : ℝ) + c*ℓ^2/2 :=
          (add_le_add) hrich_upper hpoor_mass
    by_contra hnot
    have hsmall : ((B.filter rich).card : ℝ) < c*ℓ/4 := lt_of_not_ge hnot
    have hstrict := mul_lt_mul_of_pos_left hsmall (by positivity : 0 < 2*ℓ)
    nlinarith [hmass_rich]
  refine ⟨B', ?_, ?_, ?_⟩
  · exact Finset.filter_subset _ _
  · simpa [B', rich] using hcount
  · intro b hb
    simpa [B', rich, deg] using (Finset.mem_filter.mp hb).2
end DistinctDistances.TrackC
end

-- DistinctDistances.TrackC.MCBeckAux
noncomputable section
open scoped BigOperators
open Classical
noncomputable section
namespace DistinctDistances.TrackC
theorem beck_pair_sum {α β : Type*} (X : Finset α) (L : Finset β)
    (e : α → β → Prop)
    (hpair : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      ∃! l, l ∈ L ∧ e x l ∧ e y l) :
    (∑ l ∈ L, (((X.filter (fun x => e x l)).card : ℝ) ^ 2 -
      (X.filter (fun x => e x l)).card)) = (X.card : ℝ) ^ 2 - X.card := by
  classical
  have hrow (p : α × α) (hp : p ∈ X.offDiag) :
      (L.filter (fun l => e p.1 l ∧ e p.2 l)).card = 1 := by
    obtain ⟨hx, hy, hne⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨l, hl, huniq⟩ := hpair p.1 hx p.2 hy hne
    apply Finset.card_eq_one.mpr
    refine ⟨l, ?_⟩
    ext l'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro h
      exact huniq l' ⟨h.1, h.2.1, h.2.2⟩
    · rintro rfl
      exact ⟨hl.1, hl.2⟩
  have hfib (l : β) :
      X.offDiag.filter (fun p => e p.1 l ∧ e p.2 l) =
      (X.filter (fun x => e x l)).offDiag := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_offDiag]
    tauto
  have hnat : (∑ l ∈ L, (X.filter (fun x => e x l)).offDiag.card) = X.offDiag.card := by
    calc
      _ = ∑ l ∈ L, (X.offDiag.filter (fun p => e p.1 l ∧ e p.2 l)).card :=
        Finset.sum_congr rfl (fun l _ => congrArg Finset.card (hfib l).symm)
      _ = ∑ p ∈ X.offDiag, (L.filter (fun l => e p.1 l ∧ e p.2 l)).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
      _ = ∑ _p ∈ X.offDiag, 1 := Finset.sum_congr rfl hrow
      _ = _ := by simp
  have hcast (n : ℕ) : ((n * n - n : ℕ) : ℝ) = (n : ℝ)^2 - n := by
    rw [Nat.cast_sub (Nat.le_mul_self n)]
    simp [pow_two]
  have hreal := congrArg (Nat.cast : ℕ → ℝ) hnat
  push_cast at hreal
  simpa only [Finset.offDiag_card, hcast] using hreal
theorem beck_degree_le {α β : Type*} (X : Finset α) (L : Finset β)
    (e : α → β → Prop)
    (hline : ∀ l ∈ L, 2 ≤ (X.filter (fun x => e x l)).card)
    (huniq : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ l ∈ L, ∀ l' ∈ L,
      e x l → e y l → e x l' → e y l' → l = l')
    (x : α) (hx : x ∈ X) : (L.filter (e x)).card ≤ X.card := by
  classical
  let B := L.filter (e x)
  have hex (l : {l : β // l ∈ B}) : ∃ y ∈ X, y ≠ x ∧ e y l.1 := by
    have hl := Finset.mem_filter.mp l.2
    obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp
      (show 1 < (X.filter (fun y => e y l.1)).card from lt_of_lt_of_le (by decide) (hline l.1 hl.1))
    by_cases hax : a = x
    · exact ⟨b, (Finset.mem_filter.mp hb).1, by aesop, (Finset.mem_filter.mp hb).2⟩
    · exact ⟨a, (Finset.mem_filter.mp ha).1, hax, (Finset.mem_filter.mp ha).2⟩
  let f (l : {l : β // l ∈ B}) : α := Classical.choose (hex l)
  have hf (l : {l : β // l ∈ B}) : f l ∈ X ∧ f l ≠ x ∧ e (f l) l.1 :=
    Classical.choose_spec (hex l)
  have hinj : Function.Injective f := by
    intro l l' heq
    apply Subtype.ext
    have hl := Finset.mem_filter.mp l.2
    have hl' := Finset.mem_filter.mp l'.2
    exact huniq x hx (f l) (hf l).1 (hf l).2.1.symm l.1 hl.1 l'.1 hl'.1
      hl.2 (hf l).2.2 hl'.2 (by simpa only [heq] using (hf l').2.2)
  calc
    _ = (B.attach.image f).card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    _ ≤ X.card := Finset.card_le_card (by
      intro y hy
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hy
      exact (hf l).1)
theorem beck_square_layers (K M r : ℕ) (hr : r ≤ M) :
    (r : ℝ)^2 ≤ (K : ℝ)^2 +
      ∑ k ∈ Finset.Icc (K + 1) M, if k ≤ r then 2 * (k : ℝ) else 0 := by
  classical
  induction M generalizing r with
  | zero =>
    have hr0 : r = 0 := by omega
    subst r
    simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0)]
    have he : Finset.Icc (K+1) 0 = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
    rw [he, Finset.sum_empty, add_zero]
    positivity
  | succ M ih =>
    by_cases hKM : K + 1 ≤ M + 1
    · rw [Finset.sum_Icc_succ_top hKM]
      by_cases hrM : r ≤ M
      · have hh := ih r hrM
        have hnot : ¬ M + 1 ≤ r := by omega
        simp only [hnot, ↓reduceIte, add_zero]
        exact hh
      · have hrEq : r = M + 1 := by omega
        subst r
        have hprev := ih (r := M) (by omega)
        have hsum : (∑ k ∈ Finset.Icc (K + 1) M, if k ≤ M then 2 * (k : ℝ) else 0) =
            ∑ k ∈ Finset.Icc (K + 1) M, if k ≤ M + 1 then 2 * (k : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro k hk
          have hkM := (Finset.mem_Icc.mp hk).2
          simp [hkM, show k ≤ M+1 by omega]
        rw [hsum] at hprev
        simp only [le_refl, ↓reduceIte, Nat.cast_add, Nat.cast_one]
        nlinarith
    · have hrK : r ≤ K := by omega
      have hrr : (r : ℝ) ≤ K := Nat.cast_le.mpr hrK
      have hemp : Finset.Icc (K+1) (M+1) = ∅ := Finset.Icc_eq_empty_of_lt (by omega)
      rw [hemp, Finset.sum_empty, add_zero]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hrr _
theorem beck_reciprocal_tail (K M : ℕ) (hK : 1 ≤ K) :
    (∑ k ∈ Finset.Icc (K + 1) M, 1 / (k : ℝ)^2) ≤ 1 / (K : ℝ) := by
  classical
  have hstrong : ∀ M, K ≤ M →
      (∑ k ∈ Finset.Icc (K+1) M, 1 / (k : ℝ)^2) ≤ 1 / (K : ℝ) - 1 / (M : ℝ) := by
    intro M hKM
    induction M, hKM using Nat.le_induction with
    | base => simp
    | succ M hKM ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
      have hstep : 1 / ((M+1 : ℕ) : ℝ)^2 ≤ 1 / (M : ℝ) - 1 / ((M+1 : ℕ) : ℝ) := by
        push_cast
        field_simp
        nlinarith
      linarith
  by_cases hKM : K ≤ M
  · have hn : 0 ≤ 1 / (M : ℝ) := by positivity
    linarith [hstrong M hKM]
  · rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty]
    positivity
theorem beck_square_sum {β : Type*} (L : Finset β) (r : β → ℕ)
    (n C : ℝ) (K M : ℕ) (hK : 1 ≤ K) (hn : 0 ≤ n) (hC : 0 ≤ C)
    (hr : ∀ l ∈ L, r l ≤ M)
    (hRich : ∀ k : ℕ, 2 ≤ k →
      ((L.filter (fun l => k ≤ r l)).card : ℝ) ≤ C * (n^2 / (k : ℝ)^3 + n / k)) :
    (∑ l ∈ L, (r l : ℝ)^2) ≤
      (K : ℝ)^2 * L.card + 2*C*(n^2/(K : ℝ)+n*M) := by
  classical
  have hfirst : (∑ l ∈ L, (r l : ℝ)^2) ≤ (K : ℝ)^2 * L.card +
      ∑ k ∈ Finset.Icc (K+1) M, 2*(k : ℝ)*(L.filter (fun l => k ≤ r l)).card := by
    calc
      _ ≤ ∑ l ∈ L, ((K : ℝ)^2 +
          ∑ k ∈ Finset.Icc (K+1) M, if k ≤ r l then 2*(k : ℝ) else 0) :=
        Finset.sum_le_sum (fun l hl => beck_square_layers K M (r l) (hr l hl))
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        simp [← Finset.sum_filter, mul_comm]
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc (K+1) M) :
      2*(k : ℝ)*(L.filter (fun l => k ≤ r l)).card ≤
        2*C*(n^2/(k : ℝ)^2+n) := by
    have hk2 : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    calc
      _ ≤ 2*(k : ℝ)*(C*(n^2/(k : ℝ)^3+n/k)) :=
        mul_le_mul_of_nonneg_left (hRich k hk2) (by positivity)
      _ = _ := by field_simp
  have htail : (∑ k ∈ Finset.Icc (K+1) M, 2*C*(n^2/(k : ℝ)^2+n)) ≤
      2*C*(n^2/(K : ℝ)+n*M) := by
    have hcard : (Finset.Icc (K+1) M).card ≤ M := by
      rw [Nat.card_Icc]; omega
    have hrec := beck_reciprocal_tail K M hK
    calc
      _ = 2*C*(n^2*(∑ k ∈ Finset.Icc (K+1) M, 1/(k : ℝ)^2) +
          n*(Finset.Icc (K+1) M).card) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp only [div_eq_mul_inv, one_mul, Finset.sum_const, nsmul_eq_mul]
        rw [← Finset.mul_sum]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hrec' := mul_le_mul_of_nonneg_left hrec (sq_nonneg n)
        have hcard' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard :
          ((Finset.Icc (K+1) M).card : ℝ) ≤ M) hn
        simpa [div_eq_mul_inv] using add_le_add hrec' hcard'
  exact hfirst.trans (add_le_add_right ((Finset.sum_le_sum hterm).trans htail) _)
theorem beck_many_anchors {α β : Type*} (X : Finset α) (L : Finset β)
    (e : α → β → Prop) (γ : ℝ) (hγ : 0 ≤ γ) (hn : 0 < (X.card : ℝ))
    (hline : ∀ l ∈ L, 2 ≤ (X.filter (fun x => e x l)).card)
    (hdeg : ∀ x ∈ X, (L.filter (e x)).card ≤ X.card)
    (hcount : 2*γ*(X.card : ℝ)^2 ≤ L.card) :
    γ*X.card ≤ (X.filter (fun x => γ*X.card ≤ ((L.filter (e x)).card : ℝ))).card := by
  classical
  let A := X.filter (fun x => γ*X.card ≤ ((L.filter (e x)).card : ℝ))
  have hlo : 2*(L.card : ℝ) ≤ ∑ x ∈ X, ((L.filter (e x)).card : ℝ) := by
    have hswap := relationMass_swap X L e
    rw [relationMass_sum_card, relationMass_sum_card] at hswap
    rw [hswap]
    calc
      2*(L.card : ℝ) = ∑ _l ∈ L, (2 : ℝ) := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun l hl => Nat.cast_le.mpr (hline l hl))
  have hhi : (∑ x ∈ X, ((L.filter (e x)).card : ℝ)) ≤
      (X.card : ℝ)*A.card + γ*(X.card : ℝ)^2 := by
    have hsplit := Finset.sum_filter_add_sum_filter_not X
      (fun x => γ*X.card ≤ ((L.filter (e x)).card : ℝ))
      (fun x => ((L.filter (e x)).card : ℝ))
    rw [← hsplit]
    have hA : (∑ x ∈ A, ((L.filter (e x)).card : ℝ)) ≤ (X.card : ℝ)*A.card := by
      calc
        _ ≤ ∑ _x ∈ A, (X.card : ℝ) := Finset.sum_le_sum (fun x hx =>
          Nat.cast_le.mpr (hdeg x (Finset.mem_filter.mp hx).1))
        _ = _ := by simp [mul_comm]
    have hB : (∑ x ∈ X.filter (fun x => ¬ γ*X.card ≤ ((L.filter (e x)).card : ℝ)),
        ((L.filter (e x)).card : ℝ)) ≤ γ*(X.card : ℝ)^2 := by
      calc
        _ ≤ ∑ _x ∈ X.filter (fun x => ¬ γ*X.card ≤ ((L.filter (e x)).card : ℝ)),
            γ*X.card := Finset.sum_le_sum (fun x hx => (lt_of_not_ge (Finset.mem_filter.mp hx).2).le)
        _ = γ*X.card*(X.filter (fun x => ¬ γ*X.card ≤ ((L.filter (e x)).card : ℝ))).card := by simp [mul_comm]
        _ ≤ γ*X.card*X.card := mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (by positivity)
        _ = _ := by ring
    exact add_le_add hA hB
  have hprod : γ*(X.card : ℝ)^2 ≤ (X.card : ℝ)*A.card := by
    nlinarith [mul_nonneg hγ (sq_nonneg (X.card : ℝ))]
  apply (mul_le_mul_iff_left₀ hn).mp
  nlinarith
theorem beck_finite {α β : Type*} (C : ℝ) (K : ℕ) (hC : 0 < C)
    (hK : 16*(C+1) ≤ (K : ℝ))
    (X : Finset α) (L : Finset β) (e : α → β → Prop)
    (hn : 2 ≤ X.card)
    (hline : ∀ l ∈ L, 2 ≤ (X.filter (fun x => e x l)).card)
    (hpair : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃! l, l ∈ L ∧ e x l ∧ e y l)
    (hcap : ∀ l ∈ L, ((X.filter (fun x => e x l)).card : ℝ) ≤
      (1/(16*(C+1)))*X.card)
    (hRich : ∀ k : ℕ, 2 ≤ k →
      ((L.filter (fun l => k ≤ (X.filter (fun x => e x l)).card)).card : ℝ) ≤
      C*((X.card : ℝ)^2/(k : ℝ)^3+(X.card : ℝ)/k)) :
    (L.card : ℝ) ≤ (X.card : ℝ)^2 ∧
    (1/(8*(K : ℝ)^2))*(X.card : ℝ)^2 ≤ L.card ∧
    (1/(8*(K : ℝ)^2))*X.card ≤
      (X.filter (fun x => (1/(8*(K : ℝ)^2))*X.card ≤
        ((L.filter (e x)).card : ℝ))).card := by
  classical
  let r (l : β) := (X.filter (fun x => e x l)).card
  let M := L.sup r
  have hKpos : (0 : ℝ) < K := by linarith
  have hKnat : 1 ≤ K := by exact_mod_cast (by linarith : (1 : ℝ) ≤ K)
  have hnR : (2 : ℝ) ≤ X.card := Nat.cast_le.mpr hn
  have hnpos : (0 : ℝ) < X.card := by linarith
  have hpairSum := beck_pair_sum X L e hpair
  have hupper : (L.card : ℝ) ≤ (X.card : ℝ)^2 := by
    have hh : (L.card : ℝ) ≤ ∑ l ∈ L, ((r l : ℝ)^2-r l) := by
      calc
        _ = ∑ _l ∈ L, (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun l hl => by
          have hr : (2 : ℝ) ≤ r l := Nat.cast_le.mpr (hline l hl)
          nlinarith)
    change (∑ l ∈ L, ((r l : ℝ)^2-r l)) = _ at hpairSum
    rw [hpairSum] at hh
    linarith
  have hMcap : (M : ℝ) ≤ (1/(16*(C+1)))*X.card := by
    by_cases hL : L.Nonempty
    · obtain ⟨l, hl, heq⟩ := Finset.exists_mem_eq_sup L hL r
      change (↑(L.sup r) : ℝ) ≤ _
      rw [heq]
      exact hcap l hl
    · have he : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL
      simp [M, he]
      positivity
  have hsquare := beck_square_sum L r (X.card : ℝ) C K M hKnat
    (Nat.cast_nonneg _) hC.le (fun l hl => Finset.le_sup hl) hRich
  have htail : 2*C*((X.card : ℝ)^2/(K : ℝ)+(X.card : ℝ)*M) ≤ (X.card : ℝ)^2/4 := by
    have hC1 : 0 < C+1 := by linarith
    have hsmall : 2*C/(K : ℝ) ≤ 1/8 := by
      apply (div_le_iff₀ hKpos).mpr
      linarith
    have hdelta : 2*C*(1/(16*(C+1))) ≤ 1/8 := by
      rw [mul_one_div, div_le_iff₀ (by positivity : 0 < 16*(C+1))]
      linarith
    have hm := mul_le_mul_of_nonneg_left hMcap (by positivity : 0 ≤ 2*C*(X.card : ℝ))
    have hk := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (X.card : ℝ))
    have hd := mul_le_mul_of_nonneg_right hdelta (sq_nonneg (X.card : ℝ))
    calc
      _ = (2*C/(K : ℝ))*(X.card : ℝ)^2+2*C*(X.card : ℝ)*M := by ring
      _ ≤ (X.card : ℝ)^2/8+(2*C*(1/(16*(C+1))))*(X.card : ℝ)^2 := by nlinarith
      _ ≤ _ := by nlinarith
  have hpairLe : (X.card : ℝ)^2-X.card ≤ ∑ l ∈ L, (r l : ℝ)^2 := by
    rw [← hpairSum]
    exact Finset.sum_le_sum (fun l _ => by
      change (r l : ℝ)^2-r l ≤ (r l : ℝ)^2
      have hh : (0 : ℝ) ≤ r l := Nat.cast_nonneg _
      linarith)
  have hlower : (X.card : ℝ)^2/4 ≤ (K : ℝ)^2*L.card := by
    nlinarith
  have hcount : 2*(1/(8*(K : ℝ)^2))*(X.card : ℝ)^2 ≤ L.card := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hKpos)).mp
    have hid : (K : ℝ)^2*(2*(1/(8*(K : ℝ)^2))*(X.card : ℝ)^2) = (X.card : ℝ)^2/4 := by
      field_simp; ring
    rw [hid]
    exact hlower
  have hγ : 0 ≤ (1/(8*(K : ℝ)^2) : ℝ) := by positivity
  refine ⟨hupper, ?_, ?_⟩
  · nlinarith [mul_nonneg hγ (sq_nonneg (X.card : ℝ))]
  · apply beck_many_anchors X L e _ hγ hnpos hline _ hcount
    intro x hx
    apply beck_degree_le X L e hline _ x hx
    intro a ha b hb hab l hl l' hl' hal hbl hal' hbl'
    obtain ⟨m, hm, hu⟩ := hpair a ha b hb hab
    exact (hu l ⟨hl, hal, hbl⟩).trans (hu l' ⟨hl', hal', hbl'⟩).symm
theorem beck_of_rich {α β : Type*} (C : ℝ) (K : ℕ) (hC : 0 < C)
    (hK : 16*(C+1) ≤ (K : ℝ)) (X : Finset α) (e : α → β → Prop)
    (hn : 2 ≤ X.card)
    (hpair : ∀ x y : α, x ≠ y → ∃! l : β, e x l ∧ e y l)
    (hcap : ∀ l : β, ((X.filter (fun x => e x l)).card : ℝ) ≤
      (1/(16*(C+1)))*X.card)
    (hRich : ∀ k : ℕ, 2 ≤ k →
      FiniteCardBound {l : β | k ≤ (X.filter (fun x => e x l)).card}
      (C*((X.card : ℝ)^2/(k : ℝ)^3+(X.card : ℝ)/k))) :
    let S : Set β := {l | 2 ≤ (X.filter (fun x => e x l)).card}
    FiniteCardBound S ((X.card : ℝ)^2) ∧
    (1/(8*(K : ℝ)^2))*(X.card : ℝ)^2 ≤ S.ncard ∧
    (1/(8*(K : ℝ)^2))*X.card ≤
      (X.filter (fun x => (1/(8*(K : ℝ)^2))*X.card ≤
        ({l : β | l ∈ S ∧ e x l}.ncard : ℝ))).card := by
  classical
  let S : Set β := {l | 2 ≤ (X.filter (fun x => e x l)).card}
  have hS : S.Finite := (hRich 2 (by omega)).1
  let L := hS.toFinset
  have hline (l : β) (hl : l ∈ L) : 2 ≤ (X.filter (fun x => e x l)).card :=
    hS.mem_toFinset.mp hl
  have hpairs : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃! l, l ∈ L ∧ e x l ∧ e y l := by
    intro x hx y hy hxy
    obtain ⟨l, hl, hu⟩ := hpair x y hxy
    have hlS : l ∈ S := by
      change 2 ≤ (X.filter (fun x => e x l)).card
      have hh : 1 < (X.filter (fun x => e x l)).card :=
        Finset.one_lt_card_iff.mpr ⟨x, y, Finset.mem_filter.mpr ⟨hx, hl.1⟩,
          Finset.mem_filter.mpr ⟨hy, hl.2⟩, hxy⟩
      omega
    refine ⟨l, ⟨hS.mem_toFinset.mpr hlS, hl⟩, ?_⟩
    intro l' hl'
    exact hu l' hl'.2
  have hr (k : ℕ) (hk : 2 ≤ k) :
      ((L.filter (fun l => k ≤ (X.filter (fun x => e x l)).card)).card : ℝ) ≤
      C*((X.card : ℝ)^2/(k : ℝ)^3+(X.card : ℝ)/k) := by
    have hh := hRich k hk
    exact (Nat.cast_le.mpr (finset_card_le_ncard _ _ hh.1 (by
      intro l hl
      exact (Finset.mem_filter.mp hl).2))).trans hh.2
  obtain ⟨hup, hlo, ha⟩ := beck_finite C K hC hK X L e hn hline hpairs
    (fun l _ => hcap l) hr
  have hcard : S.ncard = L.card := Set.ncard_eq_toFinset_card S hS
  have hdeg (x : α) : {l : β | l ∈ S ∧ e x l} = (L.filter (e x) : Set β) := by
    ext l
    simp [L]
  change FiniteCardBound S ((X.card : ℝ)^2) ∧
    (1/(8*(K : ℝ)^2))*(X.card : ℝ)^2 ≤ S.ncard ∧
    (1/(8*(K : ℝ)^2))*X.card ≤
      (X.filter (fun x => (1/(8*(K : ℝ)^2))*X.card ≤
        ({l : β | l ∈ S ∧ e x l}.ncard : ℝ))).card
  refine ⟨⟨hS, by rwa [hcard]⟩, by rwa [hcard], ?_⟩
  simpa only [hdeg, Set.ncard_coe_finset] using ha
theorem beck_affine_pair {d : ℕ} (x y : E d) (hxy : x ≠ y) :
    ∃! l : Line d, x ∈ l.1 ∧ y ∈ l.1 := by
  classical
  let l : Line d := ⟨affineSpan ℝ ({x, y} : Set (E d)),
    ⟨⟨x, left_mem_affineSpan_pair ℝ x y⟩, by
      rw [direction_affineSpan, vectorSpan_pair_rev]
      apply finrank_span_singleton
      intro hv
      exact hxy.symm (vsub_eq_zero_iff_eq.mp hv)⟩⟩
  refine ⟨l, ⟨left_mem_affineSpan_pair ℝ x y, right_mem_affineSpan_pair ℝ x y⟩, ?_⟩
  intro l' hl'
  have hv : y-x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hd : l'.1.direction = l.1.direction := by
    rw [eq_span_singleton_of_mem_of_finrank_eq_one l'.2.2
        (l'.1.vsub_mem_direction hl'.2 hl'.1) hv,
      eq_span_singleton_of_mem_of_finrank_eq_one l.2.2
        (l.1.vsub_mem_direction (right_mem_affineSpan_pair ℝ x y)
          (left_mem_affineSpan_pair ℝ x y)) hv]
  exact Subtype.ext ((AffineSubspace.eq_iff_direction_eq_of_mem hl'.1
    (left_mem_affineSpan_pair ℝ x y)).mpr hd)
theorem beck_projective_pair {n : ℕ} (p q : PFlat ℝ n 1) (hpq : p ≠ q) :
    ∃! l : PFlat ℝ n 2, p.1 ≤ l.1 ∧ q.1 ≤ l.1 := by
  classical
  have hdis : Disjoint p.1 q.1 := by
    apply Submodule.disjoint_def.mpr
    intro v hp hq
    by_contra hv
    have heq : p.1 = q.1 := by
      rw [eq_span_singleton_of_mem_of_finrank_eq_one p.2 hp hv,
        eq_span_singleton_of_mem_of_finrank_eq_one q.2 hq hv]
    exact hpq (Subtype.ext heq)
  have hrank : Module.finrank ℝ (p.1 ⊔ q.1 : Submodule ℝ (Fin n → ℝ)) = 2 := by
    have hh := Submodule.finrank_sup_add_finrank_inf_eq p.1 q.1
    rw [p.2, q.2, hdis.eq_bot, finrank_bot] at hh
    omega
  let l : PFlat ℝ n 2 := ⟨p.1 ⊔ q.1, hrank⟩
  refine ⟨l, ⟨le_sup_left, le_sup_right⟩, ?_⟩
  intro l' hl'
  apply Subtype.ext
  exact (Submodule.eq_of_le_of_finrank_eq (sup_le hl'.1 hl'.2)
    (by rw [hrank, l'.2])).symm
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.DyadicLocalMass
noncomputable section
open scoped BigOperators
open Classical
noncomputable section
namespace DistinctDistances.TrackC
theorem exists_dyadic_scale (b n : ℝ) (hb : 0 < b) (hn : b ≤ n) :
    ∃ j : ℕ,b*(2:ℝ)^j ≤ n ∧ n < 2*(b*(2:ℝ)^j) := by
  obtain ⟨j,hlo,hhi⟩ := exists_nat_pow_near ((le_div_iff₀ hb).mpr (by simpa using hn)) (by norm_num : (1:ℝ) < 2)
  refine ⟨j,?_,?_⟩
  · have h := (le_div_iff₀ hb).mp hlo
    nlinarith
  · have h := (div_lt_iff₀ hb).mp hhi
    rw [pow_succ] at h
    nlinarith
def dyadicLocalLevel (b n : ℝ) (hb : 0 < b) : ℕ :=
  if hn : b ≤ n then (exists_dyadic_scale b n hb hn).choose else 0
theorem dyadicLocalLevel_bounds (b n : ℝ) (hb : 0 < b) (hn : b ≤ n) :
    b*(2:ℝ)^(dyadicLocalLevel b n hb) ≤ n ∧ n < 2*(b*(2:ℝ)^(dyadicLocalLevel b n hb)) := by
  simpa [dyadicLocalLevel,hn] using (exists_dyadic_scale b n hb hn).choose_spec
theorem finite_geometric_sum_le (J : Finset ℕ) (q : ℝ) (hq : 0 ≤ q) (hq1 : q < 1) :
    (∑ j ∈ J,q^j) ≤ 1/(1-q) := by
  let n := J.sup id+1
  have hsub : J ⊆ Finset.range n := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  calc
    _ ≤ ∑ j ∈ Finset.range n,q^j := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => pow_nonneg hq j)
    _ ≤ _ := by
      apply (le_div_iff₀ (by linarith : (0:ℝ) < 1-q)).mpr
      have hg := geom_sum_mul q n
      have hpow := pow_nonneg hq n
      nlinarith
theorem dyadic_local_mass_bound {α : Type*} (G : Finset α) (n : α → ℝ) (P : α → ℕ → Prop)
    (b T : ℝ) (hb : 0 < b) (hT : 0 ≤ T)
    (hBuckets : ∀ j : ℕ,
      ((G.filter (fun g => b*(2:ℝ)^j ≤ n g ∧ n g < 2*(b*(2:ℝ)^j) ∧ P g j)).card:ℝ) ≤
        T/(b*(2:ℝ)^j)^((3:ℝ)/2)) :
    (∑ g ∈ G,if b ≤ n g ∧ P g (dyadicLocalLevel b (n g) hb) then n g else 0) ≤
      2*T/(Real.sqrt b*(1-(2:ℝ)^((-1:ℝ)/2))) := by
  let level : α → ℕ := fun g => dyadicLocalLevel b (n g) hb
  let w : α → ℝ := fun g => if b ≤ n g ∧ P g (level g) then n g else 0
  let J := G.image level
  let q : ℝ := (2:ℝ)^((-1:ℝ)/2)
  have hq : 0 < q := by dsimp [q];positivity
  have hq1 : q < 1 := by
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hsum := Finset.sum_fiberwise_of_maps_to (g := level)
    (s := G) (t := J) (fun g hg => Finset.mem_image_of_mem level hg) w
  have hrow : ∀ j ∈ J,(∑ g ∈ G.filter (fun g => level g = j),w g) ≤
      (2*T/Real.sqrt b)*q^j := by
    intro j hj
    let ℓ := b*(2:ℝ)^j
    have hℓ : 0 < ℓ := by dsimp [ℓ];positivity
    let H := (G.filter (fun g => level g = j)).filter (fun g => b ≤ n g ∧ P g j)
    let B := G.filter (fun g => ℓ ≤ n g ∧ n g < 2*ℓ ∧ P g j)
    have hHsub : H ⊆ B := by
      intro g hg
      obtain ⟨hgL,hgN,hgP⟩ := Finset.mem_filter.mp hg
      obtain ⟨hgG,hlevel⟩ := Finset.mem_filter.mp hgL
      have hs := dyadicLocalLevel_bounds b (n g) hb hgN
      change b*(2:ℝ)^(level g) ≤ n g ∧ n g < 2*(b*(2:ℝ)^(level g)) at hs
      rw [hlevel] at hs
      exact Finset.mem_filter.mpr ⟨hgG,hs.1,hs.2,hgP⟩
    have hsumH : (∑ g ∈ G.filter (fun g => level g = j),w g) = ∑ g ∈ H,n g := by
      change (∑ g ∈ G.filter (fun g => level g = j),w g) =
        ∑ g ∈ (G.filter (fun g => level g = j)).filter (fun g => b ≤ n g ∧ P g j),n g
      conv_rhs => rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro g hg
      have hl := (Finset.mem_filter.mp hg).2
      simp [w,hl]
    have hbound : (B.card:ℝ) ≤ T/ℓ^((3:ℝ)/2) := hBuckets j
    calc
      _ = ∑ g ∈ H,n g := hsumH
      _ ≤ ∑ _g ∈ H,2*ℓ := by
        apply Finset.sum_le_sum
        intro g hg
        exact (Finset.mem_filter.mp (hHsub hg)).2.2.1.le
      _ = (2*ℓ)*(H.card:ℝ) := by simp [mul_comm]
      _ ≤ (2*ℓ)*(B.card:ℝ) := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hHsub)) (by positivity)
      _ ≤ (2*ℓ)*(T/ℓ^((3:ℝ)/2)) := mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = _ := by
        have hr : ℓ/ℓ^((3:ℝ)/2) = ℓ^((-1:ℝ)/2) := by
          have h := Real.rpow_sub hℓ (1:ℝ) ((3:ℝ)/2)
          norm_num at h
          simpa only [neg_div] using h.symm
        have hp : ((2:ℝ)^j)^((-1:ℝ)/2) = q^j := by
          rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num)]
          rw [show (j:ℝ)*((-1:ℝ)/2) = ((-1:ℝ)/2)*j by ring,
            Real.rpow_mul (by norm_num),Real.rpow_natCast]
        have hbroot : b^((-1:ℝ)/2) = 1/Real.sqrt b := by
          rw [show (-1:ℝ)/2 = -((1:ℝ)/2) by norm_num,Real.rpow_neg hb.le,← Real.sqrt_eq_rpow,one_div]
        calc
          _ = 2*T*(ℓ/ℓ^((3:ℝ)/2)) := by ring
          _ = 2*T*ℓ^((-1:ℝ)/2) := by rw [hr]
          _ = 2*T*(b^((-1:ℝ)/2)*((2:ℝ)^j)^((-1:ℝ)/2)) := by rw [Real.mul_rpow hb.le (by positivity)]
          _ = _ := by rw [hp,hbroot];ring
  calc
    _ = ∑ g ∈ G,w g := rfl
    _ = ∑ j ∈ J,∑ g ∈ G.filter (fun g => level g = j),w g := hsum.symm
    _ ≤ ∑ j ∈ J,(2*T/Real.sqrt b)*q^j := Finset.sum_le_sum hrow
    _ = (2*T/Real.sqrt b)*(∑ j ∈ J,q^j) := (Finset.mul_sum _ _ _).symm
    _ ≤ (2*T/Real.sqrt b)*(1/(1-q)) :=
      mul_le_mul_of_nonneg_left (finite_geometric_sum_le J q hq.le hq1) (by positivity)
    _ = _ := by dsimp [q];simp only [div_eq_mul_inv,mul_inv];ring
end DistinctDistances.TrackC
end
end

-- DistinctDistances.TrackC.MotionBucketArithmetic
noncomputable section
namespace DistinctDistances.TrackC
noncomputable section
theorem motion_bucket_thresholds (η β C : ℝ) (hη : 0 < η) (hβ : 0 < β) (hC : 0 < C) :
    ∃ T : ℝ,4 < T ∧ ∀ t : ℝ,T ≤ t →
      C ≤ (β/4)*t^((9:ℝ)/14) ∧ 1 ≤ η*β*t^((3:ℝ)/7) ∧ 16 ≤ η*t := by
  let a := (4*C/β)^((14:ℝ)/9)
  let b := (1/(η*β))^((7:ℝ)/3)
  let T := 5+a+b+16/η
  have ha : 0 ≤ a := by dsimp [a];positivity
  have hb : 0 ≤ b := by dsimp [b];positivity
  have hT : 4 < T := by dsimp [T];nlinarith [div_pos (by norm_num : (0:ℝ) < 16) hη]
  refine ⟨T,hT,?_⟩
  intro t ht
  have htpos : 0 < t := by linarith
  have hat : a ≤ t := by dsimp [T] at ht;nlinarith [div_pos (by norm_num : (0:ℝ) < 16) hη]
  have hbt : b ≤ t := by dsimp [T] at ht;nlinarith [div_pos (by norm_num : (0:ℝ) < 16) hη]
  have hdt : 16/η ≤ t := by dsimp [T] at ht;linarith
  have hpa : a^((9:ℝ)/14) = 4*C/β := by
    dsimp [a]
    rw [← Real.rpow_mul (by positivity : 0 ≤ 4*C/β)]
    norm_num
  have hpb : b^((3:ℝ)/7) = 1/(η*β) := by
    dsimp [b]
    rw [← Real.rpow_mul (by positivity : 0 ≤ 1/(η*β))]
    norm_num
  refine ⟨?_,?_,?_⟩
  · have hp := Real.rpow_le_rpow ha hat (by norm_num : (0:ℝ) ≤ 9/14)
    rw [hpa] at hp
    have hm := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ β/4)
    have heq : (β/4)*(4*C/β) = C := by field_simp <;> ring
    rwa [heq] at hm
  · have hp := Real.rpow_le_rpow hb hbt (by norm_num : (0:ℝ) ≤ 3/7)
    rw [hpb] at hp
    have hm := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ η*β)
    have heq : (η*β)*(1/(η*β)) = 1 := by field_simp <;> ring
    rwa [heq] at hm
  · have hm := (div_le_iff₀ hη).mp hdt
    simpa [mul_comm] using hm
theorem motion_region_threshold_identity (t A β : ℝ) (ht : 0 < t) :
    t^((15:ℝ)/14)*(β*A*t^((-1:ℝ)/14)) = β*(t*A) := by
  have hp : t^((15:ℝ)/14)*t^((-1:ℝ)/14) = t := by
    rw [← Real.rpow_add ht]
    norm_num
  calc
    _ = β*A*(t^((15:ℝ)/14)*t^((-1:ℝ)/14)) := by ring
    _ = _ := by rw [hp];ring
theorem motion_nonline_scale_identity (N t β : ℝ) (hN : 0 < N) (ht : 0 < t) (hβ : 0 < β) :
    let A := N^((2:ℝ)/3)
    let r := t^((15:ℝ)/14)
    let m := 8*N/r
    let k := t*A
    let b := β*A*t^((-1:ℝ)/14)
    k*r^2*m^3/Real.sqrt b = (512/Real.sqrt β)*(N^4/A*t^((-1:ℝ)/28)) := by
  let A := N^((2:ℝ)/3)
  let r := t^((15:ℝ)/14)
  let m := 8*N/r
  let k := t*A
  let b := β*A*t^((-1:ℝ)/14)
  have hA : 0 < A := by dsimp [A];positivity
  have hr : 0 < r := by dsimp [r];positivity
  have hb : 0 < b := by dsimp [b];positivity
  have hsqrtA : Real.sqrt A = N^((1:ℝ)/3) := by
    dsimp [A]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul hN.le]
    congr 1 <;> norm_num
  have hsqrtT : Real.sqrt (t^((-1:ℝ)/14)) = t^((-1:ℝ)/28) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul ht.le]
    congr 1 <;> norm_num
  have hsqrtB : Real.sqrt b = Real.sqrt β*Real.sqrt A*t^((-1:ℝ)/28) := by
    dsimp [b]
    rw [Real.sqrt_mul (by positivity : 0 ≤ β*A),Real.sqrt_mul hβ.le,hsqrtT]
  have hNratio : N^3*A/Real.sqrt A = N^4/A := by
    have hleft : N^3*A/Real.sqrt A = N^((10:ℝ)/3) := by
      rw [hsqrtA]
      dsimp [A]
      rw [← Real.rpow_natCast,← Real.rpow_add hN,← Real.rpow_sub hN]
      congr 1 <;> norm_num
    have hright : N^4/A = N^((10:ℝ)/3) := by
      dsimp [A]
      rw [← Real.rpow_natCast,← Real.rpow_sub hN]
      congr 1 <;> norm_num
    exact hleft.trans hright.symm
  have hTratio : t/(r*t^((-1:ℝ)/28)) = t^((-1:ℝ)/28) := by
    have hp : r*t^((-1:ℝ)/28) = t^((29:ℝ)/28) := by
      dsimp [r]
      rw [← Real.rpow_add ht]
      congr 1 <;> norm_num
    rw [hp]
    calc
      _ = t^(1:ℝ)/t^((29:ℝ)/28) := by simp
      _ = t^((1:ℝ)-(29:ℝ)/28) := (Real.rpow_sub ht _ _).symm
      _ = _ := by congr 1 <;> norm_num
  calc
    _ = (512/Real.sqrt β)*(N^3*A/Real.sqrt A)*(t/(r*t^((-1:ℝ)/28))) := by
      change k*r^2*m^3/Real.sqrt b = _
      rw [hsqrtB]
      dsimp [k,m]
      field_simp <;> ring
    _ = _ := by rw [hNratio,hTratio];ring
end
end DistinctDistances.TrackC
end
