import Conjectures.Goldbach.Faltings1983HyperellipticCurveRationalPointsFinite.Chunk001

-- FaltActualAffineOverlap
section
namespace DotFaltActualInfinityJet
open DotFaltAuxiliarySection
variable {F : Type*} [Field F] [CharZero F]
noncomputable def scaledAffineX (x y : F) : PowerSeries F :=
  PowerSeries.C x + PowerSeries.C (4*y^2) * PowerSeries.X
noncomputable def scaledAffineArgument (d : ℕ) (x y : F) : PowerSeries F :=
  PowerSeries.X * secantSum d (scaledAffineX x y) (PowerSeries.C x)
noncomputable def scaledAffineY (d : ℕ) (x y : F) : PowerSeries F :=
  PowerSeries.C (-y) * (signedCatalanRoot : PowerSeries F).subst
    (scaledAffineArgument d x y)
theorem scaledAffineArgument_constant (d : ℕ) (x y : F) :
    (scaledAffineArgument d x y).constantCoeff = 0 := by
  simp [scaledAffineArgument]
theorem scaledAffineY_constant (d : ℕ) (x y : F) :
    (scaledAffineY d x y).constantCoeff = -y := by
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    (scaledAffineArgument_constant d x y) (signedCatalanRoot : PowerSeries F)
  have hroot : (signedCatalanRoot : PowerSeries F).constantCoeff = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_signedCatalanRoot_zero]
  have h' : ((signedCatalanRoot : PowerSeries F).subst
      (scaledAffineArgument d x y)).constantCoeff = 1 := by
    simpa only [hroot, map_one] using h
  change PowerSeries.constantCoeff ((signedCatalanRoot : PowerSeries F).subst
    (scaledAffineArgument d x y)) = 1 at h'
  unfold scaledAffineY
  rw [map_mul, PowerSeries.constantCoeff_C, h', mul_one]
theorem scaledAffineY_curve (d : ℕ) (c x y : F) (hc : y^2 = x^d+c) :
    (scaledAffineY d x y)^2 = (scaledAffineX x y)^d + PowerSeries.C c := by
  let B := scaledAffineX x y
  let A := scaledAffineArgument d x y
  have hS := PowerSeries.HasSubst.of_constantCoeff_zero
    (scaledAffineArgument_constant d x y)
  have hr : ((signedCatalanRoot : PowerSeries F).subst A)^2 = 1+4*A := by
    rw [← PowerSeries.subst_pow hS, signedCatalanRoot_sq,
      ← PowerSeries.coe_substAlgHom hS, map_add, map_mul, map_one, map_ofNat,
      PowerSeries.substAlgHom_X]
  have hsec : secantSum d B (PowerSeries.C x) * (PowerSeries.C x - B) =
      (PowerSeries.C x)^d - B^d := by
    unfold secantSum
    exact (Commute.all (PowerSeries.C x) B).geom_sum₂_mul d
  have hB : PowerSeries.C x - B = -(PowerSeries.C (4*y^2)*PowerSeries.X) := by
    dsimp [B, scaledAffineX]
    ring
  rw [hB, map_mul, map_ofNat, map_pow] at hsec
  have hbase : (PowerSeries.C y)^2 = (PowerSeries.C x)^d + PowerSeries.C c := by
    rw [← map_pow, hc, map_add, map_pow]
  change (PowerSeries.C (-y) * (signedCatalanRoot : PowerSeries F).subst A)^2 =
    B^d+PowerSeries.C c
  rw [mul_pow, hr, map_neg]
  dsimp only [A, scaledAffineArgument]
  linear_combination -hsec + hbase
theorem scaledAffine_branch_matches (d : ℕ) (c x y : F) (hy : y ≠ 0)
    (hc : y^2 = x^d+c) (X₂ Y₂ : PowerSeries F)
    (hx₂ : X₂.constantCoeff = x) (hy₂ : Y₂.constantCoeff = -y)
    (h₂ : Y₂^2 = X₂^d+PowerSeries.C c) :
    let τ := PowerSeries.C ((4*y^2)⁻¹) * (X₂-PowerSeries.C x)
    τ.constantCoeff = 0 ∧ (scaledAffineX x y).subst τ = X₂ ∧
      (scaledAffineY d x y).subst τ = Y₂ := by
  intro τ
  have hτ : τ.constantCoeff = 0 := by
    change PowerSeries.constantCoeff
      (PowerSeries.C ((4*y^2)⁻¹) * (X₂ - PowerSeries.C x) : PowerSeries F) = 0
    simp only [map_mul, map_sub, hx₂, PowerSeries.constantCoeff_C, sub_self, mul_zero]
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero hτ
  have h4 : (4*y^2 : F) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hy)
  have hx : (scaledAffineX x y).subst τ = X₂ := by
    rw [scaledAffineX, PowerSeries.subst_add hs, PowerSeries.subst_mul hs,
      PowerSeries.subst_X hs, PowerSeries.subst_C, PowerSeries.subst_C]
    change PowerSeries.C x + PowerSeries.C (4*y^2) * τ = X₂
    dsimp only [τ]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ h4, map_one, one_mul]
    ring
  have hY := congrArg (PowerSeries.substAlgHom hs) (scaledAffineY_curve d c x y hc)
  rw [map_pow, map_add, map_pow] at hY
  simp only [PowerSeries.coe_substAlgHom, hx, PowerSeries.subst_C] at hY
  have hconst := PowerSeries.constantCoeff_subst_of_constantCoeff_zero hτ
    (scaledAffineY d x y)
  have hconst' : ((scaledAffineY d x y).subst τ).constantCoeff = -y := by
    simpa only [Algebra.algebraMap_self, RingHom.id_apply, scaledAffineY_constant] using hconst
  exact ⟨hτ, hx, square_root_branch_unique _ _ (-y) (neg_ne_zero.mpr hy)
    hconst' hy₂ (hY.trans h₂.symm)⟩
theorem scaledAffine_numerator_matches (d : ℕ) (c x y : F) (hy : y ≠ 0)
    (hc : y^2 = x^d+c) (X₂ Y₂ : PowerSeries F)
    (hx₂ : X₂.constantCoeff = x) (hy₂ : Y₂.constantCoeff = -y)
    (h₂ : Y₂^2 = X₂^d+PowerSeries.C c)
    {I : Type*} (S : Finset I) (α : I → F) (i j k l : I → ℕ) :
    let τ := PowerSeries.C ((4*y^2)⁻¹) * (X₂-PowerSeries.C x)
    PowerSeries.subst τ (∑ s ∈ S, PowerSeries.C (α s) * (PowerSeries.C x)^(i s) *
      (PowerSeries.C y)^(j s) * (scaledAffineX x y)^(k s) * (scaledAffineY d x y)^(l s)) =
      ∑ s ∈ S, PowerSeries.C (α s) * (PowerSeries.C x)^(i s) *
        (PowerSeries.C y)^(j s) * X₂^(k s) * Y₂^(l s) := by
  intro τ
  obtain ⟨hτ, hx, hy'⟩ := scaledAffine_branch_matches d c x y hy hc X₂ Y₂ hx₂ hy₂ h₂
  let hS := PowerSeries.HasSubst.of_constantCoeff_zero hτ
  rw [← PowerSeries.coe_substAlgHom hS, map_sum]
  apply Finset.sum_congr rfl
  intro s hs
  simp only [map_mul, map_pow, PowerSeries.coe_substAlgHom, PowerSeries.subst_C, hx, hy'] <;> rfl
theorem scaledAffine_reciprocal_matches (g : ℕ) (c u v y : F)
    (hu : u ≠ 0) (hy : y ≠ 0)
    (hc : y^2 = (u⁻¹)^(2*g+1)+c) (hv : v = y*u^(g+1))
    (U : PowerSeries F) (hU : U.constantCoeff = u)
    (hV : (PowerSeries.C (-v)+PowerSeries.X)^2 =
      U*(1+PowerSeries.C c*U^(2*g+1))) :
    let X₂ := U⁻¹
    let Y₂ := (PowerSeries.C (-v)+PowerSeries.X)*(U⁻¹)^(g+1)
    let τ := PowerSeries.C ((4*y^2)⁻¹) * (X₂-PowerSeries.C u⁻¹)
    τ.constantCoeff = 0 ∧ (scaledAffineX u⁻¹ y).subst τ = X₂ ∧
      (scaledAffineY (2*g+1) u⁻¹ y).subst τ = Y₂ := by
  intro X₂ Y₂ τ
  have hx : X₂.constantCoeff = u⁻¹ := by
    dsimp only [X₂]
    rw [PowerSeries.constantCoeff_inv, hU]
  have hz : u^(g+1) * (u⁻¹)^(g+1) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hu, one_pow]
  have hy₂ : Y₂.constantCoeff = -y := by
    change PowerSeries.constantCoeff
      ((PowerSeries.C (-v)+PowerSeries.X)*(U⁻¹)^(g+1) : PowerSeries F) = -y
    simp only [map_mul, map_add, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, add_zero, map_pow, PowerSeries.constantCoeff_inv, hU]
    rw [hv, neg_mul, mul_assoc, hz, mul_one]
  have h0 : U.constantCoeff ≠ 0 := by simpa only [hU] using hu
  exact scaledAffine_branch_matches (2*g+1) c u⁻¹ y hy hc X₂ Y₂ hx hy₂
    (series_reciprocal_to_affine g c U (PowerSeries.C (-v)+PowerSeries.X) h0 hV)
theorem scaledAffine_vertical_matches (d : ℕ) (c x y : F)
    (hy : y ≠ 0) (hc : y^2 = x^d+c)
    (U : PowerSeries F) (hU : U.constantCoeff = x)
    (hV : (PowerSeries.C (-y)+PowerSeries.X)^2 = U^d+PowerSeries.C c) :
    let τ := PowerSeries.C ((4*y^2)⁻¹) * (U-PowerSeries.C x)
    τ.constantCoeff = 0 ∧ (scaledAffineX x y).subst τ = U ∧
      (scaledAffineY d x y).subst τ = PowerSeries.C (-y)+PowerSeries.X := by
  exact scaledAffine_branch_matches d c x y hy hc U _ hU (by simp) hV
end DotFaltActualInfinityJet
end

-- FaltCatalanRootCompSum
section
namespace DotFaltAuxiliarySection
open PowerSeries Polynomial Finset
variable {R : Type*} [CommRing R]
theorem signedCatalanRoot_trunc_comp_sum (U : Polynomial R) (m : ℕ) :
    (trunc (m+1) (signedCatalanRoot : PowerSeries R)).comp U =
      1 + ∑ n ∈ range m, Polynomial.C (2*(-1)^n*(catalan n : R)) * U^(n+1) := by
  rw [PowerSeries.trunc_apply, Nat.Ico_zero_eq_range, Finset.sum_range_succ']
  simp only [coeff_signedCatalanRoot_zero, coeff_signedCatalanRoot_succ,
    Polynomial.monomial_zero_left, map_one, add_comm, Polynomial.add_comp,
    Polynomial.one_comp, Polynomial.sum_comp, Polynomial.monomial_comp]
end DotFaltAuxiliarySection
end

-- FaltActualAffineTruncation
section
namespace DotFaltActualInfinityJet
open DotFaltAuxiliarySection
open Polynomial
variable {R : Type*} [CommRing R]
private theorem polynomial_mapRingHom_apply {S : Type*} [CommRing S]
    (f : R →+* S) (p : R[X]) :
    Polynomial.mapRingHom f p = p.map f := rfl
noncomputable def finiteAffineX (x y : R) : R[X] := C x + C (4*y^2)*X
noncomputable def finiteAffineArgument (d : ℕ) (x y : R) : R[X] :=
  X*secantSum d (finiteAffineX x y) (C x)
noncomputable def finiteAffineY (d m : ℕ) (x y : R) : R[X] :=
  C (-y) * (PowerSeries.trunc (m+1) (signedCatalanRoot : PowerSeries R)).comp
    (finiteAffineArgument d x y)
theorem finiteAffineX_map {S : Type*} [CommRing S] (f : R →+* S) (x y : R) :
    (finiteAffineX x y).map f = finiteAffineX (f x) (f y) := by
  simp [finiteAffineX, Polynomial.map_mul, map_ofNat]
theorem finiteAffineArgument_map {S : Type*} [CommRing S]
    (f : R →+* S) (d : ℕ) (x y : R) :
    (finiteAffineArgument d x y).map f = finiteAffineArgument d (f x) (f y) := by
  change Polynomial.mapRingHom f (X*secantSum d (finiteAffineX x y) (C x)) = _
  rw [map_mul, polynomial_mapRingHom_apply f X]
  simp only [Polynomial.map_X, finiteAffineArgument]
  congr 1
  unfold secantSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [map_mul, map_pow, polynomial_mapRingHom_apply, Polynomial.map_C, finiteAffineX_map]
theorem finiteAffineY_map {S : Type*} [CommRing S]
    (f : R →+* S) (d m : ℕ) (x y : R) :
    (finiteAffineY d m x y).map f = finiteAffineY d m (f x) (f y) := by
  unfold finiteAffineY
  rw [signedCatalanRoot_trunc_comp_sum, signedCatalanRoot_trunc_comp_sum]
  change Polynomial.mapRingHom f (_ * (1 + ∑ n ∈ Finset.range m, _)) = _
  simp only [map_mul, map_add, map_one, map_sum, map_pow, polynomial_mapRingHom_apply,
    Polynomial.map_C, map_neg, map_ofNat, map_natCast, finiteAffineArgument_map]
variable {F : Type*} [Field F] [CharZero F]
noncomputable def coefficientTail (F : Type*) [CommRing F] (n : ℕ) : Ideal (PowerSeries F) :=
  Ideal.span ({(PowerSeries.X : PowerSeries F)^n} : Set (PowerSeries F))
theorem tailQuot_eq_iff (n : ℕ) (p q : PowerSeries F) :
    Ideal.Quotient.mk (coefficientTail F n) p =
      Ideal.Quotient.mk (coefficientTail F n) q ↔ ∀ i < n, p.coeff i = q.coeff i := by
  rw [Ideal.Quotient.eq, coefficientTail, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]
theorem finiteAffineX_coe (x y : F) :
    ((finiteAffineX x y : F[X]) : PowerSeries F) = scaledAffineX x y := by
  simp [finiteAffineX, scaledAffineX]
theorem finiteAffineArgument_coe (d : ℕ) (x y : F) :
    ((finiteAffineArgument d x y : F[X]) : PowerSeries F) =
      scaledAffineArgument d x y := by
  change Polynomial.coeToPowerSeries.ringHom (X*secantSum d (finiteAffineX x y) (C x)) = _
  rw [map_mul]
  simp [scaledAffineArgument, secantSum, Polynomial.coeToPowerSeries.ringHom_apply,
    finiteAffineX_coe]
theorem finiteAffineY_tailQuot (d m : ℕ) (x y : F) :
    Ideal.Quotient.mk (coefficientTail F (m+1)) ((finiteAffineY d m x y : F[X]) : PowerSeries F) =
      Ideal.Quotient.mk (coefficientTail F (m+1)) (scaledAffineY d x y) := by
  let A := scaledAffineArgument d x y
  let P : PowerSeries F := signedCatalanRoot
  let H := Ideal.Quotient.mk (coefficientTail F (m+1))
  have ha := scaledAffineArgument_constant d x y
  have hs := PowerSeries.HasSubst.of_constantCoeff_zero ha
  have hd : PowerSeries.X ∣ A := PowerSeries.X_dvd_iff.mpr ha
  have htail : H (A^(m+1)) = 0 := by
    apply (Ideal.Quotient.eq_zero_iff_mem).2
    exact Ideal.mem_span_singleton.2 (pow_dvd_pow_of_dvd hd _)
  have htr : H (P.subst A) = H (((PowerSeries.trunc (m+1) P : F[X]) : PowerSeries F).subst A) := by
    have h := congrArg (H.comp (PowerSeries.substAlgHom hs).toRingHom)
      (PowerSeries.eq_X_pow_mul_shift_add_trunc (m+1) P)
    simp only [RingHom.comp_apply, map_add, map_mul, map_pow] at h
    change H (PowerSeries.substAlgHom hs P) =
      (H (PowerSeries.substAlgHom hs PowerSeries.X))^(m+1) *
        H (PowerSeries.substAlgHom hs (PowerSeries.mk fun i => P.coeff (i+(m+1)))) +
      H (PowerSeries.substAlgHom hs ((PowerSeries.trunc (m+1) P : F[X]) : PowerSeries F)) at h
    rw [PowerSeries.substAlgHom_X] at h
    have htail' : (H A)^(m+1) = 0 := by
      rw [← map_pow]
      exact htail
    rw [htail', zero_mul, zero_add] at h
    simpa only [PowerSeries.coe_substAlgHom] using h
  have hcomp :
      (((PowerSeries.trunc (m+1) P).comp (finiteAffineArgument d x y) : F[X]) : PowerSeries F) =
        ((PowerSeries.trunc (m+1) P : F[X]) : PowerSeries F).subst A := by
    rw [PowerSeries.subst_coe hs, Polynomial.aeval_def]
    change _ = Polynomial.eval₂ PowerSeries.C A (PowerSeries.trunc (m+1) P)
    rw [← Polynomial.eval₂_C_X_eq_coe, Polynomial.eval₂_comp,
      Polynomial.eval₂_C_X_eq_coe, finiteAffineArgument_coe]
  change H ((finiteAffineY d m x y : F[X]) : PowerSeries F) = H (scaledAffineY d x y)
  rw [finiteAffineY, Polynomial.coe_mul, Polynomial.coe_C, hcomp, scaledAffineY, map_mul,
    map_mul, ← htr]
theorem finiteAffineY_coeff_map (f : R →+* F) (d m i : ℕ) (x y : R) (hi : i ≤ m) :
    f ((finiteAffineY d m x y).coeff i) = (scaledAffineY d (f x) (f y)).coeff i := by
  have h := (tailQuot_eq_iff (m+1) _ _).mp
    (finiteAffineY_tailQuot d m (f x) (f y)) i (Nat.lt_succ_of_le hi)
  rw [Polynomial.coeff_coe] at h
  rwa [← Polynomial.coeff_map, finiteAffineY_map]
noncomputable def finiteAffineNumerator (d m : ℕ) (x y : R)
    {I : Type*} (S : Finset I) (α : I → R) (i j k l : I → ℕ) : R[X] :=
  ∑ s ∈ S, C (α s) * (C x)^(i s) * (C y)^(j s) *
    (finiteAffineX x y)^(k s) * (finiteAffineY d m x y)^(l s)
theorem finiteAffineNumerator_coeff_map (f : R →+* F)
    (d m n : ℕ) (x y : R) (hn : n ≤ m)
    {I : Type*} (S : Finset I) (α : I → R) (i j k l : I → ℕ) :
    f ((finiteAffineNumerator d m x y S α i j k l).coeff n) =
      (∑ s ∈ S, PowerSeries.C (f (α s)) * (PowerSeries.C (f x))^(i s) *
        (PowerSeries.C (f y))^(j s) * (scaledAffineX (f x) (f y))^(k s) *
        (scaledAffineY d (f x) (f y))^(l s) : PowerSeries F).coeff n := by
  let H := Ideal.Quotient.mk (coefficientTail F (m+1))
  have he :
      H (((finiteAffineNumerator d m x y S α i j k l).map f : F[X]) : PowerSeries F) =
        H (∑ s ∈ S, PowerSeries.C (f (α s)) * (PowerSeries.C (f x))^(i s) *
          (PowerSeries.C (f y))^(j s) * (scaledAffineX (f x) (f y))^(k s) *
          (scaledAffineY d (f x) (f y))^(l s)) := by
    change (H.comp (Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom f)))
      (∑ s ∈ S, C (α s) * (C x)^(i s) * (C y)^(j s) *
        (finiteAffineX x y)^(k s) * (finiteAffineY d m x y)^(l s)) = _
    rw [map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [map_mul, map_pow, RingHom.comp_apply, polynomial_mapRingHom_apply,
      Polynomial.map_C, Polynomial.coeToPowerSeries.ringHom_apply,
      Polynomial.coe_C, finiteAffineX_map, finiteAffineY_map, finiteAffineX_coe,
      H, finiteAffineY_tailQuot]
  have h := (tailQuot_eq_iff (m+1) _ _).mp he n (Nat.lt_succ_of_le hn)
  simpa only [Polynomial.coeff_coe, Polynomial.coeff_map] using h
end DotFaltActualInfinityJet
end

-- FaltWeightedPairBasis
section
open Polynomial
open scoped BigOperators
namespace DotFaltAuxiliarySection
variable {K : Type*} [Field K]
def truncatedPolys (n : ℕ) : Submodule K K[X] :=
  { add_mem' := by
      intro p q hp hq i hi
      rw [coeff_add, hp i hi, hq i hi, add_zero],
    carrier := {p | ∀ i ≥ n, p.coeff i = 0},
    zero_mem' := by simp,
    smul_mem' := by
      intro c p hp i hi
      rw [smul_eq_C_mul, coeff_C_mul, hp i hi, mul_zero]
  }
private noncomputable def buildPoly {n : ℕ} (v : Fin n → K) : K[X] :=
  ∑ i : Fin n, monomial (i : ℕ) (v i)
private theorem coeff_buildPoly_hi {n : ℕ} (v : Fin n → K) (i : ℕ) (hi : n ≤ i) :
    (buildPoly v).coeff i = 0 := by
  classical
  unfold buildPoly
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_monomial_apply, ite_eq_right (by have hj := j.isLt; omega : (j : ℕ) ≠ i)]
private theorem coeff_buildPoly_lo {n : ℕ} (v : Fin n → K) (i : Fin n) :
    (buildPoly v).coeff i = v i := by
  classical
  unfold buildPoly
  rw [finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [coeff_monomial_apply, ite_eq_right (fun eq => hj (Fin.ext eq))]
  · simp
noncomputable def truncatedPolysEquiv (n : ℕ) :
    truncatedPolys (K := K) n ≃ₗ[K] (Fin n → K) where
  toFun p i := p.val.coeff i
  invFun v := ⟨buildPoly v, coeff_buildPoly_hi v⟩
  left_inv p := by
    apply Subtype.ext
    ext i
    by_cases hi : i < n
    · exact coeff_buildPoly_lo (fun j => p.val.coeff j) ⟨i,hi⟩
    · rw [coeff_buildPoly_hi _ _ (by omega)]
      exact (p.property i (by omega)).symm
  right_inv v := funext (coeff_buildPoly_lo v)
  map_add' p q := by ext i; simp
  map_smul' a p := by
    funext i
    change (a • p.val).coeff (i : ℕ) = a * p.val.coeff (i : ℕ)
    rw [smul_eq_C_mul, coeff_C_mul]
theorem weighted_pair_finrank (g b : ℕ) (hb : 2*g ≤ b+1) :
    Module.finrank K
      (truncatedPolys (K := K) (evenCount b) × truncatedPolys (K := K) (oddCount g b))
      = b+1-g := by
  let _ : Module.Finite K (truncatedPolys (K := K) (evenCount b)) :=
    Module.Finite.equiv (truncatedPolysEquiv (K := K) (evenCount b)).symm
  let _ : Module.Finite K (truncatedPolys (K := K) (oddCount g b)) :=
    Module.Finite.equiv (truncatedPolysEquiv (K := K) (oddCount g b)).symm
  rw [Module.finrank_prod,
    (truncatedPolysEquiv (K := K) (evenCount b)).finrank_eq,
    (truncatedPolysEquiv (K := K) (oddCount g b)).finrank_eq,
    Module.finrank_fin_fun, Module.finrank_fin_fun, total_slots g b hb]
theorem reduced_pair_of_reciprocal_certificate (g b : ℕ) (c : K)
    (p q U V : K[X]) (hV : V.coeff 0 ≠ 0)
    (h : let P := p^2-(X^(2*g+1)+C c)*q^2
         U*X^P.natDegree = (P.reverse*V)*X^b) :
    p ∈ truncatedPolys (evenCount b) ∧ q ∈ truncatedPolys (oddCount g b) := by
  obtain ⟨hp,hq⟩ := reduced_pole_bound_from_norm_certificate g b c p q U V hV h
  constructor
  · intro i hi
    have hd := (even_slot b p.natDegree).2 hp
    exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hd hi)
  · rcases hq with rfl | hq
    · exact (truncatedPolys (K := K) _).zero_mem
    · intro i hi
      have hd := (odd_slot g b q.natDegree).2 (by omega)
      exact coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hd hi)
end DotFaltAuxiliarySection
end

-- FaltJetCertificateRank
section
open Polynomial
open scoped BigOperators
namespace DotFaltAuxiliarySection
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
theorem jet_codimension_of_weighted_pairs
    (g m : ℕ) (b : ℕ → ℕ) (hb : ∀ k, 2*g ≤ b k+1)
    (F : ℕ → Submodule K V) (hF : F 0 = ⊤)
    (p q : (k : ℕ) → F k →ₗ[K] K[X])
    (hbound : ∀ k z, p k z ∈ truncatedPolys (evenCount (b k)) ∧
                      q k z ∈ truncatedPolys (oddCount g (b k)))
    (hker : ∀ k, ((LinearMap.ker ((p k).prod (q k))).map (F k).subtype) = F (k+1)) :
    Module.finrank K V ≤ Module.finrank K (F m) +
      ∑ k ∈ Finset.range m, (b k+1-g) := by
  induction m with
  | zero => rw [Finset.sum_range_zero, add_zero, hF, finrank_top]
  | succ m ih =>
    let w := b m
    let E := truncatedPolys (K := K) (evenCount w)
    let O := truncatedPolys (K := K) (oddCount g w)
    let _ : Module.Finite K E :=
      Module.Finite.equiv (truncatedPolysEquiv (K := K) (evenCount w)).symm
    let _ : Module.Finite K O :=
      Module.Finite.equiv (truncatedPolysEquiv (K := K) (oddCount g w)).symm
    let J : F m →ₗ[K] E × O :=
      ((p m).codRestrict E (fun z => (hbound m z).1)).prod
        ((q m).codRestrict O (fun z => (hbound m z).2))
    have hJ : LinearMap.ker J = LinearMap.ker ((p m).prod (q m)) := by
      ext z
      simp only [LinearMap.mem_ker]
      constructor
      · intro hz
        have hp := congrArg (fun z : E × O => z.1.val) hz
        have hq := congrArg (fun z : E × O => z.2.val) hz
        exact Prod.ext hp hq
      · intro hz
        have hp := congrArg (fun z : K[X] × K[X] => z.1) hz
        have hq := congrArg (fun z : K[X] × K[X] => z.2) hz
        exact Prod.ext (Subtype.ext hp) (Subtype.ext hq)
    have hr := (LinearMap.range J).finrank_le
    change Module.finrank K (LinearMap.range J) ≤
      Module.finrank K (truncatedPolys (K := K) (evenCount w) ×
        truncatedPolys (K := K) (oddCount g w)) at hr
    rw [weighted_pair_finrank g w (hb m)] at hr
    change Module.finrank K (LinearMap.range J) ≤ b m+1-g at hr
    have hdim := J.finrank_range_add_finrank_ker
    have he := (Submodule.equivMapOfInjective (F m).subtype
        Subtype.val_injective (LinearMap.ker J)).finrank_eq
    rw [hJ] at hdim
    rw [hJ, hker m] at he
    rw [Finset.sum_range_succ]
    omega
theorem jet_codimension_of_reciprocal_certificates
    (g m : ℕ) (b : ℕ → ℕ) (hb : ∀ k, 2*g ≤ b k+1) (c : K)
    (F : ℕ → Submodule K V) (hF : F 0 = ⊤)
    (p q : (k : ℕ) → F k →ₗ[K] K[X])
    (hcert : ∀ k z, ∃ U T : K[X], T.coeff 0 ≠ 0 ∧
      let P := (p k z)^2-(X^(2*g+1)+C c)*(q k z)^2
      U*X^P.natDegree = (P.reverse*T)*X^(b k))
    (hker : ∀ k, ((LinearMap.ker ((p k).prod (q k))).map (F k).subtype) = F (k+1)) :
    Module.finrank K V ≤ Module.finrank K (F m) +
      ∑ k ∈ Finset.range m, (b k+1-g) := by
  apply jet_codimension_of_weighted_pairs g m b hb F hF p q _ hker
  intro k z
  obtain ⟨U,T,hT,h⟩ := hcert k z
  exact reduced_pair_of_reciprocal_certificate g (b k) c (p k z) (q k z) U T hT h
end DotFaltAuxiliarySection
end

-- FaltActualKernelChain
section
namespace DotFaltActualInfinityJet
open Polynomial
abbrev RationalJetRing (d : ℕ) (c : ℚ) :=
  QuadraticAlgebra ℚ[X] (X^d + C c) 0
noncomputable def rationalJetX (d : ℕ) (c : ℚ) : RationalJetRing d c := ⟨X,0⟩
noncomputable def rationalJetY (d : ℕ) (c : ℚ) : RationalJetRing d c := ⟨0,1⟩
variable {I : Type*}
noncomputable def actualJetMonomial (d m : ℕ) (c : ℚ)
    (i j k l : I → ℕ) (s : I) : (RationalJetRing d c)[X] :=
  (C (rationalJetX d c))^(i s) * (C (rationalJetY d c))^(j s) *
    (finiteAffineX (rationalJetX d c) (rationalJetY d c))^(k s) *
    (finiteAffineY d m (rationalJetX d c) (rationalJetY d c))^(l s)
noncomputable def actualJetRow (d m : ℕ) (c : ℚ)
    (i j k l : I → ℕ) (n : ℕ) :
    (I →₀ ℚ) →ₗ[ℚ] ℚ[X] × ℚ[X] :=
  Finsupp.linearCombination ℚ fun s =>
    (((actualJetMonomial d m c i j k l s).coeff n).re,
      ((actualJetMonomial d m c i j k l s).coeff n).im)
noncomputable def actualLowerKernels (d m : ℕ) (c : ℚ)
    (i j k l : I → ℕ) : ℕ → Submodule ℚ (I →₀ ℚ)
  | 0 => ⊤
  | n+1 => actualLowerKernels d m c i j k l n ⊓
      LinearMap.ker (actualJetRow d m c i j k l n)
theorem mem_actualLowerKernels_iff (d m : ℕ) (c : ℚ)
    (i j k l : I → ℕ) (n : ℕ) (α : I →₀ ℚ) :
    α ∈ actualLowerKernels d m c i j k l n ↔
      ∀ t < n, actualJetRow d m c i j k l t α = 0 := by
  induction n with
  | zero => simp [actualLowerKernels]
  | succ n ih =>
    rw [actualLowerKernels, Submodule.mem_inf, LinearMap.mem_ker, ih]
    constructor
    · rintro ⟨h, hn⟩ t ht
      by_cases he : t = n
      · simpa only [he] using hn
      · exact h t (by omega)
    · intro h
      exact ⟨fun t ht => h t (by omega), h n (by omega)⟩
theorem actualLowerKernels_succ (d m : ℕ) (c : ℚ)
    (i j k l : I → ℕ) (n : ℕ) :
    ((LinearMap.ker ((actualJetRow d m c i j k l n).comp
      (actualLowerKernels d m c i j k l n).subtype)).map
      (actualLowerKernels d m c i j k l n).subtype) =
      actualLowerKernels d m c i j k l (n+1) := by
  ext α
  rw [actualLowerKernels, Submodule.mem_map, Submodule.mem_inf, LinearMap.mem_ker]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.property, hu⟩
  · rintro ⟨hu, hr⟩
    exact ⟨⟨α, hu⟩, hr, rfl⟩
theorem actualJetRow_eq_finite_coeff (d m : ℕ) (c : ℚ)
    (i j k l : I → ℕ) (n : ℕ) (α : I →₀ ℚ) :
    let N := finiteAffineNumerator d m (rationalJetX d c) (rationalJetY d c)
      α.support (fun s => (⟨C (α s),0⟩ : RationalJetRing d c)) i j k l
    actualJetRow d m c i j k l n α = ((N.coeff n).re, (N.coeff n).im) := by
  intro N
  classical
  change (∑ s ∈ α.support, α s •
    (((actualJetMonomial d m c i j k l s).coeff n).re,
      ((actualJetMonomial d m c i j k l s).coeff n).im)) = _
  have hN : N = ∑ s ∈ α.support,
      C (⟨C (α s),0⟩ : RationalJetRing d c) * actualJetMonomial d m c i j k l s := by
    unfold N finiteAffineNumerator
    apply Finset.sum_congr rfl
    intro s _
    unfold actualJetMonomial
    ring
  rw [hN, finsetSum_coeff]
  generalize α.support = S
  induction S using Finset.induction_on with
  | empty => simp <;> rfl
  | insert s T hst ih =>
    rw [Finset.sum_insert hst, Finset.sum_insert hst, ih]
    simp only [Polynomial.coeff_C_mul, Prod.smul_mk, Prod.mk_add_mk,
      QuadraticAlgebra.re_add, QuadraticAlgebra.im_add,
      QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, mul_zero, zero_mul, add_zero]
    simp [Algebra.smul_def]
end DotFaltActualInfinityJet
end

-- FaltChartOverlap
section
open Polynomial
namespace DotFaltOverlap
variable {K S : Type*} [CommRing K] [CommRing S]
abbrev A (P : K[X]) := AdjoinRoot (X ^ 2 - C P)
theorem finiteChart (P : K[X]) : Module.Finite K[X] (A P) :=
  (monic_X_pow_sub_C P (by decide : (2 : ℕ) ≠ 0)).finite_adjoinRoot
noncomputable def x (P : K[X]) : A P := AdjoinRoot.of _ X
noncomputable def y (P : K[X]) : A P := AdjoinRoot.root _
noncomputable def k (P : K[X]) : K →+* A P := (AdjoinRoot.of (X ^ 2 - C P)).comp C
noncomputable def mapChart (P : K[X]) (f : K →+* S) (a b : S)
    (h : b ^ 2 = P.eval₂ f a) : A P →+* S :=
  AdjoinRoot.lift (eval₂RingHom f a) b (by
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, coe_eval₂RingHom, sub_eq_zero]
    exact h)
theorem mapChart_x (P : K[X]) (f : K →+* S) (a b : S) (h : b ^ 2 = P.eval₂ f a) :
    mapChart P f a b h (x P) = a := by
  simp [mapChart, x]
theorem mapChart_y (P : K[X]) (f : K →+* S) (a b : S) (h : b ^ 2 = P.eval₂ f a) :
    mapChart P f a b h (y P) = b := by
  simp [mapChart, y]
theorem mapChart_k (P : K[X]) (f : K →+* S) (a b : S) (h : b ^ 2 = P.eval₂ f a)
    (r : K) : mapChart P f a b h (k P r) = f r := by
  simp [mapChart, k]
theorem relation (P : K[X]) : y P ^ 2 = P.eval₂ (k P) (x P) := by
  have h := AdjoinRoot.eval₂_root (X ^ 2 - C P)
  change (X ^ 2 - C P).eval₂ (AdjoinRoot.of (X ^ 2 - C P)) (y P) = 0 at h
  simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
  have hp := Polynomial.hom_eval₂ P (Polynomial.C : K →+* K[X])
    (AdjoinRoot.of (X ^ 2 - C P)) (X : K[X])
  rw [Polynomial.eval₂_C_X] at hp
  exact h.trans hp
theorem chart_ext (P : K[X]) {f g : A P →+* S} (hx : f (x P) = g (x P))
    (hy : f (y P) = g (y P)) (hk : ∀ r, f (k P r) = g (k P r)) : f = g := by
  apply AdjoinRoot.ringHom_ext
  · exact Polynomial.ringHom_ext hk hx
  · exact hy
noncomputable abbrev O (P : K[X]) := Localization.Away (x P)
noncomputable def Xo (P : K[X]) : O P := algebraMap (A P) (O P) (x P)
noncomputable def Yo (P : K[X]) : O P := algebraMap (A P) (O P) (y P)
noncomputable def Ko (P : K[X]) : K →+* O P := (algebraMap (A P) (O P)).comp (k P)
noncomputable def U (P : K[X]) : (O P)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := O P) (x P)).unit
theorem U_val (P : K[X]) : (U P : O P) = Xo P :=
  IsUnit.unit_spec _
theorem overlap_relation (P : K[X]) : Yo P ^ 2 = P.eval₂ (Ko P) (Xo P) := by
  have h := congrArg (algebraMap (A P) (O P)) (relation P)
  rw [map_pow, Polynomial.hom_eval₂] at h
  exact h
noncomputable def affine (g : ℕ) (c : K) : K[X] := X ^ (2 * g + 1) + C c
noncomputable def infinity (g : ℕ) (c : K) : K[X] := X + C c * X ^ (2 * g + 2)
theorem affine_relation (g : ℕ) (c : K) :
    Yo (affine g c) ^ 2 = (U (affine g c) : O (affine g c)) ^ (2*g+1) +
      Ko (affine g c) c := by
  rw [U_val]
  have h := overlap_relation (affine g c)
  change Yo (affine g c) ^ 2 = (X ^ (2*g+1) + C c).eval₂ (Ko (affine g c)) (Xo (affine g c)) at h
  rw [eval₂_add, eval₂_pow, eval₂_X, eval₂_C] at h
  exact h
theorem infinity_relation (g : ℕ) (c : K) :
    Yo (infinity g c) ^ 2 = (U (infinity g c) : O (infinity g c)) +
      Ko (infinity g c) c * (U (infinity g c) : O (infinity g c)) ^ (2*g+2) := by
  rw [U_val]
  have h := overlap_relation (infinity g c)
  change Yo (infinity g c) ^ 2 = (X + C c * X ^ (2*g+2)).eval₂
    (Ko (infinity g c)) (Xo (infinity g c)) at h
  rw [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] at h
  exact h
private theorem recip_mul (u : Sˣ) (g : ℕ) :
    (u : S) ^ (2*g+1) * (↑u⁻¹ : S) ^ (2*g+2) = ↑u⁻¹ := by
  rw [show 2*g+2 = (2*g+1)+1 by omega, pow_succ (↑u⁻¹ : S) (2*g+1), ← mul_assoc, ← mul_pow]
  simp
private theorem recip_mul_same (u : Sˣ) (n : ℕ) :
    (u : S)^n * (↑u⁻¹ : S)^n = 1 := by rw [← mul_pow]; simp
theorem reciprocal_relation (u : Sˣ) (g : ℕ) (v c : S)
    (h : v ^ 2 = (u : S) ^ (2*g+1) + c) :
    (v * (↑u⁻¹ : S) ^ (g+1)) ^ 2 = ↑u⁻¹ + c * (↑u⁻¹ : S) ^ (2*g+2) := by
  rw [mul_pow, ← pow_mul, show (g+1)*2 = 2*g+2 by omega, h, add_mul, recip_mul]
theorem from_reciprocal_relation (u : Sˣ) (g : ℕ) (v c : S)
    (h : v ^ 2 = (u : S) + c * (u : S) ^ (2*g+2)) :
    (v * (↑u⁻¹ : S) ^ (g+1)) ^ 2 = (↑u⁻¹ : S) ^ (2*g+1) + c := by
  rw [mul_pow, ← pow_mul, show (g+1)*2 = 2*g+2 by omega, h, add_mul, mul_assoc, recip_mul_same,
    mul_one, show 2*g+2 = (2*g+1)+1 by omega, pow_succ, mul_left_comm]
  simp
noncomputable def mapToOverlap (P Q : K[X]) (a : (O Q)ˣ) (b : O Q)
    (h : b ^ 2 = P.eval₂ (Ko Q) (a : O Q)) : O P →+* O Q :=
  IsLocalization.Away.lift (x P) (g := mapChart P (Ko Q) (a : O Q) b h)
    ((mapChart_x P (Ko Q) (a : O Q) b h).symm ▸ a.isUnit)
theorem mapToOverlap_x (P Q : K[X]) (a : (O Q)ˣ) (b : O Q)
    (h : b ^ 2 = P.eval₂ (Ko Q) (a : O Q)) :
    mapToOverlap P Q a b h (Xo P) = (a : O Q) := by
  simp only [mapToOverlap, Xo, IsLocalization.Away.lift_eq, mapChart_x]
theorem mapToOverlap_y (P Q : K[X]) (a : (O Q)ˣ) (b : O Q)
    (h : b ^ 2 = P.eval₂ (Ko Q) (a : O Q)) :
    mapToOverlap P Q a b h (Yo P) = b := by
  simp only [mapToOverlap, Yo, IsLocalization.Away.lift_eq, mapChart_y]
theorem mapToOverlap_k (P Q : K[X]) (a : (O Q)ˣ) (b : O Q)
    (h : b ^ 2 = P.eval₂ (Ko Q) (a : O Q)) (r : K) :
    mapToOverlap P Q a b h (Ko P r) = Ko Q r := by
  simp only [mapToOverlap, Ko, RingHom.comp_apply, IsLocalization.Away.lift_eq]
  exact mapChart_k P (Ko Q) (a : O Q) b h r
theorem mapToOverlap_inv (P Q : K[X]) (a : (O Q)ˣ) (b : O Q)
    (h : b ^ 2 = P.eval₂ (Ko Q) (a : O Q)) :
    mapToOverlap P Q a b h (↑(U P)⁻¹ : O P) = (↑a⁻¹ : O Q) := by
  have he : Units.map (mapToOverlap P Q a b h).toMonoidHom (U P) = a := by
    apply Units.ext
    change mapToOverlap P Q a b h (U P : O P) = (a : O Q)
    rw [U_val, mapToOverlap_x]
  exact congrArg (fun r : (O Q)ˣ => (↑r⁻¹ : O Q)) he
noncomputable def toAffine (g : ℕ) (c : K) :
    O (infinity g c) →+* O (affine g c) :=
  mapToOverlap (infinity g c) (affine g c) (U (affine g c))⁻¹
    (Yo (affine g c) * (↑(U (affine g c))⁻¹ : O (affine g c)) ^ (g+1)) (by
      simpa [infinity, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X] using
        reciprocal_relation (U (affine g c)) g _ _ (affine_relation g c))
noncomputable def toInfinity (g : ℕ) (c : K) :
    O (affine g c) →+* O (infinity g c) :=
  mapToOverlap (affine g c) (infinity g c) (U (infinity g c))⁻¹
    (Yo (infinity g c) * (↑(U (infinity g c))⁻¹ : O (infinity g c)) ^ (g+1)) (by
      simpa [affine, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X] using
        from_reciprocal_relation (U (infinity g c)) g _ _ (infinity_relation g c))
theorem overlap_ext (P : K[X]) {f g : O P →+* S}
    (hx : f (Xo P) = g (Xo P)) (hy : f (Yo P) = g (Yo P))
    (hk : ∀ r, f (Ko P r) = g (Ko P r)) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (x P))
  exact chart_ext P hx hy hk
theorem toAffine_toInfinity (g : ℕ) (c : K) :
    (toAffine g c).comp (toInfinity g c) = RingHom.id _ := by
  apply overlap_ext (affine g c)
  · simp only [toInfinity, toAffine, RingHom.comp_apply, mapToOverlap_x, mapToOverlap_inv,
      inv_inv, U_val, RingHom.id_apply]
  · simp only [toInfinity, toAffine, RingHom.comp_apply, mapToOverlap_y, map_mul, map_pow,
      mapToOverlap_inv, inv_inv, RingHom.id_apply, mul_assoc]
    rw [← mul_pow, Units.inv_mul, one_pow, mul_one]
  · intro r
    simp only [toInfinity, toAffine, RingHom.comp_apply, mapToOverlap_k, RingHom.id_apply]
theorem toInfinity_toAffine (g : ℕ) (c : K) :
    (toInfinity g c).comp (toAffine g c) = RingHom.id _ := by
  apply overlap_ext (infinity g c)
  · simp only [toInfinity, toAffine, RingHom.comp_apply, mapToOverlap_x, mapToOverlap_inv,
      inv_inv, U_val, RingHom.id_apply]
  · simp only [toInfinity, toAffine, RingHom.comp_apply, mapToOverlap_y, map_mul, map_pow,
      mapToOverlap_inv, inv_inv, RingHom.id_apply, mul_assoc]
    rw [← mul_pow, Units.inv_mul, one_pow, mul_one]
  · intro r
    simp only [toInfinity, toAffine, RingHom.comp_apply, mapToOverlap_k, RingHom.id_apply]
noncomputable def overlapEquiv (g : ℕ) (c : K) : O (affine g c) ≃+* O (infinity g c) :=
  RingEquiv.ofRingHom (toInfinity g c) (toAffine g c)
    (toInfinity_toAffine g c) (toAffine_toInfinity g c)
end DotFaltOverlap
end

-- FaltChartJacobians
section
open Polynomial DotFaltOverlap
namespace DotFaltJacobians
variable {K : Type*} [Field K] [CharZero K]
theorem affine_jacobian (g : ℕ) (c : K) (hc : c ≠ 0) :
    ∃ a b : A (affine g c),
      a * (derivative (affine g c)).eval₂ (k (affine g c)) (x (affine g c)) +
      b * (2 * y (affine g c)) = 1 := by
  let P := affine g c
  let N : ℕ := 2 * g
  let C₁ := k P (c⁻¹)
  let D₁ := k P (((N : K) + 1)⁻¹)
  let T₁ := k P ((2 : K)⁻¹)
  have hcn : C₁ * k P c = 1 := by
    simpa only [C₁, map_mul, map_one] using congrArg (k P) (inv_mul_cancel₀ hc)
  have hd : ((N : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hdn : D₁ * ((N : A P) + 1) = 1 := by
    simpa only [D₁, map_mul, map_add, map_natCast, map_one] using
      congrArg (k P) (inv_mul_cancel₀ hd)
  have ht : T₁ * 2 = 1 := by
    simpa only [T₁, map_mul, map_ofNat, map_one] using
      congrArg (k P) (inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0))
  have hr : y P ^ 2 = x P ^ (N+1) + k P c := by
    have h := relation P
    change y P ^ 2 = ((X : K[X])^(N+1) + C c).eval₂ (k P) (x P) at h
    rwa [eval₂_add, eval₂_pow, eval₂_X, eval₂_C] at h
  have hp : (derivative P).eval₂ (k P) (x P) = ((N : A P) + 1) * x P ^ N := by
    change (derivative ((X : K[X])^(N+1) + C c)).eval₂ (k P) (x P) = _
    simp [derivative_add, derivative_X_pow_succ, eval₂_mul, eval₂_pow, eval₂_X]
  change ∃ a b : A P, a * (derivative P).eval₂ (k P) (x P) + b * (2 * y P) = 1
  refine ⟨- C₁ * D₁ * x P, C₁ * T₁ * y P, ?_⟩
  rw [hp]
  calc
    _ = C₁ * ((T₁ * 2) * y P ^ 2 - (D₁ * ((N : A P) + 1)) * (x P ^ N * x P)) := by ring
    _ = 1 := by
      rw [hdn, ht, one_mul, one_mul, ← pow_succ, hr]
      simpa only [add_sub_cancel_left] using hcn
theorem infinity_jacobian (g : ℕ) (c : K) :
    ∃ a b : A (infinity g c),
      a * (derivative (infinity g c)).eval₂ (k (infinity g c)) (x (infinity g c)) +
      b * (2 * y (infinity g c)) = 1 := by
  let P := infinity g c
  let N : ℕ := 2*g
  let n : A P := (N : A P) + 2
  let q := k P c
  let D₁ := k P (((N : K) + 1)⁻¹)
  let T₁ := k P ((2 : K)⁻¹)
  have hd : ((N : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hdn : D₁ * ((N : A P) + 1) = 1 := by
    simpa only [D₁, map_mul, map_add, map_natCast, map_one] using
      congrArg (k P) (inv_mul_cancel₀ hd)
  have hn : n - 1 = (N : A P) + 1 := by dsimp [n]; ring
  have ht : T₁ * 2 = 1 := by
    simpa only [T₁, map_mul, map_ofNat, map_one] using
      congrArg (k P) (inv_mul_cancel₀ (two_ne_zero : (2 : K) ≠ 0))
  have hr : y P ^ 2 = x P + q * x P ^ (N+2) := by
    have h := relation P
    change y P ^ 2 = ((X : K[X]) + C c * X^(N+2)).eval₂ (k P) (x P) at h
    rwa [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C] at h
  have hp : (derivative P).eval₂ (k P) (x P) = 1 + n * q * x P ^ (N+1) := by
    change (derivative ((X : K[X]) + C c * X^((N+1)+1))).eval₂ (k P) (x P) = _
    simp [n, q, derivative_add, derivative_X_pow_succ, eval₂_add,
      eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, Nat.cast_add, Nat.cast_one] <;> ring
  change ∃ a b : A P, a * (derivative P).eval₂ (k P) (x P) + b * (2 * y P) = 1
  refine ⟨1 + n * q * x P ^ (N+1) * D₁, - n^2 * q * x P ^ N * D₁ * T₁ * y P, ?_⟩
  rw [hp]
  let u := x P
  change (1 + n * q * u ^ (N+1) * D₁) * (1 + n * q * u ^ (N+1)) +
    (-n^2*q*u^N*D₁*T₁*y P) * (2*y P) = 1
  calc
    _ = 1 + n*q*u^N * (u + D₁ * (u*(1+n*q*u^(N+1)) - n*(T₁*2)*y P^2)) := by
      simp only [pow_succ u N]
      ring
    _ = 1 := by
      rw [ht, mul_one, hr]
      have he : u*(1+n*q*u^(N+1)) - n*(x P + q*x P^(N+2)) = -(n-1)*u := by
        change u*(1+n*q*u^(N+1)) - n*(u + q*u^(N+2)) = _
        rw [show N+2 = (N+1)+1 by omega, pow_succ u (N+1)]
        ring
      rw [he, neg_mul, mul_neg, ← mul_assoc D₁, hn, hdn, one_mul, add_neg_cancel, mul_zero, add_zero]
end DotFaltJacobians
end

-- FaltBranchCancellation
section
open Polynomial DotFaltOverlap
namespace DotFaltBranchCancellation
variable {R S : Type*} [CommRing R] [CommRing S]
theorem descends_from_two_denominators (f : R →+* S) (hf : Function.Injective f)
    (scale J C B : R) (m e : ℕ) (hc : IsCoprime scale J)
    (hmatch : (f J)^e * f C = (f scale)^m * f B) :
    ∃ a : R, C = scale^m*a := by
  have hR : J^e * C = scale^m * B := by
    apply hf
    simpa only [map_mul, map_pow] using hmatch
  have hd : scale^m ∣ J^e*C := ⟨B, hR⟩
  exact (hc.pow_left.pow_right).dvd_of_dvd_mul_left hd
theorem affine_coprime {K : Type*} [Field K] [CharZero K]
    (g : ℕ) (c : K) (hc : c ≠ 0) :
    IsCoprime (-(2*y (affine g c)))
      ((derivative (affine g c)).eval₂ (k (affine g c)) (x (affine g c))) := by
  obtain ⟨a,b,h⟩ := DotFaltJacobians.affine_jacobian g c hc
  refine ⟨-b,a,?_⟩
  rw [neg_mul_neg, add_comm]
  exact h
theorem actual_branch_coefficient {K : Type*} [Field K] [CharZero K]
    (g : ℕ) (c : K) (hc : c ≠ 0)
    (f : A (affine g c) →+* S) (hf : Function.Injective f)
    (C B : A (affine g c)) (m e : ℕ)
    (hmatch : let J := (derivative (affine g c)).eval₂ (k (affine g c)) (x (affine g c))
              (f J)^e * f C = (f (-(2*y (affine g c))))^m * f B) :
    ∃ a : A (affine g c), C = (-(2*y (affine g c)))^m*a :=
  descends_from_two_denominators f hf _ _ C B m e (affine_coprime g c hc) hmatch
end DotFaltBranchCancellation
end

-- FaltSurvivingTransfer
section
open PowerSeries
namespace DotFaltSurvivingTransfer
variable {F : Type*} [Field F] [CharZero F]
theorem surviving_reparametrize (m : ℕ) (P T B : PowerSeries F)
    (hP : PowerSeries.X^m ∣ P) (hT : T.constantCoeff = 0) :
    (B * P.subst T).coeff m =
      B.constantCoeff * T.coeff 1 ^ m * P.coeff m := by
  obtain ⟨Q, hQ⟩ := PowerSeries.X_dvd_iff.mpr hT
  rw [hQ]
  have h0 : (PowerSeries.X * Q).constantCoeff = 0 := by simp
  rw [DotFaltActualInfinityJet.first_surviving_coeff m B hP h0]
  simp only [PowerSeries.coeff_one_mul, PowerSeries.coeff_one_X,
    PowerSeries.constantCoeff_X, mul_zero, one_mul, add_zero]
theorem finite_scaled_jet (m : ℕ) (P T : PowerSeries F)
    (scale J : F) (hP : PowerSeries.X^m ∣ P) (hT : T.constantCoeff = 0)
    (hT1 : T.coeff 1 = (scale * J)⁻¹)
    (hs : scale ≠ 0) (hJ : J ≠ 0) :
    J^m * PowerSeries.coeff m (P.subst T) * scale^m = P.coeff m := by
  have h := surviving_reparametrize m P T 1 hP hT
  simp only [one_mul, map_one] at h
  rw [h, hT1, mul_inv, mul_pow, inv_pow, inv_pow]
  calc
    _ = (J^m * (J^m)⁻¹) * (scale^m * (scale^m)⁻¹) * P.coeff m := by ring
    _ = _ := by simp [pow_ne_zero _ hJ, pow_ne_zero _ hs]
theorem infinity_scaled_jet (m h A B : ℕ) (P T M : PowerSeries F)
    (u v J W scale : F) (hP : PowerSeries.X^m ∣ P) (hT : T.constantCoeff = 0)
    (hT1 : T.coeff 1 = -(u^h/J) / scale)
    (hM : M.constantCoeff = v^A * (-v)^B)
    (hJ : J ≠ 0) (hW : v^2 = u*W) :
    v^(A+B+2*h*m) * (P.coeff m / scale^m) =
      (-J)^m * W^(h*m) * (((-1 : F)^B) * (M*P.subst T).coeff m) := by
  have hcoef := surviving_reparametrize m P T M hP hT
  have hmatch : (-1:F)^B * (M*P.subst T).coeff m =
      v^(A+B) * (-(u^h/J))^m * (P.coeff m / scale^m) := by
    rw [hcoef, hT1, hM, div_pow, show -v = (-1:F)*v by ring, mul_pow, pow_add]
    have hsign : ((-1:F)^B)*((-1:F)^B) = 1 := by
      rw [← mul_pow]; norm_num
    simp only [div_eq_mul_inv]
    calc
      _ = (((-1:F)^B)*((-1:F)^B)) * (v^A*v^B) *
          ((-(u^h * J⁻¹))^m * (P.coeff m * (scale^m)⁻¹)) := by ring
      _ = _ := by rw [hsign, one_mul]; ring
  have he := DotFaltAuxiliarySection.anti_infinity_jet_scale h m A B u v J W
    (P.coeff m/scale^m) ((-1:F)^B * (M*P.subst T).coeff m) hJ hW hmatch
  simpa only [Nat.mul_assoc] using he
end DotFaltSurvivingTransfer
end

-- FaltActualFiniteBranch
section
namespace DotFaltActualInfinityJet
open Polynomial DotFaltOverlap
variable {F : Type*} [Field F] [CharZero F]
theorem finite_branch_scaled_parameter (G : F[X]) (U : PowerSeries F)
    (x₀ y₀ : F) (hU : U.constantCoeff = x₀)
    (hG : Polynomial.aeval U G = (PowerSeries.C (-y₀)+PowerSeries.X)^2)
    (hy : y₀ ≠ 0) (hJ : G.derivative.eval x₀ ≠ 0) :
    let τ := PowerSeries.C ((4*y₀^2)⁻¹) * (U-PowerSeries.C x₀)
    PowerSeries.constantCoeff τ = 0 ∧
      PowerSeries.coeff 1 τ = ((-(2*y₀))*G.derivative.eval x₀)⁻¹ := by
  intro τ
  obtain ⟨ht₀,ht₁⟩ := finite_branch_horizontal_leading G U x₀ y₀ hU hG hy hJ
  have h := scaled_horizontal_eq U x₀ y₀ hy
  change _ = PowerSeries.C (-(2*y₀))*τ at h
  have h0 : PowerSeries.constantCoeff τ = 0 := by
    change PowerSeries.constantCoeff
      (PowerSeries.C ((4*y₀^2)⁻¹) * (U - PowerSeries.C x₀) : PowerSeries F) = 0
    simp only [map_mul,map_sub,hU,PowerSeries.constantCoeff_C,sub_self,mul_zero]
  refine ⟨h0,?_⟩
  rw [h, PowerSeries.coeff_one_mul] at ht₁
  have he : (PowerSeries.coeff 1 τ)*(-(2*y₀)) = (G.derivative.eval x₀)⁻¹ := by
    simpa using ht₁
  have hs : -(2*y₀) ≠ (0:F) := neg_ne_zero.mpr (mul_ne_zero (by norm_num) hy)
  calc
    _ = ((PowerSeries.coeff 1 τ)*(-(2*y₀)))*(-(2*y₀))⁻¹ := by
      rw [mul_assoc,mul_inv_cancel₀ hs,mul_one]
    _ = _ := by rw [he, mul_inv, mul_comm]
theorem actual_finite_branch_jet (g m : ℕ) (c : ℚ) (hc : c ≠ 0)
    (f : A (affine g c) →+* F) (hf : Function.Injective f)
    (hy : f (y (affine g c)) ≠ 0)
    (hJ : f ((derivative (affine g c)).eval₂ (k (affine g c)) (x (affine g c))) ≠ 0)
    {I : Type*} (T : Finset I) (α : I → A (affine g c)) (i j r s : I → ℕ)
    (hrows : ∀ n < m,
      (finiteAffineNumerator (2*g+1) m (x (affine g c)) (y (affine g c))
        T α i j r s).coeff n = 0) :
    ∃ a : A (affine g c),
      (finiteAffineNumerator (2*g+1) m (x (affine g c)) (y (affine g c))
        T α i j r s).coeff m = (-(2*y (affine g c)))^m*a := by
  let P := affine g c
  let R := A P
  let x₀ : R := x P
  let y₀ : R := y P
  let c₀ : R := k P c
  let d := 2*g+1
  let G : R[X] := X^d + C c₀
  let J : R := (derivative P).eval₂ (k P) x₀
  have hGJ : G.derivative.eval x₀ = J := by
    have hmap : P.map (k P) = G := by
      change (((X : ℚ[X])^d+C c).map (k P)) = X^d+C (k P c)
      simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rw [← hmap, Polynomial.derivative_map, Polynomial.eval_map] <;> rfl
  have hcurve : y₀^2 = x₀^d+c₀ := by
    have hr := relation P
    change y₀^2 = (X^d+C c).eval₂ (k P) x₀ at hr
    simpa only [eval₂_add,eval₂_pow,eval₂_X,eval₂_C] using hr
  have hRG : G.eval x₀ = y₀^2 := by simpa [G] using hcurve.symm
  let S := Localization.Away J
  have : IsLocalization.Away (G.derivative.eval x₀) S := by rw [hGJ]; infer_instance
  let inS := algebraMap R S
  let L : S →+* F := IsLocalization.Away.lift J (g := f) (isUnit_iff_ne_zero.mpr hJ)
  have hL (a : R) : L (inS a) = f a := IsLocalization.Away.lift_eq J _ _
  have hRG' : G.eval x₀ = (-y₀)^2 := by simpa only [neg_sq] using hRG
  obtain ⟨U,hU,hV,_⟩ := DotFaltInfinityJet.implicit_chart_series_away G x₀ (-y₀) hRG' S
  let U' : PowerSeries F := U.map L
  let V : PowerSeries S := PowerSeries.C (-inS y₀)+PowerSeries.X
  let V' : PowerSeries F := PowerSeries.C (-f y₀)+PowerSeries.X
  have hU' : U'.constantCoeff = f x₀ := by
    change PowerSeries.constantCoeff (PowerSeries.map L U) = f x₀
    rw [← PowerSeries.coeff_zero_eq_constantCoeff,PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff,hU,hL]
  have hV' : V'^2 = U'^d+PowerSeries.C (f c₀) := by
    have hh : U^d+PowerSeries.C (inS c₀) = V^2 := by
      have hconst (z : S) : (algebraMap S (PowerSeries S)) z = PowerSeries.C z := rfl
      simpa only [G,V,Polynomial.map_add,Polynomial.map_pow,Polynomial.map_X,
        Polynomial.map_C,map_add,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,
        map_neg,hconst] using hV
    have he := congrArg (PowerSeries.map L) hh.symm
    simpa only [V,V',U',map_add,map_mul,map_pow,PowerSeries.map_C,
      PowerSeries.map_X,map_neg,hL] using he
  let G' : F[X] := X^d+C (f c₀)
  have hG' : Polynomial.aeval U' G' = (PowerSeries.C (-f y₀)+PowerSeries.X)^2 := by
    have hconst (z : F) : (algebraMap F (PowerSeries F)) z = PowerSeries.C z := rfl
    simpa only [G',V',map_add,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,hconst] using hV'.symm
  have hJ' : G'.derivative.eval (f x₀) = f J := by
    rw [← hGJ]
    simp [G',G,Polynomial.derivative_X_pow,Polynomial.eval_mul, map_mul,map_pow]
  have hcurve' : (f y₀)^2 = (f x₀)^d+f c₀ := by
    simpa only [map_pow,map_add] using congrArg f hcurve
  let τ := PowerSeries.C ((4*(f y₀)^2)⁻¹)*(U'-PowerSeries.C (f x₀))
  have ht : PowerSeries.constantCoeff τ = 0 ∧
      PowerSeries.coeff 1 τ = ((-(2*f y₀))*f J)⁻¹ := by
    simpa only [τ,hJ'] using
      finite_branch_scaled_parameter G' U' (f x₀) (f y₀) hU' hG' hy (by rw [hJ']; exact hJ)
  let N := finiteAffineNumerator d m x₀ y₀ T α i j r s
  let A₀ : PowerSeries F :=
    ∑ a ∈ T, PowerSeries.C (f (α a)) * (PowerSeries.C (f x₀))^(i a) *
      (PowerSeries.C (f y₀))^(j a) * (scaledAffineX (f x₀) (f y₀))^(r a) *
      (scaledAffineY d (f x₀) (f y₀))^(s a)
  have hcoeff (n : ℕ) (hn : n ≤ m) : f (N.coeff n) = A₀.coeff n :=
    finiteAffineNumerator_coeff_map f d m n x₀ y₀ hn T α i j r s
  have hvanish : PowerSeries.X^m ∣ A₀ := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro n hn
    rw [← hcoeff n hn.le]
    change f ((finiteAffineNumerator (2*g+1) m (x P) (y P) T α i j r s).coeff n) = 0
    rw [hrows n hn,map_zero]
  let B₀ : PowerSeries S :=
    ∑ a ∈ T, PowerSeries.C (inS (α a)) * (PowerSeries.C (inS x₀))^(i a) *
      (PowerSeries.C (inS y₀))^(j a) * U^(r a) * V^(s a)
  have hBmatch : B₀.map L = A₀.subst τ := by
    have hm := scaledAffine_numerator_matches d (f c₀) (f x₀) (f y₀)
      hy hcurve' U' V' hU' (by simp [V']) hV' T (f ∘ α) i j r s
    rw [show A₀.subst τ = _ from hm]
    change PowerSeries.map L B₀ = _
    simp only [B₀,V,U',V',map_sum,map_mul,map_pow,map_add,PowerSeries.map_C,
      PowerSeries.map_X,map_neg,hL,Function.comp_apply]
  obtain ⟨e,b,hb⟩ := IsLocalization.Away.surj J (B₀.coeff m)
  have hb' : PowerSeries.coeff m (A₀.subst τ)*(f J)^e = f b := by
    have hh := congrArg L hb
    simp only [map_mul,map_pow] at hh
    change L (B₀.coeff m) * (L (inS J))^e = L (inS b) at hh
    rw [hL,hL] at hh
    rw [← hBmatch,PowerSeries.coeff_map]
    exact hh
  have hs : -(2*f y₀) ≠ (0:F) := neg_ne_zero.mpr (mul_ne_zero (by norm_num) hy)
  have hscale := DotFaltSurvivingTransfer.finite_scaled_jet m A₀ τ
    (-(2*f y₀)) (f J) hvanish ht.1 ht.2 hs hJ
  have he : (f J)^e * f (N.coeff m) = (f (-(2*y₀)))^m * f (J^m*b) := by
    rw [hcoeff m le_rfl, ← hscale,map_mul,map_pow,map_neg,map_mul,map_ofNat]
    calc
      _ = (-(2*f y₀))^m * ((f J)^m *
        (PowerSeries.coeff m (A₀.subst τ)*(f J)^e)) := by ring
      _ = _ := by rw [hb']
  exact DotFaltBranchCancellation.actual_branch_coefficient g c hc f hf
    (N.coeff m) (J^m*b) m e he
end DotFaltActualInfinityJet
end

-- FaltActualChartRow
section
namespace DotFaltActualInfinityJet
open Polynomial DotFaltOverlap
noncomputable def reducedToAffine (g : ℕ) (c : ℚ) :
    RationalJetRing (2*g+1) c →+* A (affine g c) :=
  (QuadraticAlgebra.lift
    (⟨y (affine g c), by
      have h := AdjoinRoot.eval₂_root (X^2-C (affine g c))
      simp only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero] at h
      rw [← pow_two, zero_smul, add_zero, Algebra.smul_def, mul_one]
      exact h⟩ : {a : A (affine g c) // a*a =
        affine g c • 1 + (0 : ℚ[X]) • a})).toRingHom
@[simp] theorem reducedToAffine_X (g : ℕ) (c : ℚ) :
    reducedToAffine g c (rationalJetX (2*g+1) c) = x (affine g c) := by
  change (X : ℚ[X]) • (1 : A (affine g c)) + (0 : ℚ[X]) • y (affine g c) = _
  simp [x, Algebra.smul_def]
@[simp] theorem reducedToAffine_Y (g : ℕ) (c : ℚ) :
    reducedToAffine g c (rationalJetY (2*g+1) c) = y (affine g c) := by
  change (0 : ℚ[X]) • (1 : A (affine g c)) + (1 : ℚ[X]) • y (affine g c) = _
  simp
variable {I : Type*}
theorem reducedToAffine_coeff (g m n : ℕ) (c : ℚ)
    (α : I →₀ ℚ) (i j r s : I → ℕ) :
    let a := fun t => (⟨C (α t),0⟩ : RationalJetRing (2*g+1) c)
    let N := finiteAffineNumerator (2*g+1) m (rationalJetX (2*g+1) c)
      (rationalJetY (2*g+1) c) α.support a i j r s
    reducedToAffine g c (N.coeff n) =
      (finiteAffineNumerator (2*g+1) m (x (affine g c)) (y (affine g c))
        α.support (reducedToAffine g c ∘ a) i j r s).coeff n := by
  intro a N
  rw [← Polynomial.coeff_map]
  apply congrArg (fun p : (A (affine g c))[X] => p.coeff n)
  change Polynomial.mapRingHom (reducedToAffine g c)
    (∑ t ∈ α.support, C (a t) * (C (rationalJetX (2*g+1) c))^(i t) *
      (C (rationalJetY (2*g+1) c))^(j t) *
      (finiteAffineX (rationalJetX (2*g+1) c) (rationalJetY (2*g+1) c))^(r t) *
      (finiteAffineY (2*g+1) m (rationalJetX (2*g+1) c) (rationalJetY (2*g+1) c))^(s t)) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [map_mul,map_pow]
  change (C (a t)).map (reducedToAffine g c) *
    ((C (rationalJetX (2*g+1) c)).map (reducedToAffine g c))^(i t) *
    ((C (rationalJetY (2*g+1) c)).map (reducedToAffine g c))^(j t) *
    ((finiteAffineX (rationalJetX (2*g+1) c) (rationalJetY (2*g+1) c)).map
      (reducedToAffine g c))^(r t) *
    ((finiteAffineY (2*g+1) m (rationalJetX (2*g+1) c) (rationalJetY (2*g+1) c)).map
      (reducedToAffine g c))^(s t) = _
  simp only [Polynomial.map_C, finiteAffineX_map, finiteAffineY_map,
    reducedToAffine_X, reducedToAffine_Y, Function.comp_apply]
theorem lowerKernel_branch_descends {F : Type*} [Field F] [CharZero F]
    (g m : ℕ) (c : ℚ) (hc : c ≠ 0)
    (f : A (affine g c) →+* F) (hf : Function.Injective f)
    (hy : f (y (affine g c)) ≠ 0)
    (hJ : f ((derivative (affine g c)).eval₂ (k (affine g c)) (x (affine g c))) ≠ 0)
    (α : I →₀ ℚ) (i j r s : I → ℕ)
    (hα : α ∈ actualLowerKernels (2*g+1) m c i j r s m) :
    let a := fun t => (⟨C (α t),0⟩ : RationalJetRing (2*g+1) c)
    ∃ z : A (affine g c),
      (finiteAffineNumerator (2*g+1) m (x (affine g c)) (y (affine g c))
        α.support (reducedToAffine g c ∘ a) i j r s).coeff m =
        (-(2*y (affine g c)))^m*z := by
  intro a
  apply actual_finite_branch_jet g m c hc f hf hy hJ
  intro n hn
  have hz := (mem_actualLowerKernels_iff (2*g+1) m c i j r s m α).mp hα n hn
  let N := finiteAffineNumerator (2*g+1) m (rationalJetX (2*g+1) c)
    (rationalJetY (2*g+1) c) α.support a i j r s
  have hr := actualJetRow_eq_finite_coeff (2*g+1) m c i j r s n α
  have hp : ((N.coeff n).re,(N.coeff n).im) = (0 : ℚ[X] × ℚ[X]) := hr.symm.trans hz
  have hN : N.coeff n = 0 := by
    apply QuadraticAlgebra.ext
    · exact congrArg Prod.fst hp
    · exact congrArg Prod.snd hp
  rw [← reducedToAffine_coeff g m n c α i j r s, hN, map_zero]
end DotFaltActualInfinityJet
end

-- FaltActualChartEquiv
section
namespace DotFaltActualInfinityJet
open Polynomial DotFaltOverlap
noncomputable def affineToReduced (g : ℕ) (c : ℚ) :
    A (affine g c) →+* RationalJetRing (2*g+1) c :=
  AdjoinRoot.lift (algebraMap ℚ[X] (RationalJetRing (2*g+1) c))
    (rationalJetY (2*g+1) c) (by
    simp only [eval₂_sub,eval₂_pow,eval₂_X,eval₂_C,sub_eq_zero]
    change (⟨0,1⟩ : RationalJetRing (2*g+1) c)^2 = ⟨affine g c,0⟩
    rw [pow_two]
    exact QuadraticAlgebra.omega_mul_omega_eq_mk)
@[simp] theorem affineToReduced_of (g : ℕ) (c : ℚ) (p : ℚ[X]) :
    affineToReduced g c (AdjoinRoot.of (X^2-C (affine g c)) p) =
      (⟨p,0⟩ : RationalJetRing (2*g+1) c) := by
  rw [affineToReduced, AdjoinRoot.lift_of]
  rfl
@[simp] theorem affineToReduced_X (g : ℕ) (c : ℚ) :
    affineToReduced g c (x (affine g c)) = rationalJetX (2*g+1) c := by
  rw [x,affineToReduced_of] <;> rfl
@[simp] theorem affineToReduced_Y (g : ℕ) (c : ℚ) :
    affineToReduced g c (y (affine g c)) = rationalJetY (2*g+1) c := by
  rw [affineToReduced, y, AdjoinRoot.lift_root]
theorem reducedToAffine_pair (g : ℕ) (c : ℚ)
    (z : RationalJetRing (2*g+1) c) :
    reducedToAffine g c z =
      AdjoinRoot.of (X^2-C (affine g c)) z.re +
      AdjoinRoot.of (X^2-C (affine g c)) z.im * y (affine g c) := by
  change z.re • (1 : A (affine g c)) + z.im • y (affine g c) = _
  rw [Algebra.smul_def, mul_one, Algebra.smul_def] <;> rfl
theorem affineToReduced_left (g : ℕ) (c : ℚ) :
    Function.LeftInverse (affineToReduced g c) (reducedToAffine g c) := by
  intro z
  rw [reducedToAffine_pair,map_add,map_mul,affineToReduced_of,affineToReduced_of,
    affineToReduced_Y]
  ext <;> simp [rationalJetY]
theorem affineToReduced_right (g : ℕ) (c : ℚ) :
    Function.RightInverse (affineToReduced g c) (reducedToAffine g c) := by
  have h : (reducedToAffine g c).comp (affineToReduced g c) =
      RingHom.id (A (affine g c)) := by
    apply chart_ext (affine g c)
    · simp
    · simp
    · intro a
      change reducedToAffine g c
        (affineToReduced g c (AdjoinRoot.of (X^2-C (affine g c)) (C a))) =
          AdjoinRoot.of (X^2-C (affine g c)) (C a)
      rw [affineToReduced_of,reducedToAffine_pair]
      simp
  intro z
  exact DFunLike.congr_fun h z
noncomputable def reducedAffineEquiv (g : ℕ) (c : ℚ) :
    RationalJetRing (2*g+1) c ≃+* A (affine g c) :=
  { toFun := reducedToAffine g c
    invFun := affineToReduced g c
    left_inv := affineToReduced_left g c
    right_inv := affineToReduced_right g c
    map_mul' := map_mul _
    map_add' := map_add _ }
end DotFaltActualInfinityJet
end
