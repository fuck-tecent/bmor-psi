import Mathlib
import Conjectures.Erdos.P1083.Part002
import Conjectures.Erdos.P1083.Part007
import Conjectures.Erdos.P1083.Part008
import Conjectures.Erdos.P1083.Part015

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- OAI.NumberTheory.PiExponent.LocalAlgebra.CumulativeHilbertSections
noncomputable section
namespace OAI
noncomputable section
namespace PiExponentJets.W25
open MvPolynomial DirectSum
open PiExponentJets.W24 PiExponentJets.W64
local instance ddLocal46x6z0 {σ : Type*} {R : Type*} [CommSemiring R] : GradedAlgebra (MvPolynomial.homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
variable {k σ : Type*} [Field k]
theorem restrictTotalDegree_eq_iSup_homogeneous (n : ℕ) :
    restrictTotalDegree σ k n =
      ⨆ j : Fin (n + 1), homogeneousSubmodule σ k j.val := by
  classical
  apply le_antisymm
  · intro p hp
    have hpdegree : p.totalDegree ≤ n := (mem_restrictTotalDegree σ _ _).mp hp
    have hsum : (∑ j ∈ Finset.range (p.totalDegree + 1), homogeneousComponent j p) ∈
        ⨆ j : Fin (n + 1), homogeneousSubmodule σ k j.val := by
      apply Submodule.sum_mem
      intro j hj
      have hjdegree : j ≤ n :=
        (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hpdegree
      exact (le_iSup (fun a : Fin (n + 1) => homogeneousSubmodule σ k a.val)
        ⟨j, Nat.lt_succ_of_le hjdegree⟩) (homogeneousComponent_mem j p)
    simpa only [sum_homogeneousComponent] using hsum
  · apply iSup_le
    intro j p hp
    apply (mem_restrictTotalDegree σ _ _).mpr
    exact (show p.IsHomogeneous j.val from hp).totalDegree_le.trans
      (Nat.le_of_lt_succ j.isLt)
theorem quotientDegreeFiltration_eq_iSup_sections
    (I : Ideal (MvPolynomial σ k)) (n : ℕ) :
    quotientDegreeFiltration I n =
      ⨆ j : Fin (n + 1), quotientSection I j.val := by
  unfold quotientDegreeFiltration quotientSection
  rw [restrictTotalDegree_eq_iSup_homogeneous, Submodule.map_iSup]
theorem cumulativeSectionMap_injective (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (n : ℕ) :
    Function.Injective
      (DirectSum.coeLinearMap (fun j : Fin (n + 1) => quotientSection I j.val)) :=
  ((quotientSection_iSupIndep I hI).comp Fin.val_injective).dfinsupp_lsum_injective
theorem cumulativeSectionMap_range (I : Ideal (MvPolynomial σ k)) (n : ℕ) :
    LinearMap.range
        (DirectSum.coeLinearMap (fun j : Fin (n + 1) => quotientSection I j.val)) =
      quotientDegreeFiltration I n := by
  rw [DirectSum.range_coeLinearMap, quotientDegreeFiltration_eq_iSup_sections]
def cumulativeHomogeneousQuotientEquiv (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (n : ℕ) :
    (⨁ j : Fin (n + 1), quotientSection I j.val) ≃ₗ[k]
      quotientDegreeFiltration I n :=
  (LinearEquiv.ofInjective
    (DirectSum.coeLinearMap (fun j : Fin (n + 1) => quotientSection I j.val))
    (cumulativeSectionMap_injective I hI n)).trans
      (LinearEquiv.ofEq _ _ (cumulativeSectionMap_range I n))
@[simp] theorem cumulativeHomogeneousQuotientEquiv_apply
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (n : ℕ)
    (x : ⨁ j : Fin (n + 1), quotientSection I j.val) :
    (cumulativeHomogeneousQuotientEquiv I hI n x : MvPolynomial σ k ⧸ I) =
      DirectSum.coeLinearMap (fun j : Fin (n + 1) => quotientSection I j.val) x := rfl
variable [Finite σ]
theorem quotientDegreeFiltration_finrank_eq_sum_fin
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (n : ℕ) :
    Module.finrank k (quotientDegreeFiltration I n) =
      ∑ j : Fin (n + 1), Module.finrank k (quotientSection I j.val) := by
  rw [← (cumulativeHomogeneousQuotientEquiv I hI n).finrank_eq,
    Module.finrank_directSum]
theorem quotientDegreeFiltration_finrank_eq_sum
    (I : Ideal (MvPolynomial σ k))
    (hI : I.IsHomogeneous (homogeneousSubmodule σ k)) (n : ℕ) :
    Module.finrank k (quotientDegreeFiltration I n) =
      ∑ j ∈ Finset.range (n + 1), Module.finrank k (quotientSection I j) := by
  rw [quotientDegreeFiltration_finrank_eq_sum_fin I hI n]
  exact Fin.sum_univ_eq_sum_range
    (fun j : ℕ => Module.finrank k (quotientSection I j)) (n + 1)
end PiExponentJets.W25
end
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.ClosedPointLocalDimension
noncomputable section
namespace OAI
namespace PiExponentJets.W29
section GoingDownHeight
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [Algebra.HasGoingDown A B]
theorem under_height_le_of_goingDown (P : Ideal B) [P.IsPrime] :
    (P.under A).height ≤ P.height := by
  rw [PrimeSpectrum.height_eq_orderHeight (⟨P.under A, inferInstance⟩ : PrimeSpectrum A),
    PrimeSpectrum.height_eq_orderHeight (⟨P, inferInstance⟩ : PrimeSpectrum B)]
  apply Order.height_le
  intro l hl
  let : P.LiesOver l.last.asIdeal := ⟨congrArg PrimeSpectrum.asIdeal hl⟩
  obtain ⟨L, hlen, hlast, _⟩ := Ideal.exists_ltSeries_of_hasGoingDown l P
  have h : (L.length : ℕ∞) ≤ Order.height (⟨P, inferInstance⟩ : PrimeSpectrum B) :=
    Order.length_le_height (le_of_eq hlast)
  simpa only [hlen] using h
end GoingDownHeight
variable (k B : Type*) [Field k] [CommRing B] [IsDomain B]
  [Algebra k B] [Algebra.FiniteType k B]
include k
theorem affineDomain_maximal_height (m : Ideal B) [m.IsMaximal] :
    (m.height : WithBot ℕ∞) = ringKrullDim B := by
  obtain ⟨d, g, hg, hfin, hdim⟩ := W24.exists_finite_normalization_with_dimension k B
  let A := MvPolynomial (Fin d) k
  let : Algebra A B := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral A B := ⟨hfin.to_isIntegral⟩
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).mpr hg
  have : IsIntegrallyClosed A := inferInstance
  have : Algebra.HasGoingDown A B := inferInstance
  let p : Ideal A := m.under A
  have : p.IsMaximal := by
    dsimp [p]
    infer_instance
  have hp : p.height = (d : ℕ∞) :=
    PiExponentSiegelAux.W09.polynomialMaximal_height k d p
  have hlo : (d : ℕ∞) ≤ m.height := by
    rw [← hp]
    exact under_height_le_of_goingDown m
  apply le_antisymm
  · exact Ideal.height_le_ringKrullDim_of_ne_top
      (Ideal.IsMaximal.ne_top (inferInstance : m.IsMaximal))
  · rw [hdim]
    exact WithBot.coe_le_coe.mpr hlo
theorem closedPoint_local_dimension (m : Ideal B) [m.IsMaximal] :
    ringKrullDim (Localization.AtPrime m) = ringKrullDim B := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height m (Localization.AtPrime m)]
  exact affineDomain_maximal_height k B m
end PiExponentJets.W29
end OAI
end

-- OAI.NumberTheory.PiExponent.LocalAlgebra.AffinePrimeDimensionBridge
noncomputable section
namespace OAI
noncomputable section
namespace PiExponentJets.W24
theorem affine_prime_dimension_of_closedPoint_presentation
    (k B β C : Type*) [Field k] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] [Finite β]
    [CommRing C] [IsDomain C] [Algebra k C] [Algebra B C]
    [Algebra (FractionRing (MvPolynomial β k)) C]
    [IsScalarTower k B C]
    [IsScalarTower k (FractionRing (MvPolynomial β k)) C]
    [FaithfulSMul B C]
    [Algebra.FiniteType (FractionRing (MvPolynomial β k)) C]
    (q : Ideal B) [q.IsPrime]
    (b : β → q.ResidueField) (hb : IsTranscendenceBasis k b)
    (M : Submonoid B) [IsLocalization M C]
    (m : Ideal C) [m.IsMaximal]
    (e : Localization.AtPrime q ≃+* Localization.AtPrime m) :
    (q.height : WithBot ℕ∞) + ringKrullDim (B ⧸ q) = ringKrullDim B := by
  have he : (q.height : WithBot ℕ∞) = ringKrullDim C := by
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height q (Localization.AtPrime q),
      e.ringKrullDim, W29.closedPoint_local_dimension (FractionRing (MvPolynomial β k)) C m]
  have hd := coefficient_localization_dimension k (FractionRing (MvPolynomial β k)) B C M
    (rational_coefficient_trdeg_lt_aleph0 k β)
  rw [coefficient_trdeg_eq_prime_quotient_dimension k B β q b hb] at hd
  exact he.symm ▸ hd
end PiExponentJets.W24
end
end OAI
end

-- DistinctDistances.TrackA.GradedNormalizationRankSupport
noncomputable section
namespace DistinctDistances.TrackA
noncomputable section
theorem graded_common_degree_rank_independent
    {K A M : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    [AddCommGroup M] [Module K M] [Module A M] [Module.Finite A M]
    (𝓐 : ℕ → Submodule K A) [GradedAlgebra 𝓐]
    (𝓜 : ℕ → Submodule K M) [DirectSum.Decomposition 𝓜]
    [SetLike.GradedSMul 𝓐 𝓜]
    {a : A} (ha0 : a ≠ 0) (ha1 : a ∈ 𝓐 1) :
    ∃ D : ℕ, ∃ w : Fin (Module.finrank A M) → M,
      LinearIndependent A w ∧ ∀ i, w i ∈ 𝓜 D := by
  letI : Module (FractionRing A) (LocalizedModule (nonZeroDivisors A) M) :=
    LocalizedModule.moduleOfIsLocalization
  let f := LocalizedModule.mkLinearMap (nonZeroDivisors A) M
  obtain ⟨v, _, _, hhom, hv⟩ :=
    OAI.Erdos970.WeightedTorusJets.Geometry.exists_homogeneous_generic_basis
      (F := FractionRing A) 𝓜 f
  have hr : Module.finrank (FractionRing A) (LocalizedModule (nonZeroDivisors A) M) =
      Module.finrank A M :=
    OAI.Erdos970.WeightedTorusJets.Geometry.generic_fiber_finrank_eq (F := FractionRing A) f
  have h := OAI.Erdos970.WeightedTorusJets.Geometry.exists_common_degree_independent
    𝓐 𝓜 ha0 ha1 hv hhom
  rw [hr] at h
  exact h
end
end DistinctDistances.TrackA
end

-- DistinctDistances.TrackB.IncidenceHilbert
noncomputable section
namespace DistinctDistances.TrackB
open scoped BigOperators
abbrev BaseHilbertPolynomial := MvPolynomial (Fin 2) ℚ
abbrev IncidenceHilbertPolynomial := MvPolynomial (Fin 3) ℚ
noncomputable def shiftedBaseHilbert (H : BaseHilbertPolynomial) (da dell : ℤ) :
    IncidenceHilbertPolynomial :=
  MvPolynomial.bind₁ (fun i : Fin 2 =>
    if i = 0 then MvPolynomial.X (0 : Fin 3) + MvPolynomial.C (da : ℚ)
    else MvPolynomial.X (1 : Fin 3) + MvPolynomial.C (dell : ℚ)) H
noncomputable def shiftedProjectiveHilbert (n m : ℕ) : IncidenceHilbertPolynomial :=
  MvPolynomial.C ((n.factorial : ℚ)⁻¹) *
    ∏ k ∈ Finset.range n,
      (MvPolynomial.X (2 : Fin 3) + MvPolynomial.C ((n : ℚ) - (m : ℚ) - (k : ℚ)))
noncomputable def exteriorHilbertTerm (e m : ℕ) (H : BaseHilbertPolynomial) :
    IncidenceHilbertPolynomial :=
  ∑ delta ∈ Finset.range 2,
    ∑ k ∈ Finset.range (e + 1),
      ∑ l ∈ Finset.range (m + 1),
        ∑ beta ∈ Finset.range (m + 1),
          if delta + k + l + beta = m then
            MvPolynomial.C ((-1 : ℚ) ^ (l + beta) * (e.choose k : ℚ)) *
              shiftedBaseHilbert H
                (-((k : ℤ) + 2 * (l : ℤ) + (beta : ℤ))) (beta : ℤ)
          else 0
noncomputable def koszulIncidenceHilbert (e : ℕ) (H : BaseHilbertPolynomial) :
    IncidenceHilbertPolynomial :=
  ∑ m ∈ Finset.range e,
    MvPolynomial.C ((-1 : ℚ) ^ m) *
      exteriorHilbertTerm e m H * shiftedProjectiveHilbert (e.choose 2) m
noncomputable def mixedHilbertCoefficient (H : BaseHilbertPolynomial) (p q : ℕ) : ℚ :=
  (p.factorial : ℚ) * (q.factorial : ℚ) *
    H.coeff (Finsupp.single (0 : Fin 2) p + Finsupp.single (1 : Fin 2) q)
noncomputable def pointParameterCoefficient
    (H : IncidenceHilbertPolynomial) (pointExp parameterExp : ℕ) : ℚ :=
  (pointExp.factorial : ℚ) * (parameterExp.factorial : ℚ) *
    H.coeff
      (Finsupp.single (1 : Fin 3) parameterExp + Finsupp.single (2 : Fin 3) pointExp)
namespace IncidenceBinomial
theorem coeff_toMvPolynomial {σ : Type*} (P : Polynomial ℚ) (i : σ) (K : ℕ) :
    (P.toMvPolynomial i).coeff (Finsupp.single i K) = P.coeff K := by
  classical
  rw [Polynomial.toMvPolynomial_eq_rename_comp]
  change (MvPolynomial.rename (fun _ : Unit => i)
    ((MvPolynomial.uniqueAlgEquiv ℚ Unit).symm P)).coeff _ = _
  have h := MvPolynomial.coeff_rename_mapDomain (fun _ : Unit => i)
    (fun _ _ _ => rfl) ((MvPolynomial.uniqueAlgEquiv ℚ Unit).symm P)
    (Finsupp.single () K)
  simpa only [Finsupp.mapDomain_single, MvPolynomial.coeff_uniqueAlgEquiv_symm,
    Finsupp.single_eq_same] using h
theorem pointBinomial_toMvPolynomial (n m : ℕ) :
    (pointBinomial n (m : ℚ)).toMvPolynomial (2 : Fin 3) = shiftedProjectiveHilbert n m := by
  unfold pointBinomial shiftedProjectiveHilbert
  simp only [map_mul, map_prod, map_add, Polynomial.toMvPolynomial_C,
    Polynomial.toMvPolynomial_X]
theorem finSuccEquiv_toMvPolynomial (n : ℕ) (i : Fin n) (P : Polynomial ℚ) :
    MvPolynomial.finSuccEquiv ℚ n (P.toMvPolynomial i.succ) =
      Polynomial.C (P.toMvPolynomial i) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simp only [map_add, hp, hq]
  | monomial k c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    have hc : MvPolynomial.finSuccEquiv ℚ n (MvPolynomial.C c) =
        Polynomial.C (MvPolynomial.C c) := (MvPolynomial.finSuccEquiv ℚ n).commutes c
    simp only [map_mul, map_pow, Polynomial.toMvPolynomial_C,
      Polynomial.toMvPolynomial_X, MvPolynomial.finSuccEquiv_X_succ, hc]
noncomputable def pointCoefficient (P : IncidenceHilbertPolynomial) (j K : ℕ) : ℚ :=
  ((((MvPolynomial.finSuccEquiv ℚ 1)
    (((MvPolynomial.finSuccEquiv ℚ 2) P).coeff 0)).coeff j).coeff
      (Finsupp.single (0 : Fin 1) K))
theorem pointCoefficient_eq (P : IncidenceHilbertPolynomial) (j K : ℕ) :
    pointCoefficient P j K = P.coeff
      (Finsupp.single (1 : Fin 3) j + Finsupp.single (2 : Fin 3) K) := by
  unfold pointCoefficient
  rw [MvPolynomial.finSuccEquiv_coeff_coeff, MvPolynomial.finSuccEquiv_coeff_coeff]
  congr 1
  ext i
  cases i using Fin.cases with
  | zero => norm_num [Finsupp.cons_zero, Finsupp.single_apply]
  | succ i =>
    simp only [Finsupp.cons_succ, Finsupp.add_apply]
    cases i using Fin.cases with
    | zero =>
      simp only [Finsupp.cons_zero]
      norm_num [Finsupp.single_apply, Fin.ext_iff]
    | succ i =>
      simp only [Finsupp.cons_succ]
      have hi : i = 0 := Subsingleton.elim _ _
      subst i
      norm_num [Finsupp.single_apply, Fin.ext_iff]
theorem shifted_monomial_point_coefficient (p q n m j K : ℕ) (da dell : ℤ) :
    (shiftedBaseHilbert
        (MvPolynomial.X (0 : Fin 2) ^ p * MvPolynomial.X (1 : Fin 2) ^ q)
        da dell * shiftedProjectiveHilbert n m).coeff
      (Finsupp.single (1 : Fin 3) j + Finsupp.single (2 : Fin 3) K) =
      (da : ℚ) ^ p * (q.choose j : ℚ) * (dell : ℚ) ^ (q - j) *
        (pointBinomial n (m : ℚ)).coeff K := by
  rw [← pointCoefficient_eq, ← pointBinomial_toMvPolynomial]
  unfold pointCoefficient shiftedBaseHilbert
  simp only [map_mul, map_pow, MvPolynomial.bind₁_X_right, ite_true,
    if_neg (by decide : (1 : Fin 2) ≠ 0)]
  have h0 : MvPolynomial.finSuccEquiv ℚ 2 (MvPolynomial.X (0 : Fin 3) + MvPolynomial.C (da : ℚ)) =
      Polynomial.X + Polynomial.C (MvPolynomial.C (da : ℚ)) := by
    simp only [map_add, MvPolynomial.finSuccEquiv_X_zero]
    congr 1
    exact (MvPolynomial.finSuccEquiv ℚ 2).commutes (da : ℚ)
  have h1 : MvPolynomial.finSuccEquiv ℚ 2 (MvPolynomial.X (1 : Fin 3) + MvPolynomial.C (dell : ℚ)) =
      Polynomial.C (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (dell : ℚ)) := by
    simp only [map_add]
    change MvPolynomial.finSuccEquiv ℚ 2 (MvPolynomial.X (0 : Fin 2).succ) + _ = _
    rw [MvPolynomial.finSuccEquiv_X_succ]
    congr 1
    exact (MvPolynomial.finSuccEquiv ℚ 2).commutes (dell : ℚ)
  have hp2 : MvPolynomial.finSuccEquiv ℚ 2
      ((pointBinomial n (m : ℚ)).toMvPolynomial (2 : Fin 3)) =
      Polynomial.C ((pointBinomial n (m : ℚ)).toMvPolynomial (1 : Fin 2)) := by
    simpa only [show (1 : Fin 2).succ = (2 : Fin 3) by decide] using
      finSuccEquiv_toMvPolynomial 2 (1 : Fin 2) (pointBinomial n (m : ℚ))
  rw [h0, h1, hp2]
  rw [← map_pow (Polynomial.C : MvPolynomial (Fin 2) ℚ →+* _), mul_assoc,
    ← map_mul (Polynomial.C : MvPolynomial (Fin 2) ℚ →+* _)]
  rw [Polynomial.coeff_mul_C, Polynomial.coeff_X_add_C_pow]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
    map_mul, map_pow, map_one, mul_one]
  have h2 : MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.C (da : ℚ)) =
      Polynomial.C (MvPolynomial.C (da : ℚ)) := by
    exact (MvPolynomial.finSuccEquiv ℚ 1).commutes (da : ℚ)
  have h3 : MvPolynomial.finSuccEquiv ℚ 1 (MvPolynomial.X (0 : Fin 2) + MvPolynomial.C (dell : ℚ)) =
      Polynomial.X + Polynomial.C (MvPolynomial.C (dell : ℚ)) := by
    simp only [map_add, MvPolynomial.finSuccEquiv_X_zero]
    congr 1
    exact (MvPolynomial.finSuccEquiv ℚ 1).commutes (dell : ℚ)
  have hp1 : MvPolynomial.finSuccEquiv ℚ 1
      ((pointBinomial n (m : ℚ)).toMvPolynomial (1 : Fin 2)) =
      Polynomial.C ((pointBinomial n (m : ℚ)).toMvPolynomial (0 : Fin 1)) := by
    simpa only [show (0 : Fin 1).succ = (1 : Fin 2) by decide] using
      finSuccEquiv_toMvPolynomial 1 (0 : Fin 1) (pointBinomial n (m : ℚ))
  rw [h2, h3, hp1]
  simp only [← map_pow, Polynomial.coeff_C_mul, Polynomial.coeff_mul_C,
    Polynomial.coeff_X_add_C_pow, MvPolynomial.coeff_C_mul,
    MvPolynomial.C_1, map_one, mul_one, one_mul]
  rw [mul_assoc, MvPolynomial.coeff_C_mul]
  have hcast : (q.choose j : MvPolynomial (Fin 1) ℚ) = MvPolynomial.C (q.choose j : ℚ) :=
    (map_natCast (MvPolynomial.C : ℚ →+* MvPolynomial (Fin 1) ℚ) (q.choose j)).symm
  rw [hcast, MvPolynomial.coeff_C_mul, coeff_toMvPolynomial]
  ring
open IncidenceMoments
theorem koszul_monomial_coefficient_expansion (e p q j K : ℕ) :
    (koszulIncidenceHilbert e
        (MvPolynomial.X (0 : Fin 2) ^ p * MvPolynomial.X (1 : Fin 2) ^ q)).coeff
      (Finsupp.single (1 : Fin 3) j + Finsupp.single (2 : Fin 3) K) =
      (q.choose j : ℚ) * ∑ m ∈ Finset.range e,
        (∑ delta ∈ Finset.range 2, signedExteriorSlice e m delta p (q - j)) *
          (pointBinomial (e.choose 2) (m : ℚ)).coeff K := by
  unfold koszulIncidenceHilbert exteriorHilbertTerm signedExteriorSlice
  simp only [Finset.mul_sum, Finset.sum_mul, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro m _
  apply Finset.sum_congr rfl
  intro delta _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro beta _
  split_ifs with hc
  · rw [mul_assoc, MvPolynomial.coeff_C_mul, mul_assoc, MvPolynomial.coeff_C_mul,
      shifted_monomial_point_coefficient]
    simp only [Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    have hsign : (-1 : ℚ) ^ m * (-1 : ℚ) ^ (l + beta) = (-1 : ℚ) ^ (delta + k) := by
      rw [← pow_add, show m + (l + beta) = (delta + k) + 2 * (l + beta) by omega,
        pow_add, pow_mul]
      norm_num
    calc
      _ = (q.choose j : ℚ) * ((-1 : ℚ) ^ m * (-1 : ℚ) ^ (l + beta)) *
          (e.choose k : ℚ) * (-((k : ℚ) + 2 * (l : ℚ) + (beta : ℚ))) ^ p *
            (beta : ℚ) ^ (q - j) * (pointBinomial (e.choose 2) (m : ℚ)).coeff K := by ring
      _ = _ := by rw [hsign]; ring
  · simp
theorem koszul_monomial_coefficient_slices (e p q j K : ℕ) :
    (koszulIncidenceHilbert e
        (MvPolynomial.X (0 : Fin 2) ^ p * MvPolynomial.X (1 : Fin 2) ^ q)).coeff
      (Finsupp.single (1 : Fin 3) j + Finsupp.single (2 : Fin 3) K) =
      (q.choose j : ℚ) * ∑ m ∈ Finset.range e,
        (shiftedSliceMoment e p (q - j) m -
          if m = 0 then 0 else shiftedSliceMoment e p (q - j) (m - 1)) *
            (pointBinomial (e.choose 2) (m : ℚ)).coeff K := by
  rw [koszul_monomial_coefficient_expansion]
  congr 1
  apply Finset.sum_congr rfl
  intro m hm
  have hm' : m ≤ e := (Finset.mem_range.mp hm).le
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [signedExteriorSlice_pair e m p (q - j) hm']
theorem koszul_monomial_coefficient_reduction (e p q j K : ℕ) (he : 3 ≤ e)
    (hbound : p + (q - j) + 2 ≤ e) :
    (koszulIncidenceHilbert e
        (MvPolynomial.X (0 : Fin 2) ^ p * MvPolynomial.X (1 : Fin 2) ^ q)).coeff
      (Finsupp.single (1 : Fin 3) j + Finsupp.single (2 : Fin 3) K) =
      (q.choose j : ℚ) * shiftedSlicePolynomial e p (q - j)
        (pointCoefficientPolynomial (e.choose 2 - 1) K) := by
  have hc : e.choose 2 = (e - 1).choose 2 + (e - 1) := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega]
    rw [Nat.choose_succ_succ']
    simp [Nat.choose_one_right, Nat.add_comm]
  have hn : e.choose 2 - 1 + 1 = e.choose 2 := by omega
  have hpas : ∀ m : ℕ,
      (pointBinomial (e.choose 2) (m : ℚ)).coeff K -
        (pointBinomial (e.choose 2) ((m + 1 : ℕ) : ℚ)).coeff K =
          (pointCoefficientPolynomial (e.choose 2 - 1) K).eval (m : ℚ) := by
    intro m
    rw [pointCoefficientPolynomial_eval]
    have hh := congrArg (fun P : Polynomial ℚ => P.coeff K)
      (pointBinomial_pascal (e.choose 2 - 1) (m : ℚ))
    simpa only [Polynomial.coeff_sub, hn, Nat.cast_add, Nat.cast_one] using hh
  rw [koszul_monomial_coefficient_slices, slice_summation_parts e (by omega),
    shiftedSliceMoment_boundary_zero e p (q - j) (e - 1) hbound le_rfl,
    zero_mul, add_zero]
  congr 1
  unfold shiftedSlicePolynomial
  apply Finset.sum_congr rfl
  intro m _
  rw [hpas]
noncomputable def shiftedBaseLinearMap (da dell : ℤ) : BaseHilbertPolynomial →ₗ[ℚ] IncidenceHilbertPolynomial where
  toFun H := shiftedBaseHilbert H da dell
  map_add' H G := by unfold shiftedBaseHilbert; exact map_add _ _ _
  map_smul' c H := by unfold shiftedBaseHilbert; exact map_smul _ _ _
noncomputable def exteriorHilbertLinearMap (e m : ℕ) : BaseHilbertPolynomial →ₗ[ℚ] IncidenceHilbertPolynomial :=
  ∑ delta ∈ Finset.range 2, ∑ k ∈ Finset.range (e + 1),
    ∑ l ∈ Finset.range (m + 1), ∑ beta ∈ Finset.range (m + 1),
      if delta + k + l + beta = m then
        (LinearMap.mulLeft ℚ (MvPolynomial.C ((-1 : ℚ) ^ (l + beta) * (e.choose k : ℚ)))).comp
          (shiftedBaseLinearMap (-((k : ℤ) + 2 * (l : ℤ) + (beta : ℤ))) (beta : ℤ))
      else 0
theorem exteriorHilbertLinearMap_apply (e m : ℕ) (H : BaseHilbertPolynomial) :
    exteriorHilbertLinearMap e m H = exteriorHilbertTerm e m H := by
  unfold exteriorHilbertLinearMap exteriorHilbertTerm
  simp only [LinearMap.sum_apply, LinearMap.comp_apply]
  apply Finset.sum_congr rfl
  intro delta _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro beta _
  split_ifs <;> rfl
noncomputable def koszulHilbertLinearMap (e : ℕ) : BaseHilbertPolynomial →ₗ[ℚ] IncidenceHilbertPolynomial :=
  ∑ m ∈ Finset.range e,
    (LinearMap.mulRight ℚ (shiftedProjectiveHilbert (e.choose 2) m)).comp
      ((LinearMap.mulLeft ℚ (MvPolynomial.C ((-1 : ℚ) ^ m))).comp (exteriorHilbertLinearMap e m))
theorem koszulHilbertLinearMap_apply (e : ℕ) (H : BaseHilbertPolynomial) :
    koszulHilbertLinearMap e H = koszulIncidenceHilbert e H := by
  unfold koszulHilbertLinearMap koszulIncidenceHilbert
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, exteriorHilbertLinearMap_apply]
  rfl
noncomputable def pointParameterLinearMap (K j : ℕ) : IncidenceHilbertPolynomial →ₗ[ℚ] ℚ :=
  ((K.factorial : ℚ) * (j.factorial : ℚ)) •
    MvPolynomial.lcoeff ℚ (Finsupp.single (1 : Fin 3) j + Finsupp.single (2 : Fin 3) K)
theorem pointParameterLinearMap_apply (K j : ℕ) (H : IncidenceHilbertPolynomial) :
    pointParameterLinearMap K j H = pointParameterCoefficient H K j := rfl
noncomputable def mixedHilbertLinearMap (p q : ℕ) : BaseHilbertPolynomial →ₗ[ℚ] ℚ :=
  ((p.factorial : ℚ) * (q.factorial : ℚ)) •
    MvPolynomial.lcoeff ℚ (Finsupp.single (0 : Fin 2) p + Finsupp.single (1 : Fin 2) q)
theorem mixedHilbertLinearMap_apply (p q : ℕ) (H : BaseHilbertPolynomial) :
    mixedHilbertLinearMap p q H = mixedHilbertCoefficient H p q := rfl
noncomputable def segreCombinationLinearMap (e h j : ℕ) : BaseHilbertPolynomial →ₗ[ℚ] ℚ :=
  ∑ i ∈ Finset.range (h + 1),
    (segreCoeff (e - 1 - i) (h - i) : ℚ) • mixedHilbertLinearMap (h - i) (i + j)
theorem segreCombinationLinearMap_apply (e h j : ℕ) (H : BaseHilbertPolynomial) :
    segreCombinationLinearMap e h j H = ∑ i ∈ Finset.range (h + 1),
      (segreCoeff (e - 1 - i) (h - i) : ℚ) * mixedHilbertCoefficient H (h - i) (i + j) := by
  simp only [segreCombinationLinearMap, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, mixedHilbertLinearMap_apply]
theorem base_exponents_eq (p q r s : ℕ) :
    (Finsupp.single (0 : Fin 2) p + Finsupp.single (1 : Fin 2) q =
      Finsupp.single (0 : Fin 2) r + Finsupp.single (1 : Fin 2) s) ↔ p = r ∧ q = s := by
  constructor
  · intro h
    have h0 := congrArg (fun d : Fin 2 →₀ ℕ => d 0) h
    have h1 := congrArg (fun d : Fin 2 →₀ ℕ => d 1) h
    simpa using And.intro h0 h1
  · rintro ⟨rfl, rfl⟩
    rfl
theorem mixed_monomial_coefficient (p q r s : ℕ) :
    mixedHilbertCoefficient
      (MvPolynomial.X (0 : Fin 2) ^ p * MvPolynomial.X (1 : Fin 2) ^ q) r s =
      if p = r ∧ q = s then (r.factorial : ℚ) * (s.factorial : ℚ) else 0 := by
  simp [mixedHilbertCoefficient, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial, base_exponents_eq]
theorem koszul_monomial_point_coefficient (e h j p q : ℕ) (he : 3 ≤ e)
    (hh : h + 2 ≤ e) (hdegree : p + q ≤ h + j) :
    pointParameterCoefficient (koszulIncidenceHilbert e
        (MvPolynomial.X (0 : Fin 2) ^ p * MvPolynomial.X (1 : Fin 2) ^ q))
      ((e - 1).choose 2 + h) j =
      ∑ i ∈ Finset.range (h + 1), (segreCoeff (e - 1 - i) (h - i) : ℚ) *
        mixedHilbertCoefficient
          (MvPolynomial.X (0 : Fin 2) ^ p * MvPolynomial.X (1 : Fin 2) ^ q)
          (h - i) (i + j) := by
  by_cases hq : q < j
  · have hlhs : pointParameterCoefficient (koszulIncidenceHilbert e
        (MvPolynomial.X (0 : Fin 2) ^ p * MvPolynomial.X (1 : Fin 2) ^ q))
          ((e - 1).choose 2 + h) j = 0 := by
      unfold pointParameterCoefficient
      rw [koszul_monomial_coefficient_slices, Nat.choose_eq_zero_of_lt hq,
        Nat.cast_zero, zero_mul, mul_zero]
    rw [hlhs]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [mixed_monomial_coefficient, if_neg (by omega : ¬ (p = h - i ∧ q = i + j)), mul_zero]
  · have hq' : j ≤ q := by omega
    let t := q - j
    let d := e - 2 - h
    let K := (e - 1).choose 2 + h
    let F := pointCoefficientPolynomial (e.choose 2 - 1) K
    have hqt : t + j = q := by dsimp [t]; omega
    have hpt : p + t ≤ h := by dsimp [t]; omega
    have hbound : p + t + 2 ≤ e := by omega
    have hc : e.choose 2 = (e - 1).choose 2 + (e - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega]
      rw [Nat.choose_succ_succ']
      simp [Nat.choose_one_right, Nat.add_comm]
    have hK : K ≤ e.choose 2 - 1 := by dsimp [K]; omega
    have hd : e.choose 2 - 1 - K = d := by dsimp [K, d]; omega
    have hF : F.natDegree ≤ d := by
      dsimp [F]
      rw [pointCoefficientPolynomial_degree, hd]
    have hFtop : F.coeff d = (-1 : ℚ) ^ d / ((K.factorial : ℚ) * (d.factorial : ℚ)) := by
      simpa only [hd] using pointCoefficientPolynomial_top (e.choose 2 - 1) K hK
    have hreduce : pointParameterCoefficient (koszulIncidenceHilbert e
        (MvPolynomial.X (0 : Fin 2) ^ p * MvPolynomial.X (1 : Fin 2) ^ q)) K j =
        (K.factorial : ℚ) * (j.factorial : ℚ) * (q.choose j : ℚ) *
          shiftedSlicePolynomial e p t F := by
      unfold pointParameterCoefficient
      rw [koszul_monomial_coefficient_reduction e p q j K he hbound]
      ring
    by_cases htop : p + t = h
    · have hsum : p + t + d + 2 = e := by dsimp [d]; omega
      have hindex : d + p + 1 = e - 1 - t := by dsimp [d]; omega
      have hlhs : pointParameterCoefficient (koszulIncidenceHilbert e
          (MvPolynomial.X (0 : Fin 2) ^ p * MvPolynomial.X (1 : Fin 2) ^ q)) K j =
          (p.factorial : ℚ) * (q.factorial : ℚ) * (segreCoeff (e - 1 - t) p : ℚ) := by
        rw [hreduce]
        simpa only [hqt, hindex] using normalized_shiftedSlicePolynomial_top
          e p t d K j F hsum hF hFtop
      change pointParameterCoefficient _ K j = _
      rw [hlhs, Finset.sum_eq_single t]
      · rw [mixed_monomial_coefficient, if_pos (by omega : p = h - t ∧ q = t + j)]
        rw [show h - t = p by omega, hqt]
        ring
      · intro i _ hit
        rw [mixed_monomial_coefficient,
          if_neg (by omega : ¬ (p = h - i ∧ q = i + j)), mul_zero]
      · intro ht
        exfalso
        apply ht
        exact Finset.mem_range.mpr (by omega)
    · have hsum : p + t + d + 2 < e := by dsimp [d]; omega
      have hlhs : pointParameterCoefficient (koszulIncidenceHilbert e
          (MvPolynomial.X (0 : Fin 2) ^ p * MvPolynomial.X (1 : Fin 2) ^ q)) K j = 0 := by
        rw [hreduce, shiftedSlicePolynomial_zero e p t d F hsum hF, mul_zero]
      change pointParameterCoefficient _ K j = _
      rw [hlhs]
      symm
      apply Finset.sum_eq_zero
      intro i hi
      have hi' : i ≤ h := by have := Finset.mem_range.mp hi; omega
      rw [mixed_monomial_coefficient,
        if_neg (by omega : ¬ (p = h - i ∧ q = i + j)), mul_zero]
theorem monomial_as_base (s : Fin 2 →₀ ℕ) (c : ℚ) :
    MvPolynomial.monomial s c = c •
      (MvPolynomial.X (0 : Fin 2) ^ (s 0) * MvPolynomial.X (1 : Fin 2) ^ (s 1)) := by
  rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
  rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
theorem koszul_coefficient_of_degree (e h j : ℕ) (he : 3 ≤ e) (hh : h + 2 ≤ e)
    (H : BaseHilbertPolynomial) (hH : H.totalDegree ≤ h + j) :
    pointParameterCoefficient (koszulIncidenceHilbert e H) ((e - 1).choose 2 + h) j =
      ∑ i ∈ Finset.range (h + 1),
        (segreCoeff (e - 1 - i) (h - i) : ℚ) * mixedHilbertCoefficient H (h - i) (i + j) := by
  let L : BaseHilbertPolynomial →ₗ[ℚ] ℚ :=
    (pointParameterLinearMap ((e - 1).choose 2 + h) j).comp (koszulHilbertLinearMap e)
  let R : BaseHilbertPolynomial →ₗ[ℚ] ℚ := segreCombinationLinearMap e h j
  have hmono : ∀ s ∈ H.support, L (MvPolynomial.monomial s (H.coeff s)) =
      R (MvPolynomial.monomial s (H.coeff s)) := by
    intro s hs
    have hsdegree := (MvPolynomial.le_totalDegree hs).trans hH
    have htotal : s.sum (fun _ n => n) = s 0 + s 1 := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
    have hbound : s 0 + s 1 ≤ h + j := by rw [htotal] at hsdegree; exact hsdegree
    simp only [monomial_as_base, map_smul]
    apply congrArg (fun x : ℚ => (H.coeff s) • x)
    dsimp [L, R]
    simpa only [LinearMap.comp_apply, koszulHilbertLinearMap_apply,
      pointParameterLinearMap_apply, segreCombinationLinearMap_apply] using
        koszul_monomial_point_coefficient e h j (s 0) (s 1) he hh hbound
  have hlinear : L H = R H := by
    calc
      L H = L (∑ s ∈ H.support, MvPolynomial.monomial s (H.coeff s)) := congrArg L H.as_sum
      _ = ∑ s ∈ H.support, L (MvPolynomial.monomial s (H.coeff s)) := map_sum L _ _
      _ = ∑ s ∈ H.support, R (MvPolynomial.monomial s (H.coeff s)) := Finset.sum_congr rfl hmono
      _ = R (∑ s ∈ H.support, MvPolynomial.monomial s (H.coeff s)) := (map_sum R _ _).symm
      _ = R H := congrArg R H.as_sum.symm
  simpa only [L, R, LinearMap.comp_apply, koszulHilbertLinearMap_apply,
    pointParameterLinearMap_apply, segreCombinationLinearMap_apply] using hlinear
end IncidenceBinomial
theorem koszulIncidenceHilbert_point_coefficient (e h j : ℕ)
    (he : 3 ≤ e) (hh : h + 2 ≤ e) (hj : j ≤ 1)
    (H : BaseHilbertPolynomial) (hH : H.totalDegree ≤ h + j) :
    pointParameterCoefficient (koszulIncidenceHilbert e H) ((e - 1).choose 2 + h) j =
      ∑ i ∈ Finset.range (h + 1),
        (segreCoeff (e - 1 - i) (h - i) : ℚ) * mixedHilbertCoefficient H (h - i) (i + j) := by
  exact IncidenceBinomial.koszul_coefficient_of_degree e h j he hh H hH
end DistinctDistances.TrackB
end

-- DistinctDistances.TrackB.TripleRankTrunc
noncomputable section
namespace DistinctDistances.TrackB
namespace TripleRankTrunc
open scoped BigOperators
noncomputable def faulhaberPoly (p : ℕ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (p + 1),
    Polynomial.C (bernoulli i * ((p + 1).choose i : ℚ) / (p + 1 : ℚ)) *
      Polynomial.X ^ (p + 1 - i)
theorem faulhaber_eval (p n : ℕ) :
    (faulhaberPoly p).eval (n : ℚ) = ∑ β ∈ Finset.range n, (β : ℚ) ^ p := by
  unfold faulhaberPoly
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [sum_range_pow n p]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem faulhaber_natDegree_le (p : ℕ) : (faulhaberPoly p).natDegree ≤ p + 1 := by
  unfold faulhaberPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  calc (Polynomial.C (bernoulli i * ((p + 1).choose i : ℚ) / (p + 1 : ℚ)) *
      Polynomial.X ^ (p + 1 - i)).natDegree
      ≤ (Polynomial.X ^ (p + 1 - i) : Polynomial ℚ).natDegree := by
        apply Polynomial.natDegree_C_mul_le
    _ = p + 1 - i := Polynomial.natDegree_X_pow _
    _ ≤ p + 1 := Nat.sub_le _ _
theorem faulhaber_zero (p : ℕ) : (faulhaberPoly p).eval 0 = 0 := by
  have h := faulhaber_eval p 0
  simpa using h
theorem degree_C_sub_X (c : ℚ) : (Polynomial.C c - Polynomial.X : Polynomial ℚ).degree = 1 := by
  have h1 : (Polynomial.C c : Polynomial ℚ).degree < (Polynomial.X : Polynomial ℚ).degree := by
    calc (Polynomial.C c : Polynomial ℚ).degree ≤ 0 := Polynomial.degree_C_le
      _ < (Polynomial.X : Polynomial ℚ).degree := by
          rw [Polynomial.degree_X]
          simp
  have heq : Polynomial.C c - Polynomial.X = -(Polynomial.X - Polynomial.C c) := by ring
  rw [heq, Polynomial.degree_neg]
  exact Polynomial.degree_X_sub_C c
theorem degree_X_add_C (c : ℚ) : (Polynomial.X + Polynomial.C c : Polynomial ℚ).degree = 1 := by
  have heq : Polynomial.X + Polynomial.C c = Polynomial.X - Polynomial.C (-c) := by
    simp
  rw [heq]
  exact Polynomial.degree_X_sub_C _
theorem natDegree_X_add_C (c : ℚ) :
    (Polynomial.X + Polynomial.C c : Polynomial ℚ).natDegree = 1 :=
  Polynomial.natDegree_eq_of_degree_eq_some (degree_X_add_C c)
theorem leadingCoeff_X_add_C (c : ℚ) :
    (Polynomial.X + Polynomial.C c : Polynomial ℚ).leadingCoeff = 1 := by
  have h : (Polynomial.X + Polynomial.C c : Polynomial ℚ).coeff 1 = 1 := by
    simp
  rw [Polynomial.leadingCoeff, natDegree_X_add_C]
  exact h
theorem natDegree_comp_X_add_C (P : Polynomial ℚ) (c : ℚ) :
    (P.comp (Polynomial.X + Polynomial.C c)).natDegree = P.natDegree := by
  rw [Polynomial.natDegree_comp, natDegree_X_add_C, mul_one]
theorem leadingCoeff_comp_X_add_C (P : Polynomial ℚ) (c : ℚ) :
    (P.comp (Polynomial.X + Polynomial.C c)).leadingCoeff = P.leadingCoeff := by
  have hq : (Polynomial.X + Polynomial.C c : Polynomial ℚ).natDegree ≠ 0 := by
    rw [natDegree_X_add_C]; omega
  rw [Polynomial.leadingCoeff_comp hq, leadingCoeff_X_add_C, one_pow, mul_one]
theorem comp_X_add_C_sub_natDegree_lt {P : Polynomial ℚ} (hP : 1 ≤ P.natDegree)
    (c1 c2 : ℚ) :
    (P.comp (Polynomial.X + Polynomial.C c1) -
      P.comp (Polynomial.X + Polynomial.C c2)).natDegree < P.natDegree := by
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0] at hP; simp at hP
  have h1 : P.comp (Polynomial.X + Polynomial.C c1) ≠ 0 := by
    intro h0
    have hn := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_zero, natDegree_comp_X_add_C] at hn
    omega
  have h2 : P.comp (Polynomial.X + Polynomial.C c2) ≠ 0 := by
    intro h0
    have hn := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_zero, natDegree_comp_X_add_C] at hn
    omega
  have hd : (P.comp (Polynomial.X + Polynomial.C c1)).degree =
      (P.comp (Polynomial.X + Polynomial.C c2)).degree := by
    rw [Polynomial.degree_eq_natDegree h1, Polynomial.degree_eq_natDegree h2,
      natDegree_comp_X_add_C, natDegree_comp_X_add_C]
  have hlc : (P.comp (Polynomial.X + Polynomial.C c1)).leadingCoeff =
      (P.comp (Polynomial.X + Polynomial.C c2)).leadingCoeff := by
    rw [leadingCoeff_comp_X_add_C, leadingCoeff_comp_X_add_C]
  have hdeg := Polynomial.degree_sub_lt_left hd h1 hlc
  by_cases hdiff : P.comp (Polynomial.X + Polynomial.C c1) -
      P.comp (Polynomial.X + Polynomial.C c2) = 0
  · rw [hdiff, Polynomial.natDegree_zero]
    omega
  · rw [Polynomial.natDegree_lt_iff_degree_lt hdiff]
    have hd1 : (P.comp (Polynomial.X + Polynomial.C c1)).degree = P.degree := by
      rw [Polynomial.degree_eq_natDegree h1, natDegree_comp_X_add_C,
        ← Polynomial.degree_eq_natDegree hP0]
    calc (P.comp (Polynomial.X + Polynomial.C c1) -
          P.comp (Polynomial.X + Polynomial.C c2)).degree
        < (P.comp (Polynomial.X + Polynomial.C c1)).degree := hdeg
      _ = P.degree := hd1
      _ = P.natDegree := Polynomial.degree_eq_natDegree hP0
theorem natDegree_C_sub_X (c : ℚ) : (Polynomial.C c - Polynomial.X : Polynomial ℚ).natDegree = 1 := by
  exact Polynomial.natDegree_eq_of_degree_eq_some (degree_C_sub_X c)
theorem leadingCoeff_C_sub_X (c : ℚ) :
    (Polynomial.C c - Polynomial.X : Polynomial ℚ).leadingCoeff = -1 := by
  have h : (Polynomial.C c - Polynomial.X : Polynomial ℚ).coeff 1 = -1 := by
    simp
  rw [Polynomial.leadingCoeff, natDegree_C_sub_X]
  exact h
theorem natDegree_comp_C_sub_X (P : Polynomial ℚ) (c : ℚ) :
    (P.comp (Polynomial.C c - Polynomial.X)).natDegree = P.natDegree := by
  rw [Polynomial.natDegree_comp, natDegree_C_sub_X, mul_one]
theorem leadingCoeff_comp_C_sub_X (P : Polynomial ℚ) (c : ℚ) :
    (P.comp (Polynomial.C c - Polynomial.X)).leadingCoeff =
      P.leadingCoeff * (-1 : ℚ) ^ P.natDegree := by
  have hq : (Polynomial.C c - Polynomial.X : Polynomial ℚ).natDegree ≠ 0 := by
    rw [natDegree_C_sub_X]; omega
  rw [Polynomial.leadingCoeff_comp hq, leadingCoeff_C_sub_X]
theorem comp_C_sub_X_sub_natDegree_lt {P : Polynomial ℚ} (hP : 1 ≤ P.natDegree)
    (c1 c2 : ℚ) :
    (P.comp (Polynomial.C c1 - Polynomial.X) -
      P.comp (Polynomial.C c2 - Polynomial.X)).natDegree < P.natDegree := by
  have hP0 : P ≠ 0 := by
    intro h0; rw [h0] at hP; simp at hP
  have h1 : P.comp (Polynomial.C c1 - Polynomial.X) ≠ 0 := by
    intro h0
    have hn := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_zero, natDegree_comp_C_sub_X] at hn
    omega
  have h2 : P.comp (Polynomial.C c2 - Polynomial.X) ≠ 0 := by
    intro h0
    have hn := congrArg Polynomial.natDegree h0
    rw [Polynomial.natDegree_zero, natDegree_comp_C_sub_X] at hn
    omega
  have hd : (P.comp (Polynomial.C c1 - Polynomial.X)).degree =
      (P.comp (Polynomial.C c2 - Polynomial.X)).degree := by
    rw [Polynomial.degree_eq_natDegree h1, Polynomial.degree_eq_natDegree h2,
      natDegree_comp_C_sub_X, natDegree_comp_C_sub_X]
  have hlc : (P.comp (Polynomial.C c1 - Polynomial.X)).leadingCoeff =
      (P.comp (Polynomial.C c2 - Polynomial.X)).leadingCoeff := by
    rw [leadingCoeff_comp_C_sub_X, leadingCoeff_comp_C_sub_X]
  have hdeg := Polynomial.degree_sub_lt_left hd h1 hlc
  by_cases hdiff : P.comp (Polynomial.C c1 - Polynomial.X) -
      P.comp (Polynomial.C c2 - Polynomial.X) = 0
  · rw [hdiff, Polynomial.natDegree_zero]
    omega
  · rw [Polynomial.natDegree_lt_iff_degree_lt hdiff]
    have hd1 : (P.comp (Polynomial.C c1 - Polynomial.X)).degree = P.degree := by
      rw [Polynomial.degree_eq_natDegree h1, natDegree_comp_C_sub_X,
        ← Polynomial.degree_eq_natDegree hP0]
    calc (P.comp (Polynomial.C c1 - Polynomial.X) -
          P.comp (Polynomial.C c2 - Polynomial.X)).degree
        < (P.comp (Polynomial.C c1 - Polynomial.X)).degree := hdeg
      _ = P.degree := hd1
      _ = P.natDegree := Polynomial.degree_eq_natDegree hP0
theorem neg_one_pow_sub (m k : ℕ) (hk : k ≤ m) :
    (-1 : ℚ) ^ (m - k) = (-1 : ℚ) ^ m * (-1 : ℚ) ^ k := by
  have h1 : (-1 : ℚ) ^ k * (-1 : ℚ) ^ (m - k) = (-1 : ℚ) ^ m := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  have h2 : (-1 : ℚ) ^ k * (-1 : ℚ) ^ k = 1 := by
    rw [← pow_add]
    have : k + k = 2 * k := by omega
    rw [this, pow_mul]
    simp
  calc (-1 : ℚ) ^ (m - k) = 1 * (-1 : ℚ) ^ (m - k) := by rw [one_mul]
    _ = ((-1 : ℚ) ^ k * (-1 : ℚ) ^ k) * (-1 : ℚ) ^ (m - k) := by rw [h2]
    _ = (-1 : ℚ) ^ k * ((-1 : ℚ) ^ k * (-1 : ℚ) ^ (m - k)) := by ring
    _ = (-1 : ℚ) ^ k * (-1 : ℚ) ^ m := by rw [h1]
    _ = (-1 : ℚ) ^ m * (-1 : ℚ) ^ k := by ring
theorem faulhaber_one_le_natDegree (p : ℕ) : 1 ≤ (faulhaberPoly p).natDegree := by
  by_contra h
  push_neg at h
  have h0 : (faulhaberPoly p).natDegree = 0 := by omega
  have hC := Polynomial.eq_C_of_natDegree_eq_zero h0
  have he0 := faulhaber_zero p
  have hcoeff : (faulhaberPoly p).coeff 0 = 0 := by
    have := congrArg (fun q : Polynomial ℚ => q.eval 0) hC
    simp only [Polynomial.eval_C] at this
    rw [he0] at this
    exact this.symm
  have hzero : faulhaberPoly p = 0 := by
    rw [hC, hcoeff, Polynomial.C_0]
  have he2 := faulhaber_eval p 2
  rw [hzero] at he2
  simp only [Polynomial.eval_zero] at he2
  have hsum : (∑ β ∈ Finset.range 2, (β : ℚ) ^ p) ≠ 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp only [Finset.sum_range_zero, zero_add]
    by_cases hp : p = 0
    · subst hp
      simp
    · simp [hp]
  exact hsum he2.symm
noncomputable def truncPoly (a b m : ℕ) (s t : ℚ) : Polynomial ℚ :=
  ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
    Polynomial.C ((a.choose i : ℚ) * (b.choose j : ℚ) * t ^ (b - j)) *
      ((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ))) ^ (a - i) *
        (faulhaberPoly (i + j)).comp (Polynomial.C ((m : ℚ) + 1) - Polynomial.X)
      - (Polynomial.X + Polynomial.C (s - 2 * (m : ℚ) + 2)) ^ (a - i) *
        (faulhaberPoly (i + j)).comp (Polynomial.C (m : ℚ) - Polynomial.X))
theorem truncPoly_eval_form (a b m : ℕ) (s t : ℚ) (k : ℕ) :
    (truncPoly a b m s t).eval (k : ℚ) =
    ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
      ((a.choose i : ℚ) * (b.choose j : ℚ) * t ^ (b - j)) *
        (((k : ℚ) + (s - 2 * (m : ℚ))) ^ (a - i) *
          (faulhaberPoly (i + j)).eval (((m : ℚ) + 1) - (k : ℚ))
        - ((k : ℚ) + (s - 2 * (m : ℚ) + 2)) ^ (a - i) *
          (faulhaberPoly (i + j)).eval ((m : ℚ) - (k : ℚ))) := by
  unfold truncPoly
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_sub]
theorem fiber_expand (a b r : ℕ) (s t : ℚ) (k : ℕ) :
    (∑ β ∈ Finset.range (r + 1), (s - (k : ℚ) - 2 * (r : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b) =
    ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
      ((a.choose i : ℚ) * (b.choose j : ℚ) * (s - (k : ℚ) - 2 * (r : ℚ)) ^ (a - i) * t ^ (b - j)) *
        (faulhaberPoly (i + j)).eval ((r : ℚ) + 1) := by
  classical
  have hexpand_a : ∀ β : ℕ, (s - (k : ℚ) - 2 * (r : ℚ) + (β : ℚ)) ^ a =
      ∑ i ∈ Finset.range (a + 1), (a.choose i : ℚ) * (s - (k : ℚ) - 2 * (r : ℚ)) ^ (a - i) * (β : ℚ) ^ i := by
    intro β
    have hbase : s - (k : ℚ) - 2 * (r : ℚ) + (β : ℚ) = (β : ℚ) + (s - (k : ℚ) - 2 * (r : ℚ)) := by ring
    rw [hbase, add_pow]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hexpand_b : ∀ β : ℕ, (t + (β : ℚ)) ^ b =
      ∑ j ∈ Finset.range (b + 1), (b.choose j : ℚ) * t ^ (b - j) * (β : ℚ) ^ j := by
    intro β
    have hbase : (t : ℚ) + (β : ℚ) = (β : ℚ) + t := by ring
    rw [hbase, add_pow]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  calc (∑ β ∈ Finset.range (r + 1), (s - (k : ℚ) - 2 * (r : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b)
      = ∑ β ∈ Finset.range (r + 1),
        (∑ i ∈ Finset.range (a + 1), (a.choose i : ℚ) * (s - (k : ℚ) - 2 * (r : ℚ)) ^ (a - i) * (β : ℚ) ^ i) *
        (∑ j ∈ Finset.range (b + 1), (b.choose j : ℚ) * t ^ (b - j) * (β : ℚ) ^ j) := by
        apply Finset.sum_congr rfl
        intro β _
        rw [hexpand_a, hexpand_b]
    _ = ∑ β ∈ Finset.range (r + 1), ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        ((a.choose i : ℚ) * (b.choose j : ℚ) * (s - (k : ℚ) - 2 * (r : ℚ)) ^ (a - i) * t ^ (b - j)) *
          (β : ℚ) ^ (i + j) := by
        apply Finset.sum_congr rfl
        intro β _
        rw [Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
    _ = ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        ((a.choose i : ℚ) * (b.choose j : ℚ) * (s - (k : ℚ) - 2 * (r : ℚ)) ^ (a - i) * t ^ (b - j)) *
          ∑ β ∈ Finset.range (r + 1), (β : ℚ) ^ (i + j) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        rw [Finset.mul_sum]
    _ = ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
        ((a.choose i : ℚ) * (b.choose j : ℚ) * (s - (k : ℚ) - 2 * (r : ℚ)) ^ (a - i) * t ^ (b - j)) *
          (faulhaberPoly (i + j)).eval ((r : ℚ) + 1) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        congr 1
        have hfaul := faulhaber_eval (i + j) (r + 1)
        have hcast : (((r + 1 : ℕ)) : ℚ) = (r : ℚ) + 1 := by push_cast; ring
        rw [hcast] at hfaul
        rw [hfaul]
theorem truncPoly_natDegree_lt (a b m e : ℕ) (hab : a + b + 1 ≤ e) (s t : ℚ) :
    (truncPoly a b m s t).natDegree < e := by
  classical
  have hterm : ∀ ij ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1),
      (Polynomial.C ((a.choose ij.1 : ℚ) * (b.choose ij.2 : ℚ) * t ^ (b - ij.2)) *
        ((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ))) ^ (a - ij.1) *
          (faulhaberPoly (ij.1 + ij.2)).comp (Polynomial.C ((m : ℚ) + 1) - Polynomial.X)
        - (Polynomial.X + Polynomial.C (s - 2 * (m : ℚ) + 2)) ^ (a - ij.1) *
          (faulhaberPoly (ij.1 + ij.2)).comp (Polynomial.C (m : ℚ) - Polynomial.X))).natDegree
      ≤ a + b := by
    intro ij hij
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
    obtain ⟨hi, hj⟩ := hij
    have hi_le : ij.1 ≤ a := Nat.lt_succ_iff.mp hi
    have hj_le : ij.2 ≤ b := Nat.lt_succ_iff.mp hj
    set i := ij.1 with hi_def
    set j := ij.2 with hj_def
    set p := i + j with hp_def
    set n := a - i with hn_def
    have hn_eq : i + n = a := Nat.add_sub_cancel' hi_le
    have hp_le : p ≤ a + b := by omega
    have hP1_deg : ((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ)) : Polynomial ℚ) ^ n).natDegree = n := by
      rw [Polynomial.natDegree_pow, natDegree_X_add_C, mul_one]
    have hP2_deg : ((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ) + 2) : Polynomial ℚ) ^ n).natDegree = n := by
      rw [Polynomial.natDegree_pow, natDegree_X_add_C, mul_one]
    have hS_le : (faulhaberPoly p).natDegree ≤ p + 1 := faulhaber_natDegree_le p
    have hS_pos : 1 ≤ (faulhaberPoly p).natDegree := faulhaber_one_le_natDegree p
    have hQ1_deg_le : ((faulhaberPoly p).comp (Polynomial.C ((m : ℚ) + 1) - Polynomial.X)).natDegree ≤ p + 1 := by
      rw [Polynomial.natDegree_comp, natDegree_C_sub_X, mul_one]
      exact hS_le
    have hQ2_deg_le : ((faulhaberPoly p).comp (Polynomial.C (m : ℚ) - Polynomial.X)).natDegree ≤ p + 1 := by
      rw [Polynomial.natDegree_comp, natDegree_C_sub_X, mul_one]
      exact hS_le
    have hQdiff_lt : (((faulhaberPoly p).comp (Polynomial.C ((m : ℚ) + 1) - Polynomial.X)) -
        (faulhaberPoly p).comp (Polynomial.C (m : ℚ) - Polynomial.X)).natDegree < (faulhaberPoly p).natDegree :=
      comp_C_sub_X_sub_natDegree_lt hS_pos _ _
    have hQdiff_le : (((faulhaberPoly p).comp (Polynomial.C ((m : ℚ) + 1) - Polynomial.X)) -
        (faulhaberPoly p).comp (Polynomial.C (m : ℚ) - Polynomial.X)).natDegree ≤ p := by
      have h1 := hQdiff_lt
      have h2 := hS_le
      omega
    have hPdiff : (((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ)) : Polynomial ℚ) ^ n) -
        (Polynomial.X + Polynomial.C (s - 2 * (m : ℚ) + 2)) ^ n).natDegree ≤ n - 1 + 0 := by
      by_cases hn0 : n = 0
      · rw [hn0]
        simp
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hPX : ((Polynomial.X : Polynomial ℚ) ^ n).natDegree = n := by
          simp
        have hP1_eq : ((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ)) : Polynomial ℚ) ^ n) =
            ((Polynomial.X : Polynomial ℚ) ^ n).comp (Polynomial.X + Polynomial.C (s - 2 * (m : ℚ))) := by
          rw [Polynomial.X_pow_comp]
        have hP2_eq : ((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ) + 2) : Polynomial ℚ) ^ n) =
            ((Polynomial.X : Polynomial ℚ) ^ n).comp (Polynomial.X + Polynomial.C (s - 2 * (m : ℚ) + 2)) := by
          rw [Polynomial.X_pow_comp]
        rw [hP1_eq, hP2_eq]
        have hlt := comp_X_add_C_sub_natDegree_lt (P := (Polynomial.X : Polynomial ℚ) ^ n)
          (by rw [hPX]; exact hn1) (s - 2 * (m : ℚ)) (s - 2 * (m : ℚ) + 2)
        have hle : (((Polynomial.X : Polynomial ℚ) ^ n).comp (Polynomial.X + Polynomial.C (s - 2 * (m : ℚ))) -
            ((Polynomial.X : Polynomial ℚ) ^ n).comp (Polynomial.X + Polynomial.C (s - 2 * (m : ℚ) + 2))).natDegree ≤ n - 1 := by
          have h1 := hlt
          rw [hPX] at h1
          omega
        omega
    have hA_le : (((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ)) : Polynomial ℚ) ^ n) *
        (((faulhaberPoly p).comp (Polynomial.C ((m : ℚ) + 1) - Polynomial.X)) -
          (faulhaberPoly p).comp (Polynomial.C (m : ℚ) - Polynomial.X))).natDegree
        ≤ a + j := by
      have hle := Polynomial.natDegree_mul_le
        (p := ((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ)) : Polynomial ℚ) ^ n))
        (q := ((faulhaberPoly p).comp (Polynomial.C ((m : ℚ) + 1) - Polynomial.X) -
          (faulhaberPoly p).comp (Polynomial.C (m : ℚ) - Polynomial.X)))
      omega
    have hB_le : ((((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ)) : Polynomial ℚ) ^ n) -
        (Polynomial.X + Polynomial.C (s - 2 * (m : ℚ) + 2)) ^ n) *
        (faulhaberPoly p).comp (Polynomial.C (m : ℚ) - Polynomial.X)).natDegree
        ≤ a + j := by
      by_cases hn0 : n = 0
      · have hzero : (((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ)) : Polynomial ℚ) ^ n) -
          (Polynomial.X + Polynomial.C (s - 2 * (m : ℚ) + 2)) ^ n) = 0 := by
          rw [hn0]
          simp
        rw [hzero, zero_mul, Polynomial.natDegree_zero]
        omega
      · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hle := Polynomial.natDegree_mul_le
          (p := (((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ)) : Polynomial ℚ) ^ n) -
            (Polynomial.X + Polynomial.C (s - 2 * (m : ℚ) + 2)) ^ n))
          (q := (faulhaberPoly p).comp (Polynomial.C (m : ℚ) - Polynomial.X))
        have h1 := hPdiff
        have h2 := hQ2_deg_le
        omega
    have hT_le : (((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ)) : Polynomial ℚ) ^ n) *
        (((faulhaberPoly p).comp (Polynomial.C ((m : ℚ) + 1) - Polynomial.X)) -
          (faulhaberPoly p).comp (Polynomial.C (m : ℚ) - Polynomial.X)) +
        ((((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ)) : Polynomial ℚ) ^ n) -
          (Polynomial.X + Polynomial.C (s - 2 * (m : ℚ) + 2)) ^ n) *
          (faulhaberPoly p).comp (Polynomial.C (m : ℚ) - Polynomial.X))).natDegree
        ≤ a + j := by
      calc (((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ)) : Polynomial ℚ) ^ n) *
          (((faulhaberPoly p).comp (Polynomial.C ((m : ℚ) + 1) - Polynomial.X)) -
            (faulhaberPoly p).comp (Polynomial.C (m : ℚ) - Polynomial.X)) +
          ((((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ)) : Polynomial ℚ) ^ n) -
            (Polynomial.X + Polynomial.C (s - 2 * (m : ℚ) + 2)) ^ n) *
            (faulhaberPoly p).comp (Polynomial.C (m : ℚ) - Polynomial.X))).natDegree
          ≤ max
            ((((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ)) : Polynomial ℚ) ^ n) *
              (((faulhaberPoly p).comp (Polynomial.C ((m : ℚ) + 1) - Polynomial.X)) -
                (faulhaberPoly p).comp (Polynomial.C (m : ℚ) - Polynomial.X))).natDegree)
            (((((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ)) : Polynomial ℚ) ^ n) -
              (Polynomial.X + Polynomial.C (s - 2 * (m : ℚ) + 2)) ^ n) *
              (faulhaberPoly p).comp (Polynomial.C (m : ℚ) - Polynomial.X)).natDegree) :=
            Polynomial.natDegree_add_le _ _
        _ ≤ a + j := Nat.max_le.mpr ⟨hA_le, hB_le⟩
    have hrewrite : ((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ)) : Polynomial ℚ) ^ n) *
          (faulhaberPoly p).comp (Polynomial.C ((m : ℚ) + 1) - Polynomial.X) -
          (Polynomial.X + Polynomial.C (s - 2 * (m : ℚ) + 2)) ^ n *
          (faulhaberPoly p).comp (Polynomial.C (m : ℚ) - Polynomial.X) =
        (((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ)) : Polynomial ℚ) ^ n) *
          (((faulhaberPoly p).comp (Polynomial.C ((m : ℚ) + 1) - Polynomial.X)) -
            (faulhaberPoly p).comp (Polynomial.C (m : ℚ) - Polynomial.X)) +
        ((((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ)) : Polynomial ℚ) ^ n) -
          (Polynomial.X + Polynomial.C (s - 2 * (m : ℚ) + 2)) ^ n) *
          (faulhaberPoly p).comp (Polynomial.C (m : ℚ) - Polynomial.X))) := by
      ring
    have hC_le : (Polynomial.C ((a.choose i : ℚ) * (b.choose j : ℚ) * t ^ (b - j)) *
        (((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ)) : Polynomial ℚ) ^ n) *
          (faulhaberPoly p).comp (Polynomial.C ((m : ℚ) + 1) - Polynomial.X) -
          (Polynomial.X + Polynomial.C (s - 2 * (m : ℚ) + 2)) ^ n *
          (faulhaberPoly p).comp (Polynomial.C (m : ℚ) - Polynomial.X))).natDegree
        ≤ a + b := by
      rw [hrewrite]
      have hle := Polynomial.natDegree_mul_le
        (p := Polynomial.C ((a.choose i : ℚ) * (b.choose j : ℚ) * t ^ (b - j)))
        (q := (((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ)) : Polynomial ℚ) ^ n) *
          (((faulhaberPoly p).comp (Polynomial.C ((m : ℚ) + 1) - Polynomial.X)) -
            (faulhaberPoly p).comp (Polynomial.C (m : ℚ) - Polynomial.X)) +
          ((((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ)) : Polynomial ℚ) ^ n) -
            (Polynomial.X + Polynomial.C (s - 2 * (m : ℚ) + 2)) ^ n) *
            (faulhaberPoly p).comp (Polynomial.C (m : ℚ) - Polynomial.X))))
      have hC0 : (Polynomial.C ((a.choose i : ℚ) * (b.choose j : ℚ) * t ^ (b - j)) : Polynomial ℚ).natDegree = 0 :=
        Polynomial.natDegree_C _
      rw [hC0] at hle
      have hT : (((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ)) : Polynomial ℚ) ^ n) *
          (((faulhaberPoly p).comp (Polynomial.C ((m : ℚ) + 1) - Polynomial.X)) -
            (faulhaberPoly p).comp (Polynomial.C (m : ℚ) - Polynomial.X)) +
          ((((Polynomial.X + Polynomial.C (s - 2 * (m : ℚ)) : Polynomial ℚ) ^ n) -
            (Polynomial.X + Polynomial.C (s - 2 * (m : ℚ) + 2)) ^ n) *
            (faulhaberPoly p).comp (Polynomial.C (m : ℚ) - Polynomial.X))).natDegree ≤ a + j :=
        hT_le
      omega
    exact hC_le
  have hsum_le : (truncPoly a b m s t).natDegree ≤ a + b := by
    unfold truncPoly
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i hi
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    have hij_mem : (i, j) ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1) := by
      rw [Finset.mem_product]
      exact ⟨Finset.mem_range.mpr (Finset.mem_range.mp hi),
        Finset.mem_range.mpr (Finset.mem_range.mp hj)⟩
    have h := hterm (i, j) hij_mem
    simpa using h
  have he_pos : 1 ≤ e := by omega
  have hlt : a + b < e := by omega
  calc (truncPoly a b m s t).natDegree ≤ a + b := hsum_le
    _ < e := hlt
theorem inner_zero_eq (a b m k : ℕ) (hk : k ≤ m) (s t : ℚ) :
    (∑ l ∈ Finset.range (m + 1), ∑ β ∈ Finset.range (m + 1),
      if k + l + β = m then (-1 : ℚ) ^ (l + β) * (s - k - 2 * l - β) ^ a * (t + β) ^ b
      else 0) =
    (-1 : ℚ) ^ (m - k) * ∑ β ∈ Finset.range (m - k + 1),
      (s - (k : ℚ) - 2 * (((m - k : ℕ)) : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b := by
  classical
  set r := m - k with hr
  have hkr : k + r = m := Nat.add_sub_cancel' hk
  have hr_le : r ≤ m := Nat.sub_le _ _
  rw [Finset.sum_comm]
  have hslice : ∀ β ∈ Finset.range (m + 1),
      (∑ l ∈ Finset.range (m + 1),
        if k + l + β = m then (-1 : ℚ) ^ (l + β) * (s - k - 2 * l - β) ^ a * (t + β) ^ b
        else 0) =
      if β ≤ r then (-1 : ℚ) ^ r * (s - k - 2 * r + β) ^ a * (t + β) ^ b
      else 0 := by
    intro β hβ
    rw [Finset.mem_range] at hβ
    by_cases hle : β ≤ r
    · rw [if_pos hle]
      have hcond : ∀ l : ℕ, (k + l + β = m) ↔ (l = r - β) := by
        intro l
        omega
      simp_rw [hcond]
      rw [Finset.sum_ite_eq']
      have hmem : r - β ∈ Finset.range (m + 1) := by
        rw [Finset.mem_range]
        omega
      rw [if_pos hmem]
      have hlβ : (r - β) + β = r := Nat.sub_add_cancel hle
      have hpow : (-1 : ℚ) ^ ((r - β) + β) = (-1 : ℚ) ^ r := by rw [hlβ]
      have hbase : (s - (k : ℚ) - 2 * ((r - β : ℕ) : ℚ) - (β : ℚ)) =
          s - (k : ℚ) - 2 * (r : ℚ) + (β : ℚ) := by
        have hcast : (((r - β : ℕ)) : ℚ) = (r : ℚ) - (β : ℚ) := Nat.cast_sub hle
        rw [hcast]
        ring
      have hterm : (-1 : ℚ) ^ ((r - β) + β) *
          (s - (k : ℚ) - 2 * (((r - β : ℕ)) : ℚ) - (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b =
          (-1 : ℚ) ^ r * (s - k - 2 * r + β) ^ a * (t + β) ^ b := by
        rw [hpow, hbase]
      exact hterm
    · rw [if_neg hle]
      apply Finset.sum_eq_zero
      intro l _
      rw [if_neg]
      omega
  rw [Finset.sum_congr rfl hslice]
  have hsub : Finset.range (r + 1) ⊆ Finset.range (m + 1) :=
    Finset.range_subset_range.mpr (by omega)
  have hfactor : ∀ β ∈ Finset.range (m + 1),
      (if β ≤ r then (-1 : ℚ) ^ r * (s - k - 2 * r + β) ^ a * (t + β) ^ b else 0) =
      (-1 : ℚ) ^ r * (if β ≤ r then (s - k - 2 * r + β) ^ a * (t + β) ^ b else 0) := by
    intro β _
    by_cases h : β ≤ r
    · simp [h, mul_assoc]
    · simp [h]
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
  congr 1
  have hgoal : (∑ β ∈ Finset.range (m + 1),
        (if β ≤ r then (s - (k : ℚ) - 2 * (r : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b else 0)) =
      ∑ β ∈ Finset.range (r + 1),
        (s - (k : ℚ) - 2 * (r : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b := by
    have hsub2 : ∀ x ∈ Finset.range (m + 1),
        x ∉ Finset.range (r + 1) →
        (if x ≤ r then (s - (k : ℚ) - 2 * (r : ℚ) + ((x : ℕ) : ℚ)) ^ a * (t + ((x : ℕ) : ℚ)) ^ b else 0) = 0 := by
      intro x _ hnot
      rw [if_neg]
      intro hle
      apply hnot
      rw [Finset.mem_range]
      omega
    have hsub_eq := Finset.sum_subset hsub hsub2
    rw [← hsub_eq]
    apply Finset.sum_congr rfl
    intro β hβ
    rw [Finset.mem_range] at hβ
    rw [if_pos (by omega)]
  exact hgoal
theorem inner_one_eq (a b m k : ℕ) (hk1 : k + 1 ≤ m) (s t : ℚ) :
    (∑ l ∈ Finset.range (m + 1), ∑ β ∈ Finset.range (m + 1),
      if 1 + k + l + β = m then (-1 : ℚ) ^ (l + β) * (s - k - 2 * l - β) ^ a * (t + β) ^ b
      else 0) =
    (-1 : ℚ) ^ (m - 1 - k) * ∑ β ∈ Finset.range (m - k),
      (s - (k : ℚ) - 2 * ((((m - 1 - k : ℕ))) : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b := by
  classical
  have hk : k ≤ m := by omega
  set r := m - 1 - k with hr
  have hkr : 1 + k + r = m := by omega
  have hr_le : r ≤ m := Nat.le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)
  have hrm : r + 1 = m - k := by omega
  rw [Finset.sum_comm]
  have hslice : ∀ β ∈ Finset.range (m + 1),
      (∑ l ∈ Finset.range (m + 1),
        if 1 + k + l + β = m then (-1 : ℚ) ^ (l + β) * (s - k - 2 * l - β) ^ a * (t + β) ^ b
        else 0) =
      if β ≤ r then (-1 : ℚ) ^ r * (s - k - 2 * r + β) ^ a * (t + β) ^ b
      else 0 := by
    intro β hβ
    rw [Finset.mem_range] at hβ
    by_cases hle : β ≤ r
    · rw [if_pos hle]
      have hcond : ∀ l : ℕ, (1 + k + l + β = m) ↔ (l = r - β) := by
        intro l
        omega
      simp_rw [hcond]
      rw [Finset.sum_ite_eq']
      have hmem : r - β ∈ Finset.range (m + 1) := by
        rw [Finset.mem_range]
        omega
      rw [if_pos hmem]
      have hlβ : (r - β) + β = r := Nat.sub_add_cancel hle
      have hpow : (-1 : ℚ) ^ ((r - β) + β) = (-1 : ℚ) ^ r := by rw [hlβ]
      have hbase : (s - (k : ℚ) - 2 * ((r - β : ℕ) : ℚ) - (β : ℚ)) =
          s - (k : ℚ) - 2 * (r : ℚ) + (β : ℚ) := by
        have hcast : (((r - β : ℕ)) : ℚ) = (r : ℚ) - (β : ℚ) := Nat.cast_sub hle
        rw [hcast]
        ring
      have hterm : (-1 : ℚ) ^ ((r - β) + β) *
          (s - (k : ℚ) - 2 * (((r - β : ℕ)) : ℚ) - (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b =
          (-1 : ℚ) ^ r * (s - k - 2 * r + β) ^ a * (t + β) ^ b := by
        rw [hpow, hbase]
      exact hterm
    · rw [if_neg hle]
      apply Finset.sum_eq_zero
      intro l _
      rw [if_neg]
      omega
  rw [Finset.sum_congr rfl hslice]
  have hsub : Finset.range (r + 1) ⊆ Finset.range (m + 1) :=
    Finset.range_subset_range.mpr (by omega)
  have hfactor : ∀ β ∈ Finset.range (m + 1),
      (if β ≤ r then (-1 : ℚ) ^ r * (s - k - 2 * r + β) ^ a * (t + β) ^ b else 0) =
      (-1 : ℚ) ^ r * (if β ≤ r then (s - k - 2 * r + β) ^ a * (t + β) ^ b else 0) := by
    intro β _
    by_cases h : β ≤ r
    · simp [h, mul_assoc]
    · simp [h]
  rw [Finset.sum_congr rfl hfactor, ← Finset.mul_sum]
  congr 1
  have hgoal : (∑ β ∈ Finset.range (m + 1),
        (if β ≤ r then (s - (k : ℚ) - 2 * (r : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b else 0)) =
      ∑ β ∈ Finset.range (r + 1),
        (s - (k : ℚ) - 2 * (r : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b := by
    have hsub2 : ∀ x ∈ Finset.range (m + 1),
        x ∉ Finset.range (r + 1) →
        (if x ≤ r then (s - (k : ℚ) - 2 * (r : ℚ) + ((x : ℕ) : ℚ)) ^ a * (t + ((x : ℕ) : ℚ)) ^ b else 0) = 0 := by
      intro x _ hnot
      rw [if_neg]
      intro hle
      apply hnot
      rw [Finset.mem_range]
      omega
    have hsub_eq := Finset.sum_subset hsub hsub2
    rw [← hsub_eq]
    apply Finset.sum_congr rfl
    intro β hβ
    rw [Finset.mem_range] at hβ
    rw [if_pos (by omega)]
  rw [hgoal, hrm]
theorem monomial_truncation (e a b m : ℕ) (hab : a + b + 1 ≤ e) (hm : e ≤ m)
    (s t : ℚ) :
    (∑ δ ∈ Finset.range 2, ∑ k ∈ Finset.range (e + 1),
      ∑ l ∈ Finset.range (m + 1), ∑ β ∈ Finset.range (m + 1),
        if δ + k + l + β = m then (-1 : ℚ) ^ (l + β) * (e.choose k : ℚ) *
          (s - k - 2 * l - β) ^ a * (t + β) ^ b
        else 0) = 0 := by
  classical
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  simp only [Finset.sum_range_zero, zero_add]
  have hk_le : ∀ k ∈ Finset.range (e + 1), k ≤ m := by
    intro k hk
    rw [Finset.mem_range] at hk
    omega
  have hS0 : (∑ k ∈ Finset.range (e + 1), ∑ l ∈ Finset.range (m + 1), ∑ β ∈ Finset.range (m + 1),
        if k + l + β = m then (-1 : ℚ) ^ (l + β) * (e.choose k : ℚ) *
          (s - k - 2 * l - β) ^ a * (t + β) ^ b else 0) =
      ∑ k ∈ Finset.range (e + 1), (e.choose k : ℚ) *
        (((-1 : ℚ) ^ (m - k)) * ∑ β ∈ Finset.range (m - k + 1),
          (s - (k : ℚ) - 2 * (((m - k : ℕ)) : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkm := hk_le k hk
    have hinner := inner_zero_eq a b m k hkm s t
    have hfactor : (∑ l ∈ Finset.range (m + 1), ∑ β ∈ Finset.range (m + 1),
          if k + l + β = m then (-1 : ℚ) ^ (l + β) * (e.choose k : ℚ) *
            (s - k - 2 * l - β) ^ a * (t + β) ^ b else 0) =
        (e.choose k : ℚ) * (∑ l ∈ Finset.range (m + 1), ∑ β ∈ Finset.range (m + 1),
          if k + l + β = m then (-1 : ℚ) ^ (l + β) *
            (s - k - 2 * l - β) ^ a * (t + β) ^ b else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro β _
      by_cases h : k + l + β = m
      · rw [if_pos h, if_pos h]; ring
      · rw [if_neg h, if_neg h]; ring
    rw [hfactor, hinner]
  have hS1 : (∑ k ∈ Finset.range (e + 1), ∑ l ∈ Finset.range (m + 1), ∑ β ∈ Finset.range (m + 1),
        if 1 + k + l + β = m then (-1 : ℚ) ^ (l + β) * (e.choose k : ℚ) *
          (s - k - 2 * l - β) ^ a * (t + β) ^ b else 0) =
      ∑ k ∈ Finset.range (e + 1), (e.choose k : ℚ) *
        (if k + 1 ≤ m then ((-1 : ℚ) ^ (m - 1 - k)) * ∑ β ∈ Finset.range (m - k),
          (s - (k : ℚ) - 2 * ((((m - 1 - k : ℕ))) : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b else 0) := by
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k ≤ m := hk_le k hk
    by_cases hk1 : k + 1 ≤ m
    · have hcond : ∀ l β : ℕ, (1 + k + l + β = m) ↔ (1 + k + l + β = m) := by
        intro l β; rfl
      have hinner1 := inner_one_eq a b m k hk1 s t
      have hfactor1 : (∑ l ∈ Finset.range (m + 1), ∑ β ∈ Finset.range (m + 1),
            if 1 + k + l + β = m then (-1 : ℚ) ^ (l + β) * (e.choose k : ℚ) *
              (s - k - 2 * l - β) ^ a * (t + β) ^ b else 0) =
          (e.choose k : ℚ) * (∑ l ∈ Finset.range (m + 1), ∑ β ∈ Finset.range (m + 1),
            if 1 + k + l + β = m then (-1 : ℚ) ^ (l + β) *
              (s - k - 2 * l - β) ^ a * (t + β) ^ b else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro β _
        by_cases h : 1 + k + l + β = m
        · rw [if_pos h, if_pos h]; ring
        · rw [if_neg h, if_neg h]; ring
      rw [hfactor1, hinner1, if_pos hk1]
    · rw [if_neg hk1]
      have hempty : (∑ l ∈ Finset.range (m + 1), ∑ β ∈ Finset.range (m + 1),
            if 1 + k + l + β = m then (-1 : ℚ) ^ (l + β) * (e.choose k : ℚ) *
              (s - k - 2 * l - β) ^ a * (t + β) ^ b else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro l _
        apply Finset.sum_eq_zero
        intro β _
        rw [if_neg]
        omega
      rw [hempty]
      ring
  have hR_eq : ∀ k ∈ Finset.range (e + 1),
      (truncPoly a b m s t).eval (k : ℚ) =
        (∑ β ∈ Finset.range (m - k + 1),
          (s - (k : ℚ) - 2 * (((m - k : ℕ)) : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b) -
        (∑ β ∈ Finset.range (m - k),
          (s - (k : ℚ) - 2 * ((((m - 1 - k : ℕ))) : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b) := by
    intro k hk
    have hkm : k ≤ m := hk_le k hk
    have hR_form := truncPoly_eval_form a b m s t k
    have hF0 := fiber_expand a b (m - k) s t k
    by_cases hk1 : k + 1 ≤ m
    ·
      have hF1 := fiber_expand a b (m - 1 - k) s t k
      have hcast_mk : (((m - k : ℕ)) : ℚ) = (m : ℚ) - (k : ℚ) := Nat.cast_sub hkm
      have hcast_m1k : ((((m - 1 - k : ℕ))) : ℚ) = (m : ℚ) - 1 - (k : ℚ) := by
        have h1 : 1 ≤ m := by omega
        have h2 : k ≤ m - 1 := by omega
        have e1 : (((m - 1 - k : ℕ)) : ℚ) = ((m - 1 : ℕ) : ℚ) - (k : ℚ) := Nat.cast_sub h2
        have e2 : (((m - 1 : ℕ)) : ℚ) = (m : ℚ) - 1 := Nat.cast_sub h1
        rw [e1, e2]
      have hr1_eq : m - 1 - k + 1 = m - k := by omega
      have hP1_eq : ∀ i ∈ Finset.range (a + 1),
          (s - (k : ℚ) - 2 * (((m - k : ℕ)) : ℚ)) ^ (a - i) =
          ((k : ℚ) + (s - 2 * (m : ℚ))) ^ (a - i) := by
        intro i _
        rw [hcast_mk]
        ring
      have hQ1_eq : ∀ ij ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1),
          (faulhaberPoly (ij.1 + ij.2)).eval ((((m - k : ℕ)) : ℚ) + 1) =
          (faulhaberPoly (ij.1 + ij.2)).eval (((m : ℚ) + 1) - (k : ℚ)) := by
        intro ij _
        congr 1
        rw [hcast_mk]
        ring
      have hP2_eq : ∀ i ∈ Finset.range (a + 1),
          (s - (k : ℚ) - 2 * ((((m - 1 - k : ℕ))) : ℚ)) ^ (a - i) =
          ((k : ℚ) + (s - 2 * (m : ℚ) + 2)) ^ (a - i) := by
        intro i _
        rw [hcast_m1k]
        ring
      have hQ2_eq : ∀ ij ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1),
          (faulhaberPoly (ij.1 + ij.2)).eval ((((m - 1 - k : ℕ)) : ℚ) + 1) =
          (faulhaberPoly (ij.1 + ij.2)).eval ((m : ℚ) - (k : ℚ)) := by
        intro ij _
        congr 1
        rw [← Nat.cast_add_one, hr1_eq, hcast_mk]
      have hR_F : (truncPoly a b m s t).eval (k : ℚ) =
          (∑ β ∈ Finset.range (m - k + 1),
            (s - (k : ℚ) - 2 * (((m - k : ℕ)) : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b) -
          (∑ β ∈ Finset.range (m - k),
            (s - (k : ℚ) - 2 * ((((m - 1 - k : ℕ))) : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b) := by
        have hF1_rw : (∑ β ∈ Finset.range (m - k),
            (s - (k : ℚ) - 2 * ((((m - 1 - k : ℕ))) : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b) =
            ∑ β ∈ Finset.range (m - 1 - k + 1),
              (s - (k : ℚ) - 2 * ((((m - 1 - k : ℕ))) : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b := by
          rw [hr1_eq]
        rw [hR_form, hF0, hF1_rw, hF1]
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i hi
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j hj
        have hP1 := hP1_eq i (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
        have hP2 := hP2_eq i (Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
        have hij_mem : (i, j) ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1) := by
          rw [Finset.mem_product]
          exact ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
            Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega)⟩
        have hQ1 := hQ1_eq (i, j) hij_mem
        have hQ2 := hQ2_eq (i, j) hij_mem
        rw [hP1, hP2, hQ1, hQ2]
        ring
      exact hR_F
    ·
      have hkm_eq : k = m := by omega
      rw [hkm_eq]
      have hF0_0 := fiber_expand a b 0 s t m
      have hR_form_m := truncPoly_eval_form a b m s t m
      have hF1_empty : (∑ β ∈ Finset.range (m - m),
          (s - (m : ℚ) - 2 * ((((m - 1 - m : ℕ))) : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b) = 0 := by
        have hmm : m - m = 0 := Nat.sub_self m
        rw [hmm]
        simp
      have hQ2_zero : ∀ ij ∈ Finset.range (a + 1) ×ˢ Finset.range (b + 1),
          (faulhaberPoly (ij.1 + ij.2)).eval ((m : ℚ) - (m : ℚ)) = 0 := by
        intro ij _
        rw [sub_self]
        exact faulhaber_zero _
      have hR_eq_m : (truncPoly a b m s t).eval (m : ℚ) =
          (∑ β ∈ Finset.range (m - m + 1),
            (s - (m : ℚ) - 2 * (((m - m : ℕ)) : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b) -
          (∑ β ∈ Finset.range (m - m),
            (s - (m : ℚ) - 2 * ((((m - 1 - m : ℕ))) : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b) := by
        have hmm : m - m = 0 := Nat.sub_self m
        rw [hR_form_m, hF1_empty, sub_zero, hmm]
        rw [hF0_0]
        have hsecond_zero : (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
            ((a.choose i : ℚ) * (b.choose j : ℚ) * t ^ (b - j)) *
              (((m : ℚ) + (s - 2 * (m : ℚ) + 2)) ^ (a - i) *
                (faulhaberPoly (i + j)).eval ((m : ℚ) - (m : ℚ)))) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          apply Finset.sum_eq_zero
          intro j _
          have hQ : (faulhaberPoly (i + j)).eval ((m : ℚ) - (m : ℚ)) = 0 := by
            rw [sub_self]
            exact faulhaber_zero _
          rw [hQ, mul_zero, mul_zero]
        have hfirst_match : (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
            ((a.choose i : ℚ) * (b.choose j : ℚ) * t ^ (b - j)) *
              ((((m : ℚ) + (s - 2 * (m : ℚ)))) ^ (a - i) *
                (faulhaberPoly (i + j)).eval (((m : ℚ) + 1) - (m : ℚ)))) =
            ∑ β ∈ Finset.range (0 + 1),
              (s - (m : ℚ) - 2 * (((0 : ℕ)) : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b := by
          have hF0_0_rw := hF0_0
          rw [hF0_0_rw]
          apply Finset.sum_congr rfl
          intro i hi
          apply Finset.sum_congr rfl
          intro j hj
          have hP1m : (((m : ℚ) + (s - 2 * (m : ℚ)))) ^ (a - i) =
              (s - (m : ℚ) - 2 * (((0 : ℕ)) : ℚ)) ^ (a - i) := by
            congr 1
            simp only [Nat.cast_zero, mul_zero, sub_zero]
            ring
          have hQ1m : (faulhaberPoly (i + j)).eval (((m : ℚ) + 1) - (m : ℚ)) =
              (faulhaberPoly (i + j)).eval ((((0 : ℕ)) : ℚ) + 1) := by
            congr 1
            simp only [Nat.cast_zero, zero_add]
            ring
          rw [hP1m, hQ1m]
          ring
        have eAB : (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
            ((a.choose i : ℚ) * (b.choose j : ℚ) * t ^ (b - j)) *
              ((((m : ℚ) + (s - 2 * (m : ℚ)))) ^ (a - i) *
                (faulhaberPoly (i + j)).eval (((m : ℚ) + 1) - (m : ℚ)) -
              (((m : ℚ) + (s - 2 * (m : ℚ) + 2))) ^ (a - i) *
                (faulhaberPoly (i + j)).eval ((m : ℚ) - (m : ℚ)))) =
            (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
              ((a.choose i : ℚ) * (b.choose j : ℚ) * t ^ (b - j)) *
                ((((m : ℚ) + (s - 2 * (m : ℚ)))) ^ (a - i) *
                  (faulhaberPoly (i + j)).eval (((m : ℚ) + 1) - (m : ℚ)))) -
            (∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1),
              ((a.choose i : ℚ) * (b.choose j : ℚ) * t ^ (b - j)) *
                ((((m : ℚ) + (s - 2 * (m : ℚ) + 2))) ^ (a - i) *
                  (faulhaberPoly (i + j)).eval ((m : ℚ) - (m : ℚ)))) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro i _
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j _
          rw [mul_sub]
        rw [eAB, hsecond_zero, sub_zero]
        exact hfirst_match.trans hF0_0
      exact hR_eq_m
  rw [hS0, hS1, ← Finset.sum_add_distrib]
  have hRdeg : (truncPoly a b m s t).natDegree < e :=
    truncPoly_natDegree_lt a b m e hab s t
  have hmom := IncidenceMoments.alternating_polynomial_moment_zero e
    (truncPoly a b m s t) hRdeg
  have efin : (∑ k ∈ Finset.range (e + 1),
        ((e.choose k : ℚ) * (((-1 : ℚ) ^ (m - k)) * ∑ β ∈ Finset.range (m - k + 1),
          (s - (k : ℚ) - 2 * (((m - k : ℕ)) : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b) +
        (e.choose k : ℚ) * (if k + 1 ≤ m then ((-1 : ℚ) ^ (m - 1 - k)) * ∑ β ∈ Finset.range (m - k),
          (s - (k : ℚ) - 2 * ((((m - 1 - k : ℕ))) : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b else 0))) =
      (-1 : ℚ) ^ m * ∑ k ∈ Finset.range (e + 1),
        (-1 : ℚ) ^ k * (e.choose k : ℚ) * (truncPoly a b m s t).eval (k : ℚ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hkm : k ≤ m := hk_le k hk
    have eR := hR_eq k hk
    by_cases hk1 : k + 1 ≤ m
    · rw [if_pos hk1]
      have hr1_eq : m - 1 - k + 1 = m - k := by omega
      have eY : (-1 : ℚ) ^ (m - 1 - k) = -(-1 : ℚ) ^ (m - k) := by
        have e : (-1 : ℚ) ^ (m - k) = (-1 : ℚ) ^ (m - 1 - k) * (-1) := by
          conv_lhs => rw [← hr1_eq]
          rw [pow_succ]
        linear_combination e
      rw [eR, eY, neg_one_pow_sub m k hkm]
      ring
    · rw [if_neg hk1]
      have hkm_eq : k = m := by omega
      rw [hkm_eq]
      have hmem : m ∈ Finset.range (e + 1) := by rw [← hkm_eq]; exact hk
      have eRm := hR_eq m hmem
      rw [eRm]
      have hF1z : (∑ β ∈ Finset.range (m - m),
          (s - (m : ℚ) - 2 * ((((m - 1 - m : ℕ))) : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b) = 0 := by
        have hmm0 : m - m = 0 := Nat.sub_self m
        rw [hmm0]
        simp
      rw [hF1z, sub_zero]
      rw [Nat.sub_self m]
      rw [pow_zero, one_mul]
      simp only [mul_zero, add_zero]
      have hsq : (-1 : ℚ) ^ m * (-1 : ℚ) ^ m = 1 := by
        rw [← pow_add]
        have : m + m = 2 * m := by omega
        rw [this, pow_mul]
        simp
      have hsq_symm : (1 : ℚ) = (-1 : ℚ) ^ m * (-1 : ℚ) ^ m := hsq.symm
      linear_combination ((e.choose m : ℚ) *
        (∑ β ∈ Finset.range (0 + 1),
          (s - (m : ℚ) - 2 * (((0 : ℕ)) : ℚ) + (β : ℚ)) ^ a * (t + (β : ℚ)) ^ b)) * hsq_symm
  rw [efin, hmom, mul_zero]
theorem eval_monomial_trunc (c : ℚ) (d : Fin 2 →₀ ℕ) (s t : ℚ) (k l β : ℕ) :
    MvPolynomial.eval (Fin.cons (s - k - 2 * l - β) (fun _ : Fin 1 => t + β))
      (MvPolynomial.monomial d c)
      = c * (s - k - 2 * l - β) ^ (d 0) * (t + β) ^ (d 1) := by
  rw [MvPolynomial.eval_monomial,
    Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
  simp only [Fin.cons_zero, Fin.cons_one]
  ring
theorem eval_trunc_eq_sum (P : BaseHilbertPolynomial) (s t : ℚ) (k l β : ℕ) :
    MvPolynomial.eval (Fin.cons (s - k - 2 * l - β) (fun _ : Fin 1 => t + β)) P =
      ∑ d ∈ P.support,
        P.coeff d * (s - k - 2 * l - β) ^ (d 0) * (t + β) ^ (d 1) := by
  conv_lhs => rw [MvPolynomial.as_sum P]
  rw [MvPolynomial.eval_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [eval_monomial_trunc]
theorem truncation (e : ℕ) (P : BaseHilbertPolynomial) (hP : P.totalDegree + 1 ≤ e)
    (m : ℕ) (hm : e ≤ m) (s t : ℚ) :
    (∑ δ ∈ Finset.range 2, ∑ k ∈ Finset.range (e + 1),
      ∑ l ∈ Finset.range (m + 1), ∑ β ∈ Finset.range (m + 1),
        if δ + k + l + β = m then
          ((-1 : ℚ) ^ (l + β) * (e.choose k : ℚ)) *
            MvPolynomial.eval (Fin.cons (s - k - 2 * l - β) (fun _ : Fin 1 => t + β)) P
        else 0) = 0 := by
  classical
  have hif : ∀ (c : Prop) [Decidable c] (G : (Fin 2 →₀ ℕ) → ℚ),
      (if c then ∑ d ∈ P.support, G d else 0) =
      ∑ d ∈ P.support, (if c then G d else 0) := by
    intro c _ G
    split_ifs with h <;> simp [h]
  have swap1 : ∀ (G : ℕ → (Fin 2 →₀ ℕ) → ℚ),
      (∑ β ∈ Finset.range (m + 1), ∑ d ∈ P.support, G β d) =
      (∑ d ∈ P.support, ∑ β ∈ Finset.range (m + 1), G β d) :=
    fun _ => Finset.sum_comm
  have swap2 : ∀ (G : ℕ → (Fin 2 →₀ ℕ) → ℚ),
      (∑ l ∈ Finset.range (m + 1), ∑ d ∈ P.support, G l d) =
      (∑ d ∈ P.support, ∑ l ∈ Finset.range (m + 1), G l d) :=
    fun _ => Finset.sum_comm
  have swap3 : ∀ (G : ℕ → (Fin 2 →₀ ℕ) → ℚ),
      (∑ k ∈ Finset.range (e + 1), ∑ d ∈ P.support, G k d) =
      (∑ d ∈ P.support, ∑ k ∈ Finset.range (e + 1), G k d) :=
    fun _ => Finset.sum_comm
  have swap4 : ∀ (G : ℕ → (Fin 2 →₀ ℕ) → ℚ),
      (∑ δ ∈ Finset.range 2, ∑ d ∈ P.support, G δ d) =
      (∑ d ∈ P.support, ∑ δ ∈ Finset.range 2, G δ d) :=
    fun _ => Finset.sum_comm
  simp only [eval_trunc_eq_sum]
  simp only [Finset.mul_sum]
  simp only [hif]
  simp only [swap1, swap2, swap3, swap4]
  apply Finset.sum_eq_zero
  intro d hd
  have hle := MvPolynomial.le_totalDegree (p := P) (s := d) hd
  have hsum : d.sum (fun _ e => e) = d 0 + d 1 := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
  have hdeg : d 0 + d 1 + 1 ≤ e := by omega
  have hM : (∑ δ ∈ Finset.range 2, ∑ k ∈ Finset.range (e + 1),
      ∑ l ∈ Finset.range (m + 1), ∑ β ∈ Finset.range (m + 1),
        if δ + k + l + β = m then (-1 : ℚ) ^ (l + β) * (e.choose k : ℚ) *
          (s - k - 2 * l - β) ^ (d 0) * (t + β) ^ (d 1)
        else 0) = 0 :=
    monomial_truncation e (d 0) (d 1) m hdeg hm s t
  have efac : (∑ δ ∈ Finset.range 2, ∑ k ∈ Finset.range (e + 1),
      ∑ l ∈ Finset.range (m + 1), ∑ β ∈ Finset.range (m + 1),
        if δ + k + l + β = m then
          ((-1 : ℚ) ^ (l + β) * (e.choose k : ℚ)) *
            (P.coeff d * (s - k - 2 * l - β) ^ (d 0) * (t + β) ^ (d 1))
        else 0) =
      P.coeff d * (∑ δ ∈ Finset.range 2, ∑ k ∈ Finset.range (e + 1),
        ∑ l ∈ Finset.range (m + 1), ∑ β ∈ Finset.range (m + 1),
          if δ + k + l + β = m then (-1 : ℚ) ^ (l + β) * (e.choose k : ℚ) *
            (s - k - 2 * l - β) ^ (d 0) * (t + β) ^ (d 1)
          else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro δ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro β _
    by_cases h : δ + k + l + β = m
    · simp only [if_pos h]
      ring
    · simp only [if_neg h, mul_zero]
  rw [efac, hM, mul_zero]
end TripleRankTrunc
end DistinctDistances.TrackB
end
