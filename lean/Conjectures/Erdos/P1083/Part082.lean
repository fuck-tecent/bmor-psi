import Mathlib
import Conjectures.Erdos.P1083.Part078

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackB.Degree
noncomputable section
namespace DistinctDistances.TrackB
noncomputable section
open scoped BigOperators
open LinearMap (BilinForm)
section Ruling
variable {e h j N : ℕ} (C : SkewCoordinates e)
  (V : AffineVariety (skewDim e)) (Γ : AffineVariety (skewDim e + e))
  (H : Poly (skewDim e)) (a : Fin e)
  (he : 3 ≤ e) (hh : 1 ≤ h ∧ h + 2 ≤ e) (hd : V.dimension = flatDim e + h)
  (R : IsRulingIncidence C V Γ H a j N)
include he hh hd R
namespace FiberEquations
local instance ddLocal888x1597z0part1 (R : Type*) {M : Type*} [CommSemiring R] {σ : Type*} (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
local instance ddLocal888part1u0 : AddRightCancelMonoid (Fin 2 →₀ ℕ) :=
  { (inferInstance : AddMonoid (Fin 2 →₀ ℕ)) with add_right_cancel := fun _ _ _ h => add_right_cancel h }
local instance ddLocal888part1u1 : AddRightCancelMonoid (Fin 3 →₀ ℕ) :=
  { (inferInstance : AddMonoid (Fin 3 →₀ ℕ)) with add_right_cancel := fun _ _ _ h => add_right_cancel h }
omit V a he hh hd R h j N in
theorem pairPullback_section_product {e : ℕ} (C : SkewCoordinates e)
    (Γ : AffineVariety (skewDim e + e)) (H : Poly (skewDim e))
    (s t u : ℕ) :
    Module.finrank ℂ (HilbertMulti.sectionSpace
      (HilbertMulti.blockWeight (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1)))
      (Ideal.map (MvPolynomial.rename
        (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
        (MvPolynomial.vanishingIdeal ℂ
          (pairRepresentatives (liftedParameterBase C Γ H))))
      (HilbertMulti.tripleDegree s t u)) =
    pairHilbert (liftedParameterBase C Γ H) s t * (skewDim e + 1).multichoose u := by
  classical
  have hPairSpace : HilbertMulti.sectionSpace
      (HilbertMulti.blockWeight (HilbertMulti.pairBlocks e (e + e)))
      (MvPolynomial.vanishingIdeal ℂ
        (pairRepresentatives (liftedParameterBase C Γ H)))
      (HilbertMulti.pairDegree s t) = pairSection (liftedParameterBase C Γ H) s t := by
    rw [HilbertMulti.sectionSpace, HilbertMulti.pairBlockPiece]
    rfl
  have hPairRank : pairHilbert (liftedParameterBase C Γ H) s t +
      Module.finrank ℂ (sectionKernel
        (MvPolynomial.vanishingIdeal ℂ
          (pairRepresentatives (liftedParameterBase C Γ H)))
        {d : Fin (e + (e + e)) →₀ ℕ |
          (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
          (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t}) =
      Module.finrank ℂ (MvPolynomial.restrictSupport ℂ
        {d : Fin (e + (e + e)) →₀ ℕ |
          (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
          (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t}) :=
    pairSection_finrank_eq _ _ _
  have hTripleRank : Module.finrank ℂ (HilbertMulti.sectionSpace
        (HilbertMulti.blockWeight (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1)))
        (Ideal.map (MvPolynomial.rename
          (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
          (MvPolynomial.vanishingIdeal ℂ
            (pairRepresentatives (liftedParameterBase C Γ H))))
        (HilbertMulti.tripleDegree s t u)) +
      Module.finrank ℂ (sectionKernel
        (Ideal.map (MvPolynomial.rename
          (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
          (MvPolynomial.vanishingIdeal ℂ
            (pairRepresentatives (liftedParameterBase C Γ H))))
        {d : Fin (e + (e + e) + (skewDim e + 1)) →₀ ℕ |
          (∑ i : Fin e, d (Fin.castAdd (skewDim e + 1) (Fin.castAdd (e + e) i))) = s ∧
          (∑ i : Fin (e + e), d (Fin.castAdd (skewDim e + 1) (Fin.natAdd e i))) = t ∧
          (∑ i : Fin (skewDim e + 1), d (Fin.natAdd (e + (e + e)) i)) = u}) =
      Module.finrank ℂ (MvPolynomial.restrictSupport ℂ
        {d : Fin (e + (e + e) + (skewDim e + 1)) →₀ ℕ |
          (∑ i : Fin e, d (Fin.castAdd (skewDim e + 1) (Fin.castAdd (e + e) i))) = s ∧
          (∑ i : Fin (e + e), d (Fin.castAdd (skewDim e + 1) (Fin.natAdd e i))) = t ∧
          (∑ i : Fin (skewDim e + 1), d (Fin.natAdd (e + (e + e)) i)) = u}) := by
    haveI := finite_tripleExponents (n := e) (m := e + e) (o := skewDim e + 1)
      (s := s) (t := t) (u := u)
    have hspace : HilbertMulti.sectionSpace
        (HilbertMulti.blockWeight (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1)))
        (Ideal.map (MvPolynomial.rename
          (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
          (MvPolynomial.vanishingIdeal ℂ
            (pairRepresentatives (liftedParameterBase C Γ H))))
        (HilbertMulti.tripleDegree s t u) =
        (MvPolynomial.restrictSupport ℂ
          {d : Fin (e + (e + e) + (skewDim e + 1)) →₀ ℕ |
            (∑ i : Fin e, d (Fin.castAdd (skewDim e + 1) (Fin.castAdd (e + e) i))) = s ∧
            (∑ i : Fin (e + e), d (Fin.castAdd (skewDim e + 1) (Fin.natAdd e i))) = t ∧
            (∑ i : Fin (skewDim e + 1), d (Fin.natAdd (e + (e + e)) i)) = u}).map
          (Ideal.Quotient.mkₐ ℂ (Ideal.map (MvPolynomial.rename
            (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
            (MvPolynomial.vanishingIdeal ℂ
              (pairRepresentatives (liftedParameterBase C Γ H))))).toLinearMap := by
      rw [HilbertMulti.sectionSpace, HilbertMulti.tripleBlockPiece]
    rw [hspace]
    exact section_finrank_eq _ _
  have hAmbient : Module.finrank ℂ (MvPolynomial.restrictSupport ℂ
        {d : Fin (e + (e + e) + (skewDim e + 1)) →₀ ℕ |
          (∑ i : Fin e, d (Fin.castAdd (skewDim e + 1) (Fin.castAdd (e + e) i))) = s ∧
          (∑ i : Fin (e + e), d (Fin.castAdd (skewDim e + 1) (Fin.natAdd e i))) = t ∧
          (∑ i : Fin (skewDim e + 1), d (Fin.natAdd (e + (e + e)) i)) = u}) =
      Module.finrank ℂ (MvPolynomial.restrictSupport ℂ
        {d : Fin (e + (e + e)) →₀ ℕ |
          (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
          (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t}) *
        (skewDim e + 1).multichoose u := by
    rw [ambientTripleCount, ambientPairCount]
  have hKernelProduct : Module.finrank ℂ (sectionKernel
        (Ideal.map (MvPolynomial.rename
          (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
          (MvPolynomial.vanishingIdeal ℂ
            (pairRepresentatives (liftedParameterBase C Γ H))))
        {d : Fin (e + (e + e) + (skewDim e + 1)) →₀ ℕ |
          (∑ i : Fin e, d (Fin.castAdd (skewDim e + 1) (Fin.castAdd (e + e) i))) = s ∧
          (∑ i : Fin (e + e), d (Fin.castAdd (skewDim e + 1) (Fin.natAdd e i))) = t ∧
          (∑ i : Fin (skewDim e + 1), d (Fin.natAdd (e + (e + e)) i)) = u}) =
      Module.finrank ℂ (sectionKernel
        (MvPolynomial.vanishingIdeal ℂ
          (pairRepresentatives (liftedParameterBase C Γ H)))
        {d : Fin (e + (e + e)) →₀ ℕ |
          (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
          (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t}) *
        (skewDim e + 1).multichoose u := by
    have hRenameHom : ∀ (g : Poly (e + (e + e))) (d : Fin 2 →₀ ℕ),
        g.IsWeightedHomogeneous
          (HilbertMulti.blockWeight (HilbertMulti.pairBlocks e (e + e))) d →
        (MvPolynomial.rename
          (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))) g).IsWeightedHomogeneous
          (HilbertMulti.blockWeight (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1)))
          (HilbertMulti.tripleDegree (d 0) (d 1) 0) := by
      intro g d hg
      refine MvPolynomial.IsWeightedHomogeneous.induction_on
        (motive := fun p _ => (MvPolynomial.rename
          (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))) p).IsWeightedHomogeneous
          (HilbertMulti.blockWeight (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1)))
          (HilbertMulti.tripleDegree (d 0) (d 1) 0))
        ?_ ?_ ?_ hg
      · simpa only [map_zero] using MvPolynomial.isWeightedHomogeneous_zero ℂ
          (HilbertMulti.blockWeight (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1)))
          (HilbertMulti.tripleDegree (d 0) (d 1) 0)
      · intro p q hp hq ihp ihq
        simpa only [map_add] using ihp.add ihq
      · intro a r ha
        rw [MvPolynomial.rename_eq_aeval, MvPolynomial.aeval_monomial]
        have hs : (∑ i ∈ a.support, a i • HilbertMulti.blockWeight
            (HilbertMulti.pairBlocks e (e + e)) i) = d := by
          simpa only [Finsupp.weight_apply, Finsupp.sum] using ha
        have hX : ∀ i : Fin (e + (e + e)),
            (MvPolynomial.X (Fin.castAdd (skewDim e + 1) i) :
              Poly (e + (e + e) + (skewDim e + 1))).IsWeightedHomogeneous
              (HilbertMulti.blockWeight (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1)))
              (HilbertMulti.tripleDegree
                (((HilbertMulti.blockWeight (HilbertMulti.pairBlocks e (e + e))) i) 0)
                (((HilbertMulti.blockWeight (HilbertMulti.pairBlocks e (e + e))) i) 1) 0) := by
          intro i
          have h := MvPolynomial.isWeightedHomogeneous_X ℂ
            (HilbertMulti.blockWeight (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1)))
            (Fin.castAdd (skewDim e + 1) i)
          have hEq : HilbertMulti.blockWeight
              (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1))
              (Fin.castAdd (skewDim e + 1) i) =
              HilbertMulti.tripleDegree
                (((HilbertMulti.blockWeight (HilbertMulti.pairBlocks e (e + e))) i) 0)
                (((HilbertMulti.blockWeight (HilbertMulti.pairBlocks e (e + e))) i) 1) 0 := by
            cases i using Fin.addCases with
            | left j =>
              ext k
              fin_cases k <;>
                simp [HilbertMulti.blockWeight, HilbertMulti.tripleBlocks,
                  HilbertMulti.tripleDegree, HilbertMulti.pairBlocks,
                  Finsupp.single_apply, Fin.addCases_left, Fin.addCases_right]
            | right j =>
              ext k
              fin_cases k <;>
                simp [HilbertMulti.blockWeight, HilbertMulti.tripleBlocks,
                  HilbertMulti.tripleDegree, HilbertMulti.pairBlocks,
                  Finsupp.single_apply, Fin.addCases_left, Fin.addCases_right]
          rwa [hEq] at h
        have hprod := MvPolynomial.IsWeightedHomogeneous.prod a.support
          (fun i => (MvPolynomial.X (Fin.castAdd (skewDim e + 1) i) :
            Poly (e + (e + e) + (skewDim e + 1))) ^ a i)
          (fun i => a i • HilbertMulti.tripleDegree
            (((HilbertMulti.blockWeight (HilbertMulti.pairBlocks e (e + e))) i) 0)
            (((HilbertMulti.blockWeight (HilbertMulti.pairBlocks e (e + e))) i) 1) 0)
          (fun i _ => (hX i).pow (a i))
        have hC := MvPolynomial.isWeightedHomogeneous_C
          (HilbertMulti.blockWeight (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1))) r
        have h := hC.mul hprod
        have hDeg : (∑ i ∈ a.support, a i • HilbertMulti.tripleDegree
            (((HilbertMulti.blockWeight (HilbertMulti.pairBlocks e (e + e))) i) 0)
            (((HilbertMulti.blockWeight (HilbertMulti.pairBlocks e (e + e))) i) 1) 0) =
            HilbertMulti.tripleDegree (d 0) (d 1) 0 := by
          have h0' : ((∑ i ∈ a.support, a i • HilbertMulti.blockWeight
              (HilbertMulti.pairBlocks e (e + e)) i) 0) = d 0 :=
            congrArg (· 0) hs
          have h1' : ((∑ i ∈ a.support, a i • HilbertMulti.blockWeight
              (HilbertMulti.pairBlocks e (e + e)) i) 1) = d 1 :=
            congrArg (· 1) hs
          ext k
          fin_cases k
          · simpa [HilbertMulti.tripleDegree, HilbertMulti.blockWeight,
              HilbertMulti.pairBlocks, HilbertMulti.tripleBlocks,
              Finsupp.single_apply, Fin.addCases_left, Fin.addCases_right] using h0'
          · simpa [HilbertMulti.tripleDegree, HilbertMulti.blockWeight,
              HilbertMulti.pairBlocks, HilbertMulti.tripleBlocks,
              Finsupp.single_apply, Fin.addCases_left, Fin.addCases_right] using h1'
          · simp [HilbertMulti.tripleDegree, HilbertMulti.blockWeight,
              HilbertMulti.pairBlocks, HilbertMulti.tripleBlocks,
              Finsupp.single_apply, Fin.addCases_left, Fin.addCases_right]
        simpa only [Finsupp.prod, MvPolynomial.algebraMap_eq, zero_add, hDeg,
          Function.comp_apply] using h
    have hPtX : ∀ k : Fin (skewDim e + 1),
        (MvPolynomial.X (Fin.natAdd (e + (e + e)) k) :
          Poly (e + (e + e) + (skewDim e + 1))).IsWeightedHomogeneous
          (HilbertMulti.blockWeight (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1)))
          (HilbertMulti.tripleDegree 0 0 1) := by
      intro k
      have wpt : HilbertMulti.blockWeight
          (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1))
          (Fin.natAdd (e + (e + e)) k) =
          HilbertMulti.tripleDegree 0 0 1 := by
        ext j
        fin_cases j <;>
          simp [HilbertMulti.blockWeight, HilbertMulti.tripleBlocks,
            HilbertMulti.tripleDegree]
      have h := MvPolynomial.isWeightedHomogeneous_X ℂ
        (HilbertMulti.blockWeight (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1)))
        (Fin.natAdd (e + (e + e)) k)
      rwa [wpt] at h
    have hAddSTU : HilbertMulti.tripleDegree s t 0 + HilbertMulti.tripleDegree 0 0 u =
        HilbertMulti.tripleDegree s t u := by
      ext j
      fin_cases j <;>
        simp [HilbertMulti.tripleDegree, add_zero, zero_add]
    have hPtMono : ∀ (q : Fin (skewDim e + 1) →₀ ℕ) (hq : q.degree = u),
        (∏ k ∈ Finset.univ, MvPolynomial.X (Fin.natAdd (e + (e + e)) k) ^
          q k : Poly (e + (e + e) + (skewDim e + 1))).IsWeightedHomogeneous
          (HilbertMulti.blockWeight (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1)))
          (HilbertMulti.tripleDegree 0 0 u) := by
      intro q hq
      have hprod := MvPolynomial.IsWeightedHomogeneous.prod Finset.univ
        (fun k => (MvPolynomial.X (Fin.natAdd (e + (e + e)) k) :
          Poly (e + (e + e) + (skewDim e + 1))) ^ q k)
        (fun k => q k • HilbertMulti.tripleDegree 0 0 1)
        (fun k _ => (hPtX k).pow (q k))
      have hDegPt : (∑ k ∈ Finset.univ, q k • HilbertMulti.tripleDegree 0 0 1) =
          HilbertMulti.tripleDegree 0 0 u := by
        ext j
        fin_cases j
        · simp [HilbertMulti.tripleDegree, HilbertMulti.blockWeight,
            HilbertMulti.pairBlocks, HilbertMulti.tripleBlocks,
            Finsupp.single_apply, Fin.addCases_left, Fin.addCases_right]
        · simp [HilbertMulti.tripleDegree, HilbertMulti.blockWeight,
            HilbertMulti.pairBlocks, HilbertMulti.tripleBlocks,
            Finsupp.single_apply, Fin.addCases_left, Fin.addCases_right]
        · simpa [HilbertMulti.tripleDegree, HilbertMulti.blockWeight,
            HilbertMulti.pairBlocks, HilbertMulti.tripleBlocks,
            Finsupp.single_apply, Fin.addCases_left, Fin.addCases_right,
            Finsupp.degree_eq_sum, smul_eq_mul, mul_one] using hq
      rw [hDegPt] at hprod
      exact hprod
    have hJhom : (MvPolynomial.vanishingIdeal ℂ
        (pairRepresentatives (liftedParameterBase C Γ H))).IsHomogeneous
        (MvPolynomial.weightedHomogeneousSubmodule ℂ
          (HilbertMulti.blockWeight (HilbertMulti.pairBlocks e (e + e)))) :=
      pairRepresentatives_blockHomogeneous (liftedParameterBase C Γ H)
    have hIpullHom : (Ideal.map (MvPolynomial.rename
        (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
        (MvPolynomial.vanishingIdeal ℂ
          (pairRepresentatives (liftedParameterBase C Γ H)))).IsHomogeneous
        (MvPolynomial.weightedHomogeneousSubmodule ℂ
          (HilbertMulti.blockWeight (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1)))) := by
      obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists
        (MvPolynomial.weightedHomogeneousSubmodule ℂ
          (HilbertMulti.blockWeight (HilbertMulti.pairBlocks e (e + e))))
        (MvPolynomial.vanishingIdeal ℂ
          (pairRepresentatives (liftedParameterBase C Γ H)))).mp hJhom
      rw [hS, Ideal.map_span]
      apply Ideal.homogeneous_span
      rintro q ⟨p, ⟨z, hz, rfl⟩, rfl⟩
      obtain ⟨d, hd⟩ := z.property
      exact ⟨_, hRenameHom _ _ hd⟩
    have hsPt : {d : Fin (skewDim e + 1) →₀ ℕ | d.degree = u}.Finite :=
      Finsupp.finite_of_degree_eq u
    letI := hsPt.fintype
    have hPtCardNat : Nat.card {d : Fin (skewDim e + 1) →₀ ℕ | d.degree = u} =
        (skewDim e + 1).multichoose u := by
      rw [OAI.PiExponentJets.W64.card_exponents_degree]
      simp
    let Psi : (∀ _ : ↥{d : Fin (skewDim e + 1) →₀ ℕ | d.degree = u},
        ↥(sectionKernel
          (MvPolynomial.vanishingIdeal ℂ
            (pairRepresentatives (liftedParameterBase C Γ H)))
          {d : Fin (e + (e + e)) →₀ ℕ |
            (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
            (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t})) →ₗ[ℂ]
        ↥(sectionKernel
          (Ideal.map (MvPolynomial.rename
            (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
            (MvPolynomial.vanishingIdeal ℂ
              (pairRepresentatives (liftedParameterBase C Γ H))))
          {d : Fin (e + (e + e) + (skewDim e + 1)) →₀ ℕ |
            (∑ i : Fin e, d (Fin.castAdd (skewDim e + 1) (Fin.castAdd (e + e) i))) = s ∧
            (∑ i : Fin (e + e), d (Fin.castAdd (skewDim e + 1) (Fin.natAdd e i))) = t ∧
            (∑ i : Fin (skewDim e + 1), d (Fin.natAdd (e + (e + e)) i)) = u}) := {
      toFun := fun f => ⟨⟨∑ q ∈ Finset.univ,
        (MvPolynomial.rename
          (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1)))
          (((f q).val).val) : Poly (e + (e + e) + (skewDim e + 1))) *
        (∏ k ∈ Finset.univ, MvPolynomial.X (Fin.natAdd (e + (e + e)) k) ^
          ((q.val) k) : Poly (e + (e + e) + (skewDim e + 1))), by
            have hAddGen : HilbertMulti.tripleDegree ((HilbertMulti.pairDegree s t) 0)
                ((HilbertMulti.pairDegree s t) 1) 0 + HilbertMulti.tripleDegree 0 0 u =
                HilbertMulti.tripleDegree s t u := by
              ext j
              fin_cases j <;>
                simp [HilbertMulti.tripleDegree, HilbertMulti.pairDegree, add_zero, zero_add]
            have hEach : ∀ q : ↥{d : Fin (skewDim e + 1) →₀ ℕ | d.degree = u},
                ((MvPolynomial.rename
                  (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1)))
                  (((f q).val).val) : Poly (e + (e + e) + (skewDim e + 1))) *
                (∏ k ∈ Finset.univ, MvPolynomial.X (Fin.natAdd (e + (e + e)) k) ^
                  ((q.val) k) : Poly (e + (e + e) + (skewDim e + 1)))).IsWeightedHomogeneous
                  (HilbertMulti.blockWeight (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1)))
                  (HilbertMulti.tripleDegree s t u) := by
              intro q
              have hPairHom : ((((f q).val).val)).IsWeightedHomogeneous
                  (HilbertMulti.blockWeight (HilbertMulti.pairBlocks e (e + e)))
                  (HilbertMulti.pairDegree s t) := by
                rw [← MvPolynomial.mem_weightedHomogeneousSubmodule, HilbertMulti.pairBlockPiece]
                exact (f q).val.property
              have hRen0 := hRenameHom _ _ hPairHom
              have hPt := hPtMono q.val q.property
              have hMul := hRen0.mul hPt
              rwa [hAddGen] at hMul
            have hSumHom : (∑ q ∈ Finset.univ,
                (MvPolynomial.rename
                  (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1)))
                  (((f q).val).val) : Poly (e + (e + e) + (skewDim e + 1))) *
                (∏ k ∈ Finset.univ, MvPolynomial.X (Fin.natAdd (e + (e + e)) k) ^
                  ((q.val) k) : Poly (e + (e + e) + (skewDim e + 1)))).IsWeightedHomogeneous
                (HilbertMulti.blockWeight (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1)))
                (HilbertMulti.tripleDegree s t u) :=
              MvPolynomial.IsWeightedHomogeneous.sum _ _ _ (fun q _ => hEach q)
            rw [← HilbertMulti.tripleBlockPiece]
            exact hSumHom⟩, by
            have hSumIdeal : (∑ q ∈ Finset.univ,
                (MvPolynomial.rename
                  (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1)))
                  (((f q).val).val) : Poly (e + (e + e) + (skewDim e + 1))) *
                (∏ k ∈ Finset.univ, MvPolynomial.X (Fin.natAdd (e + (e + e)) k) ^
                  ((q.val) k) : Poly (e + (e + e) + (skewDim e + 1)))) ∈
                Ideal.map (MvPolynomial.rename
                  (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
                  (MvPolynomial.vanishingIdeal ℂ
                    (pairRepresentatives (liftedParameterBase C Γ H))) := by
              apply Ideal.sum_mem
              intro q _
              have hker := (f q).property
              have h0 : ((Ideal.Quotient.mkₐ ℂ (MvPolynomial.vanishingIdeal ℂ
                  (pairRepresentatives (liftedParameterBase C Γ H)))).toLinearMap.domRestrict
                  (MvPolynomial.restrictSupport ℂ {d : Fin (e + (e + e)) →₀ ℕ |
                    (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
                    (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t})) (f q).val = 0 :=
                LinearMap.mem_ker.mp hker
              have hmk : (Ideal.Quotient.mkₐ ℂ (MvPolynomial.vanishingIdeal ℂ
                  (pairRepresentatives (liftedParameterBase C Γ H)))) (((f q).val).val) = 0 := by
                simpa using h0
              have hJ : ((((f q).val).val)) ∈ MvPolynomial.vanishingIdeal ℂ
                  (pairRepresentatives (liftedParameterBase C Γ H)) := by
                have h0mk : Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ
                  (pairRepresentatives (liftedParameterBase C Γ H))) (((f q).val).val) = 0 := by
                  simpa using hmk
                exact Ideal.Quotient.eq_zero_iff_mem.mp h0mk
              have hRenMem : (MvPolynomial.rename
                  (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1)))
                  (((f q).val).val) : Poly (e + (e + e) + (skewDim e + 1))) ∈
                Ideal.map (MvPolynomial.rename
                  (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
                  (MvPolynomial.vanishingIdeal ℂ
                    (pairRepresentatives (liftedParameterBase C Γ H))) :=
                Ideal.mem_map_of_mem _ hJ
              exact Ideal.mul_mem_right _ _ hRenMem
            apply LinearMap.mem_ker.mpr
            have hmk : (Ideal.Quotient.mkₐ ℂ (Ideal.map (MvPolynomial.rename
                (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
                (MvPolynomial.vanishingIdeal ℂ
                  (pairRepresentatives (liftedParameterBase C Γ H)))))
              (∑ q ∈ Finset.univ,
                (MvPolynomial.rename
                  (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1)))
                  (((f q).val).val) : Poly (e + (e + e) + (skewDim e + 1))) *
                (∏ k ∈ Finset.univ, MvPolynomial.X (Fin.natAdd (e + (e + e)) k) ^
                  ((q.val) k) : Poly (e + (e + e) + (skewDim e + 1)))) = 0 := by
              have h0mk : Ideal.Quotient.mk (Ideal.map (MvPolynomial.rename
                  (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
                  (MvPolynomial.vanishingIdeal ℂ
                    (pairRepresentatives (liftedParameterBase C Γ H))))
                (∑ q ∈ Finset.univ,
                  (MvPolynomial.rename
                    (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1)))
                    (((f q).val).val) : Poly (e + (e + e) + (skewDim e + 1))) *
                  (∏ k ∈ Finset.univ, MvPolynomial.X (Fin.natAdd (e + (e + e)) k) ^
                    ((q.val) k) : Poly (e + (e + e) + (skewDim e + 1)))) = 0 :=
                Ideal.Quotient.eq_zero_iff_mem.mpr hSumIdeal
              simpa using h0mk
            simpa using hmk⟩,
      map_add' := by
        intro x y
        apply Subtype.ext
        apply Subtype.ext
        simp only [Pi.add_apply, Submodule.coe_add, map_add, add_mul, Finset.sum_add_distrib],
      map_smul' := by
        intro c x
        apply Subtype.ext
        apply Subtype.ext
        have hRenSmul : ∀ (p : Poly (e + (e + e))),
            MvPolynomial.rename
              (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1)))
              (c • p) =
            c • MvPolynomial.rename
              (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1)))
              p := by
          intro p
          simp [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.rename_C]
        simp only [Pi.smul_apply, Submodule.coe_smul, hRenSmul, smul_mul_assoc, Finset.smul_sum,
          RingHom.id_apply] }
    have hPsiSurj : Function.Surjective Psi := by
      classical
      intro y
      have hPmem : (y.val.val : Poly (e + (e + e) + (skewDim e + 1))) ∈
          Ideal.map (MvPolynomial.rename
            (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
            (MvPolynomial.vanishingIdeal ℂ
              (pairRepresentatives (liftedParameterBase C Γ H))) := by
        have hker := y.property
        have h0 : ((Ideal.Quotient.mkₐ ℂ (Ideal.map (MvPolynomial.rename
            (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
            (MvPolynomial.vanishingIdeal ℂ
              (pairRepresentatives (liftedParameterBase C Γ H))))).toLinearMap.domRestrict
            (MvPolynomial.restrictSupport ℂ {d : Fin (e + (e + e) + (skewDim e + 1)) →₀ ℕ |
              (∑ i : Fin e, d (Fin.castAdd (skewDim e + 1) (Fin.castAdd (e + e) i))) = s ∧
              (∑ i : Fin (e + e), d (Fin.castAdd (skewDim e + 1) (Fin.natAdd e i))) = t ∧
              (∑ i : Fin (skewDim e + 1), d (Fin.natAdd (e + (e + e)) i)) = u})) y.val = 0 :=
          LinearMap.mem_ker.mp hker
        have hmk : (Ideal.Quotient.mkₐ ℂ (Ideal.map (MvPolynomial.rename
            (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
            (MvPolynomial.vanishingIdeal ℂ
              (pairRepresentatives (liftedParameterBase C Γ H))))) (y.val.val) = 0 := by
          simpa using h0
        have h0mk : Ideal.Quotient.mk (Ideal.map (MvPolynomial.rename
            (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
            (MvPolynomial.vanishingIdeal ℂ
              (pairRepresentatives (liftedParameterBase C Γ H)))) (y.val.val) = 0 := by
          simpa using hmk
        exact Ideal.Quotient.eq_zero_iff_mem.mp h0mk
      have hPsupp : ((y.val.val : Poly (e + (e + e) + (skewDim e + 1))).support : Set _) ⊆
          {d : Fin (e + (e + e) + (skewDim e + 1)) →₀ ℕ |
            (∑ i : Fin e, d (Fin.castAdd (skewDim e + 1) (Fin.castAdd (e + e) i))) = s ∧
            (∑ i : Fin (e + e), d (Fin.castAdd (skewDim e + 1) (Fin.natAdd e i))) = t ∧
            (∑ i : Fin (skewDim e + 1), d (Fin.natAdd (e + (e + e)) i)) = u} :=
        y.val.property
      have hGA0 : ∀ q : Fin (skewDim e + 1) →₀ ℕ,
          q ∉ (y.val.val : Poly (e + (e + e) + (skewDim e + 1))).support.image (fun d => rspt d) →
          (∑ d ∈ (y.val.val : Poly (e + (e + e) + (skewDim e + 1))).support with rspt d = q,
            MvPolynomial.monomial (rspair d)
              ((y.val.val : Poly (e + (e + e) + (skewDim e + 1))).coeff d)) = 0 := by
        intro q hq
        have hempty : (y.val.val : Poly (e + (e + e) + (skewDim e + 1))).support.filter
            (fun d => rspt d = q) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro d hd heq
          exact hq (heq ▸ Finset.mem_image_of_mem _ hd)
        rw [hempty, Finset.sum_empty]
      have hFAsub : ∀ q : Fin (skewDim e + 1) →₀ ℕ,
          q ∈ (y.val.val : Poly (e + (e + e) + (skewDim e + 1))).support.image (fun d => rspt d) →
          q.degree = u := by
        intro q hq
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hq
        have hd3 := (hPsupp hd).2.2
        rw [Finsupp.degree_eq_sum]
        simpa [rspt] using hd3
      have hGsupp : ∀ q0 : Fin (skewDim e + 1) →₀ ℕ,
          (∑ d ∈ (y.val.val : Poly (e + (e + e) + (skewDim e + 1))).support with rspt d = q0,
            MvPolynomial.monomial (rspair d)
              ((y.val.val : Poly (e + (e + e) + (skewDim e + 1))).coeff d)) ∈
          MvPolynomial.restrictSupport ℂ {d : Fin (e + (e + e)) →₀ ℕ |
            (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
            (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t} := by
        intro q0
        have hterm : ∀ d ∈ (y.val.val : Poly (e + (e + e) + (skewDim e + 1))).support,
            rspt d = q0 →
            (MvPolynomial.monomial (rspair d)
              ((y.val.val : Poly (e + (e + e) + (skewDim e + 1))).coeff d)).IsWeightedHomogeneous
              (HilbertMulti.blockWeight (HilbertMulti.pairBlocks e (e + e)))
              (HilbertMulti.pairDegree s t) := by
          intro d hd _
          have hsd := (hPsupp hd).1
          have hstd := (hPsupp hd).2.1
          have hrsp0 : (∑ i : Fin e, (rspair d) (Fin.castAdd (e + e) i)) = s := by
            have hcongr : ∀ i : Fin e, (rspair d) (Fin.castAdd (e + e) i) =
                d (Fin.castAdd (skewDim e + 1) (Fin.castAdd (e + e) i)) := fun i => by simp [rspair]
            rw [Finset.sum_congr rfl (fun i _ => hcongr i)]
            exact hsd
          have hrsp1 : (∑ i : Fin (e + e), (rspair d) (Fin.natAdd e i)) = t := by
            have hcongr : ∀ i : Fin (e + e), (rspair d) (Fin.natAdd e i) =
                d (Fin.castAdd (skewDim e + 1) (Fin.natAdd e i)) := fun i => by simp [rspair]
            rw [Finset.sum_congr rfl (fun i _ => hcongr i)]
            exact hstd
          exact rmono_pair_homog _ _ hrsp0 hrsp1
        have hsum := MvPolynomial.IsWeightedHomogeneous.sum _ _ _
          (fun d hd => hterm d (Finset.mem_filter.mp hd).1 (Finset.mem_filter.mp hd).2)
        rw [← HilbertMulti.pairBlockPiece, MvPolynomial.mem_weightedHomogeneousSubmodule]
        exact hsum
      have hGAJ : ∀ q0 : Fin (skewDim e + 1) →₀ ℕ,
          (∑ d ∈ (y.val.val : Poly (e + (e + e) + (skewDim e + 1))).support with rspt d = q0,
            MvPolynomial.monomial (rspair d)
              ((y.val.val : Poly (e + (e + e) + (skewDim e + 1))).coeff d)) ∈
          MvPolynomial.vanishingIdeal ℂ
            (pairRepresentatives (liftedParameterBase C Γ H)) := by
        intro q0
        exact rpullback_fiber_ideal C Γ H _ hPmem q0
      refine ⟨fun q => ⟨⟨∑ d ∈ (y.val.val : Poly (e + (e + e) + (skewDim e + 1))).support with
          rspt d = (q.val),
          MvPolynomial.monomial (rspair d)
            ((y.val.val : Poly (e + (e + e) + (skewDim e + 1))).coeff d), hGsupp (q.val)⟩, ?_⟩, ?_⟩
      · have hmk : (Ideal.Quotient.mkₐ ℂ (MvPolynomial.vanishingIdeal ℂ
            (pairRepresentatives (liftedParameterBase C Γ H))))
            (∑ d ∈ (y.val.val : Poly (e + (e + e) + (skewDim e + 1))).support with rspt d = (q.val),
              MvPolynomial.monomial (rspair d)
                ((y.val.val : Poly (e + (e + e) + (skewDim e + 1))).coeff d)) = 0 := by
          have h0mk : Ideal.Quotient.mk (MvPolynomial.vanishingIdeal ℂ
              (pairRepresentatives (liftedParameterBase C Γ H)))
              (∑ d ∈ (y.val.val : Poly (e + (e + e) + (skewDim e + 1))).support with rspt d = (q.val),
                MvPolynomial.monomial (rspair d)
                  ((y.val.val : Poly (e + (e + e) + (skewDim e + 1))).coeff d)) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (hGAJ _)
          simpa using h0mk
        exact LinearMap.mem_ker.mpr (by simpa using hmk)
      · have hPA := rsplit_general (y.val.val : Poly (e + (e + e) + (skewDim e + 1)))
        have hPtSum : (y.val.val : Poly (e + (e + e) + (skewDim e + 1))) =
            ∑ q' ∈ (Finset.univ : Finset ↥{d : Fin (skewDim e + 1) →₀ ℕ | d.degree = u}),
            (MvPolynomial.rename
              (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1)))
              (∑ d ∈ (y.val.val : Poly (e + (e + e) + (skewDim e + 1))).support with rspt d = ((q'.val)),
                MvPolynomial.monomial (rspair d)
                  ((y.val.val : Poly (e + (e + e) + (skewDim e + 1))).coeff d)) : Poly (e + (e + e) + (skewDim e + 1))) *
            MvPolynomial.monomial
              (∑ k ∈ Finset.univ, Finsupp.single (Fin.natAdd (e + (e + e)) k) (((q'.val)) k)) (1 : ℂ) := by
          have hinj : Set.InjOn
              (Subtype.val : ↥{d : Fin (skewDim e + 1) →₀ ℕ | d.degree = u} → Fin (skewDim e + 1) →₀ ℕ)
              ↑(Finset.univ : Finset ↥{d : Fin (skewDim e + 1) →₀ ℕ | d.degree = u}) :=
            fun a _ b _ h => Subtype.ext h
          calc (y.val.val : Poly (e + (e + e) + (skewDim e + 1)))
              = ∑ q ∈ (y.val.val : Poly (e + (e + e) + (skewDim e + 1))).support.image (fun d => rspt d),
                (MvPolynomial.rename
                (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1)))
                (∑ d ∈ (y.val.val : Poly (e + (e + e) + (skewDim e + 1))).support with rspt d = q,
                  MvPolynomial.monomial (rspair d)
                    ((y.val.val : Poly (e + (e + e) + (skewDim e + 1))).coeff d)) : Poly (e + (e + e) + (skewDim e + 1))) *
              MvPolynomial.monomial
                (∑ k ∈ Finset.univ, Finsupp.single (Fin.natAdd (e + (e + e)) k) (q k)) (1 : ℂ) := hPA
            _ = ∑ q' ∈ Finset.univ.image
                (Subtype.val : ↥{d : Fin (skewDim e + 1) →₀ ℕ | d.degree = u} → Fin (skewDim e + 1) →₀ ℕ),
                (MvPolynomial.rename
                (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1)))
                (∑ d ∈ (y.val.val : Poly (e + (e + e) + (skewDim e + 1))).support with rspt d = q',
                  MvPolynomial.monomial (rspair d)
                    ((y.val.val : Poly (e + (e + e) + (skewDim e + 1))).coeff d)) : Poly (e + (e + e) + (skewDim e + 1))) *
              MvPolynomial.monomial
                (∑ k ∈ Finset.univ, Finsupp.single (Fin.natAdd (e + (e + e)) k) (q' k)) (1 : ℂ) := by
              apply Finset.sum_subset
              · intro q hq
                apply Finset.mem_image.mpr
                refine ⟨⟨q, hFAsub q hq⟩, Finset.mem_univ _, rfl⟩
              · intro x hximg hxFA
                have hxv : (∑ d ∈ (y.val.val : Poly (e + (e + e) + (skewDim e + 1))).support with rspt d = x,
                    MvPolynomial.monomial (rspair d)
                      ((y.val.val : Poly (e + (e + e) + (skewDim e + 1))).coeff d)) = 0 :=
                  hGA0 x hxFA
                rw [hxv, map_zero, zero_mul]
            _ = ∑ q' ∈ (Finset.univ : Finset ↥{d : Fin (skewDim e + 1) →₀ ℕ | d.degree = u}),
              (MvPolynomial.rename
                (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1)))
                (∑ d ∈ (y.val.val : Poly (e + (e + e) + (skewDim e + 1))).support with rspt d = ((q'.val)),
                  MvPolynomial.monomial (rspair d)
                    ((y.val.val : Poly (e + (e + e) + (skewDim e + 1))).coeff d)) : Poly (e + (e + e) + (skewDim e + 1))) *
              MvPolynomial.monomial
                (∑ k ∈ Finset.univ, Finsupp.single (Fin.natAdd (e + (e + e)) k) (((q'.val)) k)) (1 : ℂ) :=
              Finset.sum_image hinj
        have hPolyEq : (∑ q' ∈ (Finset.univ : Finset ↥{d : Fin (skewDim e + 1) →₀ ℕ | d.degree = u}),
            (MvPolynomial.rename
              (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1)))
              (∑ d ∈ (y.val.val : Poly (e + (e + e) + (skewDim e + 1))).support with rspt d = ((q'.val)),
                MvPolynomial.monomial (rspair d)
                  ((y.val.val : Poly (e + (e + e) + (skewDim e + 1))).coeff d)) : Poly (e + (e + e) + (skewDim e + 1))) *
            (∏ k ∈ Finset.univ, MvPolynomial.X (Fin.natAdd (e + (e + e)) k) ^ (((q'.val)) k) :
              Poly (e + (e + e) + (skewDim e + 1)))) =
            (y.val.val : Poly (e + (e + e) + (skewDim e + 1))) :=
          (Finset.sum_congr rfl (fun q' _ => by rw [rprod_pt_eq_monomial _ Finset.univ])).trans
            hPtSum.symm
        apply Subtype.ext
        apply Subtype.ext
        exact hPolyEq
    have hPsiInj : Function.Injective Psi := by
      intro f1 f2 h12
      have h12poly : (∑ q ∈ Finset.univ, (MvPolynomial.rename
          (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1)))
          (((((f1) q).val).val) : Poly (e + (e + e)))) *
          (∏ k ∈ Finset.univ, MvPolynomial.X (Fin.natAdd (e + (e + e)) k) ^
            (((q.val)) k) : Poly (e + (e + e) + (skewDim e + 1)))) =
          (∑ q ∈ Finset.univ, (MvPolynomial.rename
          (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1)))
          (((((f2) q).val).val) : Poly (e + (e + e)))) *
          (∏ k ∈ Finset.univ, MvPolynomial.X (Fin.natAdd (e + (e + e)) k) ^
            (((q.val)) k) : Poly (e + (e + e) + (skewDim e + 1)))) :=
        congrArg (fun x : ↥(sectionKernel
          (Ideal.map (MvPolynomial.rename
            (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
            (MvPolynomial.vanishingIdeal ℂ
              (pairRepresentatives (liftedParameterBase C Γ H))))
          {d : Fin (e + (e + e) + (skewDim e + 1)) →₀ ℕ |
            (∑ i : Fin e, d (Fin.castAdd (skewDim e + 1) (Fin.castAdd (e + e) i))) = s ∧
            (∑ i : Fin (e + e), d (Fin.castAdd (skewDim e + 1) (Fin.natAdd e i))) = t ∧
            (∑ i : Fin (skewDim e + 1), d (Fin.natAdd (e + (e + e)) i)) = u}) =>
          ((x.val).val : Poly (e + (e + e) + (skewDim e + 1)))) h12
      have hSe : (∑ q ∈ Finset.univ, (MvPolynomial.rename
          (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1)))
          (((((f1) q).val).val - (((f2) q).val).val) : Poly (e + (e + e)))) *
          (∏ k ∈ Finset.univ, MvPolynomial.X (Fin.natAdd (e + (e + e)) k) ^
            (((q.val)) k) : Poly (e + (e + e) + (skewDim e + 1)))) = 0 := by
        have hdistrib : (∑ q ∈ Finset.univ, (MvPolynomial.rename
            (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1)))
            (((((f1) q).val).val - (((f2) q).val).val) : Poly (e + (e + e)))) *
            (∏ k ∈ Finset.univ, MvPolynomial.X (Fin.natAdd (e + (e + e)) k) ^
              (((q.val)) k) : Poly (e + (e + e) + (skewDim e + 1)))) =
            (∑ q ∈ Finset.univ, (MvPolynomial.rename
            (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1)))
            (((((f1) q).val).val) : Poly (e + (e + e)))) *
            (∏ k ∈ Finset.univ, MvPolynomial.X (Fin.natAdd (e + (e + e)) k) ^
              (((q.val)) k) : Poly (e + (e + e) + (skewDim e + 1)))) -
            (∑ q ∈ Finset.univ, (MvPolynomial.rename
            (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1)))
            (((((f2) q).val).val) : Poly (e + (e + e)))) *
            (∏ k ∈ Finset.univ, MvPolynomial.X (Fin.natAdd (e + (e + e)) k) ^
              (((q.val)) k) : Poly (e + (e + e) + (skewDim e + 1)))) := by
          simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
        rw [hdistrib, h12poly, sub_self]
      have hall : ∀ q : ↥{d : Fin (skewDim e + 1) →₀ ℕ | d.degree = u},
          (((((f1) q).val).val - (((f2) q).val).val) : Poly (e + (e + e))) = 0 :=
        rcore_inj (u := u) (g := fun q : ↥{d : Fin (skewDim e + 1) →₀ ℕ | d.degree = u} =>
          (((((f1) q).val).val - (((f2) q).val).val) : Poly (e + (e + e)))) hSe
      have hconcl : f1 = f2 := by
        apply funext
        intro q0
        have hg0 : (((((f1) q0).val).val - (((f2) q0).val).val) : Poly (e + (e + e))) = 0 := hall q0
        have hpoly : ((((f1 q0).val).val) : Poly (e + (e + e))) = ((((f2 q0).val).val) : Poly (e + (e + e))) :=
          sub_eq_zero.mp hg0
        have h1 : ((f1 q0).val) = ((f2 q0).val) := Subtype.ext hpoly
        have h2 : f1 q0 = f2 q0 := Subtype.ext h1
        exact h2
      exact hconcl
    haveI := finite_pairExponents (n := e) (m := e + e) (s := s) (t := t)
    haveI := moduleFinite_restrictSupport
      {d : Fin (e + (e + e)) →₀ ℕ |
        (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
        (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t}
    haveI : Module.Finite ℂ ↥(sectionKernel
        (MvPolynomial.vanishingIdeal ℂ
          (pairRepresentatives (liftedParameterBase C Γ H)))
        {d : Fin (e + (e + e)) →₀ ℕ |
          (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
          (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t}) :=
      Module.Finite.of_injective (sectionKernel
        (MvPolynomial.vanishingIdeal ℂ
          (pairRepresentatives (liftedParameterBase C Γ H)))
        {d : Fin (e + (e + e)) →₀ ℕ |
          (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
          (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t}).subtype Subtype.val_injective
    haveI := finite_tripleExponents (n := e) (m := e + e) (o := skewDim e + 1)
      (s := s) (t := t) (u := u)
    haveI := moduleFinite_restrictSupport
      {d : Fin (e + (e + e) + (skewDim e + 1)) →₀ ℕ |
        (∑ i : Fin e, d (Fin.castAdd (skewDim e + 1) (Fin.castAdd (e + e) i))) = s ∧
        (∑ i : Fin (e + e), d (Fin.castAdd (skewDim e + 1) (Fin.natAdd e i))) = t ∧
        (∑ i : Fin (skewDim e + 1), d (Fin.natAdd (e + (e + e)) i)) = u}
    haveI : Module.Finite ℂ ↥(sectionKernel
        (Ideal.map (MvPolynomial.rename
          (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
          (MvPolynomial.vanishingIdeal ℂ
            (pairRepresentatives (liftedParameterBase C Γ H))))
        {d : Fin (e + (e + e) + (skewDim e + 1)) →₀ ℕ |
          (∑ i : Fin e, d (Fin.castAdd (skewDim e + 1) (Fin.castAdd (e + e) i))) = s ∧
          (∑ i : Fin (e + e), d (Fin.castAdd (skewDim e + 1) (Fin.natAdd e i))) = t ∧
          (∑ i : Fin (skewDim e + 1), d (Fin.natAdd (e + (e + e)) i)) = u}) :=
      Module.Finite.of_injective (sectionKernel
        (Ideal.map (MvPolynomial.rename
          (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
          (MvPolynomial.vanishingIdeal ℂ
            (pairRepresentatives (liftedParameterBase C Γ H))))
        {d : Fin (e + (e + e) + (skewDim e + 1)) →₀ ℕ |
          (∑ i : Fin e, d (Fin.castAdd (skewDim e + 1) (Fin.castAdd (e + e) i))) = s ∧
          (∑ i : Fin (e + e), d (Fin.castAdd (skewDim e + 1) (Fin.natAdd e i))) = t ∧
          (∑ i : Fin (skewDim e + 1), d (Fin.natAdd (e + (e + e)) i)) = u}).subtype
        Subtype.val_injective
    have hPiRank : ∀ (ι : Type) [Fintype ι] (V : Type) [AddCommGroup V] [Module ℂ V]
        (hFreePi : ∀ _ : ι, Module.Free ℂ V) (hFinPi : ∀ _ : ι, Module.Finite ℂ V)
        (c : ℕ) (hcard : Fintype.card ι = c),
        Module.finrank ℂ (∀ _ : ι, V) = Module.finrank ℂ V * c := by
      intro ι _ V _ _ hFreePi hFinPi c hcard
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        hcard, mul_comm]
    have hFreePiConcrete : ∀ _ : ↥{d : Fin (skewDim e + 1) →₀ ℕ | d.degree = u}, Module.Free ℂ ↥(sectionKernel
        (MvPolynomial.vanishingIdeal ℂ
          (pairRepresentatives (liftedParameterBase C Γ H)))
        {d : Fin (e + (e + e)) →₀ ℕ |
          (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
          (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t}) :=
      fun _ => Module.Free.of_divisionRing ℂ ↥(sectionKernel
        (MvPolynomial.vanishingIdeal ℂ
          (pairRepresentatives (liftedParameterBase C Γ H)))
        {d : Fin (e + (e + e)) →₀ ℕ |
          (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
          (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t})
    have hFinPiConcrete : ∀ _ : ↥{d : Fin (skewDim e + 1) →₀ ℕ | d.degree = u}, Module.Finite ℂ ↥(sectionKernel
        (MvPolynomial.vanishingIdeal ℂ
          (pairRepresentatives (liftedParameterBase C Γ H)))
        {d : Fin (e + (e + e)) →₀ ℕ |
          (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
          (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t}) :=
      fun _ => inferInstance
    have hCardConcrete : Fintype.card ↥{d : Fin (skewDim e + 1) →₀ ℕ | d.degree = u} =
        (skewDim e + 1).multichoose u := by
      rw [← Nat.card_eq_fintype_card, hPtCardNat]
    have hDomRank : Module.finrank ℂ (∀ _ : ↥{d : Fin (skewDim e + 1) →₀ ℕ | d.degree = u},
        ↥(sectionKernel
          (MvPolynomial.vanishingIdeal ℂ
            (pairRepresentatives (liftedParameterBase C Γ H)))
          {d : Fin (e + (e + e)) →₀ ℕ |
            (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
            (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t})) =
        Module.finrank ℂ (sectionKernel
          (MvPolynomial.vanishingIdeal ℂ
            (pairRepresentatives (liftedParameterBase C Γ H)))
          {d : Fin (e + (e + e)) →₀ ℕ |
            (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
            (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t}) *
          (skewDim e + 1).multichoose u :=
      hPiRank ↥{d : Fin (skewDim e + 1) →₀ ℕ | d.degree = u} ↥(sectionKernel
        (MvPolynomial.vanishingIdeal ℂ
          (pairRepresentatives (liftedParameterBase C Γ H)))
        {d : Fin (e + (e + e)) →₀ ℕ |
          (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
          (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t}) hFreePiConcrete hFinPiConcrete
        ((skewDim e + 1).multichoose u) hCardConcrete
    have hLe : Module.finrank ℂ (sectionKernel
          (Ideal.map (MvPolynomial.rename
            (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
            (MvPolynomial.vanishingIdeal ℂ
              (pairRepresentatives (liftedParameterBase C Γ H))))
          {d : Fin (e + (e + e) + (skewDim e + 1)) →₀ ℕ |
            (∑ i : Fin e, d (Fin.castAdd (skewDim e + 1) (Fin.castAdd (e + e) i))) = s ∧
            (∑ i : Fin (e + e), d (Fin.castAdd (skewDim e + 1) (Fin.natAdd e i))) = t ∧
            (∑ i : Fin (skewDim e + 1), d (Fin.natAdd (e + (e + e)) i)) = u}) ≤
        Module.finrank ℂ (sectionKernel
          (MvPolynomial.vanishingIdeal ℂ
            (pairRepresentatives (liftedParameterBase C Γ H)))
          {d : Fin (e + (e + e)) →₀ ℕ |
            (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
            (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t}) *
          (skewDim e + 1).multichoose u := by
      have h1 := Psi.finrank_range_le
      have hrange : LinearMap.range Psi = ⊤ := LinearMap.range_eq_top.mpr hPsiSurj
      rw [hrange, finrank_top, hDomRank] at h1
      exact h1
    have hGe : Module.finrank ℂ (sectionKernel
          (MvPolynomial.vanishingIdeal ℂ
            (pairRepresentatives (liftedParameterBase C Γ H)))
          {d : Fin (e + (e + e)) →₀ ℕ |
            (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
            (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t}) *
          (skewDim e + 1).multichoose u ≤
        Module.finrank ℂ (sectionKernel
          (Ideal.map (MvPolynomial.rename
            (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
            (MvPolynomial.vanishingIdeal ℂ
              (pairRepresentatives (liftedParameterBase C Γ H))))
          {d : Fin (e + (e + e) + (skewDim e + 1)) →₀ ℕ |
            (∑ i : Fin e, d (Fin.castAdd (skewDim e + 1) (Fin.castAdd (e + e) i))) = s ∧
            (∑ i : Fin (e + e), d (Fin.castAdd (skewDim e + 1) (Fin.natAdd e i))) = t ∧
            (∑ i : Fin (skewDim e + 1), d (Fin.natAdd (e + (e + e)) i)) = u}) := by
      have h := LinearMap.finrank_le_finrank_of_injective hPsiInj
      rw [hDomRank] at h
      exact h
    exact Nat.le_antisymm hLe hGe
  have hArith : Module.finrank ℂ (HilbertMulti.sectionSpace
        (HilbertMulti.blockWeight (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1)))
        (Ideal.map (MvPolynomial.rename
          (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
          (MvPolynomial.vanishingIdeal ℂ
            (pairRepresentatives (liftedParameterBase C Γ H))))
        (HilbertMulti.tripleDegree s t u)) =
      pairHilbert (liftedParameterBase C Γ H) s t * (skewDim e + 1).multichoose u := by
    have h2 : Module.finrank ℂ (HilbertMulti.sectionSpace
          (HilbertMulti.blockWeight (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1)))
          (Ideal.map (MvPolynomial.rename
            (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
            (MvPolynomial.vanishingIdeal ℂ
              (pairRepresentatives (liftedParameterBase C Γ H))))
          (HilbertMulti.tripleDegree s t u)) +
        Module.finrank ℂ (sectionKernel
          (MvPolynomial.vanishingIdeal ℂ
            (pairRepresentatives (liftedParameterBase C Γ H)))
          {d : Fin (e + (e + e)) →₀ ℕ |
            (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
            (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t}) *
          (skewDim e + 1).multichoose u =
        pairHilbert (liftedParameterBase C Γ H) s t * (skewDim e + 1).multichoose u +
        Module.finrank ℂ (sectionKernel
          (MvPolynomial.vanishingIdeal ℂ
            (pairRepresentatives (liftedParameterBase C Γ H)))
          {d : Fin (e + (e + e)) →₀ ℕ |
            (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
            (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t}) *
          (skewDim e + 1).multichoose u := by
      calc Module.finrank ℂ (HilbertMulti.sectionSpace
              (HilbertMulti.blockWeight (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1)))
              (Ideal.map (MvPolynomial.rename
                (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
                (MvPolynomial.vanishingIdeal ℂ
                  (pairRepresentatives (liftedParameterBase C Γ H))))
              (HilbertMulti.tripleDegree s t u)) +
            Module.finrank ℂ (sectionKernel
              (MvPolynomial.vanishingIdeal ℂ
                (pairRepresentatives (liftedParameterBase C Γ H)))
              {d : Fin (e + (e + e)) →₀ ℕ |
                (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
                (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t}) *
              (skewDim e + 1).multichoose u
          = Module.finrank ℂ (HilbertMulti.sectionSpace
              (HilbertMulti.blockWeight (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1)))
              (Ideal.map (MvPolynomial.rename
                (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
                (MvPolynomial.vanishingIdeal ℂ
                  (pairRepresentatives (liftedParameterBase C Γ H))))
              (HilbertMulti.tripleDegree s t u)) +
            Module.finrank ℂ (sectionKernel
              (Ideal.map (MvPolynomial.rename
                (Fin.castAdd (skewDim e + 1) : Fin (e + (e + e)) → Fin (e + (e + e) + (skewDim e + 1))))
                (MvPolynomial.vanishingIdeal ℂ
                  (pairRepresentatives (liftedParameterBase C Γ H))))
              {d : Fin (e + (e + e) + (skewDim e + 1)) →₀ ℕ |
                (∑ i : Fin e, d (Fin.castAdd (skewDim e + 1) (Fin.castAdd (e + e) i))) = s ∧
                (∑ i : Fin (e + e), d (Fin.castAdd (skewDim e + 1) (Fin.natAdd e i))) = t ∧
                (∑ i : Fin (skewDim e + 1), d (Fin.natAdd (e + (e + e)) i)) = u}) := by
            rw [← hKernelProduct]
        _ = Module.finrank ℂ (MvPolynomial.restrictSupport ℂ
              {d : Fin (e + (e + e) + (skewDim e + 1)) →₀ ℕ |
                (∑ i : Fin e, d (Fin.castAdd (skewDim e + 1) (Fin.castAdd (e + e) i))) = s ∧
                (∑ i : Fin (e + e), d (Fin.castAdd (skewDim e + 1) (Fin.natAdd e i))) = t ∧
                (∑ i : Fin (skewDim e + 1), d (Fin.natAdd (e + (e + e)) i)) = u}) :=
            hTripleRank
        _ = Module.finrank ℂ (MvPolynomial.restrictSupport ℂ
              {d : Fin (e + (e + e)) →₀ ℕ |
                (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
                (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t}) *
            (skewDim e + 1).multichoose u := hAmbient
        _ = (pairHilbert (liftedParameterBase C Γ H) s t +
              Module.finrank ℂ (sectionKernel
                (MvPolynomial.vanishingIdeal ℂ
                  (pairRepresentatives (liftedParameterBase C Γ H)))
                {d : Fin (e + (e + e)) →₀ ℕ |
                  (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
                  (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t})) *
            (skewDim e + 1).multichoose u := by
            rw [← hPairRank]
        _ = pairHilbert (liftedParameterBase C Γ H) s t * (skewDim e + 1).multichoose u +
            Module.finrank ℂ (sectionKernel
              (MvPolynomial.vanishingIdeal ℂ
                (pairRepresentatives (liftedParameterBase C Γ H)))
              {d : Fin (e + (e + e)) →₀ ℕ |
                (∑ i : Fin e, d (Fin.castAdd (e + e) i)) = s ∧
                (∑ i : Fin (e + e), d (Fin.natAdd e i)) = t}) *
              (skewDim e + 1).multichoose u := by
            rw [Nat.add_mul]
    exact Nat.add_right_cancel h2
  exact hArith
namespace PWorld
omit V a he hh hd R h j N in
def pWeight (e : ℕ) : Option (Fin (e + (e + e) + (skewDim e + 1))) → (Fin 3 →₀ ℕ) :=
  fun o => match o with
    | none => HilbertMulti.tripleDegree 1 0 1
    | some i => HilbertMulti.blockWeight (HilbertMulti.tripleBlocks e (e + e) (skewDim e + 1)) i
omit V a he hh hd R h j N in
theorem pWeightNonzero {e : ℕ}
    (o : Option (Fin (e + (e + e) + (skewDim e + 1)))) :
    ∃ j, 1 ≤ (pWeight e) o j := by
  cases o with
  | none => exact ⟨0, by simp [pWeight, HilbertMulti.tripleDegree]⟩
  | some i =>
    cases i using Fin.addCases with
    | left i =>
      cases i using Fin.addCases with
      | left l => exact ⟨0, by simp [pWeight, HilbertMulti.blockWeight,
          HilbertMulti.tripleBlocks, HilbertMulti.tripleDegree]⟩
      | right i => exact ⟨1, by simp [pWeight, HilbertMulti.blockWeight,
          HilbertMulti.tripleBlocks, HilbertMulti.tripleDegree]⟩
    | right k => exact ⟨2, by simp [pWeight, HilbertMulti.blockWeight,
        HilbertMulti.tripleBlocks, HilbertMulti.tripleDegree]⟩
omit V a he hh hd R h j N in
theorem weightBoundAux {σ : Type*} (w : σ → (Fin 3 →₀ ℕ))
    (hw : ∀ o, ∃ j, 1 ≤ w o j)
    (a : σ →₀ ℕ) (d : Fin 3 →₀ ℕ)
    (ha : Finsupp.weight w a = d) (o : σ) :
    a o ≤ d 0 + d 1 + d 2 := by
  classical
  obtain ⟨j, hj⟩ := hw o
  have h1 : a o • w o ≤ Finsupp.weight w a := by
    rw [Finsupp.weight_apply]
    show (fun i c => c • w i) o (a o) ≤ _
    have hrr : (Finsupp.single o (a o)).sum (fun i c => c • w i) =
        (fun i c => c • w i) o (a o) :=
      Finsupp.sum_single_index
        (show (fun i c => c • w i) o (0 : ℕ) = 0 from zero_smul _ _)
    rw [← hrr]
    exact Finsupp.single_le_sum _ (fun _ _ => bot_le) o
  rw [ha] at h1
  have h2 : (a o • w o) j ≤ d j := h1 j
  rw [Finsupp.smul_apply, smul_eq_mul] at h2
  have h3 : a o ≤ d j := by
    calc a o = a o * 1 := (mul_one _).symm
      _ ≤ a o * w o j := Nat.mul_le_mul_left _ hj
      _ ≤ d j := h2
  calc a o ≤ d j := h3
    _ ≤ d 0 + d 1 + d 2 := by
      fin_cases j
      · show d (0 : Fin 3) ≤ d 0 + d 1 + d 2; omega
      · show d (1 : Fin 3) ≤ d 0 + d 1 + d 2; omega
      · show d (2 : Fin 3) ≤ d 0 + d 1 + d 2; omega
omit V a he hh hd R h j N in
theorem pWeightBound {e : ℕ} (d : Fin 3 →₀ ℕ)
    (a : Option (Fin (e + (e + e) + (skewDim e + 1))) →₀ ℕ)
    (ha : Finsupp.weight (pWeight e) a = d)
    (o : Option (Fin (e + (e + e) + (skewDim e + 1)))) :
    a o ≤ d 0 + d 1 + d 2 :=
  weightBoundAux (pWeight e) (fun o => pWeightNonzero o) a d ha o
omit V a he hh hd R h j N in
theorem pExponentsFinite {e : ℕ} (d : Fin 3 →₀ ℕ) :
    Finite ↥{a : Option (Fin (e + (e + e) + (skewDim e + 1))) →₀ ℕ |
      Finsupp.weight (pWeight e) a = d} := by
  classical
  let S : Set (Option (Fin (e + (e + e) + (skewDim e + 1))) →₀ ℕ) :=
    {a | Finsupp.weight (pWeight e) a = d}
  let F : Finset (Option (Fin (e + (e + e) + (skewDim e + 1))) → ℕ) :=
    Fintype.piFinset fun _ => Finset.range (d 0 + d 1 + d 2 + 1)
  show Finite ↥S
  have hmem : ∀ a : ↥S, Finsupp.equivFunOnFinite (a : Option
      (Fin (e + (e + e) + (skewDim e + 1))) →₀ ℕ) ∈ ↑F := by
    intro a
    simp only [F, Fintype.mem_piFinset, Finset.mem_range]
    intro o
    have hle : (a : Option (Fin (e + (e + e) + (skewDim e + 1))) →₀ ℕ) o ≤
        d 0 + d 1 + d 2 :=
      pWeightBound d _ a.2 o
    have heq : Finsupp.equivFunOnFinite (a : Option
        (Fin (e + (e + e) + (skewDim e + 1))) →₀ ℕ) o =
        (a : Option (Fin (e + (e + e) + (skewDim e + 1))) →₀ ℕ) o := rfl
    omega
  apply Finite.of_injective (f := fun a : ↥S => (⟨Finsupp.equivFunOnFinite
    (a : Option (Fin (e + (e + e) + (skewDim e + 1))) →₀ ℕ), hmem a⟩ : ↥(↑F : Set _)))
  intro a b hab
  apply Subtype.ext
  exact Finsupp.equivFunOnFinite.injective (Subtype.mk.inj hab)
omit V a he hh hd R h j N in
theorem pPiece_eq {e : ℕ} (d : Fin 3 →₀ ℕ) :
    MvPolynomial.weightedHomogeneousSubmodule ℂ (pWeight e) d =
      MvPolynomial.restrictSupport ℂ {a : Option
        (Fin (e + (e + e) + (skewDim e + 1))) →₀ ℕ |
        Finsupp.weight (pWeight e) a = d} := by
  rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
  rfl
omit V a he hh hd R h j N in
instance pPieceFinite {e : ℕ} (d : Fin 3 →₀ ℕ) :
    Module.Finite ℂ (MvPolynomial.weightedHomogeneousSubmodule ℂ (pWeight e) d) := by
  classical
  rw [pPiece_eq]
  haveI : Finite ↥{a : Option (Fin (e + (e + e) + (skewDim e + 1))) →₀ ℕ |
      Finsupp.weight (pWeight e) a = d} := pExponentsFinite d
  haveI := Fintype.ofFinite ↥{a : Option
    (Fin (e + (e + e) + (skewDim e + 1))) →₀ ℕ |
    Finsupp.weight (pWeight e) a = d}
  exact Module.Finite.of_basis (MvPolynomial.basisRestrictSupport ℂ _)
end PWorld
end FiberEquations
local instance ddLocal888x5448z0 (R : Type*) {M : Type*} [CommSemiring R] {σ : Type*} (w : σ → M) [AddCommMonoid M] [DecidableEq M] : GradedAlgebra (MvPolynomial.weightedHomogeneousSubmodule R w) := MvPolynomial.weightedGradedAlgebra R w
noncomputable local instance : AddRightCancelMonoid (Fin 3 →₀ ℕ) :=
  { (inferInstance : AddMonoid (Fin 3 →₀ ℕ)) with add_right_cancel := fun _ _ _ h => add_right_cancel h }
omit he hh hd R in
theorem base_resolution : TripleRankRoute.ResolutionBase C Γ H := by
  classical
  intro d p hpair
  let I := MvPolynomial.vanishingIdeal ℂ (pairRepresentatives (liftedParameterBase C Γ H))
  have hev : ∀ g : Poly (e + (e + e)), Ideal.Quotient.mk I g = 0 →
      MvPolynomial.aeval (joinPoints d p) g = 0 := by
    intro g hg
    exact MvPolynomial.mem_vanishingIdeal_iff.mp (Ideal.Quotient.eq_zero_iff_mem.mp hg) _ hpair
  have hminor : ∀ i j : Fin e, d i * p (Fin.castAdd e j) = d j * p (Fin.castAdd e i) := by
    intro i j
    have h := IncidenceSections.closed_pair_parameter_minors (liftedParameterPairs C Γ H)
      (fun p q hpq => IncidenceSections.lifted_pairs_parallel C Γ H p q hpq) i j
    rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub] at h
    have := hev _ h
    simp only [map_sub, map_mul, MvPolynomial.aeval_X] at this
    simpa [joinPoints, sub_eq_zero] using this
  have horth : covectorOfPoint (secondPoint p) d = 0 := by
    have h := IncidenceSections.closed_pair_orthogonal_relation (liftedParameterPairs C Γ H)
      (fun p q hpq => IncidenceSections.lifted_pairs_orthogonal C Γ H p q hpq)
    simp only [← map_mul, ← map_sum] at h
    have := hev _ h
    simp only [map_sum, map_mul, MvPolynomial.aeval_X] at this
    have hsum : covectorOfPoint (secondPoint p) d =
        ∑ i : Fin e, d i * p (Fin.natAdd e i) := by
      simp [covectorOfPoint, secondPoint, LinearMap.sum_apply, smul_eq_mul, mul_comm]
    rw [hsum]
    simpa [joinPoints] using this
  refine ⟨?_, horth⟩
  obtain ⟨hd, _, _⟩ := TripleRankRoute.pairRep_cases hpair
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hd (funext hcon)
  refine ⟨p (Fin.castAdd e i) / d i, ?_⟩
  funext j
  have := hminor i j
  simp only [firstPoint, Pi.smul_apply, smul_eq_mul]
  field_simp
  linear_combination this
theorem triple_rank_identity :
    ∃ N : ℕ, ∀ s t u : ℕ, N ≤ s → N ≤ t → N ≤ u →
      ((tripleHilbert (incidenceTriples C Γ H) s t u : ℕ) : ℚ) =
        ∑ m ∈ Finset.range e, (-1 : ℚ) ^ m *
          (∑ delta ∈ Finset.range 2, ∑ k ∈ Finset.range (e + 1),
            ∑ l ∈ Finset.range (m + 1), ∑ beta ∈ Finset.range (m + 1),
              if delta + k + l + beta = m then
                ((-1 : ℚ) ^ (l + beta) * (e.choose k : ℚ)) *
                  ((pairHilbert (liftedParameterBase C Γ H) (s - k - 2 * l - beta) (t + beta) : ℕ) : ℚ)
              else 0) *
          ((Nat.choose (u - m + e.choose 2) (e.choose 2) : ℕ) : ℚ) := by
  classical
  have hdeg : (parameterBaseHilbert C Γ H).totalDegree + 1 ≤ e := by
    have h1 := parameterBaseHilbert_degree C V Γ H a he hh hd R
    have h2 := R.fiber_cases
    have h3 := hh.2
    omega
  exact TripleRankRoute.triple_rank_of_parts C Γ H hdeg (base_resolution C Γ H)
    (fun s t u => FiberEquations.pairPullback_section_product C Γ H s t u)
    (fun NP hP s t u hs ht hu => KoszulEval.koszul_eval_eq_pair_ranks C Γ H s t u NP hP hs ht hu)
theorem incidence_hilbert_identity :
    compactIncidenceHilbert C Γ H = koszulIncidenceHilbert e (parameterBaseHilbert C Γ H) := by
  apply incidence_hilbert_identity_of_eventual_rank C Γ H
  obtain ⟨NP, hP⟩ := (parameterBaseHilbert_eventually_polynomial C Γ H).choose_spec
  obtain ⟨N2, hN2⟩ := triple_rank_identity C V Γ H a he hh hd R
  refine ⟨max (NP + 2 * e) (max e N2), fun s t u hs ht hu => ?_⟩
  have hs1 : NP + 2 * e ≤ s := le_trans (Nat.le_max_left _ _) hs
  have ht1 : NP ≤ t :=
    le_trans (Nat.le_add_right NP (2 * e)) (le_trans (Nat.le_max_left _ _) ht)
  have hu1 : e ≤ u := le_trans (Nat.le_max_left _ _) (le_trans (Nat.le_max_right _ _) hu)
  have hs2 : N2 ≤ s :=
    le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) hs)
  have ht2 : N2 ≤ t :=
    le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) ht)
  have hu2 : N2 ≤ u :=
    le_trans (Nat.le_max_right _ _) (le_trans (Nat.le_max_right _ _) hu)
  have htri := hN2 s t u hs2 ht2 hu2
  have hkos := KoszulEval.koszul_eval_eq_pair_ranks C Γ H s t u NP hP hs1 ht1 hu1
  rw [htri, hkos]
theorem incidence_mixed_degree_identity :
    pointIncidenceIntegral C Γ H h j = ∑ i ∈ Finset.range (h + 1),
      (segreCoeff (e - 1 - i) (h - i) : ℚ) * mixedBaseDegree C Γ H h j i := by
  unfold pointIncidenceIntegral
  rw [incidence_hilbert_identity C V Γ H a he hh hd R]
  have hformula := koszulIncidenceHilbert_point_coefficient e h j he hh.2 R.fiber_cases
    (parameterBaseHilbert C Γ H) (parameterBaseHilbert_degree C V Γ H a he hh hd R)
  calc
    pointParameterCoefficient (koszulIncidenceHilbert e (parameterBaseHilbert C Γ H))
        (flatDim e + h) j =
        ∑ i ∈ Finset.range (h + 1), (segreCoeff (e - 1 - i) (h - i) : ℚ) *
          mixedHilbertCoefficient (parameterBaseHilbert C Γ H) (h - i) (i + j) := hformula
    _ = ∑ i ∈ Finset.range (h + 1),
        (segreCoeff (e - 1 - i) (h - i) : ℚ) * mixedBaseDegree C Γ H h j i := by
      apply Finset.sum_congr rfl
      intro i hi
      have hih : i ≤ h := by have := Finset.mem_range.mp hi; omega
      simp [mixedBaseDegree, hih]
theorem mixed_degree_nonnegative :
    (∀ i ≤ h, 0 ≤ mixedBaseDegree C Γ H h j i) ∧
      mixedBaseDegree C Γ H h j h = (parameterClosure C Γ H).degree := by
  let T := liftedParameterBase C Γ H
  let P := parameterBaseHilbert C Γ H
  have hdegree : P.totalDegree ≤ h + j := parameterBaseHilbert_degree C V Γ H a he hh hd R
  have hevent : ∃ M : ℕ, ∀ s t : ℕ, M ≤ s → M ≤ t →
      MvPolynomial.eval (Fin.cons (s : ℚ) (fun _ : Fin 1 => (t : ℚ))) P =
        (pairHilbert T s t : ℚ) :=
    (parameterBaseHilbert_eventually_polynomial C Γ H).choose_spec
  constructor
  · intro i hi
    rw [mixedBaseDegree, if_pos hi]
    exact Request.pairHilbert_mixed_top_nonnegative T P hdegree hevent (h - i) (i + j) (by omega)
  · have hclosed : closedPairs T = T := closedPairs_idempotent (liftedParameterPairs C Γ H)
    have hT : (pairClosure T).IsIrreducible := by
      change (pairClosure (closedPairs (liftedParameterPairs C Γ H))).IsIrreducible
      rw [pairClosure_closedPairs]
      exact (compactIncidence_geometry C V Γ H a he hh hd R).1
    have hproj : ∀ d p, (d, p) ∈ T → p ∈ (parameterClosure C Γ H).points := by
      intro d p hdp
      have hp : p ∈ {p | ∃ d : ProjectivePoint e, (d, p) ∈ liftedParameterBase C Γ H} := ⟨d, hdp⟩
      rwa [parameter_base_projection C V Γ H a R] at hp
    obtain ⟨g, D, hhom, hg, hgen⟩ := parameter_base_birational_open C V Γ H a R
    have htop := Request.pairHilbert_birational_top_coefficient T hclosed hT
      (parameterClosure C Γ H) (parameterClosure_irreducible C V Γ H a R)
      (parameterClosure_dimension C V Γ H a he hh hd R) hproj P hdegree hevent g D hhom hg hgen
    rw [mixedBaseDegree, if_pos (Nat.le_refl h), Nat.sub_self]
    exact htop
theorem fibreIdeal_isRadical_very_general : ∃ g : ℕ → Poly (skewDim e), (∀ i, g i ∉ V.ideal) ∧
    ∀ z ∈ workingPoints V H, (∀ i, MvPolynomial.aeval z (g i) ≠ 0) →
      (PointIntegral.tripleFibreIdeal (incidenceTriples C Γ H) z).IsRadical := by
  have hTW : ∀ w ∈ incidenceTriples C Γ H, w.2 ∈ (projectiveClosure V).points := by
    intro w hw
    have hmem : segrePoint (segrePoint w.1.1 w.1.2) w.2 ∈ (compactIncidence C Γ H).points :=
      ProjectiveVariety.subset_closure _ ⟨w.1.1, w.1.2, w.2, hw, rfl⟩
    have himage := (compactIncidence_geometry C V Γ H a he hh hd R).2.2.2.2
    rw [← himage]
    exact ⟨w.1.1, w.1.2, hmem⟩
  have hV : V.ideal ≠ ⊤ := by
    intro htop
    apply R.nonzero_section
    rw [htop]
    trivial
  obtain ⟨g, hg, hrad⟩ := PointIntegral.tripleFibreIdeal_isRadical_very_general
    (incidenceTriples C Γ H) V hV hTW
  exact ⟨g, hg, fun z _ hz => hrad z hz⟩
theorem fibre_hilbert_eq_pointParameterFiber (z : Point (skewDim e))
    (hz : z ∈ workingPoints V H)
    (hrad : (PointIntegral.tripleFibreIdeal (incidenceTriples C Γ H) z).IsRadical)
    (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) :
    PointIntegral.idealPairHilbert (PointIntegral.tripleFibreIdeal (incidenceTriples C Γ H) z)
      s t = (pointParameterFiber C Γ H z).hilbert (s + t) :=
  PointIntegral.fibre_hilbert_eq_closure C V Γ H a R z hrad s t hs ht
theorem generic_fibre_hilbert_very_general : ∃ g : ℕ → Poly (skewDim e), (∀ i, g i ∉ V.ideal) ∧
    ∀ z ∈ workingPoints V H, (∀ i, MvPolynomial.aeval z (g i) ≠ 0) →
      ∃ M : ℕ, ∀ s t : ℕ, M ≤ s → M ≤ t →
        (PointIntegral.idealPairHilbert
          (PointIntegral.tripleFibreIdeal (incidenceTriples C Γ H) z) s t : ℚ) =
            (pointParameterFiber C Γ H z).hilbertPolynomial.eval ((s : ℚ) + t) := by
  obtain ⟨g1, hg1, hrad⟩ := fibreIdeal_isRadical_very_general C V Γ H a he hh hd R
  refine ⟨g1, hg1, ?_⟩
  intro z hz hgz
  obtain ⟨N0, hN0⟩ := (pointParameterFiber C Γ H z).hilbert_eventually
  refine ⟨N0 + 1, ?_⟩
  intro s t hs ht
  rw [fibre_hilbert_eq_pointParameterFiber C V Γ H a he hh hd R z hz (hrad z hz hgz) s t
    (by omega) (by omega)]
  rw [hN0 (s + t) (by omega)]
  push_cast
  rfl
theorem point_integral (d : ℚ) (hdg : HasGenericPointFiberDegree C V Γ H d) :
    pointIncidenceIntegral C Γ H h j = d * V.degree := by
  classical
  let T := incidenceTriples C Γ H
  let W := projectiveClosure V
  have hVirr : V.IsIrreducible := R.variety_irreducible
  have hW : W.IsIrreducible := projectiveClosure_isIrreducible V hVirr
  have hTW : ∀ w ∈ T, w.2 ∈ W.points := by
    intro w hw
    have hmem : segrePoint (segrePoint w.1.1 w.1.2) w.2 ∈ (compactIncidence C Γ H).points :=
      ProjectiveVariety.subset_closure _ ⟨w.1.1, w.1.2, w.2, hw, rfl⟩
    have himage := (compactIncidence_geometry C V Γ H a he hh hd R).2.2.2.2
    change w.2 ∈ (projectiveClosure V).points
    rw [← himage]
    exact ⟨w.1.1, w.1.2, hmem⟩
  choose r hrg hrC using fun s t => PointIntegral.tripleHilbert_generic_rank T W hW hTW s t
  choose g Dg hgh hgW hgfib using hrg
  obtain ⟨g0, hg0, hfib⟩ := generic_fibre_hilbert_very_general C V Γ H a he hh hd R
  obtain ⟨g1, hg1, hdeg⟩ := hdg
  let fam : ℕ → Poly (skewDim e) := fun i =>
    if i = 0 then H else if i = 1 then g1 else if (i - 2) % 2 = 0 then g0 ((i - 2) / 2) else
      MvPolynomial.aeval (Fin.cons (1 : Poly (skewDim e)) MvPolynomial.X)
        (g (Nat.unpair ((i - 2) / 2)).1 (Nat.unpair ((i - 2) / 2)).2)
  have hfam : ∀ i, fam i ∉ V.ideal := by
    intro i
    by_cases h0 : i = 0
    · simpa [fam, h0] using R.nonzero_section
    by_cases h1 : i = 1
    · simpa [fam, h1] using hg1
    by_cases h2 : (i - 2) % 2 = 0
    · simpa [fam, h0, h1, h2] using hg0 ((i - 2) / 2)
    simp only [fam, if_neg h0, if_neg h1, if_neg h2]
    rw [← projectiveClosure_homogeneous_mem V _ (hgh _ _)]
    exact hgW _ _
  obtain ⟨z, hzV, hz⟩ := PointIntegral.exists_point_avoiding V hVirr fam hfam
  have hzw : z ∈ workingPoints V H := ⟨hzV, by simpa [fam] using hz 0⟩
  have hz0 : ∀ k, MvPolynomial.aeval z (g0 k) ≠ 0 := by
    intro k
    have hk := hz (2 * k + 2)
    have hne0 : 2 * k + 2 ≠ 0 := by omega
    have hne1 : 2 * k + 2 ≠ 1 := by omega
    have hev : (2 * k + 2 - 2) % 2 = 0 := by omega
    have hdiv : (2 * k + 2 - 2) / 2 = k := by omega
    simpa only [fam, if_neg hne0, if_neg hne1, if_pos hev, hdiv] using hk
  set Y := pointParameterFiber C Γ H z with hYdef
  set Q := Y.hilbertPolynomial with hQdef
  obtain ⟨MQ, hQ⟩ := hfib z hzw hz0
  have hd' : Y.degree = d := hdeg z hzw (by simpa [fam] using hz 1)
  have hzW : affineEmbedding z ∈ W.points :=
    ProjectiveVariety.subset_closure _ ⟨z, hzV, rfl⟩
  have hrQ : ∀ s t : ℕ, MQ ≤ s → MQ ≤ t → (r s t : ℚ) = Q.eval ((s : ℚ) + t) := by
    intro s t hs ht
    have hgz : MvPolynomial.eval (Fin.cons 1 z) (g s t) ≠ 0 := by
      have hzi := hz (2 * Nat.pair s t + 3)
      have hne0 : 2 * Nat.pair s t + 3 ≠ 0 := by omega
      have hne1 : 2 * Nat.pair s t + 3 ≠ 1 := by omega
      have hne2 : ¬ (2 * Nat.pair s t + 3 - 2) % 2 = 0 := by omega
      have hdiv : (2 * Nat.pair s t + 3 - 2) / 2 = Nat.pair s t := by omega
      simp only [fam, if_neg hne0, if_neg hne1, if_neg hne2, hdiv, Nat.unpair_pair] at hzi
      rw [GenericFiber.eval_aeval] at hzi
      have hfun : (fun i => MvPolynomial.aeval z
          ((Fin.cons (1 : Poly (skewDim e)) MvPolynomial.X : Fin (skewDim e + 1) → _) i)) =
          (Fin.cons 1 z : Fin (skewDim e + 1) → ℂ) := by
        funext i
        cases i using Fin.cases <;> simp
      rw [hfun] at hzi
      exact hzi
    rw [← hgfib s t z hzW hgz]
    exact hQ s t hs ht
  have hVne : V.points.Nonempty := ⟨z, hzV⟩
  have hk : W.dimension = flatDim e + h := (projectiveClosure_dimension V hVne).trans hd
  obtain ⟨NW, hNW⟩ := W.hilbert_eventually
  obtain ⟨NP, hNP⟩ := (compactIncidenceHilbert_eventually_polynomial C Γ H).choose_spec
  have hextj := fun j' : ℕ => PointIntegral.coefficient_extraction (compactIncidenceHilbert C Γ H)
    (fun s t u => (tripleHilbert T s t u : ℚ)) W.hilbertPolynomial Q (fun s t => (r s t : ℚ))
    (flatDim e + h) j' (max NP MQ) (by have := hh.1; omega)
    (fun s t u hs ht hu => hNP s t u (le_of_max_le_left hs) (le_of_max_le_left ht)
      (le_of_max_le_left hu))
    (by
      intro s t _ _
      obtain ⟨C0, M0, hM0⟩ := hrC s t
      refine ⟨C0, max M0 (NW + 1), ?_⟩
      intro u hu
      have h1 := hM0 u (le_of_max_le_left hu)
      rw [hNW u (by have := le_of_max_le_right hu; omega), hk] at h1
      exact h1)
    (fun s t hs ht => hrQ s t (le_of_max_le_right hs) (le_of_max_le_right ht))
  have hWdeg : ((flatDim e + h).factorial : ℚ) * W.hilbertPolynomial.coeff (flatDim e + h) =
      V.degree := by
    rw [← projectiveClosure_degree V]
    change _ = OAI.PiExponentJets.W22.actualMultiplicity W.ideal W.isHomogeneous W.dimension
    rw [hk]
    unfold OAI.PiExponentJets.W22.actualMultiplicity
    ring
  have hVtop : V.ideal ≠ ⊤ := by
    intro htop
    apply R.nonzero_section
    rw [htop]
    trivial
  have hVpos : (0 : ℚ) < V.degree := lt_of_lt_of_le one_pos (AffineVariety.one_le_degree V hVtop)
  have hupper : ∀ j' : ℕ, j < j' → Q.coeff j' = 0 := by
    intro j' hj'
    have hHdeg := parameterBaseHilbert_degree C V Γ H a he hh hd R
    have hkos := IncidenceBinomial.koszul_coefficient_of_degree e h j' he hh.2
      (parameterBaseHilbert C Γ H) (le_trans hHdeg (by omega))
    have hzero : ∑ i ∈ Finset.range (h + 1), (segreCoeff (e - 1 - i) (h - i) : ℚ) *
        mixedHilbertCoefficient (parameterBaseHilbert C Γ H) (h - i) (i + j') = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hih : i ≤ h := by have := Finset.mem_range.mp hi; omega
      have hc : (parameterBaseHilbert C Γ H).coeff
          (Finsupp.single (0 : Fin 2) (h - i) + Finsupp.single (1 : Fin 2) (i + j')) = 0 := by
        apply MvPolynomial.coeff_eq_zero_of_totalDegree_lt
        have hsum : (Finsupp.single (0 : Fin 2) (h - i) +
            Finsupp.single (1 : Fin 2) (i + j')).degree = h + j' := by
          rw [map_add, Finsupp.degree_single, Finsupp.degree_single]
          omega
        show _ < Finsupp.degree _
        rw [hsum]
        omega
      rw [mixedHilbertCoefficient, hc, mul_zero, mul_zero]
    rw [← hkos, ← incidence_hilbert_identity C V Γ H a he hh hd R] at hzero
    unfold pointParameterCoefficient at hzero
    have hP := hextj j'
    rw [hWdeg] at hP
    have hprod : ((j'.factorial : ℚ) * Q.coeff j') * V.degree = 0 := by
      rw [← hP]
      exact hzero
    rcases mul_eq_zero.mp hprod with h0 | h0
    · rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd h1 (by positivity)
      · exact h1
    · exact absurd h0 hVpos.ne'
  have hI : pointIncidenceIntegral C Γ H h j = ((j.factorial : ℚ) * Q.coeff j) * V.degree := by
    unfold pointIncidenceIntegral pointParameterCoefficient
    rw [hextj j, hWdeg]
  have hΛ : (1 : ℚ) ≤ (parameterClosure C Γ H).degree := by
    rw [← ProjectiveVariety.degree_cone]
    apply AffineVariety.one_le_degree
    change (parameterClosure C Γ H).ideal ≠ ⊤
    intro htop
    obtain ⟨v, hv⟩ := R.dominant z hzw
    have hw : joinPoints z v ∈ rulingPoints Γ H := ⟨hv, by
      rw [RulingMaps.firstPoint_joinPoints]; exact hzw.2⟩
    have hv0 : v ≠ 0 := by
      intro hv0
      have h1 := R.normalized _ hv
      rw [RulingMaps.secondPoint_joinPoints, hv0] at h1
      simp at h1
    have hp : graphParameter C z v hv0 ∈ (parameterClosure C Γ H).points :=
      ProjectiveVariety.subset_closure _ ⟨z, v, hw, hv0, rfl⟩
    have hzl := hp _ (graphParameter C z v hv0).rep_nonzero (Projectivization.mk_rep _)
    rw [htop] at hzl
    have h1 := (MvPolynomial.mem_zeroLocus_iff.mp hzl) 1 Submodule.mem_top
    simp at h1
  have hIpos : (0 : ℚ) < pointIncidenceIntegral C Γ H h j := by
    have hmix := incidence_mixed_degree_identity C V Γ H a he hh hd R
    have hnon := mixed_degree_nonnegative C V Γ H a he hh hd R
    have hterm : ∀ i ∈ Finset.range (h + 1),
        (0 : ℚ) ≤ (segreCoeff (e - 1 - i) (h - i) : ℚ) * mixedBaseDegree C Γ H h j i := by
      intro i hi
      have hi_le : i ≤ h := by have := Finset.mem_range.mp hi; omega
      have hle : (h - i) + 1 ≤ (e - 1 - i) := by have := hh.2; omega
      exact mul_nonneg (by exact_mod_cast segreCoeff_nonnegative (e - 1 - i) (h - i) hle)
        (hnon.1 i hi_le)
    have hsingle := Finset.single_le_sum hterm (Finset.mem_range.mpr (by omega : h < h + 1))
    have htopc : (segreCoeff (e - 1 - h) (h - h) : ℚ) = 1 := by
      rw [Nat.sub_self, segreCoeff_zero]
      norm_num
    rw [htopc, one_mul, hnon.2] at hsingle
    rw [hmix]
    linarith
  have hlower : Q.coeff j ≠ 0 := by
    intro h0
    rw [hI, h0, mul_zero, zero_mul] at hIpos
    exact lt_irrefl _ hIpos
  have hnat : Q.natDegree = j :=
    le_antisymm (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hupper)
      (Polynomial.le_natDegree_of_ne_zero hlower)
  have hYdeg : Y.degree = (j.factorial : ℚ) * Q.coeff j := by
    change OAI.PiExponentJets.W22.actualMultiplicity Y.ideal Y.isHomogeneous Y.dimension = _
    have hdim : Y.dimension = j := hnat
    rw [hdim]
    unfold OAI.PiExponentJets.W22.actualMultiplicity
    ring
  rw [hI, ← hYdeg, hd']
theorem parameter_degree_le : (parameterClosure C Γ H).degree ≤ (N : ℚ) * V.degree := by
  obtain ⟨d, _hdpos, hdle, _hj1, hfib⟩ :=
    generic_point_fiber_degree C V Γ H a he hh hd R
  have hpoint := point_integral C V Γ H a he hh hd R d hfib
  have hmix := incidence_mixed_degree_identity C V Γ H a he hh hd R
  have hnon := mixed_degree_nonnegative C V Γ H a he hh hd R
  have hVne : V.ideal ≠ ⊤ := by
    intro htop
    apply R.nonzero_section
    rw [htop]
    trivial
  have hVnn : (0 : ℚ) ≤ V.degree :=
    le_trans (by norm_num) (AffineVariety.one_le_degree V hVne)
  have hcoeff : ∀ i ∈ Finset.range (h + 1),
      (0 : ℚ) ≤ (segreCoeff (e - 1 - i) (h - i) : ℚ) := by
    intro i hi
    have hi_le : i ≤ h := by
      have hmem := Finset.mem_range.mp hi
      omega
    have hle : (h - i) + 1 ≤ (e - 1 - i) := by
      obtain ⟨_, hh2⟩ := hh
      omega
    have hnn := segreCoeff_nonnegative (e - 1 - i) (h - i) hle
    exact_mod_cast hnn
  have hterm : ∀ i ∈ Finset.range (h + 1),
      (0 : ℚ) ≤ (segreCoeff (e - 1 - i) (h - i) : ℚ) *
        mixedBaseDegree C Γ H h j i := by
    intro i hi
    have hi_le : i ≤ h := by
      have hmem := Finset.mem_range.mp hi
      omega
    exact mul_nonneg (hcoeff i hi) (hnon.1 i hi_le)
  have hmem : h ∈ Finset.range (h + 1) := Finset.mem_range.mpr (by omega)
  have hsingle : (segreCoeff (e - 1 - h) (h - h) : ℚ) *
      mixedBaseDegree C Γ H h j h ≤
      ∑ i ∈ Finset.range (h + 1),
        (segreCoeff (e - 1 - i) (h - i) : ℚ) * mixedBaseDegree C Γ H h j i :=
    Finset.single_le_sum hterm hmem
  have htopc : (segreCoeff (e - 1 - h) (h - h) : ℚ) = 1 := by
    have h1 : h - h = 0 := by omega
    rw [h1]
    have h2 := segreCoeff_zero (e - 1 - h)
    rw [h2]
    norm_num
  have hdeg : (parameterClosure C Γ H).degree ≤
      ∑ i ∈ Finset.range (h + 1),
        (segreCoeff (e - 1 - i) (h - i) : ℚ) * mixedBaseDegree C Γ H h j i := by
    calc (parameterClosure C Γ H).degree = mixedBaseDegree C Γ H h j h := hnon.2.symm
      _ = (segreCoeff (e - 1 - h) (h - h) : ℚ) * mixedBaseDegree C Γ H h j h := by
        rw [htopc, one_mul]
      _ ≤ ∑ i ∈ Finset.range (h + 1),
          (segreCoeff (e - 1 - i) (h - i) : ℚ) * mixedBaseDegree C Γ H h j i := hsingle
  calc (parameterClosure C Γ H).degree
      ≤ ∑ i ∈ Finset.range (h + 1),
        (segreCoeff (e - 1 - i) (h - i) : ℚ) * mixedBaseDegree C Γ H h j i := hdeg
    _ = pointIncidenceIntegral C Γ H h j := hmix.symm
    _ = d * V.degree := hpoint
    _ ≤ (N : ℚ) * V.degree := mul_le_mul_of_nonneg_right hdle hVnn
theorem line_fiber_dimension (hj : j = 1) : h = e - 2 ∧ (parameterClosure C Γ H).dimension = e - 1 := by
  have hc : flatDim e + h + 1 = skewDim e := by
    rw [← hd]
    exact R.codimension_one hj
  have hchoose : skewDim e = flatDim e + (e - 1) := by
    simp only [skewDim, flatDim]
    rw [show e = (e - 1) + 1 by omega, Nat.choose_succ_succ']
    simp [Nat.choose_one_right, Nat.add_comm]
  have hh' : h + 1 = e - 1 := by
    rw [hchoose] at hc
    omega
  constructor
  · omega
  · calc
      (parameterClosure C Γ H).dimension = h + j :=
        parameterClosure_dimension C V Γ H a he hh hd R
      _ = e - 1 := by rw [hj]; omega
theorem tangent_skew_pencil_constraint (hj : j = 1) :
    ∃ (g : Poly (e + e)) (D : ℕ), g.IsHomogeneous D ∧ g ∉ (parameterClosure C Γ H).ideal ∧
      ∀ p ∈ (parameterClosure C Γ H).points, MvPolynomial.aeval p.rep g ≠ 0 →
        p ∈ affineParameters e ∧ ∀ z0 ∈ evaluationFlat C p,
          Module.finrank ℂ (parameterTangent C (parameterClosure C Γ H) p z0) = e - 1 ∧
          ∀ B : BilinForm ℂ (TangentQuotient p), B.IsAlt →
            ¬ Function.Bijective (skewPencil (parameterTangent C (parameterClosure C Γ H) p z0) B) := by
  let F := rulingGraphPolynomials C
  let W := TrackD.rationalImage Γ F 1
  let Y := parameterClosure C Γ H
  have hnorm : ∀ w ∈ Γ.points, MvPolynomial.aeval w (F (Fin.castAdd e a)) = 1 := by
    intro w hwm
    simpa only [F, rulingGraphPolynomials, Fin.addCases_left, MvPolynomial.aeval_X, secondPoint] using
      R.normalized w hwm
  obtain ⟨_, hdimW, _⟩ := normalized_polynomial_image_geometry Γ R.incidence_irreducible
    (rulingOpenPolynomial H) (rulingOpenPolynomial_not_mem C V Γ H a R) F
    (Fin.castAdd e a) hnorm
  have hWdim : W.dimension = e - 1 := by
    dsimp only [F] at hdimW
    rw [ruling_polynomial_projective_image C V Γ H a R] at hdimW
    exact hdimW.trans (line_fiber_dimension C V Γ H a he hh hd R hj).2
  obtain ⟨gS, hgS, hgood⟩ := ruling_good_source_open C V Γ H a R hj hWdim
  let g := rulingOpenPolynomial H * gS
  have hg : g ∉ Γ.ideal := by
    intro hmem
    rcases R.incidence_irreducible.mem_or_mem hmem with hH | hS
    · exact rulingOpenPolynomial_not_mem C V Γ H a R hH
    · exact hgS hS
  have hFnz : ∀ w ∈ Γ.points, (fun i => MvPolynomial.aeval w (F i)) ≠ 0 :=
    rulingGraphPolynomials_nonzero C V Γ H a R
  have hclosure : ProjectiveVariety.closure (polynomialProjectiveImage Γ g F) = Y := by
    have h := polynomial_projective_image_closure_independent Γ R.incidence_irreducible g
      (rulingOpenPolynomial H) hg (rulingOpenPolynomial_not_mem C V Γ H a R) F hFnz
    dsimp only [F] at h
    rw [ruling_polynomial_projective_image C V Γ H a R] at h
    exact h
  obtain ⟨G, D, hhom, hG, hinside⟩ := Request.polynomial_projective_image_contains_open
    Γ R.incidence_irreducible g hg F (fun w hw _ => hFnz w hw)
  rw [hclosure] at hG hinside
  refine ⟨G, D, hhom, hG, ?_⟩
  intro p hpY hpG
  obtain ⟨w, hwΓ, hwg, hFw, hpw⟩ := hinside p hpY hpG
  let z := firstPoint w
  let v := secondPoint w
  have hwjoin : joinPoints z v = w := joinPoints_eta w
  have hva : v a = 1 := R.normalized w hwΓ
  have hv : v ≠ 0 := by
    intro hzero
    rw [hzero] at hva
    exact zero_ne_one hva
  have hpgraph : graphParameter C z v hv = p := by
    have hmk : Projectivization.mk ℂ (fun i => MvPolynomial.aeval w (F i)) hFw =
        graphParameter C z v hv := by
      apply (Projectivization.mk_eq_mk_iff' ℂ
        (fun i => MvPolynomial.aeval w (F i)) (graphVector C z v)
        hFw (graphVector_ne_zero C z v hv)).mpr
      refine ⟨1, ?_⟩
      simpa only [one_smul] using (eval_rulingGraphPolynomials C w).symm
    exact hmk.symm.trans hpw
  have hparts : MvPolynomial.aeval w (rulingOpenPolynomial H) ≠ 0 ∧
      MvPolynomial.aeval w gS ≠ 0 := by simpa only [g, map_mul, mul_ne_zero_iff] using hwg
  have hw0 : joinPoints z v ∈ rulingPoints Γ H := by
    rw [hwjoin]
    exact (hgood w hwΓ hparts.2).1
  have hpaff : p ∈ affineParameters e := hpgraph ▸ graphParameter_mem_affine C z v hv
  refine ⟨hpaff, ?_⟩
  intro z0 hz0
  let vp := firstPoint p.rep
  let K := LinearMap.ker (alternatingEvaluation vp)
  obtain ⟨ψ, φ, hφ, hdesc⟩ := alternating_kernel_quotient_coordinates vp hpaff.2
  let δ : Point (flatDim e) →ₗ[ℂ] Point (skewDim e) :=
    C.decode.symm.toLinearMap.comp (K.subtype.comp ψ.toLinearMap)
  let L : Point (flatDim e) →ₗ[ℂ] Point (skewDim e + e) :=
    { toFun := fun t => joinPoints (δ t) 0
      map_add' := by
        intro t s
        simpa only [map_add, zero_add] using joinPoints_add (δ t) (δ s) (0 : Point e) 0
      map_smul' := by
        intro c t
        simpa only [map_smul, smul_zero, RingHom.id_apply] using joinPoints_smul c (δ t) (0 : Point e) }
  let b := joinPoints z0 v
  let f := affineLinearPullback b L g
  have hsource (t : Point (flatDim e)) : b + L t = joinPoints (z0 + δ t) v := by
    change joinPoints z0 v + joinPoints (δ t) 0 = _
    rw [← joinPoints_add, add_zero]
  have hδ (t : Point (flatDim e)) : C.decode (δ t) = (ψ t).val := by
    exact C.decode.apply_symm_apply (ψ t).val
  have hδker (t : Point (flatDim e)) : (C.decode (δ t)).val vp = 0 := by
    rw [hδ]
    change alternatingEvaluation vp (ψ t).val = 0
    exact (ψ t).property
  have hzflat : z ∈ evaluationFlat C p := by
    rw [← hpgraph]
    exact (evaluationFlat_graphParameter_iff C z z v hv).mpr rfl
  have hstarK : C.decode (z - z0) ∈ K := by
    change (C.decode (z - z0)).val vp = 0
    rw [map_sub, Submodule.coe_sub, LinearMap.sub_apply]
    change (C.decode z).val (firstPoint p.rep) - (C.decode z0).val (firstPoint p.rep) = 0
    rw [hzflat, hz0, sub_self]
  let tstar := ψ.symm ⟨C.decode (z - z0), hstarK⟩
  have hδstar : δ tstar = z - z0 := by
    change C.decode.symm ((ψ tstar).val) = z - z0
    rw [ψ.apply_symm_apply, C.decode.symm_apply_apply]
  have hstarSource : b + L tstar = w := by
    rw [hsource, hδstar, add_sub_cancel, hwjoin]
  have hfstar : MvPolynomial.aeval tstar f ≠ 0 := by
    rw [eval_affineLinearPullback, hstarSource]
    exact hwg
  let Θ := parameterTangent C Y p z0
  have hlocal (t : Point (flatDim e)) (hft : MvPolynomial.aeval t f ≠ 0) :
      Module.finrank ℂ Θ = e - 1 ∧ ¬ Function.Bijective (skewPencil Θ (φ t).val) := by
    let zt := z0 + δ t
    have hgt : MvPolynomial.aeval (joinPoints zt v) g ≠ 0 := by
      rw [eval_affineLinearPullback, hsource] at hft
      exact hft
    have hgtparts : MvPolynomial.aeval (joinPoints zt v) (rulingOpenPolynomial H) ≠ 0 ∧
        MvPolynomial.aeval (joinPoints zt v) gS ≠ 0 := by
      simpa only [g, map_mul, mul_ne_zero_iff] using hgt
    have hztfirst : firstPoint (joinPoints zt v) = zt := by
      funext i
      exact Fin.addCases_left (m := skewDim e) (n := e) (motive := fun _ => ℂ)
        (left := zt) (right := v) i
    have hztsecond : secondPoint (joinPoints zt v) = v := by
      funext i
      exact Fin.addCases_right (m := skewDim e) (n := e) (motive := fun _ => ℂ)
        (left := zt) (right := v) i
    have hztH : MvPolynomial.aeval zt H ≠ 0 := by
      rw [eval_rulingOpenPolynomial, hztfirst] at hgtparts
      exact hgtparts.1
    have hztflat : zt ∈ evaluationFlat C p := by
      change (C.decode (z0 + δ t)).val vp = covectorOfPoint (secondPoint p.rep)
      rw [map_add, Submodule.coe_add, LinearMap.add_apply, hδker, add_zero]
      exact hz0
    have hwT : joinPoints zt v ∈ rulingPoints Γ H :=
      ruling_normalized_flat_fiber C V Γ H a R z v hw0 hv zt (hpgraph.symm ▸ hztflat) hztH
    have hparam : graphParameter C zt v hv = p := by
      have heval := (evaluationFlat_graphParameter_iff C z zt v hv).mp (hpgraph.symm ▸ hztflat)
      have hvec : graphVector C zt v = graphVector C z v := by
        unfold graphVector
        rw [heval]
      have hmk : graphParameter C zt v hv = graphParameter C z v hv :=
        (Projectivization.mk_eq_mk_iff' ℂ (graphVector C zt v) (graphVector C z v)
          (graphVector_ne_zero C zt v hv) (graphVector_ne_zero C z v hv)).mpr
          ⟨1, by simpa only [one_smul] using hvec.symm⟩
      exact hmk.trans hpgraph
    have hgoodT := hgood (joinPoints zt v) hwT.1 hgtparts.2
    have hdiffT := hgoodT.2.1
    have htrankT := hgoodT.2.2.1
    have hvrankT := hgoodT.2.2.2
    rw [hztfirst, hztsecond] at hdiffT htrankT
    rw [hztfirst] at hvrankT
    have hBT : ∀ x w : Point e, (C.decode (zt - z0)).val x w =
        (φ t).val ((Submodule.span ℂ {firstPoint p.rep}).mkQ x)
          ((Submodule.span ℂ {firstPoint p.rep}).mkQ w) := by
      intro x w
      have hzdiff : zt - z0 = δ t := by dsimp only [zt]; abel
      rw [hzdiff, hδ]
      exact hdesc t x w
    exact ruling_good_source_pencil_singular C V Γ H a he R zt v hwT hv p hparam
      hdiffT htrankT hvrankT z0 hz0 (φ t).val hBT
  refine ⟨(hlocal tstar hfstar).1, ?_⟩
  exact skewPencil_singular_of_polynomial_open Θ φ hφ f tstar hfstar
    (fun t ht => (hlocal t ht).2)
theorem exceptional_parameter_linear (hj : j = 1) :
    ∃ L : Submodule ℂ (Point (e + e)), IsMaximalIsotropic L ∧
      parameterClosure C Γ H = linearProjectivePlane L := by
  obtain ⟨_hh, hdim⟩ := line_fiber_dimension C V Γ H a he hh hd R hj
  obtain ⟨g, D, hhom, hg, hconstraint⟩ :=
    tangent_skew_pencil_constraint C V Γ H a he hh hd R hj
  apply null_tangent_parameter_linear C he (parameterClosure C Γ H)
    (parameterClosure_irreducible C V Γ H a R) hdim
    (parameterClosure_subset_quadric C Γ H)
  refine ⟨g, D, hhom, hg, ?_⟩
  intro p hp hgp
  obtain ⟨hpaff, hpoint⟩ := hconstraint p hp hgp
  refine ⟨hpaff, ?_⟩
  intro z0 hz0
  obtain ⟨hrank, hsingular⟩ := hpoint z0 hz0
  refine ⟨hrank, ?_⟩
  have hquot : Module.finrank ℂ (TangentQuotient p) = e - 1 := by
    change Module.finrank ℂ (Point e ⧸ Submodule.span ℂ {firstPoint p.rep}) = e - 1
    rw [Submodule.finrank_quotient, finrank_span_singleton hpaff.2]
    simp [Point, Module.finrank_fin_fun]
  apply singular_skew_pencil_isotropic _ _ hsingular
  exact hrank.trans hquot.symm
theorem degree_comparison :
    (parameterClosure C Γ H).dimension = h + j ∧
    (parameterClosure C Γ H).degree ≤ (N : ℚ) * V.degree ∧
    (j = 1 → h = e - 2 ∧ ∃ L : Submodule ℂ (Point (e + e)),
      IsMaximalIsotropic L ∧ parameterClosure C Γ H = linearProjectivePlane L) := by
  refine ⟨parameterClosure_dimension C V Γ H a he hh hd R, ?_⟩
  refine ⟨parameter_degree_le C V Γ H a he hh hd R, ?_⟩
  intro hj
  obtain ⟨hh', _⟩ := line_fiber_dimension C V Γ H a he hh hd R hj
  obtain ⟨L, hL, hplane⟩ := exceptional_parameter_linear C V Γ H a he hh hd R hj
  exact ⟨hh', L, hL, hplane⟩
end Ruling
end
end DistinctDistances.TrackB
end
