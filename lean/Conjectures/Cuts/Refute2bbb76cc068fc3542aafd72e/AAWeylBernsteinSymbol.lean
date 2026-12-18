import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.AAFiltrationGradedSymbol
import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.AAFiltrationSymbolNoetherian
import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.AAWeylLeadingSymbol
import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.AAWeylAssociatedGraded
import Conjectures.Cuts.Refute2bbb76cc068fc3542aafd72e.AAWeylSymbol
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

-- Derived from itpplasma/algebraic-analysis, Apache-2.0, revision 22b3946.

namespace AlgebraicAnalysis.Weyl.BernsteinSymbol

open AlgebraicAnalysis AlgebraicAnalysis.Weyl AlgebraicAnalysis.Weyl.Filtration
open AlgebraicAnalysis.Weyl.AssociatedGraded AlgebraicAnalysis.Weyl.LeadingSymbol
open AlgebraicAnalysis.Weyl.PBW

variable (k : Type*) [Field k] (n : ℕ)

noncomputable abbrev filtration : RingFiltration k (WeylAlg k n) where
  F N := bernsteinPiece k n N
  mono := fun _ _ h => presentedWeightPiece_mono k (@bernsteinWeight n) h
  one_mem := by
    change (1 : WeylAlg k n) ∈ bernsteinPiece k n 0
    rw [bernsteinPiece, mem_presentedWeightPiece]
    intro m hm
    rw [presentedNormalFormLinearEquiv_one] at hm
    have hm0 : m = 0 := by
      symm
      simpa [MvPolynomial.coeff_one] using hm
    subst m
    simp [monomialWeight]
  mul_le := fun i j => Submodule.mul_le.mpr fun _ hx _ hy =>
    mul_mem_bernsteinPiece k hx hy
  exhaustive := by
    apply eq_top_iff.mpr
    intro a _
    obtain ⟨N, hN⟩ := exists_mem_bernsteinPiece k a
    exact Submodule.mem_iSup_of_mem N hN

abbrev grading : ℕ → Submodule k (SymbolRing k n) :=
  fun N => MvPolynomial.weightedHomogeneousSubmodule k (@bernsteinWeight n) N

theorem principal_eq_zero_iff (N : ℕ)
    (x : presentedWeightPiece k (@bernsteinWeight n) N) :
    principalComponentOnPiece k (@bernsteinWeight n) N x = 0 ↔
      (x : WeylAlg k n) ∈ presentedStrictLowerPiece k (@bernsteinWeight n) N := by
  rw [← LinearMap.mem_ker, mem_ker_principalComponentOnPiece_iff]

noncomputable def symbol : RingFiltration.GradedSymbol (filtration k n) (grading k n) where
  gr N := principalComponentOnPiece k (@bernsteinWeight n) N
  gr_surjective N := principalComponentOnPiece_surjective k (@bernsteinWeight n)
  gr_eq_zero_iff N x :=
    (principal_eq_zero_iff k n N x).trans (by cases N <;> exact Iff.rfl)
  gr_mul i j x y := by
    exact presentedPrincipalComponent_mul_bernstein k x.2 y.2

theorem ringKrullDim_symbolRing_ne_top :
    ringKrullDim (SymbolRing k n) ≠ ⊤ := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_sum, Nat.card_fin]
  intro h
  exact ENat.natCast_ne_top (n + n) (Option.some_injective _ h)

theorem isNoetherian_right :
    IsNoetherian (WeylAlg k n)ᵐᵒᵖ (WeylAlg k n) :=
  letI := MvPolynomial.weightedGradedAlgebra k (@bernsteinWeight n)
  (symbol k n).isNoetherian_right

theorem devLEOmega_right :
    Module.DevLEOmega (WeylAlg k n)ᵐᵒᵖ (WeylAlg k n) :=
  letI := MvPolynomial.weightedGradedAlgebra k (@bernsteinWeight n)
  (symbol k n).devLEOmega_right (ringKrullDim_symbolRing_ne_top k n)

end AlgebraicAnalysis.Weyl.BernsteinSymbol
