import Mathlib

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinPluriformRank.Defs at 47fa4090b. -/

open AlgebraicGeometry CategoryTheory

namespace PsiFibrePluriRank

noncomputable section

/-- regular m-pluriforms of an integral scheme C (= H^0(C, omega^m) for a smooth curve) -/
def regPluri (k : Type) [Field k] (C : Scheme.{0}) [IsIntegral C] [Algebra k C.functionField] (m : ℕ) :
    Submodule k (TensorPower C.functionField m (KaehlerDifferential k C.functionField)) :=
  ⨅ (y : C), Submodule.span k {ω : TensorPower C.functionField m (KaehlerDifferential k C.functionField) |
    ∃ c ∈ (algebraMap (C.presheaf.stalk y) C.functionField).range, ∃ u : Fin m → C.functionField,
      (∀ j, u j ∈ (algebraMap (C.presheaf.stalk y) C.functionField).range) ∧
      ω = c • PiTensorProduct.tprod C.functionField (fun j => KaehlerDifferential.D k C.functionField (u j))}

/-- the same, but intersecting over all valuation subrings of K containing k (pure function field) -/
def ffPluri (k K : Type) [Field k] [Field K] [Algebra k K] (m : ℕ) :
    Submodule k (TensorPower K m (KaehlerDifferential k K)) :=
  ⨅ (R : ValuationSubring K) (_ : ∀ a : k, algebraMap k K a ∈ R),
    Submodule.span k {ω : TensorPower K m (KaehlerDifferential k K) |
      ∃ c ∈ R, ∃ u : Fin m → K, (∀ j, u j ∈ R) ∧ ω = c • PiTensorProduct.tprod K (fun j => KaehlerDifferential.D k K (u j))}

/-- hypotheses on a function field of one variable that the pure Riemann-Roch part uses -/
structure FFHyp (k K : Type) [Field k] [Field K] [Algebra k K] : Prop where
  sep : ∃ t : K, Transcendental k t ∧ KaehlerDifferential.D k K t ≠ 0 ∧
    FiniteDimensional (IntermediateField.adjoin k {t}) K
  const : ∀ x : K, IsIntegral k x → x ∈ (algebraMap k K).range
  local_gen : ∀ R : ValuationSubring K, (∀ a : k, algebraMap k K a ∈ R) → R ≠ ⊤ →
    ∃ π ∈ R, ∀ u ∈ R, ∃ r ∈ R, KaehlerDifferential.D k K u = r • KaehlerDifferential.D k K π

end

end PsiFibrePluriRank
