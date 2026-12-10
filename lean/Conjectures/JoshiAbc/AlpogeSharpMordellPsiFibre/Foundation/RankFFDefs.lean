import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankLattice

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinPluriformRank.FFDefs at 47fa4090b. -/

open Polynomial

namespace PsiFibrePluriRank

noncomputable section

section Setting

variable (k K : Type) [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
  [IsScalarTower k (RatFunc k) K]

/-- the separating variable t of K over k(t) -/
def tt : K := algebraMap (RatFunc k) K RatFunc.X

/-- places: valuation subrings containing k, different from K -/
def IsPlace (R : ValuationSubring K) : Prop := (∀ a : k, algebraMap k K a ∈ R) ∧ R ≠ ⊤

/-- chosen local generator of differentials at R (junk value 1 if none exists) -/
def piR (R : ValuationSubring K) : K := by
  classical
  exact if h : ∃ π ∈ R, ∀ u ∈ R, ∃ r ∈ R, KaehlerDifferential.D k K u = r • KaehlerDifferential.D k K π
    then h.choose else 1

/-- w_R with D(pi_R) = w_R * D t (junk value 1 if none) ; then h (dt)^m is regular at R iff h is in w_R^m R -/
def wR (R : ValuationSubring K) : K := by
  classical
  exact if h : ∃ w : K, KaehlerDifferential.D k K (piR k K R) = w • KaehlerDifferential.D k K (tt k K)
    then h.choose else 1

/-- the k-subspace a R of K (for a valuation subring R containing k) -/
def lineR (R : ValuationSubring K) (hR : ∀ c : k, algebraMap k K c ∈ R) (a : K) : Submodule k K where
  carrier := {h | a⁻¹ * h ∈ R}
  zero_mem' := (by simp); add_mem' := by
    intro x y hx hy
    simp only [Set.mem_ofPred_eq, mul_add] at *
    exact add_mem hx hy
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_ofPred_eq, Algebra.smul_def] at *
    rw [mul_left_comm]
    exact mul_mem (hR c) hx

/-- the k[t]-side lattice of m-canonical forms: h with h (dt)^m regular at every finite place -/
def Mm (m : ℤ) : Submodule k K :=
  ⨅ (R : ValuationSubring K) (hP : IsPlace k K R) (_ : tt k K ∈ R), lineR k K R hP.1 (wR k K R ^ m)

/-- the infinity-side lattice -/
def Nm (m : ℤ) : Submodule k K :=
  ⨅ (R : ValuationSubring K) (hP : IsPlace k K R) (_ : tt k K ∉ R), lineR k K R hP.1 (wR k K R ^ m)

/-- Euler characteristic of a lattice pair -/
def chi (M N : Submodule k K) : ℤ :=
  (Module.finrank k ↥(M ⊓ N) : ℤ) - (Module.finrank k (K ⧸ (M ⊔ N)) : ℤ)

end Setting

/-- standing hypotheses of the function-field part -/
structure FFSetting (k K : Type) [Field k] [Field K] [Algebra k K] [Algebra (RatFunc k) K]
    [IsScalarTower k (RatFunc k) K] : Prop where
  charZero : CharZero k
  fin : FiniteDimensional (RatFunc k) K
  dt_ne : KaehlerDifferential.D k K (tt k K) ≠ 0
  const : ∀ x : K, IsIntegral k x → x ∈ (algebraMap k K).range
  local_gen : ∀ R : ValuationSubring K, IsPlace k K R →
    ∃ π ∈ R, ∀ u ∈ R, ∃ r ∈ R, KaehlerDifferential.D k K u = r • KaehlerDifferential.D k K π

end

end PsiFibrePluriRank
