import Mathlib

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinPluriformRank.Lattice at 47fa4090b. -/

open Polynomial

namespace PsiFibrePluriRank

noncomputable section

/-- the valuation ring at infinity of k(t) -/
def Oinf (k : Type) [Field k] : ValuationSubring (RatFunc k) :=
  haveI := Classical.decEq (RatFunc k)
  (RatFunc.inftyValuation k).valuationSubring

variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module (RatFunc k) V] [Module k V]
  [IsScalarTower k (RatFunc k) V]

/-- a k[t]-lattice, given as a k-subspace stable under k[t] and spanning V over k(t) -/
def IsPolyLattice (M : Submodule k V) : Prop :=
  (∀ p : k[X], ∀ x ∈ M, (algebraMap k[X] (RatFunc k) p) • x ∈ M) ∧
    Submodule.span (RatFunc k) (M : Set V) = ⊤

/-- an O_infinity-lattice -/
def IsInfLattice (N : Submodule k V) : Prop :=
  (∀ c ∈ Oinf k, ∀ x ∈ N, c • x ∈ N) ∧ Submodule.span (RatFunc k) (N : Set V) = ⊤

lemma smul_eq_algebraMap_smul (c : k) (w : V) : c • w = (algebraMap k (RatFunc k) c) • w :=
  (algebraMap_smul (RatFunc k) c w).symm

lemma algebraMap_mem_Oinf (c : k) : algebraMap k (RatFunc k) c ∈ Oinf k := by
  classical
  unfold Oinf
  rw [Valuation.mem_valuationSubring_iff]
  by_cases hc : c = 0
  · simp [hc]
  · rw [RatFunc.algebraMap_eq_C]
    exact le_of_eq (RatFunc.inftyValuation.C k hc)

/-- k[t]-dual: B(M, w) lies in k[t] -/
def polyDual (B : LinearMap.BilinForm (RatFunc k) V) (M : Submodule k V) : Submodule k V where
  carrier := {w | ∀ x ∈ M, B x w ∈ Set.range (algebraMap k[X] (RatFunc k))}
  zero_mem' := (fun x _ => ⟨0, by simp⟩); add_mem' := by
    rintro a b ha hb x hx
    obtain ⟨p, hp⟩ := ha x hx
    obtain ⟨q, hq⟩ := hb x hx
    exact ⟨p + q, by rw [map_add, map_add, hp, hq]⟩
  smul_mem' := by
    rintro c a ha x hx
    obtain ⟨p, hp⟩ := ha x hx
    refine ⟨Polynomial.C c * p, ?_⟩
    rw [smul_eq_algebraMap_smul, map_smul, smul_eq_mul, map_mul, hp]
    rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

/-- twisted O_infinity-dual: t^2 B(N, w) lies in O_infinity, i.e. B(N, w) lies in t^(-2) O_infinity -/
def infDual2 (B : LinearMap.BilinForm (RatFunc k) V) (N : Submodule k V) : Submodule k V where
  carrier := {w | ∀ x ∈ N, RatFunc.X ^ 2 * B x w ∈ Oinf k}
  zero_mem' := (fun x _ => by simp); add_mem' := by
    rintro a b ha hb x hx
    rw [map_add, mul_add]
    exact add_mem (ha x hx) (hb x hx)
  smul_mem' := by
    rintro c a ha x hx
    rw [smul_eq_algebraMap_smul, map_smul, smul_eq_mul, mul_left_comm]
    refine mul_mem (algebraMap_mem_Oinf c) (ha x hx)

end

end PsiFibrePluriRank
