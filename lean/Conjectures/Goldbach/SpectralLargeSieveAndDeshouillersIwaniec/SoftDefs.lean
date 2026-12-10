import Mathlib
import Conjectures.QuadraticPrimes.LpfBaseline.LpfAutomorphicKernel

/-! Shared definitions of the soft route. Definitions only. -/

namespace DISoft.SR

open MeasureTheory Complex
open scoped UpperHalfPlane MatrixGroups ComplexConjugate InnerProductSpace ENNReal
open Conjectures.QuadraticPrimes.LpfBaselineMatrices

/-- Invariant measure dx dy / y² restricted to the open fundamental domain. -/
noncomputable abbrev μF : Measure ℍ := (volume : Measure ℍ).restrict ModularGroup.fdo

/-- L²(Γ\ℍ), realised on the fundamental domain. -/
abbrev L2F : Type := ℍ →₂[μF] ℂ

/-- `f` as an L² class if `f ∈ L²`, else `0`. -/
noncomputable def toLpOr {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℂ) : α →₂[μ] ℂ :=
  open Classical in if h : MemLp f 2 μ then h.toLp f else 0

noncomputable abbrev toL2 (f : ℍ → ℂ) : L2F := toLpOr μF f

def IsModInv (f : ℍ → ℂ) : Prop := ∀ (g : SL(2, ℤ)) (z : ℍ), f (g • z) = f z

/-- The seed y^s e(mz). -/
noncomputable def seed (m : ℕ) (s : ℂ) : ℍ → ℂ := dampedPoincareSeed (m : ℤ) (2 * Real.pi * m) s

abbrev CosetIdx : Type := (effectiveGamma0 1) ⧸ unitTranslationSubgroup 1

/-- Level-one Poincaré series P_m(z,s) = ∑_{Γ∞\Γ} seed m s (γ z). -/
noncomputable def poinc (m : ℕ) (s : ℂ) : ℍ → ℂ := gamma0SeedSeries 1 (m : ℤ) (2 * Real.pi * m) s

noncomputable def PL2 (m : ℕ) (s : ℂ) : L2F := toL2 (poinc m s)
noncomputable def one2 : L2F := toL2 (fun _ => 1)

def lam (s : ℂ) : ℂ := s * (1 - s)

/-- `f` read on ℂ (junk off ℍ). -/
noncomputable def lift (f : ℍ → ℂ) : ℂ → ℂ := fun w => f (UpperHalfPlane.ofComplex w)
noncomputable def dX (f : ℍ → ℂ) (z : ℍ) : ℂ := fderiv ℝ (lift f) (z : ℂ) 1
noncomputable def dY (f : ℍ → ℂ) (z : ℍ) : ℂ := fderiv ℝ (lift f) (z : ℂ) I
/-- y² (∂x a · conj ∂x b + ∂y a · conj ∂y b); its μ-integral is the Euclidean energy pairing. -/
noncomputable def gradPair (a b : ℍ → ℂ) (z : ℍ) : ℂ :=
  (z.im : ℂ) ^ 2 * (dX a z * conj (dX b z) + dY a z * conj (dY b z))

/-- The test class W (gap_and_operator Def. 2.1). -/
structure IsTest (v : ℍ → ℂ) : Prop where
  inv : IsModInv v
  c1 : ContDiffOn ℝ 1 (lift v) {w : ℂ | 0 < w.im}
  bdd : ∃ B : ℝ, ∀ z, ‖v z‖ ≤ B
  bddGrad : ∃ B : ℝ, ∀ z : ℍ, ‖(z.im : ℂ) * dX v z‖ ≤ B ∧ ‖(z.im : ℂ) * dY v z‖ ≤ B

/-- The target's Kloosterman sum, verbatim. -/
noncomputable def klT (m n c : ℕ) : ℂ :=
  ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c),
    Complex.exp (2 * Real.pi * Complex.I *
      ((((m : ℤ) * (x : ℤ) + (n : ℤ) * Nat.gcdA x c : ℤ) : ℂ) / (c : ℂ)))

noncomputable def l2n (M : ℕ) (a : ℕ → ℂ) : ℝ := Real.sqrt (∑ m ∈ Finset.Icc 1 M, ‖a m‖ ^ 2)

/-- Target conjunct 1, verbatim (hypothesis of C.2). -/
def LS1 : Prop :=
  ∀ (M : ℤ) (N Q : ℕ) (a : ℕ → ℂ), 1 ≤ N → 1 ≤ Q →
    ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ (Finset.range q).filter (fun r => Nat.Coprime r q),
      ‖∑ n ∈ Finset.range N, a n * Complex.exp (2 * Real.pi * Complex.I *
        (((r : ℂ) * ((M + (n : ℤ) : ℤ) : ℂ)) / (q : ℂ)))‖ ^ 2
    ≤ ((N - 1 : ℝ) + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.range N, ‖a n‖ ^ 2

/-- The left side of target conjunct 4 (inside the norm), with the `let`s unfolded. -/
noncomputable def Kfull (X : ℝ) (φ : ℝ → ℝ) (M N : ℕ) (a b : ℕ → ℂ) : ℂ :=
  ∑ c ∈ Finset.Icc 1 (Nat.ceil (8 * Real.pi * Real.sqrt ((M * N : ℕ) : ℝ) / X) + 1),
    ((1 : ℂ) / (c : ℂ)) * ∑ m ∈ Finset.Icc 1 M, ∑ n ∈ Finset.Icc 1 N,
      a m * b n * klT m n c * (φ (4 * Real.pi * Real.sqrt ((m * n : ℕ) : ℝ) / (c : ℝ)) : ℂ)

end DISoft.SR
