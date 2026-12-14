import Conjectures.Goldbach.Deligne1977HyperKloostermanKl3PrimeBound

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.RadiusDefs.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
The derivative and reduction maps in this file are those of the community module
`Deligne1977HyperKloostermanKl3PrimeBound.DifferentialIrred`, based on Google
DeepMind formal-papers, Apache-2.0.
https://github.com/google-deepmind/formal-papers/blob/7308d778fb017668cbed66cd6ebb2cd693f6d181/PaperLib/NumberTheory/LanglandsTrace/DeligneBound/DifferentialIrred.lean
-/

noncomputable section

namespace Dwork.Birch

open scoped BigOperators Matrix Polynomial

/-- There is no nonzero proper subspace stable under the disk connection. -/
def NoStable {p n : ℕ} [Fact p.Prime] {r : PosReal}
    (G : Matrix (Fin n) (Fin n) (TateDisk p r)) : Prop :=
  let K := FractionRing (TateDisk p r)
  ∀ W : Submodule K (Fin n → K), W ≠ ⊥ → W ≠ ⊤ →
    (∀ v ∈ W, (fun i => fractionRingDeriv (tateDiskDeriv p r) (v i) +
      (G.map (algebraMap (TateDisk p r) K) *ᵥ v) i) ∈ W) → False

/-- The two residue endomorphisms have no common proper nonzero invariant space. -/
def NoCommonStable {n : ℕ} {K : Type*} [Field K]
    (A B : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ W : Submodule K (Fin n → K), W ≠ ⊥ → W ≠ ⊤ →
    (∀ w ∈ W, A *ᵥ w ∈ W) → (∀ w ∈ W, B *ᵥ w ∈ W) → False

/-- Entrywise integral matrix with specified reduction at this Gauss radius. -/
def DiskRed {p n : ℕ} [Fact p.Prime] {r : PosReal}
    (α : ℂ_[p]) (hα : ‖α‖ * r.1 = 1)
    (H : Matrix (Fin n) (Fin n) (TateDisk p r))
    (A : Matrix (Fin n) (Fin n) (FractionRing (Polynomial (PadicResField p)))) : Prop :=
  ∀ i j, ∃ h : H i j ∈ tateUnitBall p r,
    algebraMap (Polynomial (PadicResField p)) (FractionRing (Polynomial (PadicResField p)))
      (redPoly α hα ⟨H i j, h⟩) = A i j

end Dwork.Birch
