import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.RadiusDefs

/-!
An antichain of proper nonzero differential spaces together with exclusion
of middle rank will suffice for the rank-eight family.
-/

noncomputable section
namespace Dwork.FKM
open scoped Matrix

variable {p : ℕ} [Fact p.Prime] {r : PosReal}

def Stable {n : ℕ} (G : Matrix (Fin n) (Fin n) (TateDisk p r))
    (W : Submodule (FractionRing (TateDisk p r))
      (Fin n → FractionRing (TateDisk p r))) : Prop :=
  ∀ v ∈ W, (fun i => fractionRingDeriv (tateDiskDeriv p r) (v i) +
    (G.map (algebraMap (TateDisk p r) (FractionRing (TateDisk p r))) *ᵥ v) i) ∈ W

def Separated (G : Matrix (Fin 8) (Fin 8) (TateDisk p r)) : Prop :=
  let K := FractionRing (TateDisk p r)
  (∀ W : Submodule K (Fin 8 → K), W ≠ ⊥ → W ≠ ⊤ → Stable G W →
    Module.finrank K W ≠ 4) ∧
  (∀ U W : Submodule K (Fin 8 → K), U ≠ ⊥ → W ≠ ⊤ → Stable G U → Stable G W →
    U ≤ W → U = W)

end Dwork.FKM
