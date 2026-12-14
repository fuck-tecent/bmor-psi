import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.Sieve.ChenSwitching
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.Certificates.Data
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.External.CharacterSums.DirichletGRH

/-
Proof by Zhengwang Luo, Xidan Song and contributors to Buchstab Switching.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/External/LinearSieve/AsymptoticRayEnclosure.lean
Directory layout and source formatting adapted for Goldbach Proofs.
-/

namespace BuchstabSwitchingK2.External

def AsymptoticRayEnclosurePremiseK2 : Prop :=
  DirichletLNonvanishingRightOfHalf →
    ∀ N : ℕ, Even N → BuchstabSwitchingK2.asymptoticCert.X_LS ≤ N →
      ∃ (z y : ℕ) (scale : ℚ),
        2 ≤ z ∧ z ≤ y ∧ N ≤ y ^ 3 ∧ 0 < scale ∧
        1 + (BuchstabSwitchingK2.asymptoticCert.main_lb - BuchstabSwitchingK2.asymptoticCert.err_ub) *
          scale ≤ BuchstabSwitchingK2.switchingBalance1p2 N z y

end BuchstabSwitchingK2.External
