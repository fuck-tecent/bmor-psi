import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.TailPureGRH.TailPureGRH
import Conjectures.EmberEdisonNumberTheory.BuchstabK2Ray.BuchstabSwitchingK2.TailPureGRH.SmoothedBSetDispersion

/-
Proof by Zhengwang Luo, Xidan Song and contributors to Buchstab Switching.
https://github.com/Visio-Vanitas/buchstab-switching/blob/9cd39507d69a9b9029674950f834f6fdfc7be926/k2/BuchstabSwitchingK2/TailPureGRH/EastTrackClosure.lean
Directory layout and source formatting adapted for Goldbach Proofs.
-/

open scoped ArithmeticFunction.Omega

namespace BuchstabSwitchingK2.TailPureGRH

theorem chen_above_1e25000_pure_grh
    (hGRH : BuchstabSwitchingK2.CitedPremises.UpstreamGRHPremise) :
    ∀ N : ℕ, 10 ^ 25000 ≤ N → Even N →
      ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ N = p + m ∧ Ω m ≤ 2 :=
  chen_above_1e25000_pure_grh_of_B_side hGRH (smoothedBSet_selberg_upper_tail_1e25000 hGRH)

end BuchstabSwitchingK2.TailPureGRH
