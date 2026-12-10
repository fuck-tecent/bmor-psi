import Conjectures.Goldbach.KcTargetThm119FewMultiples.Comparison
import Conjectures.Goldbach.KcTargetThm119FewMultiples.TypeII

namespace GoldbachFewMultiples
open Finset Filter ArithmeticFunction GoldbachPreparation GoldbachPowers113 KcThm26
open GoldbachPreparation.TypeIWeights GoldbachPreparation.TypeIMain
open GoldbachPreparation.TypeIBrun GoldbachPreparation.TypeICenter GoldbachPreparation.TypeICombined
open GoldbachPreparation.VaughanClosure
open KcOmegaTargetModmV2.PrincipalMuPhi KcOmegaTargetModmV2.PrincipalRoughBounds
open KcOmegaTargetModmV2.PrincipalMuPhiRough
open scoped Classical ArithmeticFunction.Moebius

noncomputable section

theorem seven_comparison (hmo : sevenMoment) (fam : ℕ → Finset ℕ)
    (hf : ∀ᶠ N : ℕ in atTop, ∀ a, a∈fam N ↔ (1≤a ∧ a≤N) ∧ InA N 7 (markLam N) a)
    (hs : ∀ᶠ N : ℕ in atTop, ∀ a∈fam N, 0<a ∧ a.Coprime N ∧ (a:ℝ)≤(Real.log N)^(6300000000:ℝ))
    (mass : ∃ c : ℝ, 0<c ∧ ∀ᶠ N : ℕ in atTop, Even N → c ≤ massWeight N (fam N)) :
    ∃ T : ℕ, ∀ N ≥ T, Even N →
      finiteMain N (fam N)-finiteMang N (fam N) ≤ (N:ℝ)/8*massWeight N (fam N) := by
  obtain ⟨c,hc,hm⟩ := mass
  apply GoldbachFewMultiples.comparison_of_remainder fam hs
  filter_upwards [hf,hs,hm,GoldbachFewMultiples.remainder_small hmo (c/16) (by positivity)] with N hF hS hM hr
  intro he
  have e := hr (fam N) hF hS
  exact e.trans (by have := mul_le_mul_of_nonneg_left (hM he) (show 0≤(N:ℝ)/16 by positivity); linarith)

end
end GoldbachFewMultiples
