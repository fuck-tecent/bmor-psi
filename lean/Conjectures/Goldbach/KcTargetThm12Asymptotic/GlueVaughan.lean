import Mathlib
import Conjectures.Goldbach.KcTargetLem169VaughanIdentityCutoffs
import Conjectures.Goldbach.KcTargetThm12Asymptotic.Defs

/-!
The verified identity of Vaughan type on rough integers, in the conventions of `KC.Defs`.
-/

namespace KcThm12

theorem vaughan_identity (N : ℕ) (hN : 3 ≤ N) (hE : Even N) (F : ℕ → ℂ)
    (hF : ∀ v : ℕ, F v ≠ 0 → V0 N < (v : ℝ) ∧ (v : ℝ) ≤ (N : ℝ)) :
    Phi N F = T1 N F - T2 N F + T3 N F := by
  have h := Conjectures.Goldbach.KcTargetLem169VaughanIdentityCutoffs ((3 : ℝ) / 8)
    (by norm_num) (by norm_num) N hN hE F hF
  exact h

end KcThm12
