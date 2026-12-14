import Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauDefs

/-!
The long-variable estimate obtained by grouping the Fourier frequencies
together with the middle variable in Heath-Brown's argument (section 6).
Clearing the denominator and the eighth root leaves a monomial bound.
-/

open Finset
namespace Dwork.Tau

def LargeHB : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 < C ∧
    ∀ X q u U v V w W : ℕ, 2 ≤ X → 2 ≤ q → q ≤ X →
    u < U → v < V → w < W → U ≤ V → V ≤ W → U * V * W ≤ X →
    U ≤ q → q ≤ U^3 →
    ∀ a b : ℕ, a.Coprime q → b.Coprime q →
      (q : ℝ) * |N q a (Ioc u U) (Ioc v V) (Ioc w W) -
        N q b (Ioc u U) (Ioc v V) (Ioc w W)|^8 ≤
      C * (X : ℝ)^η * (V : ℝ)^6 * (W : ℝ)^2 * (U : ℝ)^7

end Dwork.Tau
