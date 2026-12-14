import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenP3EndgameCore
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenP3Weighted
open Filter ChenP3Count ChenP3Remainder
namespace ChenP3Final
theorem bound (ε:ℝ) (he:0<ε) :
    ∀ᶠ N : ℕ in atTop, ((sifted (2*N) (Z (2*N)) (Y (2*N))).card:ℝ) ≤
      (4*ChenP3.I3+ε)*ChenP3Sieve.series N*((2*N:ℕ):ℝ)/(Real.log ((2*N:ℕ):ℝ))^2 := by
  obtain ⟨B,K,_,_,hw⟩ := weighted
  exact bound_from_weights ε he B K hw
end ChenP3Final
