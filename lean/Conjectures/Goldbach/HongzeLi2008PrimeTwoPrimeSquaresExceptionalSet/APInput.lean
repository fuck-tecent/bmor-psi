import Conjectures.Goldbach.HongzeLi2008PrimeTwoPrimeSquaresExceptionalSet.APPrime
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.GRHPrimeAP

namespace HLi

theorem ap_eventually
    (hGRH : Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.GRH) :
    ∀ᶠ t : ℕ in Filter.atTop, ∀ d ∈ Finset.Icc 1 (t^16), ∀ a ∈ res d,
      |(∑ p ∈ (Pr (t^511)).filter (fun p => p % d = a), Real.log (p : ℝ)) -
        ((t^511 : ℕ) : ℝ) / (d.totient : ℝ)| ≤ (t : ℝ)^405 :=
  ap_eventually_of_psi
    (Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.psiAP_grh_bound hGRH)

end HLi
