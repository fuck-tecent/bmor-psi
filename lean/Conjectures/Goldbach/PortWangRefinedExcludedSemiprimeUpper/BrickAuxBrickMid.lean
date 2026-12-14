import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickMidAction
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickBody
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickShort

/- BrickAuxBrickMid -/
section

/-! A single medium factor suffices to estimate the bill of a central brick. -/

open Filter Goldbach.Dyadic2k.HighModulus
open Wang2.Pack (Weight)
namespace EXBrick.Brick

theorem mid_bill (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L, BB.Blocks.Site k L →
      ∀ {r : ℕ}, 3 ≤ r → r ≤ 11 →
      ∀ b : Brick r, b.Valid (2^k) → b.Central (2^k) L →
      ∀ i : Fin r, BB.Pack.middle (2^k) (b.lo i) →
      ∀ w : Weight, Wang2.Pack.Unit L w →
      BB.Pack.Expansion k J (r6Log (2^k) (b.lo i)) w ((1+(k:ℝ))^J) →
      |b.bill (2^k) L w| ≤ Wang2.Pack.save (2^k) a := by
  filter_upwards [mid_action J a, short,
    cancelling_primes LFunction_eq_zero_re (BB.Blocks.fee J a), BB.Blocks.logs.eventually_ge_atTop 1000]
    with k hact hs hcan hlog L hL r _hr hr' b hv hc i hi w hunit hw
  obtain ⟨B,hbody,heq⟩ := body_bill hL hlog hr' hc i
  rw [heq w]
  exact hact L hL (b.lo i) (b.A L i) B chiPrime (hs hL b hv i hi) hcan hbody w hunit hw

end EXBrick.Brick

end
