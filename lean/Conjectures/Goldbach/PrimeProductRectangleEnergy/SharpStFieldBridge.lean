import Mathlib
import Conjectures.Goldbach.PrimeProductRectangleEnergy.SharpStAggregation
import Conjectures.Goldbach.PrimeProductRectangleEnergy.RectangleSTProofCore

namespace RectanglePrimeField

theorem count_pairs {F : Type} [Field F] (P L : Finset (F×F)) :
    RectangleSTCount.I P L =
      (by classical exact ((P ×ˢ L).filter (fun z => z.1.2=z.2.1*z.1.1+z.2.2)).card) :=
  RectangleSTCount.I_pairs P L

theorem graphST_subcritical {F : Type} [Field F] (s : ℕ) [CharP F s] (hs : s ≠ 0)
    (P L : Finset (F×F)) (hcap : P.card*L.card ≤ s^3) :
    (RectangleSTCount.I P L:ℝ) ≤
      3*((P.card:ℝ)*(L.card:ℝ))^((2:ℝ)/3)+(P.card:ℝ)+(L.card:ℝ) :=
  RectangleSTIndependent.graphST hs P L hcap

end RectanglePrimeField
