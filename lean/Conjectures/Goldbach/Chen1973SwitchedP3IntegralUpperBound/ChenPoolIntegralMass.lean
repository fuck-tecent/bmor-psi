import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenStrictDiagonalMass
import Conjectures.Goldbach.Chen1973SwitchedP3IntegralUpperBound.ChenP3PoolSplit

open Filter ChenP3 ChenP3Count ChenP3Remainder

namespace ChenP3Mass

theorem normalized_poolProd_mass {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X:ℕ in atTop, (Real.log X / X) * ((poolProd X).card:ℝ) ≤ I3 + η :=
  normalized_full_mass pool_split_strict hη

theorem poolProd_mass {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X:ℕ in atTop, ((poolProd X).card:ℝ) ≤ (I3+η)*(X:ℝ)/Real.log X :=
  full_mass pool_split_strict hη

theorem pool_mass {η : ℝ} (hη : 0 < η) :
    ∀ᶠ X:ℕ in atTop, ((pool X).card:ℝ) ≤ (I3+η)*(X:ℝ)/Real.log X := by
  simpa only [card_poolProd] using (poolProd_mass hη)

end ChenP3Mass
