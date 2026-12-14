import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTDefs
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.EulerGood

/-! Uniform estimates for the two orientations on long progression intervals. -/

namespace ShortAP
open Finset

def Regular (X : ℕ) (η ε : ℝ) (ν : ℤ → ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι], Fintype.card ι ≤ 32 → ∀ (r : ι → ℤ),
    (∀ i j, i ≠ j → EulerGood X η (r i - r j)) → ∀ (rev : ι → Bool) (c : ι → ℝ),
      (∀ i, |c i| ≤ 2) → ∀ {J : Finset ℤ}, Long X J →
        |(∑ x ∈ J, ∏ i, (ν (if rev i then r i - x else x - r i) + (c i - 1))) -
          (J.card : ℝ) * ∏ i, c i| ≤ ε * Z X

end ShortAP
