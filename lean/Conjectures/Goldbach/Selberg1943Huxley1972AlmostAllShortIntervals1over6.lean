import Conjectures.Goldbach.Selberg1943Huxley1972AlmostAllShortIntervals1over6.Transfer
import Main

theorem Conjectures.Goldbach.Selberg1943Huxley1972AlmostAllShortIntervals1over6 : (letI := Classical.propDecidable;
∀ ε δ : ℝ, 0 < ε → ε < 5 / 6 → 0 < δ →
  Filter.Tendsto
    (fun X : ℕ =>
      let H : ℕ := Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 6 + ε))
      ((((Finset.Icc X (2 * X)).filter (fun n : ℕ =>
        δ * (H : ℝ) <
          |(Finset.sum (Finset.Ioc n (n + H))
              (fun m => ArithmeticFunction.vonMangoldt m)) - (H : ℝ)|)).card : ℝ) /
        (X : ℝ)))
    Filter.atTop (nhds 0)) := by
  intro ε δ hε hu hδ
  exact SelbergShortTransfer.from_grh LFunction_eq_zero_re ε δ hε hu hδ
