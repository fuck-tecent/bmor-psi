import Mathlib
import Conjectures.LogRank.SzProduct.Conclusion

/- Product-measure rectangle bound following Zhao Song and Xinzhi Zhang,
Communication is Bounded by Cubic Root of Rank, Lemma 3.13,
https://hexagonmath.org/pdf/2612.01226v1 .

Base identifies row and column classes, handles bounded ranks and restores
the original probability spaces. Expand through Marginals use directional
rescaling of an integer frame to obtain the regular marginals. Tensor and
Simultaneous give a trace form of the two-sided estimate. TraceReady combines
prediction and interpolation at each anchor. GramDrop, PostPick and Conclusion
implement the row iteration using relative entropy to the initial law.
The SVD module records the origin of the weighted spectral construction. -/

theorem Conjectures.LogRank.SzProduct : (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    1 ≤ M.rank →
    ∀ (p : Fin m → ℝ) (q : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∀ j, 0 ≤ q j) →
    (∑ i, p i) = 1 → (∑ j, q j) = 1 →
    ∃ (A : Finset (Fin m)) (B : Finset (Fin n)), Real.exp (-(C * Real.rpow (M.rank : ℝ) (1/3 : ℝ) * (Real.log (2*(M.rank : ℝ)))^7)) ≤ (∑ i ∈ A, p i) * (∑ j ∈ B, q j) ∧ ∃ a : ℝ, ∀ i ∈ A, ∀ j ∈ B, M i j = a) := by
  exact SZC.Close.solved
