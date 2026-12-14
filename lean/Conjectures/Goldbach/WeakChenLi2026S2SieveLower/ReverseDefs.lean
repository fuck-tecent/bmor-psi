import Mathlib

/-! A finite lower witness for the two alternating deficit recursions. -/
namespace Wang2.Reverse

structure Table (K : ℕ) (X Y : ℕ → ℝ) : Prop where
  hk : 0 < K
  x0 : ∀ i, 0 ≤ X i
  x1 : ∀ i, X i ≤ 1
  y0 : ∀ i, 0 ≤ Y i
  xs : ∀ i ∈ Finset.Icc (2*K) (8*K), X i ≠ 0 →
    (i : ℝ) * X i < ∑ j ∈ Finset.Ioc i (8*K), Y (j-K)
  ys : ∀ i ∈ Finset.Icc K (8*K), Y i ≠ 0 →
    (i : ℝ) * Y i < ∑ j ∈ Finset.Ioc i (8*K), if j ≤ 3*K then 1 else X (j-K)

end Wang2.Reverse
