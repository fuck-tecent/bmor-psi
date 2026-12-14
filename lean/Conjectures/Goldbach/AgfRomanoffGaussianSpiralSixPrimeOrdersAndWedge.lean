import Mathlib

theorem Conjectures.Goldbach.AgfRomanoffGaussianSpiralSixPrimeOrdersAndWedge : (by
  classical
  exact
    let τ : GaussianInt := ⟨1, 1⟩
    ((⟨2, 1⟩ : GaussianInt) ∣ (τ ^ 2 - 1)) ∧
    ((⟨2, -1⟩ : GaussianInt) ∣ (τ ^ 4 - 1)) ∧
    ((⟨3, -2⟩ : GaussianInt) ∣ (τ ^ 3 - 1)) ∧
    ((3 : GaussianInt) ∣ (τ ^ 8 - 1)) ∧
    ((⟨3, 2⟩ : GaussianInt) ∣ (τ ^ 12 - 1)) ∧
    ((7 : GaussianInt) ∣ (τ ^ 24 - 1)) ∧
    (∀ (z : GaussianInt) (k : ℕ),
      10 ≤ z.im → 10 ≤ z.re - z.im → 50 ≤ (z - τ ^ k).norm)) := by
  intro τ
  have h4 : τ ^ 4 = (⟨-4,0⟩ : GaussianInt) := by rfl
  refine ⟨⟨⟨0,1⟩, by rfl⟩, ⟨⟨-2,-1⟩, by rfl⟩, ⟨⟨-1,0⟩, by rfl⟩,
    ⟨⟨5,0⟩, ?_⟩, ⟨⟨-15,10⟩, ?_⟩, ⟨⟨585,0⟩, ?_⟩, ?_⟩
  · rw [show 8 = 4*2 by rfl, pow_mul, h4]; rfl
  · rw [show 12 = 4*3 by rfl, pow_mul, h4]; rfl
  · rw [show 24 = 4*6 by rfl, pow_mul, h4]; rfl
  intro z k hz hw
  have hk : (τ^k).re = 0 ∨ (τ^k).im = 0 ∨ (τ^k).re = (τ^k).im ∨ (τ^k).re = -(τ^k).im := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, τ, mul_one, neg_one_mul] at ih ⊢
      omega
  have hdist (x y : ℤ) (h : 10 ≤ x ∨ 10 ≤ y ∨ 10 ≤ x-y ∨ 10 ≤ x+y) :
      50 ≤ x*x - (-1)*y*y := by
    rcases h with h|h|h|h <;>
      nlinarith [sq_nonneg (x-10), sq_nonneg (y-10), sq_nonneg x, sq_nonneg y,
        sq_nonneg (x-y), sq_nonneg (x+y), sq_nonneg (x-y-10), sq_nonneg (x+y-10)]
  rw [Zsqrtd.norm_def, Zsqrtd.re_sub, Zsqrtd.im_sub]
  exact hdist _ _ (by omega)
