import Mathlib
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.MaynardLimit

/- 证明沿用 James Maynard 的不完全范数形式筛法（arXiv:1507.05080）。
   先在正范数子盒上把素数计数化为理想筛和。小模数项用系数格点计数，
   大模数项按最小素理想及范数区间分解，结合生成元分布和双线性色散估计。
   在临界维数用上下端点的绝对估计，最后令跨越零集的盒子比例趋于零。 -/

theorem Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k : (letI := Classical.propDecidable;
∀ (n k θ : ℕ),
  1 ≤ k → 4 * k ≤ n → 2 ≤ θ →
  (∃ p : ℕ, p.Prime ∧ (p ∣ θ) ∧ ¬(p ^ 2 ∣ θ)) →
  ∃ c_nf : ℝ, 0 < c_nf ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧
        ∀ N : ℕ, N₀ ≤ N →
          (let normVal : (Fin (n - k) → Fin N) → ℤ := fun a =>
             (let coeff : ℕ → ℤ := fun t =>
                if h : t < n - k then (((a ⟨t, h⟩).val + 1 : ℕ) : ℤ) else 0;
              (Matrix.of (fun (r s : Fin n) =>
                if s.val ≤ r.val then coeff (r.val - s.val)
                else (θ : ℤ) * coeff (n + r.val - s.val))).det);
           |((((Finset.univ : Finset (Fin (n - k) → Fin N)).filter
                (fun a : Fin (n - k) → Fin N =>
                  (2 : ℤ) ≤ normVal a ∧ (Int.natAbs (normVal a)).Prime)).card : ℝ)) -
            c_nf * ((N : ℝ) ^ (n - k)) / Real.log (N : ℝ)| ≤
            ε * ((N : ℝ) ^ (n - k)) / Real.log (N : ℝ))) := by
  exact MaynardStatement.frozen_iff_positive_limit.mpr MaynardBilinear.normalized_limit
