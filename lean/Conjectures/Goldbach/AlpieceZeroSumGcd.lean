import Mathlib

/-! # 零和整数向量去掉末项仍互素

命题归属 Levent Alpöge、匿名合作者与 Claude，见 MIT 核验档案。
原稿 part10 Arithmetic/project-10/src/P/M98933.lean L136 的 w378178 对应 AlpieceZeroSumGcd，证明独立重写。
-/

/-- 零和整数向量去掉末项仍互素。 -/
theorem Conjectures.Goldbach.AlpieceZeroSumGcd : (by
  classical
  exact
    ∀ {n : ℕ} (a : Fin (n + 1) → ℤ) (hsum : ∑ i, a i = 0)
        (hgcd : Finset.univ.gcd a = 1), Finset.univ.gcd (Fin.init a) = 1) := by
  intro n a hsum hgcd
  let d := Finset.univ.gcd (Fin.init a)
  -- 公因数整除前 n 项，因而也整除其和的相反数。
  have hi (i : Fin n) : d ∣ a i.castSucc := by
    change d ∣ Fin.init a i
    exact Finset.gcd_dvd (Finset.mem_univ i)
  have hl : d ∣ a (Fin.last n) := by
    rw [Fin.sum_univ_castSucc] at hsum
    rw [eq_neg_of_add_eq_zero_right hsum]
    exact dvd_neg.mpr (Finset.dvd_sum fun i _ => hi i)
  -- 合并所有坐标，利用原向量的最大公因数已经归一化。
  have hd : d ∣ Finset.univ.gcd a := by
    apply Finset.dvd_gcd
    intro i _
    exact Fin.lastCases (motive := fun j => d ∣ a j) hl hi i
  rw [hgcd] at hd
  rw [← Finset.normalize_gcd, normalize_eq_one]
  exact isUnit_of_dvd_one hd
