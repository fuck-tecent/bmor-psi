import Mathlib

/-!
原题来自 Levent Alpöge、匿名合作者与 Claude 的 Arithmetic/project-11，
M09776.lean 第 15 行。这里独立证明，原引理对应 AlpiecePolynomialSupportBound。
-/

/-- 总次数至多为 k 时，每个变量的指数有至多 k + 1 种取值。 -/
theorem Conjectures.Goldbach.AlpiecePolynomialSupportBound : (by
  classical
  exact
    ∀ {ι : Type} [Fintype ι] {F : MvPolynomial ι ℤ} {k : ℕ}
        (hF : F.totalDegree ≤ k), F.support.card ≤ (k + 1) ^ Fintype.card ι) := by
  classical
  intro ι inst F k hF
  -- 每个指数不超过相应变量的次数，进而不超过总次数。
  let encode : ↥F.support → (ι → Fin (k + 1)) := fun m i =>
    ⟨m.val i, Nat.lt_succ_of_le ((MvPolynomial.le_degreeOf_of_mem_support i m.property).trans
      ((MvPolynomial.degreeOf_le_totalDegree F i).trans hF))⟩
  -- 逐坐标取回自然数指数，故编码为单射。
  have hinj : Function.Injective encode := by
    intro m n h
    apply Subtype.ext
    apply Finsupp.ext
    intro i
    exact congrArg Fin.val (congrFun h i)
  -- 函数空间的基数给出所求上界。
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
    Fintype.card_le_of_injective encode hinj
