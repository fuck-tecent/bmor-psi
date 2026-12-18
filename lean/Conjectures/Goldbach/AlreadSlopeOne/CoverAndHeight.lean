import Conjectures.Goldbach.AlreadSlopeOne.WittWeights

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 构造满足消失条件的覆盖，把高度估计分成根基项、对数根判别式项和仅依赖于域次数的误差项。 -/

section -- P.M95065
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.One.CoverWeights
open MvPolynomial modularCard Arithmetic.BinaryForms Arithmetic.BinaryForms.MonicCond

/-- 有限位与无穷位的分解指数均不超过 r²。 -/
theorem exponentLeSquare {r : ℕ} (f : FactorIndex r) : f.e ≤ r ^ 2 := by
  obtain ⟨j, _ | i⟩ := f
  · exact Nat.le_self_pow two_ne_zero r
  · exact i.2

/-- 逐个坐标核对其权为正且至多为 12r²+9。 -/
theorem heightWeightPos {r : ℕ} (q : CoverVariable r) : 0 < heightWeight r q ∧ heightWeight r q ≤ 12 * r ^ 2 + 9 := by
  have h := Nat.le_self_pow two_ne_zero r
  rcases q with i | ⟨⟨j, _ | i⟩, s⟩
  · exact ⟨one_pos, by show 1 ≤ _; omega⟩
  · fin_cases s
    · show 0 < 1 ∧ 1 ≤ _; omega
    · show 0 < 2 ∧ 2 ≤ _; omega
    · show 0 < r + 1 ∧ r + 1 ≤ _; omega
  · have := i.2
    fin_cases s
    · show 0 < 4 ∧ 4 ≤ _; omega
    · show 0 < 8 * ((i : ℕ) + 1) + 9 ∧ 8 * ((i : ℕ) + 1) + 9 ≤ _; omega
    · show 0 < 12 * ((i : ℕ) + 1) + 8 ∧ 12 * ((i : ℕ) + 1) + 8 ≤ _; omega

/-- 候选阶数至少为十八，消元给出的次数因子至少为一。 -/
theorem addLtCard (t : ℕ) : 324 ≤ candidateOrder t ^ 2 ∧
    sm26 (lastWittIndex 3 (eliminationScale t)) * eliminationScale t ≤ totalDegreeNatDegree (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)) ∧
    totalDegreeNatDegree (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)) ≤ submodMaxBeta_4 (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)) ∧
    1 ≤ submodMaxBeta_4 (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)) ∧
    20 * candidateOrder t ^ 2 * submodMaxBeta_4 (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)) ≤ coverDegree t := by
  refine ⟨Nat.pow_le_pow_left (show 18 ≤ candidateOrder t by unfold candidateOrder maxCandidateOrder; omega) 2,
    Nat.mul_le_mul (Nat.le_mul_of_pos_left _ two_pos) (Nat.le_add_right _ _), Nat.le_mul_of_pos_left _ (Nat.succ_pos _),
    ?_, Nat.le_add_right _ _⟩
  unfold submodMaxBeta_4 totalDegreeNatDegree sm26 eliminationLoss
  exact Nat.succ_le_of_lt (by positivity)

/-- 展开次数公式并舍去非负项，保留 20r² 的下界。 -/
theorem twentySquaresLeDegree (t : ℕ) : 20 * candidateOrder t ^ 2 ≤ coverDegree t :=
  (Nat.le_mul_of_pos_right _ (addLtCard t).2.2.2.1).trans (addLtCard t).2.2.2.2

/-- 由前两条尺度估计，把各坐标的权限制在总次数上界以内。 -/
theorem heightWeightBounds (t : ℕ) (q : CoverVariable (candidateOrder t)) : 0 < heightWeight (candidateOrder t) q ∧ heightWeight (candidateOrder t) q ≤ coverDegree t := by
  have h₁ := heightWeightPos q
  have h₂ := twentySquaresLeDegree t
  have h₃ := (addLtCard t).1
  omega

/-- 消元产生的公共幂次不超过总次数上界。 -/
theorem commonPowerLeDegree (t : ℕ) : submodMaxBeta_4 (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)) ≤ coverDegree t :=
  (Nat.le_mul_of_pos_left _ (by have := (addLtCard t).1; omega)).trans (addLtCard t).2.2.2.2

/-- 由可提取幂次的定义与分解指数上界，验证其符合总次数限制。 -/
theorem subBound_2 (t : ℕ) (f : FactorIndex (candidateOrder t)) : f.extractedPower (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)) ≤ coverDegree t := by
  obtain ⟨-, h₁, h₂, -, h₃⟩ := addLtCard t
  refine ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans
    (Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (exponentLeSquare f)))))).trans (le_trans ?_ h₃)
  rw [mul_left_comm]
  exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by norm_num)) (h₁.trans h₂)

/-- 单项式至多有一个非零系数，只需检查它的给定系数。 -/
private theorem monomialLeOne_2 {ι : Type} (s a : ι →₀ ℕ) {c : ℤ} (hc : |c| ≤ 1) : |(monomial s c).coeff a| ≤ 1 := by
  classical
  rw [coeff_monomial]
  split_ifs
  · exact hc
  · simp

/-- 变量的幂是加权齐次式，次数和系数均满足规定的限制。 -/
theorem isFormGtEval_3 (t : ℕ) (q : CoverVariable (candidateOrder t)) {n : ℕ} (hn : n ≤ coverDegree t) :
    IsForm (coverDegree t) (heightWeight (candidateOrder t)) (X q ^ n) (n * heightWeight (candidateOrder t) q) := by
  refine ⟨(totalDegree_X_pow q n).trans_le hn, fun a => ?_, (isWeightedHomogeneous_X ℤ _ q).pow n, ?_⟩
  · rw [X_pow_eq_monomial]
    exact (monomialLeOne_2 _ a (by simp)).trans (one_le_pow₀ one_le_two)
  · rw [sq]
    exact Nat.mul_le_mul hn (heightWeightBounds t q).2

/-- 按分解指数核对关系两侧的权，并对关系式各单项式估计次数及系数。 -/
theorem isFormExpBound (t : ℕ) (f : FactorIndex (candidateOrder t)) :
    IsForm (coverDegree t) (heightWeight (candidateOrder t)) f.factorizationRelation (f.heightWeight 2 + 1) := by
  have h₁ := twentySquaresLeDegree t
  have h₂ := (addLtCard t).1
  have h₃ := exponentLeSquare f
  have h₄ : f.heightWeight 2 ≤ 12 * candidateOrder t ^ 2 + 9 := (heightWeightPos (.inr (f, 2))).2
  have hw : f.e * f.heightWeight 0 + f.heightWeight 1 = f.heightWeight 2 + 1 := by
    obtain ⟨j, _ | i⟩ := f
    · show candidateOrder t * 1 + 2 = candidateOrder t + 1 + 1
      omega
    · show (i + 1 : ℕ) * 4 + (8 * (i + 1 : ℕ) + 9) = 12 * (i + 1 : ℕ) + 8 + 1
      omega
  have hrel : f.factorizationRelation = monomial (Finsupp.single (.inr (f, 2)) 1 + Finsupp.single (.inl 1) 1) 1 +
      monomial (Finsupp.single (.inr (f, 2)) 1 + Finsupp.single (.inl 0) 1) (-down f.1) +
      monomial (Finsupp.single (.inr (f, 0)) f.e + Finsupp.single (.inr (f, 1)) 1) (-1) := by
    simp only [FactorIndex.factorizationRelation, linearFormValue, monomial_single_add, ← C_mul_X_pow_eq_monomial, map_neg, map_one, eq_intCast,
      Int.cast_one]
    ring
  have oneLeExpExp : |-down f.1| ≤ 1 := by
    generalize f.1 = j
    fin_cases j <;> simp [down]
  have hdegAux : ∀ (x y : CoverVariable (candidateOrder t)) (i : ℕ) (c : ℤ), i + 1 ≤ coverDegree t →
      (monomial (Finsupp.single x i + Finsupp.single y 1) c).totalDegree ≤ coverDegree t := fun x y i c h =>
    (totalDegree_monomial_le _ _).trans (by
      rw [Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl, Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      exact h)
  have hhom : ∀ (x y : CoverVariable (candidateOrder t)) (i : ℕ) (c : ℤ), i * heightWeight (candidateOrder t) x + heightWeight (candidateOrder t) y = f.heightWeight 2 + 1 →
      (monomial (Finsupp.single x i + Finsupp.single y 1) c).IsWeightedHomogeneous (heightWeight (candidateOrder t)) (f.heightWeight 2 + 1) :=
    fun x y i c h => isWeightedHomogeneous_monomial _ _ _ (by
      rw [map_add, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, one_smul, h])
  rw [hrel]
  refine ⟨(totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans
      (max_le (hdegAux _ _ _ _ (by omega)) (hdegAux _ _ _ _ (by omega)))) (hdegAux _ _ _ _ (by omega))), fun a => ?_,
    ((hhom _ _ _ _ (by rw [one_mul]; rfl)).add (hhom _ _ _ _ (by rw [one_mul]; rfl))).add (hhom _ _ _ _ hw),
    le_trans (by omega) (Nat.le_self_pow two_ne_zero _)⟩
  rw [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply]
  refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add (monomialLeOne_2 _ a (by simp))
    (monomialLeOne_2 _ a oneLeExpExp)) (monomialLeOne_2 _ a (by simp))).trans ?_)
  exact le_trans (by norm_num) (pow_le_pow_right₀ one_le_two (show 2 ≤ coverDegree t by omega))

end Arithmetic.Flat.One.CoverWeights
end
end

section -- P.M69458
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.One.LocalErrors
open NumberField modularCard Arithmetic.AllDegreesForm Module Arithmetic.BinaryForms Arithmetic.BinaryForms.MonicCond

/-- 自然数截断减法的结果转到实数后，不小于相应实数的差。 -/
private theorem subBound_84 (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rw [sub_le_iff_le_add]
  exact_mod_cast le_tsub_add

/-- 去掉截断得到可提取幂次的下界，舍去减项则给出上界。 -/
private theorem submodLeMvPoly {r : ℕ} (f : FactorIndex r) (s l m : ℕ) :
    (sm26 m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e) - (f.e + (m + 1)) ≤ f.extractedPower s l m ∧
      (f.extractedPower s l m : ℝ) ≤ sm26 m * (f.e * l) := by
  constructor
  · have h₁ := subBound_84 (sm26 m * ((f.e - 1) * l - s * f.e)) (f.e + m + 1)
    have h₂ := subBound_84 ((f.e - 1) * l) (s * f.e)
    have h₃ := mul_le_mul_of_nonneg_right (subBound_84 f.e 1) (Nat.cast_nonneg (α := ℝ) l)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one] at h₁
    rw [Nat.cast_mul, Nat.cast_mul] at h₂
    rw [Nat.cast_one] at h₃
    have h₄ := mul_le_mul_of_nonneg_left ((sub_le_sub_right h₃ ((s : ℝ) * f.e)).trans h₂) (Nat.cast_nonneg (α := ℝ) (sm26 m))
    unfold FactorIndex.extractedPower
    linarith
  · exact_mod_cast (Nat.sub_le _ _).trans
      (Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))))

/-- 每个分解指数都是正整数。 -/
private theorem oneBound_16 {r : ℕ} (hr : 1 ≤ r) (f : FactorIndex r) : 1 ≤ f.e := by
  obtain ⟨j, _ | i⟩ := f
  · exact hr
  · exact Nat.le_add_left _ _

/-- 重数 o 至少为 r² 时，用 ry ≤ o ≤ ry+r 估计整除取商的损失，保留 T(l−228)o 的贡献。 -/
private theorem mulBoundAux_376 {T r l n o y g : ℝ} (hn : 0 ≤ n) (hT : n + 1 ≤ T) (hr : 1 ≤ r) (hl₀ : 0 ≤ l) (hl : l ≤ 83 * r)
    (hy : 0 ≤ y) (h₁ : r * y ≤ o) (h₂ : o ≤ r * y + r) (h₃ : r ^ 2 ≤ o) (hg : T * ((r - 1) * l - 61 * r) - (r + n) ≤ g) :
    T * (l - 228) * o ≤ g * y := by
  have hyo : y ≤ o := by nlinarith
  have a₁ : l * o ≤ l * (r * y) + 83 * o := by nlinarith [mul_le_mul_of_nonneg_left h₂ hl₀]
  have a₂ : l * y ≤ 83 * o := by nlinarith [mul_le_mul_of_nonneg_right hl hy]
  have a₃ : (r + n) * y ≤ T * o := by nlinarith [mul_le_mul_of_nonneg_left hyo hn, mul_le_mul_of_nonneg_right hT (hy.trans hyo)]
  have a₄ : T * ((l - 227) * o) ≤ T * (((r - 1) * l - 61 * r) * y) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hg hy]

/-- 小重数直接用 o 作指数，所获下界比 T(l−228)o 至多少 Tl。 -/
private theorem mulLeG_2 {T l n o g : ℝ} (hn : 0 ≤ n) (hT : n + 1 ≤ T) (ho : 1 ≤ o)
    (hg : T * ((o - 1) * l - 61 * o) - (o + n) ≤ g) : T * (l - 228) * o - T * l ≤ g := by
  have a₁ := mul_le_mul_of_nonneg_right hT (zero_le_one.trans ho)
  have a₂ := mul_le_mul_of_nonneg_left ho hn
  linarith

/-- 在无穷位把对数差乘以消失阶除以 r，给出扣除逼近损失后的下界和绝对值上界。 -/
private theorem mulLeAdd_74 {T r l n g x C : ℝ} (hn : 0 ≤ n) (hT : n + 1 ≤ T) (hr : 1 ≤ r) (hl₀ : 228 ≤ l)
    (hl : l ≤ 83 * r) (hx : 0 ≤ x) (hC : 0 ≤ C) (lo : T * ((r - 1) * l - 61 * r) - (r + n) ≤ g) (hi : g ≤ T * (r * l)) :
    T * (l - 228) * x - 2 * r * C ≤ g * x / r - 2 * r * C ∧ |g * x / r - 2 * r * C| ≤ T * l * x + 2 * r * C := by
  have r₀ : 0 < r := by linarith
  have T₀ : 0 ≤ T := by linarith
  have a₁ : T * (l - 228) * x ≤ g * x / r := by
    rw [le_div_iff₀ r₀, mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ hx
    linarith [mul_le_mul_of_nonneg_right hT r₀.le, mul_le_mul_of_nonneg_left hl T₀, mul_le_mul_of_nonneg_left hr hn]
  have a₂ : g * x / r ≤ T * l * x := by
    rw [div_le_iff₀ r₀, mul_right_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) hx
  have a₃ : 0 ≤ T * (l - 228) * x := mul_nonneg (mul_nonneg T₀ (by linarith)) hx
  have a₄ : 0 ≤ r * C := by positivity
  exact ⟨by linarith, abs_le.2 ⟨by linarith, by linarith⟩⟩

/-- 利用 k ≥ 20r²C，把无穷位误差控制在 kθ 以内。 -/
private theorem cardLePow {T r l n C k θ : ℝ} (hT : 0 ≤ T) (hr : 1 ≤ r) (hl : 0 ≤ l) (hn : 1 ≤ n)
    (hC : C = T * (n * (2 * (l + 61)))) (hk : 20 * r ^ 2 * C ≤ k) (hθ : 1 ≤ θ) : T * l * (3 * θ) + 2 * r * C ≤ k * θ := by
  have c₁ : T * l ≤ C := hC ▸ mul_le_mul_of_nonneg_left (by nlinarith) hT
  have c₀ : 0 ≤ C := (mul_nonneg hT hl).trans c₁
  have c₂ := mul_le_mul_of_nonneg_right (show 3 + 2 * r ≤ 20 * r ^ 2 by nlinarith) c₀
  linarith [mul_le_mul_of_nonneg_right (c₂.trans hk) (zero_le_one.trans hθ),
    mul_le_mul_of_nonneg_right c₁ (zero_le_one.trans hθ), mul_le_mul_of_nonneg_left hθ (show 0 ≤ r * C by positivity)]

/-- 取 r=18u、l=1488u，用根基上界 (1−1/u)h 和高度门槛抵消各处的误差。 -/
private theorem powLeAdd {u r l n h ν N L : ℝ} (hu : 1 ≤ u) (hr : r = 18 * u) (hl : l = 1488 * u) (hn : 0 ≤ n)
    (hL : 4 * L ≤ ν) (hν : r ≤ ν) (size : r * (r ^ 2 + n) * ν ≤ h) (hN : N ≤ (1 - 1 / u) * h) :
    (2 * (l + 61) + 1) * (h + ν) ≤
      (l - 228) * (3 * h - 20) - l * N - (n * (2 * (l + 61)) + l * r ^ 2) * L - 2 * r * (n * (2 * (l + 61))) := by
  have r₀ : 18 ≤ r := by linarith
  have mes22 : 0 ≤ ν := by linarith
  have l₁ : l + 61 ≤ 87 * r := by linarith
  have b₀ : 0 ≤ r * n * ν := by positivity
  have b₁ : 0 ≤ r ^ 3 * ν := by positivity
  have b₂ : r ^ 3 * ν + r * n * ν ≤ h := by linarith
  have a₁ : l * N ≤ (l - 1488) * h := by
    have : l * ((1 - 1 / u) * h) = (l - 1488) * h := by
      rw [hl]
      field_simp
    exact (mul_le_mul_of_nonneg_left hN (by linarith)).trans this.le
  have a₂ : (n * (2 * (l + 61)) + l * r ^ 2) * L ≤ 44 * h := by
    have c₁ : n * (2 * (l + 61)) + l * r ^ 2 ≤ 174 * (r * n) + 87 * r ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left l₁ hn, mul_le_mul_of_nonneg_right (show l ≤ 87 * r by linarith) (sq_nonneg r)]
    have c₀ : 0 ≤ n * (2 * (l + 61)) + l * r ^ 2 := by
      have : 0 ≤ l := by linarith
      positivity
    have c₂ := mul_le_mul_of_nonneg_left (show L ≤ ν / 4 by linarith) c₀
    have c₃ := mul_le_mul_of_nonneg_right c₁ (show 0 ≤ ν / 4 by linarith)
    linarith
  have a₃ : 2 * r * (n * (2 * (l + 61))) ≤ 348 * h := by
    have c₁ := mul_le_mul_of_nonneg_left (show l + 61 ≤ 87 * ν by linarith) (show 0 ≤ r * n by positivity)
    linarith
  have a₄ : 324 * (r * ν) ≤ h := by
    have c₁ := mul_le_mul_of_nonneg_right (show 324 ≤ r ^ 2 by nlinarith) (show 0 ≤ r * ν by positivity)
    linarith
  have a₅ : (2 * (l + 61) + 1) * ν ≤ 175 * (r * ν) := by
    have c₁ := mul_le_mul_of_nonneg_right (show 2 * (l + 61) + 1 ≤ 175 * r by linarith) mes22
    linarith
  have a₆ : 18 * r ≤ r * ν := by nlinarith
  linarith

/-- 由截断长度的幂次公式，证明局部高度门槛中的对数因子至少为 r。 -/
theorem logFinrankBound_4 (t : ℕ) (F : Type) [Field F] [NumberField F] : (candidateOrder t : ℝ) ≤ logFinrank_4 (truncationLength t) F := by
  have h₁ : candidateOrder t ≤ truncationLength t := by
    have := Nat.lt_pow_self (n := (eliminationScale t + firstLoss 3 + 1) / 2) (show 1 < 4 by norm_num)
    have hl : eliminationScale t = 1488 * (t + 1) := by
      show 6 * (t + 1) * (3 + 1) * (61 + 1) = _
      ring
    unfold truncationLength lastWittIndex candidateOrder maxCandidateOrder
    omega
  have h₂ : (candidateOrder t : ℝ) ≤ (truncationLength t : ℝ) ^ 3 := by exact_mod_cast h₁.trans (Nat.le_self_pow three_ne_zero _)
  have h₃ : 0 ≤ logRootDiscr F := div_nonneg (by rw [Real.log_abs]; exact Real.log_intCast_nonneg _) (Nat.cast_nonneg _)
  have h₄ := Real.log_natCast_nonneg (finrank ℚ F)
  have h₅ : (0 : ℝ) ≤ (truncationLength t : ℝ) ^ 3 := by positivity
  have h₆ : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscr F := by nlinarith
  unfold logFinrank_4
  nlinarith [mul_le_mul_of_nonneg_left h₆ h₅]

/-- 对有限位按重数分类求和，加上无穷位按实、复重数加权的贡献，再以整体高度、根基和 Δ 的对数大小代入。 -/
theorem sumLocalErrors {P Q : Type} [Fintype Q] (t : ℕ) {S₀ S : Finset P} (sub : S ⊆ S₀) (o δ y : P → ℕ)
    (cls : P → FactorIndex (candidateOrder t)) (μ : P → ℝ) (j : Q → Fin 3) (mult hMax3 : Q → ℝ) {d h ν N L : ℝ} (hμ : ∀ v, 0 ≤ μ v)
    (hmult : ∀ v, 0 ≤ mult v) (hd : ∑ v, mult v = d) (hAddBound_28 : ∀ v, 0 ≤ hMax3 v)
    (comapBd : ∀ v ∈ S, (cls v).e = o v ∧ y v = 1 ∨ (cls v).e = candidateOrder t ∧ y v = o v / candidateOrder t ∧ candidateOrder t ^ 2 ≤ o v)
    (dropped : ∀ v ∈ S₀, v ∉ S → o v ≤ candidateOrder t ^ 2 * δ v)
    (lower : d * (3 * h - 20) ≤ ∑ v ∈ S₀, o v * μ v + ∑ v, mult v * hMax3 v)
    (upper : ∑ v ∈ S₀, o v * μ v + ∑ v, mult v * hMax3 v ≤ d * (3 * (h + ν)))
    (idealMem : ∑ v ∈ S₀, μ v ≤ d * N) (aevalDistinct : ∑ v ∈ S₀, δ v * μ v ≤ d * L) (hL : 4 * L ≤ ν) (hν : (candidateOrder t : ℝ) ≤ ν)
    (size : thresholdMultiplier t * ν ≤ h) (hN : N ≤ (1 - 1 / (t + 1)) * h) :
    let g : FactorIndex (candidateOrder t) → ℕ := fun f => f.extractedPower (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t))
    let C : ℕ := submodMaxBeta_4 (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t))
    let V : Q → ℝ := fun v => g (j v, none) * hMax3 v / candidateOrder t - 2 * candidateOrder t * C
    ∑ v ∈ S, ((g (cls v) * y v : ℕ) : ℝ) * μ v + ∑ v, mult v * |V v| ≤ d * ((coverDegree t : ℝ) ^ 3 * (h + ν)) ∧
      d * (((totalDegreeNatDegree (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)) : ℕ) + 4) * (h + ν)) ≤
        ∑ v ∈ S, (((g (cls v) * y v : ℕ) : ℝ) - (C * δ v : ℕ)) * μ v + ∑ v, mult v * V v := by
  classical
  intro g C V
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = t + 1 := ⟨_, rfl⟩
  have u₁ : 1 ≤ u := hu ▸ le_add_of_nonneg_left (Nat.cast_nonneg t)
  have r₁ : 1 ≤ candidateOrder t := by unfold candidateOrder maxCandidateOrder; omega
  have hr : (candidateOrder t : ℝ) = 18 * u := by rw [hu, candidateOrder, maxCandidateOrder]; push_cast; ring
  have hl : (eliminationScale t : ℝ) = 1488 * u := by
    rw [hu, show eliminationScale t = 6 * (t + 1) * (3 + 1) * (61 + 1) from rfl]; push_cast; ring
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (lastWittIndex 3 (eliminationScale t) : ℝ) + 1 := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = sm26 (lastWittIndex 3 (eliminationScale t)) := ⟨_, rfl⟩
  have n₁ : 1 ≤ n := hn ▸ le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hTEqSubmod : T = 8 * n ^ 2 := by rw [hT, hn, sm26]; push_cast; ring
  have T₁ : n + 1 ≤ T := by nlinarith
  have filterEmb : 4 ≤ T := by nlinarith
  have hs : ((eliminationLoss 3 : ℕ) : ℝ) = 61 := by rw [show eliminationLoss 3 = 61 from rfl]; norm_num
  have hD : ((totalDegreeNatDegree (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)) : ℕ) : ℝ) = T * (2 * (eliminationScale t + 61)) := by
    rw [totalDegreeNatDegree, hT, ← hs]; push_cast; ring
  have hC : (C : ℝ) = T * (n * (2 * (eliminationScale t + 61))) := by
    rw [show C = (lastWittIndex 3 (eliminationScale t) + 1) * totalDegreeNatDegree (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)) from rfl,
      Nat.cast_mul, hD, hn]
    push_cast; ring
  have hk : 20 * (candidateOrder t : ℝ) ^ 2 * C ≤ coverDegree t := by exact_mod_cast Nat.le_add_right _ _
  have infPlace41 : (thresholdMultiplier t : ℝ) = candidateOrder t * (candidateOrder t ^ 2 + n) := by rw [thresholdMultiplier, truncationLength, hn]; push_cast; ring
  have hg : ∀ f, T * (((f.e : ℝ) - 1) * eliminationScale t - 61 * f.e) - (f.e + n) ≤ g f ∧ (g f : ℝ) ≤ T * (f.e * eliminationScale t) :=
    fun f => by rw [hT, hn, ← hs]; exact submodLeMvPoly f _ _ _
  have hg' : ∀ v, T * (((candidateOrder t : ℝ) - 1) * eliminationScale t - 61 * candidateOrder t) - (candidateOrder t + n) ≤ g (j v, none) ∧
      (g (j v, none) : ℝ) ≤ T * (candidateOrder t * eliminationScale t) := fun v => hg (j v, none)
  have hV : ∀ v, V v = g (j v, none) * hMax3 v / candidateOrder t - 2 * candidateOrder t * C := fun _ => rfl
  have fin : ∀ v ∈ S, T * (eliminationScale t - 228) * o v - T * eliminationScale t ≤ ((g (cls v) * y v : ℕ) : ℝ) ∧
      ((g (cls v) * y v : ℕ) : ℝ) ≤ T * eliminationScale t * o v := fun v hvAux => by
    obtain ⟨lo, hi⟩ := hg (cls v)
    have l₀ : (0 : ℝ) ≤ T * eliminationScale t := by positivity
    rw [Nat.cast_mul]
    rcases comapBd v hvAux with ⟨he, hy⟩ | ⟨he, hy, ho⟩
    · have o₁ : (1 : ℝ) ≤ o v := by exact_mod_cast he ▸ oneBound_16 r₁ (cls v)
      rw [he] at lo hi
      rw [hy, Nat.cast_one, mul_one]
      exact ⟨mulLeG_2 (zero_le_one.trans n₁) T₁ o₁ lo, by linarith⟩
    · rw [he] at lo hi
      have a₁ : (candidateOrder t : ℝ) * y v ≤ o v := by exact_mod_cast hy ▸ Nat.mul_div_le _ _
      have a₂ : (o v : ℝ) ≤ candidateOrder t * y v + candidateOrder t := by
        exact_mod_cast hy ▸ (Nat.lt_mul_div_succ (o v) r₁).le.trans (Nat.mul_succ _ _).le
      have a₃ := mulBoundAux_376 (by linarith) T₁ (by linarith) (Nat.cast_nonneg _) (by linarith) (Nat.cast_nonneg _) a₁ a₂
        (by exact_mod_cast ho) lo
      have a₄ := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α := ℝ) (y v))
      have a₅ := mul_le_mul_of_nonneg_left a₁ l₀
      exact ⟨by linarith, by linarith⟩
  have drop : ∀ v ∈ S₀, v ∉ S → (o v : ℝ) ≤ candidateOrder t ^ 2 * δ v := fun v hvAux hv' => by exact_mod_cast dropped v hvAux hv'
  rw [hD]
  rw [infPlace41] at size
  rw [← hu] at hN
  simp only [Nat.cast_mul C]
  clear_value V C g
  -- 用 r 代表上式，随后只需处理这个新变量。
  generalize (candidateOrder t : ℝ) = r at hr hk hg' hV drop hν size
  generalize (eliminationScale t : ℝ) = l at hl hC hg' fin ⊢
  have r₀ : 0 < r := by linarith
  have l₀ : 228 ≤ l := by linarith
  have d₀ : 0 ≤ d := hd ▸ Finset.sum_nonneg fun v _ => hmult v
  have C₀ : (0 : ℝ) ≤ C := Nat.cast_nonneg _
  have periodPair_4 : 0 ≤ T * l := by positivity
  have inf : ∀ v, T * (l - 228) * hMax3 v - 2 * r * C ≤ V v ∧ |V v| ≤ T * l * hMax3 v + 2 * r * C := fun v =>
    hV v ▸ mulLeAdd_74 (zero_le_one.trans n₁) T₁ (by linarith) l₀ (by linarith) (hAddBound_28 v) C₀ (hg' v).1 (hg' v).2
  have mes22 : 0 ≤ ν := r₀.le.trans hν
  have h₀ : 0 ≤ h := le_trans (by positivity) size
  clear hg hg' hV hD infPlace41 hTEqSubmod hT hn hs hu
  constructor
  · have s₁ : ∑ v ∈ S, ((g (cls v) * y v : ℕ) : ℝ) * μ v ≤ T * l * ∑ v ∈ S₀, o v * μ v := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun v hvAux => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg sub fun v _ _ =>
        mul_nonneg periodPair_4 (mul_nonneg (Nat.cast_nonneg _) (hμ v)))
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (fin v hvAux).2 (hμ v)
    have s₂ : ∑ v, mult v * |V v| ≤ T * l * ∑ v, mult v * hMax3 v + 2 * r * C * d := by
      rw [← hd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => by linarith [mul_le_mul_of_nonneg_left (inf v).2 (hmult v)]
    have s₃ := mul_le_mul_of_nonneg_left upper periodPair_4
    have c₁ : (coverDegree t : ℝ) ≤ (coverDegree t : ℝ) ^ 3 := by exact_mod_cast Nat.le_self_pow three_ne_zero _
    have c₂ := cardLePow (θ := h + ν) (by linarith) (by linarith) (by linarith) n₁ hC (hk.trans c₁) (by linarith)
    linarith [mul_le_mul_of_nonneg_left c₂ d₀]
  · have α₀ : 0 ≤ T * (l - 228) := mul_nonneg (by linarith) (by linarith)
    have β₀ : 0 ≤ C + T * l * r ^ 2 := by positivity
    have s₁ : T * (l - 228) * ∑ v ∈ S₀, o v * μ v - T * l * ∑ v ∈ S₀, μ v - (C + T * l * r ^ 2) * ∑ v ∈ S₀, δ v * μ v ≤
        ∑ v ∈ S, (((g (cls v) * y v : ℕ) : ℝ) - C * δ v) * μ v := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_sdiff sub]
      refine (add_le_add (Finset.sum_nonpos fun v hvAux => ?_) (Finset.sum_le_sum fun v hvAux => ?_)).trans (zero_add _).le
      · obtain ⟨hvAux, hv'⟩ := Finset.mem_sdiff.1 hvAux
        have a₁ := mul_le_mul_of_nonneg_left (drop v hvAux hv') periodPair_4
        have a₂ : 0 ≤ T * o v := mul_nonneg (by linarith) (Nat.cast_nonneg _)
        have a₃ : (0 : ℝ) ≤ C * δ v := by positivity
        have a₄ : T * (l - 228) * o v - T * l - (C + T * l * r ^ 2) * δ v ≤ 0 := by linarith
        linarith [mul_nonpos_of_nonpos_of_nonneg a₄ (hμ v)]
      · have a₁ : 0 ≤ T * l * r ^ 2 * δ v * μ v := mul_nonneg (by positivity) (hμ v)
        linarith [mul_le_mul_of_nonneg_right (fin v hvAux).1 (hμ v)]
    have s₂ : T * (l - 228) * ∑ v, mult v * hMax3 v - 2 * r * C * d ≤ ∑ v, mult v * V v := by
      rw [← hd, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun v _ => by linarith [mul_le_mul_of_nonneg_left (inf v).1 (hmult v)]
    have s₃ := mul_le_mul_of_nonneg_left lower α₀
    have s₄ := mul_le_mul_of_nonneg_left idealMem periodPair_4
    have s₅ := mul_le_mul_of_nonneg_left aevalDistinct β₀
    have c₁ := mul_le_mul_of_nonneg_left (powLeAdd u₁ hr hl (by linarith) hL hν size hN) (show 0 ≤ T by linarith)
    have c₂ : (T * (2 * (l + 61)) + 4) * (h + ν) ≤
        T * (l - 228) * (3 * h - 20) - T * l * N - (C + T * l * r ^ 2) * L - 2 * r * C := by
      rw [hC]
      linarith [mul_le_mul_of_nonneg_right filterEmb (show 0 ≤ h + ν by linarith)]
    linarith [mul_le_mul_of_nonneg_left c₂ d₀]

end Arithmetic.Flat.One.LocalErrors
end
end

section -- P.M14462
open scoped BigOperators
open Classical
noncomputable section
namespace Arithmetic.Flat.One
open APF APF.PPM.WCP MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain
open Arithmetic.BinaryForms Arithmetic.BinaryForms.MonicCond
open APF.ResGeo (PFC)

namespace CoverConstruction
variable {F : Type} [Field F] [NumberField F]

/-- 记 o 为一次型的正重数，δ 为 Δ 的重数。以 r² 为界，规定可直接处理的两种情形。 -/
def AdmissibleMultiplicity (r o δ : ℕ) : Prop := 0 < o ∧ ((r ^ 2 ≤ o ∧ r * δ ≤ o) ∨ (o < r ^ 2 ∧ δ ≤ 1))

/-- 小重数直接作为分解指数，大重数改用 r。 -/
def chosenExponent (r o : ℕ) : ℕ := if o < r ^ 2 then o else r

/-- 小重数时令辅助重数为一，大重数时取 o 除以 r 的整数商。 -/
def auxiliaryMultiplicity (r o : ℕ) : ℕ := if o < r ^ 2 then 1 else o / r

/-- 把选出的分解指数减一，写成有限位指标集中的元素。 -/
def chosenFactor (r : ℕ) (hr : 1 ≤ r) (j : Fin 3) (o : ℕ) : FactorIndex r :=
  (j, some ⟨min (chosenExponent r o - 1) (r ^ 2 - 1), by have : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr; omega⟩)

/-- 当 o 为正且 r 至少为二时，有限指标截断不改变选定的指数。 -/
theorem chosenFactorExponent (r : ℕ) (hr : 2 ≤ r) (j : Fin 3) {o : ℕ} (ho : 0 < o) : (chosenFactor r (by omega) j o).e = chosenExponent r o := by
  have h1 : r ≤ r ^ 2 := by nlinarith
  simp only [chosenFactor, FactorIndex.e, Option.elim, chosenExponent]
  split_ifs with h <;> omega

/-- 分情况核对辅助重数 y 为正且不小于 δ，分解指数与 y 的乘积至多为 o。 -/
theorem auxiliaryMultiplicityBounds {r o δ : ℕ} (hr : 2 ≤ r) (h : AdmissibleMultiplicity r o δ) :
    0 < auxiliaryMultiplicity r o ∧ δ ≤ auxiliaryMultiplicity r o ∧ chosenExponent r o * auxiliaryMultiplicity r o ≤ o := by
  have h1 : r ≤ r ^ 2 := by nlinarith
  obtain ⟨h0, h⟩ := h
  simp only [auxiliaryMultiplicity, chosenExponent]
  split_ifs with ho
  · refine ⟨one_pos, ?_, by omega⟩
    rcases h with h | h
    · omega
    · exact h.2
  · rcases h with h | h
    · refine ⟨Nat.div_pos (by omega) (by omega), (Nat.le_div_iff_mul_le (by omega)).2 (by linarith [h.2]),
        Nat.mul_div_le o r⟩
    · omega

/-- 利用放大因子至少为八，得到选择基本整坐标所需的高度下界。 -/
theorem heightForCoordinates {x : F} {t : ℕ} (hsize : (thresholdMultiplier t : ℝ) * logFinrank_4 (truncationLength t) F ≤ AbcStatement.ht x)
    (hOrderBd : 40 ≤ logFinrank_4 (truncationLength t) F) : 8 * logFinrank_4 (truncationLength t) F ≤ AbcStatement.ht x := by
  have : (8 : ℝ) ≤ thresholdMultiplier t := by
    have : 8 ≤ thresholdMultiplier t := by
      simp only [thresholdMultiplier, candidateOrder, maxCandidateOrder]; nlinarith [Nat.zero_le (truncationLength t)]
    exact_mod_cast this
  nlinarith

/-- 由高度门槛推出 4r ≤ θ，允许使用无穷位的分解。 -/
theorem heightForInfinitePlaces {x : F} {t : ℕ} (hsize : (thresholdMultiplier t : ℝ) * logFinrank_4 (truncationLength t) F ≤ AbcStatement.ht x)
    (hOrderBd : 40 ≤ logFinrank_4 (truncationLength t) F) : 4 * (candidateOrder t : ℝ) ≤ AbcStatement.ht x + logFinrank_4 (truncationLength t) F := by
  have : (candidateOrder t : ℝ) ≤ thresholdMultiplier t := by
    have : candidateOrder t ≤ thresholdMultiplier t := by
      have hm1 : 1 ≤ candidateOrder t := by unfold candidateOrder maxCandidateOrder; omega
      have h2 : 1 ≤ candidateOrder t ^ 2 + truncationLength t := by nlinarith
      simp only [thresholdMultiplier]
      calc candidateOrder t = candidateOrder t * 1 := (mul_one _).symm
        _ ≤ candidateOrder t * (candidateOrder t ^ 2 + truncationLength t) := Nat.mul_le_mul_left _ h2
    exact_mod_cast this
  have hm : (0 : ℝ) ≤ candidateOrder t := Nat.cast_nonneg _
  nlinarith

/-- 两个原变量嵌入扩张系统后，维特坐标中的代入与重命名可交换。 -/
theorem renameEqGrpOver {ι : Type} (p : ℕ) [Fact p.Prime] (m : ℕ)
    (hDepPos_3 : ∀ k : Fin 2, depA 2 (m + 1) k = (fun _ : Fin 2 ⊕ ι => m + 1) (Sum.inl k)) (h : MvPolynomial (Fin 2) (PFC p)) :
    rename (APF.PPM.WCP.SigDep.elimInrDep2 Sum.inl hDepPos_3) (grpOver p (depA 2 (m + 1)) (PFC p) h) =
      grpOver p (fun _ : Fin 2 ⊕ ι => m + 1) (PFC p) (rename Sum.inl h) := by
  have key : (rename (APF.PPM.WCP.SigDep.elimInrDep2 Sum.inl hDepPos_3)).comp (grpOver p (depA 2 (m + 1)) (PFC p)) =
      (grpOver p (fun _ : Fin 2 ⊕ ι => m + 1) (PFC p)).comp (rename Sum.inl) := by
    refine MvPolynomial.algHom_ext fun y => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, grpOver, grpOver, aeval_X, aeval_X, map_pow,
      ← APF.PPM.WCP.SigDep.wittEqEval (p := p) (K := PFC p) (dep := fun _ : Fin 2 ⊕ ι => m + 1)
        (natural37 := depA 2 (m + 1)) (φ := Sum.inl) hDepPos_3 y, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key h

/-- 用乘积的高度界归纳控制整元的 n 次幂。 -/
theorem localHeightPow (x : 𝓞 F) (n : ℕ) : varLocalHeight (x ^ n) ≤ n * varLocalHeight x := by
  induction n with
  | zero => simp [varLocalHeight, house_eq_sup']
  | succ n ih =>
    rw [pow_succ]; push_cast
    linarith [(FpDual.arithmeticAllDegreesForm_7 F (x ^ n) x).1]

/-- 两个非零整元相乘时，相应素理想的重数相加。 -/
theorem orderEq_2 (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    valIdL v (x * y) = valIdL v x + valIdL v y := by
  unfold valIdL
  rw [← Ideal.span_singleton_mul_span_singleton]
  refine multiplicity_mul (Ideal.prime_of_isPrime v.ne_bot v.isPrime) ?_
  refine FiniteMultiplicity.of_not_isUnit ?_ ?_
  · rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  · rw [Ideal.span_singleton_mul_span_singleton, Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hx hy

/-- 单位主理想中每个素理想的重数均为零。 -/
theorem valuationEqIffExp (v : HeightOneSpectrum (𝓞 F)) : valIdL v (1 : 𝓞 F) = 0 := by
  unfold valIdL; rw [Ideal.span_singleton_one]
  have hnuImpl : ¬IsUnit v.asIdeal := by rw [Ideal.isUnit_iff]; exact v.isPrime.ne_top
  exact (multiplicity_eq_zero (FiniteMultiplicity.of_not_isUnit hnuImpl (by rw [Ideal.zero_eq_bot]; exact top_ne_bot))).2
    fun h => v.isPrime.ne_top (top_le_iff.1 (Ideal.le_of_dvd h))

/-- 由重数可加性计算非零整元的 n 次幂的重数。 -/
theorem orderEq_3 (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} (hx : x ≠ 0) (n : ℕ) : valIdL v (x ^ n) = n * valIdL v x := by
  induction n with
  | zero => simp [valuationEqIffExp]
  | succ n ih => rw [pow_succ, orderEq_2 v (pow_ne_zero _ hx) hx, ih]; ring

/-- 将重数下界改写为对指定素理想幂的归属。 -/
theorem xMemAsIdeal (v : HeightOneSpectrum (𝓞 F)) {x : 𝓞 F} {n : ℕ} (h : n ≤ valIdL v x) : x ∈ v.asIdeal ^ n := by
  rw [← Ideal.dvd_span_singleton]; exact pow_dvd_of_le_multiplicity h

/-- 非零整元的无穷位绝对值严格为正。 -/
theorem valuePos_54 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (by exact_mod_cast hx)

/-- 无穷位的对数由整元的共轭高度控制。 -/
theorem logBound_611 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : Real.log (v (x : F)) ≤ varLocalHeight x :=
  (Real.log_le_iff_le_exp (valuePos_54 hx v)).2 (Arithmetic.AllDegreesForm.FpDual.Data.NumFieldLogCond_4.expBound_26 v x)

/-- 非零素理想的绝对范数是正整数，故其对数非负。 -/
theorem ordNonneg (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ eNNRealLeMetric v := by
  have hvAux : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hvAux)

/-- 由域次数至少为一且对数根判别式非负，得到逼近常数至少为二。 -/
theorem unfoldFinrankLe : 2 ≤ finrankExp F := by
  unfold finrankExp
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (logRootDiscr F) := Real.one_le_exp (valueNonneg_11 F)
  have hd2Impl : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith

/-- 把两个辅助整元的对数界分别乘以相应幂次，再取指数，得到消失问题所需的乘法不等式。 -/
theorem archimedeanPowerBound {absZero absTwo lv θ R G secondPower : ℝ} (hAbsZeroPos : 0 < absZero) (hAbsTwoPos : 0 < absTwo) (hR : 0 < R) (hG : 0 ≤ G) (hCr : 0 ≤ secondPower)
    (h1 : R * Real.log absZero ≤ (R - 1) * θ + Real.log lv) (h2 : (R + 1) * θ - 2 * R ≤ Real.log absTwo) (n k : ℕ)
    (hn : (n : ℝ) = G) (hk : (k : ℝ) = secondPower) :
    absZero ^ n * Real.exp (G * (θ - Real.log lv) / R - 2 * R * secondPower + secondPower * (R + 1) * θ) ≤ absTwo ^ k * Real.exp (G * θ) := by
  have key1Impl : G * Real.log absZero ≤ G * (((R - 1) * θ + Real.log lv) / R) :=
    mul_le_mul_of_nonneg_left ((le_div_iff₀ hR).2 (by linarith)) hG
  have key2Impl : G * (((R - 1) * θ + Real.log lv) / R) + G * (θ - Real.log lv) / R = G * θ := by
    field_simp; ring
  have hLogTwo : secondPower * ((R + 1) * θ - 2 * R) ≤ secondPower * Real.log absTwo := mul_le_mul_of_nonneg_left h2 hCr
  have e1 : absZero ^ n = Real.exp (n * Real.log absZero) := by rw [Real.exp_nat_mul, Real.exp_log hAbsZeroPos]
  have e2 : absTwo ^ k = Real.exp (k * Real.log absTwo) := by rw [Real.exp_nat_mul, Real.exp_log hAbsTwoPos]
  rw [e1, e2, ← Real.exp_add, ← Real.exp_add, hn, hk]
  exact Real.exp_le_exp.2 (by linarith)

/-- 对三个一次型应用消元，在每个大素数处提取非零齐次二元型。扩充变量后再核对其像所属的子模。 -/
theorem existsHomogeneousForm {t : ℕ} (hCE : FactorExtraction) (mvPolyAux_1030 : IhCasesCond 3 (eliminationLoss 3) (lastWittIndex 3) (characteristicBound 3))
    (c : UniformlyEncardCond F (truncationLength t) (coverDegree t) (CoverVariable (candidateOrder t)) (FactorIndex (candidateOrder t)) (FactorIndex (candidateOrder t)) Unit)
    (hρ : c.ρ = FactorIndex.factorizationRelation) (hw : c.w = heightWeight (candidateOrder t))
    (hΛ : ∀ f, c.Λ f = X (.inr (f, 2)) ^ submodMaxBeta_4 (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)))
    (hlam : ∀ f, c.lam f = submodMaxBeta_4 (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)) * f.heightWeight 2)
    (hμ : ∀ f, c.μ f = fun _ => X (.inr (f, 0)) ^ f.extractedPower (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)))
    (hmuImpl : ∀ f, c.mu f = fun _ => f.extractedPower (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)) * f.heightWeight 0)
    (hUseEqUniv : ∀ f, c.use f = Finset.univ) (hE : c.E = totalDegreeNatDegree (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t))) :
    ∀ (p : ℕ) [Fact p.Prime], coverDegree t < p →
      ∃ (h : MvPolynomial (Fin 2) (PFC p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ coverDegree t ∧
        grpOver p (fun _ : CoverVariable (candidateOrder t) => truncationLength t) (PFC p) (rename .inl h) ∈
          Submodule.span (PFC p) {P | c.ClassesCond p P} * smDep p _ (PFC p) 1 (coverDegree t) := by
  intro p _ hp
  have hr1 : 1 ≤ (candidateOrder t) := by unfold candidateOrder maxCandidateOrder; omega
  obtain ⟨hn1, -, hn3, hLeTrans, hPowEqLeTrans_12⟩ := CoverWeights.addLtCard t
  have hcd : characteristicBound 3 (eliminationScale t) ≤ coverDegree t := Nat.le_add_left _ _
  have hsq := CoverWeights.twentySquaresLeDegree t
  have hPowEqMulLeMulOfNonnegLeft_11 : (candidateOrder t) ^ 2 < p := by omega
  have hMem_37 : characteristicBound 3 (eliminationScale t) < p := by omega
  have hbal : ((totalDegreeNatDegree (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)) : ℕ) : ℝ) ≤ coverDegree t := by
    exact_mod_cast hn3.trans (CoverWeights.commonPowerLeDegree t)
  have hk : 4 * ((candidateOrder t) ^ 2 + 2) * submodMaxBeta_4 (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)) + 1 ≤ coverDegree t := by
    generalize submodMaxBeta_4 (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)) = C at hLeTrans hPowEqLeTrans_12 ⊢
    generalize candidateOrder t ^ 2 = R2A at hn1 hPowEqLeTrans_12 ⊢
    generalize coverDegree t = k at hPowEqLeTrans_12 ⊢
    nlinarith
  have hinj : Function.Injective (fun v : Fin 3 => ((down v : WittVectorSubfieldCarrier p)).coeff 0) := by
    have hp3 : 3 ≤ p := by omega
    have hc : ∀ z : ℤ, ((z : WittVectorSubfieldCarrier p)).coeff 0 = (z : PFC p) := fun z =>
      map_intCast (WittVector.constantCoeff (p := p) (R := PFC p)) z
    have h2 : (2 : PFC p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : PFC p) = 0 := by exact_mod_cast h
      rw [CharP.cast_eq_zero_iff (PFC p) p] at h'
      have := Nat.le_of_dvd two_pos h'; omega
    intro i j hij
    simp only [hc] at hij
    fin_cases i <;> fin_cases j <;> simp [down] at hij ⊢ <;>
      first | (apply h2; linear_combination hij) | (apply h2; linear_combination -hij)
  obtain ⟨h, δ, listHeightLog, hhom, hδ, hmem⟩ := mvPolyAux_1030 (eliminationScale t) p (PFC p) (fun j => (down j : WittVectorSubfieldCarrier p)) ((candidateOrder t) ^ 2) hinj hPowEqMulLeMulOfNonnegLeft_11 hMem_37
  refine ⟨h, δ, listHeightLog, hhom, hδ.trans hcd, ?_⟩
  have hDepPos_3 : ∀ k : Fin 2, depA 2 ((lastWittIndex 3 (eliminationScale t)) + 1) k = (fun _ : CoverVariable (candidateOrder t) => (lastWittIndex 3 (eliminationScale t)) + 1) (Sum.inl k) := fun _ => rfl
  have huvAux : ev (PFC p) (depA 2 ((lastWittIndex 3 (eliminationScale t)) + 1)) (fun i => aevalId p (fun _ : CoverVariable (candidateOrder t) => (lastWittIndex 3 (eliminationScale t)) + 1) (PFC p) (.inl i)) =
      rename (APF.PPM.WCP.SigDep.elimInrDep2 Sum.inl hDepPos_3) :=
    APF.PPM.WCP.SigDep.evalEqRename (p := p) (K := PFC p) (dep := fun _ : CoverVariable (candidateOrder t) => (lastWittIndex 3 (eliminationScale t)) + 1)
      (natural37 := depA 2 ((lastWittIndex 3 (eliminationScale t)) + 1)) (φ := Sum.inl) hDepPos_3
  have ho : truncationLength t = lastWittIndex 3 (eliminationScale t) + 1 := rfl
  have hEq34 : grpOver p (fun _ : CoverVariable (candidateOrder t) => truncationLength t) (PFC p) (rename .inl h) =
      rename (APF.PPM.WCP.SigDep.elimInrDep2 Sum.inl hDepPos_3) (grpOver p (depA 2 ((lastWittIndex 3 (eliminationScale t)) + 1)) (PFC p) h) :=
    (renameEqGrpOver (ι := FactorIndex (candidateOrder t) × Fin 3) p (lastWittIndex 3 (eliminationScale t)) hDepPos_3 h).symm
  rw [hEq34]
  refine Submodule.span_induction (p := fun x _ => rename (APF.PPM.WCP.SigDep.elimInrDep2 Sum.inl hDepPos_3) x ∈ _)
    ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨P, hP, A, hA, rfl⟩
    rw [map_mul]
    refine Submodule.mul_mem_mul (Submodule.subset_span ?_) ?_
    · have hP1 : P ∈ smDep p (depA 2 ((lastWittIndex 3 (eliminationScale t)) + 1)) (PFC p) 1 (2 * ((sm26 (lastWittIndex 3 (eliminationScale t)) : ℝ) * ((eliminationScale t) + (eliminationLoss 3)))) := (Submodule.mem_inf.1 hP).1
      refine ⟨?_, fun f => ?_⟩
      · refine APF.PPM.WCP.SigDep.renameSmDep (p := p) (K := PFC p)
          (dep := fun _ : CoverVariable (candidateOrder t) => (lastWittIndex 3 (eliminationScale t)) + 1) (natural37 := depA 2 ((lastWittIndex 3 (eliminationScale t)) + 1)) (φ := Sum.inl) (ω := 1) hDepPos_3 fun a ha => ?_
        have h1 := hP1 ha
        have h2 : (2 * ((sm26 (lastWittIndex 3 (eliminationScale t)) : ℝ) * ((eliminationScale t : ℝ) + (eliminationLoss 3 : ℝ)))) =
            ((totalDegreeNatDegree (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)) : ℕ) : ℝ) := by
          push_cast [totalDegreeNatDegree]; ring
        exact h1.trans (h2.le.trans hbal)
      · have := hCE p (candidateOrder t) (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)) (coverDegree t) f P hr1 hk hP
        rw [huvAux] at this
        rw [hρ, hw, hΛ, hlam, hμ, hmuImpl, hUseEqUniv, hE]
        exact this
    · refine APF.PPM.WCP.SigDep.renameSmDep (p := p) (K := PFC p)
          (dep := fun _ : CoverVariable (candidateOrder t) => (lastWittIndex 3 (eliminationScale t)) + 1) (natural37 := depA 2 ((lastWittIndex 3 (eliminationScale t)) + 1)) (φ := Sum.inl) (ω := 1) hDepPos_3 fun a ha => ?_
      have h1 := hA ha
      have h2 : (δ : ℝ) ≤ coverDegree t := by exact_mod_cast hδ.trans hcd
      exact h1.trans h2
  · simp only [map_zero]; exact zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact add_mem hx hy
  · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ a hx

end CoverConstruction

/-- 按有限位的重数和无穷位的绝对值选取分解，利用局部误差总和检验消失条件，再把原坐标与三元辅助坐标装入同一个系统。 -/
theorem constructLocalCover : CoverConstruction := by
  intro hFE baseAux_25 onePtD frobLim hordBound hCE mvPolyAux_1030 F _ _ x t hx0 hx1 hsize hradAux
  set r := candidateOrder t with aevalCoeff_6
  set l := eliminationScale t with computableGt_294
  set m := lastWittIndex 3 (eliminationScale t) with hMulEqUnits
  set s := eliminationLoss 3 with hs_defImpl
  set C := submodMaxBeta_4 s l m with hvalidAux
  have hr2Aux : 2 ≤ r := by simp only [aevalCoeff_6, candidateOrder, maxCandidateOrder]; omega
  obtain ⟨Δ, hValueNonneg_26, hMulEqHcomapEq, hOrder_18, hOrderBd⟩ := hFE F (truncationLength t) (by simp [truncationLength])
  set ν := logFinrank_4 (truncationLength t) F with logFinrankOrder
  have h8Aux : 8 * ν ≤ AbcStatement.ht x := CoverConstruction.heightForCoordinates hsize hOrderBd
  obtain ⟨a, b, hB, hN⟩ := baseAux_25 F x Δ ν hx0 hx1 hValueNonneg_26 hOrder_18 h8Aux
  set θ := AbcStatement.ht x + ν with hpqAux
  have hMulEqHsize : 4 * (r : ℝ) ≤ θ := CoverConstruction.heightForInfinitePlaces hsize hOrderBd
  obtain ⟨S0, j, j', hG1Aux, hG2Aux, hHordBound_3, logCurveArea⟩ := hordBound F x Δ θ a b hB
  set o : HeightOneSpectrum (𝓞 F) → ℕ := fun v => valIdL v (linearFormValue (j v) a b) with heightOneSpectrumValEq
  set S := S0.filter (fun v => CoverConstruction.AdmissibleMultiplicity r (o v) (valIdL v Δ)) with consAux_35
  set cls : HeightOneSpectrum (𝓞 F) → FactorIndex r := fun v => CoverConstruction.chosenFactor r (by omega) (j v) (o v) with clsHeightOneSpectrum
  set y : HeightOneSpectrum (𝓞 F) → ℕ := fun v => CoverConstruction.auxiliaryMultiplicity r (o v) with cardAux_146
  have hEncodeBoundEqBy : ∀ f : FactorIndex r, ∃ aevalMemSubmod_2 : Fin 3 → 𝓞 F, AuxiliaryTriple f Δ θ a b aevalMemSubmod_2 ∧
      (∀ v ∈ S, cls v = f → valIdL v (aevalMemSubmod_2 0) = y v ∧ valIdL v (aevalMemSubmod_2 2) = valIdL v Δ) ∧
      (f.2 = none → ∀ v : InfinitePlace F, r * Real.log (v (aevalMemSubmod_2 0)) ≤ (r - 1) * θ +
        Real.log (v ((linearFormValue f.1 a b : 𝓞 F) : F)) ∧ (r + 1) * θ - 2 * r ≤ Real.log (v (aevalMemSubmod_2 2))) := by
    intro f
    obtain ⟨j0A, i⟩ := f
    cases i with
    | none =>
      obtain ⟨aevalMemSubmod_2, hF, hvAux⟩ := frobLim F x Δ θ a b r j0A hr2Aux hMulEqHsize hB
      exact ⟨aevalMemSubmod_2, hF, fun v _ hc => absurd (congrArg Prod.snd hc) (by simp [cls, CoverConstruction.chosenFactor]), fun _ => hvAux⟩
    | some i =>
      obtain ⟨aevalMemSubmod_2, hF, hvAux⟩ := onePtD F x Δ θ a b r (j0A, some i) (S.filter (fun v => cls v = (j0A, some i))) y hB rfl
        (fun v hvAux => by
          obtain ⟨hvSImpl, hc⟩ := Finset.mem_filter.1 hvAux
          obtain ⟨_, hk⟩ := Finset.mem_filter.1 hvSImpl
          have hj : j v = j0A := congrArg Prod.fst hc
          have he : FactorIndex.e ((j0A, some i) : FactorIndex r) = CoverConstruction.chosenExponent r (o v) := by
            rw [← hc]; exact CoverConstruction.chosenFactorExponent r hr2Aux _ hk.1
          obtain ⟨h1, h2, h3⟩ := CoverConstruction.auxiliaryMultiplicityBounds hr2Aux hk
          refine ⟨h1, h2, ?_⟩
          rw [he, ← hj]; exact h3)
      exact ⟨aevalMemSubmod_2, hF, fun v hvSImpl hc => hvAux v (Finset.mem_filter.2 ⟨hvSImpl, hc⟩), fun h => by simp at h⟩
  choose tt hF hfin hinf using hEncodeBoundEqBy
  set z : CoverVariable r → 𝓞 F := Sum.elim ![a, b] fun q => tt q.1 q.2 with algebraMapAux_189
  set g : FactorIndex r → ℕ := fun f => f.extractedPower s l m with finitePlaceLog_9
  set hMax3 : InfinitePlace F → ℝ := fun v => θ - Real.log (v ((linearFormValue (j' v) a b : 𝓞 F) : F)) with infinitePlaceLog_2
  set V : InfinitePlace F → ℝ := fun v => g ((j' v, none) : FactorIndex r) * hMax3 v / r - 2 * r * C with aevalAppend
  have real32 : 0 ≤ ν := by linarith
  have hDivNonnegEq : 0 ≤ AbcStatement.ht x := by linarith
  have hValuePos_26 : 0 ≤ θ := by linarith
  have hflatA : ∀ w : 𝓞 F, Δ ∣ w → RedBaseCond (truncationLength t) w := by
    rintro w ⟨c, rfl⟩; exact hMulEqHcomapEq c
  have htLeRk : logFinrank_4 (truncationLength t) F ≤ θ ∧ totalDegreeNatDegree s l m ≤ coverDegree t ∧ ∀ q, 0 < heightWeight r q ∧ heightWeight r q ≤ coverDegree t ∧
      RedBaseCond (truncationLength t) (z q) ∧ varLocalHeight (z q) ≤ heightWeight r q * θ := by
    refine ⟨by linarith, (CoverWeights.addLtCard t).2.2.1.trans (CoverWeights.commonPowerLeDegree t), fun q => ?_⟩
    obtain ⟨hw1, hw2Aux⟩ := CoverWeights.heightWeightBounds t q
    refine ⟨hw1, hw2Aux, ?_, ?_⟩
    · rcases q with i | ⟨f, i⟩
      · fin_cases i
        · exact hflatA _ hB.mem.1
        · exact hflatA _ hB.mem.2.1
      · exact hflatA _ ((hF f).1 i).2.1
    · rcases q with i | ⟨f, i⟩
      · fin_cases i
        · show varLocalHeight a ≤ ((1 : ℕ) : ℝ) * θ
          simpa using hB.le.1
        · show varLocalHeight b ≤ ((1 : ℕ) : ℝ) * θ
          have := hB.le.2 0
          simpa [linearFormValue, down] using this
      · exact ((hF f).1 i).2.2
  have hrel : ∀ f : FactorIndex r, (∃ D, IsForm (coverDegree t) (heightWeight r) (FactorIndex.factorizationRelation f) D) ∧
      aeval z (FactorIndex.factorizationRelation f) = 0 := fun f => ⟨⟨_, CoverWeights.isFormExpBound t f⟩, by
    have h := (hF f).2
    simp only [FactorIndex.factorizationRelation, linearFormValue, map_sub, map_mul, map_pow, aeval_X, map_intCast]
    show tt f 2 * (b - (down f.1 : 𝓞 F) * a) - tt f 0 ^ f.e * tt f 1 = 0
    simp only [linearFormValue] at h
    rw [h, sub_self]⟩
  have hlead : ∀ f : FactorIndex r, IsForm (coverDegree t) (heightWeight r) (X (.inr (f, 2)) ^ C) (C * f.heightWeight 2) ∧
      aeval z (X (.inr (f, 2)) ^ C : MvPolynomial (CoverVariable r) ℤ) ≠ 0 ∧
      varLocalHeight (aeval z (X (.inr (f, 2)) ^ C : MvPolynomial (CoverVariable r) ℤ)) ≤ ((C * f.heightWeight 2 : ℕ) : ℝ) * θ := fun f => by
    refine ⟨CoverWeights.isFormGtEval_3 t _ (CoverWeights.commonPowerLeDegree t), ?_, ?_⟩
    · rw [map_pow, aeval_X]; exact pow_ne_zero _ ((hF f).1 2).1
    · rw [map_pow, aeval_X]
      refine (CoverConstruction.localHeightPow _ _).trans ?_
      have h := ((hF f).1 2).2.2
      push_cast
      calc (C : ℝ) * varLocalHeight (z (.inr (f, 2))) ≤ C * (f.heightWeight 2 * θ) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
        _ = C * f.heightWeight 2 * θ := by ring
  have htermA : ∀ f : FactorIndex r, ∀ ψ ∈ (Finset.univ : Finset Unit),
      IsForm (coverDegree t) (heightWeight r) (X (.inr (f, 0)) ^ g f) (g f * f.heightWeight 0) ∧
      varLocalHeight (aeval z (X (.inr (f, 0)) ^ g f : MvPolynomial (CoverVariable r) ℤ)) ≤ ((g f * f.heightWeight 0 : ℕ) : ℝ) * θ := fun f _ _ => by
    refine ⟨CoverWeights.isFormGtEval_3 t _ (CoverWeights.subBound_2 t f), ?_⟩
    rw [map_pow, aeval_X]
    refine (CoverConstruction.localHeightPow _ _).trans ?_
    have h := ((hF f).1 0).2.2
    push_cast
    calc (g f : ℝ) * varLocalHeight (z (.inr (f, 0))) ≤ g f * (f.heightWeight 0 * θ) := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
      _ = g f * f.heightWeight 0 * θ := by ring
  have hfinite : ∀ v ∈ S, ∀ ψ ∈ (Finset.univ : Finset Unit),
      aeval z (X (.inr (cls v, 0)) ^ g (cls v) : MvPolynomial (CoverVariable r) ℤ) ∈ v.asIdeal ^ (g (cls v) * y v) := by
    intro v hvAux _ _
    rw [map_pow, aeval_X]
    refine CoverConstruction.xMemAsIdeal v ?_
    have h0 : z (.inr (cls v, 0)) ≠ 0 := ((hF (cls v)).1 0).1
    rw [CoverConstruction.orderEq_3 v h0]
    have h1 := (hfin (cls v) v hvAux rfl).1
    show g (cls v) * y v ≤ g (cls v) * valIdL v (tt (cls v) 0)
    rw [h1]
  have hUnivMembership_2 : ∀ v : InfinitePlace F, ∀ ψ ∈ (Finset.univ : Finset Unit),
      v ((aeval z (X (.inr (((j' v, none) : FactorIndex r), 0)) ^ g (j' v, none) : MvPolynomial (CoverVariable r) ℤ) : 𝓞 F) : F) *
        Real.exp (V v + ((C * FactorIndex.heightWeight ((j' v, none) : FactorIndex r) 2 : ℕ) : ℝ) * θ) ≤
      v ((aeval z (X (.inr (((j' v, none) : FactorIndex r), 2)) ^ C : MvPolynomial (CoverVariable r) ℤ) : 𝓞 F) : F) *
        Real.exp (((g (j' v, none) * FactorIndex.heightWeight ((j' v, none) : FactorIndex r) 0 : ℕ) : ℝ) * θ) := by
    intro v _ _
    obtain ⟨h1, h2⟩ := hinf ((j' v, none) : FactorIndex r) rfl v
    have hY0Aux : z (.inr (((j' v, none) : FactorIndex r), 0)) ≠ 0 := ((hF _).1 0).1
    have hn0Aux : z (.inr (((j' v, none) : FactorIndex r), 2)) ≠ 0 := ((hF _).1 2).1
    have pYA := CoverConstruction.valuePos_54 hY0Aux v
    have hAbsTwoPos := CoverConstruction.valuePos_54 hn0Aux v
    have hR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have hw2Aux : FactorIndex.heightWeight ((j' v, none) : FactorIndex r) 2 = r + 1 := rfl
    have hw0 : FactorIndex.heightWeight ((j' v, none) : FactorIndex r) 0 = 1 := rfl
    have hb := CoverConstruction.archimedeanPowerBound pYA hAbsTwoPos hR (Nat.cast_nonneg _) (Nat.cast_nonneg _) h1 h2 (g (j' v, none)) C rfl rfl
    rw [hw2Aux, hw0, map_pow, aeval_X, map_pow, aeval_X]
    push_cast
    rw [map_pow, map_pow]
    convert hb using 3
    all_goals (try simp only [aevalAppend, infinitePlaceLog_2])
    all_goals ring
  have hLeadDistinct : ∀ v ∈ S, (cls v).e = o v ∧ y v = 1 ∨ (cls v).e = candidateOrder t ∧ y v = o v / candidateOrder t ∧ candidateOrder t ^ 2 ≤ o v := by
    intro v hvAux
    have hk := (Finset.mem_filter.1 hvAux).2
    have he := CoverConstruction.chosenFactorExponent r hr2Aux (j v) hk.1
    simp only [CoverConstruction.chosenExponent] at he
    by_cases ho : o v < r ^ 2
    · left; rw [ite_eq_left ho] at he; exact ⟨he, by simp [y, CoverConstruction.auxiliaryMultiplicity, ho]⟩
    · right; rw [ite_eq_right ho] at he; exact ⟨he, by show CoverConstruction.auxiliaryMultiplicity r (o v) = o v / r; simp [CoverConstruction.auxiliaryMultiplicity, ho], Nat.le_of_not_lt ho⟩
  have hValEqEqBy : ∀ v ∈ S0, v ∉ S → o v ≤ candidateOrder t ^ 2 * valIdL v Δ := by
    intro v hvAux hvSImpl
    have hnk : ¬ CoverConstruction.AdmissibleMultiplicity r (o v) (valIdL v Δ) := fun hk => hvSImpl (Finset.mem_filter.2 ⟨hvAux, hk⟩)
    unfold CoverConstruction.AdmissibleMultiplicity at hnk
    push Not at hnk
    have hr1 : r ≤ r ^ 2 := by nlinarith
    by_cases h0 : o v = 0
    · rw [h0]; exact Nat.zero_le _
    · obtain ⟨hA, hB'⟩ := hnk (Nat.pos_of_ne_zero h0)
      by_cases ho : r ^ 2 ≤ o v
      · have h1 := hA ho
        nlinarith [Nat.mul_le_mul_right (valIdL v Δ) hr1]
      · have h2 := hB' (by omega)
        nlinarith
  have hL : 4 * varLocalHeight Δ ≤ ν := by
    have := CoverConstruction.unfoldFinrankLe (F := F)
    have h3 : 0 ≤ Real.log (3 * finrankExp F) := Real.log_nonneg (by linarith)
    linarith
  have hd : ∑ v : InfinitePlace F, (v.mult : ℝ) = finrank ℚ F := by exact_mod_cast InfinitePlace.sum_mult_eq
  have hAddBound_28 : ∀ v, 0 ≤ hMax3 v := fun v => by
    have h1 := CoverConstruction.logBound_611 (hB.eq.2 (j' v)) v
    have h2 := hB.le.2 (j' v)
    show 0 ≤ θ - _
    linarith
  obtain ⟨hb', hg'⟩ := LocalErrors.sumLocalErrors t (Finset.filter_subset _ S0) o (fun v => valIdL v Δ) y cls eNNRealLeMetric j'
    (fun v => (v.mult : ℝ)) hMax3 (fun v => CoverConstruction.ordNonneg v) (fun v => Nat.cast_nonneg _) hd hAddBound_28 hLeadDistinct
    hValEqEqBy hG1Aux hG2Aux hHordBound_3 logCurveArea hL (LocalErrors.logFinrankBound_4 t F) hsize hradAux
  have hbounded : ∑ v ∈ S, ((g (cls v) * y v : ℕ) : ℝ) * eNNRealLeMetric v + ∑ v : InfinitePlace F, (v.mult : ℝ) * |V v| ≤
      finrank ℚ F * ((coverDegree t : ℝ) ^ 3 * θ) := hb'
  have hordC : ∀ v ∈ S, valIdL v (aeval z (X (.inr (cls v, 2)) ^ C : MvPolynomial (CoverVariable r) ℤ)) = C * valIdL v Δ := by
    intro v hvAux
    have h0 : z (.inr (cls v, 2)) ≠ 0 := ((hF (cls v)).1 2).1
    rw [map_pow, aeval_X, CoverConstruction.orderEq_3 v h0]
    show C * valIdL v (tt (cls v) 2) = _
    rw [(hfin (cls v) v hvAux rfl).2]
  have hMatBd : (finrank ℚ F : ℝ) * (((totalDegreeNatDegree s l m : ℕ) + 4) * θ) ≤
      ∑ v ∈ S, (((g (cls v) * y v : ℕ) : ℝ) - valIdL v (aeval z (X (.inr (cls v, 2)) ^ C : MvPolynomial (CoverVariable r) ℤ))) *
        eNNRealLeMetric v + ∑ v : InfinitePlace F, (v.mult : ℝ) * V v := by
    refine hg'.trans_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun v hvAux => ?_
    rw [hordC v hvAux]
  refine ⟨UniformlyEncardCond.mk θ (heightWeight r) z FactorIndex.factorizationRelation (fun f => X (.inr (f, 2)) ^ C) (fun f => C * f.heightWeight 2)
      (fun f _ => X (.inr (f, 0)) ^ g f) (fun f _ => g f * f.heightWeight 0) (fun _ => Finset.univ) S cls
      (fun v => g (cls v) * y v) (fun v => (j' v, none)) V (totalDegreeNatDegree s l m)
      htLeRk hrel hlead htermA hfinite hUnivMembership_2 hbounded hMatBd, ?_, ?_, ?_⟩
  · show AbcStatement.ht x ≤ θ
    linarith
  · refine ⟨fun _ => rfl, ?_, fun v => hB.ge v, ?_⟩
    · show 8 * logFinrank_4 (truncationLength t) F ≤ θ
      linarith
    · show 4 * Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * θ
      have h0 : 0 ≤ (finrank ℚ F : ℝ) * (AbcStatement.ht x - 3 * ν - 4) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith
  · exact CoverConstruction.existsHomogeneousForm hCE mvPolyAux_1030 _ rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) rfl

end Arithmetic.Flat.One
end
end

section -- P.M76768
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.One
open APF NumberField Module Arithmetic.AllDegreesForm Arithmetic.BinaryForms Arithmetic.BinaryForms.MonicCond

namespace SlopeFromCover

/-- 三个一次型各配 r² 个有限位指数和一个无穷位选择。 -/
theorem cardFactorIndex (r : ℕ) : Fintype.card (FactorIndex r) = 3 * (r ^ 2 + 1) := by
  simp [FactorIndex, Fintype.card_prod, Fintype.card_option]

/-- 两个原坐标之外，每种选择再引入三个坐标，故总数为 2+9(r²+1)。 -/
theorem cardCoverVariable (r : ℕ) : Fintype.card (CoverVariable r) = 2 + 9 * (r ^ 2 + 1) := by
  simp [CoverVariable, FactorIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_option]
  ring

/-- 把一次型个数取三，候选阶数参数化为 18(t+2)。 -/
theorem candidateOrderSucc (t : ℕ) : candidateOrder (t + 1) = 18 * (t + 2) := by
  unfold candidateOrder maxCandidateOrder
  ring

/-- 总次数因子至少为一，因此截断长度至多为消元中出现的乘积界。 -/
theorem lengthLeEliminationProduct (t : ℕ) :
    truncationLength t ≤ submodMaxBeta_4 (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)) := by
  have hs : 0 < eliminationLoss 3 := by norm_num [eliminationLoss, combinedLoss, firstLoss, secondLoss]
  have h : 1 ≤ totalDegreeNatDegree (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)) := by
    unfold totalDegreeNatDegree modularCard.sm26
    exact Nat.mul_pos (by positivity) (by omega)
  unfold truncationLength submodMaxBeta_4
  exact Nat.le_mul_of_pos_right _ h

/-- 分别比较 10r² 和截断长度与总次数上界，得到二者最大值满足的同一上界。 -/
theorem coverSizeLeDegree (t : ℕ) : coverSize t ≤ coverDegree t := by
  have h1 := lengthLeEliminationProduct t
  have h0 : 1 ≤ truncationLength t := by unfold truncationLength; omega
  have hm : 1 ≤ candidateOrder t := by simp only [candidateOrder, maxCandidateOrder]; omega
  have hq : 1 ≤ candidateOrder t ^ 2 := Nat.one_le_pow _ _ hm
  have he : 1 ≤ submodMaxBeta_4 (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t)) := le_trans h0 h1
  have k1A := Nat.mul_le_mul_left (candidateOrder t ^ 2) he
  have k2A := Nat.mul_le_mul_right (submodMaxBeta_4 (eliminationLoss 3) (eliminationScale t) (lastWittIndex 3 (eliminationScale t))) hq
  unfold coverSize coverDegree
  apply max_le <;> nlinarith

/-- 利用 r² ≥ 11 将 2+9(r²+1) 控制在 10r² 以内。 -/
theorem cardCoverVariableLe (t : ℕ) : Fintype.card (CoverVariable (candidateOrder (t + 1))) ≤ coverSize (t + 1) := by
  rw [cardCoverVariable, candidateOrderSucc]
  unfold coverSize
  refine le_trans ?_ (le_max_left _ _)
  rw [candidateOrderSucc]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

/-- 三个一次型的全部辅助关系共有 3(r²+1) 个，符合规模限制。 -/
theorem cardFactorIndexLe (t : ℕ) : Fintype.card (FactorIndex (candidateOrder (t + 1))) ≤ coverSize (t + 1) := by
  rw [cardFactorIndex, candidateOrderSucc]
  unfold coverSize
  refine le_trans ?_ (le_max_left _ _)
  rw [candidateOrderSucc]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

/-- 计入每种选择的一个附加条件后，所需的 6(r²+1) 个位置仍不超过给定规模。 -/
theorem cardRelationsLe (t : ℕ) :
    Fintype.card (FactorIndex (candidateOrder (t + 1))) * (Fintype.card Unit + 1) ≤ coverSize (t + 1) := by
  rw [cardFactorIndex, Fintype.card_unit, candidateOrderSucc]
  unfold coverSize
  refine le_trans ?_ (le_max_left _ _)
  rw [candidateOrderSucc]
  have hq : 11 ≤ (18 * (t + 2)) ^ 2 :=
    le_trans (by norm_num) (Nat.pow_le_pow_left (show 36 ≤ 18 * (t + 2) by omega) 2)
  linarith

/-- 展开高度门槛，提出公共系数，剩下次数对数的平方项与对数根判别式之和。 -/
theorem splitThreshold (t : ℕ) (F : Type) [Field F] [NumberField F] :
    (thresholdMultiplier (t + 1) : ℝ) * logFinrank_4 (truncationLength (t + 1)) F =
      (discriminantCoeff t : ℝ) * ((1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscr F) := by
  simp only [logFinrank_4, discriminantCoeff]
  push_cast
  ring

/-- 乘以正因子 u/(u+1)，把 (1+1/u)N ≤ h 写成根基上界 N ≤ (1−1/(u+1))h。 -/
theorem radicalRatio (u N h : ℝ) (hu : 0 < u) (hN : (1 + 1 / u) * N ≤ h) : N ≤ (1 - 1 / (u + 1)) * h := by
  have hc : 0 ≤ 1 - 1 / (u + 1) := by
    rw [sub_nonneg, div_le_one (by linarith)]
    linarith
  have e : (1 - 1 / (u + 1)) * ((1 + 1 / u) * N) = N := by
    field_simp
    ring
  calc N = (1 - 1 / (u + 1)) * ((1 + 1 / u) * N) := e.symm
    _ ≤ (1 - 1 / (u + 1)) * h := mul_le_mul_of_nonneg_left hN hc

end SlopeFromCover

open SlopeFromCover in
/-- 假设高度超过给定上界。次数项指数至少为二，故高度超过局部构造的门槛，而根基至多为高度的 (t+1)/(t+2)。由此构造的数据满足 θ ≥ h，消失估计却给出 θ < h。 -/
theorem slopeFromLocalCover : SlopeFromCover := by
  intro hcov E C hE hC t F _ _ x hx0 hx1
  -- 假设相反的条件 hlt，以下推出矛盾。
  by_contra hlt
  push Not at hlt
  have hLdef : Real.log |(discr F : ℝ)| / finrank ℚ F = logRootDiscr F := rfl
  rw [hLdef] at hlt
  push_cast at hlt
  set l : ℝ := 1 + Real.log (finrank ℚ F)
  set L : ℝ := logRootDiscr F
  set D : ℝ := (discriminantCoeff t : ℝ)
  set K : ℝ := (C t (coverDegree (t + 1)) : ℝ)
  have hN := abcStatementNonneg x
  have hL : 0 ≤ L := valueNonneg_11 F
  have hd : (1 : ℝ) ≤ l := by
    have h1 : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
    linarith [Real.log_nonneg h1]
  have hX : l ^ 2 ≤ l ^ E t := pow_le_pow_right₀ hd (hE t)
  have hSquareNonneg : 0 ≤ l ^ 2 := by positivity
  have hD0 : 0 ≤ D := Nat.cast_nonneg _
  have hK0 : 0 ≤ K := Nat.cast_nonneg _
  have hu : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  have hs : 0 ≤ (1 + 1 / ((t : ℝ) + 1)) * AbcStatement.logarithmicRadical x := mul_nonneg (by positivity) hN
  have hDL : 0 ≤ D * L := mul_nonneg hD0 hL
  have hDX : D * l ^ 2 ≤ D * l ^ E t := mul_le_mul_of_nonneg_left hX hD0
  have hKX : 0 ≤ K * l ^ E t := mul_nonneg hK0 (le_trans hSquareNonneg hX)
  -- 去掉非负的误差项，解出根基上界，得到覆盖所需的第一条不等式。
  have hSmallRadical : AbcStatement.logarithmicRadical x ≤ (1 - 1 / (((t + 1 : ℕ) : ℝ) + 1)) * AbcStatement.ht x := by
    push_cast
    exact radicalRatio _ _ _ hu (by nlinarith)
  -- 次数幂至少为二，足以吸收局部门槛中的平方。
  have hsize : (thresholdMultiplier (t + 1) : ℝ) * logFinrank_4 (truncationLength (t + 1)) F ≤ AbcStatement.ht x := by
    rw [splitThreshold]
    nlinarith
  -- 将覆盖产生的高度下界与二元型消失估计产生的严格上界比较。
  obtain ⟨c, heightLeTheta, coordinates, hgen⟩ := hcov F x (t + 1) hx0 hx1 hsize hSmallRadical
  have hθ := hC t F (CoverVariable (candidateOrder (t + 1))) (FactorIndex (candidateOrder (t + 1))) (FactorIndex (candidateOrder (t + 1))) Unit (coverDegree (t + 1)) c
    Sum.inl (cardCoverVariableLe t) (cardFactorIndexLe t) (cardRelationsLe t) (coverSizeLeDegree (t + 1)) coordinates hgen
  nlinarith

end Arithmetic.Flat.One
end
end

section -- P.M83890
noncomputable section
namespace Arithmetic.Flat.One
open Arithmetic.BinaryForms Arithmetic.BinaryForms.MonicCond

namespace DiscriminantCoeffBound

/-- 三个一次因子给出参数 1488(t+2)。截断深度加一是四的 744(t+2)+4 次幂，将底数换成二。 -/
theorem truncationLengthEq (t : ℕ) : truncationLength (t + 1) = 2 ^ (1488 * (t + 2) + 8) := by
  have hl : eliminationScale (t + 1) = 1488 * (t + 2) := by
    simp only [eliminationScale, cardMaxCandidateOrder, eliminationLoss, combinedLoss, firstLoss, secondLoss]
    ring
  have hk : (eliminationScale (t + 1) + firstLoss 3 + 1) / 2 = 744 * (t + 2) + 4 := by
    rw [hl]
    simp only [firstLoss]
    omega
  have h4 : (4 : ℕ) ^ (744 * (t + 2) + 4) = 2 ^ (1488 * (t + 2) + 8) := by
    rw [show 1488 * (t + 2) + 8 = 2 * (744 * (t + 2) + 4) by ring, pow_mul]
    norm_num
  unfold truncationLength lastWittIndex
  rw [hk, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)), h4]

end DiscriminantCoeffBound

open SlopeFromCover DiscriminantCoeffBound in
/-- 令 r=18(t+2)，n 为截断深度加一。由 r² ≤ n 把 40n³r(r²+n) 放宽到 80n⁴r，再代入 n 的精确幂次和 r ≤ 2^(t+7)。 -/
theorem discriminantCoeffBound : DiscriminantCoeffBound := by
  intro t
  have hr : 18 * (t + 2) ≤ 2 ^ (t + 7) := by
    have h : t + 2 < 2 ^ (t + 2) := Nat.lt_two_pow_self
    have e : 2 ^ (t + 7) = 2 ^ (t + 2) * 32 := by
      rw [show t + 7 = (t + 2) + 5 by ring, pow_add]
      norm_num
    omega
  have hr2Aux : (18 * (t + 2)) ^ 2 ≤ 2 ^ (1488 * (t + 2) + 8) := by
    calc (18 * (t + 2)) ^ 2 ≤ (2 ^ (t + 7)) ^ 2 := Nat.pow_le_pow_left hr 2
      _ = 2 ^ (2 * t + 14) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (1488 * (t + 2) + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold discriminantCoeff thresholdMultiplier
  rw [candidateOrderSucc, truncationLengthEq]
  set o := 2 ^ (1488 * (t + 2) + 8) with ho
  have hsum : (18 * (t + 2)) ^ 2 + o ≤ 2 * o := by omega
  obtain ⟨K, hLength, hK⟩ : ∃ K, o = 2 ^ K ∧ K = 1488 * (t + 2) + 8 := ⟨_, ho, rfl⟩
  calc 40 * o ^ 3 * (18 * (t + 2) * ((18 * (t + 2)) ^ 2 + o))
      ≤ 2 ^ 6 * o ^ 3 * (2 ^ (t + 7) * (2 * o)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.mul_le_mul hr hsum)
    _ = 2 ^ (4 * K + t + 14) := by rw [hLength]; ring
    _ ≤ 2 ^ (2 ^ 13 * (t + 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)

end Arithmetic.Flat.One
end
end
