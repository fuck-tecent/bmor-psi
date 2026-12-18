import Conjectures.Goldbach.AlreadSlopeTwo.ConvexGeometry
import Conjectures.Goldbach.AlreadSlopeTwo.DegreeUniformity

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

/-! 通过整基把数域上的线性作用写成有理矩阵，比较限制标量前后的秩与大小。 将 x 写成 a/(a+b)，按有限位的赋值和无穷位的绝对值选择辅助整数，再对加权齐次多项式应用消失估计。 由各个共轭绝对值的上界估计代数整数的迹，并控制整系数关系中的变量。 -/

section -- P.M48689
open UniqueFactorizationMonoid
namespace APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory
variable {r m : ℕ}
/-- 根据条件分段定义 idlInc。 -/ def idlInc (r v : ℕ) : Fin (r ^ 2 + 1) := if h : v ≤ r ^ 2 then ⟨v, Nat.lt_succ_of_le h⟩ else 0
/-- 以 if v ≤ r ^ 2 then 1 else v / r 定义此量。 -/ def down (r v : ℕ) : ℕ := if v ≤ r ^ 2 then 1 else v / r
/-- 以 if j = 0 then r else j 定义此量。 -/ def ex (r : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ := if j = 0 then r else j
/-- 用素因子集定义 zRange。 -/ def zRange (r m : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ :=
  ∏ l ∈ m.primeFactors with idlInc r (m.factorization l) = j, l ^ down r (m.factorization l)
/-- 分情况证明 1 ≤ ex r j 等条件。 -/ theorem mulMemBall (hr : 1 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j ∧ ex r j ≤ r ^ 2 := by
  unfold ex
  split_ifs with h
  · exact ⟨hr, Nat.le_self_pow two_ne_zero r⟩
  · exact ⟨Nat.pos_of_ne_zero fun e => h (Fin.ext e), Nat.le_of_lt_succ j.2⟩
/-- 化简后得到 ex r (idlInc r v) = v 等条件。 -/ private theorem idealInclusionEq_17 {v : ℕ} (hvAux : 0 < v) (h : v ≤ r ^ 2) : ex r (idlInc r v) = v ∧ down r v = 1 := by
  have : (⟨v, Nat.lt_succ_of_le h⟩ : Fin (r ^ 2 + 1)) ≠ 0 := fun e => hvAux.ne' (congrArg Fin.val e)
  simp only [ex, idlInc, down, h, ↓reduceDIte, ↓reduceIte, this, and_self]
/-- 化简后得到 ex r (idlInc r v) = r 等条件。 -/ private theorem idealInclusionEq_14 {v : ℕ} (h : r ^ 2 < v) : ex r (idlInc r v) = r ∧ down r v = v / r := by
  simp only [ex, idlInc, down, h.not_ge, ↓reduceDIte, ↓reduceIte, and_self]
/-- 改写后证明 ex r (idlInc r v) * down r v ≤ v。 -/ private theorem idealInclusionLeV {v : ℕ} (hvAux : 0 < v) : ex r (idlInc r v) * down r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(idealInclusionEq_17 hvAux h).2, (idealInclusionEq_17 hvAux h).1, mul_one]
  · rw [(idealInclusionEq_14 h).2, (idealInclusionEq_14 h).1]
    exact Nat.mul_div_le v r
/-- 给出 (v : ℝ) - 1 - 2 / r * v 的上界。 -/ private theorem mulLeIdealInclusion (hr : 1 ≤ r) {v : ℕ} (hvAux : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (idlInc r v) : ℝ) - 1) * down r v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(idealInclusionEq_17 hvAux h).2, (idealInclusionEq_17 hvAux h).1, Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · rw [(idealInclusionEq_14 h).2, (idealInclusionEq_14 h).1]
    have h₁ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₂ : ((v / r : ℕ) : ℝ) ≤ v / r := Nat.cast_div_le
    have h₃ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast h.le
    have h₄ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith
/-- 证明 zRange r m j 为正。 -/ theorem clsPos (j : Fin (r ^ 2 + 1)) : 0 < zRange r m j :=
  Finset.prod_pos fun _ hl => pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hl).1) _
/-- 证明 m.factorization l 为正。 -/ private theorem factorizationPos {l : ℕ} (hl : l ∈ m.primeFactors) : 0 < m.factorization l :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hl)
/-- 改写后证明 zRange r m j ^ ex r j ∣ m。 -/ theorem powDvdM (hm : m ≠ 0) (j : Fin (r ^ 2 + 1)) : zRange r m j ^ ex r j ∣ m := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [zRange, ← Finset.prod_pow]
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ (fun l => l ^ m.factorization l) fun l hl => ?_)
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  obtain ⟨hl', e⟩ := Finset.mem_filter.1 hl
  rw [← pow_mul, mul_comm, ← e]
  exact pow_dvd_pow _ (idealInclusionLeV (factorizationPos hl'))
/-- 逐步推得 zRange r m j ∣ m。 -/ theorem clsDvdNatAbs (hr : 1 ≤ r) (hm : m ≠ 0) (j : Fin (r ^ 2 + 1)) : zRange r m j ∣ m :=
  (dvd_pow_self _ (Nat.ne_of_gt (mulMemBall hr j).1)).trans (powDvdM hm j)
/-- 逐步推得关于Nat.Coprime的断言。 -/ theorem coprimeAux_4 {j j' : Fin (r ^ 2 + 1)} (h : j ≠ j') : Nat.Coprime (zRange r m j) (zRange r m j') := by
  refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.prod_right fun l' hl' => ?_
  obtain ⟨hl, e⟩ := Finset.mem_filter.1 hl
  obtain ⟨hl', e'⟩ := Finset.mem_filter.1 hl'
  refine Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hl) (Nat.prime_of_mem_primeFactors hl') ?_
  rintro rfl
  exact h (e.symm.trans e')
/-- 求出 ∑ j, Real.log (zRange r m j) * g j 的等价表达式。 -/ private theorem logEqPrimeFactors_3 (g : Fin (r ^ 2 + 1) → ℝ) : ∑ j, Real.log (zRange r m j) * g j =
    ∑ l ∈ m.primeFactors, g (idlInc r (m.factorization l)) * down r (m.factorization l) * Real.log l := by
  rw [← Finset.sum_fiberwise m.primeFactors fun l => idlInc r (m.factorization l)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zRange, Nat.cast_prod, Real.log_prod fun l hl => ?_, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [(Finset.mem_filter.1 hl).2, Nat.cast_pow, Real.log_pow]
    ring
  · exact Nat.cast_ne_zero.2 (pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hl).1) _).ne'
/-- 求出 Real.log m 的等价表达式。 -/ private theorem logEqPrimeFactors (m : ℕ) : Real.log m = ∑ l ∈ m.primeFactors, m.factorization l * Real.log l :=
  Real.log_nat_eq_sum_factorization m
/-- 求出 Real.log (radical m : ℕ) 的等价表达式。 -/ private theorem logEqPrimeFactors_2 (m : ℕ) : Real.log (radical m : ℕ) = ∑ l ∈ m.primeFactors, Real.log l := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod, Real.log_prod fun l hl => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors hl).ne']
/-- 给出 ∑ j, Real.log (zRange r m j) * ex r j 的上界。 -/ theorem logBound_66 : ∑ j, Real.log (zRange r m j) * ex r j ≤ Real.log m := by
  rw [logEqPrimeFactors_3, logEqPrimeFactors]
  refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg l)
  exact_mod_cast idealInclusionLeV (factorizationPos hl)
/-- 用线性估计证明对数的比较关系。 -/ theorem logBound_234 (hr : 1 ≤ r) : Real.log m - Real.log (radical m : ℕ) - 2 / r * Real.log m ≤
    ∑ j, Real.log (zRange r m j) * ((ex r j : ℝ) - 1) := by
  rw [logEqPrimeFactors_3, logEqPrimeFactors_2, logEqPrimeFactors, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun l hl => ?_
  have := mul_le_mul_of_nonneg_right (mulLeIdealInclusion hr (factorizationPos hl)) (Real.log_natCast_nonneg l)
  linarith
/-- 求出 Real.log (radical (m * n) : ℕ) 的等价表达式。 -/ theorem logEq_55 {m n : ℕ} (h : Nat.Coprime m n) :
    Real.log (radical (m * n) : ℕ) = Real.log (radical m : ℕ) + Real.log (radical n : ℕ) := by
  rw [radical_mul (Nat.coprime_iff_isRelPrime.1 h), Nat.cast_mul, Real.log_mul (Nat.cast_pos.2 (Nat.radical_pos m)).ne' (Nat.cast_pos.2 (Nat.radical_pos n)).ne']
end APF.PPM.RadicalEqProdPrimeFactorsRadicalTheory
end

section -- P.M72677
open scoped BigOperators
noncomputable section
namespace APF.PPM.WittGeo.RPosPiUnivIccTheory
/-- 用多项式估计证明乘方的比较关系。 -/ theorem sizeBound_8 {x : ℝ} (hx : 0 ≤ x) : ∀ n : ℕ, 2 * n * x ≤ 1 → (1 + x) ^ n ≤ 1 + 2 * n * x
  | 0, _ => by simp
  | n + 1, h => by
    push_cast at h ⊢
    have hn : 2 * n * x ≤ 1 := by linarith
    have ih := mul_le_mul_of_nonneg_right (sizeBound_8 hx n hn) (by linarith : 0 ≤ 1 + x)
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hn hx]
/-- 逐步推得 (Δ + s) ^ n ≤ (1 + 2 * n * ε) * Δ ^ n。 -/ theorem powBoundAux_126 {Δ s ε : ℝ} {n : ℕ} (hΔ : 0 ≤ Δ) (hs : 0 ≤ s) (hε : 0 ≤ ε) (h : s ≤ ε * Δ) (hn : 2 * n * ε ≤ 1) :
    (Δ + s) ^ n ≤ (1 + 2 * n * ε) * Δ ^ n :=
  calc (Δ + s) ^ n ≤ ((1 + ε) * Δ) ^ n := pow_le_pow_left₀ (by linarith) (by linarith) n
    _ = (1 + ε) ^ n * Δ ^ n := mul_pow _ _ _
    _ ≤ (1 + 2 * n * ε) * Δ ^ n := mul_le_mul_of_nonneg_right (sizeBound_8 hε n hn) (pow_nonneg hΔ n)
/-- 逐步推得 (1 - n * ε) * Δ ^ n ≤ (Δ - s) ^ n。 -/ theorem powBoundAux_143 {Δ s ε : ℝ} (n : ℕ) (hΔ : 0 ≤ Δ) (hε : ε ≤ 1) (h : s ≤ ε * Δ) :
    (1 - n * ε) * Δ ^ n ≤ (Δ - s) ^ n :=
  calc (1 - n * ε) * Δ ^ n ≤ (1 - ε) ^ n * Δ ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hΔ n)
        simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -ε) (by linarith) n
    _ = ((1 - ε) * Δ) ^ n := (mul_pow _ _ _).symm
    _ ≤ (Δ - s) ^ n := pow_le_pow_left₀ (mul_nonneg (by linarith) hΔ) (by linarith) n
section Cells
variable {B : Type} [Fintype B] [DecidableEq B]
/-- 给出 framePre 的逐点定义。 -/ def framePre (q : B → ℝ) (a Δ : ℝ) : Finset (B → ℕ) :=
  Fintype.piFinset fun β => Finset.Ico ⌈a * q β⌉₊ ⌈(a + Δ) * q β⌉₊
variable {q : B → ℝ} {a Δ : ℝ}
/-- 改写后证明商的等价条件。 -/ theorem frameIffMul (hq : ∀ β, 1 ≤ q β) {t : B → ℕ} :
    t ∈ framePre q a Δ ↔ ∀ β, a ≤ t β / q β ∧ t β / q β < a + Δ := by
  rw [framePre, Fintype.mem_piFinset]
  refine forall_congr' fun β => ?_
  have pos : 0 < q β := one_pos.trans_le (hq β)
  rw [Finset.mem_Ico, Nat.ceil_le, Nat.lt_ceil, le_div_iff₀ pos, div_lt_iff₀ pos]
/-- 以 1 为上界。 -/ theorem icoCard {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |((Finset.Ico ⌈x⌉₊ ⌈x + y⌉₊).card : ℝ) - y| ≤ 1 := by
  rw [Nat.card_Ico, Nat.cast_sub (Nat.ceil_mono (le_add_of_nonneg_right hy)), abs_le]
  have h₁ := Nat.le_ceil x
  have h₂ := Nat.ceil_lt_add_one hx
  have h₃ := Nat.le_ceil (x + y)
  have h₄ := Nat.ceil_lt_add_one (add_nonneg hx hy)
  constructor <;> linarith
/-- 给出 ((framePre q a Δ).card : ℝ) 的上界。 -/ theorem insertLeSubfield (hq : ∀ β, 1 ≤ q β) (ha : 0 ≤ a) (hΔ : 0 ≤ Δ) :
    ((framePre q a Δ).card : ℝ) ≤ (∏ β, q β) * (Δ + 1) ^ Fintype.card B := by
  rw [framePre, Fintype.card_piFinset, Nat.cast_prod, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun β _ => Nat.cast_nonneg _) fun β _ => ?_
  have pos : 0 ≤ q β := zero_le_one.trans (hq β)
  have h := (abs_le.1 (icoCard (mul_nonneg ha pos) (mul_nonneg hΔ pos))).2
  rw [add_mul]
  linarith [hq β]
/-- 给出 (∏ β, q β) * (Δ - 1) ^ Fintype.card B 的上界。 -/ theorem cardLeFramePre (hq : ∀ β, 1 ≤ q β) (ha : 0 ≤ a) (hΔ : 1 ≤ Δ) :
    (∏ β, q β) * (Δ - 1) ^ Fintype.card B ≤ ((framePre q a Δ).card : ℝ) := by
  rw [framePre, Fintype.card_piFinset, Nat.cast_prod, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  have pos : ∀ β, 0 ≤ q β := fun β => zero_le_one.trans (hq β)
  refine Finset.prod_le_prod₀ (fun β _ => mul_nonneg (pos β) (sub_nonneg.2 hΔ)) fun β _ => ?_
  have h := (abs_le.1 (icoCard (mul_nonneg ha (pos β)) (mul_nonneg (zero_le_one.trans hΔ) (pos β)))).1
  rw [add_mul]
  linarith [hq β]
end Cells
section CastMatrixCond
variable {α : Type} {T : Finset α} {f : α → ℝ} {V c : ℝ}
/-- 选取 t 使 f t ≤ c。 -/ theorem sumBd12 (hV : 0 < V) (hT : V ≤ T.card) (hc : 0 ≤ c) (h : ∑ t ∈ T, f t ≤ V * c) : ∃ t ∈ T, f t ≤ c := by
  have ne : T.Nonempty := Finset.card_pos.1 (Nat.cast_pos.1 (hV.trans_le hT))
  refine Finset.exists_le_of_sum_le ne (h.trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hT hc
/-- 选取 t 使 c ≤ f t。 -/ theorem cBound_31 (ne : T.Nonempty) (hT : T.card ≤ V) (hc : 0 ≤ c) (h : V * c ≤ ∑ t ∈ T, f t) :
    ∃ t ∈ T, c ≤ f t := by
  refine Finset.exists_le_of_sum_le ne (le_trans ?_ h)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hT hc
end CastMatrixCond
/-- 选取 t 使 |m t - r| ≤ 5 * η * r。 -/ theorem jLeRk {α : Type} {T₁ T₂ : Finset α} {m k : α → ℝ} {V r η ε : ℝ} (hV : 0 < V) (hr : 0 < r)
    (hη : 0 ≤ η) (existsCongr : η ≤ 1 / 3) (hε : 0 < ε) (hε' : ε ≤ 1 / 15) (hk : ∀ t, 0 ≤ k t)
    (ne : T₁.Nonempty) (hCardLeExp_2 : T₁.card ≤ (1 + η) * V) (cellsAux_28 : (1 - η) * V ≤ T₂.card)
    (cells27 : (1 - η) * (V * r) ≤ ∑ t ∈ T₁, m t) (hSumLeAdd : ∑ t ∈ T₂, m t ≤ (1 + η) * (V * r))
    (hSumLeMul_2 : ∑ t ∈ T₁, k t ≤ η * ε * (V * r)) (step : ∀ t ∈ T₁, ∀ t' ∈ T₂, m t - k t ≤ m t') : ∃ t ∈ T₁, |m t - r| ≤ 5 * η * r ∧ k t ≤ 5 * η * r := by
  have hVr : 0 < V * r := mul_pos hV hr
  obtain ⟨t', ht', up⟩ : ∃ t' ∈ T₂, m t' ≤ (1 + 4 * η) * r := by
    refine sumBd12 (mul_pos (by linarith) hV) cellsAux_28 (by positivity) (hSumLeAdd.trans ?_)
    have : 1 + η ≤ (1 - η) * (1 + 4 * η) := by nlinarith
    nlinarith
  obtain ⟨t, ht, low⟩ : ∃ t ∈ T₁, ε * ((1 - 3 * η) * r) ≤ ε * m t - k t := by
    refine cBound_31 ne hCardLeExp_2 (mul_nonneg hε.le (mul_nonneg (by linarith) hr.le)) ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h₁ := mul_le_mul_of_nonneg_left cells27 hε.le
    have h₂ : 0 ≤ η ^ 2 * (ε * (V * r)) := by positivity
    nlinarith
  have mid := (step t ht t' ht').trans up
  have hMulEqMulNonneg_4 : 0 ≤ η * r := mul_nonneg hη hr.le
  have small : k t ≤ η * r := by
    have h₁ := mul_le_mul_of_nonneg_left mid hε.le
    have h₂ := mul_le_mul_of_nonneg_right hε' (hk t)
    have h₃ := mul_le_mul_of_nonneg_right hε' hMulEqMulNonneg_4
    nlinarith
  have facBd : (1 - 3 * η) * r ≤ m t := le_of_mul_le_mul_left (by linarith [hk t]) hε
  exact ⟨t, ht, abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
end APF.PPM.WittGeo.RPosPiUnivIccTheory
end
end

section -- P.M17606
namespace APF.DCB.LogA
variable {x y n m : ℕ}
/-- 借助整数运算证明 max a b + c = max (a + c) (b + c)。 -/ theorem maxEq_28 (a b c : ℕ) : max a b + c = max (a + c) (b + c) := by omega
/-- 借助整数运算证明 c + max a b = max (c + a) (c + b)。 -/ theorem maxEq_27 (a b c : ℕ) : c + max a b = max (c + a) (c + b) := by omega
/-- 证明 c * max a b = max (c * a) (c * b)。 -/ theorem maxEq_29 (a b c : ℕ) : c * max a b = max (c * a) (c * b) := (Nat.mul_max_mul_left ..).symm
end APF.DCB.LogA
end

section -- P.M19607
open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module
namespace Arithmetic.AllDegreesForm
/-- 构造满足绝对范数条件的 w。 -/ theorem fractionalIdealLeFinrank {F : Type*} [Field F] [NumberField F] {I : FractionalIdeal (𝓞 F)⁰ F} {b : F}
    (hb : b ∈ I) (hb0Aux : b ≠ 0) : ∃ w : InfinitePlace F, ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ w b ^ finrank ℚ F := by
  classical
  have hI : I ≠ 0 := by
    rintro rfl
    exact hb0Aux ((FractionalIdeal.mem_zero_iff _).mp hb)
  set S := FractionalIdeal.spanSingleton (𝓞 F)⁰ b with hS
  have hSI : S ≤ I := FractionalIdeal.spanSingleton_le_iff_mem.mpr hb
  have hS0 : S ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.mpr hb0Aux
  set J := I⁻¹ * S with hJA
  have hIJ : I * J = S := by rw [hJA, ← mul_assoc, mul_inv_cancel₀ hI, one_mul]
  have hJ1 : J ≤ 1 := by
    calc J = I⁻¹ * S := rfl
      _ ≤ I⁻¹ * I := mul_le_mul_right hSI _
      _ = 1 := inv_mul_cancel₀ hI
  obtain ⟨J₀, hJ₀⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.mp hJ1
  have hAddEqCastNonneg : J₀ ≠ ⊥ := by
    rintro rfl
    apply hS0
    rw [← hIJ, ← hJ₀, FractionalIdeal.coeIdeal_bot, mul_zero]
  have hnorm : (FractionalIdeal.absNorm I : ℚ) ≤ |Algebra.norm ℚ b| := by
    rw [← FractionalIdeal.absNorm_span_singleton (𝓞 F), ← hS, ← hIJ, map_mul, ← hJ₀, FractionalIdeal.coeIdeal_absNorm]
    have h1 : (1 : ℚ) ≤ (Ideal.absNorm J₀ : ℚ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (fun h => hAddEqCastNonneg (Ideal.absNorm_eq_zero_iff.mp h))
    exact le_mul_of_one_le_right (FractionalIdeal.absNorm_nonneg I) h1
  obtain ⟨v, -, hvAux⟩ := Finset.exists_max_image Finset.univ (fun w : InfinitePlace F => w b)
    Finset.univ_nonempty
  refine ⟨v, ?_⟩
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ((|Algebra.norm ℚ b| : ℚ) : ℝ) := by
        exact_mod_cast hnorm
    _ = ∏ w : InfinitePlace F, w b ^ mult w := by rw [prod_eq_abs_norm]
    _ ≤ ∏ w : InfinitePlace F, v b ^ mult w := by
        gcongr with w
        exact hvAux w (Finset.mem_univ w)
    _ = v b ^ finrank ℚ F := by rw [Finset.prod_pow_eq_pow_sum, sum_mult_eq]
end Arithmetic.AllDegreesForm
end

section -- P.M14198
open scoped NNReal ENNReal nonZeroDivisors Classical
open MeasureTheory
open scoped Pointwise
namespace Arithmetic.AllDegreesForm
section vAddInvariantMeasure
variable {E : Type*} [NormedAddCommGroup E] {L L' : Submodule ℤ E}
/-- 用AddSubgroup.comap定义 addSubgroupAux_45。 -/ private abbrev addSubgroupAux_45 (L L' : Submodule ℤ E) : AddSubgroup L :=
  AddSubgroup.comap L.subtype.toAddMonoidHom L'.toAddSubgroup
/-- 给出 addSubgroupOfAux 的逐点定义。 -/ private noncomputable def addSubgroupOfAux (h : L' ≤ L) : (L ⧸ addSubgroupAux_45 L L') × L' ≃ L :=
  Equiv.ofBijective (fun p => p.1.out + ⟨p.2, h p.2.2⟩) (by
    constructor
    · rintro ⟨q₁, m₁⟩ ⟨q₂, m₂⟩ heq
      have hq : q₁ = q₂ := by
        have key : ∀ (q : L ⧸ addSubgroupAux_45 L L') (m : L'), (QuotientAddGroup.mk (q.out + ⟨m, h m.2⟩) : L ⧸ addSubgroupAux_45 L L') = q := by
          intro q m
          rw [← QuotientAddGroup.out_eq' q, QuotientAddGroup.eq]
          simp
        rw [← key q₁ m₁, ← key q₂ m₂]
        exact congrArg _ heq
      subst hq
      have := add_left_cancel heq
      have hm : (m₁ : E) = m₂ := congrArg (fun x : L => (x : E)) this
      exact Prod.ext rfl (Subtype.ext hm)
    · intro l
      refine ⟨(QuotientAddGroup.mk l, ⟨((-(QuotientAddGroup.mk l : L ⧸ addSubgroupAux_45 L L').out + l : L) : E), ?_⟩), ?_⟩
      · have := QuotientAddGroup.eq.mp (QuotientAddGroup.out_eq' (QuotientAddGroup.mk l : L ⧸ addSubgroupAux_45 L L'))
        simpa using this
      · apply Subtype.ext
        simp)
/-- 求出 ((addSubgroupOfAux h p : L) : E) 的等价表达式。 -/ private theorem outEq_2 (h : L' ≤ L) (p : (L ⧸ addSubgroupAux_45 L L') × L') :
    ((addSubgroupOfAux h p : L) : E) = ((p.1.out : L) : E) + p.2 := rfl
/-- 求出 μ (A ∩ G) 的等价表达式。 -/ private theorem interEqAddSubgroup [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] [DiscreteTopology L] [IsZLattice ℝ L]
    [DiscreteTopology L'] [IsZLattice ℝ L'] (h : L' ≤ L) {F G : Set E} (hF : IsAddFundamentalDomain L F μ)
    (hG : IsAddFundamentalDomain L' G μ) {A : Set E} (hA : ∀ l : L, l +ᵥ A = A) : μ (A ∩ G) = ∑' _q : L ⧸ addSubgroupAux_45 L L', μ (A ∩ F) := by
  have : VAddInvariantMeasure L E μ := (inferInstance : VAddInvariantMeasure L.toAddSubgroup E μ)
  have : VAddInvariantMeasure L' E μ := (inferInstance : VAddInvariantMeasure L'.toAddSubgroup E μ)
  rw [hF.measure_eq_tsum]
  have h1 : ∀ l : L, (l +ᵥ (A ∩ G)) ∩ F = (A ∩ F) ∩ (l +ᵥ G) := by
    intro l
    rw [Set.vadd_set_inter, hA l]
    ext x; simp only [Set.mem_inter_iff]; tauto
  simp_rw [h1]
  rw [← (addSubgroupOfAux h).tsum_eq, ENNReal.tsum_prod']
  congr 1
  funext q
  rw [(hG.vadd_of_comm ((q.out : L) : E)).measure_eq_tsum' (A ∩ F)]
  congr 1
  funext m
  congr 2
  ext x
  simp only [Set.mem_vadd_set_iff_neg_vadd_mem, Submodule.vadd_def, vadd_eq_add, outEq_2]
  rw [show -(((q.out : L) : E) + m) + x = -((q.out : L) : E) + (-(m : E) + x) by abel]
end vAddInvariantMeasure
/-- 以 μ T * μ G 为上界。 -/ theorem addLeMul_11 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {L L' : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology L'] [IsZLattice ℝ L']
    (h : L' ≤ L) {F G : Set E} (hF : IsAddFundamentalDomain L F μ) (hG : IsAddFundamentalDomain L' G μ)
    (T : Set E) : μ ({y | ∃ l ∈ L, y + l ∈ T} ∩ G) * μ F ≤ μ T * μ G := by
  have : VAddInvariantMeasure L E μ := (inferInstance : VAddInvariantMeasure L.toAddSubgroup E μ)
  set P : Set E := {y | ∃ l ∈ L, y + l ∈ T} with hPdef
  have hP : ∀ l : L, l +ᵥ P = P := by
    intro l
    ext y
    simp only [Set.mem_vadd_set_iff_neg_vadd_mem, hPdef, Set.mem_ofPred_eq, Submodule.vadd_def, vadd_eq_add]
    constructor
    · rintro ⟨m, hm, hMulLeT⟩
      exact ⟨-(l : E) + m, L.add_mem (L.neg_mem l.2) hm, by convert hMulLeT using 1; abel⟩
    · rintro ⟨m, hm, hMulLeT⟩
      exact ⟨(l : E) + m, L.add_mem l.2 hm, by convert hMulLeT using 1; abel⟩
  have hU : ∀ l : L, l +ᵥ (Set.univ : Set E) = Set.univ := fun l => Set.vadd_set_univ
  have overAux_24 : μ (P ∩ F) ≤ μ T := by
    rw [hF.measure_eq_tsum T]
    calc μ (P ∩ F) ≤ μ (⋃ l : L, (l +ᵥ T) ∩ F) := by
          apply measure_mono
          rintro y ⟨⟨m, hm, hMulLeT⟩, nonnegGt⟩
          refine Set.mem_iUnion.mpr ⟨-⟨m, hm⟩, ?_, nonnegGt⟩
          rw [Set.mem_vadd_set_iff_neg_vadd_mem]
          simpa [Submodule.vadd_def, add_comm] using hMulLeT
      _ ≤ ∑' l : L, μ ((l +ᵥ T) ∩ F) := measure_iUnion_le _
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc μ (P ∩ G) * μ F = ∑' _q : L ⧸ addSubgroupAux_45 L L', μ (P ∩ F) * μ F := by
        rw [interEqAddSubgroup h hF hG hP, ENNReal.tsum_mul_right]
    _ ≤ ∑' _q : L ⧸ addSubgroupAux_45 L L', μ T * μ F := by gcongr
    _ = μ T * μ G := by
        rw [← Set.univ_inter G, interEqAddSubgroup h hF hG hU, ENNReal.tsum_mul_left]
        simp
end Arithmetic.AllDegreesForm
end

section -- P.M69927
open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module
namespace Arithmetic.AllDegreesForm
/-- 求出 LinearMap.det (LinearMap.mulRight ℝ c) 的等价表达式。 -/ private theorem linearMapEqNorm (c : ℂ) :
    LinearMap.det (LinearMap.mulRight ℝ c) = ‖c‖ ^ 2 := by
  have h : LinearMap.mulRight ℝ c = Algebra.lmul ℝ ℂ c := by
    ext x
    simp [mul_comm]
  rw [h, ← Algebra.norm_apply, Algebra.norm_complex_apply, Complex.normSq_eq_norm_sq]
/-- 求出 LinearMap.mulRight ℝ y 的等价表达式。 -/ private theorem linearMapEq_25 {F : Type*} [Field F] (y : mixedSpace F) :
    LinearMap.mulRight ℝ y = LinearMap.prodMap
        (LinearMap.pi fun w => (LinearMap.mulRight ℝ (y.1 w)).comp (LinearMap.proj w))
        (LinearMap.pi fun w => (LinearMap.mulRight ℝ (y.2 w)).comp (LinearMap.proj w)) := LinearMap.ext fun _ => rfl
/-- 求出 |LinearMap.det (LinearMap.mulRight ℝ y)| 的等价表达式。 -/ private theorem linearMapDet {F : Type*} [Field F] [NumberField F] (y : mixedSpace F) :
    |LinearMap.det (LinearMap.mulRight ℝ y)| = mixedEmbedding.norm y := by
  rw [linearMapEq_25, LinearMap.det_prodMap, LinearMap.det_pi, LinearMap.det_pi, mixedEmbedding.norm_apply, prod_eq_prod_mul_prod]
  simp only [LinearMap.det_mulRight, linearMapEqNorm, abs_mul, Finset.abs_prod, abs_pow, abs_norm, mult_isReal, mult_isComplex, pow_one]
  congr 1
  · exact Finset.prod_congr rfl fun w _ => by
      rw [normAtPlace_apply_of_isReal w.2, Real.norm_eq_abs]
  · exact Finset.prod_congr rfl fun w _ => by
      rw [normAtPlace_apply_of_isComplex w.2]
/-- 改写后证明左端表达式等于 volume s。 -/ theorem volumeEq_3 {F : Type*} [Field F] [NumberField F] {y : mixedSpace F}
    (hy : mixedEmbedding.norm y ≠ 0) (s : Set (mixedSpace F)) : volume ((· * y) ⁻¹' s) * ENNReal.ofReal (mixedEmbedding.norm y) = volume s := by
  have hdetAux : LinearMap.det (LinearMap.mulRight ℝ y) ≠ 0 := by
    rw [← abs_ne_zero, linearMapDet]
    exact hy
  have hpos : 0 < mixedEmbedding.norm y := lt_of_le_of_ne (mixedEmbedding.norm_nonneg y) hy.symm
  have h := MeasureTheory.Measure.addHaar_preimage_linearMap volume hdetAux s
  rw [abs_inv, linearMapDet] at h
  change volume ((LinearMap.mulRight ℝ y) ⁻¹' s) * _ = _
  rw [h, mul_comm, ← mul_assoc, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hy, ENNReal.ofReal_one, one_mul]
end Arithmetic.AllDegreesForm
end

section -- P.M99985
open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module
namespace Arithmetic.AllDegreesForm
/-- 以 volume s 为上界。 -/ theorem volumeBound_4 {F : Type*} [Field F] [NumberField F]
    {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) {a : F} (haI : a ∈ I) (ha : a ≠ 0) {s : Set (mixedSpace F)} :
    volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ s} ∩ fundamentalDomain (latticeBasis F)) *
      ENNReal.ofReal (FractionalIdeal.absNorm I : ℚ) ≤ volume s := by
  set J : FractionalIdeal (𝓞 F)⁰ F := FractionalIdeal.spanSingleton (𝓞 F)⁰ a⁻¹ * I with hJdef
  have hJA : J ≠ 0 := mul_ne_zero (by simpa [FractionalIdeal.spanSingleton_eq_zero_iff] using ha) hI
  set U : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 J hJA with hUdef
  set L := mixedEmbedding.idealLattice F U
  set L' : Submodule ℤ (mixedSpace F) := Submodule.span ℤ (Set.range (latticeBasis F))
  set T : Set (mixedSpace F) := (· * mixedEmbedding F a) ⁻¹' s with hTdef
  have hlength : L' ≤ L := by
    intro x hx
    rw [mem_span_latticeBasis] at hx
    obtain ⟨r, rfl⟩ := hx
    rw [mem_idealLattice]
    refine ⟨(r : F), ?_, rfl⟩
    have hra : (r : F) * a ∈ I := by
      have := Submodule.smul_mem (I : Submodule (𝓞 F) F) r haI
      rwa [Algebra.smul_def] at this
    have := FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ a⁻¹) hra
    rwa [show a⁻¹ * ((r : F) * a) = r by field_simp] at this
  have hsub : {x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ s} ⊆ {y | ∃ l ∈ L, y + l ∈ T} := by
    rintro x ⟨b, hb, hbs⟩
    refine ⟨mixedEmbedding F (a⁻¹ * b), ?_, ?_⟩
    · rw [mem_idealLattice]
      exact ⟨a⁻¹ * b, FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self (𝓞 F)⁰ a⁻¹) hb, rfl⟩
    · simp only [hTdef, Set.mem_preimage, add_mul, ← map_mul]
      rwa [show a⁻¹ * b * a = b by field_simp, add_comm]
  have hG := ZSpan.isAddFundamentalDomain (latticeBasis F) volume
  have finiteDimensionalAux_43 := fundamentalDomain_idealLattice F U
  have key := addLeMul_11 volume hlength finiteDimensionalAux_43 hG T
  rw [volume_fundamentalDomain_fractionalIdealLatticeBasis] at key
  have hvol := volumeEq_3 (y := mixedEmbedding F a) (by simpa using ha) s
  have hJn : (FractionalIdeal.absNorm (U : FractionalIdeal (𝓞 F)⁰ F) : ℝ) * mixedEmbedding.norm (mixedEmbedding F a) = (FractionalIdeal.absNorm I : ℚ) := by
    rw [norm_eq_norm, hUdef, Units.val_mk0, hJdef, map_mul, FractionalIdeal.absNorm_span_singleton]
    have h1 : |Algebra.norm ℚ a⁻¹| * |Algebra.norm ℚ a| = 1 := by
      rw [← abs_mul, ← map_mul, inv_mul_cancel₀ ha, map_one, abs_one]
    have h1Impl : |(Algebra.norm ℚ a⁻¹ : ℝ)| * |(Algebra.norm ℚ a : ℝ)| = 1 := by exact_mod_cast h1
    push_cast
    linear_combination ((FractionalIdeal.absNorm I : ℚ) : ℝ) * h1Impl
  have hg0 : volume (fundamentalDomain (latticeBasis F)) ≠ 0 := by
    rw [volume_fundamentalDomain_latticeBasis]; simp [discr_ne_zero]
  have hgt : volume (fundamentalDomain (latticeBasis F)) ≠ ⊤ := by
    rw [volume_fundamentalDomain_latticeBasis]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) ENNReal.coe_ne_top
  have hnn : 0 ≤ (FractionalIdeal.absNorm (U : FractionalIdeal (𝓞 F)⁰ F) : ℝ) := Rat.cast_nonneg.mpr (FractionalIdeal.absNorm_nonneg _)
  set g := volume (fundamentalDomain (latticeBasis F))
  suffices H : volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ s} ∩
      fundamentalDomain (latticeBasis F)) * ENNReal.ofReal (FractionalIdeal.absNorm I : ℚ) * g ≤ volume s * g by
    calc _ = _ * g * g⁻¹ := by rw [mul_assoc, ENNReal.mul_inv_cancel hg0 hgt, mul_one]
      _ ≤ volume s * g * g⁻¹ := by gcongr
      _ = volume s := by rw [mul_assoc, ENNReal.mul_inv_cancel hg0 hgt, mul_one]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc _ = volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ s} ∩ fundamentalDomain (latticeBasis F)) *
          (ENNReal.ofReal (FractionalIdeal.absNorm (U : FractionalIdeal (𝓞 F)⁰ F)) * g) * ENNReal.ofReal (mixedEmbedding.norm (mixedEmbedding F a)) := by
        rw [← hJn, ENNReal.ofReal_mul hnn]; ring
    _ ≤ volume ({y | ∃ l ∈ L, y + l ∈ T} ∩ fundamentalDomain (latticeBasis F)) * (ENNReal.ofReal (FractionalIdeal.absNorm (U : FractionalIdeal (𝓞 F)⁰ F)) * g) *
          ENNReal.ofReal (mixedEmbedding.norm (mixedEmbedding F a)) := by
        gcongr
    _ ≤ volume T * g * ENNReal.ofReal (mixedEmbedding.norm (mixedEmbedding F a)) := by
        gcongr
    _ = volume s * g := by
        rw [← hvol]; ring
end Arithmetic.AllDegreesForm
end

section -- P.M68823
open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module
namespace Arithmetic.AllDegreesForm
open Filter Topology Pointwise
/-- 求出 convexBodyLT F (fun _ => r) 的等价表达式。 -/ theorem convexBodyLTEqMetric {F : Type*} [Field F] [NumberField F] {r : ℝ≥0} (hr : 0 < r) :
    convexBodyLT F (fun _ => r) = Metric.ball 0 (r : ℝ) := by
  rw [← Prod.mk_zero_zero, ← ball_prod_same, ball_pi _ (by exact_mod_cast hr), ball_pi _ (by exact_mod_cast hr)]
  rfl
/-- 构造满足绝对范数条件的 R₀。 -/ theorem infinitePlaceGe {F : Type*} [Field F] [NumberField F]
    {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) : ∃ R₀ : ℝ, ∀ R ≥ R₀,
    {a : F | a ∈ I ∧ ∀ w : InfinitePlace F, w a < R}.Finite ∧ ({a : F | a ∈ I ∧ ∀ w : InfinitePlace F, w a < R}.ncard : ℝ≥0∞) *
      (ENNReal.ofReal (FractionalIdeal.absNorm I : ℚ) * volume (fundamentalDomain (latticeBasis F))) ≤ 2 * (convexBodyLTFactor F : ℝ≥0∞) * ENNReal.ofReal R ^ finrank ℚ F := by
  set J : (FractionalIdeal (𝓞 F)⁰ F)ˣ := Units.mk0 I hI
  set b := fractionalIdealLatticeBasis F J
  set D := fundamentalDomain b
  have hvol : volume D = ENNReal.ofReal (FractionalIdeal.absNorm I : ℚ) * volume (fundamentalDomain (latticeBasis F)) := by
    have := volume_fundamentalDomain_fractionalIdealLatticeBasis F J
    simp only [J, Units.val_mk0] at this
    exact this
  obtain ⟨c, hc0, hComputableGt⟩ := (fundamentalDomain_isBounded b).subset_ball_lt 0 0
  have hlim : Tendsto (fun R : ℝ => (1 + c / R) ^ finrank ℚ F) atTop (𝓝 1) := by
    have : Tendsto (fun R : ℝ => c / R) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add this).pow (finrank ℚ F)
  have htRank : ∀ᶠ R in atTop, (1 + c / R) ^ finrank ℚ F ≤ 2 ∧ 1 ≤ R := (hlim.eventually (ge_mem_nhds one_lt_two)).and (eventually_ge_atTop 1)
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp htRank
  refine ⟨R₀, fun R hR => ?_⟩
  obtain ⟨h2, hR1⟩ := hR₀ R hR
  have hIdealEqPosOfNeZero : 0 < R := by linarith
  set S := {a : F | a ∈ I ∧ ∀ w : InfinitePlace F, w a < R}
  have hmem : ∀ a ∈ S, mixedEmbedding F a ∈ Metric.ball 0 R ∩ (Submodule.span ℤ (Set.range b) : Set (mixedSpace F)) := by
    rintro a ⟨haI, haw⟩
    refine ⟨?_, ?_⟩
    · have := (convexBodyLT_mem F (fun _ => R.toNNReal)).mpr
        (by simpa [Real.coe_toNNReal _ hIdealEqPosOfNeZero.le] using haw)
      rwa [convexBodyLTEqMetric (by simpa using hIdealEqPosOfNeZero), Real.coe_toNNReal _ hIdealEqPosOfNeZero.le] at this
    · exact (mem_span_fractionalIdealLatticeBasis F J).mpr ⟨a, by simpa [J] using haI, rfl⟩
  have hMetricBall_2 : (Metric.ball (0 : mixedSpace F) R ∩ (Submodule.span ℤ (Set.range b) : Set (mixedSpace F))).Finite := setFinite_inter b Metric.isBounded_ball
  have hS : S.Finite := (hMetricBall_2.preimage (mixedEmbedding_injective F).injOn).subset hmem
  refine ⟨hS, ?_⟩
  set P := hS.toFinset.image (mixedEmbedding F)
  have hcard : (S.ncard : ℝ≥0∞) = P.card := by
    rw [Finset.card_image_of_injective _ (mixedEmbedding_injective F), Set.ncard_eq_toFinset_card _ hS]
  have hP : ∀ p ∈ P, p ∈ Metric.ball (0 : mixedSpace F) R ∧ p ∈ Submodule.span ℤ (Set.range b) := by
    intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    exact hmem a (hS.mem_toFinset.mp ha)
  have hdisj : (P : Set (mixedSpace F)).PairwiseDisjoint (fun p => p +ᵥ D) := by
    intro p hp q hq hpq
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    apply hpq
    have hfx : fract b (p + x) = x := by
      rw [fract_zSpan_add b x (hP p hp).2, (fract_eq_self (b := b)).mpr hx]
    have hfy : fract b (q + y) = y := by
      rw [fract_zSpan_add b y (hP q hq).2, (fract_eq_self (b := b)).mpr hy]
    simp only [vadd_eq_add] at hxy
    have hxy' : x = y := by rw [← hfx, ← hfy, hxy]
    subst hxy'
    exact (add_right_cancel hxy).symm
  have hsub : (⋃ p ∈ P, p +ᵥ D) ⊆ Metric.ball (0 : mixedSpace F) (R + c) := by
    simp only [Set.iUnion_subset_iff]
    rintro p hp _ ⟨x, hx, rfl⟩
    have h1 := (hP p hp).1
    have h3 := hComputableGt hx
    rw [Metric.mem_ball, dist_zero_right] at h1 h3 ⊢
    simp only [vadd_eq_add]
    exact (norm_add_le p x).trans_lt (add_lt_add h1 h3)
  have hD : MeasurableSet D := fundamentalDomain_measurableSet b
  have hsum : volume (⋃ p ∈ P, p +ᵥ D) = P.card * volume D := by
    rw [measure_biUnion_finset hdisj (fun p _ => hD.const_vadd p)]
    simp [measure_vadd]
  have houseCoeff : 0 < R + c := by linarith
  have hball : volume (Metric.ball (0 : mixedSpace F) (R + c)) = convexBodyLTFactor F * ENNReal.ofReal (R + c) ^ finrank ℚ F := by
    rw [← Real.coe_toNNReal _ houseCoeff.le, ← convexBodyLTEqMetric (by simpa using houseCoeff), convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, sum_mult_eq, ENNReal.coe_pow,
      ENNReal.ofReal_coe_nnreal]
  have hRealEqTrue : (R + c) ^ finrank ℚ F ≤ 2 * R ^ finrank ℚ F := by
    have : R + c = R * (1 + c / R) := by field_simp
    rw [this, mul_pow, mul_comm 2]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  rw [← hvol, hcard, ← hsum]
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc volume (⋃ p ∈ P, p +ᵥ D) ≤ volume (Metric.ball (0 : mixedSpace F) (R + c)) := measure_mono hsub
    _ = convexBodyLTFactor F * ENNReal.ofReal (R + c) ^ finrank ℚ F := hball
    _ ≤ 2 * (convexBodyLTFactor F : ℝ≥0∞) * ENNReal.ofReal R ^ finrank ℚ F := by
      rw [← ENNReal.ofReal_pow houseCoeff.le, ← ENNReal.ofReal_pow hIdealEqPosOfNeZero.le, mul_comm (2 : ℝ≥0∞), mul_assoc]
      gcongr
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hRealEqTrue
end Arithmetic.AllDegreesForm
end

section -- P.M27503
open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module
namespace Arithmetic.AllDegreesForm
/-- 以 36 ^ finrank ℚ F 为上界。 -/ theorem convexBodyLTFactorLtFinrank (F : Type*) [Field F] [NumberField F] :
    4 * (convexBodyLTFactor F : ℝ) ^ 2 * 4 ^ nrComplexPlaces F < 36 ^ finrank ℚ F := by
  have hd : 0 < finrank ℚ F := finrank_pos
  rw [← card_add_two_mul_card_eq_rank] at hd ⊢
  set r₁ := nrRealPlaces F
  set r₂ := nrComplexPlaces F
  have hr : 1 ≤ r₁ + r₂ := by omega
  have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have h1 : (4 : ℝ) * (convexBodyLTFactor F : ℝ) ^ 2 * 4 ^ r₂ ≤ 4 * (4 ^ r₁ * 40 ^ r₂) := by
    have : (convexBodyLTFactor F : ℝ) = 2 ^ r₁ * Real.pi ^ r₂ := by simp [convexBodyLTFactor, r₁, r₂]
    rw [this, mul_pow, ← pow_mul, ← pow_mul, mul_comm r₁ 2, mul_comm r₂ 2, pow_mul, pow_mul, mul_assoc, mul_assoc]
    gcongr
    · norm_num
    · rw [← mul_pow]
      gcongr
      nlinarith
  have h2 : (9 : ℝ) ≤ 9 ^ r₁ * 32 ^ r₂ := by
    calc (9 : ℝ) ≤ 9 ^ (r₁ + r₂) := by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 9) hr
      _ = 9 ^ r₁ * 9 ^ r₂ := pow_add _ _ _
      _ ≤ 9 ^ r₁ * 32 ^ r₂ := by gcongr; norm_num
  have h3 : (36 : ℝ) ^ (r₁ + 2 * r₂) ≥ (4 ^ r₁ * 40 ^ r₂) * (9 ^ r₁ * 32 ^ r₂) := by
    rw [pow_add, pow_mul]
    calc (36 : ℝ) ^ r₁ * (36 ^ 2) ^ r₂ ≥ 36 ^ r₁ * 1280 ^ r₂ := by gcongr; norm_num
      _ = (4 ^ r₁ * 40 ^ r₂) * (9 ^ r₁ * 32 ^ r₂) := by
        rw [show (36 : ℝ) = 4 * 9 by norm_num, show (1280 : ℝ) = 40 * 32 by norm_num, mul_pow, mul_pow]; ring
  have h4 : (0 : ℝ) < 4 ^ r₁ * 40 ^ r₂ := by positivity
  nlinarith
end Arithmetic.AllDegreesForm
end

section -- P.M96470
open scoped NNReal ENNReal nonZeroDivisors Classical
open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding MeasureTheory ZSpan Module
namespace Arithmetic.AllDegreesForm
variable {F : Type*} [Field F] [NumberField F]
/-- 用绝对范数定义 mixedSpaceAux。 -/ def mixedSpaceAux (I : FractionalIdeal (𝓞 F)⁰ F) (ε : ℝ) : Set (mixedSpace F) :=
  {x | ∃ a ∈ I, a ≠ 0 ∧ ∃ b ∈ I, ∀ w : InfinitePlace F, (6 * max (ε * w a)
    (normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε)) ^ finrank ℚ F < √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ)}
/-- 改写后证明各无穷位的范数的等价条件。 -/ private theorem metricIffInfinitePlace {y : mixedSpace F} {r : ℝ} :
    y ∈ Metric.ball (0 : mixedSpace F) r ↔ ∀ w : InfinitePlace F, normAtPlace w y < r := by
  rw [mem_ball_zero_iff, norm_eq_sup'_normAtPlace, Finset.sup'_lt_iff]
  simp
/-- 求出 volume (Metric.ball (0 : mixedSpace F) r) 的等价表达式。 -/ private theorem volumeEqConvexBodyLTFactor {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball (0 : mixedSpace F) r) = convexBodyLTFactor F * ENNReal.ofReal r ^ finrank ℚ F := by
  rw [← Real.coe_toNNReal _ hr.le, ← convexBodyLTEqMetric (by simpa using hr), convexBodyLT_volume, Finset.prod_pow_eq_pow_sum, sum_mult_eq, ENNReal.coe_pow,
    ENNReal.ofReal_coe_nnreal]
set_option maxHeartbeats 800000 in
/-- 清除分母后证明与积有关的存在性结论。 -/ theorem volumeBound_3 {I : FractionalIdeal (𝓞 F)⁰ F} (hI : I ≠ 0) :
    ∃ ε₀ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ → 2 * volume (mixedSpaceAux I ε ∩ fundamentalDomain (latticeBasis F)) < volume (fundamentalDomain (latticeBasis F)) := by
  set d := finrank ℚ F with hSubEqD
  have hd : 0 < d := finrank_pos
  set N : ℝ := ((FractionalIdeal.absNorm I : ℚ) : ℝ) with denAux_14
  have hN : 0 < N := by
    have h0 : FractionalIdeal.absNorm I ≠ 0 := fun h => hI (FractionalIdeal.absNorm_eq_zero_iff.mp h)
    have := lt_of_le_of_ne (FractionalIdeal.absNorm_nonneg I) (Ne.symm h0)
    exact Rat.cast_pos.mpr this
  have hdisc : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  set K : ℝ := √|(discr F : ℝ)| * N with derivAux_4
  have hK : 0 < K := mul_pos (Real.sqrt_pos.mpr hdisc) hN
  set ρ : ℝ := K ^ ((d : ℝ)⁻¹) / 6 with faAux_2
  have hρ : 0 < ρ := by positivity
  have hasCompactSupportAux_7 : (6 * ρ) ^ d = K := by
    rw [faAux_2, mul_div_cancel₀ _ (by norm_num : (6 : ℝ) ≠ 0), ← Real.rpow_natCast, ← Real.rpow_mul hK.le, inv_mul_cancel₀ (by exact_mod_cast hd.ne'), Real.rpow_one]
  obtain ⟨R₀, hR₀⟩ := infinitePlaceGe hI
  have hM : (0 : ℝ) < max R₀ 1 := lt_max_of_lt_right one_pos
  refine ⟨ρ / max R₀ 1, div_pos hρ hM, fun ε hε hMulLeOfLeOneLeftEq => ?_⟩
  set R : ℝ := ρ / ε with maxAux_118
  have hIdealEqPosOfNeZero : 0 < R := div_pos hρ hε
  have hR : R ≥ R₀ := by
    have h1 : ε * max R₀ 1 ≤ ρ := (le_div_iff₀ hM).mp hMulLeOfLeOneLeftEq
    have h2 : max R₀ 1 ≤ R := (le_div_iff₀ hε).mpr (by linarith [mul_comm ε (max R₀ 1)])
    exact (le_max_left _ _).trans h2
  obtain ⟨hfin, hcountA⟩ := hR₀ R hR
  set A := {a : F | a ∈ I ∧ ∀ w : InfinitePlace F, w a < R} with toFinsetAux_2
  have hInvAntiEq_2 : 0 < ε * ρ := mul_pos hε hρ
  set B := Metric.ball (0 : mixedSpace F) (ε * ρ) with maxAux_117
  set hAddEq_13 := fundamentalDomain (latticeBasis F) with fundamentalDomainLatticeBasis
  set T := hfin.toFinset.erase 0 with hSubmatrixSucc
  have hsub : mixedSpaceAux I ε ∩ hAddEq_13 ⊆ ⋃ a ∈ T, ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ hAddEq_13) := by
    rintro x ⟨⟨a, haI, ha0, b, hbIImpl, hx⟩, hxF⟩
    have hlt : ∀ w : InfinitePlace F, ε * w a < ρ ∧ normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε < ρ := by
      intro w
      have h := hx w
      rw [← derivAux_4, ← hasCompactSupportAux_7] at h
      have h6Aux := lt_of_pow_lt_pow_left₀ d (by positivity) h
      exact max_lt_iff.mp (by linarith)
    simp only [Set.mem_iUnion]
    refine ⟨a, Finset.mem_erase.mpr ⟨ha0, hfin.mem_toFinset.mpr ⟨haI, fun w => ?_⟩⟩, ⟨b, hbIImpl, ?_⟩, hxF⟩
    · rw [maxAux_118, lt_div_iff₀ hε, mul_comm]
      exact (hlt w).1
    · rw [metricIffInfinitePlace]
      intro w
      have := (hlt w).2
      rwa [div_lt_iff₀ hε, mul_comm ρ] at this
  set m := volume (mixedSpaceAux I ε ∩ hAddEq_13) with hMulEqUnits
  have hstepA : m * ENNReal.ofReal N ≤ (A.ncard : ℝ≥0∞) * volume B := by
    calc m * ENNReal.ofReal N
        ≤ (∑ a ∈ T, volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ hAddEq_13)) * ENNReal.ofReal N := by
          gcongr
          exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
      _ = ∑ a ∈ T, volume ({x | ∃ b ∈ I, mixedEmbedding F b + x * mixedEmbedding F a ∈ B} ∩ hAddEq_13) * ENNReal.ofReal N := Finset.sum_mul _ _ _
      _ ≤ ∑ _a ∈ T, volume B := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨ha0, haAAux⟩ := Finset.mem_erase.mp ha
          exact volumeBound_4 hI (hfin.mem_toFinset.mp haAAux).1 ha0
      _ = T.card * volume B := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (A.ncard : ℝ≥0∞) * volume B := by
          gcongr
          rw [Set.ncard_eq_toFinset_card _ hfin]
          exact_mod_cast Finset.card_erase_le
  set c : ℝ≥0 := convexBodyLTFactor F with submodAux_696
  have hmainA : m * ENNReal.ofReal N * (ENNReal.ofReal N * volume hAddEq_13) ≤ (c : ℝ≥0∞) * ENNReal.ofReal (ε * ρ) ^ d * (2 * (c : ℝ≥0∞) * ENNReal.ofReal R ^ d) := by
    calc m * ENNReal.ofReal N * (ENNReal.ofReal N * volume hAddEq_13)
        ≤ (A.ncard : ℝ≥0∞) * volume B * (ENNReal.ofReal N * volume hAddEq_13) := by gcongr
      _ = volume B * ((A.ncard : ℝ≥0∞) * (ENNReal.ofReal N * volume hAddEq_13)) := by ring
      _ ≤ volume B * (2 * (c : ℝ≥0∞) * ENNReal.ofReal R ^ d) := by gcongr
      _ = _ := by rw [maxAux_117, volumeEqConvexBodyLTFactor hInvAntiEq_2]
  have hVolumeFundamentalDomainLattice := volume_fundamentalDomain_latticeBasis F
  have hVolumeNeFiniteness : volume hAddEq_13 ≠ ⊤ := by rw [fundamentalDomainLatticeBasis, hVolumeFundamentalDomainLattice]; finiteness
  have hmtop : m ≠ ⊤ := ne_top_of_le_ne_top hVolumeNeFiniteness (measure_mono Set.inter_subset_right)
  set volumeToReal_4 := (volume hAddEq_13).toReal with volumeToReal_5
  have hDetEq : volumeToReal_4 = (2 : ℝ)⁻¹ ^ nrComplexPlaces F * √|(discr F : ℝ)| := by
    rw [volumeToReal_5, fundamentalDomainLatticeBasis, hVolumeFundamentalDomainLattice]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm, Int.norm_eq_abs]
  have hMulPosEq_8 : 0 < volumeToReal_4 := by rw [hDetEq]; exact mul_pos (by positivity) (Real.sqrt_pos.mpr hdisc)
  have hNrComplexPlacesEqDiscr : volumeToReal_4 ^ 2 * 4 ^ nrComplexPlaces F = |(discr F : ℝ)| := by
    have h4 : ((2 : ℝ)⁻¹ ^ nrComplexPlaces F) ^ 2 * 4 ^ nrComplexPlaces F = 1 := by
      rw [← pow_mul, mul_comm (nrComplexPlaces F) 2, pow_mul, ← mul_pow]
      norm_num
    rw [hDetEq, mul_pow, Real.sq_sqrt (abs_nonneg _)]
    linear_combination |(discr F : ℝ)| * h4
  have hRealEqTrue := ENNReal.toReal_mono (by finiteness) hmainA
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hN.le,
    ENNReal.toReal_ofReal hInvAntiEq_2.le, ENNReal.toReal_ofReal hIdealEqPosOfNeZero.le, ENNReal.coe_toReal, ENNReal.toReal_ofNat] at hRealEqTrue
  rw [← volumeToReal_5] at hRealEqTrue
  set matrixAux_60 := m.toReal with matrixToReal
  have hMultiplicityEqBy : 0 ≤ matrixAux_60 := ENNReal.toReal_nonneg
  have hNNRealEq_7 : ε * ρ * R = ρ ^ 2 := by rw [maxAux_118]; field_simp
  have hP : (36 : ℝ) ^ d * (ρ ^ d) ^ 2 = |(discr F : ℝ)| * N ^ 2 := by
    have : (6 * ρ) ^ d = K := hasCompactSupportAux_7
    rw [derivAux_4, mul_pow] at this
    have pointsAux_13 : (36 : ℝ) ^ d = (6 ^ d) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [pointsAux_13, ← mul_pow, this, mul_pow, Real.sq_sqrt (abs_nonneg _)]
  have hrhs : (c : ℝ) * (ε * ρ) ^ d * (2 * c * R ^ d) = 2 * (c : ℝ) ^ 2 * (ρ ^ d) ^ 2 := by
    have : (ε * ρ) ^ d * R ^ d = (ρ ^ d) ^ 2 := by
      rw [← mul_pow, hNNRealEq_7, ← pow_mul, ← pow_mul, mul_comm]
    linear_combination 2 * (c : ℝ) ^ 2 * this
  rw [hrhs] at hRealEqTrue
  have hnum := convexBodyLTFactorLtFinrank F
  rw [← submodAux_696, ← hSubEqD] at hnum
  have hkeyAux : matrixAux_60 * volumeToReal_4 * 36 ^ d * N ^ 2 ≤ 2 * (c : ℝ) ^ 2 * |(discr F : ℝ)| * N ^ 2 := by
    have hPowEq_346 : (0 : ℝ) < 36 ^ d := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hRealEqTrue hPowEq_346.le]
  have hCoeffEqLeOfMulLeMulRight : matrixAux_60 * volumeToReal_4 * 36 ^ d ≤ 2 * (c : ℝ) ^ 2 * |(discr F : ℝ)| := le_of_mul_le_mul_right hkeyAux (by positivity)
  have hfinalImpl : 2 * matrixAux_60 < volumeToReal_4 := by
    have hPowEq_346 : (0 : ℝ) < 36 ^ d := by positivity
    have : 2 * matrixAux_60 * volumeToReal_4 * 36 ^ d < volumeToReal_4 * volumeToReal_4 * 36 ^ d := by
      rw [← hNrComplexPlacesEqDiscr] at hCoeffEqLeOfMulLeMulRight
      have hV2 : 0 < volumeToReal_4 ^ 2 := by positivity
      nlinarith [mul_lt_mul_of_pos_left hnum hV2]
    have h' : (2 * matrixAux_60) * (volumeToReal_4 * 36 ^ d) < volumeToReal_4 * (volumeToReal_4 * 36 ^ d) := by linarith [this]
    exact lt_of_mul_lt_mul_right h' (by positivity)
  have hMulLtN : 2 * m ≠ ⊤ := ENNReal.mul_ne_top (by simp) hmtop
  rw [← ENNReal.toReal_lt_toReal hMulLtN hVolumeNeFiniteness, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  exact hfinalImpl
end Arithmetic.AllDegreesForm
end

section -- P.M79095
namespace Arithmetic.AllDegreesForm
open Matrix
/-- 构造满足和式条件的 r。 -/ theorem sumEq_89 {d N : ℕ} (M : Matrix (Fin d) (Fin N) ℤ) :
    ∃ (r : ℕ) (w : Fin r → Fin N → ℤ) (ρ : (Fin N → ℤ) →ₗ[ℤ] (Fin N → ℤ)), LinearIndependent ℝ (fun l i => ((M.mulVec (w l)) i : ℝ)) ∧
      (∀ z, M.mulVec (ρ z) = 0) ∧ (∀ k, M.mulVec k = 0 → ρ k = k) ∧ ∀ z, ∃ a : Fin r → ℤ, z = ρ z + ∑ l, a l • w l := by
  classical
  let f : (Fin N → ℤ) →ₗ[ℤ] (Fin d → ℤ) := M.mulVecLin
  obtain ⟨r, U⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin d)) (LinearMap.range f)
  choose w hw using fun l => LinearMap.mem_range.1 (U l).2
  let ρ : (Fin N → ℤ) →ₗ[ℤ] (Fin N → ℤ) := LinearMap.id - Fintype.linearCombination ℤ w ∘ₗ U.equivFun.toLinearMap ∘ₗ f.rangeRestrict
  have hρ : ∀ z, ρ z = z - ∑ l, U.equivFun (f.rangeRestrict z) l • w l := by
    intro z
    simp only [ρ, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, Fintype.linearCombination_apply]
  refine ⟨r, w, ρ, ?_, fun z => ?_, fun k hk => ?_, fun z => ⟨_, (sub_add_cancel z _).symm.trans
    (congrArg (· + _) (hρ z).symm)⟩⟩
  · have hU : LinearIndependent ℤ (fun l => ((U l : LinearMap.range f) : Fin d → ℤ)) := U.linearIndependent.map' (LinearMap.range f).subtype (Submodule.ker_subtype _)
    have h := linearIndependent_algebraMap_comp_iff (S := ℝ).2 hU
    convert h using 1
    funext l i
    simp [← hw l, f]
  · have h := U.sum_equivFun (f.rangeRestrict z)
    have h' := congrArg Subtype.val h
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h'
    change f (ρ z) = 0
    rw [hρ, map_sub, map_sum]
    simp only [map_zsmul, hw]
    rw [h']
    exact sub_self _
  · have h0 : f.rangeRestrict k = 0 := Subtype.ext hk
    rw [hρ, h0]
    simp
end Arithmetic.AllDegreesForm
end

section -- P.M24622
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module NumberField.InfinitePlace NumberField.mixedEmbedding Submodule
open scoped nonZeroDivisors Classical
variable {F : Type} [Field F] [NumberField F]
/-- 给出 mixedSpaceEuclidean 的逐点定义。 -/ private def mixedSpaceEuclidean (N : InfinitePlace F → ℝ) : mixedSpace F →ₗ[ℝ] euclidean.mixedSpace F :=
  (euclidean.toMixed F).symm.toLinearEquiv.toLinearMap ∘ₗ
    LinearMap.mulLeft ℝ ((fun w ↦ (N w.1)⁻¹, fun w ↦ ((N w.1)⁻¹ : ℂ)) : mixedSpace F)
/-- 给出 normAtPlace w x 的上界。 -/ private lemma normAtPlaceLeNorm {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w) (w : InfinitePlace F)
    (x : mixedSpace F) : normAtPlace w x ≤ N w * ‖mixedSpaceEuclidean N x‖ := by
  have hw := hN w
  rw [← div_le_iff₀' hw]
  by_cases hr : IsReal w
  · calc normAtPlace w x / N w = ‖(mixedSpaceEuclidean N x).fst ⟨w, hr⟩‖ := by
          rw [normAtPlace_apply_of_isReal hr]
          simp [mixedSpaceEuclidean, euclidean.toMixed, abs_of_pos hw, div_eq_inv_mul]
      _ ≤ ‖(mixedSpaceEuclidean N x).fst‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖mixedSpaceEuclidean N x‖ := WithLp.norm_fst_le (x := mixedSpaceEuclidean N x)
  · have hc := not_isReal_iff_isComplex.mp hr
    calc normAtPlace w x / N w = ‖(mixedSpaceEuclidean N x).snd ⟨w, hc⟩‖ := by
          rw [normAtPlace_apply_of_isComplex hc]
          simp [mixedSpaceEuclidean, euclidean.toMixed, abs_of_pos hw, div_eq_inv_mul]
      _ ≤ ‖(mixedSpaceEuclidean N x).snd‖ := PiLp.norm_apply_le _ _
      _ ≤ ‖mixedSpaceEuclidean N x‖ := WithLp.norm_snd_le (x := mixedSpaceEuclidean N x)
/-- 求出 Fintype.card (Free.ChooseBasisIndex ℤ I) 的等价表达式。 -/ private lemma cardEqFinrank_12 (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) :
    Fintype.card (Free.ChooseBasisIndex ℤ I) = finrank ℚ F := (finrank_eq_card_basis (basisOfFractionalIdeal F I)).symm
/-- 用basisOfFractionalIdeal定义 basisFinrank_8。 -/ private def basisFinrank_8 (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) : Basis (Fin (finrank ℚ F)) ℚ F :=
  (basisOfFractionalIdeal F I).reindex (Fintype.equivFinOfCardEq (cardEqFinrank_12 I))
/-- 给出 Real.exp (-logRootDiscr F) 的上界。 -/ private lemma expLeDiscr {a P : ℝ} (ha : 0 < a) (hP : a ≤ P) :
    Real.exp (-logRootDiscr F) ≤ (P / (a * |(discr F : ℝ)|)) ^ (finrank ℚ F : ℝ)⁻¹ := by
  have hD : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have h1 : Real.exp (-logRootDiscr F) = |(discr F : ℝ)|⁻¹ ^ (finrank ℚ F : ℝ)⁻¹ := by
    rw [Real.rpow_def_of_pos (inv_pos.mpr hD), Real.log_inv, logRootDiscr]
    congr 1; ring
  rw [h1]
  refine Real.rpow_le_rpow (inv_nonneg.mpr hD.le) ?_ (by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc |(discr F : ℝ)|⁻¹ * (a * |(discr F : ℝ)|) = a := by field_simp
    _ ≤ P := hP
/-- 构造满足维数条件的 u。 -/ private theorem normAtPlaceLeMul (I : (FractionalIdeal (𝓞 F)⁰ F)ˣ) {N : InfinitePlace F → ℝ} (hN : ∀ w, 0 < N w)
    (hnorm : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult)
    (x : mixedSpace F) : ∃ u ∈ (I : FractionalIdeal (𝓞 F)⁰ F), ∀ w, normAtPlace w (x - mixedEmbedding F u) ≤ finrankExp F * N w := by
  set d := finrank ℚ F
  set l := logRootDiscr F
  set b : Fin d → euclidean.mixedSpace F := fun i ↦ euclideanMixedSpace F N (basisFinrank_8 I i)
  have hd : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr finrank_pos
  have hsdImpl : 0 < √(d : ℝ) := Real.sqrt_pos.mpr (by linarith)
  have hl := Real.exp_pos l
  have hli : LinearIndependent ℝ b := linearIndependentGt F N (fun w ↦ (hN w).ne') _ (basisFinrank_8 I).linearIndependent
  have hspanA : span ℤ (Set.range b) = (span ℤ (Set.range (basisFinrank_8 I))).map (euclideanMixedSpace F N).toIntLinearMap := by
    rw [← span_image, ← Set.range_comp]; rfl
  have hsub : euclideanMixedSpace F N '' (I : Set F) ⊆ span ℤ (Set.range b) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [hspanA]
    refine mem_map_of_mem ?_
    rw [basisFinrank_8, Basis.range_reindex]
    exact (mem_span_basisOfFractionalIdeal F).mpr hu
  have hI0 : (0 : ℝ) < ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) := by
    have h0 := FractionalIdeal.absNorm_nonneg (I : FractionalIdeal (𝓞 F)⁰ F)
    have h1 : FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 := fun h ↦ Units.ne_zero I (FractionalIdeal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast lt_of_le_of_ne h0 (Ne.symm h1)
  set ρ := Real.exp l / √(d : ℝ)
  have hρ : ∀ y ∈ span ℝ (Set.range b), y ≠ 0 → ArithAllDegreesFormCond_5 (span ℤ (Set.range b)) y → 1 ≤ ρ * ‖y‖ := by
    intro y _ hy0 distAux_13
    have hDistEq_11 : ArithAllDegreesFormCond_5 (span ℤ (euclideanMixedSpace F N '' (I : Set F))) y := fun z hz ↦ distAux_13 z (span_le.mpr hsub hz)
    have key := finrankLeNorm F I (Units.ne_zero I) N hN y hy0 hDistEq_11
    have hexpAux := expLeDiscr (F := F) hI0 hnorm
    calc (1 : ℝ) = ρ * (√(d : ℝ) * Real.exp (-l)) := by
          simp only [ρ, Real.exp_neg]; field_simp
      _ ≤ ρ * ‖y‖ := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ key) (by positivity)
          exact mul_le_mul_of_nonneg_left hexpAux hsdImpl.le
  have hx : mixedSpaceEuclidean N x ∈ span ℝ (Set.range b) := by
    rw [hli.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, euclidean.finrank])]
    exact mem_top
  obtain ⟨v, hvAux, hxv⟩ := spanLeMul _ hli ρ hρ _ hx
  rw [hspanA] at hvAux
  obtain ⟨z, hz, rfl⟩ := hvAux
  rw [basisFinrank_8, Basis.range_reindex] at hz
  refine ⟨z, (mem_span_basisOfFractionalIdeal F).mp hz, fun w ↦ ?_⟩
  have hw := hN w
  have hMixedEmbeddingEqBy : ‖mixedSpaceEuclidean N (x - mixedEmbedding F z)‖ ≤ d * √(d : ℝ) * ρ / 2 := by
    rw [map_sub]; exact hxv
  have hr : (d : ℝ) * √(d : ℝ) * ρ / 2 = d * Real.exp l / 2 := by simp only [ρ]; field_simp
  have hc : (d : ℝ) * Real.exp l / 2 ≤ finrankExp F := by
    have h1 : (d : ℝ) ≤ d ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 hl.le
    have h3 : 0 ≤ (d : ℝ) * Real.exp l := by positivity
    rw [finrankExp]
    show (d : ℝ) * Real.exp l / 2 ≤ 2 * (d : ℝ) ^ 2 * Real.exp l
    linarith
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc normAtPlace w (x - mixedEmbedding F z) ≤ N w * ‖mixedSpaceEuclidean N (x - mixedEmbedding F z)‖ := normAtPlaceLeNorm hN w _
    _ ≤ N w * (d * √(d : ℝ) * ρ / 2) := mul_le_mul_of_nonneg_left hMixedEmbeddingEqBy hw.le
    _ ≤ finrankExp F * N w := by rw [hr, mul_comm]; exact mul_le_mul_of_nonneg_right hc hw.le
/-- 由 F 推出 NumFieldFractionalIdealCond_2。 -/ theorem hnormUnits : NumFieldFractionalIdealCond_2 := by
  intro F _ _ I N hI hN hnorm x
  exact normAtPlaceLeMul (Units.mk0 I hI) hN hnorm x
end Arithmetic.AllDegreesForm
end
end

section -- P.M28107
namespace Arithmetic.AllDegreesForm
open NumberField Module NumberField.mixedEmbedding
/-- 证明 finrankExp F 为正。 -/ private lemma valuePos_38 (F : Type) [Field F] [NumberField F] : 0 < finrankExp F := by
  unfold finrankExp
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  positivity
/-- 用线性估计证明条件 NumFieldFractionalIdealCond。 -/ theorem hnormValuePos : NumFieldFractionalIdealCond := by
  intro F _ _ I N hI hN hnorm
  set μ := finrankExp F
  have hμ : 0 < μ := valuePos_38 F
  obtain ⟨u, hu, aevalAux_80⟩ := hnormUnits F I N hI hN hnorm
    (mixedSpaceOfRealSpace (fun w => 2 * μ * N w))
  refine ⟨u, hu, fun w => ?_⟩
  have hx : normAtPlace w (mixedSpaceOfRealSpace (fun w => 2 * μ * N w)) = 2 * μ * N w := normAtPlace_mixedSpaceOfRealSpace (by have := hN w; positivity)
  have hu' : normAtPlace w (mixedEmbedding F u) = w u := normAtPlace_apply w u
  have h1 := normAtPlace_add_le w
    (mixedSpaceOfRealSpace (fun w => 2 * μ * N w) - mixedEmbedding F u) (mixedEmbedding F u)
  have h2 := normAtPlace_add_le w (mixedSpaceOfRealSpace (fun w => 2 * μ * N w))
    (-(mixedSpaceOfRealSpace (fun w => 2 * μ * N w) - mixedEmbedding F u))
  rw [sub_add_cancel, hx, hu'] at h1
  rw [← sub_eq_add_neg, sub_sub_cancel, hx, normAtPlace_neg, hu'] at h2
  have := aevalAux_80 w
  constructor <;> linarith
end Arithmetic.AllDegreesForm
end

section -- P.M32013
namespace Arithmetic.AllDegreesForm
open NumberField Module
/-- 改写后证明条件 NumFieldInfinitePlaceCond。 -/ theorem huFractionalIdeal : NumFieldInfinitePlaceCond := by
  intro F _ _ a u hu
  have hu' : (u : F) ≠ 0 := by exact_mod_cast hu
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F := FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) (u : F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hu'
  have hN : ∀ w : InfinitePlace F, 0 < w (u : F) := fun w => w.pos_iff.mpr hu'
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, w (u : F) ^ w.mult := by
    rw [hI, FractionalIdeal.absNorm_span_singleton, InfinitePlace.prod_eq_abs_norm]
  obtain ⟨v, hvAux, aevalAux_80⟩ := hnormUnits F I (fun w => w (u : F)) hI0 hN hnorm (mixedEmbedding F (a : F))
  obtain ⟨c, rfl⟩ := (FractionalIdeal.mem_spanSingleton (nonZeroDivisors (𝓞 F))).mp hvAux
  refine ⟨c, fun w => ?_⟩
  have h := aevalAux_80 w
  rw [← map_sub, mixedEmbedding.normAtPlace_apply] at h
  simpa [Algebra.smul_def] using h
end Arithmetic.AllDegreesForm
end

section -- P.M35994
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 选取 e 使 ψ (e j) = b' j。 -/ theorem existsBasis_2 {M E : Type} [AddCommGroup M] [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (ψ : M →+ E) (hψ : Function.Injective ψ) (v : Basis (Fin n) ℤ M) (hvAux : LinearIndependent ℝ (ψ ∘ v))
    (b' : Fin n → E) (hspanA : Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range (ψ ∘ v))) : ∃ e : Basis (Fin n) ℤ M, ∀ j, ψ (e j) = b' j := by
  have hR : Submodule.span ℝ (Set.range b') = Submodule.span ℝ (Set.range (ψ ∘ v)) := by
    rw [← Submodule.span_span_of_tower ℤ ℝ (Set.range b'), hspanA, Submodule.span_span_of_tower]
  have hb : LinearIndependent ℝ b' := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hR, ← Set.finrank]
    exact (linearIndependent_iff_card_eq_finrank_span.1 hvAux)
  have hU : ArithAllDegreesFormCond_18 (1 : Matrix (Fin n) (Fin n) ℤ) := ⟨fun i => Matrix.one_apply_eq i, fun i j hij => Matrix.one_apply_ne hij.ne⟩
  obtain ⟨e, he⟩ := sumEq_54 ψ hψ v b' hb hspanA 1 hU
  refine ⟨e, fun j => ?_⟩
  rw [he j]
  simp [Matrix.one_apply]
end Arithmetic.AllDegreesForm
end
end

section -- P.M00546
namespace Arithmetic.AllDegreesForm
open scoped InnerProductSpace
open InnerProductSpace Submodule
/-- 给出 ∑ l ∈ Finset.range (m + 1), w l 的上界。 -/ private lemma rangeLeHarmonic (g : ℝ) (w : ℕ → ℝ) (n : ℕ) (h0 : w 0 ≤ 0)
    (hrec : ∀ m, m < n → ((m : ℝ) + 1) * w m ≤ ((m : ℝ) + 1) * g + ∑ l ∈ Finset.range (m + 1), w l) :
    ∀ m, m < n → ∑ l ∈ Finset.range (m + 1), w l ≤ g * ((m : ℝ) + 1) * harmonic m := by
  intro m
  induction m with
  | zero => intro _; simpa [harmonic_zero] using h0
  | succ m ih =>
    intro hm
    have hS := ih (by omega)
    have hr := hrec (m + 1) hm
    rw [Finset.sum_range_succ] at hr ⊢
    rw [harmonic_succ]
    push_cast at hr ⊢
    have ha : (0 : ℝ) < m + 1 := by positivity
    have e : ((m : ℝ) + 1) * (g * ((m : ℝ) + 1 + 1) * ((harmonic m : ℝ) + ((m : ℝ) + 1)⁻¹)) = ((m : ℝ) + 1 + 1) * (g * ((m : ℝ) + 1) * harmonic m + g) := by
      field_simp
    have hm2Aux : (0 : ℝ) ≤ (m : ℝ) + 1 + 1 := by positivity
    have key := mul_le_mul_of_nonneg_left hS hm2Aux
    refine le_of_mul_le_mul_left ?_ ha
    rw [e]
    nlinarith
/-- 清除分母后证明 w m ≤ g * (1 + harmonic m)。 -/ private lemma harmonicBound (g : ℝ) (hg : 0 ≤ g) (w : ℕ → ℝ) (n : ℕ) (h0 : w 0 ≤ 0)
    (hrec : ∀ m, m < n → ((m : ℝ) + 1) * w m ≤ ((m : ℝ) + 1) * g + ∑ l ∈ Finset.range (m + 1), w l) : ∀ m, m < n → w m ≤ g * (1 + harmonic m) := by
  intro m hm
  cases m with
  | zero => simpa [harmonic_zero] using h0.trans hg
  | succ m =>
    have hS := rangeLeHarmonic g w n h0 hrec m (by omega)
    have hr := hrec (m + 1) hm
    rw [Finset.sum_range_succ] at hr
    rw [harmonic_succ]
    push_cast at hr ⊢
    have ha : (0 : ℝ) < m + 1 := by positivity
    have e : ((m : ℝ) + 1) * (g * (1 + ((harmonic m : ℝ) + ((m : ℝ) + 1)⁻¹))) = ((m : ℝ) + 1 + 1) * g + g * ((m : ℝ) + 1) * harmonic m := by
      field_simp
      ring
    refine le_of_mul_le_mul_left ?_ ha
    rw [e]
    nlinarith
/-- 逐步推得条件 NormedAddCommGroupInnerProduct_10。 -/ theorem logGramSchmidt : NormedAddCommGroupInnerProduct_10 := by
  intro E _ _ d b hb hLogLeZ_2 i j hij
  set x : ℕ → ℝ := fun k => if h : k < d then Real.log ‖gramSchmidt ℝ b ⟨k, h⟩‖ else 0 with hx
  have hpos : ∀ k, 0 < ‖gramSchmidt ℝ b k‖ := fun k => norm_pos_iff.2 (gramSchmidt_ne_zero k hb)
  have hxk : ∀ k : Fin d, x k = Real.log ‖gramSchmidt ℝ b k‖ := fun k => by simp [hx, k.isLt]
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Fin.pos i).ne'
  set g := Real.log d / 2 with hg
  have hg0 : 0 ≤ g := by have := Real.log_nonneg hd; positivity
  have icc_28 : ∀ k : Fin d, k ≤ j → ((((j : ℕ) - k + 1 : ℕ) : ℝ)) * x k ≤ (((j : ℕ) - k + 1 : ℕ) : ℝ) * g + ∑ l ∈ Finset.Icc (k : ℕ) j, x l := by
    intro k hk
    have h := gramSchmidtLeIcc b hb hLogLeZ_2 k j hk
    have hM : (0 : ℝ) < (((j : ℕ) - k + 1 : ℕ) : ℝ) := by positivity
    have hl := Real.log_le_log (pow_pos (hpos k) _) h
    rw [Real.log_mul (pow_pos (Real.sqrt_pos.2 hM) _).ne' (Finset.prod_pos fun l _ => hpos l).ne', Real.log_pow, Real.log_pow, Real.log_sqrt hM.le,
      Real.log_prod fun l _ => (hpos l).ne'] at hl
    have hsum : ∑ l ∈ Finset.Icc k j, Real.log ‖gramSchmidt ℝ b l‖ = ∑ l ∈ Finset.Icc (k : ℕ) j, x l := by
      rw [← Fin.map_valEmbedding_Icc, Finset.sum_map]
      simp [hxk]
    have hMdImpl : Real.log (((j : ℕ) - k + 1 : ℕ) : ℝ) / 2 ≤ g := by
      have : (((j : ℕ) - k + 1 : ℕ) : ℝ) ≤ d := by exact_mod_cast (by omega : (j : ℕ) - k + 1 ≤ d)
      have := Real.log_le_log hM this
      rw [hg]; linarith
    rw [hsum] at hl
    rw [hxk k]
    push_cast at hl hMdImpl ⊢
    nlinarith [mul_le_mul_of_nonneg_left hMdImpl hM.le]
  set w : ℕ → ℝ := fun m => x ((j : ℕ) - m) - x j with hw
  have hrec : ∀ m, m < (j : ℕ) + 1 → ((m : ℝ) + 1) * w m ≤ ((m : ℝ) + 1) * g + ∑ l ∈ Finset.range (m + 1), w l := by
    intro m hm
    have hk := icc_28 ⟨(j : ℕ) - m, by omega⟩ (by rw [Fin.le_def]; simp)
    have e1 : (j : ℕ) - ((j : ℕ) - m) + 1 = m + 1 := by omega
    simp only [e1] at hk
    have e2 : ∑ l ∈ Finset.range (m + 1), x ((j : ℕ) - l) = ∑ l ∈ Finset.Icc ((j : ℕ) - m) j, x l := by
      refine Finset.sum_nbij' (fun l => (j : ℕ) - l) (fun k => (j : ℕ) - k) ?_ ?_ ?_ ?_ ?_
      · intro l hl; simp only [Finset.mem_range, Finset.mem_Icc] at hl ⊢; omega
      · intro l hl; simp only [Finset.mem_range, Finset.mem_Icc] at hl ⊢; omega
      · intro l hl; simp only [Finset.mem_range] at hl; omega
      · intro l hl; simp only [Finset.mem_Icc] at hl; omega
      · intro l _; rfl
    have e3A : ∑ l ∈ Finset.range (m + 1), w l = ∑ l ∈ Finset.range (m + 1), x ((j : ℕ) - l) - (m + 1) * x j := by
      simp [hw, Finset.sum_sub_distrib]
    have e4 : w m = x ((j : ℕ) - m) - x j := rfl
    rw [e3A, e2, e4]
    push_cast at hk
    nlinarith
  have h0 : w 0 ≤ 0 := by simp [hw]
  have hij' : (j : ℕ) - ((j : ℕ) - i) = i := by have := Fin.le_def.1 hij; omega
  have hmainA := harmonicBound g hg0 w ((j : ℕ) + 1) h0 hrec ((j : ℕ) - i) (by omega)
  have hH := harmonic_le_one_add_log ((j : ℕ) - i)
  have diffExp : Real.log (((j : ℕ) - i : ℕ) : ℝ) ≤ Real.log d := by
    rcases Nat.eq_zero_or_pos ((j : ℕ) - i) with h | h
    · rw [h]; simpa using Real.log_nonneg hd
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast (by omega : (j : ℕ) - i ≤ d))
  have hLogEqBy_122 : x i - x j ≤ Real.log d * (1 + Real.log d / 2) := by
    have e : w ((j : ℕ) - i) = x i - x j := by simp [hw, hij']
    rw [← e]
    calc w ((j : ℕ) - i) ≤ g * (1 + harmonic ((j : ℕ) - i)) := hmainA
      _ ≤ g * (2 + Real.log d) := by
        apply mul_le_mul_of_nonneg_left _ hg0; linarith
      _ = Real.log d * (1 + Real.log d / 2) := by rw [hg]; ring
  rw [hxk i, hxk j] at hLogEqBy_122
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc ‖gramSchmidt ℝ b i‖ = Real.exp (Real.log ‖gramSchmidt ℝ b i‖) := (Real.exp_log (hpos i)).symm
    _ ≤ Real.exp (Real.log d * (1 + Real.log d / 2) + Real.log ‖gramSchmidt ℝ b j‖) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp (Real.log d * (1 + Real.log d / 2)) * ‖gramSchmidt ℝ b j‖ := by
        rw [Real.exp_add, Real.exp_log (hpos j)]
end Arithmetic.AllDegreesForm
end

section -- P.M37283
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module InnerProductSpace
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 改写后证明 house x ≤ ‖euclideanMixedSpace F 1 x‖。 -/ private theorem houseLeNorm (x : F) : house x ≤ ‖euclideanMixedSpace F 1 x‖ := by
  have h := normEqInfinitePlace_3 F 1 x
  unfold house
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg (euclideanMixedSpace F 1 x))).2 fun σ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 ?_
  rw [h]
  simpa using Finset.single_le_sum (f := fun w : InfinitePlace F => (w x) ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ (InfinitePlace.mk σ))
/-- 给出 ‖euclideanMixedSpace F 1 x‖ 的上界。 -/ private theorem normLeFinrank_2 (x : F) : ‖euclideanMixedSpace F 1 x‖ ≤ finrank ℚ F * house x := by
  have h := normEqInfinitePlace_3 F 1 x
  have hc : (Fintype.card (InfinitePlace F) : ℝ) ≤ finrank ℚ F := by
    rw [← Embeddings.card F ℂ]
    exact_mod_cast Fintype.card_le_of_surjective _ fun w : InfinitePlace F => ⟨w.embedding, w.mk_embedding⟩
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hs : ∑ w : InfinitePlace F, (w x / (1 : InfinitePlace F → ℝ) w) ^ 2 ≤ (finrank ℚ F * house x) ^ 2 := by
    calc ∑ w : InfinitePlace F, (w x / (1 : InfinitePlace F → ℝ) w) ^ 2
        ≤ ∑ _w : InfinitePlace F, house x ^ 2 := by
          refine Finset.sum_le_sum fun w _ => ?_
          rw [Pi.one_apply, div_one, ← w.norm_embedding_eq]
          exact pow_le_pow_left₀ (norm_nonneg _) (norm_embedding_le_house x _) 2
      _ = Fintype.card (InfinitePlace F) * house x ^ 2 := by simp
      _ ≤ (finrank ℚ F * house x) ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (hc.trans (le_self_pow₀ hd two_ne_zero)) (sq_nonneg _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity [house_nonneg x]) two_ne_zero).1 (h ▸ hs)
/-- 以 Real.exp (4 * (1 + Real.log d) ^ 2) 为上界。 -/ private theorem clogLeExp (d : ℕ) (hd : 0 < d) :
    (d : ℝ) * d * (d : ℝ) ^ Nat.clog 2 d * Real.exp (Real.log d * (1 + Real.log d / 2)) ≤ Real.exp (4 * (1 + Real.log d) ^ 2) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hl : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast hd)
  have hc : (Nat.clog 2 d : ℝ) ≤ 1 + 2 * Real.log d := by
    rcases Nat.lt_or_ge 1 d with h1 | h1
    · have h : ((2 : ℝ) ^ (Nat.clog 2 d).pred) < d := by exact_mod_cast Nat.pow_pred_clog_lt_self 2 h1
      have h' := Real.log_lt_log (by positivity) h
      rw [Real.log_pow] at h'
      have h2 := Real.log_two_gt_d9
      have h3 : (Nat.clog 2 d : ℝ) ≤ ((Nat.clog 2 d).pred : ℝ) + 1 := by
        exact_mod_cast (by rw [Nat.pred_eq_sub_one]; omega : Nat.clog 2 d ≤ (Nat.clog 2 d).pred + 1)
      have h4 : (0 : ℝ) ≤ ((Nat.clog 2 d).pred : ℝ) := Nat.cast_nonneg _
      nlinarith
    · obtain rfl : d = 1 := by omega
      simp
  have hpowA : (d : ℝ) ^ Nat.clog 2 d = Real.exp (Nat.clog 2 d * Real.log d) := by
    rw [Real.exp_nat_mul, Real.exp_log hd']
  rw [hpowA]
  nth_rewrite 1 [← Real.exp_log hd']
  nth_rewrite 2 [← Real.exp_log hd']
  rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right hc hl]
/-- 用反证法证明条件 NumFieldCond_13。 -/ theorem finrankFinrankPos_4 : NumFieldCond_13 := by
  intro F _ _
  set d := finrank ℚ F with hSubEqD
  have hd : 0 < d := Module.finrank_pos
  have hd1Aux : (1 : ℝ) ≤ d := by exact_mod_cast hd
  let ψ : 𝓞 F →+ euclidean.mixedSpace F := (euclideanMixedSpace F 1).comp (algebraMap (𝓞 F) F).toAddMonoidHom
  have honeA : ∀ a : 𝓞 F, a ≠ 0 → 1 ≤ ‖ψ a‖ := fun a ha =>
    (one_le_house_of_isIntegral (RingOfIntegers.isIntegral_coe a) (by simpa using ha)).trans (houseLeNorm _)
  have hinj : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun a h => by
    by_contra ha
    have h1 := honeA a ha
    rw [h, norm_zero] at h1
    linarith
  let e : Free.ChooseBasisIndex ℤ (𝓞 F) ≃ Fin d := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis (integralBasis F)).symm
  let v := (RingOfIntegers.basis F).reindex e
  have polynomialAeval_26 : (fun i => algebraMap (𝓞 F) F (v i)) = (integralBasis F).reindex e := by
    funext i
    simp [v, integralBasis_apply]
  have hvAux : LinearIndependent ℝ (ψ ∘ v) := linearIndependentGt F 1 (fun _ => one_ne_zero) _ (polynomialAeval_26 ▸ ((integralBasis F).reindex e).linearIndependent)
  obtain ⟨b, hb, hspanA, hLogLeZ_2⟩ := succNormBound _ d (ψ ∘ v) hvAux
  have hrange : Submodule.span ℤ (Set.range b) ≤ LinearMap.range ψ.toIntLinearMap := by
    rw [hspanA, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨v i, rfl⟩
  have hupAux : ∀ k, ‖gramSchmidt ℝ b k‖ ≤ d * Real.exp (logRootDiscr F) := by
    refine isLtLeDef _ d b _ hb hLogLeZ_2 fun y _ hy hSpanGtWithLp => ?_
    have hsub : Submodule.span ℤ (euclideanMixedSpace F 1 '' ((1 : FractionalIdeal (𝓞 F)⁰ F) : Set F)) ≤ Submodule.span ℤ (Set.range b) := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 F)⁰).1 hx
      rw [hspanA]
      change ψ a ∈ _
      rw [← v.sum_repr a, map_sum]
      exact Submodule.sum_mem _ fun i _ => by
        rw [map_zsmul]
        exact zsmul_mem (Submodule.subset_span (Set.mem_range_self (f := ⇑ψ ∘ ⇑v) i)) _
    have h := finrankLeNorm F 1 one_ne_zero 1 (fun _ => one_pos) y hy fun x hx => hSpanGtWithLp x (hsub hx)
    have hD : 0 < |(discr F : ℝ)| := abs_pos.2 (by exact_mod_cast discr_ne_zero F)
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, FractionalIdeal.absNorm_one, Rat.cast_one, one_mul] at h
    rw [Real.rpow_def_of_pos (by positivity), Real.log_div one_ne_zero hD.ne', Real.log_one, zero_sub, neg_mul, ← div_eq_mul_inv, ← logRootDiscr] at h
    have hs : 1 ≤ √(finrank ℚ F : ℝ) := Real.one_le_sqrt.2 hd1Aux
    have he := Real.exp_pos (-logRootDiscr F)
    calc (1 : ℝ) = Real.exp (logRootDiscr F) * Real.exp (-logRootDiscr F) := by rw [← Real.exp_add]; simp
      _ ≤ Real.exp (logRootDiscr F) * ‖y‖ := by gcongr; nlinarith
  have hΛ : 1 ≤ Real.exp (Real.log d * (1 + Real.log d / 2)) := Real.one_le_exp (mul_nonneg (Real.log_nonneg hd1Aux) (by linarith [Real.log_nonneg hd1Aux]))
  have hlowAux : ∀ k, 1 / Real.exp (Real.log d * (1 + Real.log d / 2)) ≤ ‖gramSchmidt ℝ b k‖ := by
    intro k
    have h0 := gramSchmidt_def'' ℝ b ⟨0, hd⟩
    rw [Finset.sum_eq_zero fun i hi => absurd (Fin.lt_def.1 (Finset.mem_Iio.1 hi)) (Nat.not_lt_zero _), add_zero]
      at h0
    obtain ⟨a, ha⟩ := hrange (Submodule.subset_span ⟨⟨0, hd⟩, rfl⟩)
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hb.ne_zero ⟨0, hd⟩ (by rw [← ha, map_zero])
    have h1 : 1 ≤ ‖gramSchmidt ℝ b ⟨0, hd⟩‖ := by
      rw [← h0, ← ha]
      exact honeA a ha0
    have h2 := logGramSchmidt _ d b hb hLogLeZ_2 ⟨0, hd⟩ k (Fin.le_def.2 (Nat.zero_le _))
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_comm (‖gramSchmidt ℝ b k‖) (Real.exp (Real.log d * (1 + Real.log d / 2)))]
  obtain ⟨U, hU, mulLeAdd, hcoord⟩ := clogBound b (by positivity) hupAux hlowAux
  obtain ⟨ω, hω⟩ := sumEq_54 ψ hinj v b hb hspanA U hU
  have hS := clogLeExp d hd
  have hK : (0 : ℝ) ≤ (d : ℝ) ^ Nat.clog 2 d := by positivity
  refine ⟨ω, fun j => ?_, fun a i => ?_⟩
  · have h := (houseLeNorm _).trans ((le_of_eq (congrArg norm (hω j))).trans (mulLeAdd j))
    calc house (algebraMap (𝓞 F) F (ω j)) ≤ d * (d : ℝ) ^ Nat.clog 2 d * (d * Real.exp (logRootDiscr F)) := h
      _ = (d * d * (d : ℝ) ^ Nat.clog 2 d) * 1 * Real.exp (logRootDiscr F) := by ring
      _ ≤ (d * d * (d : ℝ) ^ Nat.clog 2 d) * Real.exp (Real.log d * (1 + Real.log d / 2)) * Real.exp (logRootDiscr F) := by gcongr
      _ ≤ expLog F * Real.exp (logRootDiscr F) := by gcongr; exact hS
  · have hsum : ∑ k, (ω.repr a k : ℝ) • ∑ j, (U k j : ℝ) • b j = ψ a := by
      conv_rhs => rw [← ω.sum_repr a]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_zsmul, hω k, Int.cast_smul_eq_zsmul]
    have h := hcoord (fun k => (ω.repr a k : ℝ)) i
    rw [hsum] at h
    have hn := normLeFinrank_2 (algebraMap (𝓞 F) F a)
    rw [← hSubEqD] at hn
    change ‖ψ a‖ ≤ _ at hn
    have hh := house_nonneg (algebraMap (𝓞 F) F a)
    calc |(ω.repr a i : ℝ)| ≤ d * (d : ℝ) ^ Nat.clog 2 d * ‖ψ a‖ / (1 / Real.exp (Real.log d * (1 + Real.log d / 2))) := h
      _ ≤ d * (d : ℝ) ^ Nat.clog 2 d * (d * house (algebraMap (𝓞 F) F a)) / (1 / Real.exp (Real.log d * (1 + Real.log d / 2))) := by gcongr
      _ = (d * d * (d : ℝ) ^ Nat.clog 2 d * Real.exp (Real.log d * (1 + Real.log d / 2))) * house (algebraMap (𝓞 F) F a) := by field_simp
      _ ≤ expLog F * house (algebraMap (𝓞 F) F a) := by gcongr; exact hS
end Arithmetic.AllDegreesForm
end

section -- P.M31345
namespace Arithmetic.AllDegreesForm
open NumberField MvPolynomial IsDedekindDomain
/-- 证明 AbcStatement.logarithmicRadical x 非负。 -/ theorem abcStatementNonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.logarithmicRadical x := by
  unfold AbcStatement.logarithmicRadical
  exact div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)
/-- 清除分母后证明整赋值的等式。 -/ private lemma valuationEqIntVal {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
    (a b : 𝓞 F) (hb : b ≠ 0) : v.valuation F ((a : F) / b) = v.intValuation a / v.intValuation b ∧
      v.valuation F ((a : F) / b - 1) = v.intValuation (a - b) / v.intValuation b := by
  have hb' : (b : F) ≠ 0 := by exact_mod_cast hb
  have hsub : (a : F) / b - 1 = ((a - b : 𝓞 F) : F) / b := by
    push_cast
    field_simp
  rw [hsub, map_div₀, map_div₀]
  simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, and_self]
/-- 改写后证明整赋值的比较关系。 -/ private lemma heightOneSpectrumStrictBound_3 {F : Type} [Field F] [NumberField F] (r : 𝓞 F) (hr : r ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.intValuation r < 1}.Finite := by
  simp_rw [HeightOneSpectrum.intValuation_lt_one_iff_dvd]
  exact Ideal.finite_factors (by rwa [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot])
/-- 用反证法证明高度的比较关系。 -/ theorem mulLeAbcStatement {F : Type} [Field F] [NumberField F] (a b : 𝓞 F) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) :
    heightOneSpectrumIntVal_2 3 (X 0 * X 1 * (X 0 - X 1)) a b ≤ AbcStatement.logarithmicRadical ((a : F) / b) := by
  unfold heightOneSpectrumIntVal_2 AbcStatement.logarithmicRadical
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have heval : MvPolynomial.eval ![a, b] (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)) = a * b * (a - b) := by simp
  simp only [heval]
  have hr : a * b * (a - b) ≠ 0 := mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr hab)
  have indepAux_39 : {v : HeightOneSpectrum (𝓞 F) |
      v.intValuation (a * b * (a - b)) < max (v.intValuation a) (v.intValuation b) ^ 3} ⊆
      {v | v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1} := by
    intro v hvAux
    simp only [Set.mem_ofPred_eq] at hvAux ⊢
    by_contra! h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨e1, e2⟩ := valuationEqIntVal v a b hb
    have hbv : v.intValuation b ≠ 0 := v.intValuation_ne_zero b hb
    rw [e1, div_eq_one_iff_eq hbv] at h1
    rw [e2, div_eq_one_iff_eq hbv] at h2
    rw [map_mul, map_mul, h1, h2, max_self, pow_three, mul_assoc] at hvAux
    exact lt_irrefl _ hvAux
  have hRS : {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1} ⊆
      {v | v.intValuation (a * b * (a - b)) < 1} := by
    intro v hvAux
    simp only [Set.mem_ofPred_eq] at hvAux ⊢
    by_contra h
    rw [HeightOneSpectrum.intValuation_lt_one_iff_mem] at h
    have h3 : a - b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_left _ _ h')
    have h2 : b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h'))
    have h1 : a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h'))
    obtain ⟨e1, e2⟩ := valuationEqIntVal v a b hb
    rw [← HeightOneSpectrum.intValuation_eq_one_iff] at h1 h2 h3
    rw [e1, e2, h1, h2, h3, div_one] at hvAux
    simp at hvAux
  have hS := heightOneSpectrumStrictBound_3 (a * b * (a - b)) hr
  change ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
      v.intValuation (a * b * (a - b)) < max (v.intValuation a) (v.intValuation b) ^ 3}, Real.log (Ideal.absNorm v.asIdeal) ≤ ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) |
      v.valuation F ((a : F) / b) ≠ 1 ∨ v.valuation F ((a : F) / b - 1) ≠ 1}, Real.log (Ideal.absNorm v.asIdeal)
  rw [finsum_mem_eq_finite_toFinset_sum _ (hS.subset (indepAux_39.trans hRS)), finsum_mem_eq_finite_toFinset_sum _ (hS.subset hRS)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (by simpa using indepAux_39)
    fun _ _ _ => Real.log_natCast_nonneg _
end Arithmetic.AllDegreesForm
end

section -- P.M69347
namespace Arithmetic.AllDegreesForm
open NumberField Module
/-- 判别式为非零整数，故绝对值至少为一。取对数后除以域次数仍非负。 -/ theorem valueNonneg_11 (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscr F := by
  unfold logRootDiscr
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Real.log_nonneg
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs (discr_ne_zero F)
/-- 域次数是正整数，所以 1+log d 不小于一。 -/ private theorem oneLeLog_9 (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  linarith
/-- 利用上述非负性和乘方的单调性，逐项比较改变系数或指数后的误差界。 -/ theorem valueNonnegUnfold_2 : NumFieldLogCond := by
  intro F _ _
  have h1 := oneLeLog_9 F
  have h0 := valueNonneg_11 F
  unfold sizeMvPoly
  refine ⟨h0, fun B B' h => by gcongr, fun B => ?_, fun B c hc => by gcongr, fun B c => ?_⟩
  · exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [one_le_pow₀ (n := B) h1])
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · have := Nat.le_mul_of_pos_left B hc
      rw [Nat.cast_mul, mul_assoc]
      gcongr
end Arithmetic.AllDegreesForm
end

section -- P.M60703
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module
open scoped nonZeroDivisors
section Dual
variable {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] [DecidableEq ι] (ω : Basis ι ℤ (𝓞 F))
/-- 用localizationLocalization定义 basisFinrank_6。 -/ private def basisFinrank_6 : Basis ι ℚ F :=
  Basis.localizationLocalization ℚ ℤ⁰ F ω
/-- 用代数迹定义 basisFinrank。 -/ private def basisFinrank : Basis ι ℚ F :=
  (Algebra.traceForm ℚ F).dualBasis (traceForm_nondegenerate ℚ F) (basisFinrank_6 ω)
/-- 证明 basisFinrank_6 ω j = ((ω j : 𝓞 F) : F)。 -/ private theorem basisFinrankEq (j : ι) : basisFinrank_6 ω j = ((ω j : 𝓞 F) : F) :=
  Basis.localizationLocalization_apply ℚ ℤ⁰ F ω j
/-- 改写后证明代数迹的等式。 -/ private theorem traceEq_29 (k j : ι) :
    Algebra.trace ℚ F (basisFinrank ω k * basisFinrank_6 ω j) = if j = k then 1 else 0 := by
  rw [← Algebra.traceForm_apply]
  exact LinearMap.BilinForm.apply_dualBasis_left _ _ _ _
/-- 求出 Algebra.trace ℚ F (basisFinrank ω k * z) 的等价表达式。 -/ private theorem traceEqBasisFinrank (k : ι) (z : F) :
    Algebra.trace ℚ F (basisFinrank ω k * z) = (basisFinrank_6 ω).repr z k := by
  have h : (Algebra.traceForm ℚ F) (basisFinrank ω k) = (basisFinrank_6 ω).coord k := by
    refine (basisFinrank_6 ω).ext fun i => ?_
    rw [Algebra.traceForm_apply, traceEq_29, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
  have h' := LinearMap.congr_fun h z
  rwa [Algebra.traceForm_apply, Basis.coord_apply] at h'
/-- 改写后证明左端表达式等于 (ω.repr a k : ℚ)。 -/ private theorem traceEqRepr_2 (k : ι) (a : 𝓞 F) :
    Algebra.trace ℚ F (basisFinrank ω k * (a : F)) = (ω.repr a k : ℚ) := by
  rw [traceEqBasisFinrank]
  simp [basisFinrank_6]
/-- 改写后证明代数迹的等式。 -/ private theorem yEqTrace (y : F) :
    y = ∑ j, Algebra.trace ℚ F (y * basisFinrank_6 ω j) • basisFinrank ω j := by
  conv_lhs => rw [← (basisFinrank ω).sum_repr y]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [basisFinrank, LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply]
/-- 改写后证明和式的等式。 -/ private theorem basisFinrankEqOne : ∑ j, ((ω j : 𝓞 F) : F) * basisFinrank ω j = 1 := by
  rw [(basisFinrank ω).ext_elem_iff]
  intro i
  rw [basisFinrank, LinearMap.BilinForm.dualBasis_repr_apply, LinearMap.BilinForm.dualBasis_repr_apply,
    Algebra.traceForm_apply, Algebra.traceForm_apply, one_mul, Finset.sum_mul, map_sum, Algebra.trace_eq_matrix_trace (basisFinrank_6 ω), Matrix.trace]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag_apply, Algebra.leftMulMatrix_eq_repr_mul, ← traceEqBasisFinrank]
  simp only [basisFinrankEq, basisFinrank]
  congr 1
  ring
/-- 求出 (x : F) * basisFinrank ω k 的等价表达式。 -/ private theorem basisFinrankEqRepr (x : 𝓞 F) (k : ι) :
    (x : F) * basisFinrank ω k = ∑ j, ((ω.repr (x * ω j) k : ℤ) : F) * basisFinrank ω j := by
  conv_lhs => rw [yEqTrace ω ((x : F) * basisFinrank ω k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : Algebra.trace ℚ F ((x : F) * basisFinrank ω k * basisFinrank_6 ω j) = (ω.repr (x * ω j) k : ℚ) := by
    rw [← traceEqRepr_2, basisFinrankEq]
    congr 1
    push_cast
    ring
  rw [h, Rat.smul_def, Rat.cast_intCast]
/-- 改写后证明basisFinrank的归属条件。 -/ private theorem basisFinrankMemFractionalIdeal (k : ι) :
    basisFinrank ω k ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F) := by
  rw [FractionalIdeal.mem_dual one_ne_zero]
  intro z hz
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).mp hz
  refine ⟨ω.repr a k, ?_⟩
  rw [Algebra.traceForm_apply]
  have h := traceEqRepr_2 ω k a
  simpa using h.symm
/-- 选取 z 使 (z : F) = (δ : F) * basisFinrank ω k。 -/ private theorem basisFinrankEq_2 (δ : 𝓞 F) (hδ : δ ∈ differentIdeal ℤ (𝓞 F)) (k : ι) :
    ∃ z : 𝓞 F, (z : F) = (δ : F) * basisFinrank ω k := by
  have h1 : ((δ : 𝓞 F) : F) ∈ ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) := (FractionalIdeal.mem_coeIdeal _).mpr ⟨δ, hδ, rfl⟩
  rw [coeIdeal_differentIdeal ℤ ℚ F (𝓞 F)] at h1
  have h2 := FractionalIdeal.mul_mem_mul h1 (basisFinrankMemFractionalIdeal ω k)
  rw [inv_mul_cancel₀ (FractionalIdeal.dual_ne_zero ℤ ℚ one_ne_zero)] at h2
  exact (FractionalIdeal.mem_one_iff _).mp h2
/-- 逐步推得 𝓞 F, ∑ k, ω k * z k = δ 等条件。 -/ private theorem sumEqRepr (δ : 𝓞 F) (hδ : δ ∈ differentIdeal ℤ (𝓞 F)) :
    ∃ z : ι → 𝓞 F, ∑ k, ω k * z k = δ ∧ ∀ x : 𝓞 F, ∀ k, x * z k = ∑ j, ω.repr (x * ω j) k • z j := by
  choose z hz using basisFinrankEq_2 ω δ hδ
  have hz' : ∀ k, algebraMap (𝓞 F) F (z k) = algebraMap (𝓞 F) F δ * basisFinrank ω k := hz
  refine ⟨z, ?_, fun x k => ?_⟩
  · apply RingOfIntegers.coe_injective
    have h : ∑ j, algebraMap (𝓞 F) F δ * (algebraMap (𝓞 F) F (ω j) * basisFinrank ω j) = algebraMap (𝓞 F) F δ := by
      rw [← Finset.mul_sum]
      exact (congrArg (fun y : F => (δ : F) * y) (basisFinrankEqOne ω)).trans (mul_one _)
    rw [map_sum, ← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, hz']
    ring
  · apply RingOfIntegers.coe_injective
    have h : algebraMap (𝓞 F) F δ * (algebraMap (𝓞 F) F x * basisFinrank ω k) = ∑ j, algebraMap (𝓞 F) F δ * (((ω.repr (x * ω j) k : ℤ) : F) * basisFinrank ω j) := by
      rw [← Finset.mul_sum]
      exact congrArg (fun y : F => (δ : F) * y) (basisFinrankEqRepr ω x k)
    rw [map_sum, map_mul, hz', mul_left_comm, h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_zsmul, hz', zsmul_eq_mul]
    ring
end Dual
/-- 逐步推得条件 NumFieldDifferentIdealCond_3。 -/ theorem ringOfIntegersBasis_2 : NumFieldDifferentIdealCond_3 := by
  intro F _ _ δ x hδ
  classical
  set ω := RingOfIntegers.basis F
  obtain ⟨z, hsum, hmul⟩ := sumEqRepr ω δ hδ
  have hA : ∑ k, ω k • KaehlerDifferential.D ℤ (𝓞 F) (x * z k) = x • ∑ k, ω k • KaehlerDifferential.D ℤ (𝓞 F) (z k) + δ • KaehlerDifferential.D ℤ (𝓞 F) x := by
    rw [Finset.smul_sum, ← hsum, Finset.sum_smul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Derivation.leibniz]
    simp only [smul_add, smul_smul]
    rw [mul_comm (ω k) x]
  have hB : ∑ k, ω k • KaehlerDifferential.D ℤ (𝓞 F) (x * z k) = x • ∑ k, ω k • KaehlerDifferential.D ℤ (𝓞 F) (z k) := by
    simp only [hmul, map_sum, map_zsmul, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ∀ k, ω k • (ω.repr (x * ω j) k • KaehlerDifferential.D ℤ (𝓞 F) (z j)) = (ω.repr (x * ω j) k • ω k) • KaehlerDifferential.D ℤ (𝓞 F) (z j) := fun k => by
      rw [smul_assoc, smul_comm]
    rw [Finset.sum_congr rfl fun k _ => e k, ← Finset.sum_smul, ω.sum_repr, smul_smul]
  have h := hA.symm.trans hB
  simpa using h
end Arithmetic.AllDegreesForm
end
end

section -- P.M07280
noncomputable section
namespace Arithmetic.AllDegreesForm
open MvPolynomial TensorProduct
namespace KaehlerDifferentialCond
variable {R : Type} [CommRing R] {r : ℕ}
/-- 用归纳法证明左端表达式等于 aeval s P。 -/ theorem mvPolyEqAeval_50 (s : Fin r → R) (P : MvPolynomial (Fin r) ℤ) :
    (aeval (fun i => C (s i) + X i : Fin r → MvPolynomial (Fin r) R) P).coeff 0 = aeval s P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, eq_intCast, eq_intCast, ← map_intCast (C : R →+* MvPolynomial (Fin r) R), coeff_zero_C]
  | add p q hp hq => rw [map_add, MvPolynomial.coeff_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, mul_add, MvPolynomial.coeff_add, mul_comm _ (C (s i)), coeff_C_mul, hp, coeff_mul_X']
    simp [mul_comm]
/-- 求出 (A * B).coeff (Finsupp.single i 1) 的等价表达式。 -/ theorem coeffEq_187 (i : Fin r) (A B : MvPolynomial (Fin r) R) :
    (A * B).coeff (Finsupp.single i 1) = A.coeff 0 * B.coeff (Finsupp.single i 1) + A.coeff (Finsupp.single i 1) * B.coeff 0 := by
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  simp [Finset.Nat.antidiagonal_succ]
/-- 分情况证明 μ = 0 ∨ ∃ i, μ = Finsupp.single i 1。 -/ theorem finsuppEq_53 {μ : Fin r →₀ ℕ} (hμ : μ.degree < 2) :
    μ = 0 ∨ ∃ i, μ = Finsupp.single i 1 := by
  by_cases h : μ = 0
  · exact Or.inl h
  right
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp h
  have hle : Finsupp.single i 1 ≤ μ := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
  obtain ⟨ν, rfl⟩ := exists_add_of_le hle
  rw [map_add, Finsupp.degree_single] at hμ
  have hν : ν.degree = 0 := by omega
  rw [(Finsupp.degree_eq_zero_iff ν).mp hν, add_zero]
  exact ⟨i, rfl⟩
end KaehlerDifferentialCond
open KaehlerDifferentialCond in
/-- 逐步推得条件 KaehlerDifferentialCond。 -/ theorem letIMvPoly : KaehlerDifferentialCond := by
  intro R _ x hx r s hs
  letI : Algebra (MvPolynomial (Fin r) ℤ) R := (aeval s).toRingHom.toAlgebra
  have hmapAux : ∀ P : MvPolynomial (Fin r) ℤ, algebraMap (MvPolynomial (Fin r) ℤ) R P = aeval s P := fun _ => rfl
  have hsurj : Function.Surjective (algebraMap (MvPolynomial (Fin r) ℤ) R) := hs
  set T := (aeval (fun i => C (s i) + X i : Fin r → MvPolynomial (Fin r) R) : MvPolynomial (Fin r) ℤ →ₐ[ℤ] MvPolynomial (Fin r) R) with hT
  let d : Fin r → Derivation ℤ (MvPolynomial (Fin r) ℤ) R := fun i =>
    Derivation.mk'
      { toFun := fun P => (T P).coeff (Finsupp.single i 1)
        map_add' := fun P Q => by rw [map_add, MvPolynomial.coeff_add]
        map_smul' := fun c P => by rw [map_zsmul, MvPolynomial.coeff_smul, RingHom.id_apply] }
      (fun a b => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, coeffEq_187, Algebra.smul_def, hmapAux, hT, mvPolyEqAeval_50]
        ring)
  have hd : ∀ i P, d i P = (T P).coeff (Finsupp.single i 1) := fun _ _ => rfl
  obtain ⟨P₀, hP₀⟩ := hs x
  replace hP₀ : aeval s P₀ = x := hP₀
  have h1 : KaehlerDifferential.mapBaseChange ℤ (MvPolynomial (Fin r) ℤ) R
      (1 ⊗ₜ KaehlerDifferential.D ℤ (MvPolynomial (Fin r) ℤ) P₀) = 0 := by
    rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D, hmapAux]
    exact (congrArg _ hP₀).trans hx
  obtain ⟨c, hc⟩ :=
    (KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange ℤ (MvPolynomial (Fin r) ℤ) R hsurj _).mp h1
  obtain ⟨f, rfl⟩ := Ideal.toCotangent_surjective _ c
  rw [KaehlerDifferential.kerCotangentToTensor_toCotangent] at hc
  have rEqZero : aeval s f.1 = 0 := RingHom.mem_ker.mp f.2
  have evalPderiv_4 : ∀ i, d i f.1 = d i P₀ := by
    intro i
    have := congrArg (LinearMap.liftBaseChange R (d i).liftKaehlerDifferential) hc
    simpa only [LinearMap.liftBaseChange_tmul, Derivation.liftKaehlerDifferential_comp_D, one_smul] using this
  refine ⟨P₀ - f.1, fun μ hμ => ?_⟩
  rcases finsuppEq_53 hμ with rfl | ⟨i, rfl⟩
  · rw [mvPolyEqAeval_50, map_sub, hP₀, rEqZero, sub_zero, coeff_zero_C]
  · rw [coeff_C_of_ne_zero (Finsupp.single_ne_zero.mpr one_ne_zero), map_sub, coeff_sub, ← hd, ← hd, evalPderiv_4, sub_self]
end Arithmetic.AllDegreesForm
end
end

section -- P.M43045
noncomputable section
namespace Arithmetic.AllDegreesForm
open MvPolynomial
/-- 改写后证明条件 ArithAllDegreesFormCond_7。 -/ theorem aevalCEqIntCast : ArithAllDegreesFormCond_7 := by
  intro R _ m
  refine ⟨fun c => ?_, fun x y hx hy => ⟨?_, ?_, ?_⟩, fun m' x hm hx => ?_⟩
  · intro r s _
    refine ⟨C c, fun μ _ => ?_⟩
    rw [aeval_C, eq_intCast, map_intCast]
  · intro r s hs
    obtain ⟨P, hP⟩ := hx r s hs
    obtain ⟨Q, hQ⟩ := hy r s hs
    refine ⟨P + Q, fun μ hμ => ?_⟩
    rw [map_add, MvPolynomial.coeff_add, hP μ hμ, hQ μ hμ, ← MvPolynomial.coeff_add, ← map_add]
  · intro r s hs
    obtain ⟨P, hP⟩ := hx r s hs
    obtain ⟨Q, hQ⟩ := hy r s hs
    refine ⟨P - Q, fun μ hμ => ?_⟩
    rw [map_sub, coeff_sub, hP μ hμ, hQ μ hμ, ← coeff_sub, ← map_sub]
  · intro r s hs
    obtain ⟨P, hP⟩ := hx r s hs
    obtain ⟨Q, hQ⟩ := hy r s hs
    refine ⟨P * Q, fun μ hμ => ?_⟩
    rw [map_mul, map_mul C, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun ν hν => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hν
    have h1 : ν.1.degree ≤ μ.degree := by rw [← hν]; exact Finsupp.degree_mono le_self_add
    have h2 : ν.2.degree ≤ μ.degree := by rw [← hν]; exact Finsupp.degree_mono le_add_self
    rw [hP _ (lt_of_le_of_lt h1 hμ), hQ _ (lt_of_le_of_lt h2 hμ)]
  · intro r s hs
    obtain ⟨P, hP⟩ := hx r s hs
    exact ⟨P, fun μ hμ => hP μ (lt_of_lt_of_le hμ hm)⟩
end Arithmetic.AllDegreesForm
end
end

section -- P.M93406
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.ZeroNeTopSupMem
open SMS SMS.Sub CSys
variable {T : CSys} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.toSMS.Sub ι} {n : T.toSMS.Sub Unit}
/-- 用线性估计证明 φ 非负。 -/ theorem valueNonneg_80 {φ : ℝ} (h : T.scale φ T.o ≤ T.scale (-φ) T.o) : 0 ≤ φ := by
  have := (T.toLatSys.strictGtInt Unit).monotone
    (show (⟨_, hSTendstoMem φ smsSubMem2⟩ : T.L Unit) ≤ ⟨_, hSTendstoMem (-φ) smsSubMem2⟩ from h)
  simp only [intE6 _ smsSubMem2, Fintype.card_unit, Nat.cast_one] at this
  linarith
/-- 给出 T.rel (T.scale (-φ) S') (n.pow ι) 的上界。 -/ theorem relLeENNReal_6 (hS : T.IsPure S) (hS' : T.IsPure S') (h : S ≤ S') {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : T.scale φ T.o ≤ n) : T.rel (T.scale (-φ) S') (n.pow ι) ≤ ENNReal.ofReal (2 * φ * (T.locRank S' - T.locRank S)) + T.rel (T.scale (-φ) S) (n.pow ι) := by
  have ho : T.scale φ (T.o.pow ι) ≤ n.pow ι := by
    rw [univSupEq _ (T.L_le_C _ smsSubMem2)]
    exact relLe hn
  refine (T.relBd2 _ (T.scale (-φ) S ⊔ n.pow ι) _).trans (add_le_add ?_ (T.relE _ _).le)
  have hw := hS'.relLeReal2 hS (by positivity : 0 ≤ 2 * φ)
  rw [inf_eq_right.2 h, subA, ← relEqReal (-φ) hS'.1 ((T.C ι).sup_mem hS.1 (T.scaleC _ _ hSSIdMem)),
    supMemHSEq _ hS.1 (T.scaleC _ _ hSSIdMem), ← CSys.singleEqMul _ _ hSSIdMem, show -φ + 2 * φ = φ by ring] at hw
  exact (T.relBd _ (sup_le_sup_left ho _)).trans hw
end APF.ZeroNeTopSupMem
end
end

section -- P.M88024
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace APF.ZeroNeTopSupMem
open SMS SMS.Sub CSys
variable {T : CSys} {n : T.toSMS.Sub Unit}
variable {A A' B B' : T.toSMS.Sub Unit}
/-- 给出 dist x x' ^ 2 的上界。 -/ theorem oneLeCard (x x' : T.toLatSys.X) {φ : ℝ} (h₁ : T.scale φ T.o ≤ x.pt.1) (h₂ : x.pt.1 ≤ T.scale (-φ) T.o)
    (h₁' : T.scale φ T.o ≤ x'.pt.1) (h₂' : x'.pt.1 ≤ T.scale (-φ) T.o) : dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := by
  have hφ := valueNonneg_80 (h₁.trans h₂)
  set c := (T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal with hc
  have hpos : ∀ r, 0 ≤ drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r := fun r =>
    (add_nonneg) (dropNonneg _ _ r) (dropNonneg _ _ r)
  have hle : ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r) ≤ ∫ r in Ioi (0 : ℝ), (Iic (2 * φ)).indicator (fun _ => c) r := by
    refine integral_mono_of_nonneg (.of_forall hpos) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
      exact integrableOn_const measure_Ioc_lt_top.ne
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      by_cases hr' : r ≤ 2 * φ
      · rw [indicator_of_mem (mem_Iic.2 hr'), hc, ← dropEqRel x'.pt.2, ← dropEqRel x.pt.2]
        exact add_le_add (antitoneDrop x.pt.2 x'.pt.2 (le_of_lt hr)) (antitoneDrop x'.pt.2 x.pt.2 (le_of_lt hr))
      · have rA3 : φ + φ ≤ r := by linarith [not_le.1 hr']
        simp only [indicator_of_notMem  (show r ∉ Iic (2 * φ) from hr'), dropEqZero x'.pt.2 h₂ h₁' rA3, dropEqZero x.pt.2 h₂' h₁         rA3, add_zero, le_refl]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
    setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul] at hle
  rw [dist11, Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg hpos))]
  linarith
end APF.ZeroNeTopSupMem
end
end

section -- P.M58991
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 ZeroNeTopSupMem
namespace CSys
variable (T : CSys) {ι κ : Type} [Fintype ι] [Fintype κ]
variable {T} {S S' : T.toSMS.Sub ι} {n n' : T.toSMS.Sub Unit}
/-- 给出 |T.limTop2 S' n - T.limTop2 S n| 的上界。 -/ theorem subLeMul_2 (hS : T.IsPure S) (hS' : T.IsPure S') (h : S ≤ S') (hn : n ∈ T.L Unit) {φ : ℝ}
    (hb : T.BddDegA n φ) : |T.limTop2 S' n - T.limTop2 S n| ≤ φ * (T.locRank S' - T.locRank S) := by
  have hφ := valueNonneg_80 (hb.1.trans hb.2)
  have h₁ : (T.rel (T.scale (-φ) S) (n.pow ι)).toReal ≤ (T.rel (T.scale (-φ) S') (n.pow ι)).toReal :=
    ENNReal.toReal_mono (relNe14 hS' hn _) (T.relBd3 ((monotoneA _ hS.1 hS'.1).2 h) _)
  have h₂ := ENNReal.toReal_le_add (relLeENNReal_6 hS hS' h hφ hb.1) ENNReal.ofReal_ne_top
    (relNe14 hS hn _)
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.2 (hSLe hS' h)))] at h₂
  rw [comapNeE hS hn hb.2, comapNeE hS' hn hb.2, comapNeEqRel3 hS hn, comapNeEqRel3 hS' hn, abs_le]
  constructor <;> linarith
/-- 给出 dist x x' ^ 2 的上界。 -/ theorem distLeRel (x x' : T.toLatSys.X) {φ : ℝ} (h : T.BddDegA x.pt.1 φ) (h' : T.BddDegA x'.pt.1 φ) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := oneLeCard x x' h.1 h.2 h'.1 h'.2
end CSys
end APF
end
end

section -- P.M86677
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] {M : FMS.{0} K}
section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
end Ring
namespace Frobenius
variable (Λ : Frobenius K)
/-- 证明 (ackMem K).down f s = s。 -/ @[simp] theorem ackMembershipEqS (f : ℕ) (s : OnePoint K) : (ackMem K).down f s = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_fixed rfl f)
end Frobenius
end BinFm
end APF
end
end

section -- P.M38925
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] {M : FMS.{0} K}
namespace SatF
variable (𝔟 : SatF M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg
/-- 求出 𝔟.intSubr g z 的等价表达式。 -/ theorem matrixEq_317 {z : M.F} (h₀ : ∀ a ≤ 0, z.step a = ⊤) (h₁ : ∀ a > 1, z.step a = ⊥) :
    𝔟.intSubr g z = cPair (L2F.ofLatEl (𝔟.fiber (oneMat g))) z := by
  have hz : z.LowS (1 : ℕ) := ⟨fun a ha => h₀ a (by simp at ha; linarith), fun a ha => h₁ a (by simpa using ha)⟩
  rw [𝔟.step47 hg hz, L2F.stepE3, Nat.cast_one, sub_self, intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_)
  · rw [stepA5, 𝔟.add212 hg (q := 1) (h₀ _ (by simpa using ha.2)), 𝔟.arCoordEq hg, ite_eq_right ha.1.not_ge]
    simp [FMS.subCardEq]
  · rcases le_or_gt a 0 with h | h
    · rw [h₀ a h, inf_top_eq, ite_eq_left h, sub_self]
    · rw [h₁ a (not_le.1 fun h' => ha ⟨h, h'⟩), inf_bot_eq, ite_eq_right h.not_ge, CRL.val_bot, sub_zero]
end SatF
end BinFm
end APF
end
end

section -- P.M75561
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] {M : FMS.{0} K}
section PadicPure
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 lim3 : SatF M) (c c' : SaturatedFil M)
/-- 逐步推得 (c.fiber p).rankMes = (c.fiber p').rankMes。 -/
theorem SaturatedFil.stepHpEq {p p' : K × K} (hp : p ≠ 0) (hp' : p' ≠ 0) : (c.fiber p).rankMes = (c.fiber p').rankMes :=
  L2F.mesIciEq _ fun a => (L2F.rankstep _ a).trans (((c.step a).tendstoUniqueEq hp').trans ((c.step a).tendstoUniqueEq hp).symm)
include hg
/-- 求出 𝔟.intSubr g z 的等价表达式。 -/ theorem SatF.matrixEq_154 {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.intSubr g z = cPair (L2F.ofLatEl (𝔟.fiber (oneMat g))) z := by
  have rk : FMS.rank (𝔟.fiber (oneMat g)) = 𝔟.rank := 𝔟.tendstoUniqueEq fun h => hg (by
    rw [oneMat, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have mvPPoly4 := 𝔟.matrixEq_317 hg (z := z.shift (-a))
    (fun b hb => top_le_iff.1 (h₀ ▸ z.anti (by linarith))) fun b hb => h₁ _ (by linarith)
  rw [𝔟.natAbsEqAdd2 hg, L2F.matE26, L2F.matIdEq, FMS.subCardEq, rk] at mvPPoly4
  exact add_right_cancel mvPPoly4
end PadicPure
end BinFm
end APF
end
end

section -- P.M98024
end

section -- P.M47344
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace BiSupIoi
open RLat monEnd2
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FMS.{0} K}
variable [Infinite K]
omit [Infinite K] in
/-- 改写后证明 ENNReal.ofReal (a.toReal + b.toReal) = a + b。 -/ private theorem eNNRealEqAdd {a b : ℝ≥0∞} (ha : a ≠ ∞) (hb : b ≠ ∞) :
    ENNReal.ofReal (a.toReal + b.toReal) = a + b := by
  rw [← ENNReal.toReal_add ha hb, ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨ha, hb⟩)]
/-- 逐步推得 val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s)。 -/ theorem monoInfLeLe (x y : monEnd2 Λ M) (s : OnePoint K) : val (x ⊓ y) ≤ val (x.1 s ⊓ y.1 s) :=
  (evalEqEval2 s _).ge.trans (strictMonotoneLe ((ev s).monotone.map_inf_le x y))
/-- 以 rHEqSupp x + rHEqSupp y 为上界。 -/ theorem drop (x y : monEnd2 (Frobenius.ackMem K) M) (T : Finset (OnePoint K)) :
    rHEqSupp (x ⊔ y) + rHEqSupp (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ rHEqSupp x + rHEqSupp y := by
  rcases eq_or_ne (rHEqSupp x + rHEqSupp y) ∞ with top | fin
  · exact le_top.trans_eq top.symm
  obtain ⟨hx, hy⟩ := ENNReal.add_ne_top.1 fin
  have pos : ∀ s ∈ T, 0 ≤ val (x.1 s ⊓ y.1 s) - val (x ⊓ y) := fun s _ => sub_nonneg.2 (monoInfLeLe x y s)
  rw [← eNNRealEqAdd hx hy, ← ENNReal.ofReal_sum_of_nonneg pos]
  refine eNNRealBd25 (Finset.sum_nonneg pos) fun ε hε => ?_
  obtain ⟨η, hη, small⟩ : ∃ η > 0, 2 * η + T.card * (4 * η) = ε :=
    ⟨ε / (2 + T.card * 4), by positivity, by field_simp⟩
  have hT : 0 ≤ T.card * (4 * η) := by positivity
  obtain ⟨f, ⟨𝔞, ha, casesZero, derivationRatFunc_2⟩, 𝔟, hb, ny, valueEqZero_14⟩ := ((genEqEval x hx hη).and (genEqEval y hy hη)).exists
  obtain ⟨matrixCons, sr24⟩ := genBd7 casesZero ny
  have term : ∀ s ∈ T, val (x.1 s ⊓ y.1 s) - val (x ⊓ y) ≤ (FMS.rank (M := M) (𝔞.fiber (homCoords s) ⊓ 𝔟.fiber (homCoords s)) - (𝔞.degLeN 𝔟).rank) + 4 * η := fun s _ => by
    have h₁ := (iffMonotone ..).1 casesZero s
    have h₂ := (iffMonotone ..).1 ny s
    simp only [gen, SatF.at, Frobenius.ackMembershipEqS] at h₁ h₂
    have h₃ := addBd35 (x.1 s) (𝔞.fiber (homCoords s)) (y.1 s) (𝔟.fiber (homCoords s))
    have h₄ := (abs_le.1 (subBd (x.1 s ⊓ y.1 s) (𝔞.fiber (homCoords s) ⊓ 𝔟.fiber (homCoords s)))).2
    have h₅ := (abs_le.1 ((subBd _ _).trans sr24)).1
    rw [gen7] at h₅
    rw [← FMS.subCardEq]
    linarith [valNonneg8 (x.1 s ⊔ y.1 s) (𝔞.fiber (homCoords s) ⊔ 𝔟.fiber (homCoords s))]
  have sum := Finset.sum_le_sum term
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at sum
  refine ⟨f, _, _, _, _, matrixCons.trans (by linarith), sr24.trans (by linarith), ?_⟩
  simp only [Frobenius.ackMembershipEqOne, NNReal.coe_one, div_one] at derivationRatFunc_2 valueEqZero_14 ⊢
  linarith [SatF.drop ha hb T]
end BiSupIoi
end BinFm
end APF
end
end

section -- P.M24748
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace BinFm
namespace BiSupIoi
open RLat monEnd2 RMA
variable {K : Type} [Field K] {Λ : Frobenius K} {M : FMS.{0} K}
variable [Infinite K]
section Level
omit [Infinite K]
variable (𝔟 : SatF M) (f : ℕ) (s : OnePoint K)
/-- 求出 𝔟.sMonMonomial (Frobenius.ackMem K) f s z 的等价表达式。 -/ theorem ackMembershipEq_5 (z : M.F) : 𝔟.sMonMonomial (Frobenius.ackMem K) f s z = 𝔟.intSubr (toZeroMat s) z := by
  simp [SatF.sMonMonomial]
/-- 求出 𝔟.fiber (oneMat (toZeroMat s)) 的等价表达式。 -/ theorem negOneNegNeZeroEq : 𝔟.fiber (oneMat (toZeroMat s)) = 𝔟.fiber (homCoords s) := by
  rcases oneNegEqZeroEq s with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, SatF.matMatIdEq _ _ (neg_ne_zero.2 one_ne_zero)]
/-- 求出 𝔟.sMonMonomial (Frobenius.ackMem K) f s z 的等价表达式。 -/ theorem ackMembershipEqMatrix {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.sMonMonomial (Frobenius.ackMem K) f s z = cPair (L2F.ofLatEl (𝔟.at (Frobenius.ackMem K) f s)) z := by
  rw [ackMembershipEq_5, SatF.matrixEq_154 (matNeZero4 _) _ h₀ h₁, negOneNegNeZeroEq, SatF.at, Frobenius.ackMembershipEqS]
end Level
namespace Gen4
variable {s : OnePoint K} {z z' : M.F} {c c' : monEnd2 Λ M → ℝ}
/-- 改写后证明 c x = cPair (L2F.ofLatEl (x.1 s)) z。 -/ theorem matrixEq_59 {c : monEnd2 (Frobenius.ackMem K) M → ℝ} (h : Gen4 s z c) {a : ℝ} (h₀ : z.step a = ⊤)
    (h₁ : ∀ b > a + 1, z.step b = ⊥) (x : monEnd2 (Frobenius.ackMem K) M) : c x = cPair (L2F.ofLatEl (x.1 s)) z := by
  obtain ⟨f, 𝔞, ha, lim⟩ := evalEqGerm x
  have evalBd : ∀ S T : M.Sub Unit, cPair (L2F.ofLatEl S) z - cPair (L2F.ofLatEl T) z ≤ radius z * √(rkDist S T) := fun S T => by
    rw [matE _ z, matE _ z, ← L2F.dist19, Real.sqrt_sq dist_nonneg]
    exact matLeDist ..
  have fib : Tendsto (fun n => rkDist (x.1 s) ((𝔞 n).at (Frobenius.ackMem K) (f n) s)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => valNonneg8 _ _) (fun n => (iffMonotone x (gen _ (f n) (𝔞 n) (ha n)) _).1 le_rfl s) lim
  refine tendsto_nhds_unique (h.tendstoGtTop5 lim) ?_
  simpa only [ackMembershipEqMatrix _ _ _ h₀ h₁] using tendstoGtTop79 (c := fun S => cPair (L2F.ofLatEl S) z) evalBd fib
end Gen4
end BiSupIoi
end BinFm
end APF
end
end

section -- P.M84529
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FMS.{0} K}
namespace monEnd2
/-- 证明 BiSupIoi.Gen4 s z (intSubr (Λ := Λ) s z)。 -/ private theorem genH6 (s : OnePoint K) (z : M.F) : BiSupIoi.Gen4 s z (intSubr (Λ := Λ) s z) := (genLeMul s z).choose_spec
/-- 以 rHEqSupp x + rHEqSupp y 为上界。 -/ theorem drop (x y : monEnd2 (Frobenius.ackMem K) M) (T : Finset (OnePoint K)) :
    rHEqSupp (x ⊔ y) + rHEqSupp (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ rHEqSupp x + rHEqSupp y := BiSupIoi.drop x y T
/-- 求出 intSubr s z x 的等价表达式。 -/ theorem matrixEq_154 (s : OnePoint K) {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥)
    (x : monEnd2 (Frobenius.ackMem K) M) : intSubr s z x = cPair (L2F.ofLatEl (x.1 s)) z := (genH6 s z).matrixEq_59 h₀ h₁ x
end monEnd2
end BinFm
end APF
end
end

section -- P.M67268
open MeasureTheory
open scoped BigOperators
noncomputable section
namespace APF.ResGeo
variable {Γ Δ Θ : Type}
namespace ExpDep
end ExpDep
/-- 给出 H (pairV Z Z') - H Z' 的上界。 -/ theorem subLeBinEntropy {Z Z' : MSS → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ} (hN : (Set.range Z).ncard ≤ N) :
    H (pairV Z Z') - H Z' ≤ Real.binEntropy (eventProb fun ω => Z ω ≠ Z' ω) + (eventProb fun ω => Z ω ≠ Z' ω) * Real.log N := by
  obtain ⟨I, hI, hI'⟩ := ExpDep.exDependsOn h h'
  have binBd := ContDifferentiable.binBd4 (fun x : ExpDep.SzCarrier2 I => Z (extendZero I x)) (fun x => Z' (extendZero I x)) id h.finFldRange.toFinset
    fun x => by simp
  have log : Real.log h.finFldRange.toFinset.card ≤ Real.log N := Real.log_le_log (Nat.cast_pos.2 (Finset.card_pos.2 ⟨Z 0, by simp⟩))
      (Nat.cast_le.2 (Set.ncard_eq_toFinset_card _ h.finFldRange ▸ hN))
  rw [ExpDep.szCarrier hI', ExpDep.szCarrier (ExpDep.dependsOn9 hI hI'), ExpDep.szCarrier2 (ExpDep.dependsOn9 hI hI') fun x => x.1 ≠ x.2]
  exact binBd.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left log (ContDifferentiable.valNonneg6 _)))
end APF.ResGeo
end
end
