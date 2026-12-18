import Conjectures.Goldbach.AlreadSlopeTwo.FieldInequality2
import Conjectures.Goldbach.AlreadSlopeTwo.RankComparison3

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

/-! 通过整基把数域上的线性作用写成有理矩阵，比较限制标量前后的秩与大小。 按三元组中绝对值最小的一项选择坐标，构造无穷位上具有指定大小的辅助整数。 把主理想与不同理想的范数分解为各素位的贡献，分别估计根基、判别式与高度。 -/

section -- P.M93260
open scoped BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open MvPolynomial NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain
variable {F : Type} [Field F] [NumberField F]
/-- 每个无穷位的绝对值都不超过共轭绝对值的最大值。 -/ private theorem houseBound (v : InfinitePlace F) (x : F) : v x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]; exact norm_embedding_le_house x _
/-- 对所有无穷位成立的上界也控制典范嵌入的范数。 -/ private theorem houseLeR {x : F} {B : ℝ} (h : ∀ v : InfinitePlace F, v x ≤ B) :
    house x ≤ B := by
  unfold house
  rw [canonicalEmbedding.norm_le_iff]
  intro φ
  rw [← InfinitePlace.apply]
  exact h (InfinitePlace.mk φ)
/-- 用各个无穷位的指数上界控制整元的局部高度。 -/ private theorem logBound_46 {x : 𝓞 F} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp c) : varLocalHeight x ≤ c := by
  unfold varLocalHeight
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)]
  exact max_le (Real.one_le_exp hc) (houseLeR h)
/-- 将局部高度上界还原为各无穷位的指数上界。 -/ private theorem expBound_98 {x : 𝓞 F} {c : ℝ} (h : varLocalHeight x ≤ c) (v : InfinitePlace F) :
    v (x : F) ≤ Real.exp c := by
  unfold varLocalHeight at h
  rw [Real.log_le_iff_le_exp (lt_max_of_lt_left one_pos)] at h
  exact (houseBound v _).trans ((le_max_right _ _).trans h)
/-- 从理想归属与微分条件推出深度二所需的约化性质。 -/
private theorem asIdealPowNeZero (hT : KaehlerDifferentialCond) (hL : NumFieldHeightOneSpectrum_11) {x : 𝓞 F} (hx : x ∈ idealAux_15 F) : RedBaseCond 2 x := by
  refine hT _ x (hL F x fun v e hd _ => ?_)
  have hvAux : v.asIdeal ^ (e - 1) ≠ ⊥ := pow_ne_zero _ v.ne_bot
  have hN : 0 < Ideal.absNorm (v.asIdeal ^ (e - 1)) := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 hvAux)
  refine ⟨0, Ideal.absNorm (v.asIdeal ^ (e - 1)), Ideal.absNorm_mem _, hN, ?_⟩
  rw [zero_pow hN.ne', sub_zero]
  exact Ideal.le_of_dvd hd hx
/-- 由判别式是非零整数，得到其绝对值至少为一。 -/ private theorem discrBound : 1 ≤ |(discr F : ℝ)| := by
  have := Int.one_le_abs (discr_ne_zero F); exact_mod_cast this
/-- 利用不同理想的范数等于判别式的绝对值，估计辅助理想的范数。 -/ private theorem idealLeDiscr : (Ideal.absNorm (idealAux_15 F) : ℝ) ≤ |(discr F : ℝ)| ^ 2 := by
  have hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) = (discr F).natAbs := absNorm_differentIdeal F (𝓞 F)
  have hNeA : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) ≠ 0 := by
    rw [hD]; exact Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have hradAux : Ideal.absNorm (differentIdeal ℤ (𝓞 F)).radical ≤ Ideal.absNorm (differentIdeal ℤ (𝓞 F)) :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero hNeA) (Ideal.absNorm_dvd_absNorm_of_le Ideal.le_radical)
  have h : Ideal.absNorm (idealAux_15 F) ≤ (discr F).natAbs ^ 2 := by
    rw [idealAux_15, map_mul, ← hD, sq]; exact Nat.mul_le_mul_left _ hradAux
  calc (Ideal.absNorm (idealAux_15 F) : ℝ) ≤ (((discr F).natAbs ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    _ = |(discr F : ℝ)| ^ 2 := by push_cast [Nat.cast_natAbs, Int.cast_abs]; rfl
/-- 用上述范数界排除辅助理想为零的情形。 -/ private theorem botDistinct_2 : idealAux_15 F ≠ ⊥ := by
  intro h
  have := idealLeDiscr (F := F)
  have h0 : Ideal.absNorm (idealAux_15 F) = 0 := Ideal.absNorm_eq_zero_iff.2 h
  have hD : Ideal.absNorm (differentIdeal ℤ (𝓞 F)) ≠ 0 := by
    rw [absNorm_differentIdeal F (𝓞 F)]; exact Int.natAbs_ne_zero.2 (discr_ne_zero F)
  have hR : (differentIdeal ℤ (𝓞 F)).radical ≠ ⊥ := fun h' =>
    hD (Ideal.absNorm_eq_zero_iff.2 (le_bot_iff.1 (h' ▸ Ideal.le_radical)))
  have hD' : differentIdeal ℤ (𝓞 F) ≠ ⊥ := fun h' => hD (Ideal.absNorm_eq_zero_iff.2 h')
  exact mul_ne_zero hD' hR h
/-- 将对数判别式及逼近带来的误差控制在域次数乘以 θ/2 以内。 -/ private theorem logBd {θ : ℝ} (hθ : logFinrank_4 2 F ≤ θ) :
    2 * Real.log |(discr F : ℝ)| + finrank ℚ F * Real.log (3 * finrankExp F) ≤ finrank ℚ F * (θ / 2) := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hd1Aux : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hLogEqBy : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd1Aux
  have hR : 0 ≤ logRootDiscr F := div_nonneg (Real.log_nonneg discrBound) hd.le
  have hc : Real.log (3 * finrankExp F) = Real.log 6 + 2 * Real.log (finrank ℚ F) + logRootDiscr F := by
    unfold finrankExp
    rw [show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)) = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F) by ring,
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp]
    push_cast; ring
  have h6Aux : Real.log 6 ≤ 5 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)]
  have diffExp : Real.log |(discr F : ℝ)| = finrank ℚ F * logRootDiscr F := by
    unfold logRootDiscr; field_simp
  unfold logFinrank_4 at hθ
  push_cast at hθ
  have key : 3 * logRootDiscr F + Real.log 6 + 2 * Real.log (finrank ℚ F) ≤ θ / 2 := by nlinarith
  rw [hc, diffExp]
  nlinarith [mul_le_mul_of_nonneg_left key hd.le]
/-- 若各个目标半径的对数和足够大，在指定理想中找非零整元，使其各个绝对值介于相应半径的三分之一与半径之间。 -/
private theorem cardBd30 (hB : NumFieldFractionalIdealCond) (T : InfinitePlace F → ℝ) (hT : ∀ v, 0 < T v)
    (hsum : 2 * Real.log |(discr F : ℝ)| + finrank ℚ F * Real.log (3 * finrankExp F) ≤ ∑ v, (v.mult : ℝ) * Real.log (T v)) :
    ∃ u : 𝓞 F, u ∈ idealAux_15 F ∧ u ≠ 0 ∧ ∀ v : InfinitePlace F, T v / 3 ≤ v (u : F) ∧ v (u : F) ≤ T v := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hμ : 0 < finrankExp F := by unfold finrankExp; positivity
  have h3μ : (0 : ℝ) < 3 * finrankExp F := by positivity
  set N : InfinitePlace F → ℝ := fun v => T v / (3 * finrankExp F) with hXEq_2
  have hN : ∀ v, 0 < N v := fun v => div_pos (hT v) h3μ
  have hmult : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hprodA : ((Ideal.absNorm (idealAux_15 F) : ℚ) : ℝ) ≤ ∏ w, N w ^ w.mult := by
    have h1 : ∏ w, N w ^ w.mult = Real.exp (∑ w, (w.mult : ℝ) * Real.log (N w)) := by
      rw [Real.exp_sum]; refine Finset.prod_congr rfl fun w _ => ?_
      rw [Real.exp_nat_mul, Real.exp_log (hN w)]
    have h2 : ∑ w, (w.mult : ℝ) * Real.log (N w) = ∑ w, (w.mult : ℝ) * Real.log (T w) - finrank ℚ F * Real.log (3 * finrankExp F) := by
      simp only [hXEq_2, Real.log_div (hT _).ne' h3μ.ne', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmult]
    push_cast
    calc (Ideal.absNorm (idealAux_15 F) : ℝ) ≤ |(discr F : ℝ)| ^ 2 := idealLeDiscr
      _ ≤ _ := by
        rw [h1, h2, ← Real.exp_log (pow_pos (one_pos.trans_le discrBound) 2), Real.log_pow]
        exact Real.exp_le_exp.2 (by push_cast; linarith)
  obtain ⟨u, hu, hw⟩ := hB F ((idealAux_15 F : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) N
    (FractionalIdeal.coeIdeal_ne_zero.2 botDistinct_2) hN (by rw [FractionalIdeal.coeIdeal_absNorm]; exact hprodA)
  obtain ⟨y, hy, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hb : ∀ v : InfinitePlace F, T v / 3 ≤ v (y : F) ∧ v (y : F) ≤ T v := by
    intro v
    have hvAux := hw v
    have e1 : finrankExp F * N v = T v / 3 := by simp only [hXEq_2]; field_simp
    have e2 : 3 * finrankExp F * N v = T v := by simp only [hXEq_2]; field_simp
    exact ⟨e1 ▸ hvAux.1, e2 ▸ hvAux.2⟩
  refine ⟨y, hy, ?_, hb⟩
  rintro rfl
  have v0 := (hb (Classical.arbitrary (InfinitePlace F))).1
  simp at v0
  linarith [hT (Classical.arbitrary (InfinitePlace F))]
/-- 非零整元嵌入分式域后仍然非零。 -/ private theorem valueNeZero_116 {x : 𝓞 F} (hx : x ≠ 0) : (x : F) ≠ 0 := by exact_mod_cast hx
/-- 非零整元在每个无穷位的绝对值都严格为正。 -/ private theorem valuePos_54 {x : 𝓞 F} (hx : x ≠ 0) (v : InfinitePlace F) : 0 < v (x : F) :=
  InfinitePlace.pos_iff.2 (valueNeZero_116 hx)
/-- 由各个无穷位的对数上界推出局部高度上界。 -/ private theorem cBound_14 {x : 𝓞 F} (hx : x ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v : InfinitePlace F, Real.log (v (x : F)) ≤ c) : varLocalHeight x ≤ c := logBound_46 hc fun v => (Real.log_le_iff_le_exp (valuePos_54 hx v)).1 (h v)
/-- 利用乘法性，将非零整元乘积的绝对值对数写成和。 -/ private theorem logEq_125 (v : InfinitePlace F) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (v ((x * y : 𝓞 F) : F)) = Real.log (v (x : F)) + Real.log (v (y : F)) := by
  have e : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := by norm_cast
  rw [e, map_mul, Real.log_mul (valuePos_54 hx v).ne' (valuePos_54 hy v).ne']
/-- 将整元幂的绝对值对数写成指数与原对数的乘积。 -/ private theorem logEq_126 (v : InfinitePlace F) (x : 𝓞 F) (n : ℕ) :
    Real.log (v ((x ^ n : 𝓞 F) : F)) = n * Real.log (v (x : F)) := by
  have e : ((x ^ n : 𝓞 F) : F) = (x : F) ^ n := by norm_cast
  rw [e, map_pow, Real.log_pow]
/-- 取对数，把半径的三倍误差转为不超过 log 3 的加法误差。 -/ private theorem logBound_396 {z s : ℝ} (hz : 0 < z) (h : Real.exp s / 3 ≤ z ∧ z ≤ Real.exp s) :
    s - Real.log 3 ≤ Real.log z ∧ Real.log z ≤ s := by
  constructor
  · rw [Real.le_log_iff_exp_le hz, Real.exp_sub, Real.exp_log (by norm_num)]; exact h.1
  · rw [Real.log_le_iff_le_exp hz]; exact h.2
/-- 列出无穷位模型中五个辅助整数的权。 -/
private theorem expBoundEqAdd (r : ℕ) (j : Fin 3) : FrameTopSideSideData.expBd (.inr j : FrameTopSideSideData r) = ![1, 2, r + 2, 7, 7] := rfl
/-- 列出六个多项式在无穷位模型中的加权次数。 -/ private theorem inlEqAdd (r : ℕ) (j : Fin 3) :
    FrameTopSideSideData.inlAux_13 (.inr j : FrameTopSideSideData r) = ![1, 1, 1, 1, 2, r + 2] := by
  ext s; fin_cases s <;> rfl
/-- 逐项代入六个多项式，写出待验证的整系数关系。 -/ private theorem aevalEqPow (a b : 𝓞 F) (r : ℕ) (j : Fin 3) (t : Fin 5 → 𝓞 F) :
    (∀ s, aeval (elimValueValue a b t) (FrameTopSideSideData.natDeg (.inr j : FrameTopSideSideData r) s) =
      ![![a, b, a + b] j, ![b, a, a] j, ![a, b, a + b] j, t 0, t 1, t 2] s) ∧
    aeval (elimValueValue a b t) (FrameTopSideSideData.factorizationRelation (.inr j : FrameTopSideSideData r)) = t 2 * ![a, b, a + b] j - t 0 ^ r * (t 1 * ![b, a, a] j) := by
  constructor
  · intro s
    fin_cases s <;> fin_cases j <;>
      simp [FrameTopSideSideData.natDeg, FrameTopSideSideData.computableGt, FrameTopSideSideData.snd, FrameTopSideSideData.top, FrameTopSideSideData.shift, FrameTopSideSideData.fldE, FrameTopSideSideData.szZMod, elimValueValue]
  · fin_cases j <;> simp [FrameTopSideSideData.factorizationRelation, FrameTopSideSideData.computableGt, FrameTopSideSideData.snd, FrameTopSideSideData.top, FrameTopSideSideData.mvPE, FrameTopSideSideData.shift, FrameTopSideSideData.fldE,
      FrameTopSideSideData.szZMod, FrameTopSideSideData.e, FrameTopSideSideData.k, elimValueValue]
/-- 在三元组选定位置后核对非零性、理想归属、高度界及最小绝对值条件。 -/ private theorem addNeHeightOneSpectrum {x : F} {θ : ℝ} {a b : 𝓞 F} (hb : ElimInrH x θ a b) (j : Fin 3) :
    ![a, b, a + b] j ≠ 0 ∧ ![b, a, a] j ≠ 0 ∧ varLocalHeight (![a, b, a + b] j) ≤ θ ∧ varLocalHeight (![b, a, a] j) ≤ θ ∧
    ![a, b, a + b] j ∈ idealAux_15 F ∧ ![b, a, a] j ∈ idealAux_15 F ∧
    ∀ v : InfinitePlace F, (∀ i, v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
      v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![b, a, a] j : 𝓞 F) : F) ∧ Real.exp (θ - 4) ≤ v ((![b, a, a] j : 𝓞 F) : F) := by
  obtain ⟨⟨_, hNeA⟩, ⟨ha, hb'⟩, ⟨hla, hlb, hlab, _⟩, hgeAux⟩ := hb
  have ha0 : a ≠ 0 := fun h => hNeA (by rw [h]; ring)
  have hb0Aux : b ≠ 0 := fun h => hNeA (by rw [h]; ring)
  have hAlgebraMapNeHv : a + b ≠ 0 := fun h => hNeA (by rw [h]; ring)
  have hIdealEq_85 : a + b ∈ idealAux_15 F := Ideal.add_mem _ ha hb'
  have e3A : Real.exp (θ - 4) ≤ Real.exp (θ - 3) := Real.exp_le_exp.2 (by linarith)
  fin_cases j
  · refine ⟨ha0, hb0Aux, hla, hlb, ha, hb', fun v hvAux => ?_⟩
    have h1 : v (a : F) ≤ v (b : F) := hvAux 1
    exact ⟨h1, e3A.trans ((hgeAux v).trans (max_eq_right h1).le)⟩
  · refine ⟨hb0Aux, ha0, hlb, hla, hb', ha, fun v hvAux => ?_⟩
    have h1 : v (b : F) ≤ v (a : F) := hvAux 0
    exact ⟨h1, e3A.trans ((hgeAux v).trans (max_eq_left h1).le)⟩
  · refine ⟨hAlgebraMapNeHv, ha0, hlab, hla, hIdealEq_85, ha, fun v hvAux => ?_⟩
    have h0 : v ((a + b : 𝓞 F) : F) ≤ v (a : F) := hvAux 0
    have htriAux : v (b : F) ≤ v ((a + b : 𝓞 F) : F) + v (a : F) := by
      have h := v.1.add_le ((a + b : 𝓞 F) : F) (-(a : F))
      have e : ((a + b : 𝓞 F) : F) + -(a : F) = (b : F) := by push_cast; ring
      rw [e, AbsoluteValue.map_neg] at h
      exact h
    have he : 2 * Real.exp (θ - 4) ≤ Real.exp (θ - 3) := by
      rw [show θ - 3 = (θ - 4) + 1 by ring, Real.exp_add]
      have := Real.add_one_le_exp (1 : ℝ)
      nlinarith [Real.exp_pos (θ - 4)]
    have hmax : max (v (a : F)) (v (b : F)) ≤ 2 * v (a : F) := max_le (by linarith [apply_nonneg v (a : F)])
      (by linarith)
    refine ⟨h0, ?_⟩
    have := (hgeAux v).trans hmax
    show Real.exp (θ - 4) ≤ v (a : F)
    linarith
/-- 将无穷位的加权对数和写为非零整元的绝对范数的对数，得到非负性。 -/ private theorem logNonneg_14 {l : 𝓞 F} (hl : l ≠ 0) :
    0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) := by
  have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F)) = Real.log (∏ v : InfinitePlace F, v (l : F) ^ v.mult) := by
    rw [Real.log_prod (fun v _ => pow_ne_zero _ (valuePos_54 hl v).ne')]
    exact Finset.sum_congr rfl fun v _ => (Real.log_pow _ _).symm
  have hn : (1 : ℤ) ≤ |Algebra.norm ℤ l| := Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr hl)
  have hn' : (1 : ℝ) ≤ |((Algebra.norm ℚ (l : F) : ℚ) : ℝ)| := by
    rw [← Algebra.coe_norm_int]; exact_mod_cast hn
  rw [e, InfinitePlace.prod_eq_abs_norm]
  exact Real.log_nonneg (by push_cast; exact hn')
/-- 按比例选取辅助整数，代入关系式，并用各无穷位上的对数界控制误差。 -/ theorem hrFinrankExp : FactorialOrderCond_3 := by
  intro hR hT hL hB F _ _ x θ a b r j hr hToNNRealEqNNReal hb
  obtain ⟨hAlgNeZero, hValueNeZero_41, hll, hll', hlm, hLDistinct, hminAux⟩ := addNeHeightOneSpectrum hb j
  have stdAddCharAux_13 : logFinrank_4 2 F ≤ θ := hb.le.2.2.2
  have hform := fun t => (aevalEqPow (F := F) a b r j t).1
  have hrel := fun t => (aevalEqPow (F := F) a b r j t).2
  set l : 𝓞 F := ![a, b, a + b] j
  set l' : 𝓞 F := ![b, a, a] j
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hr2Aux : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hValuePos_26 : 0 ≤ θ := by linarith
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hmult : (∑ w : InfinitePlace F, (w.mult : ℝ)) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have hA : ∀ v : InfinitePlace F, Real.log (v (l : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (valuePos_54 hAlgNeZero v)).2 (expBound_98 hll v)
  have hA' : ∀ v : InfinitePlace F, Real.log (v (l' : F)) ≤ θ := fun v =>
    (Real.log_le_iff_le_exp (valuePos_54 hValueNeZero_41 v)).2 (expBound_98 hll' v)
  have hDivLeDivOfNonnegLeftEq_4 : θ / r ≤ θ / 2 := div_le_div_of_nonneg_left hValuePos_26 (by norm_num) hr2Aux
  have hSumMemUniv : finrank ℚ F * (θ / 2) ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Real.exp (θ - (θ - Real.log (v (l : F))) / r)) := by
    simp only [Real.log_exp]
    have e : ∑ v : InfinitePlace F, (v.mult : ℝ) * (θ - (θ - Real.log (v (l : F))) / r) =
        finrank ℚ F * (θ - θ / r) + (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F))) / r := by
      rw [Finset.sum_div, ← hmult, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      field_simp
      ring
    rw [e]
    have h2 : 0 ≤ (∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (l : F))) / r := div_nonneg (logNonneg_14 hAlgNeZero) hr0.le
    have h3 := mul_le_mul_of_nonneg_left (show θ / 2 ≤ θ - θ / r by linarith) hd.le
    linarith
  have hInfinitePlaceBound_2 : finrank ℚ F * (θ / 2) ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Real.exp (2 * θ - Real.log (v (l : F)))) := by
    simp only [Real.log_exp]
    calc finrank ℚ F * (θ / 2) ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * θ := by
          rw [← Finset.sum_mul, hmult]; nlinarith
      _ ≤ _ := Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (by linarith [hA v]) (Nat.cast_nonneg _)
  obtain ⟨t0, hAlgebraMapStrictBound_3, hT0Distinct, ht0Aux⟩ := cardBd30 hB (fun v => Real.exp (θ - (θ - Real.log (v (l : F))) / r))
    (fun v => Real.exp_pos _) ((logBd stdAddCharAux_13).trans hSumMemUniv)
  obtain ⟨μ, hμm, hAevalDistinct_8, hμ⟩ := cardBd30 hB (fun v => Real.exp (2 * θ - Real.log (v (l : F))))
    (fun v => Real.exp_pos _) ((logBd stdAddCharAux_13).trans hInfinitePlaceBound_2)
  have hτ : ∀ v : InfinitePlace F, θ - (θ - Real.log (v (l : F))) / r - Real.log 3 ≤ Real.log (v (t0 : F)) ∧
      Real.log (v (t0 : F)) ≤ θ - (θ - Real.log (v (l : F))) / r := fun v =>
    logBound_396 (valuePos_54 hT0Distinct v) (ht0Aux v)
  have hm : ∀ v : InfinitePlace F, 2 * θ - Real.log (v (l : F)) - Real.log 3 ≤ Real.log (v (μ : F)) ∧
      Real.log (v (μ : F)) ≤ 2 * θ - Real.log (v (l : F)) := fun v => logBound_396 (valuePos_54 hAevalDistinct_8 v) (hμ v)
  have hq : ∀ v : InfinitePlace F, 0 ≤ (θ - Real.log (v (l : F))) / r := fun v =>
    div_nonneg (by linarith [hA v]) hr0.le
  have hqr : ∀ v : InfinitePlace F, (r : ℝ) * ((θ - Real.log (v (l : F))) / r) = θ - Real.log (v (l : F)) := fun v => mul_div_cancel₀ _ hr0.ne'
  have hE0 : μ * l ≠ 0 := mul_ne_zero hAevalDistinct_8 hAlgNeZero
  have hn0Aux : μ * t0 ^ r * l' ≠ 0 := mul_ne_zero (mul_ne_zero hAevalDistinct_8 (pow_ne_zero _ hT0Distinct)) hValueNeZero_41
  have hLog20 : ∀ v : InfinitePlace F, Real.log (v ((μ * l : 𝓞 F) : F)) = Real.log (v (μ : F)) + Real.log (v (l : F)) := fun v =>
    logEq_125 v hAevalDistinct_8 hAlgNeZero
  have hLogLeAdd_2 : ∀ v : InfinitePlace F, Real.log (v ((μ * t0 ^ r * l' : 𝓞 F) : F)) =
      Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)) := fun v => by
    rw [logEq_125 v (mul_ne_zero hAevalDistinct_8 (pow_ne_zero _ hT0Distinct)) hValueNeZero_41, logEq_125 v hAevalDistinct_8 (pow_ne_zero _ hT0Distinct),
      logEq_126]
  have hLogBound_67 : ∀ v : InfinitePlace F, (r : ℝ) * Real.log (v (t0 : F)) ≤ r * θ - (θ - Real.log (v (l : F))) ∧
      r * θ - (θ - Real.log (v (l : F))) - r * Real.log 3 ≤ r * Real.log (v (t0 : F)) := by
    intro v
    have h1 := mul_le_mul_of_nonneg_left (hτ v).2 hr0.le
    have h2 := mul_le_mul_of_nonneg_left (hτ v).1 hr0.le
    rw [mul_sub, hqr v] at h1
    rw [mul_sub, mul_sub, hqr v] at h2
    exact ⟨h1, h2⟩
  have hlt0 : varLocalHeight t0 ≤ θ := cBound_14 hT0Distinct hValuePos_26 fun v => by linarith [(hτ v).2, hq v]
  have hLENeZero : varLocalHeight (μ * l) ≤ 2 * θ := cBound_14 hE0 (by linarith) fun v => by
    rw [hLog20]; linarith [(hm v).2]
  have hln : varLocalHeight (μ * t0 ^ r * l') ≤ (r + 2) * θ := cBound_14 hn0Aux (mul_nonneg (by positivity) hValuePos_26) fun v => by
    rw [hLogLeAdd_2]; nlinarith [(hm v).2, (hLogBound_67 v).1, hA' v]
  have honeA : ∀ v : InfinitePlace F, v ((1 : 𝓞 F) : F) ≤ Real.exp (((7 : ℕ) : ℝ) * θ) := fun v => by
    have e : ((1 : 𝓞 F) : F) = 1 := by norm_cast
    rw [e, map_one]; exact Real.one_le_exp (by positivity)
  have hzeroA : ∀ v : InfinitePlace F, v ((0 : 𝓞 F) : F) ≤ Real.exp (((7 : ℕ) : ℝ) * θ) := fun v => by
    have e : ((0 : 𝓞 F) : F) = 0 := by norm_cast
    rw [e, map_zero]; exact (Real.exp_pos _).le
  refine ⟨![t0, μ * l, μ * t0 ^ r * l', 1, 0], ⟨⟨rfl, ?_⟩, ?_, ?_⟩, ?_⟩
  · intro i
    rw [expBoundEqAdd]
    fin_cases i
    · show RedBaseCond 2 t0 ∧ varLocalHeight t0 ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨asIdealPowNeZero hT hL hAlgebraMapStrictBound_3, by rw [Nat.cast_one, one_mul]; exact hlt0⟩
    · show RedBaseCond 2 (μ * l) ∧ varLocalHeight (μ * l) ≤ ((2 : ℕ) : ℝ) * θ
      exact ⟨asIdealPowNeZero hT hL (Ideal.mul_mem_left _ _ hlm), by push_cast; exact hLENeZero⟩
    · show RedBaseCond 2 (μ * t0 ^ r * l') ∧ varLocalHeight (μ * t0 ^ r * l') ≤ ((r + 2 : ℕ) : ℝ) * θ
      exact ⟨asIdealPowNeZero hT hL (Ideal.mul_mem_left _ _ hLDistinct), by push_cast; exact hln⟩
    · show RedBaseCond 2 (1 : 𝓞 F) ∧ varLocalHeight (1 : 𝓞 F) ≤ ((7 : ℕ) : ℝ) * θ
      exact ⟨by simpa using (hR (𝓞 F) 2).1 1, logBound_46 (by positivity) honeA⟩
    · show RedBaseCond 2 (0 : 𝓞 F) ∧ varLocalHeight (0 : 𝓞 F) ≤ ((7 : ℕ) : ℝ) * θ
      exact ⟨asIdealPowNeZero hT hL (Ideal.zero_mem _), logBound_46 (by positivity) hzeroA⟩
  · rw [hrel]
    show μ * t0 ^ r * l' * l - t0 ^ r * (μ * l * l') = 0
    ring
  · intro s
    rw [hform, inlEqAdd]
    fin_cases s
    · show l ≠ 0 ∧ varLocalHeight l ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨hAlgNeZero, by rw [Nat.cast_one, one_mul]; exact hll⟩
    · show l' ≠ 0 ∧ varLocalHeight l' ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨hValueNeZero_41, by rw [Nat.cast_one, one_mul]; exact hll'⟩
    · show l ≠ 0 ∧ varLocalHeight l ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨hAlgNeZero, by rw [Nat.cast_one, one_mul]; exact hll⟩
    · show t0 ≠ 0 ∧ varLocalHeight t0 ≤ ((1 : ℕ) : ℝ) * θ
      exact ⟨hT0Distinct, by rw [Nat.cast_one, one_mul]; exact hlt0⟩
    · show μ * l ≠ 0 ∧ varLocalHeight (μ * l) ≤ ((2 : ℕ) : ℝ) * θ
      exact ⟨hE0, by push_cast; exact hLENeZero⟩
    · show μ * t0 ^ r * l' ≠ 0 ∧ varLocalHeight (μ * t0 ^ r * l') ≤ ((r + 2 : ℕ) : ℝ) * θ
      exact ⟨hn0Aux, by push_cast; exact hln⟩
  · intro v hvAux o
    obtain ⟨hDifferentIdeal_2, hPowEqMap⟩ := hminAux v hvAux
    have hAB : Real.log (v (l : F)) ≤ Real.log (v (l' : F)) := Real.log_le_log (valuePos_54 hAlgNeZero v) hDifferentIdeal_2
    have frameA8 : θ - 4 ≤ Real.log (v (l' : F)) := (Real.le_log_iff_exp_le (valuePos_54 hValueNeZero_41 v)).2 hPowEqMap
    have hLogEq_5 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)]
    have hLogEqLogNonneg_84 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have hrlImpl : (r : ℝ) * Real.log 3 ≤ 2 * r := by nlinarith
    have hqleImpl : (θ - Real.log (v (l : F))) / r ≤ θ - Real.log (v (l : F)) := by
      nlinarith [hqr v, hq v, mul_nonneg (show (0 : ℝ) ≤ r - 1 by linarith) (hq v)]
    have ho : ∀ s, o s = ![θ - Real.log (v (l : F)), θ - Real.log (v (l' : F)), θ - Real.log (v (l : F)),
        θ - Real.log (v (t0 : F)), 2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F))),
        (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)))] s := by
      intro s
      show inlLog_2 (.inr j : FrameTopSideSideData r) θ a b ![t0, μ * l, μ * t0 ^ r * l', 1, 0] v s = _
      unfold inlLog_2
      rw [hform, inlEqAdd]
      fin_cases s
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l : F)) = θ - Real.log (v (l : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l' : F)) = θ - Real.log (v (l' : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (l : F)) = θ - Real.log (v (l : F)); push_cast; ring
      · show ((1 : ℕ) : ℝ) * θ - Real.log (v (t0 : F)) = θ - Real.log (v (t0 : F)); push_cast; ring
      · show ((2 : ℕ) : ℝ) * θ - Real.log (v ((μ * l : 𝓞 F) : F)) = 2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F)))
        rw [hLog20]; push_cast; ring
      · show ((r + 2 : ℕ) : ℝ) * θ - Real.log (v ((μ * t0 ^ r * l' : 𝓞 F) : F)) =
          (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F)))
        rw [hLogLeAdd_2]; push_cast; ring
    have h0 : o 0 = θ - Real.log (v (l : F)) := ho 0
    have h1 : o 1 = θ - Real.log (v (l' : F)) := ho 1
    have h2 : o 2 = θ - Real.log (v (l : F)) := ho 2
    have h3 : o 3 = θ - Real.log (v (t0 : F)) := ho 3
    have h4 : o 4 = 2 * θ - (Real.log (v (μ : F)) + Real.log (v (l : F))) := ho 4
    have h5 : o 5 = (r + 2) * θ - (Real.log (v (μ : F)) + r * Real.log (v (t0 : F)) + Real.log (v (l' : F))) := ho 5
    have hMulEq_12 := hτ v
    have algMap147 := hm v
    have hDifferentIdeal := hLogBound_67 v
    have hqv := hq v
    have hAv := hA v
    have hHAEq_2 := hA' v
    refine ⟨⟨fun s => ?_, ⟨?_, ?_, fun _ => ?_⟩, ?_, ⟨?_, ?_, ?_, fun h => (Bool.false_ne_true h).elim⟩⟩, ?_, ?_⟩
    · fin_cases s
      · show 0 ≤ o 0; rw [h0]; linarith
      · show 0 ≤ o 1; rw [h1]; linarith
      · show 0 ≤ o 2; rw [h2]; linarith
      · show 0 ≤ o 3; rw [h3]; linarith
      · show 0 ≤ o 4; rw [h4]; linarith
      · show 0 ≤ o 5; rw [h5]; linarith
    · rw [h0, h1]; linarith
    · rw [h1, h2]; linarith
    · rw [h0, h2]
    · show ((1 : ℕ) : ℝ) * (o 5 + o 2) = ((r : ℕ) : ℝ) * o 3 + ((1 : ℕ) : ℝ) * (o 4 + o 1)
      rw [h5, h2, h3, h4, h1]; push_cast; ring
    · rw [h0, h1, h2, h3]; linarith
    · rw [h0, h1, h2, h4]; linarith
    · rw [h0, h1, h2, h5]; linarith
    · rw [h1]; linarith
    · rw [Fin.sum_univ_six, h0, h1, h2, h3, h4, h5]; linarith
end Arithmetic.Flat.SlopeTwoReduction
end
end

section -- P.M29761
open scoped BigOperators
noncomputable section
namespace Arithmetic.Flat.SlopeTwoReduction
open NumberField modularCard Arithmetic.AllDegreesForm Module IsDedekindDomain
namespace NumFieldHeightOneSpectrum_6
variable {F : Type} [Field F] [NumberField F]
/-- 素理想的绝对范数是自然数，其对数非负。 -/ theorem ordNonneg (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ eNNRealLeMetric v := Real.log_natCast_nonneg _
/-- 把非零元素属于素理想的 n 次幂改写为主理想中相应重数至少为 n。 -/ theorem orderIffIdeal (v : HeightOneSpectrum (𝓞 F)) {z : 𝓞 F} (hz : z ≠ 0) (n : ℕ) :
    z ∈ v.asIdeal ^ n ↔ n ≤ valIdL v z := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  rw [← Ideal.dvd_span_singleton, valIdL]
  exact (FiniteMultiplicity.of_prime_left (HeightOneSpectrum.prime v) hs).pow_dvd_iff_le_multiplicity
/-- 利用理想对加法封闭，得到和的重数不小于两项重数的较小值。 -/ theorem minLeValEq (v : HeightOneSpectrum (𝓞 F)) {x y : 𝓞 F} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x + y ≠ 0) :
    min (valIdL v x) (valIdL v y) ≤ valIdL v (x + y) := by
  rw [← orderIffIdeal v hxy]
  exact Ideal.add_mem _ ((orderIffIdeal v hx _).2 (min_le_left _ _)) ((orderIffIdeal v hy _).2 (min_le_right _ _))
/-- 取负元不改变主理想，因而不改变素理想重数。 -/ theorem valuationEqEq_6 (v : HeightOneSpectrum (𝓞 F)) (z : 𝓞 F) : valIdL v (-z) = valIdL v z := by
  unfold valIdL
  rw [Ideal.span_singleton_neg]
/-- 分解非零理想，取绝对范数再取对数，把乘积转为按重数加权的有限和。 -/ theorem multiplicityEqLog {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), v.asIdeal ∣ I → v ∈ S) : ∑ v ∈ S, (multiplicity v.asIdeal I : ℝ) * eNNRealLeMetric v = Real.log (Ideal.absNorm I) := by
  have hfac := Ideal.finprod_heightOneSpectrum_pow_multiplicity hI
  have hsupp : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 F) => v.asIdeal ^ multiplicity v.asIdeal I) ⊆ (S : Set (HeightOneSpectrum (𝓞 F))) := by
    intro v hvAux
    apply hS
    by_contra h
    apply hvAux
    have h0 : multiplicity v.asIdeal I = 0 := by
      by_contra h0
      exact h (dvd_trans (dvd_pow_self _ h0) (pow_multiplicity_dvd _ _))
    simp only [h0, pow_zero]
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp] at hfac
  have hN : (Ideal.absNorm I : ℝ) = ∏ v ∈ S, (Ideal.absNorm v.asIdeal : ℝ) ^ multiplicity v.asIdeal I := by
    calc (Ideal.absNorm I : ℝ) = (Ideal.absNorm (∏ v ∈ S, v.asIdeal ^ multiplicity v.asIdeal I) : ℝ) := by
          rw [hfac]
      _ = _ := by rw [map_prod, Nat.cast_prod]; simp only [map_pow, Nat.cast_pow]
  have hNeA : ∀ v : HeightOneSpectrum (𝓞 F), (Ideal.absNorm v.asIdeal : ℝ) ≠ 0 := fun v h =>
    v.ne_bot (Ideal.absNorm_eq_zero_iff.mp (by exact_mod_cast h))
  rw [hN, Real.log_prod (fun v _ => pow_ne_zero _ (hNeA v))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Real.log_pow, eNNRealLeMetric]
/-- 把上一式用于主理想，以元素的代数范数表示所得加权和。 -/ theorem valuationEqEqLog {z : 𝓞 F} (hz : z ≠ 0) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hS : ∀ v : HeightOneSpectrum (𝓞 F), z ∈ v.asIdeal → v ∈ S) : ∑ v ∈ S, (valIdL v z : ℝ) * eNNRealLeMetric v = Real.log |((Algebra.norm ℤ z : ℤ) : ℝ)| := by
  have hs : Ideal.span {z} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h := multiplicityEqLog hs S (fun v hvAux => hS v (Ideal.dvd_span_singleton.mp hvAux))
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs] at h
  exact h
/-- 按实、复无穷位的重数展开代数范数，取对数得到加权和。 -/ theorem logEqInfinitePlace_3 {z : 𝓞 F} (hz : z ≠ 0) :
    Real.log |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (z : F)) := by
  have h := InfinitePlace.prod_eq_abs_norm (z : F)
  have hq : ((Algebra.norm ℤ z : ℤ) : ℚ) = Algebra.norm ℚ (z : F) := Algebra.coe_norm_int z
  have hpos : ∀ w : InfinitePlace F, 0 < w (z : F) := fun w => w.pos_iff.mpr (by exact_mod_cast hz)
  have e : |((Algebra.norm ℤ z : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (z : F) ^ w.mult := by
    rw [h, ← hq]
    push_cast
    rfl
  rw [e, Real.log_prod (fun w _ => (pow_pos (hpos w) _).ne')]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Real.log_pow]
/-- 任一无穷位处的绝对值不超过所有共轭绝对值的最大值。 -/ theorem houseBound (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _
/-- 把无穷位处的加法估计化为复数范数的三角不等式。 -/ theorem addBound_88 (w : InfinitePlace F) (x y : F) : w (x + y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_add]
  exact norm_add_le _ _
/-- 将无穷位的差的绝对值用两项绝对值之和控制。 -/ theorem subLeMax (w : InfinitePlace F) (x y : F) : w (x - y) ≤ w x + w y := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub]
  exact norm_sub_le _ _
/-- 用三角不等式比较三个正数。扣除最小项的对数后，用另外两项的最大值与 θ 控制和式。 -/ theorem subLeLog_4 {X Y Z M θ : ℝ} (hX : 0 < X) (hY : 0 < Y) (hZImpl : 0 < Z) (hZLeAdd : Z ≤ X + Y)
    (hYLeAdd : Y ≤ Z + X) (hXLeAdd : X ≤ Z + Y) (hLogBound_91 : Real.log X ≤ θ) (hLogBound_95 : Real.log Y ≤ θ)
    (hLogBound_81 : Real.log Z ≤ θ) (hM : M = X ∨ M = Y ∨ M = Z) (extAux_17 : M ≤ X) (hMLeY : M ≤ Y) (hMLeZ : M ≤ Z)
    (hgeAux : θ - 3 ≤ Real.log (max X Y)) : θ - 4 ≤ Real.log (max X Z) ∧ 3 * Real.log (max X Z) - 8 ≤ Real.log X + Real.log Y + Real.log Z + (θ - Real.log M) ∧
    Real.log X + Real.log Y + Real.log Z + (θ - Real.log M) ≤ 3 * θ := by
  have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl : ∀ {U V : ℝ}, 0 < U → 0 < V → U ≤ 2 * V → Real.log U ≤ Real.log 2 + Real.log V := by
    intro U V hU hV h
    rw [← Real.log_mul two_ne_zero hV.ne']
    exact Real.log_le_log hU h
  have hMaxEqLtMaxOfLtLeft_2 : 0 < max X Z := lt_max_of_lt_left hX
  have hMaxEqLtMaxOfLtLeft : 0 < max X Y := lt_max_of_lt_left hX
  refine ⟨?_, ?_, ?_⟩
  · have hle : max X Y ≤ 2 * max X Z := max_le (by linarith [le_max_left X Z]) (by linarith [le_max_left X Z, le_max_right X Z])
    have := hl hMaxEqLtMaxOfLtLeft hMaxEqLtMaxOfLtLeft_2 hle
    linarith
  · rcases hM with rfl | rfl | rfl
    · have hZ2 : Z ≤ 2 * Y := by linarith
      have := hl hZImpl hY hZ2
      rw [max_eq_right hMLeZ]
      linarith
    · have hX2 : X ≤ 2 * Z := by linarith
      have hZ2 : Z ≤ 2 * X := by linarith
      have h1 := hl hX hZImpl hX2
      have h3 := hl hZImpl hX hZ2
      rcases le_total X Z with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h]; linarith
    · have hX2 : X ≤ 2 * Y := by linarith
      have := hl hX hY hX2
      rw [max_eq_left extAux_17]
      linarith
  · rcases hM with rfl | rfl | rfl <;> linarith
/-- 对三元组的三个位置逐一讨论，把重数和分为公共重数和最大重数的超额。 -/ theorem mEq_49 {A B C o p m : ℕ} (k : Fin 3) (ho : ![A, B, C] k = o) (hp : ![B, A, A] k = p)
    (hA : A ≤ o) (hB : B ≤ o) (hC : C ≤ o) (he : o = p + m) (u1 : min A B ≤ C) (primrecGtUnpair : min C A ≤ B)
    (wittVec : min C B ≤ A) : A + B + C ≤ m + 3 * min A C ∧ min A C ≤ p ∧ (A = C → B = C → m = 0) := by
  fin_cases k <;> simp at ho hp <;> omega
/-- 按下标取三元组中的元素后计算重数，等于先逐项计算重数再取下标。 -/ theorem valuationEqEq_91 (v : HeightOneSpectrum (𝓞 F)) (a b c : 𝓞 F) (k : Fin 3) :
    valIdL v (![a, b, c] k) = ![valIdL v a, valIdL v b, valIdL v c] k := by
  fin_cases k <;> rfl
/-- 把无穷位的绝对值移到三元组的每一项上。 -/ theorem finCasesEq_29 (w : InfinitePlace F) (a b c : 𝓞 F) (k : Fin 3) :
    w ((![a, b, c] k : 𝓞 F) : F) = ![w (a : F), w (b : F), w (c : F)] k := by
  fin_cases k <;> rfl
/-- 枚举三个下标，所选项必等于给定的三个实数之一。 -/ theorem finCasesEq_21 (X Y Z : ℝ) (k : Fin 3) : ![X, Y, Z] k = X ∨ ![X, Y, Z] k = Y ∨ ![X, Y, Z] k = Z := by
  fin_cases k <;> simp
end NumFieldHeightOneSpectrum_6
open NumFieldHeightOneSpectrum_6 in
/-- 对主理想运用乘积公式。重数差为正的素位必出现在 x 或 x−1 的根基中。另对不同理想分解取范数，得到判别式项。 -/ theorem hjDsimp : NumFieldHeightOneSpectrum_6 := by
  intro F _ _ x θ a b S j m j' hB hS hj hj'
  dsimp only
  obtain ⟨hxe, hNeA⟩ := hB.eq
  have ha : a ≠ 0 := fun h => hNeA (by simp [h])
  have hb : b ≠ 0 := fun h => hNeA (by simp [h])
  have hc : a + b ≠ 0 := fun h => hNeA (by simp [h])
  have hcF : ((a + b : 𝓞 F) : F) ≠ 0 := by exact_mod_cast hc
  have haF : (a : F) ≠ 0 := by exact_mod_cast ha
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  have hx : x = (a : F) / ((a + b : 𝓞 F) : F) := eq_div_of_mul_eq hcF hxe
  subst hx
  set d : ℝ := (finrank ℚ F : ℝ) with hd
  have hDPos : 0 < d := Nat.cast_pos.mpr Module.finrank_pos
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [hd, ← InfinitePlace.sum_mult_eq, Nat.cast_sum]
  have hmn : ∀ w : InfinitePlace F, (0 : ℝ) ≤ w.mult := fun w => Nat.cast_nonneg _
  have hIsRatBound : ∀ v : HeightOneSpectrum (𝓞 F), a ∈ v.asIdeal → v ∈ S := fun v h =>
    (hS v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h))
  have hSb : ∀ v : HeightOneSpectrum (𝓞 F), b ∈ v.asIdeal → v ∈ S := fun v h =>
    (hS v).2 (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h))
  have hSc : ∀ v : HeightOneSpectrum (𝓞 F), a + b ∈ v.asIdeal → v ∈ S := fun v h =>
    (hS v).2 (Ideal.mul_mem_left _ _ h)
  have hNa := valuationEqEqLog ha S hIsRatBound
  rw [logEqInfinitePlace_3 ha] at hNa
  have hMulEqEqSqrt := valuationEqEqLog hb S hSb
  rw [logEqInfinitePlace_3 hb] at hMulEqEqSqrt
  have hNBound_5 := valuationEqEqLog hc S hSc
  rw [logEqInfinitePlace_3 hc] at hNBound_5
  have hMultiplicity := valuationEqEqLog hNeA S (fun v h => (hS v).2 h)
  rw [logEqInfinitePlace_3 hNeA] at hMultiplicity
  have hpa : ∀ w : InfinitePlace F, 0 < w (a : F) := fun w => w.pos_iff.mpr haF
  have hpb : ∀ w : InfinitePlace F, 0 < w (b : F) := fun w => w.pos_iff.mpr hbF
  have hpc : ∀ w : InfinitePlace F, 0 < w ((a + b : 𝓞 F) : F) := fun w => w.pos_iff.mpr hcF
  have hValEqEq_28 : ∑ v ∈ S, (valIdL v (a * b * (a + b)) : ℝ) * eNNRealLeMetric v = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (b : F)) + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((a + b : 𝓞 F) : F)) := by
    rw [hMultiplicity, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    have e : ((a * b * (a + b) : 𝓞 F) : F) = (a : F) * (b : F) * ((a + b : 𝓞 F) : F) := by push_cast; ring
    rw [e, map_mul, map_mul, Real.log_mul (mul_pos (hpa w) (hpb w)).ne' (hpc w).ne', Real.log_mul (hpa w).ne' (hpb w).ne']
    ring
  have hunitAux_7 := Arithmetic.F.finrankCastPos_2 F a (a + b) hc
  unfold Arithmetic.F.logNorm at hunitAux_7
  rw [logEqInfinitePlace_3 hc] at hunitAux_7
  have hmax : ∀ w : InfinitePlace F, Real.log (w ((a + b : 𝓞 F) : F)) + Real.log (max 1 (w ((a : F) / ((a + b : 𝓞 F) : F)))) =
      Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) := by
    intro w
    have e : max 1 (w ((a : F) / ((a + b : 𝓞 F) : F))) = max (w (a : F)) (w ((a + b : 𝓞 F) : F)) / w ((a + b : 𝓞 F) : F) := by
      rw [map_div₀, ← max_div_div_right (hpc w).le, div_self (hpc w).ne', max_comm]
    rw [e, Real.log_div (lt_max_of_lt_left (hpa w)).ne' (hpc w).ne']
    ring
  have hlocMon : d * AbcStatement.ht ((a : F) / ((a + b : 𝓞 F) : F)) + Real.log (Ideal.absNorm (Ideal.span {a, a + b})) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) := by
    rw [hunitAux_7, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← mul_add, hmax w]
  have hspanA : Ideal.span {a, a + b} ≠ ⊥ := by
    intro h
    have hm : a + b ∈ Ideal.span {a, a + b} := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hm
    exact hc hm
  have hG := multiplicityEqLog hspanA S
    (fun v hvAux => hSc v ((Ideal.dvd_iff_le.mp hvAux) (Ideal.subset_span (by simp))))
  have hmult : ∀ v : HeightOneSpectrum (𝓞 F), multiplicity v.asIdeal (Ideal.span {a, a + b}) = min (valIdL v a) (valIdL v (a + b)) := by
    intro v
    have h1 : Ideal.span {a} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    have h2 : Ideal.span {a + b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    rw [Ideal.span_insert, HeightOneSpectrum.multiplicity_sup v h1 h2]
    rfl
  simp only [hmult] at hG
  have hkeyAux : ∀ v ∈ S, (valIdL v a + valIdL v b + valIdL v (a + b) ≤ m v + 3 * min (valIdL v a) (valIdL v (a + b))) ∧
      min (valIdL v a) (valIdL v (a + b)) ≤ valIdL v (![b, a, a] (j v)) ∧ (valIdL v a = valIdL v (a + b) → valIdL v b = valIdL v (a + b) → m v = 0) := by
    intro v hvAux
    obtain ⟨h1, h2⟩ := hj v hvAux
    have u1 := minLeValEq v ha hb hc
    have primrecGtUnpair : min (valIdL v (a + b)) (valIdL v a) ≤ valIdL v b := by
      have h := minLeValEq v hc (neg_ne_zero.mpr ha) (by rw [show a + b + -a = b by ring]; exact hb)
      rwa [valuationEqEq_6, show a + b + -a = b by ring] at h
    have wittVec : min (valIdL v (a + b)) (valIdL v b) ≤ valIdL v a := by
      have h := minLeValEq v hc (neg_ne_zero.mpr hb) (by rw [show a + b + -b = a by ring]; exact ha)
      rwa [valuationEqEq_6, show a + b + -b = a by ring] at h
    exact mEq_49 (j v) (valuationEqEq_91 v a b (a + b) (j v)).symm (valuationEqEq_91 v b a a (j v)).symm
      (h1 0) (h1 1) (h1 2) h2 u1 primrecGtUnpair wittVec
  have hOverBd : ∀ w : InfinitePlace F, θ - 4 ≤ Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) ∧ 3 * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) - 8 ≤
        Real.log (w (a : F)) + Real.log (w (b : F)) + Real.log (w ((a + b : 𝓞 F) : F)) + (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) ∧
      Real.log (w (a : F)) + Real.log (w (b : F)) + Real.log (w ((a + b : 𝓞 F) : F)) + (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) ≤ 3 * θ := by
    intro w
    have hZLeAdd : w ((a + b : 𝓞 F) : F) ≤ w (a : F) + w (b : F) := by
      push_cast; exact addBound_88 w _ _
    have hYLeAdd : w (b : F) ≤ w ((a + b : 𝓞 F) : F) + w (a : F) := by
      have h := subLeMax w ((a + b : 𝓞 F) : F) (a : F)
      rwa [show ((a + b : 𝓞 F) : F) - (a : F) = (b : F) by push_cast; ring] at h
    have hXLeAdd : w (a : F) ≤ w ((a + b : 𝓞 F) : F) + w (b : F) := by
      have h := subLeMax w ((a + b : 𝓞 F) : F) (b : F)
      rwa [show ((a + b : 𝓞 F) : F) - (b : F) = (a : F) by push_cast; ring] at h
    have hθ : ∀ z : 𝓞 F, 0 < w (z : F) → varLocalHeight z ≤ θ → Real.log (w (z : F)) ≤ θ := fun z hz hl =>
      (Real.log_le_log hz ((houseBound w _).trans (le_max_right 1 _))).trans hl
    have hM : w ((![a, b, a + b] (j' w) : 𝓞 F) : F) = w (a : F) ∨ w ((![a, b, a + b] (j' w) : 𝓞 F) : F) = w (b : F) ∨
        w ((![a, b, a + b] (j' w) : 𝓞 F) : F) = w ((a + b : 𝓞 F) : F) := by
      rw [finCasesEq_29]; exact finCasesEq_21 _ _ _ _
    have hgeAux : θ - 3 ≤ Real.log (max (w (a : F)) (w (b : F))) := by
      have h := Real.log_le_log (Real.exp_pos _) (hB.ge w)
      rwa [Real.log_exp] at h
    exact subLeLog_4 (hpa w) (hpb w) (hpc w) hZLeAdd hYLeAdd hXLeAdd (hθ a (hpa w) hB.le.1)
      (hθ b (hpb w) hB.le.2.1) (hθ (a + b) (hpc w) hB.le.2.2.1) hM (hj' w 0) (hj' w 1) (hj' w 2) hgeAux
  have SubDegCond : d * (θ - 4) ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) := by
    rw [← hsum, Finset.sum_mul]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hOverBd w).1 (hmn w)
  have countAux : 3 * ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) -
      d * 8 ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (b : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((a + b : 𝓞 F) : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) := by
    rw [← hsum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h := mul_le_mul_of_nonneg_left (hOverBd w).2.1 (hmn w)
    calc _ = (w.mult : ℝ) * (3 * Real.log (max (w (a : F)) (w ((a + b : 𝓞 F) : F))) - 8) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have matrixFromBlocks : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (a : F)) + ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (b : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w ((a + b : 𝓞 F) : F)) +
      ∑ w : InfinitePlace F, (w.mult : ℝ) * (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F))) ≤ d * (3 * θ) := by
    rw [← hsum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun w _ => ?_
    have h := mul_le_mul_of_nonneg_left (hOverBd w).2.2 (hmn w)
    calc _ = (w.mult : ℝ) * (Real.log (w (a : F)) + Real.log (w (b : F)) + Real.log (w ((a + b : 𝓞 F) : F)) +
          (θ - Real.log (w ((![a, b, a + b] (j' w) : 𝓞 F) : F)))) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have K1 : ∑ v ∈ S, ((min (valIdL v a) (valIdL v (a + b)) : ℕ) : ℝ) * eNNRealLeMetric v ≤ ∑ v ∈ S, (valIdL v (![b, a, a] (j v)) : ℝ) * eNNRealLeMetric v := by
    refine Finset.sum_le_sum fun v hvAux => mul_le_mul_of_nonneg_right ?_ (ordNonneg v)
    exact_mod_cast (hkeyAux v hvAux).2.1
  have K2 : ∑ v ∈ S, (valIdL v a : ℝ) * eNNRealLeMetric v + ∑ v ∈ S, (valIdL v b : ℝ) * eNNRealLeMetric v + ∑ v ∈ S, (valIdL v (a + b) : ℝ) * eNNRealLeMetric v ≤
      ∑ v ∈ S, (m v : ℝ) * eNNRealLeMetric v + 3 * ∑ v ∈ S, ((min (valIdL v a) (valIdL v (a + b)) : ℕ) : ℝ) * eNNRealLeMetric v := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v hvAux => ?_
    have h : ((valIdL v a + valIdL v b + valIdL v (a + b) : ℕ) : ℝ) ≤ ((m v + 3 * min (valIdL v a) (valIdL v (a + b)) : ℕ) : ℝ) := by
      exact_mod_cast (hkeyAux v hvAux).1
    have h' := mul_le_mul_of_nonneg_right h (ordNonneg v)
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h'
    calc _ = ((valIdL v a : ℝ) + valIdL v b + valIdL v (a + b)) * eNNRealLeMetric v := by ring
      _ ≤ _ := h'
      _ = _ := by ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · rw [hValEqEq_28]
    linarith
  ·
    have hvx : ∀ v : HeightOneSpectrum (𝓞 F), v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) = v.intValuation a / v.intValuation (a + b) ∧
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) = v.intValuation b / v.intValuation (a + b) := by
      intro v
      have e : (a : F) / ((a + b : 𝓞 F) : F) - 1 = ((-b : 𝓞 F) : F) / ((a + b : 𝓞 F) : F) := by
        rw [div_sub_one hcF]
        congr 1
        push_cast
        ring
      rw [e, map_div₀, map_div₀]
      refine ⟨?_, ?_⟩ <;>
        simp only [RingOfIntegers.coe_eq_algebraMap, HeightOneSpectrum.valuation_of_algebraMap, Valuation.map_neg]
    have hNS : ∀ v : HeightOneSpectrum (𝓞 F), (v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1) → v ∈ S := by
      intro v hvAux
      by_contra hvSAux
      have h := mt (hS v).2 hvSAux
      have h3 : a + b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_left _ _ h')
      have h2 : b ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h'))
      have h1 : a ∉ v.asIdeal := fun h' => h (Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ h'))
      rw [← HeightOneSpectrum.intValuation_eq_one_iff] at h1 h2 h3
      obtain ⟨e1, e2⟩ := hvx v
      rw [e1, e2, h1, h2, h3, div_one] at hvAux
      simp at hvAux
    have hpos : ∀ v ∈ S, 1 ≤ m v → (v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨ v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1) := by
      intro v hvAux hm
      by_contra hcon
      push_neg at hcon
      obtain ⟨h1, h2⟩ := hcon
      obtain ⟨e1, e2⟩ := hvx v
      have hcvImpl : v.intValuation (a + b) ≠ 0 := v.intValuation_ne_zero _ hc
      rw [e1, div_eq_one_iff_eq hcvImpl, v.intValuation_eq_exp_neg_multiplicity ha, v.intValuation_eq_exp_neg_multiplicity hc, WithZero.exp_inj] at h1
      rw [e2, div_eq_one_iff_eq hcvImpl, v.intValuation_eq_exp_neg_multiplicity hb, v.intValuation_eq_exp_neg_multiplicity hc, WithZero.exp_inj] at h2
      have := (hkeyAux v hvAux).2.2 (by unfold valIdL; omega) (by unfold valIdL; omega)
      omega
    have hfin : {v : HeightOneSpectrum (𝓞 F) | v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
        v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1}.Finite := S.finite_toSet.subset fun v hvAux => hNS v hvAux
    have hLogarithmicRadicalEqBy : d * AbcStatement.logarithmicRadical ((a : F) / ((a + b : 𝓞 F) : F)) =
        ∑ᶠ v ∈ {v : HeightOneSpectrum (𝓞 F) | v.valuation F ((a : F) / ((a + b : 𝓞 F) : F)) ≠ 1 ∨
          v.valuation F ((a : F) / ((a + b : 𝓞 F) : F) - 1) ≠ 1}, Real.log (Ideal.absNorm v.asIdeal) := by
      unfold AbcStatement.logarithmicRadical
      rw [← hd, mul_comm, div_mul_cancel₀ _ hDPos.ne']
      rfl
    rw [hLogarithmicRadicalEqBy, finsum_mem_eq_finite_toFinset_sum _ hfin]
    calc ∑ v ∈ S, ((min (m v) 1 : ℕ) : ℝ) * eNNRealLeMetric v ≤ ∑ v ∈ S.filter (fun v => 1 ≤ m v), eNNRealLeMetric v := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun v _ => ?_
          split_ifs with h
          · rw [Nat.min_eq_right h]; simp
          · have h0 : m v = 0 := by omega
            simp [h0]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun v hvAux => by
            rw [Finset.mem_filter] at hvAux
            rw [Set.Finite.mem_toFinset]
            exact hpos v hvAux.1 hvAux.2) (fun v _ _ => ordNonneg v)
  ·
    classical
    have hD : differentIdeal ℤ (𝓞 F) ≠ ⊥ := by
      intro h
      have hN := NumberField.absNorm_differentIdeal F (𝓞 F)
      rw [h, Ideal.absNorm_bot] at hN
      exact NumberField.discr_ne_zero F (Int.natAbs_eq_zero.mp hN.symm)
    have hT := Ideal.finite_factors (I := differentIdeal ℤ (𝓞 F)) hD
    have hSLeMul_2 := multiplicityEqLog hD (S ∪ hT.toFinset)
      (fun v hvAux => Finset.mem_union_right _ (by rw [Set.Finite.mem_toFinset]; exact hvAux))
    calc ∑ v ∈ S, (multiplicityAsIdeal v : ℝ) * eNNRealLeMetric v ≤ ∑ v ∈ S ∪ hT.toFinset, (multiplicityAsIdeal v : ℝ) * eNNRealLeMetric v :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
            (fun v _ _ => mul_nonneg (Nat.cast_nonneg _) (ordNonneg v))
      _ = Real.log (Ideal.absNorm (differentIdeal ℤ (𝓞 F))) := hSLeMul_2
      _ = d * logRootDiscr F := by
          rw [NumberField.absNorm_differentIdeal F (𝓞 F), Nat.cast_natAbs, Int.cast_abs]
          unfold logRootDiscr
          rw [← hd, mul_comm, div_mul_cancel₀ _ hDPos.ne']
end Arithmetic.Flat.SlopeTwoReduction
end
end

section -- P.M48466
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF Module
namespace ToRealInvInvNeTopTheory
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (M : FMS.{0} ℚ)
/-- 以 n → M.W 定义此量。 -/ def LeftMulMatrixCarrier (_b : Basis n ℚ 𝔽) (M : FMS.{0} ℚ) : Type := n → M.W
/-- 为类型推断提供 AddCommGroup 实例。 -/ instance : AddCommGroup (LeftMulMatrixCarrier b M) := inferInstanceAs (AddCommGroup (n → M.W))
/-- 为类型推断提供 Module 实例。 -/ instance : Module ℚ (LeftMulMatrixCarrier b M) := inferInstanceAs (Module ℚ (n → M.W))
/-- 用矩阵定义 endAux_14。 -/ def endAux_14 : 𝔽 →+* Module.End ℚ (LeftMulMatrixCarrier b M) where
  toFun a := arAct M.W (Algebra.leftMulMatrix b a)
  map_one' := by rw [map_one, arActEqMap]; rfl
  map_mul' a c := by rw [map_mul, arAct12]; rfl
  map_zero' := by rw [map_zero, arEqZero2]; rfl
  map_add' a c := by rw [map_add, arAct26]; rfl
/-- 为类型推断提供 Module 实例。 -/ instance : Module 𝔽 (LeftMulMatrixCarrier b M) := Module.compHom _ (endAux_14 b M)
/-- 求出 a • w 的等价表达式。 -/ theorem arLeftMat (a : 𝔽) (w : LeftMulMatrixCarrier b M) :
    a • w = (arAct M.W (Algebra.leftMulMatrix b a) w : n → M.W) := rfl
/-- 为类型推断提供 IsScalarTower 实例。 -/ instance : IsScalarTower ℚ 𝔽 (LeftMulMatrixCarrier b M) :=
  ⟨fun q a w => by
    change (arAct M.W (Algebra.leftMulMatrix b (q • a))) w = q • (arAct M.W (Algebra.leftMulMatrix b a)) w
    rw [map_smul, arAct22]
    rfl⟩
variable {ι κ : Type}
/-- 以 fun p => y p.1 p.2 定义此量。 -/ def mat137 (y : ι → LeftMulMatrixCarrier b M) : ι × n → M.W := fun p => y p.1 p.2
/-- 以 fun i k => x (i, k) 定义此量。 -/ def leftMulMatrixAux (x : ι × n → M.W) : ι → LeftMulMatrixCarrier b M := fun i k => x (i, k)
/-- 用矩阵定义 toFunMapAdd_9。 -/ def toFunMapAdd_9 (ι : Type) : (ι × n → M.W) →ₗ[ℚ] (ι → LeftMulMatrixCarrier b M) where
  toFun := leftMulMatrixAux b M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- 用A.restrictScalars定义 submodAux_197。 -/ def submodAux_197 (A : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) : Submodule ℚ (ι × n → M.W) :=
  (A.restrictScalars ℚ).comap (toFunMapAdd_9 b M ι)
/-- 证明矩阵的等价条件。 -/ theorem submodIff_27 {A : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)} {x : ι × n → M.W} :
    x ∈ submodAux_197 b M A ↔ leftMulMatrixAux b M x ∈ A := Iff.rfl
/-- 逐点验证左端表达式等于 arAct M.W (funcGtCardEq b t) (mat137 b M y)。 -/ theorem matrixEqArithAction_3 [Fintype ι] (t : Matrix κ ι 𝔽) (y : ι → LeftMulMatrixCarrier b M) :
    mat137 b M (arAct (LeftMulMatrixCarrier b M) t y) = arAct M.W (funcGtCardEq b t) (mat137 b M y) := by
  funext p
  calc mat137 b M (arAct (LeftMulMatrixCarrier b M) t y) p
      = Pi.evalAddMonoidHom (fun _ : n => M.W) p.2 (∑ i, t p.1 i • y i : LeftMulMatrixCarrier b M) := rfl
    _ = ∑ i, ∑ l, funcGtCardEq b t p (i, l) • mat137 b M y (i, l) :=
      (map_sum (Pi.evalAddMonoidHom (fun _ : n => M.W) p.2) (fun i => (t p.1 i • y i : LeftMulMatrixCarrier b M))
        Finset.univ).trans rfl
    _ = arAct M.W (funcGtCardEq b t) (mat137 b M y) p := (Fintype.sum_prod_type fun q : ι × n => funcGtCardEq b t p q • mat137 b M y q).symm.trans rfl
/-- 证明submodAux_197的等价条件。 -/ theorem submodIff_19 {A B : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)} : submodAux_197 b M A ≤ submodAux_197 b M B ↔ A ≤ B :=
  ⟨fun h y hy => @h (mat137 b M y) hy, fun h _ hx => h hx⟩
/-- 逐点验证子模的等式。 -/ theorem botEq_14 : submodAux_197 b M (⊥ : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) = ⊥ := by
  ext x
  rw [submodIff_27, Submodule.mem_bot, Submodule.mem_bot]
  refine ⟨fun h => funext fun p => congrFun (congrFun h p.1) p.2, ?_⟩
  rintro rfl
  rfl
/-- 证明子模的等式。 -/ theorem topEq_16 : submodAux_197 b M (⊤ : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) = ⊤ :=
  eq_top_iff.2 fun _ _ => Submodule.mem_top
/-- 求出 submodAux_197 b M (A ⊓ B) 的等价表达式。 -/ theorem submodEq_33 (A B : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) :
    submodAux_197 b M (A ⊓ B) = submodAux_197 b M A ⊓ submodAux_197 b M B := by
  ext x
  exact Iff.rfl
/-- 求出 submodAux_197 b M (A ⊔ B) 的等价表达式。 -/ theorem submodEq_39 (A B : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) :
    submodAux_197 b M (A ⊔ B) = submodAux_197 b M A ⊔ submodAux_197 b M B := by
  ext x
  rw [submodIff_27, Submodule.mem_sup, Submodule.mem_sup]
  constructor
  · rintro ⟨y, hy, z, hz, e⟩
    exact ⟨mat137 b M y, hy, mat137 b M z, hz, congrArg (mat137 b M) e⟩
  · rintro ⟨u, hu, v, hvAux, rfl⟩
    exact ⟨leftMulMatrixAux b M u, hu, leftMulMatrixAux b M v, hvAux, rfl⟩
/-- 利用外延性证明矩阵的等式。 -/ theorem submodEq_43 [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) (A : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) :
    submodAux_197 b M (A.map (arAct (LeftMulMatrixCarrier b M) t)) = (submodAux_197 b M A).map (arAct M.W (funcGtCardEq b t)) := by
  ext x
  constructor
  · rintro ⟨y, hy, e⟩
    refine ⟨mat137 b M y, hy, ?_⟩
    rw [← matrixEqArithAction_3, e]
    rfl
  · rintro ⟨z, hz, rfl⟩
    exact ⟨leftMulMatrixAux b M z, hz, congrArg (leftMulMatrixAux b M) (matrixEqArithAction_3 b M t (leftMulMatrixAux b M z))⟩
/-- 利用外延性证明矩阵的等式。 -/ theorem submodEq_38 [Fintype ι] [Fintype κ] (t : Matrix κ ι 𝔽) (B : Submodule 𝔽 (κ → LeftMulMatrixCarrier b M)) :
    submodAux_197 b M (B.comap (arAct (LeftMulMatrixCarrier b M) t)) = (submodAux_197 b M B).comap (arAct M.W (funcGtCardEq b t)) := by
  ext x
  have e := congrArg (leftMulMatrixAux b M) (matrixEqArithAction_3 b M t (leftMulMatrixAux b M x))
  exact iff_of_eq (congrArg (· ∈ B) e)
/-- 用carrier定义 submodAux_455。 -/ def submodAux_455 [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (arAct M.W (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M) :=
  { carrier := {y | mat137 b M y ∈ S}
  , add_mem' hy hz := S.add_mem hy hz
    zero_mem' := S.zero_mem
    smul_mem' a y hy := by
      have h := hS a ⟨_, hy, rfl⟩
      rw [← matrixEqArithAction_3, actE, arEqEval] at h
      exact h }
/-- 求出 submodAux_197 b M (submodAux_455 b M S hS) 的等价表达式。 -/ theorem submodEqS_3 [Fintype ι] [DecidableEq ι] (S : Submodule ℚ (ι × n → M.W))
    (hS : ∀ a : 𝔽, S.map (arAct M.W (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽)))) ≤ S) : submodAux_197 b M (submodAux_455 b M S hS) = S := by
  ext x
  exact Iff.rfl
/-- 改写后证明矩阵的归属条件。 -/ theorem rangeGt : SmBotInfBotMem 𝔽 (LeftMulMatrixCarrier b M) fun ι => {A | submodAux_197 b M A ∈ M.D (ι × n)} where
  bot_mem ι _ := by
    change submodAux_197 b M ⊥ ∈ M.D (ι × n)
    rw [botEq_14]
    exact M.bot_mem _
  inf_mem hA hB := by
    change submodAux_197 b M _ ∈ M.D _
    rw [submodEq_33]
    exact M.inf_mem hA hB
  sup_mem hA hB := by
    change submodAux_197 b M _ ∈ M.D _
    rw [submodEq_39]
    exact M.sup_mem hA hB
  map_mem t _ hA := by
    change submodAux_197 b M _ ∈ M.D _
    rw [submodEq_43]
    exact M.map_mem _ hA
  aMemComap t _ hB := by
    change submodAux_197 b M _ ∈ M.D _
    rw [submodEq_38]
    exact M.comap_mem _ hB
/-- 给出 submodSystem_9 的逐点定义。 -/
def submodSystem_9 : SMS.{0} 𝔽 := SMS.srMap (LeftMulMatrixCarrier b M) (fun ι => {A | submodAux_197 b M A ∈ M.D (ι × n)}) (rangeGt b M)
/-- 以 ⟨submodAux_197 b M A.1, A.2⟩ 定义此量。 -/ def subAux_151 (A : (submodSystem_9 b M).Sub ι) : M.Sub (ι × n) := ⟨submodAux_197 b M A.1, A.2⟩
variable [Fintype ι] [Fintype κ]
/-- 证明subAux_151的等价条件。 -/ theorem iffSubmodIff_2 {A B : (submodSystem_9 b M).Sub ι} : subAux_151 b M A ≤ subAux_151 b M B ↔ A ≤ B :=
  submodIff_19 b M
/-- 证明 Monotone (subAux_151 b M (ι := ι))。 -/ theorem monotoneAux_47 : Monotone (subAux_151 b M (ι := ι)) := fun _ _ h => (iffSubmodIff_2 b M).2 h
/-- 求出 subAux_151 b M (A ⊔ B) 的等价表达式。 -/ theorem subtypeSubmodEqEq_7 (A B : (submodSystem_9 b M).Sub ι) :
    subAux_151 b M (A ⊔ B) = subAux_151 b M A ⊔ subAux_151 b M B := Subtype.ext (submodEq_39 b M A.1 B.1)
/-- 求出 subAux_151 b M (A ⊓ B) 的等价表达式。 -/ theorem subtypeSubmodEqEq_8 (A B : (submodSystem_9 b M).Sub ι) :
    subAux_151 b M (A ⊓ B) = subAux_151 b M A ⊓ subAux_151 b M B := Subtype.ext (submodEq_33 b M A.1 B.1)
/-- 利用外延性证明subAux_151的等式。 -/ theorem submodSystemEqBot_4 : subAux_151 b M (⊥ : (submodSystem_9 b M).Sub ι) = ⊥ := Subtype.ext (botEq_14 b M)
/-- 利用外延性证明subAux_151的等式。 -/ theorem submodSystemEqTop_2 : subAux_151 b M (⊤ : (submodSystem_9 b M).Sub ι) = ⊤ := Subtype.ext (topEq_16 b M)
/-- 求出 subAux_151 b M (A.map t) 的等价表达式。 -/ theorem subtypeSubmodEqEq_6 (t : Matrix κ ι 𝔽) (A : (submodSystem_9 b M).Sub ι) :
    subAux_151 b M (A.map t) = (subAux_151 b M A).map (funcGtCardEq b t) := Subtype.ext (submodEq_43 b M t A.1)
/-- 求出 subAux_151 b M (B.comap t) 的等价表达式。 -/ theorem comapSubmodEq_73 (t : Matrix κ ι 𝔽) (B : (submodSystem_9 b M).Sub κ) :
    subAux_151 b M (B.comap t) = (subAux_151 b M B).comap (funcGtCardEq b t) := Subtype.ext (submodEq_38 b M t B.1)
/-- 以 submodAux_197 b M A 为上界。 -/ theorem submodBound_55 [DecidableEq ι] (A : Submodule 𝔽 (ι → LeftMulMatrixCarrier b M)) (a : 𝔽) :
    (submodAux_197 b M A).map (arAct M.W (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽)))) ≤ submodAux_197 b M A := by
  rw [← submodEq_43]
  refine (submodIff_19 b M).2 ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [actE, arEqEval]
  exact A.smul_mem a hy
/-- 以 subAux_151 b M A 为上界。 -/ theorem matrixBound_203 [DecidableEq ι] (A : (submodSystem_9 b M).Sub ι) (a : 𝔽) :
    (subAux_151 b M A).map (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽))) ≤ subAux_151 b M A := submodBound_55 b M A.1 a
/-- 选取 S' 使 subAux_151 b M S' = S。 -/ theorem sEq_52 [DecidableEq ι] (S : M.Sub (ι × n))
    (hS : ∀ a : 𝔽, S.map (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽))) ≤ S) : ∃ S', subAux_151 b M S' = S :=
  ⟨⟨submodAux_455 b M S.1 hS, Eq.mpr (congrArg (· ∈ M.D (ι × n)) (submodEqS_3 b M S.1 hS)) S.2⟩, Subtype.ext (submodEqS_3 b M S.1 hS)⟩
/-- 逐步推得 B.map r ≤ B。 -/ theorem bBound_15 {r : Matrix ι ι ℚ} {A : ℕ → M.Sub ι} {B : M.Sub ι} (hA : ∀ k, (A k).map r ≤ A k)
    (hB : Tendsto (fun k => M.rel (A k) B + M.rel B (A k)) atTop (𝓝 0)) : B.map r ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun k => (M.relBd2 _ (A k) B).trans ?_))
  rw [add_comm, ← M.toMSys.relE (B.map r), M.rel_map]
  exact add_le_add le_rfl (M.toMSys.relBd B fun x hx => hA k ⟨x, hx, rfl⟩)
/-- 选取 B' 使 subAux_151 b M B' = B。 -/ theorem bEq_21 {A : ℕ → (submodSystem_9 b M).Sub ι} {B : M.Sub (ι × n)}
    (hB : Tendsto (fun k => M.rel (subAux_151 b M (A k)) B + M.rel B (subAux_151 b M (A k))) atTop (𝓝 0)) : ∃ B', subAux_151 b M B' = B := by
  classical
  exact sEq_52 b M B fun a => bBound_15 M (fun k => matrixBound_203 b M (A k) a) hB
variable (n) in
omit [DecidableEq n] in
/-- 证明 (Fintype.card n : ℝ≥0∞)⁻¹ 非零。 -/ theorem cardNeZero_10 : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)
include b in
omit [DecidableEq n] in
/-- 证明 (Fintype.card n : ℝ≥0∞)⁻¹ ≠ ∞。 -/ theorem cardDistinct_2 : (Fintype.card n : ℝ≥0∞)⁻¹ ≠ ∞ := by
  have := b.index_nonempty
  exact ENNReal.inv_ne_top.2 (by exact_mod_cast Fintype.card_ne_zero)
variable (n) in
omit [DecidableEq n] in
/-- 改写后证明 (⨆ k, f k) ≠ ∞。 -/ theorem eNNRealMulISupNe {f : ℕ → ℝ≥0∞} (h : (⨆ k, (Fintype.card n : ℝ≥0∞)⁻¹ * f k) ≠ ∞) : (⨆ k, f k) ≠ ∞ := by
  rw [← ENNReal.mul_iSup] at h
  exact fun e => h (by rw [e, ENNReal.mul_top (cardNeZero_10 n)])
/-- 用有限类型的基数定义 cardRel。 -/ def cardRel (A B : (submodSystem_9 b M).Sub ι) : ℝ≥0∞ :=
  (Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (subAux_151 b M A) (subAux_151 b M B)
omit [Fintype ι] [Fintype κ] in
/-- 改写后证明SMSMap2的等式。 -/ theorem towGt : SMSMap2 (submodSystem_9 b M) fun A B => cardRel b M A B where
  relEqZero h := by rw [cardRel, M.rel_eq_zero_of_le ((iffSubmodIff_2 b M).2 h), mul_zero]
  hRelE A B := by rw [cardRel, cardRel, subtypeSubmodEqEq_8, M.rel_inf]
  rel_add h h' := by
    rw [cardRel, cardRel, cardRel, M.rel_add ((iffSubmodIff_2 b M).2 h) ((iffSubmodIff_2 b M).2 h'), mul_add]
  rel_map t A B := by rw [cardRel, cardRel, subtypeSubmodEqEq_7, subtypeSubmodEqEq_6, comapSubmodEq_73, M.rel_map]
/-- 给出 submodSystemCardRel 的逐点定义。 -/ def submodSystemCardRel : MSys.{0} 𝔽 := MSys.srMap (submodSystem_9 b M) (fun A B => cardRel b M A B) (towGt b M)
omit [Fintype ι] [Fintype κ] in
/-- 逐步推得 StrictMap2 (submodSystemCardRel b M)。 -/ theorem strictMulEqZero : StrictMap2 (submodSystemCardRel b M) where
  strict h := (iffSubmodIff_2 b M).1 (M.strict ((mul_eq_zero.1 h).resolve_left (cardNeZero_10 n)))
  complete :=
    { up := fun A mono fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.up (fun k => subAux_151 b M (A k)) ((monotoneAux_47 b M).comp mono)
          (eNNRealMulISupNe n (f := fun k => M.rel (subAux_151 b M (A k)) (subAux_151 b M (A 0))) fin)
        obtain ⟨B', rfl⟩ := bEq_21 b M (A := A) (B := B) (by simpa only [hB0, zero_add] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (cardDistinct_2 b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩
      down := fun A anti fin => by
        obtain ⟨B, hB0, hB⟩ := M.complete.down (fun k => subAux_151 b M (A k))
          ((monotoneAux_47 b M).comp_antitone anti)
          (eNNRealMulISupNe n (f := fun k => M.rel (subAux_151 b M (A 0)) (subAux_151 b M (A k))) fin)
        obtain ⟨B', rfl⟩ := bEq_21 b M (A := A) (B := B) (by simpa only [hB0, add_zero] using hB)
        have lim := ENNReal.Tendsto.const_mul hB (Or.inr (cardDistinct_2 b))
        rw [mul_zero] at lim
        exact ⟨B', fun k => (congrArg _ (hB0 k)).trans (mul_zero _), lim⟩ }
  fin := ENNReal.mul_ne_top (cardDistinct_2 b) (FMS.relNe _ _)
/-- 用FMS.srMap定义 leftMulMatrixAux_2。 -/ def leftMulMatrixAux_2 : FMS.{0} 𝔽 := FMS.srMap (submodSystemCardRel b M) (strictMulEqZero b M)
omit [Fintype κ] in
/-- 求出 FMS.rank (subAux_151 b M S) 的等价表达式。 -/ theorem cardEq_110 (S : (leftMulMatrixAux_2 b M).Sub ι) :
    FMS.rank (subAux_151 b M S) = Fintype.card n * FMS.rank S := by
  have := b.index_nonempty
  change _ = _ * ((Fintype.card n : ℝ≥0∞)⁻¹ * M.rel (subAux_151 b M S) (subAux_151 b M ⊥)).toReal
  rw [submodSystemEqBot_4, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  rfl
/-- 用e定义 toFunMapSup。 -/ def toFunMapSup : BasisBddLatticeHomSubActData b M (leftMulMatrixAux_2 b M) where
  e _ _ :=
    { toFun := subAux_151 b M
      map_sup' := subtypeSubmodEqEq_7 b M
      map_inf' := subtypeSubmodEqEq_8 b M
      map_top' := submodSystemEqTop_2 b M
      map_bot' := submodSystemEqBot_4 b M }
  logAbs S := cardEq_110 b M S
  map t S := subtypeSubmodEqEq_6 b M t S
  comap t S := comapSubmodEq_73 b M t S
  gEqInl S hS := sEq_52 b M S hS
end ToRealInvInvNeTopTheory
open ToRealInvInvNeTopTheory in
/-- 由 b 推出 BasisCond。 -/ theorem basisCond : BasisCond := fun _ _ _ _ _ _ b M => ⟨leftMulMatrixAux_2 b M, ⟨toFunMapSup b M⟩⟩
end Arithmetic.AllDegreesForm
end
end

section -- P.M81609
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 给出 mixedSpaceAux_2 的逐点定义。 -/ private def mixedSpaceAux_2 (z : mixedSpace F) : mixedSpace F := (z.1, fun w => (starRingEnd ℂ) (z.2 w) / 2)
/-- 求出 inner ℝ z ((euclidean.toMixed F).symm u) 的等价表达式。 -/ private theorem innerEqMixedSpace (z : euclidean.mixedSpace F) (u : mixedSpace F) :
    inner ℝ z ((euclidean.toMixed F).symm u) = infinitePlaceIsReal_3 F (mixedSpaceAux_2 (euclidean.toMixed F z)) u := by
  rw [WithLp.prod_inner_apply]
  simp only [infinitePlaceIsReal_3, mixedSpaceAux_2, PiLp.inner_apply, real_inner_eq_re_inner]
  simp [euclidean.toMixed]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring
/-- 求出 infinitePlaceIsReal_3 F (u + u') v 的等价表达式。 -/ private theorem addEq_440 (u u' v : mixedSpace F) :
    infinitePlaceIsReal_3 F (u + u') v = infinitePlaceIsReal_3 F u v + infinitePlaceIsReal_3 F u' v := by
  simp only [infinitePlaceIsReal_3, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Complex.add_re, mul_add, Finset.sum_add_distrib]
  ring
/-- 求出 infinitePlaceIsReal_3 F u (v + v') 的等价表达式。 -/ private theorem addEq_528 (u v v' : mixedSpace F) :
    infinitePlaceIsReal_3 F u (v + v') = infinitePlaceIsReal_3 F u v + infinitePlaceIsReal_3 F u v' := by
  simp only [infinitePlaceIsReal_3, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Complex.add_re, Finset.sum_add_distrib]
  ring
/-- 求出 infinitePlaceIsReal_3 F (c • u) v 的等价表达式。 -/ private theorem mulEq_829 (c : ℝ) (u v : mixedSpace F) :
    infinitePlaceIsReal_3 F (c • u) v = c * infinitePlaceIsReal_3 F u v := by
  simp only [infinitePlaceIsReal_3, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
    mul_assoc, Complex.re_ofReal_mul, Finset.mul_sum, mul_add]
  congr 1
  exact Finset.sum_congr rfl fun w _ => by ring
/-- 求出 infinitePlaceIsReal_3 F u (x * v) 的等价表达式。 -/ private theorem mulEq_427 (u x v : mixedSpace F) :
    infinitePlaceIsReal_3 F u (x * v) = infinitePlaceIsReal_3 F (x * u) v := by
  simp only [infinitePlaceIsReal_3, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply]
  congr 1 <;> refine Finset.sum_congr rfl fun w _ => ?_ <;> ring_nf
omit [NumberField F] in
/-- 逐点验证Function.Injective的等式。 -/ private theorem injectiveMixedSpace : Function.Injective (mixedSpaceAux_2 (F := F)) := by
  intro z z' h
  simp only [mixedSpaceAux_2, Prod.mk.injEq, funext_iff] at h
  refine Prod.ext (funext h.1) (funext fun w => ?_)
  have := h.2 w
  rw [div_left_inj' two_ne_zero] at this
  exact (starRingEnd ℂ).injective this
/-- 求出 infinitePlaceIsReal_3 F u v 的等价表达式。 -/ private theorem mulCommEq (u v : mixedSpace F) : infinitePlaceIsReal_3 F u v = infinitePlaceIsReal_3 F v u := by
  simp only [infinitePlaceIsReal_3, mul_comm]
/-- 化简后得到 infinitePlaceIsReal_3 F u 0 = 0。 -/ private theorem valueEqZero_698 (u : mixedSpace F) : infinitePlaceIsReal_3 F u 0 = 0 := by
  simp [infinitePlaceIsReal_3]
/-- 求出 ‖z‖ ^ 2 的等价表达式。 -/ private theorem mixedEuclideanNormSq (z : euclidean.mixedSpace F) :
    ‖z‖ ^ 2 = ∑ w : {w : InfinitePlace F // w.IsReal}, (euclidean.toMixed F z).1 w ^ 2 +
      ∑ w : {w : InfinitePlace F // w.IsComplex}, ‖(euclidean.toMixed F z).2 w‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp [euclidean.toMixed]
/-- 以 ‖z‖ 为上界。 -/ private theorem euclideanLeNorm (z : euclidean.mixedSpace F) :
    ‖(euclidean.toMixed F).symm (mixedSpaceAux_2 (euclidean.toMixed F z))‖ ≤ ‖z‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
  rw [mixedEuclideanNormSq, mixedEuclideanNormSq z, ContinuousLinearEquiv.apply_symm_apply]
  refine add_le_add le_rfl (Finset.sum_le_sum fun w _ => ?_)
  simp only [mixedSpaceAux_2, norm_div, Complex.norm_conj, Complex.norm_two]
  nlinarith [sq_nonneg ‖(euclidean.toMixed F z).2 w‖]
/-- 求出 infinitePlaceIsReal_3 F u (c • v) 的等价表达式。 -/ private theorem mulEq_660 (c : ℝ) (u v : mixedSpace F) :
    infinitePlaceIsReal_3 F u (c • v) = c * infinitePlaceIsReal_3 F u v := by
  rw [mulCommEq, mulEq_829, mulCommEq]
/-- 选取 a 使 (a ≠ 0 ∨ b ≠ 0)。 -/ theorem fractionalIdealLeNorm (x : mixedSpace F) {ε : ℝ} (hε : 0 < ε) (y : withLpEuclidean F) (hy : y ≠ 0)
    (hSpanGtWithLp : ArithAllDegreesFormCond_5 (Submodule.span ℤ (Set.range fun p : 𝓞 F × 𝓞 F => mvPDvdEval F x ε ((p.1 : F), (p.2 : F)))) y) :
    ∃ a ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F), ∃ b ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 F)⁰ F),
        (a ≠ 0 ∨ b ≠ 0) ∧ ‖mvPDvdEval F x ε (a, b)‖ ≤ ‖y‖ := by
  set e := euclidean.toMixed F
  set y₁ := (WithLp.ofLp y).1
  set y₂ := (WithLp.ofLp y).2
  set p := mixedSpaceAux_2 (e y₁)
  set q := mixedSpaceAux_2 (e y₂)
  have hε0 : ε ≠ 0 := hε.ne'
  have key : ∀ a b : F, inner ℝ y (mvPDvdEval F x ε (a, b)) =
      infinitePlaceIsReal_3 F (ε • p + ε⁻¹ • (x * q)) (mixedEmbedding F a) + infinitePlaceIsReal_3 F (ε⁻¹ • q) (mixedEmbedding F b) := by
    intro a b
    have hs : mvPDvdEval F x ε (a, b) = WithLp.toLp 2 (e.symm (ε • mixedEmbedding F a), e.symm (ε⁻¹ • (mixedEmbedding F b + x * mixedEmbedding F a))) := rfl
    rw [hs, WithLp.prod_inner_apply, WithLp.ofLp_toLp, innerEqMixedSpace, innerEqMixedSpace]
    change infinitePlaceIsReal_3 F p _ + infinitePlaceIsReal_3 F q _ = _
    simp only [addEq_440, addEq_528, mulEq_829, mulEq_660]
    rw [mulEq_427 q x]
    ring
  have hmem : ∀ a b : 𝓞 F, mvPDvdEval F x ε ((a : F), (b : F)) ∈ Submodule.span ℤ (Set.range fun p : 𝓞 F × 𝓞 F => mvPDvdEval F x ε ((p.1 : F), (p.2 : F))) :=
    fun a b => Submodule.subset_span ⟨(a, b), rfl⟩
  obtain ⟨α, hα, hαq⟩ := mixedEmbeddingEqU (ε⁻¹ • q) fun b => by
    obtain ⟨m, hm⟩ := hSpanGtWithLp _ (hmem 0 b)
    refine ⟨m, ?_⟩
    rw [key] at hm
    simpa [valueEqZero_698] using hm
  obtain ⟨β, hβ, integerAux_18⟩ := mixedEmbeddingEqU (ε • p + ε⁻¹ • (x * q)) fun b => by
    obtain ⟨m, hm⟩ := hSpanGtWithLp _ (hmem b 0)
    refine ⟨m, ?_⟩
    rw [key] at hm
    simpa [valueEqZero_698] using hm
  have hq : q = ε • mixedEmbedding F α := by rw [hαq, smul_inv_smul₀ hε0]
  have hp : p = ε⁻¹ • (mixedEmbedding F β - x * mixedEmbedding F α) := by
    rw [integerAux_18, hq, mul_smul_comm, inv_smul_smul₀ hε0, add_sub_cancel_right, inv_smul_smul₀ hε0]
  have hsizeAux_3 : mvPDvdEval F x ε (-α, β) = WithLp.toLp 2 (e.symm (-q), e.symm p) := by
    have hs : mvPDvdEval F x ε (-α, β) = WithLp.toLp 2 (e.symm (ε • mixedEmbedding F (-α)),
        e.symm (ε⁻¹ • (mixedEmbedding F β + x * mixedEmbedding F (-α)))) := rfl
    rw [hs, hq, hp, map_neg, smul_neg, mul_neg, ← sub_eq_add_neg]
  refine ⟨-α, FractionalIdeal.mem_coe.mp (Submodule.neg_mem _ (FractionalIdeal.mem_coe.mpr hα)), β, hβ, ?_, ?_⟩
  · by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    have hα0 : α = 0 := neg_eq_zero.mp h1
    have hq0Aux : q = mixedSpaceAux_2 (e 0) := by simp [hq, hα0, mixedSpaceAux_2]; rfl
    have hp0 : p = mixedSpaceAux_2 (e 0) := by simp [hp, hα0, h2, mixedSpaceAux_2]; rfl
    have hy1 : y₁ = 0 := e.injective (injectiveMixedSpace hp0)
    have hy2 : y₂ = 0 := e.injective (injectiveMixedSpace hq0Aux)
    apply hy
    have hyyAux : y = WithLp.toLp 2 (y₁, y₂) := rfl
    rw [hyyAux, hy1, hy2]
    rfl
  · refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp ?_
    rw [hsizeAux_3, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2 y]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, map_neg, norm_neg]
    have h1 := euclideanLeNorm y₁
    have h2 := euclideanLeNorm y₂
    rw [add_comm]
    gcongr
    exacts [h1, h2]
end Arithmetic.AllDegreesForm
end
end

section -- P.M34306
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
namespace SymmCompSelfSelfCompSymmTheory
/-- 证明 matZ R (s * t) = matZ R s * matZ R t。 -/ private theorem mul45 (R : Type) [CommRing R] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : matZ R (s * t) = matZ R s * matZ R t := Matrix.map_mul (f := Int.castRingHom R)
/-- 证明 matZ R (1 : Matrix ι ι ℤ) = 1。 -/ private theorem matEqOne10 (R : Type) [CommRing R] {ι : Type} [DecidableEq ι] :
    matZ R (1 : Matrix ι ι ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
/-- 证明 matZ R (selA ℤ f) = selA R f。 -/ private theorem sel2 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) : matZ R (selA ℤ f) = selA R f :=
  mulLin2 (Int.castRingHom R) f
/-- 求出 matZ R (Matrix.transpose (selA ℤ f)) 的等价表达式。 -/ private theorem matrixEq_642 (R : Type) [CommRing R] {ι κ : Type} (f : κ → ι) :
    matZ R (Matrix.transpose (selA ℤ f)) = Matrix.transpose (selA R f) := by
  show (Matrix.transpose (selA ℤ f)).map _ = _
  rw [Matrix.transpose_map]
  exact congrArg Matrix.transpose (sel2 R f)
/-- 改写后证明 selA R e.symm * selA R e = 1。 -/ private theorem selEqOne (R : Type) [CommRing R] {α β : Type} [Fintype α] [DecidableEq β] (e : α ≃ β) :
    selA R e.symm * selA R e = 1 := by
  rw [selE, e.self_comp_symm, one6]
/-- 改写后证明 selA R e * selA R e.symm = 1。 -/ private theorem selEqOne_3 (R : Type) [CommRing R] {α β : Type} [Fintype β] [DecidableEq α] (e : α ≃ β) :
    selA R e * selA R e.symm = 1 := by
  rw [selE, e.symm_comp_self, one6]
/-- 求出 A.red P (X.map (matZ ℚ t)) 的等价表达式。 -/ private theorem redEq_16 (A : AGG) (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (hst : s * t = 1) (htsAux : t * s = 1) (X : A.M.Sub ι) :
    A.red P (X.map (matZ ℚ t)) = (A.red P X).map (matZ _ t) := by
  refine le_antisymm ?_ (A.map_red_le_and_rel_le P t X).1
  have h := (A.map_red_le_and_rel_le P s (X.map (matZ ℚ t))).1
  rw [SMS.Sub.hIdL, ← mul45, hst, matEqOne10, SMS.Sub.matEqS] at h
  calc A.red P (X.map (matZ ℚ t))
      = ((A.red P (X.map (matZ ℚ t))).map (matZ _ s)).map (matZ _ t) := by
        rw [SMS.Sub.hIdL, ← mul45, htsAux, matEqOne10, SMS.Sub.matEqS]
    _ ≤ (A.red P X).map (matZ _ t) := SMS.Sub.monoE _ h
/-- 求出 A.red P (Z.comap (selA ℚ e)) 的等价表达式。 -/ private theorem redEq_20 (A : AGG) (P : Nat.Primes) {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β)
    (Z : A.M.Sub α) : A.red P (Z.comap (selA ℚ e)) = (A.red P Z).comap (selA _ e) := by
  classical
  rw [← SMS.Sub.comapSmE (selEqOne ℚ e) (selEqOne_3 ℚ e), ← SMS.Sub.comapSmE (selEqOne _ e) (selEqOne_3 _ e), ← sel2,
    redEq_16 A P (selEqOne_3 ℤ e) (selEqOne ℤ e), sel2]
/-- 求出 funcGtCardEq b (selA S f) 的等价表达式。 -/ private theorem selEq_3 {R S n ι κ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n]
    (b : Basis n R S) (f : κ → ι) : funcGtCardEq b (selA S f) = selA R (fun k : κ × n => (f k.1, k.2)) := by
  classical
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : c = a
    · subst h'; simp [funcGtCardEq, selA]
    · simp [funcGtCardEq, selA, h', Ne.symm h']
  · simp [funcGtCardEq, selA, h]
/-- 求出 arAct W (matrixFinrank ω π ι) x i 的等价表达式。 -/
private theorem arithmeticActionEqFinrankBound {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {W : Type*} [AddCommGroup W] [Module (AlgClosZMod π.1) W] {ι : Type} [Fintype ι]
    (x : ι × Fin (finrank ℚ 𝔽) → W) (i : ι) : arAct W (matrixFinrank ω π ι) x i = ∑ j, π.rkBd (ω j) • x (i, j) := by
  classical
  rw [arEqSum, Fintype.sum_prod_type]
  simp [matrixFinrank, ite_smul]
/-- 改写后证明左端表达式等于 π.rkBd y。 -/ private theorem reprEqFinrankBound {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) (y : 𝓞 𝔽) : ∑ a, ((ω.repr y a : ℤ) : AlgClosZMod π.1) * π.rkBd (ω a) = π.rkBd y := by
  conv_rhs => rw [← ω.sum_repr y]
  simp [map_sum, zsmul_eq_mul]
/-- 利用外延性证明左端表达式等于 t.map π.rkBd * matrixFinrank ω π ι。 -/
private theorem matrixFinrankEqFinrankBound {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) :
    matrixFinrank ω π κ * matZ (AlgClosZMod π.1) (funcGtCardEq ω t) = t.map π.rkBd * matrixFinrank ω π ι := by
  classical
  ext k ⟨i, j⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [matrixFinrank, funcGtCardEq, matZ, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
  simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_eq_single k (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [ite_true]
  rw [← map_mul, ← reprEqFinrankBound ω π]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _
/-- 求出 funcGtCardEq E.b (mvPolyFractionRing t) 的等价表达式。 -/ private theorem matrixOfApplyEq {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω) {ι κ : Type} [Fintype ι]
    [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) : funcGtCardEq E.b (mvPolyFractionRing t) = matZ ℚ (funcGtCardEq ω t) := by
  ext ⟨k, a⟩ ⟨i, j⟩
  simp only [funcGtCardEq, mvPolyFractionRing, matZ, Matrix.of_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul, E.b_eq]
  set y := t k i * ω j
  have hy : algebraMap (𝓞 𝔽) 𝔽 y = ∑ c, ((ω.repr y c : ℤ) : ℚ) • E.b c := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [map_sum, E.b_eq, Int.cast_smul_eq_zsmul]
  have hy' : (algebraMap (𝓞 𝔽) 𝔽 (t k i)) * (ω j : 𝔽) = algebraMap (𝓞 𝔽) 𝔽 y := by simp [y]
  rw [hy', hy]
  simp [map_sum, Finsupp.single_apply]
/-- 分情况证明矩阵的等式。 -/ private theorem arithmeticActionEq_130 {R : Type} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W] {ι J : Type}
    [Fintype ι] [Fintype J] [DecidableEq J] (j : J) (u : ι → W) (i : ι) (j' : J) :
    arAct W (Matrix.transpose (selA R fun i : ι => (i, j))) u (i, j') = if j' = j then u i else 0 := by
  classical
  rw [arEqSum]
  by_cases h : j' = j
  · subst h; simp [selA, Matrix.transpose_apply]
  · simp [selA, Matrix.transpose_apply, h]
/-- 分情况证明A.red的等式。 -/ private theorem redEqSubmSys (A : AGG) (P : Nat.Primes) {ι J : Type} [Fintype ι] [Fintype J] (U : A.M.Sub ι) :
    A.red P (SMS.Sub.pi fun _ : J => U) = SMS.Sub.pi fun _ : J => A.red P U := by
  classical
  apply le_antisymm
  · intro x hx
    refine SMS.Sub.smsIff.2 fun j => ?_
    have hU : (SMS.Sub.pi fun _ : J => U).map (selA ℚ fun i : ι => (i, j)) ≤ U := by
      rintro _ ⟨y, hy, rfl⟩
      rw [arAct7]
      exact SMS.Sub.smsIff.1 hy j
    have hle : (A.red P (SMS.Sub.pi fun _ : J => U)).map (selA _ fun i : ι => (i, j)) ≤ A.red P U := by
      rw [← sel2]
      refine le_trans (A.map_red_le_and_rel_le P _ _).1 ((A.red P).monotone ?_)
      rwa [sel2]
    have := hle ⟨x, hx, rfl⟩
    rwa [arAct7] at this
  · intro x hx
    have hx' : x = ∑ j, arAct (A.res P).M.W (Matrix.transpose (selA (AlgClosZMod P) fun i : ι => (i, j))) (fun i => x (i, j)) := by
      funext ⟨i, j'⟩
      simp [Finset.sum_apply, arithmeticActionEq_130]
    rw [hx']
    refine Submodule.sum_mem _ fun j _ => ?_
    have hU : U.map (Matrix.transpose (selA ℚ fun i : ι => (i, j))) ≤ SMS.Sub.pi fun _ : J => U := by
      rintro _ ⟨u, hu, rfl⟩
      refine SMS.Sub.smsIff.2 fun j' => ?_
      by_cases h : j' = j
      · subst h; simpa [arithmeticActionEq_130] using hu
      · convert U.1.zero_mem using 1
        funext i
        simp [arithmeticActionEq_130, h]
    have hle : (A.red P U).map (Matrix.transpose (selA _ fun i : ι => (i, j))) ≤ A.red P (SMS.Sub.pi fun _ : J => U) := by
      rw [← matrixEq_642]
      refine le_trans (A.map_red_le_and_rel_le P _ _).1 ((A.red P).monotone ?_)
      rwa [matrixEq_642]
    exact hle ⟨_, SMS.Sub.smsIff.1 hx j, rfl⟩
/-- 逐点验证维数的等式。 -/ private theorem submodSystemEqV {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽))
    (π : Pair 𝔽) {M : SMS.{0} (AlgClosZMod π.1)} (V : M.Sub Unit) : (SMS.Sub.pi fun _ : Fin (finrank ℚ 𝔽) => V).map (matrixFinrank ω π Unit) = V := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    have h : arAct M.W (matrixFinrank ω π Unit) x = ∑ j, π.rkBd (ω j) • fun i : Unit => x (i, j) := by
      funext i
      rw [arithmeticActionEqFinrankBound]
      simp [Finset.sum_apply]
    rw [h]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (SMS.Sub.smsIff.1 hx j)
  · intro v hvAux
    refine ⟨fun p => ((ω.repr 1 p.2 : ℤ) : AlgClosZMod π.1) • v p.1, SMS.Sub.smsIff.2 fun j => ?_, ?_⟩
    · exact Submodule.smul_mem V.1 ((ω.repr 1 j : ℤ) : AlgClosZMod π.1) hvAux
    · funext i
      rw [arithmeticActionEqFinrankBound]
      calc ∑ j, π.rkBd (ω j) • ((ω.repr 1 j : ℤ) : AlgClosZMod π.1) • v i
          = (∑ j, ((ω.repr 1 j : ℤ) : AlgClosZMod π.1) * π.rkBd (ω j)) • v i := by
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun j _ => by rw [smul_smul, mul_comm]
        _ = v i := by rw [reprEqFinrankBound, map_one, one_smul]
/-- 逐点验证左端表达式等于 (E.polyE π S).directSum (E.polyE π S')。 -/ private theorem poly3 {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω) (π : Pair 𝔽) {ι κ : Type}
    [Fintype ι] [Fintype κ] (S : E.B.M.Sub ι) (S' : E.B.M.Sub κ) : E.polyE π (S.directSum S' : E.B.M.Sub (ι ⊕ κ)) = (E.polyE π S).directSum (E.polyE π S') := by
  classical
  set e := (Equiv.sumProdDistrib ι κ (Fin (finrank ℚ 𝔽))).symm
  have hY : E.st.e (ι ⊕ κ) (S.directSum S') = ((E.st.e ι S).directSum (E.st.e κ S')).comap (selA ℚ e) := by
    rw [SMS.Sub.dirEqComap, map_inf, E.st.comap, E.st.comap, selEq_3, selEq_3]
    refine SMS.Sub.ext fun x => ?_
    simp only [SMS.Sub.subMatEq, Submodule.mem_inf, SMS.Sub.comapSmIff2, SMS.Sub.dirIffInl]
    rfl
  simp only [NumFieldBasisFinrankActData.polyE]
  rw [hY, redEq_20, A.red_directSum]
  refine SMS.Sub.ext fun y => ?_
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := SMS.Sub.dirIffInl.1 (SMS.Sub.comapSmIff2.1 hx)
    refine SMS.Sub.dirIffInl.2 ⟨⟨_, h1, ?_⟩, ⟨_, h2, ?_⟩⟩ <;> funext i <;> simp [arithmeticActionEqFinrankBound, e]
  · rintro ⟨⟨u, hu, hu'⟩, ⟨u', hvAux, hv'⟩⟩
    refine ⟨fun p => Sum.elim (fun i => u (i, p.2)) (fun k => u' (k, p.2)) p.1, ?_, ?_⟩
    · exact SMS.Sub.comapSmIff2.2 (SMS.Sub.dirIffInl.2 ⟨hu, hvAux⟩)
    · funext s
      rcases s with i | k
      · calc _ = arAct _ (matrixFinrank ω π ι) u i := by rw [arithmeticActionEqFinrankBound, arithmeticActionEqFinrankBound]; rfl
          _ = y (Sum.inl i) := congrFun hu' i
      · calc _ = arAct _ (matrixFinrank ω π κ) u' k := by rw [arithmeticActionEqFinrankBound, arithmeticActionEqFinrankBound]; rfl
          _ = y (Sum.inr k) := congrFun hv' k
end SymmCompSelfSelfCompSymmTheory
open SymmCompSelfSelfCompSymmTheory in
/-- 逐步推得条件 ArithAllDegreesFormCond_38。 -/ theorem polynomialEqAct : ArithAllDegreesFormCond_38 := by
  intro A 𝔽 _ _ ω E π
  refine ⟨fun g ι _ S => ?_, fun ι κ _ _ S S' => poly3 E π S S', fun ι κ _ _ t S => ?_, fun U => ?_⟩
  · simp only [NumFieldBasisFinrankActData.polyE]
    rw [E.act, A.red_act, ← ((A.res π.1).act.hom g).app_map]
  · simp only [NumFieldBasisFinrankActData.polyE]
    rw [E.st.map, Arithmetic.AllDegreesForm.matrixOfApplyEq E.b_eq]
    calc ((A.red π.1 (E.st.e ι S)).map (matrixFinrank ω π ι)).map (t.map π.rkBd)
        = ((A.red π.1 (E.st.e ι S)).map (matZ _ (funcGtCardEq ω t))).map (matrixFinrank ω π κ) := by
          rw [SMS.Sub.hIdL, SMS.Sub.hIdL, matrixFinrankEqFinrankBound]
      _ ≤ (A.red π.1 ((E.st.e ι S).map (matZ ℚ (funcGtCardEq ω t)))).map (matrixFinrank ω π κ) := SMS.Sub.monoE _ (A.map_red_le_and_rel_le π.1 _ _).1
  · simp only [NumFieldBasisFinrankActData.polyE]
    rw [E.zEqW, redEqSubmSys, submodSystemEqV]
end Arithmetic.AllDegreesForm
end
end

section -- P.M72445
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
universe u
section leftMulMatrixAux_3
variable {K G T : Type} [Field K] [CommRing G]
/-- 用反证法证明子模的等式。 -/ private theorem submodEqTop_18 (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) :
    Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a) = ⊤ := by
  classical
  by_contra hNeA
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hNeA)
  have lin : LinearIndependent K (fun τ : s => ((χ τ : G →* K) : G → K)) := (linearIndependent_monoidHom G K).comp (fun τ : s => (χ τ : G →* K)) fun τ τ' h =>
      Subtype.ext (hχ τ.2 τ'.2 (RingHom.ext fun a => DFunLike.congr_fun h a))
  have coef : ∀ τ : s, f (fun σ => if τ = σ then 1 else 0) = 0 := by
    refine Fintype.linearIndependent_iff.1 lin (fun τ => f (fun σ => if τ = σ then 1 else 0)) (funext fun a => ?_)
    have h0 : f (fun τ : s => χ τ a) = 0 := hle (Submodule.subset_span ⟨a, rfl⟩)
    rw [LinearMap.pi_apply_eq_sum_univ] at h0
    simpa [Finset.sum_apply, mul_comm] using h0
  exact hf (LinearMap.ext fun v => by rw [LinearMap.pi_apply_eq_sum_univ]; simp [coef])
/-- 以 Matrix.of fun p i => R p.2 p.1 i 定义此量。 -/ private def matrixAux_610 {κ μ : Type} (s : Finset T) (R : T → Matrix κ μ K) : Matrix (κ × s) μ K :=
  Matrix.of fun p i => R p.2 p.1 i
variable {μ κ : Type} [Fintype μ] [Fintype κ] {M : FMS.{u} K}
/-- 用归纳法证明Z.map的等式。 -/ private theorem matrixEqSubmodSystem_2 (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z : M.Sub μ} (hZImpl : ∀ a, Z.map (ρ a) ≤ Z) :
    Z.map (matrixAux_610 s R) = SMS.Sub.pi fun τ : s => Z.map (R τ) := by
  classical
  have row : ∀ (τ : s) (x : μ → M.W), arAct M.W (R τ) x = fun k => arAct M.W (matrixAux_610 s R) x (k, τ) := fun _ _ => rfl
  -- 分两个方向证明不等式，再由反对称性得到相等。
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact SMS.Sub.smsIff.2 fun τ => ⟨x, hx, row τ x⟩
  · intro x hx
    choose z hz hzx using fun τ : s => SMS.Sub.specIffTop.1 (SMS.Sub.smsIff.1 hx τ)
    have idem : ∀ σ : s, ∃ w ∈ Z.1, ∀ τ : s, arAct M.W (R τ) w = (if τ = σ then (1 : K) else 0) • arAct M.W (R τ) (z σ) := by
      intro σ
      have span : ∀ v ∈ Submodule.span K (Set.range fun a : G => fun τ : s => χ τ a), ∃ w ∈ Z.1, ∀ τ : s, arAct M.W (R τ) w = v τ • arAct M.W (R τ) (z σ) := by
        intro v hvAux
        induction hvAux using Submodule.span_induction with
        | mem v hvAux =>
          obtain ⟨a, rfl⟩ := hvAux
          exact ⟨arAct M.W (ρ a) (z σ), hZImpl a ⟨z σ, hz σ, rfl⟩, fun τ => by rw [← arActE, hR, actE]⟩
        | zero => exact ⟨0, Z.1.zero_mem, fun τ => by simp⟩
        | add v v' _ _ hvAux hv' =>
          obtain ⟨w, hw, e⟩ := hvAux
          obtain ⟨w', hw', e'⟩ := hv'
          exact ⟨w + w', Z.1.add_mem hw hw', fun τ => by rw [map_add, e, e', Pi.add_apply, add_smul]⟩
        | smul c v _ hvAux =>
          obtain ⟨w, hw, e⟩ := hvAux
          exact ⟨c • w, Z.1.smul_mem c hw, fun τ => by rw [map_smul, e, Pi.smul_apply, smul_eq_mul, mul_smul]⟩
      exact span _ (by rw [submodEqTop_18 s χ hχ]; trivial)
    choose w hw hwz using idem
    refine ⟨∑ σ, w σ, Z.1.sum_mem fun σ _ => hw σ, funext fun p => ?_⟩
    obtain ⟨k, τ⟩ := p
    have h := congrFun (row τ (∑ σ, w σ)) k
    rw [← h, map_sum, Finset.sum_apply]
    simp only [hwz, Pi.smul_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact congrFun (hzx τ) k
/-- 以 M.rel Z' Z 为上界。 -/ private theorem relBound_57 (s : Finset T) (χ : T → G →+* K) (hχ : Set.InjOn χ s) (R : T → Matrix κ μ K)
    (ρ : G → Matrix μ μ K) (hR : ∀ τ a, R τ * ρ a = χ τ a • R τ) {Z Z' : M.Sub μ} (hZImpl : ∀ a, Z.map (ρ a) ≤ Z)
    (hZ' : ∀ a, Z'.map (ρ a) ≤ Z') : ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) ≤ M.rel Z' Z :=
  calc ∑ τ ∈ s, M.rel (Z'.map (R τ)) (Z.map (R τ)) = ∑ τ : s, M.rel (Z'.map (R τ)) (Z.map (R τ)) := (Finset.sum_coe_sort s _).symm
    _ = M.rel (SMS.Sub.pi fun τ : s => Z'.map (R τ)) (SMS.Sub.pi fun τ : s => Z.map (R τ)) := (MSys.rel12 _ _ _).symm
    _ = M.rel (Z'.map (matrixAux_610 s R)) (Z.map (matrixAux_610 s R)) := by
        rw [matrixEqSubmodSystem_2 s χ hχ R ρ hR hZ', matrixEqSubmodSystem_2 s χ hχ R ρ hR hZImpl]
    _ ≤ M.rel Z' Z := MSys.relBd5 _ _ _ _
end leftMulMatrixAux_3
section Extension
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
/-- 分情况证明矩阵的等式。 -/ private theorem matrixEqLeftMulMatrix {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n]
    [DecidableEq n] [DecidableEq ι] (b : Basis n R S) (a : S) (k i : ι) (j j' : n) :
    funcGtCardEq b (a • (1 : Matrix ι ι S)) (k, j) (i, j') = if k = i then Algebra.leftMulMatrix b a j j' else 0 := by
  by_cases h : k = i
  · subst h
    simp [funcGtCardEq]
  · simp [funcGtCardEq, h]
/-- 证明 matZ L (s * t) = matZ L s * matZ L t。 -/ private theorem mulEq_580 (L : Type) [CommRing L] {ι κ μ : Type} [Fintype κ] (s : Matrix μ κ ℤ)
    (t : Matrix κ ι ℤ) : matZ L (s * t) = matZ L s * matZ L t := Matrix.map_mul (f := Int.castRingHom L)
/-- 求出 funcGtCardEq b (matZ 𝔽 t) 的等价表达式。 -/
private theorem restrictIntegerMatrix {n ι κ : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℤ) :
    funcGtCardEq b (matZ 𝔽 t) = matZ ℚ (matrixAux_109 n t) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [funcGtCardEq, matrixAux_109, matZ, Matrix.of_apply, Matrix.map_apply]
  rw [map_intCast (Algebra.leftMulMatrix b), ← Matrix.diagonal_intCast]
  by_cases h : j = j'
  · subst h
    simp
  · simp [h]
/-- 改写后证明 b.repr (y : 𝔽) j = (ω.repr y j : ℚ)。 -/ private theorem reprIntegralBasisCast {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽} (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽)
    (j : Fin (finrank ℚ 𝔽)) : b.repr (y : 𝔽) j = (ω.repr y j : ℚ) := by
  have e : (y : 𝔽) = ∑ i, ((ω.repr y i : ℤ) : ℚ) • b i := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]
/-- 分情况证明矩阵的等式。 -/ private theorem matrixEq_589 {ι : Type} [DecidableEq ι] {b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽}
    (hb : ∀ j, b j = ω j) (a : 𝓞 𝔽) : funcGtCardEq b ((a : 𝔽) • (1 : Matrix ι ι 𝔽)) = matZ ℚ (funcGtCardEq ω (a • (1 : Matrix ι ι (𝓞 𝔽)))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp only [matrixEqLeftMulMatrix, matZ, Matrix.map_apply]
  split_ifs
  · rw [Algebra.leftMulMatrix_eq_repr_mul, Algebra.leftMulMatrix_eq_repr_mul, hb, ← reprIntegralBasisCast hb]
    push_cast
    rfl
  · simp
/-- 利用外延性证明维数的等式。 -/ private theorem matrixEq_631 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (a : 𝓞 𝔽)
    (t : Matrix κ ι ℤ) : funcGtCardEq ω (a • (1 : Matrix κ κ (𝓞 𝔽))) * matrixAux_109 (Fin (finrank ℚ 𝔽)) t =
      matrixAux_109 (Fin (finrank ℚ 𝔽)) t * funcGtCardEq ω (a • (1 : Matrix ι ι (𝓞 𝔽))) := by
  ext ⟨k, j⟩ ⟨i, j'⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixEqLeftMulMatrix, matrixAux_109, mul_comm]
/-- 分情况证明左端表达式等于 π.rkBd a • matrixFinrank ω π κ。 -/ private theorem matrixFinrankEqFinrankBound (π : Pair 𝔽) {κ : Type} [Fintype κ] [DecidableEq κ] (a : 𝓞 𝔽) :
    matrixFinrank ω π κ * matZ (AlgClosZMod π.1) (funcGtCardEq ω (a • (1 : Matrix κ κ (𝓞 𝔽)))) = π.rkBd a • matrixFinrank ω π κ := by
  ext k ⟨i, j⟩
  have key : ∑ j', π.rkBd (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : AlgClosZMod π.1) = π.rkBd a * π.rkBd (ω j) := by
    have h1 : ∀ j', π.rkBd (ω j') * ((Algebra.leftMulMatrix ω a j' j : ℤ) : AlgClosZMod π.1) =
        π.rkBd ((Algebra.leftMulMatrix ω a j' j) • ω j') := fun j' => by rw [map_zsmul, zsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl fun j' _ => h1 j', ← map_sum, ← map_mul]
    congr 1
    simp only [Algebra.leftMulMatrix_eq_repr_mul]
    exact ω.sum_repr (a * ω j)
  by_cases h : k = i
  · subst h
    simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixFinrank, matrixEqLeftMulMatrix, matZ, key]
  · simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixFinrank, matrixEqLeftMulMatrix, matZ, h]
/-- 利用外延性证明维数的等式。 -/ private theorem matrixFinrankEq_4 (π : Pair 𝔽) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) :
    matZ (AlgClosZMod π.1) t * matrixFinrank ω π ι = matrixFinrank ω π κ * matZ (AlgClosZMod π.1) (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) := by
  classical
  ext k ⟨i, j⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, matrixFinrank, matrixAux_109, matZ, mul_comm]
end Extension
section Stable
variable {A : AGG} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : NumFieldBasisFinrankActData A.toGsGeo 𝔽 ω)
/-- 以 E.st.e μ U 为上界。 -/ private theorem matrixBound_159 {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ) (a : 𝓞 𝔽) :
    (E.st.e μ U).map (matZ ℚ (funcGtCardEq ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤ E.st.e μ U := by
  rw [← matrixEq_589 E.b_eq, ← E.st.map]
  refine OrderHomClass.mono (E.st.e μ) ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [actE, arEqEval]
  exact U.1.smul_mem _ hx
/-- 以 A.red P (E.st.e μ U) 为上界。 -/ private theorem redBound_7 (P : Nat.Primes) {μ : Type} [Fintype μ] [DecidableEq μ] (U : E.B.M.Sub μ) (a : 𝓞 𝔽) :
    (A.red P (E.st.e μ U)).map (matZ (AlgClosZMod P) (funcGtCardEq ω (a • (1 : Matrix μ μ (𝓞 𝔽))))) ≤ A.red P (E.st.e μ U) :=
  (A.map_red_le_and_rel_le P _ _).1.trans ((A.red P).monotone (matrixBound_159 E U a))
end Stable
/-- 改写后证明条件 ArithAllDegreesFormCond_49。 -/ theorem primeMatrix : ArithAllDegreesFormCond_49 := by
  intro prime A 𝔽 _ _ ω E P s ι κ _ _ t S
  classical
  have hY : E.st.e κ (S.map (matZ 𝔽 t)) = (E.st.e ι S).map (matZ ℚ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t)) := by
    rw [E.st.map, restrictIntegerMatrix]
  refine le_trans ?_ (A.map_red_le_and_rel_le P (matrixAux_109 (Fin (finrank ℚ 𝔽)) t) (E.st.e ι S)).2
  have e1 : ∀ τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P, E.polyE ⟨P, τ⟩ (S.map (matZ 𝔽 t)) =
      (A.red P ((E.st.e ι S).map (matZ ℚ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t)))).map (matrixFinrank ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [NumFieldBasisFinrankActData.polyE, hY]
  have e2 : ∀ τ : 𝓞 𝔽 →+* WittVectorSubfieldCarrier P, (E.polyE ⟨P, τ⟩ S).map (matZ _ t) =
      ((A.red P (E.st.e ι S)).map (matZ (AlgClosZMod P) (matrixAux_109 (Fin (finrank ℚ 𝔽)) t))).map (matrixFinrank ω ⟨P, τ⟩ κ) :=
    fun τ => by rw [NumFieldBasisFinrankActData.polyE, SMS.Sub.hIdL, SMS.Sub.hIdL, matrixFinrankEq_4]
  simp only [e1, e2]
  have hZ' : ∀ a : 𝓞 𝔽, (A.red P ((E.st.e ι S).map (matZ ℚ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t)))).map
      (matZ (AlgClosZMod P) (funcGtCardEq ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        A.red P ((E.st.e ι S).map (matZ ℚ (matrixAux_109 (Fin (finrank ℚ 𝔽)) t))) := fun a => by
    rw [← hY]
    exact redBound_7 E P _ a
  have hZImpl : ∀ a : 𝓞 𝔽, ((A.red P (E.st.e ι S)).map (matZ (AlgClosZMod P) (matrixAux_109 (Fin (finrank ℚ 𝔽)) t))).map
      (matZ (AlgClosZMod P) (funcGtCardEq ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) ≤
        (A.red P (E.st.e ι S)).map (matZ (AlgClosZMod P) (matrixAux_109 (Fin (finrank ℚ 𝔽)) t)) := fun a => by
    rw [SMS.Sub.hIdL, ← mulEq_580, matrixEq_631, mulEq_580, ← SMS.Sub.hIdL]
    exact SMS.Sub.monoE _ (redBound_7 E P S a)
  refine relBound_57 s (fun τ => Pair.rkBd ⟨P, τ⟩) ?_ (fun τ => matrixFinrank ω ⟨P, τ⟩ κ)
    (fun a => matZ (AlgClosZMod P) (funcGtCardEq ω (a • (1 : Matrix κ κ (𝓞 𝔽))))) (fun τ a => matrixFinrankEqFinrankBound ⟨P, τ⟩ a)
    hZImpl hZ'
  intro τ _ τ' _ h
  exact (prime 𝔽 P).2 τ τ' fun a => DFunLike.congr_fun h a
end Arithmetic.AllDegreesForm
end
end

section -- P.M91827
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField NumberField.mixedEmbedding Module
open scoped Classical nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
/-- 用和定义 mixedSpaceAux_4。 -/ private def mixedSpaceAux_4 (x : mixedSpace F) (ε : ℝ) : mixedSpace F × mixedSpace F →ₗ[ℝ] withLpEuclidean F where
  toFun q := WithLp.toLp 2 ((euclidean.toMixed F).symm (ε • q.1), (euclidean.toMixed F).symm (ε⁻¹ • (q.2 + x * q.1)))
  map_add' q r := by
    rw [← WithLp.toLp_add]
    congr 1
    ext1
    · simp [smul_add]
    · simp only [Prod.fst_add, Prod.snd_add, mul_add, smul_add, map_add]
      abel
  map_smul' c q := by
    rw [← WithLp.toLp_smul]
    congr 1
    ext1
    · simp [smul_comm c ε]
    · simp [smul_add, smul_comm c ε⁻¹]
/-- 利用外延性证明 (mixedSpaceAux_4 x ε) 的单射性。 -/ private theorem injectiveMixedSpace_2 (x : mixedSpace F) {ε : ℝ} (hε : ε ≠ 0) :
    Function.Injective (mixedSpaceAux_4 x ε) := by
  intro q r h
  have h' := congrArg WithLp.ofLp h
  simp only [mixedSpaceAux_4, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h'
  obtain ⟨h1, h2⟩ := h'
  have h1Impl : q.1 = r.1 := smul_right_injective _ hε h1
  have h2' : q.2 + x * q.1 = r.2 + x * r.1 := smul_right_injective _ (inv_ne_zero hε) h2
  rw [h1Impl] at h2'
  exact Prod.ext h1Impl (add_right_cancel h2')
/-- 改写后证明子模的等价条件。 -/ private theorem submodIff_53 {N M : Type*} [AddCommGroup N] [AddCommGroup M] {ι : Type*}
    (v : Basis ι ℤ N) (Ψ : N →+ M) (z : M) : z ∈ Submodule.span ℤ (Set.range fun i => Ψ (v i)) ↔ ∃ p, Ψ p = z := by
  have h : (Set.range fun i => Ψ (v i)) = Ψ.toIntLinearMap '' Set.range v := by
    rw [← Set.range_comp]
    rfl
  rw [h, ← Submodule.map_span, v.span_eq, Submodule.map_top, LinearMap.mem_range]
  rfl
/-- 用结构映射定义 addMonoidHomProdMap。 -/ private def addMonoidHomProdMap : 𝓞 F × 𝓞 F →+ F × F :=
  AddMonoidHom.prodMap (algebraMap (𝓞 F) F).toAddMonoidHom (algebraMap (𝓞 F) F).toAddMonoidHom
/-- 改写后证明LinearIndependent的等式。 -/ theorem linearIndependentEqBot (x : mixedSpace F) {ε : ℝ} (hε : ε ≠ 0) {ι : Type} (v : Basis ι ℤ (𝓞 F × 𝓞 F)) :
    LinearIndependent ℝ fun i => mvPDvdEval F x ε (((v i).1 : F), ((v i).2 : F)) := by
  have : Finite ι := Module.Finite.finite_basis v
  have : Fintype ι := Fintype.ofFinite ι
  let Φ : 𝓞 F × 𝓞 F →+ mixedSpace F × mixedSpace F :=
    AddMonoidHom.prodMap (mixedEmbedding F).toAddMonoidHom (mixedEmbedding F).toAddMonoidHom |>.comp addMonoidHomProdMap
  have hw : LinearIndependent ℝ fun i => Φ (v i) := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank ?_ ?_
    · have hZImpl : ∀ p, Φ p ∈ Submodule.span ℝ (Set.range fun i => Φ (v i)) := fun p =>
        Submodule.span_le_restrictScalars ℤ ℝ _ ((submodIff_53 v Φ _).mpr ⟨p, rfl⟩)
      let B := (latticeBasis F).prod (latticeBasis F)
      rw [← B.span_eq, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rcases j with j | j
      · have hj : B (Sum.inl j) = Φ (RingOfIntegers.basis F j, 0) := by
          simp [B, Φ, addMonoidHomProdMap, integralBasis_apply]
        rw [hj]
        exact hZImpl _
      · have hj : B (Sum.inr j) = Φ (0, RingOfIntegers.basis F j) := by
          simp [B, Φ, addMonoidHomProdMap, integralBasis_apply]
        rw [hj]
        exact hZImpl _
    · rw [← Module.finrank_eq_card_basis v, Module.finrank_prod, Module.finrank_prod, RingOfIntegers.rank, mixedEmbedding.finrank]
  exact hw.map' (mixedSpaceAux_4 x ε) (LinearMap.ker_eq_bot.mpr (injectiveMixedSpace_2 x hε))
/-- 证明子模的等价条件。 -/ theorem submodIff_33 (x : mixedSpace F) (ε : ℝ) {ι : Type} (v : Basis ι ℤ (𝓞 F × 𝓞 F)) (z : withLpEuclidean F) :
    z ∈ Submodule.span ℤ (Set.range fun i => mvPDvdEval F x ε (((v i).1 : F), ((v i).2 : F))) ↔ ∃ p : 𝓞 F × 𝓞 F, mvPDvdEval F x ε ((p.1 : F), (p.2 : F)) = z :=
  submodIff_53 v ((mvPDvdEval F x ε).comp addMonoidHomProdMap) z
end Arithmetic.AllDegreesForm
end
end

section -- P.M66891
namespace Arithmetic.AllDegreesForm
open NumberField
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
/-- 改写后证明 (I ^ classNumber 𝔽).IsPrincipal。 -/ private theorem classNumberIsPrincipal {I : Ideal (𝓞 𝔽)} (hI : I ≠ ⊥) :
    (I ^ classNumber 𝔽).IsPrincipal := by
  have hI' : I ∈ nonZeroDivisors (Ideal (𝓞 𝔽)) := mem_nonZeroDivisors_of_ne_zero hI
  have hpowA : (⟨I ^ classNumber 𝔽, pow_mem hI' _⟩ : nonZeroDivisors (Ideal (𝓞 𝔽))) = ⟨I, hI'⟩ ^ classNumber 𝔽 := rfl
  rw [← ClassGroup.mk0_eq_one_iff (pow_mem hI' _), hpowA, map_pow]
  exact pow_card_eq_one
/-- 构造满足乘方条件的 h、M。 -/ theorem powEq_101 (ℓ : ℕ) (hℓ : ℓ.Prime) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    ∃ (h M : ℕ) (α β : 𝓞 𝔽) (m : ℤ), 0 < h ∧ a ^ h = α * β ∧ α ∣ (ℓ : 𝓞 𝔽) ^ M ∧ m ≠ 0 ∧ ¬ (ℓ : ℤ) ∣ m ∧ β ∣ (m : 𝓞 𝔽) := by
  have hn : Ideal.absNorm (Ideal.span {a}) ≠ 0 := by
    rwa [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
  obtain ⟨k, m, hm, injRingHom⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn ℓ hℓ.one_lt.ne'
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hn (by rw [injRingHom, mul_zero])
  have hcop : IsCoprime ((ℓ ^ k : ℕ) : ℤ) (m : ℤ) := Nat.isCoprime_iff_coprime.mpr (((hℓ.coprime_iff_not_dvd).mpr hm).pow_left k)
  obtain ⟨u, v, huv⟩ := hcop
  have huv' : (u : 𝓞 𝔽) * (ℓ : 𝓞 𝔽) ^ k + (v : 𝓞 𝔽) * (m : 𝓞 𝔽) = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 𝔽) huv
    push_cast at this
    exact this
  have hmem : ((ℓ : 𝓞 𝔽) ^ k * (m : 𝓞 𝔽)) ∈ Ideal.span {a} := by
    have := Ideal.absNorm_mem (Ideal.span {a})
    rw [injRingHom] at this
    push_cast at this
    exact this
  set A : Ideal (𝓞 𝔽) := Ideal.span {a} ⊔ Ideal.span {(ℓ : 𝓞 𝔽) ^ k} with hA
  set B : Ideal (𝓞 𝔽) := Ideal.span {a} ⊔ Ideal.span {(m : 𝓞 𝔽)} with hB
  have hAB : A * B = Ideal.span {a} := by
    apply le_antisymm
    · rw [hA, hB, Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
      refine sup_le (sup_le Ideal.mul_le_left Ideal.mul_le_left) (sup_le Ideal.mul_le_right ?_)
      rw [Ideal.span_singleton_mul_span_singleton, Ideal.span_singleton_le_iff_mem]
      exact hmem
    · rw [Ideal.span_singleton_le_iff_mem]
      have h1 : (ℓ : 𝓞 𝔽) ^ k * a ∈ A * B := Ideal.mul_mem_mul (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
          (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
      have h2 : a * (m : 𝓞 𝔽) ∈ A * B := Ideal.mul_mem_mul (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _))
          (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
      have h3 : a = (u : 𝓞 𝔽) * ((ℓ : 𝓞 𝔽) ^ k * a) + (v : 𝓞 𝔽) * (a * (m : 𝓞 𝔽)) := by
        linear_combination (-a) * huv'
      rw [h3]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ h1) (Ideal.mul_mem_left _ _ h2)
  have hADistinct_2 : A ≠ ⊥ := by
    intro h0
    have : a ∈ A := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    rw [h0, Ideal.mem_bot] at this
    exact ha this
  have hBDistinct : B ≠ ⊥ := by
    intro h0
    have : a ∈ B := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    rw [h0, Ideal.mem_bot] at this
    exact ha this
  set h := classNumber 𝔽
  have := classNumberIsPrincipal hADistinct_2
  have := classNumberIsPrincipal hBDistinct
  set α := Submodule.IsPrincipal.generator (A ^ h)
  set β' := Submodule.IsPrincipal.generator (B ^ h)
  have hα : Ideal.span {α} = A ^ h := Submodule.IsPrincipal.span_singleton_generator _
  have hβ' : Ideal.span {β'} = B ^ h := Submodule.IsPrincipal.span_singleton_generator _
  have hspanA : Ideal.span {α * β'} = Ideal.span {a ^ h} := by
    rw [← Ideal.span_singleton_mul_span_singleton, hα, hβ', ← mul_pow, hAB, Ideal.span_singleton_pow]
  obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.mp hspanA
  refine ⟨h, k * h, α, β' * w, ((m ^ h : ℕ) : ℤ), classNumber_pos 𝔽, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hw, mul_assoc]
  · rw [← Ideal.mem_span_singleton, hα, pow_mul]
    exact Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) h
  · exact_mod_cast pow_ne_zero h hm0
  · rw [Int.natCast_dvd_natCast]
    exact fun hd => hm (hℓ.dvd_of_dvd_pow hd)
  · rw [Units.mul_right_dvd, ← Ideal.mem_span_singleton, hβ']
    push_cast
    exact Ideal.pow_mem_pow (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)) h
end Arithmetic.AllDegreesForm
end

section -- P.M21142
open scoped NNReal ENNReal BigOperators Kronecker
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module modularCard
section Stable
variable {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n] [DecidableEq n] {b : Basis n ℚ 𝔽} {M : FMS.{0} ℚ} {N : FMS.{0} 𝔽}
/-- 分情况证明矩阵的等式。 -/ private theorem restrictedScalarIdKronecker {ι : Type} [DecidableEq ι] (a : 𝔽) :
    funcGtCardEq b (a • (1 : Matrix ι ι 𝔽)) = (1 : Matrix ι ι ℚ) ⊗ₖ Algebra.leftMulMatrix b a := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : k = i
  · subst h
    simp [funcGtCardEq]
  · simp [funcGtCardEq, h]
/-- 分情况证明funcGtCardEq的等式。 -/ private theorem selEq_3 {ι κ : Type} (f : κ → ι) :
    funcGtCardEq b (selA 𝔽 f) = selA ℚ fun p : κ × n => (f p.1, p.2) := by
  ext ⟨k, l⟩ ⟨i, l'⟩
  by_cases h : i = f k
  · subst h
    by_cases h' : l' = l
    · subst h'
      simp [funcGtCardEq, selA]
    · simp [funcGtCardEq, selA, h', Matrix.one_apply_ne (Ne.symm h')]
  · simp [funcGtCardEq, selA, h]
/-- 改写后证明矩阵的比较关系。 -/ private theorem submodSystemBound_9 {ι : Type} [Fintype ι] [DecidableEq ι] (U : M.Sub ι) (a : 𝔽) :
    (SMS.Sub.pi fun _ : n => U).map (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽))) ≤ SMS.Sub.pi fun _ : n => U := by
  rw [restrictedScalarIdKronecker]
  exact BasisProd.subBd23 _ U
omit [Algebra ℚ 𝔽] in
/-- 改写后证明 S.map (a • (1 : Matrix ι ι 𝔽)) ≤ S。 -/ private theorem matrixLeS_2 {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    S.map (a • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [actE, arEqEval]
  exact S.1.smul_mem a hx
omit [DecidableEq n] in
/-- 证明 (Fintype.card n : ℝ) 非零。 -/ private theorem cardNeZero_8 [Nonempty n] : (Fintype.card n : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 Fintype.card_ne_zero
namespace BasisBddLatticeHomSubActData
variable (st : BasisBddLatticeHomSubActData b M N) [Nonempty n]
omit [Nonempty n] in
/-- 以 st.e ι S 为上界。 -/ private theorem matrixBound_17 {ι : Type} [Fintype ι] [DecidableEq ι] (S : N.Sub ι) (a : 𝔽) :
    (st.e ι S).map (funcGtCardEq b (a • (1 : Matrix ι ι 𝔽))) ≤ st.e ι S := by
  rw [← st.map]
  exact OrderHomClass.mono _ (matrixLeS_2 S a)
include st in
/-- 改写后证明 st.e ι S ≤ st.e ι T ↔ S ≤ T。 -/ private theorem iffOrderHomClassMono {ι : Type} [Fintype ι] {S T : N.Sub ι} : st.e ι S ≤ st.e ι T ↔ S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono _ h⟩
  have l : FMS.rank (S ⊓ T) = FMS.rank S := by
    have e := congrArg FMS.rank (show st.e ι (S ⊓ T) = st.e ι S by rw [map_inf, inf_eq_left.2 h])
    rw [st.logAbs, st.logAbs] at e
    exact mul_left_cancel₀ (cardNeZero_8 (n := n)) e
  rcases (inf_le_left : S ⊓ T ≤ S).lt_or_eq with lt | eq
  · exact absurd l (FMS.strictrank lt).ne
  · exact inf_eq_left.1 eq
/-- 由双向不等式得到 (st.e ι) 的单射性。 -/ private theorem injectiveAux_7 {ι : Type} [Fintype ι] : Function.Injective (st.e ι) := fun _ _ h =>
  le_antisymm (st.iffOrderHomClassMono.1 h.le) (st.iffOrderHomClassMono.1 h.ge)
open Classical in
/-- 根据条件分段定义 lift。 -/ private def lift {ι : Type} [Fintype ι] (S : M.Sub (ι × n)) : N.Sub ι :=
  if h : ∃ T, st.e ι T = S then h.choose else ⊥
omit [Nonempty n] in
/-- 化简后得到 st.e ι (st.lift S) = S。 -/ private theorem subtypeEqP {ι : Type} [Fintype ι] {S : M.Sub (ι × n)} (h : ∃ T, st.e ι T = S) :
    st.e ι (st.lift S) = S := by
  simp only [lift, h, ↓reduceDIte]
  exact h.choose_spec
omit [Nonempty n] in
/-- 选取 T 使 st.e ι T = SMS.Sub.pi fun _ : n => U。 -/
private theorem subEqSubmSys2 {ι : Type} [Fintype ι] (U : M.Sub ι) : ∃ T, st.e ι T = SMS.Sub.pi fun _ : n => U := by
  classical exact st.gEqInl _ (submodSystemBound_9 U)
omit [Nonempty n] in
/-- 选取 T 使 st.e ι T = φ.app _ (st.e ι S)。 -/ private theorem toRingEqMap (φ : M.toSMS.Hom M.toSMS) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    ∃ T, st.e ι T = φ.app _ (st.e ι S) := by
  classical
  refine st.gEqInl _ fun a => ?_
  rw [← φ.app_map]
  exact φ.mono (st.matrixBound_17 S a)
/-- 给出 castEqLast 的逐点定义。 -/ private def castEqLast (ι : Type) [Fintype ι] : M.Sub ι →o N.Sub ι where
  toFun U := st.lift (SMS.Sub.pi fun _ : n => U)
  monotone' U V h := st.iffOrderHomClassMono.1 (by
    rw [st.subtypeEqP (st.subEqSubmSys2 U), st.subtypeEqP (st.subEqSubmSys2 V)]
    exact SMS.Sub.subBd5 fun _ => h)
/-- 证明st.e的等式。 -/ private theorem submodSystemEq_32 {ι : Type} [Fintype ι] (U : M.Sub ι) :
    st.e ι (st.castEqLast ι U) = SMS.Sub.pi fun _ : n => U := st.subtypeEqP (st.subEqSubmSys2 U)
/-- 以 st.lift (φ.app _ (st.e ι S)) 定义此量。 -/ private def subAux_141 (φ : M.toSMS.Hom M.toSMS) (ι : Type) [Fintype ι] (S : N.Sub ι) : N.Sub ι :=
  st.lift (φ.app _ (st.e ι S))
omit [Nonempty n] in
/-- 求出 st.e ι (st.subAux_141 φ ι S) 的等价表达式。 -/ private theorem appEq_49 (φ : M.toSMS.Hom M.toSMS) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι (st.subAux_141 φ ι S) = φ.app _ (st.e ι S) := st.subtypeEqP (st.toRingEqMap φ S)
/-- 给出 inj2 的逐点定义。 -/ private def inj2 (φ : M.toSMS.Hom M.toSMS) : N.toSMS.Hom N.toSMS where
  app ι _ :=
    { toFun := st.subAux_141 φ ι
      map_sup' := fun S T => st.injectiveAux_7 (by simp only [map_sup, appEq_49])
      map_inf' := fun S T => st.injectiveAux_7 (by simp only [map_inf, appEq_49])
      map_top' := st.injectiveAux_7 (by simp only [map_top, appEq_49])
      map_bot' := st.injectiveAux_7 (by simp only [map_bot, appEq_49]) }
  app_map t S := st.injectiveAux_7 (by
    show st.e _ (st.subAux_141 φ _ (S.map t)) = st.e _ ((st.subAux_141 φ _ S).map t)
    simp only [st.map, appEq_49, φ.app_map])
  app_comap t S := st.injectiveAux_7 (by
    show st.e _ (st.subAux_141 φ _ (S.comap t)) = st.e _ ((st.subAux_141 φ _ S).comap t)
    simp only [st.comap, appEq_49, φ.app_comap])
/-- 求出 st.e ι ((st.inj2 φ).app ι S) 的等价表达式。 -/ private theorem injectiveEqEqApp (φ : M.toSMS.Hom M.toSMS) {ι : Type} [Fintype ι] (S : N.Sub ι) :
    st.e ι ((st.inj2 φ).app ι S) = φ.app _ (st.e ι S) := st.appEq_49 φ S
/-- 用hom定义 mulQuotient。 -/ private def mulQuotient {G : Type} [Group G] (a : SMS.Action G M.toSMS)
    (hlg : ∀ g ι [Fintype ι] (S : M.Sub ι), FMS.rank ((a.hom g).app ι S) = FMS.rank S) : FMS.AppD G N where
  hom g := st.inj2 (a.hom g)
  one ι _ S := st.injectiveAux_7 (by rw [injectiveEqEqApp, a.one])
  mul g h ι _ S := st.injectiveAux_7 (by simp only [injectiveEqEqApp, a.mul])
  logAbs g ι _ S := mul_left_cancel₀ (cardNeZero_8 (n := n)) (by rw [← st.logAbs, ← st.logAbs, injectiveEqEqApp, hlg])
/-- 改写后证明 FMS.rank (st.castEqLast ι U) = FMS.rank U。 -/
private theorem mulLeftCancelSumConstEq {ι : Type} [Fintype ι] (U : M.Sub ι) : FMS.rank (st.castEqLast ι U) = FMS.rank U := by
  refine mul_left_cancel₀ (cardNeZero_8 (n := n)) ?_
  rw [← st.logAbs, submodSystemEq_32, FMS.smsEqSum]
  simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
/-- 改写后证明 st.castEqLast ι ⊤ = ⊤。 -/ private theorem topEq_39 {ι : Type} [Fintype ι] : st.castEqLast ι ⊤ = ⊤ :=
  st.injectiveAux_7 (by rw [submodSystemEq_32, SMS.Sub.subEqTop7, map_top])
/-- 求出 st.castEqLast ι (U ⊓ V) 的等价表达式。 -/ private theorem injectiveMapInfEq {ι : Type} [Fintype ι] (U V : M.Sub ι) :
    st.castEqLast ι (U ⊓ V) = st.castEqLast ι U ⊓ st.castEqLast ι V :=
  st.injectiveAux_7 (by rw [map_inf (st.e ι), submodSystemEq_32, submodSystemEq_32, submodSystemEq_32]; exact SMS.Sub.subE8 (fun _ => U) fun _ => V)
/-- 利用外延性证明st.e的等式。 -/ private theorem submodSystemEq_43 {κ : Type} [Fintype κ] (U : κ → M.Sub Unit) :
    st.e (Unit × κ) (SMS.Sub.pi fun i => st.castEqLast Unit (U i)) = SMS.Sub.pi fun _ : n => SMS.Sub.pi U := by
  rw [SMS.Sub.subEqUniv, map_finset_inf]
  simp only [Function.comp_def, st.comap, st.submodSystemEq_32, selEq_3]
  refine SMS.Sub.ext fun x => ?_
  simp only [SMS.Sub.infE, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, SMS.Sub.comapSmIff2, SMS.Sub.smsIff, Function.comp_apply]
  exact forall_comm
/-- 改写后证明秩的等式。 -/ private theorem cardEqSubmodSystem_2 {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ 𝔽) (U : κ → M.Sub Unit) :
    (Fintype.card n : ℝ) * FMS.rank (⨆ i, SMS.Sub.colImage (fun r => v r i) (st.castEqLast Unit (U i))) =
      FMS.rank (⨆ p : κ × n, SMS.Sub.colImage (fun r => funcGtCardEq b v r p) (U p.1)) := by
  rw [FMS.sms2, ← st.logAbs, st.map, st.submodSystemEq_43]
  exact congrArg FMS.rank (BasisProd.sub38 b v U)
/-- 改写后证明关于A.SubTopPair的断言。 -/ private theorem act4 (A : GsGeo ℚ) (st : BasisBddLatticeHomSubActData b A.M N) :
    A.SubTopPair N (st.castEqLast Unit) (st.mulQuotient A.act A.rank_act) where
  logAbs := st.mulLeftCancelSumConstEq
  top := st.topEq_39
  act g S := st.injectiveAux_7 (by
    show st.e _ ((st.inj2 (A.act.hom g)).app Unit (st.castEqLast Unit S)) = _
    rw [injectiveEqEqApp, submodSystemEq_32, submodSystemEq_32, SMS.Hom.appEqSub])
  pair _ _ _ _ a a' := by
    rw [← injectiveMapInfEq, FMS.subCardEq, FMS.subCardEq, mulLeftCancelSumConstEq]
  power := fun {_} c {_ _} _ _ v x a hx => mul_left_cancel₀ (cardNeZero_8 (n := n)) (by
    rw [st.cardEqSubmodSystem_2, st.cardEqSubmodSystem_2]
    exact A.power c (funcGtCardEq b v) (fun p => x p.1) (fun p => a p.1) fun p j => hx p.1 j)
end BasisBddLatticeHomSubActData
end Stable
/-- 利用外延性证明条件 BasisCondNumFieldCond。 -/ theorem basisFinrank_3 : BasisCondNumFieldCond := by
  intro midNumbers A 𝔽 _ _ ω
  let b : Basis (Fin (finrank ℚ 𝔽)) ℚ 𝔽 := Basis.localizationLocalization ℚ (nonZeroDivisors ℤ) 𝔽 ω
  have : Nonempty (Fin (finrank ℚ 𝔽)) := b.index_nonempty
  obtain ⟨N, ⟨st⟩⟩ := midNumbers 𝔽 _ b A.M
  exact ⟨{ b := b
           b_eq := fun j => Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) 𝔽 ω j
           B := (BasisBddLatticeHomSubActData.act4 A st).cardE
           st := st
           act := fun g _ _ S => st.injectiveEqEqApp (A.act.hom g) S
           ext := st.castEqLast
           zEqW := fun _ _ U => st.submodSystemEq_32 U
           step := fun _ _ => rfl }⟩
end Arithmetic.AllDegreesForm
end
end

section -- P.M01419
open scoped ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF NumberField Module
variable {A : AGG} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} {B : NumFieldPrimesPlaceDegData A F}
namespace NumFieldPrimesPlaceDegData
/-- 改写后证明 B.op ℓ t S ≤ B.op ℓ t S'。 -/
private theorem opSupSupEqRightLe (B : NumFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) {S S' : (B.pl ℓ).T.toSMS.Sub ι} (h : S ≤ S') : B.op ℓ t S ≤ B.op ℓ t S' := by
  have := B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left
/-- 改写后证明 B.op ℓ (0 : Matrix κ ι (𝓞 F)) S = ⊥。 -/
private theorem matrixEqBot_4 (B : NumFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : (B.pl ℓ).T.toSMS.Sub ι) : B.op ℓ (0 : Matrix κ ι (𝓞 F)) S = ⊥ := by
  have h := B.matrixAux_101 ℓ (0 : Matrix κ ι ℤ) S
  rw [SMS.Sub.matEqBot] at h
  simpa [matZ] using h
/-- 用归纳法证明和式的比较关系。 -/ private theorem sumLeSup (B : NumFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ α : Type} [Fintype ι] [Fintype κ]
    (s : Finset α) (f : α → Matrix κ ι (𝓞 F)) (S : (B.pl ℓ).T.toSMS.Sub ι) : B.op ℓ (∑ x ∈ s, f x) S ≤ s.sup fun x => B.op ℓ (f x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [matrixEqBot_4]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (B.op_add ℓ _ _ S).trans (sup_le_sup_left ih _)
omit [NumberField F] in
/-- 求出 Matrix.single k i a 的等价表达式。 -/ private theorem matrixEqTranspose {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (k : κ) (i : ι) (a : 𝓞 F) : Matrix.single k i a = matZ (𝓞 F) (mat76 ℤ fun _ : Unit => k).transpose *
      ((Matrix.of fun _ _ : Unit => a) * matZ (𝓞 F) (mat76 ℤ fun _ : Unit => i)) := by
  ext k' i'
  by_cases hk : k' = k <;> by_cases hi : i' = i <;>
    simp [Matrix.mul_apply, mat76, matZ, hk, hi, @eq_comm _ k k', @eq_comm _ i i']
/-- 逐步推得 B.op ℓ t (n.pt.1.pow ι) ≤ n.pt.1.pow κ。 -/
theorem matrixMatrixEqSumSingleLe (B : NumFieldPrimesPlaceDegData A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F))
    (n : B.X ℓ) (hn : B.IsStable ℓ n) : B.op ℓ t (n.pt.1.pow ι) ≤ n.pt.1.pow κ := by
  classical
  rw [Matrix.matrix_eq_sum_single t]
  refine (sumLeSup B ℓ _ _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (sumLeSup B ℓ _ _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [matrixEqTranspose, B.op_mul, B.op_mul, B.matrixAux_101, B.matrixAux_101]
  have mulLeAdd : (n.pt.1.pow ι).map (mat76 ℤ fun _ : Unit => i) ≤ n.pt.1 := by
    simpa [SMS.Sub.nId] using SMS.Sub.arMemLe (mat76 ℤ fun _ : Unit => i) n.pt.1
  have hscAux := (opSupSupEqRightLe B ℓ _ mulLeAdd).trans (hn (t k i))
  refine (SMS.Sub.monoE _ hscAux).trans ?_
  simpa [SMS.Sub.nId] using SMS.Sub.arMemLe (mat76 ℤ fun _ : Unit => k).transpose (n.pt.1.pow Unit)
end NumFieldPrimesPlaceDegData
end Arithmetic.AllDegreesForm
end
end
