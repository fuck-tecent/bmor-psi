import Mathlib
import Conjectures.Goldbach.AlreadRidoutPlaces.GroupedVanishing
import Conjectures.Goldbach.AlreadRidoutPlaces.RidoutCoprimality

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本文移植自 project-03，已修改。详见入口的署名及许可说明。
-/

/-! 建立提升见证，核对非零多项式及参数范围。 -/

/- P.M35427 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.HmainOut
   直接导入 P.M48432。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial MeasureTheory
/-- 在两个有限指标段上分别计算对应的坐标层数。 原名 w439130.v447140.w962797。-/
private def duplicatedLevel (n : ℕ) (k : Fin (2 * n - 1)) : ℕ := if (k : ℕ) < n then k else k - n + 1
/-- 分两段验证得到的层指标严格小于 n。 原名 w439130.v447140.w018489。-/
private theorem duplicatedLevelLt (n : ℕ) (k : Fin (2 * n - 1)) : duplicatedLevel n k < n := by
  have := k.2
  unfold duplicatedLevel
  split_ifs <;> omega
/-- 将一个特殊坐标和其余两段层指标与二元坐标建立等价。 原名 w439130.v447140.w583020。-/
private def levelIndexEquiv (n : ℕ) (hn : 1 ≤ n) : Option (Fin (2 * n - 1)) ≃ inrE (commonDepth n) where
  toFun
    | none => ⟨(1, 0), by simp only [commonDepth]; omega⟩
    | some k => ⟨(if (k : ℕ) < n then 0 else 1, duplicatedLevel n k), duplicatedLevelLt n k⟩
  invFun v :=
    if v.1.1 = 0 then some ⟨v.1.2, by have := v.2; simp only [commonDepth] at this; omega⟩
    else if v.1.2 = 0 then none
    else some ⟨v.1.2 + n - 1, by have := v.2; simp only [commonDepth] at this; omega⟩
  left_inv o := by
    rcases o with _ | k
    · simp
    · have := k.2
      by_cases h : (k : ℕ) < n
      · simp [h, duplicatedLevel]
      · have h2 : ¬ (k : ℕ) - n + 1 = 0 := by omega
        simp only [h, ite_false, duplicatedLevel, one_ne_zero, h2]
        congr 1
        ext
        simp only
        omega
  right_inv v := by
    obtain ⟨⟨l, j⟩, hj⟩ := v
    simp only [commonDepth] at hj
    fin_cases l
    · simp [duplicatedLevel, hj]
      rfl
    · rcases j with _ | j
      · simp
        rfl
      · simp only [Fin.mk_one, one_ne_zero, ite_false, Nat.add_one_ne_zero]
        have h1 : ¬ j + 1 + n - 1 < n := by omega
        simp only [h1, ite_false, duplicatedLevel]
        congr 2
        omega
/-- 用指标等价把有限和分为特殊项与其余各层之和。 原名 w439130.v447140.w908070。-/
private theorem sumByLevels (n : ℕ) (hn : 1 ≤ n) (f : inrE (commonDepth n) → ℝ) :
    ∑ v, f v = f (levelIndexEquiv n hn none) + ∑ k, f (levelIndexEquiv n hn (some k)) := by
  rw [← (levelIndexEquiv n hn).sum_comp, Fintype.sum_option]
/-- 按各个变量的层数展开单项式权重。 原名 w439130.v447140.w975539。-/
private theorem coordinateWeightSum (p n : ℕ) (ω : Fin 2 → ℝ) (a : ProjH (commonDepth n)) :
    idlEqP p ω a = ∑ v, ω v.1.1 * natBd p v * a v := by
  rw [idlEqP, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [nsmul_eq_mul, mul_comm]
/-- 选择编号严格小于 n 的第一段指标。 原名 w439130.v447140.w964796。-/
private def firstLevels (n : ℕ) : Finset (Fin (2 * n - 1)) := {k | (k : ℕ) < n}
/-- 第一段恰有 n 个指标。 原名 w439130.v447140.w248715。-/
private theorem cardFirstLevels (n : ℕ) (hn : 1 ≤ n) : (firstLevels n).card = n := by
  rw [firstLevels, Fin.card_filter_val_lt]
  omega
/-- 第 k 层权重与特殊坐标权重之比是对应的素数幂。 原名 w439130.v447140.w908953。-/
private theorem levelDegreeRatio (p n : ℕ) (hn : 1 ≤ n) (k : Fin (2 * n - 1)) :
    natBd p (levelIndexEquiv n hn (some k)) = (p : ℝ) ^ duplicatedLevel n k * natBd p (levelIndexEquiv n hn none) := by
  simp only [natBd, levelIndexEquiv, Equiv.coe_fn_mk, commonDepth]
  ring
/-- 特殊坐标的权重乘回归一化幂后为一。 原名 w439130.v447140.w414884。-/
private theorem baseDegreeNormalization (p n : ℕ) (hn : 1 ≤ n) (hp : (0 : ℝ) < p) :
    natBd p (levelIndexEquiv n hn none) * (p : ℝ) ^ (n - 1) = 1 := by
  have h : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  simp only [natBd, levelIndexEquiv, Equiv.coe_fn_mk, commonDepth, zero_add, pow_one, h]
  field_simp
/-- 将每一层归一化后的权重改写成素数倒数的幂。 原名 w439130.v447140.w701497。-/
private theorem degreeAsInversePower (p n : ℕ) (hn : 1 ≤ n) (hp : (0 : ℝ) < p)
    (k : Fin (2 * n - 1)) :
    natBd p (levelIndexEquiv n hn (some k)) = (p : ℝ)⁻¹ ^ (n - 1 - duplicatedLevel n k) := by
  have hl := duplicatedLevelLt n k
  have h : (p : ℝ) ^ n = p ^ (duplicatedLevel n k + 1) * p ^ (n - 1 - duplicatedLevel n k) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [natBd, levelIndexEquiv, Equiv.coe_fn_mk, commonDepth]
  rw [h, inv_pow]
  field_simp
/-- 在单位权下分离特殊项和两段层的贡献。 原名 w439130.v447140.w846341。-/
private theorem totalWeightDecomposition (p n : ℕ) (hn : 1 ≤ n) (a : ProjH (commonDepth n)) :
    idlEqP p 1 a = natBd p (levelIndexEquiv n hn none) * a (levelIndexEquiv n hn none) +
      ∑ k, natBd p (levelIndexEquiv n hn (some k)) * a (levelIndexEquiv n hn (some k)) := by
  rw [coordinateWeightSum, sumByLevels n hn]
  simp
/-- 首坐标权重只在第一段指标上求和。 原名 w439130.v447140.w637503。-/
private theorem firstWeightDecomposition (p n : ℕ) (hn : 1 ≤ n) (a : ProjH (commonDepth n)) :
    idlEqP p initialSlotWeight a = ∑ k ∈ firstLevels n,
      natBd p (levelIndexEquiv n hn (some k)) * a (levelIndexEquiv n hn (some k)) := by
  rw [coordinateWeightSum, sumByLevels n hn, firstLevels, Finset.sum_filter]
  simp [initialSlotWeight, levelIndexEquiv]
/-- 以公比至多二分之一的几何级数控制有限和。 原名 w439130.v447140.w669673。-/
private theorem inverseGeometricBound (p : ℝ) (hp : 2 ≤ p) (T : Finset ℕ) : ∑ i ∈ T, p⁻¹ ^ i ≤ 2 := by
  have hq : p⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le two_pos hp
  calc ∑ i ∈ T, p⁻¹ ^ i ≤ ∑ i ∈ T, (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (by positivity) hq i
    _ ≤ ∑ i ∈ Finset.range (T.sup id + 1), (1 / 2 : ℝ) ^ i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)))
          (fun _ _ _ => by positivity)
    _ ≤ 2 := sum_geometric_two_le _
/-- 控制第一段各层归一化权重的总和。 原名 w439130.v447140.w376559。-/
private theorem firstDegreeSum (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k ∈ firstLevels n, natBd p (levelIndexEquiv n hn (some k)) ≤ 2 := by
  rw [Finset.sum_congr rfl fun k _ => degreeAsInversePower p n hn (by linarith) k,
    ← Finset.sum_image (g := fun k => n - 1 - duplicatedLevel n k)]
  · exact inverseGeometricBound _ hp _
  · intro k hk k' hk' h
    simp only [firstLevels, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hk hk'
    simp only [duplicatedLevel, hk, hk', ite_true] at h
    ext
    omega
/-- 对第一段的补集给出对应的几何级数估计。 原名 w439130.v447140.w675069。-/
private theorem remainingDegreeSum (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k ∈ (firstLevels n)ᶜ, natBd p (levelIndexEquiv n hn (some k)) ≤ 2 := by
  rw [Finset.sum_congr rfl fun k _ => degreeAsInversePower p n hn (by linarith) k,
    ← Finset.sum_image (g := fun k => n - 1 - duplicatedLevel n k)]
  · exact inverseGeometricBound _ hp _
  · intro k hk k' hk' h
    simp only [firstLevels, Finset.coe_compl, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_compl_iff, Set.mem_ofPred_eq] at hk hk'
    have := k.2
    have := k'.2
    simp only [duplicatedLevel, hk, hk', ite_false] at h
    ext
    omega
/-- 合并两个指标段的权重上界。 原名 w439130.v447140.w409730。-/
private theorem combinedDegreeSum (p n : ℕ) (hn : 1 ≤ n) (hp : (2 : ℝ) ≤ p) :
    ∑ k, natBd p (levelIndexEquiv n hn (some k)) ≤ 4 := by
  rw [← Finset.sum_add_sum_compl (firstLevels n)]
  linarith [firstDegreeSum p n hn hp, remainingDegreeSum p n hn hp]
/-- 由格点的坐标和剩余权重构造有限支集指数。 原名 w439130.v447140.w255329。-/
private def exponentFromLatticePoint (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ) :
    ProjH (commonDepth n) :=
  Finsupp.equivFunOnFinite.symm fun v =>
    ((levelIndexEquiv n hn).symm v).elim (e * p ^ (n - 1) - ∑ k, p ^ duplicatedLevel n k * m k) m
/-- 求构造出的指数表在普通层上的值。 原名 w439130.v447140.w422002。-/
private theorem exponentAlongLevel (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ)
    (k : Fin (2 * n - 1)) : exponentFromLatticePoint p n hn e m (levelIndexEquiv n hn (some k)) = m k := by
  simp [exponentFromLatticePoint]
/-- 求特殊坐标处由总权减去其余各项决定的指数。 原名 w439130.v447140.w797264。-/
private theorem exponentAtBase (p n : ℕ) (hn : 1 ≤ n) (e : ℕ) (m : Fin (2 * n - 1) → ℕ) :
    exponentFromLatticePoint p n hn e m (levelIndexEquiv n hn none) =
      e * p ^ (n - 1) - ∑ k, p ^ duplicatedLevel n k * m k := by
  simp [exponentFromLatticePoint]
/-- 提取特殊权重，将归一化加权和转为整数素数幂之和。 原名 w439130.v447140.w855763。-/
private theorem latticeWeightRescaling (p n : ℕ) (hn : 1 ≤ n) (m : Fin (2 * n - 1) → ℕ) :
    ∑ k, natBd p (levelIndexEquiv n hn (some k)) * (m k : ℝ) =
      natBd p (levelIndexEquiv n hn none) * ((∑ k, p ^ duplicatedLevel n k * m k : ℕ) : ℝ) := by
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [levelDegreeRatio]
  ring
/-- 比较指数表切片与受双重限制的整数格点个数。 原名 w439130.v447140.w725184。-/
private theorem sliceCountComparison (p : ℕ) [Fact p.Prime] (n e ν : ℕ) (hn : 1 ≤ n)
    (hfin : {m : Fin (2 * n - 1) → ℕ |
      ∑ j, natBd p (levelIndexEquiv n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.Finite) :
    {m : Fin (2 * n - 1) → ℕ |
        ∑ j, natBd p (levelIndexEquiv n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.ncard ≤
      (equalWeightSet p n e).ncard ∧
    (slicedWeightSet p n e ν).ncard ≤ {m : Fin (2 * n - 1) → ℕ |
        ∑ j, natBd p (levelIndexEquiv n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) ∧
        ∑ j ∈ firstLevels n, natBd p (levelIndexEquiv n hn (some j)) * (m j : ℝ) < (ν : ℝ)}.ncard := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hw0 : 0 < natBd p (levelIndexEquiv n hn none) := by
    have := baseDegreeNormalization p n hn hp
    have : 0 < (p : ℝ) ^ (n - 1) := by positivity
    nlinarith
  have hw : ∀ k, 0 ≤ natBd p (levelIndexEquiv n hn (some k)) := fun k => by
    rw [levelDegreeRatio]
    positivity
  have flatAlgebraMap : ∀ a ∈ equalWeightSet p n e,
      ∑ j, natBd p (levelIndexEquiv n hn (some j)) * (a (levelIndexEquiv n hn (some j)) : ℝ) ≤ (e : ℝ) := by
    intro a ha
    have ha' : idlEqP p 1 a = e := ha
    rw [totalWeightDecomposition p n hn a] at ha'
    have : 0 ≤ natBd p (levelIndexEquiv n hn none) * (a (levelIndexEquiv n hn none) : ℝ) := by positivity
    linarith
  have hInjOnGtElimInr : Set.InjOn (fun a : ProjH (commonDepth n) => fun k => a (levelIndexEquiv n hn (some k)))
      (equalWeightSet p n e) := by
    intro a ha b hb hab
    have hk : ∀ k, a (levelIndexEquiv n hn (some k)) = b (levelIndexEquiv n hn (some k)) :=
      fun k => congrFun hab k
    have hsum : ∑ k, natBd p (levelIndexEquiv n hn (some k)) * (a (levelIndexEquiv n hn (some k)) : ℝ) =
        ∑ k, natBd p (levelIndexEquiv n hn (some k)) * (b (levelIndexEquiv n hn (some k)) : ℝ) :=
      Finset.sum_congr rfl fun k _ => by rw [hk k]
    have ha' : idlEqP p 1 a = e := ha
    have hb' : idlEqP p 1 b = e := hb
    rw [totalWeightDecomposition p n hn] at ha' hb'
    have h0 : (a (levelIndexEquiv n hn none) : ℝ) = b (levelIndexEquiv n hn none) := by
      rw [hsum] at ha'
      exact mul_left_cancel₀ hw0.ne' (add_right_cancel (ha'.trans hb'.symm))
    ext v
    obtain ⟨o, rfl⟩ := (levelIndexEquiv n hn).surjective v
    rcases o with _ | k
    · exact_mod_cast h0
    · exact hk k
  have hG : ∀ m ∈ {m : Fin (2 * n - 1) → ℕ |
      ∑ j, natBd p (levelIndexEquiv n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)},
      exponentFromLatticePoint p n hn e m ∈ equalWeightSet p n e := by
    intro m hm
    have hm' : ∑ j, natBd p (levelIndexEquiv n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) := hm
    show idlEqP p 1 _ = e
    have hT : (e : ℝ) = natBd p (levelIndexEquiv n hn none) * ((e * p ^ (n - 1) : ℕ) : ℝ) := by
      push_cast
      linear_combination (e : ℝ) * (baseDegreeNormalization p n hn hp).symm
    rw [latticeWeightRescaling] at hm'
    have hle : ∑ k, p ^ duplicatedLevel n k * m k ≤ e * p ^ (n - 1) := by
      rw [hT] at hm'
      exact_mod_cast le_of_mul_le_mul_left hm' hw0
    rw [totalWeightDecomposition p n hn, exponentAtBase]
    simp only [exponentAlongLevel]
    rw [latticeWeightRescaling, Nat.cast_sub hle, hT]
    ring
  have hmono : (equalWeightSet p n e).Finite := by
    refine Set.Finite.of_finite_image (hfin.subset ?_) hInjOnGtElimInr
    rintro _ ⟨a, ha, rfl⟩
    exact flatAlgebraMap a ha
  refine ⟨Set.ncard_le_ncard_of_injOn (exponentFromLatticePoint p n hn e) hG ?_ hmono,
    Set.ncard_le_ncard_of_injOn (fun a : ProjH (commonDepth n) => fun k => a (levelIndexEquiv n hn (some k)))
      ?_ (hInjOnGtElimInr.mono fun a ha => ha.1) (hfin.subset fun m hm => hm.1)⟩
  · intro m _ m' _ h
    funext k
    have := congrArg (fun a : ProjH (commonDepth n) => a (levelIndexEquiv n hn (some k))) h
    simpa [exponentAlongLevel] using this
  · intro a ha
    refine ⟨flatAlgebraMap a ha.1, ?_⟩
    have := ha.2
    rw [firstWeightDecomposition p n hn] at this
    exact this
/-- 利用加权单纯形体积和尾概率的严格界比较两类格点数量。 原名 w439130.v447140.w455035。-/
private theorem strictCountFromVolumes (h1 : WeightedSimplexCover) (h2 : WeightedSimplexVolume) (n d e ν : ℕ)
    (w : Fin (2 * n - 1) → ℝ) (X : Finset (Fin (2 * n - 1))) (hn : 1 ≤ n) (hw : ∀ j, 0 < w j)
    (hX : X.card = n) (hsum : ∑ j, w j ≤ 4) (hSumBound_6 : ∑ j ∈ X, w j ≤ 2) (he : 0 < e)
    (hν : 2 * (ν + 2) ≤ e + 4)
    (hmainImpl : (d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) *
      upperBinomialTail n (((ν : ℝ) + 2) / ((e : ℝ) + 4)) < 1) :
    {m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.Finite ∧
    (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
        ∑ j, w j * (m j : ℝ) ≤ (e : ℝ) ∧ ∑ j ∈ X, w j * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ) <
      ({m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := by
  obtain ⟨hS, hL⟩ := h1 (2 * n - 1) w X e ν hw
  have heImpl : (0 : ℝ) < e := by exact_mod_cast he
  have hAddEqBy_143 : (ν : ℝ) + 2 ≤ (e : ℝ) + 4 := by
    have : (2 * (ν + 2) : ℝ) ≤ e + 4 := by exact_mod_cast hν
    have : (0 : ℝ) ≤ ν := Nat.cast_nonneg ν
    linarith
  obtain ⟨hB, hC⟩ := h2 n w X ((e : ℝ) + 4) ((ν : ℝ) + 2) hn hw hX (by positivity)
    (by positivity) hAddEqBy_143
  obtain ⟨-, hA⟩ := h2 n w X (e : ℝ) 0 hn hw hX heImpl le_rfl heImpl.le
  have hc : 0 < ((2 * n - 1).factorial : ℝ) * ∏ j, w j := by
    have := Finset.prod_pos fun j (_ : j ∈ Finset.univ) => hw j
    positivity
  have hfin : volume {u : Fin (2 * n - 1) → ℝ |
      (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ (e : ℝ) + 4} ≠ ⊤ := by
    have : (volume {u : Fin (2 * n - 1) → ℝ |
        (∀ j, 0 ≤ u j) ∧ ∑ j, w j * u j ≤ (e : ℝ) + 4}).toReal ≠ 0 := by
      rw [hC]
      positivity
    exact (ENNReal.toReal_ne_zero.mp this).2
  have hmono : (volume {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧
        ∑ j, w j * u j ≤ (e : ℝ) + ∑ j, w j ∧ ∑ j ∈ X, w j * u j < (ν : ℝ) + ∑ j ∈ X, w j}).toReal
      ≤ (volume {u : Fin (2 * n - 1) → ℝ | (∀ j, 0 ≤ u j) ∧
        ∑ j, w j * u j ≤ (e : ℝ) + 4 ∧ ∑ j ∈ X, w j * u j < (ν : ℝ) + 2}).toReal := by
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top hfin (measure_mono fun u hu => ⟨hu.1, hu.2.1⟩))
      (measure_mono fun u hu => ⟨hu.1, ?_, ?_⟩)
    · linarith [hu.2.1]
    · linarith [hu.2.2]
  have hpos : 0 < (e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j) := by
    positivity
  have key : ((e : ℝ) + 4) ^ (2 * n - 1) =
      (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * (e : ℝ) ^ (2 * n - 1) := by
    rw [← mul_pow]
    congr 1
    field_simp
  refine ⟨Set.finite_of_ncard_pos ?_, ?_⟩
  · have : (0 : ℝ) < ({m : Fin (2 * n - 1) → ℕ | ∑ j, w j * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := by
      linarith
    exact_mod_cast this
  calc (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
        ∑ j, w j * (m j : ℝ) ≤ (e : ℝ) ∧ ∑ j ∈ X, w j * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ)
      ≤ (d : ℝ) * (((e : ℝ) + 4) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j) *
          upperBinomialTail n (((ν : ℝ) + 2) / ((e : ℝ) + 4))) :=
        mul_le_mul_of_nonneg_left (hL.trans (hmono.trans hB.le)) (Nat.cast_nonneg d)
    _ = ((d : ℝ) * (1 + 4 / (e : ℝ)) ^ (2 * n - 1) * upperBinomialTail n (((ν : ℝ) + 2) / ((e : ℝ) + 4))) *
          ((e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j)) := by
        rw [key]
        ring
    _ < 1 * ((e : ℝ) ^ (2 * n - 1) / (((2 * n - 1).factorial : ℝ) * ∏ j, w j)) :=
        mul_lt_mul_of_pos_right hmainImpl hpos
    _ ≤ _ := by
        rw [one_mul, ← hA]
        exact hS
/-- 把格点估计代入分量权重，推出所需基数不等式。 原名 w439130.v447140.w014236。-/
theorem provePrimeSliceCount (h1 : WeightedSimplexCover) (h2 : WeightedSimplexVolume) : sliceCardCondition := by
  intro p _ n d e ν hn he hν hmainImpl
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hPosIffNeZeroIdentity : ∀ k, 0 < natBd p (levelIndexEquiv n hn (some k)) := fun k => by
    rw [degreeAsInversePower p n hn (by linarith)]
    have : (0 : ℝ) < p := by linarith
    positivity
  obtain ⟨hfin, hlt⟩ := strictCountFromVolumes h1 h2 n d e ν (fun k => natBd p (levelIndexEquiv n hn (some k)))
    (firstLevels n) hn hPosIffNeZeroIdentity (cardFirstLevels n hn) (combinedDegreeSum p n hn hp)
    (firstDegreeSum p n hn hp) he hν hmainImpl
  obtain ⟨hA, hB⟩ := sliceCountComparison p n e ν hn hfin
  have : (d : ℝ) * ((slicedWeightSet p n e ν).ncard : ℝ) < ((equalWeightSet p n e).ncard : ℝ) := by
    calc (d : ℝ) * ((slicedWeightSet p n e ν).ncard : ℝ)
        ≤ (d : ℝ) * ({m : Fin (2 * n - 1) → ℕ |
            ∑ j, natBd p (levelIndexEquiv n hn (some j)) * (m j : ℝ) ≤ (e : ℝ) ∧
            ∑ j ∈ firstLevels n, natBd p (levelIndexEquiv n hn (some j)) * (m j : ℝ) < (ν : ℝ)}.ncard : ℝ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hB) (Nat.cast_nonneg d)
      _ < ({m : Fin (2 * n - 1) → ℕ |
            ∑ j, natBd p (levelIndexEquiv n hn (some j)) * (m j : ℝ) ≤ (e : ℝ)}.ncard : ℝ) := hlt
      _ ≤ ((equalWeightSet p n e).ncard : ℝ) := by exact_mod_cast hA
  exact_mod_cast this
end Arithmetic.Roth
end
end

/- P.M43572 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.ExistsLift
   直接导入 P.M96165、P.M17470。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
section
variable (p : ℕ) [Fact p.Prime]
/-- 给原有限坐标添加可选标签并重命名变量。 原名 w439130.v447140.w036896。-/
def embedPolynomial (n : ℕ) :
    psIdl (ResGeo.PFC p) (commonDepth n) →ₐ[ResGeo.PFC p] psIdl (ResGeo.PFC p) (fun _ : Option (Fin 3) => n) :=
  rename fun v => (⟨(some (Fin.castSucc v.1.1), v.1.2), v.2⟩ : inrE (fun _ : Option (Fin 3) => n))
/-- 用通用 Witt 坐标定义提升后用到的向量。 原名 w439130.v447140.w350300。-/
def universalWittLift (n : ℕ) : WittVector p (psIdl (ResGeo.PFC p) (fun _ : Option (Fin 3) => n)) :=
  aevalId p _ (ResGeo.PFC p) (some 2) - aevalId p _ (ResGeo.PFC p) none
/-- 为附加的第三个变量赋次数权，其他变量赋权一。 原名 w439130.v447140.w428906。-/
def augmentedWeight (R d : ℕ) : ValueVariables R → ℕ := fun l => if l = Sum.inl 2 then d else 1
/-- 同时标出第三个变量和新加入的可选坐标。 原名 w439130.v447140.w672569。-/
def markedWeight : Option (Fin 3) → ℕ := fun l => if l = some 2 ∨ l = none then 1 else 0
/-- 逐层计算通用 Witt 向量在允许范围内的系数变量。 原名 w439130.v447140.w358985。-/
theorem universalCoefficient {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (l : ι) {j : ℕ} (h : j < dep l) :
    (aevalId p dep K l).coeff j = X (⟨(l, j), h⟩ : inrE dep) := by
  rw [aevalId, WittVector.coeff_mk, dif_pos h]
  rfl
/-- 超过深度的通用系数为零。 原名 w439130.v447140.w715304。-/
theorem universalCoefficientAbove {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (l : ι) {j : ℕ}
    (h : ¬ j < dep l) : (aevalId p dep K l).coeff j = 0 := by
  simp [aevalId, h]
/-- 把单层的滤过隶属条件转为求值所需的子模条件。 原名 w439130.v447140.w143506。-/
theorem includePolynomialLayer {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] (ω : ι → ℝ) (v : inrE dep) :
    (X v : psIdl K dep) ∈ smDep2 p dep K ω (ω v.1.1 * natBd p v) := by
  rw [depIffSupp2]
  intro a ha
  rw [support_X, Finset.mem_singleton] at ha
  subst ha
  simp [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index]
/-- 估计单项式在代入同态下的滤过层。 原名 w439130.v447140.w112732。-/
theorem monomialLayerMap {ι ι' : Type} {dep : ι → ℕ} {naturalInProof_37 : ι' → ℕ} {K : Type} [Field K]
    (φ : psIdl K dep →ₐ[K] psIdl K naturalInProof_37) {ω : ι → ℝ} {ω' : ι' → ℝ}
    (h : ∀ v : inrE dep, φ (X v) ∈ smDep2 p naturalInProof_37 K ω' (ω v.1.1 * natBd p v)) (a : ProjH dep) (c : K) :
    φ (monomial a c) ∈ smDep2 p naturalInProof_37 K ω' (idlEqP p ω a) := by
  classical
  have hC : φ (C c) ∈ smDep2 p naturalInProof_37 K ω' 0 := by
    have e : φ (C c) = C c := by simpa [algebraMap_eq] using φ.commutes c
    rw [e, depIffSupp2]
    intro b hb
    rw [mem_support_iff, coeff_C] at hb
    split_ifs at hb with h0
    · subst h0
      simp [idlEqP]
    · exact absurd rfl hb
  have h1 : (1 : psIdl K naturalInProof_37) ∈ smDep2 p naturalInProof_37 K ω' 0 := by
    simpa using powDep2 (Submodule.zero_mem _ : (0 : psIdl K naturalInProof_37) ∈ smDep2 p naturalInProof_37 K ω' 0) 0
  have key : ∀ s : Finset (inrE dep), (∏ v ∈ s, φ (X v ^ a v)) ∈
      smDep2 p naturalInProof_37 K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * natBd p v)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simpa using h1
    · intro v s hvAux ih
      rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
      exact mulDep3 (by rw [map_pow]; exact powDep2 (h v) _) ih
  have hdegImpl : idlEqP p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * natBd p v) := by
    simp [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod, hdegImpl, ← zero_add (∑ v ∈ a.support, _)]
  exact mulDep3 hC (key _)
/-- 将单项式的界沿有限支集相加，处理整个多项式。 原名 w439130.v447140.w434453。-/
theorem polynomialLayerMap {ι ι' : Type} {dep : ι → ℕ} {naturalInProof_37 : ι' → ℕ} {K : Type} [Field K]
    (φ : psIdl K dep →ₐ[K] psIdl K naturalInProof_37) {ω : ι → ℝ} {ω' : ι' → ℝ}
    (h : ∀ v : inrE dep, φ (X v) ∈ smDep2 p naturalInProof_37 K ω' (ω v.1.1 * natBd p v)) {Q : psIdl K dep} {γ : ℝ}
    (hQ : Q ∈ smDep2 p dep K ω γ) : φ Q ∈ smDep2 p naturalInProof_37 K ω' γ := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [← depIffSupp2.1 hQ a ha]
  exact monomialLayerMap p φ h a _
end
section
variable (p : ℕ) [Fact p.Prime]
/-- 将变量重命名改写为代数求值。 原名 w439130.v447140.w270400。-/
theorem renameAsAlgebraEval {σ τ : Type} (f : σ → τ) (G : MvPolynomial σ ℤ) :
    rename f G = aeval (fun i => (X (f i) : MvPolynomial τ ℤ)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all
/-- 核对关系式在第三个变量分配特殊权重后仍齐次。 原名 w439130.v447140.w300463。-/
theorem relationWeight (R d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (hF : F.IsHomogeneous d) :
    IsWeightedHomogeneous (augmentedWeight R d) (valueRelations F R (Sum.inl 0)) d := by
  simp only [valueRelations, Sum.elim_inl, Matrix.cons_val_zero]
  refine IsWeightedHomogeneous.sub ?_ ?_
  · simpa [augmentedWeight] using isWeightedHomogeneous_X ℤ (augmentedWeight R d) (Sum.inl 2 : ValueVariables R)
  · rw [renameAsAlgebraEval]
    refine StructureWittPolynomialEqSumCMulTheory.homogeneousSubstitution hF fun i => ?_
    have hi : originalIndex R i ≠ Sum.inl 2 := by fin_cases i <;> simp [originalIndex, Fin.ext_iff]
    simpa [augmentedWeight, hi] using isWeightedHomogeneous_X ℤ (augmentedWeight R d) (originalIndex R i)
/-- 在提升过程中传递变量的层数与加权次数限制。 原名 w439130.v447140.w149881。-/
theorem weightedLayerUnderLift (n R d : ℕ) (F : MvPolynomial (Fin 2) ℤ) (hF : F.IsHomogeneous d)
    (v : inrE (fun _ : Option (Fin 3) => n)) :
    optionalSubstitution p n R F (X v) ∈ smDep2 p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (fun l => (augmentedWeight R d l : ℝ))
      (enlargedCoordinateWeights d v.1.1 * natBd p v) := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  cases l with
  | none =>
    have h := weightedSupportCriterion p (ValueVariables R) (augmentedWeight R d) n d j (valueRelations F R (Sum.inl 0))
      (relationWeight R d F hF) hj
    have e : enlargedCoordinateWeights d (none : Option (Fin 3)) * natBd p (dep := fun _ : Option (Fin 3) => n) ⟨(none, j), hj⟩ =
        (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n := by
      simp only [enlargedCoordinateWeights, natBd]
      simp
      ring
    have hx : optionalSubstitution p n R F (X ⟨(none, j), hj⟩) = (specializeCarrier p n R F (Sum.inl 0)).coeff j := by
      exact aeval_X _ _
    rw [e, hx]
    exact h
  | some i =>
    have e : enlargedCoordinateWeights d (some i) * natBd p (dep := fun _ : Option (Fin 3) => n) ⟨(some i, j), hj⟩ =
        (augmentedWeight R d (extendOriginalIndex R i) : ℝ) *
          natBd p (dep := fun _ : ValueVariables R => n) ⟨(extendOriginalIndex R i, j), hj⟩ := by
      have hw : enlargedCoordinateWeights d (some i) = (augmentedWeight R d (extendOriginalIndex R i) : ℝ) := by
        fin_cases i <;> simp [enlargedCoordinateWeights, augmentedWeight, extendOriginalIndex, Fin.ext_iff]
      rw [hw]
      rfl
    have hx : optionalSubstitution p n R F (X ⟨(some i, j), hj⟩) =
        X (R := ResGeo.PFC p) (σ := inrE (fun _ : ValueVariables R => n)) ⟨(extendOriginalIndex R i, j), hj⟩ := by
      exact aeval_X _ _
    rw [e, hx]
    exact includePolynomialLayer p (K := ResGeo.PFC p) (fun l => (augmentedWeight R d l : ℝ))
      (dep := fun _ : ValueVariables R => n) ⟨(extendOriginalIndex R i, j), hj⟩
/-- 计算将变量嵌入后再作代换的复合同态。 原名 w439130.v447140.w505277。-/
theorem compositeLift (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    (optionalSubstitution p n R F).comp (embedPolynomial p n) = liftCarrierVariables p n R := by
  apply MvPolynomial.algHom_ext
  intro v
  rw [AlgHom.comp_apply]
  erw [rename_X, rename_X, aeval_X] <;> rfl
/-- 将系数环映射移入 Witt 向量的求值。 原名 w439130.v447140.w015571。-/
theorem mapWittEvaluation {σ S S' : Type} [CommRing S] [CommRing S'] (g : S →+* S') (x : σ → WittVector p S)
    (G : MvPolynomial σ ℤ) : WittVector.map g (aeval x G) = aeval (fun i => WittVector.map g (x i)) G := by
  induction G using MvPolynomial.induction_on <;> simp_all
end
section
variable (p : ℕ) [Fact p.Prime]
/-- 在原坐标的通用 Witt 向量上核对求值恒等式。 原名 w439130.v447140.w380159。-/
theorem evaluateUniversalLift (n R : ℕ) (i : Fin 2) :
    WittVector.map (liftCarrierVariables p n R).toRingHom (aevalId p (commonDepth n) (ResGeo.PFC p) i) =
      aevalId p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (originalIndex R i) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · rw [universalCoefficient p (commonDepth n) _ i h, universalCoefficient p (fun _ : ValueVariables R => n) _ (originalIndex R i) h]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X (R := ResGeo.PFC p) _ _
  · rw [universalCoefficientAbove p (commonDepth n) _ i h,
      universalCoefficientAbove p (fun _ : ValueVariables R => n) _ (originalIndex R i) h, map_zero]
/-- 核对标记坐标和附加坐标的求值。 原名 w439130.v447140.w356537。-/
theorem evaluateMarkedLift (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) :
    WittVector.map (optionalSubstitution p n R F).toRingHom (aevalId p (fun _ : Option (Fin 3) => n) (ResGeo.PFC p) (some 2)) =
      aevalId p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (Sum.inl 2) := by
  refine WittVector.ext fun j => ?_
  rw [WittVector.map_coeff]
  by_cases h : j < n
  · rw [universalCoefficient p (fun _ : Option (Fin 3) => n) _ (some 2) h,
      universalCoefficient p (fun _ : ValueVariables R => n) _ (Sum.inl 2) h]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_X _ _
  · rw [universalCoefficientAbove p (fun _ : Option (Fin 3) => n) _ (some 2) h,
      universalCoefficientAbove p (fun _ : ValueVariables R => n) _ (Sum.inl 2) h, map_zero]
/-- 在代换映射下逐项计算 Witt 向量的系数。 原名 w439130.v447140.w058435。-/
theorem coefficientLiftImage (n R : ℕ) (F : MvPolynomial (Fin 2) ℤ) {j : ℕ} (hj : j < n) :
    optionalSubstitution p n R F ((universalWittLift p n).coeff j) = liftCarrierVariables p n R ((wittBinary p n F).coeff j) := by
  set U := aevalId p (fun _ : ValueVariables R => n) (ResGeo.PFC p)
  have hg : WittVector.truncate n (WittVector.map (optionalSubstitution p n R F).toRingHom
      (aevalId p (fun _ : Option (Fin 3) => n) (ResGeo.PFC p) none)) =
      WittVector.truncate n (specializeCarrier p n R F (Sum.inl 0)) := by
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
      universalCoefficient p (fun _ : Option (Fin 3) => n) _ none i.2]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact aeval_X _ _
  have hrel : specializeCarrier p n R F (Sum.inl 0) = U (Sum.inl 2) - aeval (fun i => U (originalIndex R i)) F := by
    simp only [specializeCarrier, valueRelations, Sum.elim_inl, Matrix.cons_val_zero, map_sub, aeval_X, aeval_rename]
    rfl
  have hform : WittVector.map (liftCarrierVariables p n R).toRingHom (wittBinary p n F) = aeval (fun i => U (originalIndex R i)) F := by
    rw [wittBinary, mapWittEvaluation]
    simp only [evaluateUniversalLift, U]
  calc optionalSubstitution p n R F ((universalWittLift p n).coeff j)
      = (WittVector.map (optionalSubstitution p n R F).toRingHom (universalWittLift p n)).coeff j :=
        (WittVector.map_coeff _ _ _).symm
    _ = (WittVector.truncate n (WittVector.map (optionalSubstitution p n R F).toRingHom (universalWittLift p n))).coeff ⟨j, hj⟩ :=
        by rw [WittVector.coeff_truncate]
    _ = (WittVector.truncate n (U (Sum.inl 2) - specializeCarrier p n R F (Sum.inl 0))).coeff ⟨j, hj⟩ := by
        rw [universalWittLift, map_sub, map_sub, map_sub, hg, evaluateMarkedLift]
    _ = (U (Sum.inl 2) - specializeCarrier p n R F (Sum.inl 0)).coeff j := by
        rw [WittVector.coeff_truncate]
    _ = liftCarrierVariables p n R ((wittBinary p n F).coeff j) := by
        rw [hrel, sub_sub_cancel, ← hform, WittVector.map_coeff]
        rfl
end
section
variable (p : ℕ) [Fact p.Prime]
/-- 把提升中的系数限制在正确的加权子模内。 原名 w439130.v447140.w530421。-/
theorem coefficientLayerBound (n : ℕ) {j : ℕ} (hj : j < n) :
    (universalWittLift p n).coeff j ∈
      smDep2 p (fun _ : Option (Fin 3) => n) (ResGeo.PFC p) twoSlotWeight ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) := by
  have h1 : IsWeightedHomogeneous markedWeight (X (some 2) : MvPolynomial (Option (Fin 3)) ℤ) 1 := by
    simpa [markedWeight] using isWeightedHomogeneous_X ℤ markedWeight (some 2 : Option (Fin 3))
  have h2 : IsWeightedHomogeneous markedWeight (X none : MvPolynomial (Option (Fin 3)) ℤ) 1 := by
    simpa [markedWeight] using isWeightedHomogeneous_X ℤ markedWeight (none : Option (Fin 3))
  have h := weightedSupportCriterion p (Option (Fin 3)) markedWeight n 1 j _ (h1.sub h2) hj
  have e1 : aeval (aevalId p (fun _ : Option (Fin 3) => n) (ResGeo.PFC p))
      (X (some 2) - X none : MvPolynomial (Option (Fin 3)) ℤ) = universalWittLift p n := by
    simp [universalWittLift]
  have e2 : (fun l => (markedWeight l : ℝ)) = twoSlotWeight := by
    funext l
    simp only [markedWeight, twoSlotWeight]
    split_ifs <;> simp
  rw [e1, e2, Nat.cast_one, one_mul] at h
  exact h
set_option maxHeartbeats 650000 in
/-- 选取权重受限的多项式使其代换等于指定的像。 原名 w439130.v447140.v768555。-/
theorem liftWithWeights (n R t : ℕ) (F : MvPolynomial (Fin 2) ℤ) {B : psIdl (ResGeo.PFC p) (commonDepth n)}
    (hB : B ∈ orderIdeal p (ResGeo.PFC p) (commonDepth n) n (wittBinary p n F) t) :
    ∃ Q ∈ smDep3 p (fun _ : Option (Fin 3) => n) (ResGeo.PFC p) twoSlotWeight t,
      optionalSubstitution p n R F Q = liftCarrierVariables p n R B := by
  have hnn : ∀ l, 0 ≤ twoSlotWeight l := fun l => by
    simp only [twoSlotWeight]
    split_ifs <;> norm_num
  induction hB using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨SubalgebraMatrixCondition_3, hAevalEqZero_3, rfl⟩ := hx
    refine ⟨ev (ResGeo.PFC p) (fun _ : Unit => n) (fun _ => universalWittLift p n) SubalgebraMatrixCondition_3, ?_, ?_⟩
    · rw [SubalgebraMatrixCondition_3.as_sum, map_sum]
      refine Submodule.sum_mem _ fun a ha => ?_
      have hm := monomialLayerMap p (ev (ResGeo.PFC p) (fun _ : Unit => n) (fun _ => universalWittLift p n))
        (ω := 1) (ω' := twoSlotWeight) (fun v => by
          have e : ev (ResGeo.PFC p) (fun _ : Unit => n) (fun _ => universalWittLift p n) (X v) =
              (universalWittLift p n).coeff v.1.2 := aeval_X _ _
          rw [e]
          simpa [natBd] using coefficientLayerBound p n v.2) a (SubalgebraMatrixCondition_3.coeff a)
      rw [depIffSupp3]
      intro b hb
      rw [depIffSupp2.1 hm b hb]
      exact depIffSupp3.1 hAevalEqZero_3 a ha
    · have hc : (optionalSubstitution p n R F).comp (ev (ResGeo.PFC p) (fun _ : Unit => n) (fun _ => universalWittLift p n)) =
          (liftCarrierVariables p n R).comp (ev (ResGeo.PFC p) (fun _ : Unit => n) (fun _ => wittBinary p n F)) := by
        apply MvPolynomial.algHom_ext
        intro v
        rw [AlgHom.comp_apply, AlgHom.comp_apply]
        -- 两次代入都在同一个变元上求值。先固定各自的系数环，避免展开两边的复合同态。
        have e₁ : ev (ResGeo.PFC p) (fun _ : Unit => n) (fun _ => universalWittLift p n) (X v) =
            (universalWittLift p n).coeff v.1.2 := aeval_X _ _
        have e₂ : ev (ResGeo.PFC p) (fun _ : Unit => n) (fun _ => wittBinary p n F) (X v) =
            (wittBinary p n F).coeff v.1.2 := aeval_X _ _
        rw [e₁, e₂]
        exact coefficientLiftImage p n R F v.2
      exact AlgHom.congr_fun hc SubalgebraMatrixCondition_3
  | zero => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨Q, hQ, hQx⟩ := hx
    obtain ⟨Q', hQ', complexInProof_11⟩ := hy
    exact ⟨Q + Q', add_mem hQ hQ', by rw [map_add, map_add, hQx, complexInProof_11]⟩
  | smul c x _ hx =>
    obtain ⟨Q, hQ, hQx⟩ := hx
    refine ⟨embedPolynomial p n c * Q, ?_, ?_⟩
    · have h0 : embedPolynomial p n c ∈ smDep3 p (fun _ : Option (Fin 3) => n) (ResGeo.PFC p) twoSlotWeight 0 :=
        depIffSupp3.2 fun b _ => degNonneg hnn b
      simpa using mulDep4 h0 hQ
    · rw [map_mul, ← AlgHom.comp_apply, compositeLift, hQx, smul_eq_mul, map_mul]
end
set_option maxHeartbeats 1000000 in
/-- 从前面的构造和求值公式得到所需原像。 原名 w439130.v447140.w795636。-/
theorem proveLiftedPreimage : SubstitutionPreimage := by
  intro p _ n d t R F A E hF hA isIntegralInProof_181
  classical
  obtain ⟨Q, elimInProof_170, hOneLeMul_3⟩ := liftWithWeights p n R t F isIntegralInProof_181
  set MvPolynomialIsAlgClosedCondition := ∑ a ∈ Q.support.filter (fun a => idlEqP p (enlargedCoordinateWeights d) a = E), monomial a (Q.coeff a) with hMulEqMulComm
  set supportFilter_10 := ∑ a ∈ Q.support.filter (fun a => ¬ idlEqP p (enlargedCoordinateWeights d) a = E), monomial a (Q.coeff a) with negYInProof
  have hsplit : Q = MvPolynomialIsAlgClosedCondition + supportFilter_10 := by
    rw [hMulEqMulComm, negYInProof, Finset.sum_filter_add_sum_filter_not]
    exact Q.as_sum
  have hgr := weightedLayerUnderLift p n R d F hF
  have hsupp : ∀ (a : ProjH (fun _ : Option (Fin 3) => n)) (c : ResGeo.PFC p),
      ∀ b ∈ (monomial a c : psIdl (ResGeo.PFC p) (fun _ : Option (Fin 3) => n)).support, b = a :=
    fun a c b hb => Finset.mem_singleton.1 (support_monomial_subset hb)
  have hPowEqOneLePow_56 : MvPolynomialIsAlgClosedCondition ∈ smDep2 p (fun _ : Option (Fin 3) => n) (ResGeo.PFC p) (enlargedCoordinateWeights d) E := by
    rw [hMulEqMulComm]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [depIffSupp2]
    intro b hb
    rw [hsupp a _ b hb]
    exact (Finset.mem_filter.1 ha).2
  have hSubmoduleDepEqBy_12 : MvPolynomialIsAlgClosedCondition ∈ smDep3 p (fun _ : Option (Fin 3) => n) (ResGeo.PFC p) twoSlotWeight t := by
    rw [hMulEqMulComm]
    refine Submodule.sum_mem _ fun a ha => ?_
    rw [depIffSupp3]
    intro b hb
    rw [hsupp a _ b hb]
    exact depIffSupp3.1 elimInProof_170 a (Finset.mem_filter.1 ha).1
  refine ⟨MvPolynomialIsAlgClosedCondition, Submodule.mem_inf.2 ⟨hPowEqOneLePow_56, hSubmoduleDepEqBy_12⟩, ?_⟩
  have hA3 : liftCarrierVariables p n R A ∈
      smDep2 p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (fun l => (augmentedWeight R d l : ℝ)) E := by
    refine polynomialLayerMap p (liftCarrierVariables p n R) (ω := 1) (fun v => ?_) hA
    obtain ⟨⟨i, j⟩, hj⟩ := v
    have hw : (augmentedWeight R d (originalIndex R i) : ℝ) = 1 := by
      fin_cases i <;> simp [augmentedWeight, originalIndex, Fin.ext_iff]
    have hx : liftCarrierVariables p n R (X ⟨(i, j), hj⟩) =
        X (R := ResGeo.PFC p) (σ := inrE (fun _ : ValueVariables R => n)) ⟨(originalIndex R i, j), hj⟩ :=
      rename_X (R := ResGeo.PFC p) _ _
    have key := includePolynomialLayer p (K := ResGeo.PFC p) (fun l => (augmentedWeight R d l : ℝ))
      (dep := fun _ : ValueVariables R => n) ⟨(originalIndex R i, j), hj⟩
    rw [hx]
    convert key using 2
    show (1 : Fin 2 → ℝ) i * _ = (augmentedWeight R d (originalIndex R i) : ℝ) * _
    rw [hw]
    rfl
  have hSubfieldMembership_3 : optionalSubstitution p n R F MvPolynomialIsAlgClosedCondition ∈
      smDep2 p (fun _ : ValueVariables R => n) (ResGeo.PFC p) (fun l => (augmentedWeight R d l : ℝ)) E :=
    polynomialLayerMap p (optionalSubstitution p n R F) hgr hPowEqOneLePow_56
  have hRestrictSupportMembership : optionalSubstitution p n R F supportFilter_10 ∈ restrictSupport (ResGeo.PFC p)
      {b | idlEqP p (fun l => (augmentedWeight R d l : ℝ)) b ≠ E} := by
    rw [negYInProof, map_sum]
    refine Submodule.sum_mem _ fun a ha => ?_
    have h1 := monomialLayerMap p (optionalSubstitution p n R F) hgr a (Q.coeff a)
    rw [mem_restrictSupport_iff]
    intro b hb
    rw [Set.mem_setOf_eq, depIffSupp2.1 h1 b hb]
    exact (Finset.mem_filter.1 ha).2
  have hsum : optionalSubstitution p n R F MvPolynomialIsAlgClosedCondition + optionalSubstitution p n R F supportFilter_10 = liftCarrierVariables p n R A := by
    rw [← map_add, ← hsplit, hOneLeMul_3]
  have hZImpl : optionalSubstitution p n R F MvPolynomialIsAlgClosedCondition - liftCarrierVariables p n R A = -optionalSubstitution p n R F supportFilter_10 := by
    rw [← hsum]
    ring
  have hZ1 := sub_mem hSubfieldMembership_3 hA3
  have hZ2 : optionalSubstitution p n R F MvPolynomialIsAlgClosedCondition - liftCarrierVariables p n R A ∈ restrictSupport (ResGeo.PFC p)
      {b | idlEqP p (fun l => (augmentedWeight R d l : ℝ)) b ≠ E} := by
    rw [hZImpl]
    exact neg_mem hRestrictSupportMembership
  have hZ0 : optionalSubstitution p n R F MvPolynomialIsAlgClosedCondition - liftCarrierVariables p n R A = 0 := by
    ext b
    rw [MvPolynomial.coeff_zero]
    by_contra hNeInProof
    have hb : b ∈ (optionalSubstitution p n R F MvPolynomialIsAlgClosedCondition - liftCarrierVariables p n R A).support := mem_support_iff.2 hNeInProof
    exact ((mem_restrictSupport_iff _).1 hZ2 (Finset.mem_coe.2 hb)) (depIffSupp2.1 hZ1 b hb)
  exact sub_eq_zero.1 hZ0
end Arithmetic.Roth
end
end

/- P.M47374 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.NeZeroPolynomial
   直接导入 P.M61493。-/
section
namespace Arithmetic.Roth
open MvPolynomial
/-- 齐次化后在 (1,0) 的取值等于次数上界所对应的系数。 原名 w439130.v447140.w103809。-/
theorem firstAxisCoefficient {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree ≤ d) :
    eval ![(1 : ℚ), 0] (MvPolynomial.map (Int.castRingHom ℚ) (homogenizeBinary d f)) = (f.coeff d : ℚ) := by
  rw [homogenizeRational, map_sum, Finset.sum_eq_single d]
  · simp
  · intro i hi hidAux
    have hlt : i < d := lt_of_le_of_ne ((Polynomial.le_natDegree_of_mem_supp i hi).trans hd) hidAux
    simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]
  · intro hd'
    simp only [Polynomial.mem_support_iff, not_not] at hd'
    simp [hd']
/-- 齐次化后在 (0,1) 的取值等于常数项。 原名 w439130.v447140.w273377。-/
theorem secondAxisCoefficient (d : ℕ) (f : Polynomial ℤ) :
    eval ![(0 : ℚ), 1] (MvPolynomial.map (Int.castRingHom ℚ) (homogenizeBinary d f)) = (f.coeff 0 : ℚ) := by
  rw [homogenizeRational, map_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0Impl
    simp [zero_pow hi0Impl]
  · intro h0
    simp only [Polynomial.mem_support_iff, not_not] at h0
    simp [h0]
/-- 借整除关系和代入同态推出取值为零。 原名 w439130.v447140.w666996。-/
theorem evaluationZeroOfDivisor {i : Fin 2} {v : Fin 2 → ℚ} (hvAux : v i = 0) {p : MvPolynomial (Fin 2) ℚ}
    (h : X i ∣ p) : eval v p = 0 := by
  obtain ⟨q, rfl⟩ := h
  simp [hvAux]
/-- 排除常数项为零导致的变量因子。 原名 w439130.v447140.w212696。-/
theorem nonzeroConstantTerm {d : ℕ} {f : Polynomial ℤ} (hd : f.natDegree = d) (hd2Impl : 2 ≤ d)
    (hirr : Irreducible (f.map (Int.castRingHom ℚ))) : f.coeff 0 ≠ 0 := by
  have rEqZero : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  intro h0
  have hX : (Polynomial.X : Polynomial ℚ) ∣ f.map (Int.castRingHom ℚ) := by
    rw [Polynomial.X_dvd_iff, Polynomial.coeff_map, h0, map_zero]
  have hdegImpl := Polynomial.degree_eq_degree_of_associated (Polynomial.irreducible_X.associated_of_dvd hirr hX)
  rw [Polynomial.degree_X, Polynomial.degree_map_eq_of_injective (RingHom.injective_int _),
    Polynomial.degree_eq_natDegree rEqZero, hd] at hdegImpl
  have h1 : d = 1 := by exact_mod_cast hdegImpl.symm
  omega
/-- 利用两轴取值及无重因子条件核对增广式的性质。 原名 w439130.v447140.w328592。-/
theorem proveAugmentedProperties : AugmentedFormProperties := by
  intro d f hd hd2Impl hirr
  have rEqZero : f ≠ 0 := by
    rintro rfl
    exact hirr.ne_zero (Polynomial.map_zero _)
  have hlead : (f.coeff d : ℚ) ≠ 0 := by
    have : f.coeff d ≠ 0 := by
      rw [← hd]
      exact Polynomial.leadingCoeff_ne_zero.mpr rEqZero
    exact_mod_cast this
  have hc0 : (f.coeff 0 : ℚ) ≠ 0 := by exact_mod_cast nonzeroConstantTerm hd hd2Impl hirr
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have h := ((homogenizedDegree hd.le).mul (isHomogeneous_X (R := ℤ) (0 : Fin 2))).mul
      (isHomogeneous_X (R := ℤ) (1 : Fin 2))
    have e : d + 1 + 1 = d + 2 := by omega
    rw [e] at h
    exact h
  · set G := MvPolynomial.map (Int.castRingHom ℚ) (homogenizeBinary d f) with hG
    have hmapImpl : MvPolynomial.map (Int.castRingHom ℚ) (augmentedHomogenization d f) = G * X 0 * X 1 := by
      simp [augmentedHomogenization, hG]
    rw [hmapImpl]
    have hClosedBallMembership : Prime (X 0 : MvPolynomial (Fin 2) ℚ) := X_prime
    have hX1 : Prime (X 1 : MvPolynomial (Fin 2) ℚ) := X_prime
    have hG0Impl : ¬ (X 0 : MvPolynomial (Fin 2) ℚ) ∣ G := by
      intro h
      have := evaluationZeroOfDivisor (v := ![(0 : ℚ), 1]) (by simp) h
      rw [hG, secondAxisCoefficient] at this
      exact hc0 this
    have hG1Impl : ¬ (X 1 : MvPolynomial (Fin 2) ℚ) ∣ G * X 0 := by
      intro h
      rcases hX1.dvd_or_dvd h with h | h
      · have := evaluationZeroOfDivisor (v := ![(1 : ℚ), 0]) (by simp) h
        rw [hG, firstAxisCoefficient hd.le] at this
        exact hlead this
      · have := evaluationZeroOfDivisor (v := ![(1 : ℚ), 0]) (by simp) h
        simp at this
    have hSquarefreeIdentity : Squarefree G := homogenizedSquarefree hd hirr
    have hSqrtEqMulNonneg : Squarefree (G * X 0) :=
      squarefree_mul_iff.mpr ⟨(hClosedBallMembership.irreducible.isRelPrime_iff_not_dvd.mpr hG0Impl).symm, hSquarefreeIdentity, hClosedBallMembership.squarefree⟩
    exact squarefree_mul_iff.mpr ⟨(hX1.irreducible.isRelPrime_iff_not_dvd.mpr hG1Impl).symm, hSqrtEqMulNonneg, hX1.squarefree⟩
  · have h := homogenizedMass d f
    unfold formMass at h ⊢
    unfold augmentedHomogenization
    simp only [support_mul_X, Finset.sum_map, addRightEmbedding_apply, coeff_mul_X]
    exact h
end Arithmetic.Roth
end

/- P.M62998 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.DepLam
   直接导入 P.M96165、P.M17470。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
section Degrees
variable {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι → ℕ} {naturalInProof_37 : ι' → ℕ} {K : Type} [CommRing K]
/-- 将带权次数展开为支集上有限求和。 原名 w439130.v447140.w412098。-/
theorem expandWeightSupport (ω : ι → ℝ) (a : ProjH dep) :
    idlEqP p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * natBd p v) := by
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
/-- 逐项增大非负权不减小加权次数。 原名 w439130.v447140.w349893。-/
theorem weightMono {ν ω ω' : ι → ℝ} (hν : ∀ l, 0 ≤ ν l) (h : ∀ l, ν l = 0 → ω l ≤ ω' l)
    {a : ProjH dep} (ha : idlEqP p ν a = 0) : idlEqP p ω a ≤ idlEqP p ω' a := by
  rw [expandWeightSupport] at ha
  rw [expandWeightSupport, expandWeightSupport]
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun v _ =>
    mul_nonneg (Nat.cast_nonneg (a v)) (mul_nonneg (hν v.1.1) (valPos16 (p := p) v).le)).1 ha
  refine Finset.sum_le_sum fun v hvAux => ?_
  have hav : (0 : ℝ) < a v := Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hvAux))
  have h0 : ν v.1.1 = 0 := by
    rcases mul_eq_zero.1 (hz v hvAux) with h1 | h1
    · exact absurd h1 hav.ne'
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact h2
      · exact absurd h2 (valPos16 (p := p) v).ne'
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h _ h0) (valPos16 (p := p) v).le) hav.le
/-- 将所有权重共有的标量提出求和。 原名 w439130.v447140.w625944。-/
theorem scaleWeights (c : ℝ) (ω : ι → ℝ) (a : ProjH dep) : idlEqP p (fun l => c * ω l) a = c * idlEqP p ω a := by
  rw [expandWeightSupport, expandWeightSupport, Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring
/-- 把加权次数上界转成相应子模隶属条件。 原名 w439130.v447140.w312868。-/
theorem includeWeightedSubmodule {ω : ι → ℝ} {v : inrE dep} {γ : ℝ} (h : ω v.1.1 * natBd p v ≤ γ) :
    (X v : psIdl K dep) ∈ smDep p dep K ω γ :=
  depIffSupp.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    rw [this, idlEqP, Finsupp.weight_single, one_smul]
    exact h
/-- 对带有额外限制的子模验证相应包含关系。 原名 w439130.v447140.w624497。-/
theorem includeFilteredSubmodule {ω : ι → ℝ} {v : inrE dep} {γ : ℝ} (h : γ ≤ ω v.1.1 * natBd p v) :
    (X v : psIdl K dep) ∈ smDep3 p dep K ω γ :=
  depIffSupp3.2 fun a ha => by
    have : a = Finsupp.single v 1 := by
      classical
      exact Finset.mem_singleton.1 (support_monomial_subset ha)
    rw [this, idlEqP, Finsupp.weight_single, one_smul]
    exact h
/-- 以各变量的次数界控制代入后多项式的滤过层。 原名 w439130.v447140.w206469。-/
theorem evaluateInLayer {ω : ι → ℝ} {ω' : ι' → ℝ} {g : inrE dep → psIdl K naturalInProof_37}
    (hg : ∀ v, g v ∈ smDep p naturalInProof_37 K ω' (ω v.1.1 * natBd p v)) {Q : psIdl K dep} {γ : ℝ}
    (hQ : Q ∈ smDep p dep K ω γ) : aeval g Q ∈ smDep p naturalInProof_37 K ω' γ := by
  classical
  have hprodImpl : ∀ (a : ProjH dep) (s : Finset (inrE dep)),
      ∏ v ∈ s, g v ^ a v ∈ smDep p naturalInProof_37 K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * natBd p v)) := by
    intro a s
    induction s using Finset.induction_on with
    | empty => simpa using powDep (Submodule.zero_mem (smDep p naturalInProof_37 K ω' 0)) 0
    | insert v s hvAux ih =>
      rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
      exact mulDep (powDep (hg v) (a v)) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (depIffSupp.2 fun b hb => ?_)
  rw [Finsupp.prod] at hb
  exact (depIffSupp.1 (hprodImpl a a.support) b hb).trans
    ((expandWeightSupport ω a).symm.trans_le (depIffSupp.1 hQ a ha))
/-- 证明代入过程保留额外的支集限制。 原名 w439130.v447140.w134465。-/
theorem evaluateInRestrictedLayer {ω : ι → ℝ} {ω' : ι' → ℝ} {g : inrE dep → psIdl K naturalInProof_37}
    (hg : ∀ v, g v ∈ smDep3 p naturalInProof_37 K ω' (ω v.1.1 * natBd p v)) {Q : psIdl K dep} {γ : ℝ}
    (hQ : Q ∈ smDep3 p dep K ω γ) : aeval g Q ∈ smDep3 p naturalInProof_37 K ω' γ := by
  classical
  have hprodImpl : ∀ (a : ProjH dep) (s : Finset (inrE dep)),
      ∏ v ∈ s, g v ^ a v ∈ smDep3 p naturalInProof_37 K ω' (∑ v ∈ s, (a v : ℝ) * (ω v.1.1 * natBd p v)) := by
    intro a s
    induction s using Finset.induction_on with
    | empty => simpa using powDep5 (Submodule.zero_mem (smDep3 p naturalInProof_37 K ω' 0)) 0
    | insert v s hvAux ih =>
      rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
      exact mulDep4 (powDep5 (hg v) (a v)) ih
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (depIffSupp3.2 fun b hb => ?_)
  rw [Finsupp.prod] at hb
  exact (depIffSupp3.1 hQ a ha).trans
    ((expandWeightSupport ω a).trans_le (depIffSupp3.1 (hprodImpl a a.support) b hb))
/-- 重排素数幂以比较相邻两层的指标。 原名 w439130.v447140.w181729。-/
theorem normalizeLayerPower {n : ℕ} (ω : Option (Fin 3) → ℝ) (a : ProjH fun _ : Option (Fin 3) => n) :
    idlEqP p ω a = ω none * ((domDeg p a none : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 0) * ((domDeg p a (some 0) : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 1) * ((domDeg p a (some 1) : ℝ) * p / (p : ℝ) ^ n)
      + ω (some 2) * ((domDeg p a (some 2) : ℝ) * p / (p : ℝ) ^ n) := by
  rw [depE, Fintype.sum_option, Fin.sum_univ_three]
  ring
end Degrees
section Relation
/-- 按二元式的次数设置变量标签权重。 原名 w439130.v447140.w113915。-/
def formSlotWeights (d R : ℕ) : ValueVariables R → ℕ := fun l =>
  if l = Sum.inl 2 then d else if l = Sum.inl 0 ∨ l = Sum.inl 1 then 1 else 0
/-- 把原始三个坐标与新增指标区分开。 原名 w439130.v447140.w838873。-/
def originalSlotIndicator (R : ℕ) : ValueVariables R → ℕ := fun l =>
  if l = Sum.inl 0 ∨ l = Sum.inl 1 ∨ l = Sum.inl 2 then 0 else 1
/-- 分解原始坐标的三种情形。 原名 w439130.v447140.w104831。-/
theorem classifySlots {R : ℕ} {l : ValueVariables R} (h : (originalSlotIndicator R l : ℝ) = 0) :
    l = Sum.inl 0 ∨ l = Sum.inl 1 ∨ l = Sum.inl 2 := by
  by_contra hc
  simp only [originalSlotIndicator, if_neg hc] at h
  norm_num at h
/-- 变量重命名在权重匹配时保持加权齐次性。 原名 w439130.v447140.w598180。-/
theorem homogeneousRenaming {R c e : ℕ} (w : ValueVariables R → ℕ)
    (hxy : ∀ i, w (originalIndex R i) = c) {F : MvPolynomial (Fin 2) ℤ}
    (hF : IsWeightedHomogeneous (fun _ => c) F e) : IsWeightedHomogeneous w (rename (originalIndex R) F) e := by
  classical
  have hinj : Function.Injective (originalIndex R) := fun i j h => by
    simp only [originalIndex, Sum.inl.injEq, Fin.castSucc_inj] at h
    exact h
  intro b hb
  have hb' : b ∈ (rename (originalIndex R) F).support := mem_support_iff.2 hb
  rw [support_rename_of_injective hinj, Finset.mem_image] at hb'
  obtain ⟨a, ha, rfl⟩ := hb'
  rw [Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (fun b => zero_smul ℕ (w b)) (fun b m₁ m₂ => add_smul m₁ m₂ (w b)),
    ← hF (mem_support_iff.1 ha), Finsupp.weight_apply]
  exact Finsupp.sum_congr fun i _ => by rw [hxy i]
/-- 根据各个坐标的权重核对关系式的加权齐次性。 原名 w439130.v447140.w558937。-/
theorem homogenizeRelation {R c e : ℕ} (w : ValueVariables R → ℕ) (hm : w (Sum.inl 2) = e)
    (hxy : ∀ i, w (originalIndex R i) = c) {F : MvPolynomial (Fin 2) ℤ}
    (hF : IsWeightedHomogeneous (fun _ => c) F e) :
    IsWeightedHomogeneous w (valueRelations F R (Sum.inl 0)) e := by
  have h0 : valueRelations F R (Sum.inl 0) = X (Sum.inl 2) - rename (originalIndex R) F := rfl
  rw [h0]
  have hX : IsWeightedHomogeneous w (X (Sum.inl 2) : MvPolynomial (ValueVariables R) ℤ) e := by
    rw [← hm]
    exact isWeightedHomogeneous_X ℤ w _
  exact hX.sub (homogeneousRenaming w hxy hF)
/-- 同时计算一个单项式在两套权重下的次数。 原名 w439130.v447140.w744149。-/
theorem twoWeightsOfExponent {p : ℕ} [Fact p.Prime] {n d R j : ℕ} {F : MvPolynomial (Fin 2) ℤ}
    (hF : F.IsHomogeneous d) (hj : j < n) {a : ProjH fun _ : ValueVariables R => n}
    (ha : a ∈ ((specializeCarrier p n R F (Sum.inl 0)).coeff j).support) :
    idlEqP p (fun l => (formSlotWeights d R l : ℝ)) a = (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ∧
      idlEqP p (fun l => (originalSlotIndicator R l : ℝ)) a = 0 := by
  have hx : ∀ i, formSlotWeights d R (originalIndex R i) = 1 := by
    intro i
    fin_cases i <;> simp [formSlotWeights, originalIndex]
  have hx0 : ∀ i, originalSlotIndicator R (originalIndex R i) = 0 := by
    intro i
    fin_cases i <;> simp [originalSlotIndicator, originalIndex]
  have hF0 : IsWeightedHomogeneous (fun _ => (0 : ℕ)) F 0 := fun b _ => by
    simp [Finsupp.weight_apply, Finsupp.sum]
  have h1 := weightedSupportCriterion p (ValueVariables R) (formSlotWeights d R) n d j (valueRelations F R (Sum.inl 0))
    (homogenizeRelation (formSlotWeights d R) (by simp [formSlotWeights]) hx hF) hj
  have h2 := weightedSupportCriterion p (ValueVariables R) (originalSlotIndicator R) n 0 j (valueRelations F R (Sum.inl 0))
    (homogenizeRelation (originalSlotIndicator R) (by simp [originalSlotIndicator]) hx0 hF0) hj
  refine ⟨depIffSupp2.1 h1 a ha, ?_⟩
  have := depIffSupp2.1 h2 a ha
  simpa using this
end Relation
set_option maxHeartbeats 1000000 in
/-- 合并权重计算与子模包含，推出提升后的次数限制。 原名 w439130.v447140.w654091。-/
theorem proveLiftedWeightCondition : LiftedWeightCondition := by
  classical
  intro p _ n d t R F Q E lam s M τ hd hF hlam hM hInlEqBy hYIdentity_3 hInrIdentity_2 hQ
  obtain ⟨algebraMapInProof_155, hg⟩ := Submodule.mem_inf.1 hQ
  obtain ⟨hE, hmgImpl⟩ := Submodule.mem_inf.1 algebraMapInProof_155
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  -- 把权函数按新增坐标与原坐标展开。数值确定后，三个过滤条件可分别检验。
  obtain ⟨hw0, hw1, hw2Impl, hPowIdentity_11⟩ : enlargedCoordinateWeights d none = d ∧ enlargedCoordinateWeights d (some 0) = 1 ∧ enlargedCoordinateWeights d (some 1) = 1 ∧
      enlargedCoordinateWeights d (some 2) = d := by simp [enlargedCoordinateWeights]
  obtain ⟨hm0, hm1, hm2Impl, hMBound⟩ : twoSlotWeight none = 1 ∧ twoSlotWeight (some 0) = 0 ∧ twoSlotWeight (some 1) = 0 ∧
      twoSlotWeight (some 2) = 1 := by simp [twoSlotWeight]
  obtain ⟨hg0, hg1, hg2, hg3⟩ : newCoordinateWeight none = 1 ∧ newCoordinateWeight (some 0) = 0 ∧ newCoordinateWeight (some 1) = 0 ∧
      newCoordinateWeight (some 2) = 0 := by simp [newCoordinateWeight]
  have hr0 : (formSlotWeights d R (Sum.inl 0) : ℝ) = 1 := by simp [formSlotWeights]
  have hr1 : (formSlotWeights d R (Sum.inl 1) : ℝ) = 1 := by simp [formSlotWeights]
  have hr2Impl : (formSlotWeights d R (Sum.inl 2) : ℝ) = d := by simp [formSlotWeights]
  have hrestImpl : ∀ l, (0 : ℝ) ≤ originalSlotIndicator R l := fun l => Nat.cast_nonneg _
  have hx0 : extendOriginalIndex R 0 = Sum.inl 0 := rfl
  have hx1 : extendOriginalIndex R 1 = Sum.inl 1 := rfl
  have hx2 : extendOriginalIndex R 2 = Sum.inl 2 := rfl
  have hmonImpl : ∀ a ∈ Q.support, ∃ Tn powerSeries T1 T2Impl : ℝ, 0 ≤ Tn ∧ 0 ≤ powerSeries ∧ 0 ≤ T1 ∧ 0 ≤ T2Impl ∧
      E = d * Tn + powerSeries + T1 + d * T2Impl ∧ (t : ℝ) ≤ Tn + T2Impl ∧ Tn < 1 ∧
      ∀ ω : Option (Fin 3) → ℝ, idlEqP p ω a = ω none * Tn + ω (some 0) * powerSeries + ω (some 1) * T1 + ω (some 2) * T2Impl := by
    intro a ha
    have hT : ∀ ω : Option (Fin 3) → ℝ, _ := fun ω => normalizeLayerPower (p := p) ω a
    have h1 := depIffSupp2.1 hE a ha
    have h2 := depIffSupp3.1 hmgImpl a ha
    have h3 := depIffSupp4.1 hg a ha
    rw [hT, hw0, hw1, hw2Impl, hPowIdentity_11] at h1
    rw [hT, hm0, hm1, hm2Impl, hMBound] at h2
    rw [hT, hg0, hg1, hg2, hg3] at h3
    refine ⟨_, _, _, _, by positivity, by positivity, by positivity, by positivity, by linarith, by linarith,
      by linarith, hT⟩
  have hrel : ∀ (j : ℕ) (hj : j < n) (a : ProjH fun _ : ValueVariables R => n),
      a ∈ ((specializeCarrier p n R F (Sum.inl 0)).coeff j).support →
      idlEqP p (fun l => (formSlotWeights d R l : ℝ)) a = (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n ∧
        idlEqP p (fun l => (originalSlotIndicator R l : ℝ)) a = 0 :=
    fun j hj a ha => twoWeightsOfExponent hF hj ha
  rw [optionalSubstitution]
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  ·
    -- 将每个支集单项式的权界传到代入后的多项式，再按坐标类型讨论。
    refine evaluateInLayer (ω := enlargedCoordinateWeights d) ?_ (depIffSupp.2 fun a ha => (depIffSupp2.1 hE a ha).le)
    rintro ⟨⟨_ | i, j⟩, hj⟩
    · refine depIffSupp.2 fun a ha => ?_
      obtain ⟨h1, h2⟩ := hrel j hj a ha
      have hle := weightMono (ω := 1) (ω' := fun l => (formSlotWeights d R l : ℝ)) hrestImpl
        (fun l hl => by
          rcases classifySlots hl with rfl | rfl | rfl
          · rw [hr0]; rfl
          · rw [hr1]; rfl
          · rw [hr2Impl]; exact hd') h2
      rw [h1] at hle
      refine hle.trans (le_of_eq ?_)
      show (d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n = enlargedCoordinateWeights d none * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
      rw [hw0]
      ring
    · refine includeWeightedSubmodule (mul_le_mul_of_nonneg_right ?_ (valPos16 _).le)
      show (1 : ℝ) ≤ enlargedCoordinateWeights d (some i)
      have a2 : (1 : ℝ) ≤ enlargedCoordinateWeights d (some 2) := by rw [hPowIdentity_11]; exact hd'
      fin_cases i <;> first | exact hw1.ge | exact hw2Impl.ge | exact a2
  ·
    refine evaluateInLayer (ω := fun l => (1 + s) * lam * enlargedCoordinateWeights d l - lam * ((1 + s) * d - M) * twoSlotWeight l +
      lam * ((1 + s) * d - M) * newCoordinateWeight l) ?_ (depIffSupp.2 fun a ha => ?_)
    · rintro ⟨⟨_ | i, j⟩, hj⟩
      · refine depIffSupp.2 fun a ha => ?_
        obtain ⟨h1, h2⟩ := hrel j hj a ha
        have hle := weightMono (ω := τ) (ω' := fun l => (1 + s) * lam * (formSlotWeights d R l : ℝ)) hrestImpl
          (fun l hl => by
            rcases classifySlots hl with rfl | rfl | rfl
            · rw [hr0, mul_one]; exact hInlEqBy
            · rw [hr1, mul_one]; exact hYIdentity_3
            · rw [hr2Impl]; nlinarith) h2
        rw [scaleWeights, h1] at hle
        refine hle.trans (le_of_eq ?_)
        show (1 + s) * lam * ((d : ℝ) * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) =
          ((1 + s) * lam * enlargedCoordinateWeights d none - lam * ((1 + s) * d - M) * twoSlotWeight none +
            lam * ((1 + s) * d - M) * newCoordinateWeight none) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)
        rw [hw0, hm0, hg0]
        ring
      · refine includeWeightedSubmodule (mul_le_mul_of_nonneg_right ?_ (valPos16 _).le)
        show τ (extendOriginalIndex R i) ≤ (1 + s) * lam * enlargedCoordinateWeights d (some i) - lam * ((1 + s) * d - M) * twoSlotWeight (some i) +
            lam * ((1 + s) * d - M) * newCoordinateWeight (some i)
        have b0Impl : τ (extendOriginalIndex R 0) ≤ (1 + s) * lam * enlargedCoordinateWeights d (some 0) - lam * ((1 + s) * d - M) * twoSlotWeight (some 0) +
            lam * ((1 + s) * d - M) * newCoordinateWeight (some 0) := by rw [hx0, hw1, hm1, hg1]; linarith
        have b1A : τ (extendOriginalIndex R 1) ≤ (1 + s) * lam * enlargedCoordinateWeights d (some 1) - lam * ((1 + s) * d - M) * twoSlotWeight (some 1) +
            lam * ((1 + s) * d - M) * newCoordinateWeight (some 1) := by rw [hx1, hw2Impl, hm2Impl, hg2]; linarith
        have b2A : τ (extendOriginalIndex R 2) ≤ (1 + s) * lam * enlargedCoordinateWeights d (some 2) - lam * ((1 + s) * d - M) * twoSlotWeight (some 2) +
            lam * ((1 + s) * d - M) * newCoordinateWeight (some 2) := by rw [hx2, hPowIdentity_11, hMBound, hg3]; linarith
        fin_cases i <;> first | exact b0Impl | exact b1A | exact b2A
    · obtain ⟨Tn, powerSeries, T1, T2Impl, hTn, hT0Impl, coefficientNormInProof, hT2Impl, hEqImpl, ht, h1, hT⟩ := hmonImpl a ha
      rw [hT]
      simp only [hw0, hw1, hw2Impl, hPowIdentity_11, hm0, hm1, hm2Impl, hMBound, hg0, hg1, hg2, hg3]
      have hc : 0 ≤ lam * ((1 + s) * d - M) := mul_nonneg hlam (by linarith)
      have hc2Impl : 0 ≤ T2Impl - ((t : ℝ) - 1) := by linarith
      subst hEqImpl
      nlinarith [mul_nonneg hc hc2Impl]
  ·
    refine evaluateInRestrictedLayer (ω := fun l => twoSlotWeight l - newCoordinateWeight l) ?_ (depIffSupp3.2 fun a ha => ?_)
    · rintro ⟨⟨_ | i, j⟩, hj⟩
      · refine depIffSupp3.2 fun a _ => ?_
        show (twoSlotWeight none - newCoordinateWeight none) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) ≤ _
        rw [hm0, hg0, sub_self, zero_mul]
        exact degNonneg (fun l => by unfold thirdVariableWeight; split_ifs <;> norm_num) a
      · refine includeFilteredSubmodule (mul_le_mul_of_nonneg_right ?_ (valPos16 _).le)
        show twoSlotWeight (some i) - newCoordinateWeight (some i) ≤ thirdVariableWeight R (extendOriginalIndex R i)
        have c0 : twoSlotWeight (some 0) - newCoordinateWeight (some 0) ≤ thirdVariableWeight R (extendOriginalIndex R 0) := by rw [hx0, hm1, hg1]; simp [thirdVariableWeight]
        have c1 : twoSlotWeight (some 1) - newCoordinateWeight (some 1) ≤ thirdVariableWeight R (extendOriginalIndex R 1) := by rw [hx1, hm2Impl, hg2]; simp [thirdVariableWeight]
        have c2 : twoSlotWeight (some 2) - newCoordinateWeight (some 2) ≤ thirdVariableWeight R (extendOriginalIndex R 2) := by rw [hx2, hMBound, hg3]; simp [thirdVariableWeight]
        fin_cases i <;> first | exact c0 | exact c1 | exact c2
    · obtain ⟨Tn, powerSeries, T1, T2Impl, hTn, hT0Impl, coefficientNormInProof, hT2Impl, hEqImpl, ht, h1, hT⟩ := hmonImpl a ha
      rw [hT]
      simp only [hm0, hm1, hm2Impl, hMBound, hg0, hg1, hg2, hg3]
      linarith
end Arithmetic.Roth
end
end

/- P.M78530 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.HbasisInrRoth
   直接导入 P.M25128、P.M45959、P.M81211、P.M08473。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 比较参数变化前后生成子模的包含关系。 原名 w439130.v447140.w867012。-/
private theorem compareGeneratingSubmodules {ι κ : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n k k' : ℕ}
    (r : Pt p κ (psIdl K fun _ : ι => n)) (h : k ≤ k') : sm15 p K n k r ≤ sm15 p K n k' r := by
  unfold sm15
  refine Submodule.map_mono (inf_le_inf_left _ fun Q hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans ?_)
  exact_mod_cast h
/-- 对不同层的多项式子模使用包含关系。 原名 w439130.v447140.w135669。-/
private theorem compareLayerSubmodules {ι : Type} {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}
    {γ γ' : ℝ} (h : γ ≤ γ') : smDep p dep K ω γ ≤ smDep p dep K ω γ' :=
  fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 将两项子模的包含关系传给乘积。 原名 w439130.v447140.w398150。-/
private theorem productMembership {A : Type} [CommSemiring A] {R : Type} [Semiring R] [Algebra A R]
    {M M' N N' : Submodule A R} (hM : M ≤ M') (hN : N ≤ N') {x : R} (hx : x ∈ M * N) : x ∈ M' * N' :=
  have h : M * N ≤ M' * N' := mul_le_mul' hM hN
  h hx
/-- 核对分组整数点满足全部多项式关系。 原名 w439130.v447140.w166259。-/
private theorem evaluationAtGroupedPoint (hMin : axisDivisibility) (hRootInProof_3 : exceptionalDivisor) (stepsInProof : truncatedExponentBound) (cardCondition_61 : multiplicityGroups)
    {d r : ℕ} {F : MvPolynomial (Fin 2) ℤ} {x y : ℤ} (hF : F.IsHomogeneous d) (hr : 2 ≤ r) (hy : 0 < y)
    (hxy : IsCoprime x y) (hm : evalPair F x y ≠ 0) (ha₀ : evalPair F 1 0 ≠ 0) (j : RelationIndex (r ^ 2 + 1)) :
    eval (encodedPoint r F x y) (valueRelations F (r ^ 2 + 1) j) = 0 := by
  rcases j with j | j
  · fin_cases j
    · show eval (encodedPoint r F x y) (X (Sum.inl 2) - rename (originalIndex (r ^ 2 + 1)) F) = 0
      rw [map_sub, eval_X, eval_rename]
      have hz : encodedPoint r F x y ∘ originalIndex (r ^ 2 + 1) = ![x, y] := by
        funext i
        fin_cases i <;> rfl
      rw [hz]
      exact sub_self (evalPair F x y)
    · show eval (encodedPoint r F x y) (X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4)) = 0
      rw [map_sub, map_mul, eval_X, eval_X, eval_X]
      have hs := (hRootInProof_3 (evalPair F 1 0) y (evalPair F x y) ha₀ hy.ne' hm
        fun l k hl h1 h2 => hMin d F x y l k hF hxy hl h1 h2).1
      show y - (residualCoordinate (evalPair F 1 0) y (evalPair F x y) : ℤ) * (commonValuationPart (evalPair F 1 0) y (evalPair F x y) : ℤ) = 0
      rw [← Nat.cast_mul, hs, Int.natAbs_of_nonneg hy.le, sub_self]
  · show eval (encodedPoint r F x y) (X (Sum.inl 2) - X (Sum.inr (j, 0)) ^ (j : ℕ) * X (Sum.inr (j, 1))) = 0
    rw [map_sub, map_mul, map_pow, eval_X, eval_X, eval_X]
    have hd := (cardCondition_61 stepsInProof r (evalPair F 1 0) y (evalPair F x y) hr hm).1 j
    have hd' : ((bucketBase r j (evalPair F 1 0) y (evalPair F x y) : ℤ) ^ (j : ℕ)) ∣ evalPair F x y := by
      rw [← Nat.cast_pow]
      exact Int.natCast_dvd.2 hd
    show evalPair F x y - (bucketBase r j (evalPair F 1 0) y (evalPair F x y) : ℤ) ^ (j : ℕ) *
      (evalPair F x y / (bucketBase r j (evalPair F 1 0) y (evalPair F x y) : ℤ) ^ (j : ℕ)) = 0
    rw [Int.mul_ediv_cancel' hd', sub_self]
/-- 非零整系数多项式的系数范数至少为一。 原名 w439130.v447140.w981920。-/
private theorem massAtLeastOne {F : MvPolynomial (Fin 2) ℤ} (hF : F ≠ 0) : 1 ≤ formMass F := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hF
  have h1 : (1 : ℝ) ≤ |(F.coeff m : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hm
  exact h1.trans (Finset.single_le_sum (f := fun m => |(F.coeff m : ℝ)|) (fun _ _ => abs_nonneg _)
    (mem_support_iff.2 hm))
set_option maxHeartbeats 1000000 in
/-- 将代数见证、基的控制和取值界合并为二阶参数判据。 原名 w439130.v447140.w071941。-/
theorem proveQuadraticTransfer : quadraticTransfer := by
  intro hBad hbasisInr hS hY hE hZImpl supportRenameOfInjective stepsInProof hRootInProof_3 cardCondition_61 hMin d k r ν e h hd hν h5 h8Impl hr aevalCoeff_5 he F hF ha₀
  have hW : Roth.wt 1 1 = 1 := by
    funext i
    fin_cases i <;> rfl
  -- 普通齐次式的两项权均为一。先把它视为加权齐次式，取得控制坏素数的 D。
  have dataLam : WeightedFormHyp 1 1 d F := ⟨one_pos, le_rfl, Nat.coprime_one_left 1, by omega, hW ▸ hF.1, hF.2, Or.inl ⟨rfl, rfl⟩⟩
  obtain ⟨D, hD0, hDl, hCastSuccIdentity⟩ := hBad 1 1 d F dataLam
  refine ⟨D, hD0, ?_, ?_⟩
  · have hF0 : F ≠ 0 := by
      rintro rfl
      exact ha₀ (by simp [evalPair])
    have hL1Impl := massAtLeastOne hF0
    have hL0Impl : 0 ≤ Real.log (formMass F) := Real.log_nonneg hL1Impl
    rw [max_eq_right hL1Impl] at hDl
    have hKBound_2 : ((8 * d * (d + 1) : ℕ) : ℝ) ≤ k := by exact_mod_cast h8Impl
    push_cast at hKBound_2
    have hd0Impl : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    refine hDl.trans ?_
    nlinarith [mul_le_mul_of_nonneg_right hKBound_2 (by linarith : (0 : ℝ) ≤ 1 + Real.log (formMass F)), mul_nonneg hd0Impl hL0Impl,
      mul_nonneg (mul_nonneg hd0Impl hd0Impl) hL0Impl]
  intro x y hx hy hxy hm p hpf hkp hpd lam s M τ hlam hs hM hMdImpl hτ inlInProof_57 hτ1 hτ2
  have hzeroZMOD : (d + ν + 2) ^ 3 + e ≤ k := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) aevalCoeff_5
  have hKBound_3 : (d + ν + 2) ^ 3 ≤ k := by omega
  have hAddEqHzeroZMOD : (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ≤ k := by exact_mod_cast hzeroZMOD
  have hPBound : (d + ν + 2) ^ 5 < p := lt_of_le_of_lt h5 hkp
  have hdpImpl : d < p := by nlinarith
  have hpD : ¬ (p : ℤ) ∣ D := fun h' => hpd (dvd_mul_of_dvd_right h' _)
  have hpmImpl : ¬ (p : ℤ) ∣ x * y * evalPair F x y := fun h' => hpd (dvd_mul_of_dvd_left h' _)
  -- 在不整除 D 的大素数处取二元式的局部见证，再把实数权界放宽到整数尺度。
  obtain ⟨E, B, hE0, hB, hMvPolynomialIdentity_6, hFinrankIdentity_5, hEvalIdentity_10⟩ :=
    hbasisInr p d ν F x y hF (by omega) (by omega) hPBound (hCastSuccIdentity p hpf hpD hdpImpl) hpmImpl
  have hBoundedDegreeMemUniv : E ≤ (((d + ν + 2) ^ 3 : ℕ) : ℝ) + e := by
    push_cast
    linarith
  have naturalInProof_42 : E ≤ (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) := by
    push_cast at hBoundedDegreeMemUniv ⊢
    linarith
  -- 把局部见证提升到较大的指标集，依次取出次数、支集和第三类变量的限制。
  obtain ⟨P, hP, hR⟩ := hS p 2 d ((d + ν + 2) ^ 3 + e) ν (r ^ 2 + 1) F _ E lam s M τ (by norm_num) (by omega) hF.1 hMvPolynomialIdentity_6
    naturalInProof_42 hFinrankIdentity_5 hlam hs hM hMdImpl hτ inlInProof_57 hτ1 hτ2
  obtain ⟨hP', hSubringGtMvPolynomial⟩ := Submodule.mem_inf.1 hP
  obtain ⟨hP1, hSubmoduleMemInf⟩ := Submodule.mem_inf.1 hP'
  have coneInProof_46 : P ∈ smDep p (fun _ : ValueVariables (r ^ 2 + 1) => 2) (ResGeo.PFC p) 1 (k : ℝ) := compareLayerSubmodules hAddEqHzeroZMOD hP1
  have hPMemSubmoduleDep : P ∈ smDep p (fun _ : ValueVariables (r ^ 2 + 1) => 2) (ResGeo.PFC p) τ
      (lam * ((1 + s) * ((((d + ν + 2) ^ 3 : ℕ) : ℝ) + e) - ((ν : ℝ) - 1) * ((1 + s) * d - M))) :=
    compareLayerSubmodules (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (mul_le_mul_of_nonneg_left hBoundedDegreeMemUniv (by linarith)) _) hlam) hSubmoduleMemInf
  have hPowIdentity_400 : liftCarrierVariables p 2 (r ^ 2 + 1) (grpOver p (commonDepth 2) (ResGeo.PFC p) (X 1) ^ ((d + ν + 2) ^ 3) * B) - P ∈
      sm15 p (ResGeo.PFC p) 2 k (specializeCarrier p 2 (r ^ 2 + 1) F) *
        smDep p (fun _ : ValueVariables (r ^ 2 + 1) => 2) (ResGeo.PFC p) 1 k :=
    productMembership (compareGeneratingSubmodules _ hzeroZMOD) (compareLayerSubmodules hAddEqHzeroZMOD) hR
  have topInProof_63 : liftCarrierVariables p 2 (r ^ 2 + 1) B ∈
      smDep p (fun _ : ValueVariables (r ^ 2 + 1) => 2) (ResGeo.PFC p) 1 ((k - (d + ν + 2) ^ 3 : ℕ) : ℝ) := by
    have hle : E - (((d + ν + 2) ^ 3 : ℕ) : ℝ) ≤ ((k - (d + ν + 2) ^ 3 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hKBound_3]
      push_cast at hBoundedDegreeMemUniv hAddEqHzeroZMOD ⊢
      linarith
    exact SigDep.renameSmDep (φ := originalIndex (r ^ 2 + 1)) (fun _ => rfl) (compareLayerSubmodules hle hB)
  have minimalPeriodInProof : P ∈ (Submodule.span (ResGeo.PFC p)
      {grpOver p _ _ (MvPolynomial.map (Int.castRingHom _)
        (X (Sum.inl 3) : MvPolynomial (ValueVariables (r ^ 2 + 1)) ℤ)) ^ ((d + ν + 2) ^ 3)} ⊔
        sm15 p (ResGeo.PFC p) 2 k (specializeCarrier p 2 (r ^ 2 + 1) F)) *
          smDep p (fun _ : ValueVariables (r ^ 2 + 1) => 2) (ResGeo.PFC p) 1 k := by
    have h1 := hY p 2 k (r ^ 2 + 1) ((d + ν + 2) ^ 3) F _ (by norm_num) hKBound_3 topInProof_63
    rw [← embedSecondPower (by norm_num : 1 ≤ 2)] at h1
    have h2 := sub_mem h1 (productMembership le_sup_right le_rfl hPowIdentity_400)
    rwa [sub_sub_cancel] at h2
  have hg : ((ν - 2 : ℕ) : ℝ) + 1 = (ν : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have boundedDegree_141 : P ∈ smDep p (fun _ : ValueVariables (r ^ 2 + 1) => 2) (ResGeo.PFC p) 1
        (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ⊓
      smDep3 p (fun _ : ValueVariables (r ^ 2 + 1) => 2) (ResGeo.PFC p) (thirdVariableWeight (r ^ 2 + 1)) (((ν - 2 : ℕ) : ℝ) + 1) := by
    rw [hg]
    exact Submodule.mem_inf.2 ⟨hP1, hSubringGtMvPolynomial⟩
  have maxInProof_112 : ∀ j : Fin (r ^ 2 + 1), ((j : ℕ) + 1 : ℝ) * (((d + ν + 2) ^ 3 + e : ℕ) : ℝ) ≤ k := by
    intro j
    have : ((j : ℕ) + 1) * ((d + ν + 2) ^ 3 + e) ≤ k := le_trans (Nat.mul_le_mul_right _ j.isLt) aevalCoeff_5
    exact_mod_cast this
  -- 在分组后的整数点核对求值等式，借变量重命名保留非零性。
  have hrel := evaluationAtGroupedPoint hMin hRootInProof_3 stepsInProof cardCondition_61 hF.1 hr hy hxy hm ha₀
  have hz := hZImpl p 2 k (r ^ 2 + 1) F (encodedPoint r F x y) _ (by norm_num) hrel hPowIdentity_400
  rw [map_sub, supportRenameOfInjective p 2 r F x y, sub_eq_zero] at hz
  refine ⟨P, Submodule.mem_sup_left ?_, hz ▸ hEvalIdentity_10⟩
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨coneInProof_46, hPMemSubmoduleDep⟩,
    (Submodule.mem_iInf _).2 (Sum.forall.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun j => ?_⟩)⟩)
  · exact productMembership le_sup_left le_rfl minimalPeriodInProof
  · have hU : grpOver p (fun _ : ValueVariables (r ^ 2 + 1) => 2) (ResGeo.PFC p)
        (MvPolynomial.map (Int.castRingHom _) (groupGenerators (r ^ 2 + 1) 0 (Sum.inl 1))) ^
          generatorPowers (r ^ 2 + 1) (2 - 1) ((d + ν + 2) ^ 3) (3 * h) ν 0 (Sum.inl 1) = 1 := pow_zero _
    have h1 := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self
      (1 : psIdl (ResGeo.PFC p) fun _ : ValueVariables (r ^ 2 + 1) => 2)) coneInProof_46
    rw [one_mul] at h1
    simp only [hU]
    exact productMembership (le_sup_left.trans le_sup_left) le_rfl h1
  · exact productMembership le_sup_left le_rfl (hE p 2 k (r ^ 2 + 1) F (ν - 2) j _ P (by norm_num) (maxInProof_112 j) boundedDegree_141)
end Arithmetic.Roth
end
end

/- P.M87136 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.ToAffinePoint
   直接导入 P.M64716、P.M93850。-/
section
noncomputable section
namespace Arithmetic.Roth
open APF APF.PPM.WCP MvPolynomial
/-- 有限支集对应的基向量给出限制支集子模的维数。 原名 w439130.v447140.w128402。-/
theorem dimensionOfRestrictedSupport {K : Type} [Field K] {σ : Type} (s : Set (σ →₀ ℕ)) :
    Module.finrank K (restrictSupport K s) = s.ncard :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport K s)
/-- 把单列指数坐标嵌入二元变量中的第一列。 原名 w439130.v447140.w981838。-/
def injectFirstVariable (n : ℕ) (u : inrE (fun _ : Unit => n)) : inrE (commonDepth n) := ⟨(0, u.1.2), u.2⟩
/-- 第一列的指标嵌入是单射。 原名 w439130.v447140.w915837。-/
theorem injectFirstVariableInj (n : ℕ) : Function.Injective (injectFirstVariable n) := by
  rintro ⟨⟨⟨⟩, j⟩, hj⟩ ⟨⟨⟨⟩, j'⟩, hj'⟩ h
  have : j = j' := congrArg (fun v : inrE (commonDepth n) => v.1.2) h
  subst this
  rfl
/-- 展开第一坐标通用 Witt 向量的系数。 原名 w439130.v447140.w864973。-/
theorem firstWittCoefficient {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K] (u : inrE (fun _ : Unit => n)) :
    (aevalId p (commonDepth n) K 0).coeff u.1.2 = X (injectFirstVariable n u) := by
  show (if h : u.1.2 < n then (X ⟨(0, u.1.2), h⟩ : psIdl K (commonDepth n)) else 0) = _
  exact dif_pos u.2
/-- 验证符合阈值要求的单项式属于消失理想。 原名 w439130.v447140.w692619。-/
theorem monomialInVanishingIdeal {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K] {t : ℝ}
    (a : ProjH (commonDepth n)) (ha : t ≤ idlEqP p initialSlotWeight a) :
    monomial a (1 : K) ∈ orderIdeal p K (commonDepth n) n (aevalId p (commonDepth n) K 0) t := by
  classical
  set b : ProjH (fun _ : Unit => n) :=
    Finsupp.comapDomain (injectFirstVariable n) a (fun _ _ _ _ h => injectFirstVariableInj n h) with hBEqMatrix
  set m : ProjH (commonDepth n) := Finsupp.mapDomain (injectFirstVariable n) b with hMEqAdd
  have hm : ∀ u, m (injectFirstVariable n u) = a (injectFirstVariable n u) := fun u => by
    rw [hMEqAdd]
    have h1 : Finsupp.mapDomain (injectFirstVariable n) b (injectFirstVariable n u) = b u := Finsupp.mapDomain_apply_of_injective (injectFirstVariableInj n) b u
    rw [h1, hBEqMatrix]
    rfl
  have hrange : ∀ v : inrE (commonDepth n), v.1.1 = 0 → ∃ u, injectFirstVariable n u = v := fun v hvAux =>
    ⟨⟨((), v.1.2), v.2⟩, Subtype.ext (Prod.ext hvAux.symm rfl)⟩
  have hle : m ≤ a := by
    intro v
    by_cases hvAux : v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v hvAux
      exact (hm u).le
    · have h0 : Finsupp.mapDomain (injectFirstVariable n) b v = 0 := Finsupp.mapDomain_notin_range b v (by
        rintro ⟨u, rfl⟩
        exact hvAux rfl)
      rw [hMEqAdd, h0]
      exact Nat.zero_le _
  have hArithmeticRothIdentity_5 : idlEqP p initialSlotWeight m = idlEqP p 1 b := by
    rw [hMEqAdd]
    simp only [idlEqP, Finsupp.weight_apply]
    exact (Finsupp.sum_mapDomain_index (h := fun (i : inrE (commonDepth n)) (c : ℕ) => c • (initialSlotWeight i.1.1 * natBd p i))
      (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)).trans
      (Finsupp.sum_congr fun u _ => by simp [initialSlotWeight, injectFirstVariable, natBd, commonDepth])
  have hArithmeticRothIdentity_2 : idlEqP p initialSlotWeight (a - m) = 0 := by
    simp only [idlEqP, Finsupp.weight_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hvAux : v.1.1 = 0
    · obtain ⟨u, rfl⟩ := hrange v hvAux
      simp [hm u]
    · simp [initialSlotWeight, hvAux]
  have hb : t ≤ idlEqP p 1 b := by
    have haddImpl : idlEqP p initialSlotWeight ((a - m) + m) = idlEqP p initialSlotWeight (a - m) + idlEqP p initialSlotWeight m := by
      simp only [idlEqP, map_add]
    rw [tsub_add_cancel_of_le hle] at haddImpl
    linarith
  have hgen : monomial m (1 : K) ∈ orderIdeal p K (commonDepth n) n (aevalId p (commonDepth n) K 0) t := by
    apply Ideal.subset_span
    rw [SetLike.mem_coe, Submodule.mem_map]
    refine ⟨monomial b 1, ?_, ?_⟩
    · rw [smDep3, mem_restrictSupport_iff, support_monomial, if_neg one_ne_zero]
      simpa using hb
    · rw [AlgHom.toLinearMap_apply, ev, aeval_monomial, map_one, one_mul, hMEqAdd, monomial_eq, C_1, one_mul,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      exact Finsupp.prod_congr fun u _ => congrArg (· ^ b u) (firstWittCoefficient u)
  have h := Ideal.mul_mem_left _ (monomial (a - m) (1 : K)) hgen
  rwa [monomial_mul, mul_one, tsub_add_cancel_of_le hle] at h
/-- 将单项式的理想隶属结论推广到有限和。 原名 w439130.v447140.w316697。-/
theorem supportInVanishingIdeal {p : ℕ} [Fact p.Prime] {n : ℕ} {K : Type} [Field K] {t : ℝ}
    (Q : psIdl K (commonDepth n)) (hQ : ∀ a ∈ Q.support, t ≤ idlEqP p initialSlotWeight a) :
    Q ∈ orderIdeal p K (commonDepth n) n (aevalId p (commonDepth n) K 0) t := by
  rw [Q.as_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  have h := Ideal.mul_mem_left _ (C (Q.coeff a)) (monomialInVanishingIdeal (K := K) a (hQ a ha))
  rwa [C_mul_monomial, mul_one] at h
/-- 利用维数不等式选取满足滤过及消失条件的非零元素。 原名 w439130.v447140.w929316。-/
theorem nonzeroFilteredElement {p : ℕ} [Fact p.Prime] {n d e ν : ℕ} {K : Type} [Field K]
    (σ : Fin d → psIdl K (commonDepth n) →ₐ[K] psIdl K (commonDepth n)) (l : Fin d → WittVector p (psIdl K (commonDepth n)))
    (hinj : ∀ i, Function.Injective (σ i))
    (hdegImpl : ∀ i (Q : psIdl K (commonDepth n)), Q ∈ smDep2 p (commonDepth n) K 1 e → σ i Q ∈ smDep2 p (commonDepth n) K 1 e)
    (hpowImpl : ∀ i (Q : psIdl K (commonDepth n)), Q ∈ orderIdeal p K (commonDepth n) n (aevalId p (commonDepth n) K 0) ν →
      σ i Q ∈ orderIdeal p K (commonDepth n) n (l i) ν)
    (h : d * (slicedWeightSet p n e ν).ncard < (equalWeightSet p n e).ncard) :
    ∃ Q : psIdl K (commonDepth n), Q ≠ 0 ∧ Q ∈ smDep2 p (commonDepth n) K 1 e ∧ ∀ i, Q ∈ orderIdeal p K (commonDepth n) n (l i) ν := by
  classical
  have hfin : (equalWeightSet p n e).Finite := Set.finite_of_ncard_pos (by omega)
  haveI : Finite ↥(equalWeightSet p n e) := hfin.to_subtype
  haveI : FiniteDimensional K ↥(smDep2 p (commonDepth n) K 1 e) :=
    Module.Finite.of_basis (basisRestrictSupport K (equalWeightSet p n e))
  have hWr : Module.finrank K ↥(smDep2 p (commonDepth n) K 1 e) = (equalWeightSet p n e).ncard :=
    dimensionOfRestrictedSupport (equalWeightSet p n e)
  have hcard : (equalWeightSet p n e \ slicedWeightSet p n e ν).ncard + (slicedWeightSet p n e ν).ncard = (equalWeightSet p n e).ncard :=
    Set.ncard_diff_add_ncard_of_subset (fun a ha => ha.1) hfin
  have hMem_31 : restrictSupport K (equalWeightSet p n e \ slicedWeightSet p n e ν) ≤ smDep2 p (commonDepth n) K 1 e := by
    intro Q hQ
    have hs : (↑Q.support : Set (ProjH (commonDepth n))) ⊆ equalWeightSet p n e \ slicedWeightSet p n e ν := hQ
    exact (show (↑Q.support : Set (ProjH (commonDepth n))) ⊆ equalWeightSet p n e from hs.trans fun a ha => ha.1)
  let U : Fin d → Submodule K (psIdl K (commonDepth n)) := fun i =>
    (restrictSupport K (equalWeightSet p n e \ slicedWeightSet p n e ν)).map (σ i).toLinearMap
  have hUW : ∀ i, U i ≤ smDep2 p (commonDepth n) K 1 e := by
    rintro i _ ⟨Q, hQ, rfl⟩
    exact hdegImpl i Q (hMem_31 hQ)
  have unitInProof_4 : ∀ i, Module.finrank K ↥(U i) = (equalWeightSet p n e \ slicedWeightSet p n e ν).ncard := fun i =>
    (Submodule.equivMapOfInjective _ (hinj i) _).finrank_eq.symm.trans (dimensionOfRestrictedSupport _)
  have hIdealDepEqBy_2 : ∀ i, ∀ Q ∈ U i, Q ∈ orderIdeal p K (commonDepth n) n (l i) ν := by
    rintro i _ ⟨Q, hQ, rfl⟩
    refine hpowImpl i Q (supportInVanishingIdeal Q fun a ha => ?_)
    have hs : (↑Q.support : Set (ProjH (commonDepth n))) ⊆ equalWeightSet p n e \ slicedWeightSet p n e ν := hQ
    have ha' := hs (Finset.mem_coe.mpr ha)
    exact not_lt.mp fun hlt => ha'.2 ⟨ha'.1, hlt⟩
  have key : ∀ s : Finset (Fin d), Module.finrank K ↥(smDep2 p (commonDepth n) K 1 e) ≤
      Module.finrank K ↥(smDep2 p (commonDepth n) K 1 e ⊓ ⨅ i ∈ s, U i) + s.card * (slicedWeightSet p n e ν).ncard := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · have h0 : smDep2 p (commonDepth n) K 1 e ⊓ ⨅ i ∈ (∅ : Finset (Fin d)), U i = smDep2 p (commonDepth n) K 1 e := by simp
      rw [h0, Finset.card_empty, zero_mul, add_zero]
    intro i s hi ih
    rw [Finset.iInf_insert, Finset.card_insert_of_notMem hi, add_one_mul]
    have hA : smDep2 p (commonDepth n) K 1 e ⊓ (U i ⊓ ⨅ j ∈ s, U j) = (smDep2 p (commonDepth n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊓ U i := by
      rw [inf_comm (U i), inf_assoc]
    rw [hA]
    haveI : FiniteDimensional K ↥(smDep2 p (commonDepth n) K 1 e ⊓ ⨅ j ∈ s, U j) :=
      Submodule.finiteDimensional_of_le inf_le_left
    haveI : FiniteDimensional K ↥(U i) := Submodule.finiteDimensional_of_le (hUW i)
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (smDep2 p (commonDepth n) K 1 e ⊓ ⨅ j ∈ s, U j) (U i)
    have h2 : Module.finrank K ↥((smDep2 p (commonDepth n) K 1 e ⊓ ⨅ j ∈ s, U j) ⊔ U i) ≤
        Module.finrank K ↥(smDep2 p (commonDepth n) K 1 e) :=
      Submodule.finrank_mono (sup_le inf_le_left (hUW i))
    have h3 := unitInProof_4 i
    generalize s.card * (slicedWeightSet p n e ν).ncard = k at *
    omega
  have hk := key Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at hk
  have hNeInProof : (smDep2 p (commonDepth n) K 1 e ⊓ ⨅ i ∈ (Finset.univ : Finset (Fin d)), U i) ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hk
    generalize d * (slicedWeightSet p n e ν).ncard = k at *
    omega
  obtain ⟨Q, hQ, hAevalGtElim⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hNeInProof
  simp only [Submodule.mem_inf, Submodule.mem_iInf, Finset.mem_univ, forall_const] at hQ
  exact ⟨Q, hAevalGtElim, hQ.1, fun i => hIdealDepEqBy_2 i Q (hQ.2 i)⟩
/-- 用非零元素构造 Witt 向量条件的见证。 原名 w439130.v447140.w158426。-/
theorem proveWittWitness (n d e ν : ℕ)
    (h : ∀ (p : ℕ) [Fact p.Prime], d * (slicedWeightSet p n e ν).ncard < (equalWeightSet p n e).ncard) : CommonOrderForm n d e ν := by
  intro p _ α β hprim
  choose σ hinj hdegImpl hpowImpl using fun i => verifyWittSubfield p n (α i) (β i) (hprim i)
  exact nonzeroFilteredElement σ (fun i => wittLinear p n (α i) (β i)) hinj (fun i Q hQ => hdegImpl i e Q hQ)
    (fun i Q hQ => hpowImpl i ν Q hQ) (h p)
end Arithmetic.Roth
end
end

/- P.M95229 → P.AbcPolynomialMethod.EffectiveRidoutTheorem.RangeCondition
   直接导入 P.M87136。-/
section
noncomputable section
namespace Arithmetic.Roth
/-- 核对切片参数的范围条件。 原名 w439130.v447140.w357085。-/
theorem verifySliceRange (hC : sliceCardCondition) : TailToOrder := fun n d e ν hn he hν hc =>
  proveWittWitness n d e ν fun p _ => hC p n d e ν hn he hν hc
end Arithmetic.Roth
end
end
