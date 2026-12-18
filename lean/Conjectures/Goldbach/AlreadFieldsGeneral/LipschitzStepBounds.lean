import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldAtomBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.RankDimensionComparison2
import Conjectures.Goldbach.AlreadFieldsGeneral.ScaleRegimes2
import Conjectures.Goldbach.AlreadFieldsGeneral.Ultralimits3
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials

/-!
数域上的显式 abc 不等式。以下各节编号对应 Arithmetic/project-13/src 中的原文件。
Copyright 2026 Levent Alpöge，原作与匿名合作者及 Claude 合作完成。
Copyright 2026 Andrew V. Sutherland，可读版及名称对照表。
https://github.com/AndrewVSutherland/alpoge-anon-claude
依据 Apache License 2.0 移植至 4.36.0，合并相邻模块，改写部分证明并补充中文注释。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache License 2.0 授权。
-/

/- P.M84128 -/
/- 将算术次数与按素数对数加权的局部秩比较。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.AMAlg
open RMA L2F
variable {L : Type*} [CRL L] {a : ℝ} {k : ℝ≥0} {y u v : L2F L}
/-- 化简后证明PrimesPmin。 -/
theorem monotoneE : PrimesPmin id := ⟨monotone_id, 1, fun t => by simp⟩
/-- 借助单调性证明PrimesPmin。 -/
theorem minMax_8 (a : ℝ) (k : ℝ≥0) : PrimesPmin (minMax10 a k) := by
  refine ⟨fun s t h => by unfold minMax10; gcongr, k, fun t => ?_⟩
  rw [abs_of_nonneg (minMaxNonneg t).1]
  exact (minMaxNonneg t).2.trans (le_mul_of_one_le_right k.coe_nonneg (by simp))
/-- 把滤过的参数平移 a 并截到区间 [0,k]。 -/
def mid (a : ℝ) (k : ℝ≥0) (y : L2F L) : L2F L := comp (minMax10 a k) (minMax_8 a k) y
/-- 改写后证明APF.RMA.box恒等式。 -/
theorem midEqY (a : ℝ) (k : ℝ≥0) (y : L2F L) : (APF.RMA.box (sumSm2 a k y) (mid a k y)) = y := by
  rw [sumSm2, mid, addEq_330 _ _ _ _ (maxMinEqE ▸ monotoneE)]
  simpa only [maxMinEqE] using monotoneEqX monotoneE y
/-- 化简后证明mid恒等式。 -/
theorem midEqStep (c : ℝ) : (mid a k y).step c = if c ≤ 0 then ⊤ else if c ≤ k then y.step (a + c) else ⊥ := by
  split_ifs with h₀ h₁
  · exact IntAemeasurable.stepEqTop4 _ _ fun b => h₀.trans (minMaxNonneg b).1
  · refine IntAemeasurable.step21 _ _ fun b => ?_
    simp only [minMax10, le_min_iff, le_max_iff, h₀, h₁, or_false, and_true, le_sub_iff_add_le']
  · exact IntAemeasurable.stepEqBot4 _ _ fun b => (minMaxNonneg b).2.trans_lt (not_le.1 h₁)
/-- 改写后证明ofLatEl恒等式。 -/
theorem stepEqBot_9 (T : L) (c : ℝ) : (k • ofLatEl T).step c = if c ≤ 0 then ⊤ else if c ≤ k then T else ⊥ := by
  obtain rfl | hk := eq_or_ne k 0
  · rw [RMA.valEqZero3, stepEqBot]
    split_ifs with h₀ h₁
    exacts [rfl, absurd h₁ h₀, rfl]
  · have pos : (0 : ℝ) < k := NNReal.coe_pos.2 hk.bot_lt
    simp only [stepBd hk, stepEqBot2, div_le_iff₀ pos, zero_mul, one_mul]
/-- 由线性关系推出mid。 -/
theorem midAux : (mid a k y).LowS k where
  low c hc := by rw [midEqStep, ite_eq_left (by linarith [k.coe_nonneg])]
  high c hc := by rw [midEqStep, ite_eq_right (by linarith [k.coe_nonneg]), ite_eq_right hc.not_ge]
/-- 由线性关系推出y.shift。 -/
theorem natAbsAux_9 {r c s : ℝ} (h : y.LowS r) (hc : |c| ≤ s) : (y.shift c).LowS (r + s) :=
  ⟨fun b hb => h.low _ (by linarith [(abs_le.1 hc).1]), fun b hb => h.high _ (by linarith [(abs_le.1 hc).2])⟩
/-- 分情形证明距离的上界。 -/
theorem distLeStep_2 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) :
    dist (mid a k y) (k • L2F.ofLatEl (y.step j)) ^ 2 ≤ k ^ 2 * (val (y.step a) - val (y.step (a + k))) := by
  have hk := k.coe_nonneg
  have subMemL : PrimesPmin fun t => if j ≤ t then (k : ℝ) else 0 := by
    refine ⟨fun s t h => ?_, k, fun t => ?_⟩
    · split_ifs with hs ht ht
      exacts [le_rfl, absurd (hs.trans h) ht, hk, le_rfl]
    · refine le_trans ?_ (le_mul_of_one_le_right hk (by simp))
      split_ifs <;> simp
  have jumpCore : k • L2F.ofLatEl (y.step j) = comp _ subMemL y := by
    refine L2F.ext (funext fun c => ?_)
    rw [stepEqBot_9]
    split_ifs with c₀ c₁
    · exact (IntAemeasurable.stepEqTop4 _ _ fun b => by split_ifs <;> linarith).symm
    · exact (IntAemeasurable.step21 _ _ fun b => by split_ifs with hb <;> simp [hb, c₀, c₁]).symm
    · exact (IntAemeasurable.stepEqBot4 _ _ fun b => by split_ifs <;> linarith).symm
  rw [jumpCore, mid, distEqInt, ← ResGeo.DiracFin.realEqStep3 y (by linarith), mul_comm, ← smul_eq_mul,
    ← integral_indicator_const _ measurableSet_Ico]
  refine integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((integrable_const _).indicator measurableSet_Ico) (.of_forall fun t => ?_)
  obtain ⟨m₀, m₁⟩ := minMaxNonneg (a := a) (k := k) t
  by_cases ht : t ∈ Set.Ico a (a + k)
  · rw [Set.indicator_of_mem ht]
    refine sq_le_sq' ?_ ?_ <;> split_ifs <;> linarith
  · rw [Set.indicator_of_notMem ht]
    rcases not_and_or.1 ht with h | h
    · simp [minMax10, max_eq_right (show t - a ≤ 0 by linarith), show ¬j ≤ t by linarith]
    · simp [minMax10, show (k : ℝ) ≤ t - a by linarith, show j ≤ t by linarith]
/-- 改写后证明Step12。 -/
theorem stepCond_5 : Step12 y (sumSm2 a k y) := fun c => by
  rw [step10]
  split_ifs <;> simp
/-- 截段的每个阶梯都来自原滤过或端点。 -/
theorem midStep : Step12 y (mid a k y) := fun c => by
  rw [midEqStep]
  split_ifs <;> simp
/-- 验证Step12。 -/
theorem Step12.shift (h : Step12 y u) (c : ℝ) : Step12 y (u.shift c) := fun _ => h _
/-- 改写后证明StepCond_4。 -/
theorem Step12.stepCond_7 (h : Step12 y u) (h' : Step12 y v) : StepCond_4 u v := fun b c => by
  rcases h b with e | e | ⟨s, e⟩
  · exact .inr (e ▸ le_top)
  · exact .inl (e ▸ bot_le)
  rcases h' c with e' | e' | ⟨t, e'⟩
  · exact .inl (e' ▸ le_top)
  · exact .inr (e' ▸ bot_le)
  · rw [← e, ← e']
    exact (le_total t s).imp (fun l => y.anti l) fun l => y.anti l
/-- 由线性关系推出距离的上界。 -/
theorem distBound_41 {r : ℝ≥0} (h : v.LowS r) (u : L2F L) : dist u (u.truncate r) ≤ 2 * dist u v := by
  have short := (lipschitzGtLam r).dist_le_mul u v
  rw [h.lamE2, NNReal.coe_one, one_mul] at short
  linarith [dist_triangle_right u (u.truncate r) v]
end APF.Ultralimits.AMAlg
end
end

/- P.M65033 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.AMAlg
open RMA L2F
section Shift
variable {L : Type*} [CRL L] (a : ℝ) (k : ℝ≥0) (y : L2F L)
/-- 取shift为⌊(mid a k y).mom1⌋。 -/
def shift : ℤ := ⌊(mid a k y).mom1⌋
/-- 由mid构造midNatAbs。 -/
def midNatAbs : L2F L := (mid a k y).shift (-shift a k y : ℤ)
/-- 由sumSm2构造natAbsShift。 -/
def natAbsShift : L2F L := (sumSm2 a k y).shift (shift a k y)
/-- 改写后证明APF.RMA.box恒等式。 -/
theorem yEq_20 : (APF.RMA.box (natAbsShift a k y) (midNatAbs a k y)) = y := by
  rw [natAbsShift, midNatAbs, natAbsE2, boxMidEqL, natAbsE2, boxMidEqL, midEqY, natAbsE]
  simp
/-- 由natAbsA推出StepCond_4。 -/
theorem stepCond_13 : StepCond_4 (natAbsShift a k y) (midNatAbs a k y) :=
  (stepCond_5.shift _).stepCond_7 (midStep.shift _)
variable (hm : APF.totalRank L = 1)
include hm
/-- 由线性关系推出midNatAbs至多为一。 -/
theorem oneBound_101 : |(midNatAbs a k y).mom1| ≤ 1 := by
  rw [midNatAbs, natAbsEqAdd, hm, shift, abs_le]
  push_cast
  constructor <;> linarith [Int.floor_le (mid a k y).mom1, Int.lt_floor_add_one (mid a k y).mom1]
/-- 由线性关系推出shift的上界。 -/
theorem shiftLeAdd : |(shift a k y : ℝ)| ≤ k + 1 := by
  have mean := abs_le.1 (TransIsLtOne.subZeroLattice hm (midAux (a := a) (k := k) (y := y)) k.coe_nonneg)
  rw [shift, abs_le]
  constructor <;> linarith [Int.floor_le (mid a k y).mom1, Int.lt_floor_add_one (mid a k y).mom1]
/-- 由线性关系推出midNatAbs。 -/
theorem castNegAbsNeg : (midNatAbs a k y).LowS (2 * k + 1) :=
  (natAbsAux_9 midAux (by simpa only [Int.cast_neg, abs_neg] using shiftLeAdd a k y hm)).mono
    (by linarith)
/-- 由线性关系推出所需的w存在。 -/
theorem distBound_120 {v : L2F L} {r : ℝ} (h : v.LowS r) :
    ∃ w : L2F L, w.LowS (r + (2 * k + 1)) ∧ dist (natAbsShift a k y) w ≤ dist y v :=
  ⟨(sumSm2 a k v).shift (shift a k y), (natAbsAux_9 (lowStep h) (shiftLeAdd a k y hm)).mono (by linarith),
    (dist17 _ _ _).trans_le (distBd62 y v)⟩
/-- 改写后证明距离的上界。 -/
theorem distLeStep_4 {j : ℝ} (h₀ : a < j) (h₁ : j ≤ a + k) (t : ℝ≥0) :
    dist (midNatAbs a k y).negShift (t • L2F.ofLatEl (y.step j)).negShift ≤
      k * √(val (y.step a) - val (y.step (a + k))) + |(k : ℝ) - t| := by
  have logPos : dist (mid a k y) (k • L2F.ofLatEl (y.step j)) ≤ k * √(val (y.step a) - val (y.step (a + k))) := by
    have root := Real.le_sqrt_of_sq_le (distLeStep_2 (y := y) h₀ h₁)
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq k.coe_nonneg] at root
  have one : RMA.radius (ofLatEl (y.step j)) ≤ 1 :=
    (sq_le_one_iff₀ (valNN _)).1 ((pow5 _).trans_le ((leTopNonnegLe _).trans_eq hm))
  have mvPEqLam : dist (k • L2F.ofLatEl (y.step j)) (t • L2F.ofLatEl (y.step j)) ≤ |(k : ℝ) - t| :=
    (dist_smul_smul_eq_abs_sub k t _).trans_le (mul_le_of_le_one_right (abs_nonneg _) one)
  rw [midNatAbs, natAbs6 hm]
  exact (distBd2 hm _ _).trans ((dist_triangle _ _ _).trans (add_le_add logPos mvPEqLam))
end Shift
section OneMod
variable {K : Type} [Field K] {M : FMS.{0} K} {y : M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)
/-- 由Int.ceil_le推出大小关系。 -/
private theorem iffCeilLe3 (c : ℝ) (n : ℤ) : ((⌈c⌉ : ℤ) : ℝ) ≤ n ↔ c ≤ n := by exact_mod_cast Int.ceil_le
/-- 改写后证明BinFm.IntStep。 -/
theorem supportMonomialMid (h : BinFm.IntStep y ρ) : BinFm.IntStep (mid a k y) k := by
  refine .lowLeRfl (fun c => ?_) midAux
  have low := iffCeilLe3 c 0
  have high := iffCeilLe3 c k
  push_cast at low high
  simp only [midEqStep, NNReal.coe_natCast, low, high]
  rw [h.1 (a + c), Int.ceil_intCast_add, Int.cast_add]
/-- 改写后证明shift的上界。 -/
private theorem shiftLeAdd_2 (hm : APF.totalRank (M.Sub Unit) = 1) (y : M.F) : (shift a k y).natAbs ≤ k + 1 := by
  have := shiftLeAdd a k y hm
  rw [← Int.cast_abs, ← Nat.cast_natAbs, NNReal.coe_natCast] at this
  exact_mod_cast this
/-- 由整数约束推出BinFm.IntStep。 -/
theorem supportMonomial_26 (hm : APF.totalRank (M.Sub Unit) = 1) (h : BinFm.IntStep y ρ) : BinFm.IntStep (midNatAbs a k y) (2 * k + 1) :=
  ((supportMonomialMid a k h).natAbsA _).lam2 (by have := shiftLeAdd_2 a k hm y; omega)
/-- 由整数约束推出BinFm.IntStep。 -/
theorem supportMonomial_24 (hm : APF.totalRank (M.Sub Unit) = 1) (h : BinFm.IntStep y ρ) :
    BinFm.IntStep (natAbsShift a k y) (ρ + (2 * k + 1)) :=
  ((suppMonomial10 a k h).natAbsA _).lam2 (by have := shiftLeAdd_2 a k hm y; omega)
end OneMod
section Ultralimits
variable {R : UFTopUnif} {S : IndepH R} {y : S.A.M.F} {ρ : ℕ} (a : ℤ) (k : ℕ)
/-- 由h.subBd6推出S.A.IsFinGenerated。 -/
theorem subBoundNatAbs (h : S.A.IsFinGenerated y) : S.A.IsFinGenerated (midNatAbs a k y) := h.subBd6 (midStep.shift _)
/-- 由h.subBd6推出S.A.IsFinGenerated。 -/
theorem subBoundNatAbs_2 (h : S.A.IsFinGenerated y) : S.A.IsFinGenerated (natAbsShift a k y) := h.subBd6 (stepCond_5.shift _)
/-- 改写后证明和式恒等式。 -/
theorem addEq_240 (h : BinFm.IntStep y ρ) : S.d.D (natAbsShift a k y) + S.d.D (midNatAbs a k y) = S.d.D y := by
  have hSupportMonomialEq_13 := supportMonomial_24 a k (TransIsLtOne.matE7 S.A) h
  have hSupportMonomialEq_14 := supportMonomial_26 a k (TransIsLtOne.matE7 S.A) h
  obtain ⟨lab, sum⟩ := IndepH.iocEq_10 hSupportMonomialEq_13 hSupportMonomialEq_14 (stepCond_13 _ _ y) S.d.deg
  rw [← lab.stepEqIoc _ S.d.degEqZero S.d.degEqZero2, ← hSupportMonomialEq_13.stepEqIoc _ S.d.degEqZero S.d.degEqZero2,
    ← hSupportMonomialEq_14.stepEqIoc _ S.d.degEqZero S.d.degEqZero2, yEq_20] at sum
  simp only [ArakDeg.D, sum, neg_add]
/-- 由线性关系推出所需的j存在。 -/
theorem aLtDeg (fin : S.A.IsFinGenerated y) (h : BinFm.IntStep y ρ) (hk : 0 < k) :
    ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ k * -S.d.deg (y.step j) ≤ S.d.D (midNatAbs a k y) := by
  obtain ⟨j, hj, powMemO⟩ := (Finset.Ioc a (a + k)).exists_max_image (fun j : ℤ => S.d.deg (y.step j))
    ⟨a + k, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
  refine ⟨j, (Finset.mem_Ioc.1 hj).1, (Finset.mem_Ioc.1 hj).2, ?_⟩
  have flat : S.d.D ((k : ℝ≥0) • L2F.ofLatEl (y.step j)) = k * -S.d.deg (y.step j) := by
    rw [← S.d.degE, ← NNReal.coe_natCast, ← S.d.natAbsEqMul2 _ 0, natAbsEqX]
  rw [← flat, midNatAbs, TransIsLtOne.natAbs5]
  refine neg_le_neg (integral_mono (S.d.intgGtDeg (fin.subBd6 midStep))
    (S.d.intgGtDeg ((AGG.IsFinGenerated.adjTop (fin.2 _)).smul _)) fun c => ?_)
  simp only [midEqStep, stepEqBot_9, NNReal.coe_natCast]
  split_ifs with c₀ c₁
  · exact le_rfl
  · rw [h.1 (a + c), Int.ceil_intCast_add]
    refine powMemO _ (Finset.mem_Ioc.2 ⟨?_, ?_⟩)
    · linarith [Int.ceil_pos.2 (not_le.1 c₀)]
    · linarith [Int.ceil_le.2 (show c ≤ (k : ℤ) by exact_mod_cast c₁)]
  · exact le_rfl
end Ultralimits
end APF.Ultralimits.AMAlg
end
end

/- P.M35449 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.GeoPlace
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)
/-- 由hq'推出乘积的上界。 -/
theorem relLeDist_4 {y y' : L2F 𝔏} (hy : (Set.range y.step).Finite) (hy' : (Set.range y'.step).Finite)
    {q : ℝ≥0} (hq : q ≠ 0) (a : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    (v.T.rel (v.realize (y.step a)) (v.T.subA (g * q) (v.realize (y'.step (a - g))))).toReal ≤
      dist (v.realizeFiltration (q • y)) (v.realizeFiltration (q • y')) := by
  have hq' : (q : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hq
  have key := InfSupAssocOfLeSupMem.relLeDist_4 v (L2F.rangeStep3 hy q) (L2F.rangeStep3 hy' q) (a * q)
    (mul_nonneg hg q.coe_nonneg)
  rwa [L2F.stepBd hq, L2F.stepBd hq, ← sub_mul, mul_div_cancel_right₀ _ hq', mul_div_cancel_right₀ _ hq'] at key
end APF.GeoPlace
namespace APF.Ultralimits
open RMA RLat
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
/-- 清分母后证明属于valEqZero7。 -/
private theorem logBound_173 {m : ℕ} (hm : 2 ≤ m) (d : Nat.Primes → ℝ) : ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * d ℓ ≤
    Real.log m * √((∑ ℓ ∈ valEqZero7 m, Real.log ℓ / m.factorization ℓ * d ℓ ^ 2) / Real.log m) := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have cs : (∑ ℓ : valEqZero7 m, OfDistEqIsIsometricSMul.sm112 m ℓ.1 * d ℓ.1) ^ 2 ≤ (∑ ℓ : valEqZero7 m, OfDistEqIsIsometricSMul.sm112 m ℓ.1 * m.factorization ℓ.1) *
      ∑ ℓ : valEqZero7 m, OfDistEqIsIsometricSMul.sm112 m ℓ.1 / m.factorization ℓ.1 * d ℓ.1 ^ 2 := by
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (OfDistEqIsIsometricSMul.submPos_2 ℓ) (OfDistEqIsIsometricSMul.factorizationStrictBound ℓ)).le)
      (fun ℓ _ => mul_nonneg (div_pos (OfDistEqIsIsometricSMul.submPos_2 ℓ) (OfDistEqIsIsometricSMul.factorizationStrictBound ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
    field_simp [(OfDistEqIsIsometricSMul.factorizationStrictBound ℓ).ne']
  rw [OfDistEqIsIsometricSMul.submEqOne hm, one_mul, Finset.sum_coe_sort (valEqZero7 m) fun ℓ => OfDistEqIsIsometricSMul.sm112 m ℓ * d ℓ,
    Finset.sum_coe_sort (valEqZero7 m) fun ℓ => OfDistEqIsIsometricSMul.sm112 m ℓ / m.factorization ℓ * d ℓ ^ 2] at cs
  rw [← div_le_iff₀' pos, Finset.sum_div, Finset.sum_div]
  refine Real.le_sqrt_of_sq_le ?_
  convert cs using 2
  · exact Finset.sum_congr rfl fun ℓ _ => by rw [OfDistEqIsIsometricSMul.sm112, div_mul_eq_mul_div]
  · rw [OfDistEqIsIsometricSMul.sm112]
    ring
/-- 改写后证明差的上界。 -/
private theorem logRelLeLog (m : ℕ) {w w' : S.A.M.F} (hw : (Set.range w.step).Finite)
    (hw' : (Set.range w'.step).Finite) (a : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    S.logRel m φ (w.negShift.step a) (w'.negShift.step (a - φ)) ≤ ∑ ℓ ∈ valEqZero7 m, Real.log ℓ *
      dist ((S.A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w)) ((S.A.pl ℓ).isUnitIffEval ((m.factorization ℓ : ℝ≥0) • w')) := by
  refine Finset.sum_le_sum fun ℓ hℓ => mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _)
  have hq : (m.factorization ℓ : ℝ≥0) ≠ 0 := by exact_mod_cast (OfDistEqIsIsometricSMul.factorizationStrictBound ⟨ℓ, hℓ⟩).ne'
  rw [GeoPlace.isUnitIffEval, GeoPlace.isUnitIffEval, L2F.eqNeSimpEq, L2F.eqNeSimpEq, S.A.realize_eq_pl, S.A.realize_eq_pl]
  exact (S.A.pl ℓ).relLeDist_4 (L2F.rangeAbs hw _) (L2F.rangeAbs hw' _) hq a hφ
/-- 沿滤子验证乘积非正。 -/
private theorem RepresentsFn.stepNonpos {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) {g : ℝ} (hg : 0 ≤ g)
    (e : S.valLePow3.ν (.fin u) x = S.valLePow3.ν (.fin u) x') (h : S.RepresentsFn y x.1) (h' : S.RepresentsFn y' x'.1) (b : ℝ) :
    S.lengthA u g (fun i => (y i).negShift.step (b * S.lam i)) (fun i => (y' i).negShift.step (b * S.lam i - g * S.lam i)) ≤ 0 := by
  obtain ⟨valLePow, pt⟩ := (S.finAux_3 hu).inlCond_2 x y h
  obtain ⟨sumGtNorm, pt'⟩ := (S.finAux_3 hu).inlCond_2 x' y' h'
  have small := (S.finAux_3 hu).distEqPow _ _ valLePow sumGtNorm
  rw [← pt, ← pt', show (S.surjIffVal (.fin u)).ν x = (S.surjIffVal (.fin u)).ν x' from e, dist_self] at small
  have lim := hu.2.1.filterGtLog.1.mul small.sqrt
  rw [zero_pow two_ne_zero, Real.sqrt_zero, mul_zero] at lim
  refine le_of_tendsto_of_tendsto (tendstoGtLam_21 hu hg _ _) lim ?_
  filter_upwards [hu.1, TransIsLtOne.lamBound_3 S, TransIsLtOne.oneBound_6 R] with i hm hl hJA
  have hl' : (0 : ℝ) < S.lam i := one_pos.trans_le hl
  have le := (logRelLeLog (u i) (h.1.fin i).1 (h'.1.fin i).1 (b * S.lam i) (mul_nonneg hg hl'.le)).trans
    (logBound_173 hm _)
  refine (div_le_div_of_nonneg_right le (by positivity)).trans_eq ?_
  rw [logFactorization, ← div_div _ _ ((S.lam i : ℝ) ^ 2), Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hl'.le, div_mul_div_comm,
    mul_comm (R.J i)]
  rfl
/-- 清分母后证明Tendsto。 -/
private theorem RepresentsFn.tendstoGtLam6 (h : S.RepresentsFn y x.1) (b : ℝ) :
    Tendsto (fun i => (b * S.lam i - -(y i).mom1) / S.lam i) (R.U : Filter ℕ) (𝓝 b) := by
  have lim := h.1.mean.tendsto_div_nhds_zero.const_add b
  rw [add_zero] at lim
  refine lim.congr' ((TransIsLtOne.lamBound_3 S).mono fun i hl => ?_)
  have hl' : (S.lam i : ℝ) ≠ 0 := (one_pos.trans_le hl).ne'
  field_simp
  ring
/-- 由线性关系推出S.lengthA非正。 -/
theorem valueNonpos_5 {u : ℕ → ℕ} (hu : (valSr.fin u).SrLam R) {g β : ℝ} (hg : 0 ≤ g)
    (e : S.valLePow3.ν (.fin u) x = S.valLePow3.ν (.fin u) x') (h : S.idlInc T ≤ (S.supId x).step β)
    (h' : (S.supId x').step (β - g) ≤ S.idlInc T') : S.lengthA u g T T' ≤ 0 := by
  have bound : ∀ b < β - g, S.lengthA u g T T' ≤
      (valSr.fin u).depth R * g * (val ((S.supId x').step b) - val ((S.supId x').step (β - g))) := fun b hb => by
    have rep := S.inlCondRep x
    have coeffEqAeval := S.inlCondRep x'
    have mid := rep.stepNonpos hu hg e coeffEqAeval (b + g)
    simp only [← sub_mul, add_sub_cancel_right] at mid
    set U : S.sa3 := fun i => (S.rep x i).negShift.step ((b + g) * S.lam i)
    set U' : S.sa3 := fun i => (S.rep x' i).negShift.step (b * S.lam i)
    have low : S.idlInc T ≤ S.idlInc U := h.trans (rep.supEqLeIdealInclusion (rep.tendstoGtLam6 (b + g)) (by linarith))
    have high : S.idlInc U' ≤ (S.supId x').step b := coeffEqAeval.idealInclusionLeCls (coeffEqAeval.tendstoGtLam6 b) le_rfl
    have first := finBd hu hg T U
    rw [relEqZero low, mul_zero] at first
    have tail : rel (S.idlInc U') (S.idlInc T') ≤ val ((S.supId x').step b) - val ((S.supId x').step (β - g)) := by
      refine ((relBd3 high _).trans (relBd _ h')).trans_eq ?_
      rw [rel, inf_eq_right.2 ((S.supId x').anti hb.le)]
    have last := (finBd hu hg U' T').trans
      (mul_le_mul_of_nonneg_left tail (mul_nonneg hu.2.1.filterGtLog.2 hg))
    linarith [tBound_2 hu hg T U T', tBound_2 hu hg U U' T']
  have lim := ((L2F.tendstoGtStep (S.supId x') (β - g)).sub_const (val ((S.supId x').step (β - g)))).const_mul
    ((valSr.fin u).depth R * g)
  rw [sub_self, mul_zero] at lim
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall bound)
end IndepH
end APF.Ultralimits
end
end

/- P.M47935 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BoundCond
open APF APF.Ultralimits APF.PPM RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)
/-- 以求和定义logRel。 -/
def logRel (A : AGG) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * AddNeTopLeAdd.relOver5 ℓ (φ * m.factorization ℓ) U U'
/-- 以求和定义primesLog_3。 -/
def primesLog_3 (A : AGG) (U U' : A.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U'
/-- 定义submAux_177的取值规则。 -/
def submAux_177 {α : Type} : sm6 α → ℕ
  | .atom _ => 1
  | .sup x y => submAux_177 x + submAux_177 y
  | .inf x y => submAux_177 x + submAux_177 y
/-- 定义submAux_183的取值规则。 -/
def submAux_183 {α : Type} (g : α → ℝ) : sm6 α → ℝ
  | .atom a => g a
  | .sup x y => submAux_183 g x + submAux_183 g y
  | .inf x y => submAux_183 g x + submAux_183 g y
/-- 定义submAux_191的取值规则。 -/
def submAux_191 (A : AGG) (P : Nat.Primes) {α : Type} (f : α → A.M.Sub Unit) : sm6 α → ℝ
  | .atom _ => 0
  | .sup x y => submAux_191 A P f x + submAux_191 A P f y + A.locJoinDefect P (x.eval f) (y.eval f)
  | .inf x y => submAux_191 A P f x + submAux_191 A P f y + A.locJoinDefect P (x.eval f) (y.eval f)
/-- 要求对数非负。 -/
def E1Core : Prop := ∀ (A : AGG) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit), 0 ≤ φ →
  0 ≤ logRel A m φ U U' ∧ logRel A m φ U U' ≤ Real.log m * φ * rel U U'
/-- 要求logRel的上界。 -/
def EuPl : Prop := ∀ (A : AGG) (m : ℕ) (φ : ℝ) (U U' hGt_10 : A.M.Sub Unit), 0 ≤ φ →
  logRel A m φ U hGt_10 ≤ logRel A m φ U U' + logRel A m φ U' hGt_10
/-- 要求交非负。 -/
def SubDegCond : Prop := ∀ (A : AGG) (d : ArakDeg A) (U U' : A.M.Sub Unit), A.StepGen U → A.StepGen U' →
  0 ≤ primesLog_3 A U U' ∧ primesLog_3 A U U' ≤ 4 - d.deg U - d.deg U' ∧
  d.deg U + d.deg U' - 4 ≤ d.deg (U ⊔ U') ∧ d.deg U + d.deg U' - 4 ≤ d.deg (U ⊓ U')
/-- 要求A.StepGen等条件同时成立。 -/
def uniformPointsIffValRing : Prop := ∀ (A : AGG) (d : ArakDeg A) (α : Type) (f : α → A.M.Sub Unit) (D : ℝ) (x : sm6 α),
  x.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a)) → A.StepGen (x.eval f) ∧ -d.deg (x.eval f) + 4 ≤
      submAux_177 x * (D + 4)
/-- 要求所需的B存在。 -/
def lieAux : Prop := ∀ (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P, 0 ≤ f P) →
    Summable (fun P : Nat.Primes => Real.log P * f P) →
  ∑' P : Nat.Primes, Real.log P * f P ≤ X → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P, P ∉ B → f P ≤ η
/-- 要求所需的B存在。 -/
def PrimesLogCond : Prop := ∀ (s : Finset Nat.Primes) (f : Nat.Primes → ℝ) (X η : ℝ), (∀ P ∈ s, 0 ≤ f P) →
  ∑ P ∈ s, Real.log P * f P ≤ X → 0 < η →
  ∃ B ⊆ s, (B.card : ℝ) ≤ X / (η * Real.log 2) ∧ ∀ P ∈ s, P ∉ B → f P ≤ η
/-- 要求并的上界。 -/
def R1A : Prop := ∀ (A : AGG) (d : ArakDeg A) (P : Nat.Primes) (U U' : A.M.Sub Unit), A.StepGen U →
    A.StepGen U' →
  rkDist (A.red P (U ⊔ U')) (A.red P U ⊔ A.red P U') ≤ A.locJoinDefect P U U' ∧
  rkDist (A.red P (U ⊓ U')) (A.red P U ⊓ A.red P U') ≤ A.locJoinDefect P U U'
/-- 要求求值的上界。 -/
def R2Core : Prop := ∀ (A : AGG) (d : ArakDeg A) (P : Nat.Primes) (α : Type) (f : α → A.M.Sub Unit)
  (V : α → (A.res P).M.Sub Unit) (x : sm6 α), x.ForAllA (fun a => A.StepGen (f a)) →
  rkDist (A.red P (x.eval f)) (x.eval V) ≤ submAux_183 (fun a => rkDist (A.red P (f a)) (V a)) x + submAux_191 A P f x
/-- 要求所需的B存在。 -/
def AlgebraicNumbersIsCMCond : Prop := ∀ (A : AGG) (d : ArakDeg A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ)
    (x : sm6 α),
  x.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ submAux_177 x * (4 + submAux_177 x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → submAux_191 A P f x ≤ submAux_177 x * η
end Arithmetic.E.BoundCond
end
end
end

/- P.M54543 -/
/- 将算术次数与按素数对数加权的局部秩比较。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
variable {A : AGG} (d : ArakDeg A)
/-- 取对数定义poly2。 -/
def poly2 (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := d.deg T + Real.log q * A.grpPrimes q T n
/-- 取对数定义logAux_2。 -/
def logAux_2 (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := d.D y - Real.log q * (A.pl q).b y n
/-- 取对数定义boundCondPrimesLog。 -/
def boundCondPrimesLog (A : AGG) (q : Nat.Primes) (U U' : A.M.Sub Unit) : ℝ :=
  BoundCond.primesLog_3 A U U' - Real.log q * A.locJoinDefect q U U'
/-- 以求和定义inrEqSubm。 -/
def inrEqSubm {k : ℕ} (E : SuppDeg A k) : ℝ :=
  ∑ v, d.D (E.z v) - d.D (E.rHBd (0, 1)) + 186 * (E.sumR : ℝ) ^ 2 * Real.log (2 * E.H * E.sumR)
/-- 取cardPos2为(A.act.hom g).app Unit T。 -/
abbrev cardPos2 (A : AGG) (g : renamingGroup MAI) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.act.hom g).app Unit T
end Arithmetic.E.ValMvP
end
end

/- P.M27980 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
open APF.PPM (sm6)
/-- 要求属于PadicPure.rangeA2。 -/
def MvPolyAlgebraicNumbers : Prop := ∀ (A : AGG) (d : ArakDeg A) (k : ℕ) (E : SuppDeg A k), E.saMvP (0, 1) → ∀ s :
    Finset Nat.Primes,
  ∑ ℓ ∈ s, PadicPure.rangeA2 E ℓ * Real.log ℓ ≤ inrEqSubm d E
/-- 要求和式的上界。 -/
def C2Core : Prop := ∀ (A : AGG) (k : ℕ) (E : SuppDeg A k) (s : ℤ) (j : ℕ), 2 ≤ k → E.saMvP ((s : ℚ), 1) →
  E.sections (j + 1) ≤ ratIm (BinFm.symMat !![1, -s; 0, 1] (j + 1))
    (BinFm.piSp fun i : Fin (j + 1) => (E.rHBd ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k))
/-- 要求乘积的上界。 -/
def matrixLeSubm : Prop := ∀ (A : AGG) (k : ℕ) (E : SuppDeg A k) (ℓ : Nat.Primes) (s u : ℤ) (j G : ℕ), 2 ≤ k →
    s ≠ 0 → u ∣ s →
  E.saMvP (0, 1) → E.saMvP ((s : ℚ), 1) →
  (A.pl ℓ).T.rel (A.realize ℓ ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - j)))
    ((A.pl ℓ).T.subA ((G : ℝ) * padicValInt ℓ u)
        (A.realize ℓ ((E.rHBd ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - G * k)))) ≤
    A.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1))
/-- 要求所需的a存在。 -/
def evalNeEvalEval : Prop := ∀ (A : AGG) (d : ArakDeg A) (k : ℕ) (E : SuppDeg A k) (s : ℤ) (u G L : ℕ) (a₀ : ℤ),
    2 ≤ k → s ≠ 0 →
  (u : ℤ) ∣ s → E.saMvP (0, 1) → E.saMvP ((s : ℚ), 1) → 0 < L → ∃ a : ℤ, a₀ < a ∧ a ≤ a₀ + L ∧
    L * BoundCond.logRel A u G ((E.rHBd (0, 1)).step a)
        ((E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ inrEqSubm d E
/-- 要求A.grpPrimes等条件同时成立。 -/
def LieCastCond : Prop := ∀ (A : AGG) (d : ArakDeg A) (q : Nat.Primes) (g : renamingGroup MAI) (n : A.X q),
  (∀ T, A.grpPrimes q (cardPos2 A g T) (g • n) = A.grpPrimes q T n) ∧
      (∀ T, A.StepGen T → poly2 d q (g • n) (cardPos2 A g T) = poly2 d q n T) ∧
  (∀ y, A.IsFinGenerated y → logAux_2 d q (g • n) (A.toGsGeo.actFil g y) = logAux_2 d q n y) ∧
  ∀ y z, A.scalarIm q (A.toGsGeo.actFil g y) (A.toGsGeo.actFil g z) = A.scalarIm q y z
/-- 要求poly2等条件同时成立。 -/
def T2Core : Prop := ∀ (A : AGG) (d : ArakDeg A) (q : Nat.Primes) (n n' : A.X q), (A.pl q).intE n = 0 →
    (A.pl q).intE n' = 0 →
  (∀ T, |poly2 d q n T - poly2 d q n' T| ≤ Real.log q * dist n n') ∧
  (∀ y, |logAux_2 d q n y - logAux_2 d q n' y| ≤ Real.log q * (radius y.negShift * dist n n')) ∧
  (∀ S T : A.M.Sub Unit, |A.grpPrimes q S n - A.grpPrimes q T n| ≤ √(RLat.rkDist S T) * dist n L2Pt.o) ∧
  (∀ y, A.IsFinGenerated y → -logAux_2 d q n y ≤ Real.log q * dist n L2Pt.o * radius y.negShift) ∧
  ∀ y w : A.M.F, logAux_2 d q ((A.pl q).isUnitIffEval w) y ≤ d.D y - Real.log q * cPair y.negShift w.negShift
/-- 要求A.M.Sub等条件同时成立。 -/
def SpanBoundArithActionCond : Prop := ∀ (A : AGG) (d : ArakDeg A) (q : Nat.Primes) (n : A.X q), (A.pl q).intE n = 0 →
  (∀ (T : A.M.Sub Unit) (c : ℝ≥0), logAux_2 d q n (c • L2F.ofLatEl T) = -(c * poly2 d q n T)) ∧
  ∀ (C : ℝ) (y z : A.M.F) (R : ℕ), d.LogLog C → 1 ≤ R → A.IsFinGenerated y → A.IsFinGenerated z → BinFm.IntStep y R →
      BinFm.IntStep z R →
    logAux_2 d q n ((APF.RMA.box (y) (z))) ≤ logAux_2 d q n y + logAux_2 d q n z + C * R * Real.log (2 * R)
/-- 要求交非负。 -/
def ArithActionSpanBoundCond : Prop := ∀ (A : AGG) (d : ArakDeg A) (q : Nat.Primes) (n : A.X q) (S T : A.M.Sub Unit),
    A.StepGen S → A.StepGen T →
  0 ≤ boundCondPrimesLog A q S T ∧ poly2 d q n S + poly2 d q n T + boundCondPrimesLog A q S T ≤
      poly2 d q n (S ⊔ T) + poly2 d q n (S ⊓ T) + 4
/-- 要求A.IsFinGenerated等条件同时成立。 -/
def PrimesIntegralEqCond : Prop := ∀ (A : AGG) (d : ArakDeg A) (q : Nat.Primes) (n : A.X q) (y : A.M.F) (R L : ℕ)
    (a : ℤ),
  (A.pl q).intE n = 0 → A.IsFinGenerated y → BinFm.IntStep y R → 0 < L →
  A.IsFinGenerated (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) ∧
      BinFm.IntStep (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) (R + L) ∧
  d.D (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) ≤ d.D y ∧
      radius (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).negShift ≤ radius y.negShift ∧
  (∀ P, A.reduceFil P (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) =
      Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) (A.reduceFil P y)) ∧
  ∃ c : ℤ, a < c ∧ c ≤ a + L ∧
    logAux_2 d q n (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) - logAux_2 d q n y ≤ L * poly2 d q n (y.step c)
/-- 要求φ'等条件同时成立。 -/
def PrimesSubCond : Prop := ∀ (A : AGG) (_ : ArakDeg A) (q : Nat.Primes) (U U' : A.M.Sub Unit), A.StepGen U →
    A.StepGen U' →
  (∀ (m : ℕ) (φ φ' : ℝ), 0 ≤ φ → φ ≤ φ' → BoundCond.logRel A m φ U U' ≤ BoundCond.logRel A m φ' U U') ∧
  (∀ (m : ℕ) (φ : ℝ) (V : A.M.Sub Unit), 0 ≤ φ → ¬ (q : ℕ) ∣ m →
    BoundCond.logRel A m φ (U ⊔ U') V ≤ BoundCond.logRel A m φ U V + BoundCond.logRel A m φ U' V + boundCondPrimesLog A
        q U U' ∧
    BoundCond.logRel A m φ V (U ⊓ U') ≤ BoundCond.logRel A m φ V U + BoundCond.logRel A m φ V U' + boundCondPrimesLog A
        q U U') ∧
  ∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (φ : ι → ℝ), (∀ f, 0 ≤ φ f) → (∀ f, ¬ (q : ℕ) ∣ m f) →
    Pairwise (fun f f' => Nat.Coprime (m f) (m f')) →
    ∑ f, (Real.log (m f) * φ f * RLat.rel U U' - BoundCond.logRel A (m f) (φ f) U U') ≤
        boundCondPrimesLog A q U U'
end Arithmetic.E.ValMvP
end
end

/- P.M87777 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
open APF.PPM (sm6)
/-- 由A.pl构造contEqFderiv。 -/
def contEqFderiv {A : AGG} (q : Nat.Primes) (z x : A.M.F) : ℝ :=
  (A.pl q).b z ((A.pl q).isUnitIffEval x) - cPair x.negShift z.negShift
/-- 要求BoundCond.logRel恒等式。 -/
def SubgroupEquivSubCond : Prop := ∀ (A : AGG) (g : renamingGroup MAI) (m : ℕ) (φ : ℝ) (U U' : A.M.Sub Unit),
  BoundCond.logRel A m φ (cardPos2 A g U) (cardPos2 A g U') = BoundCond.logRel A m φ U U'
/-- 要求乘积的上界。 -/
def submonoidAux : Prop := ∀ (A : AGG) (q : Nat.Primes) (x Θ T : A.M.F),
  (A.pl q).b T ((A.pl q).isUnitIffEval x) + cPair T.negShift Θ.negShift - radius T.negShift * √(2 * contEqFderiv q Θ x) ≤
      (A.pl q).b T ((A.pl q).isUnitIffEval ((APF.RMA.box (x) (Θ))))
/-- 要求contEqFderiv的上界。 -/
def idealMvPowerSeries_3 : Prop := ∀ (A : AGG) (_ : ArakDeg A) (q : Nat.Primes) (w Θ : A.M.F) (R N : ℕ) (m : ℝ≥0),
    A.IsFinGenerated w → A.IsFinGenerated Θ →
  BinFm.IntStep w R → BinFm.IntStep Θ R → 0 < N →
  contEqFderiv q (m • Θ) (m • w) ≤ m * (A.scalarIm q ((N : ℝ≥0) • w) Θ + m * radius Θ.negShift ^ 2 / (2 * N))
/-- 要求matrixLeSubm。 -/
def ArithCond_191 : Prop := C2Core → matrixLeSubm
/-- 要求evalNeEvalEval。 -/
def ArithCond_153 : Prop := MvPolyAlgebraicNumbers → matrixLeSubm → evalNeEvalEval
/-- 汇集dvdRflAlg、t1等数据。 -/
structure PostCarrier : Prop where
  dvdRflAlg : evalNeEvalEval
  t1 : LieCastCond
  t2 : T2Core
  t3A : SpanBoundArithActionCond
  univPiFinset : ArithActionSpanBoundCond
  ltOfLeOfNeSubAddCancel : PrimesIntegralEqCond
  powBd10 : PrimesSubCond
  t8 : SubgroupEquivSubCond
  g1 : submonoidAux
  g2 : idealMvPowerSeries_3
/-- 由dvdRflAlg推出PostCarrier。 -/
theorem postCarrier_2 (c1 : MvPolyAlgebraicNumbers) (c2 : C2Core) (ofNat2 : ArithCond_191) (dvdRflAlg : ArithCond_153) (t1 : LieCastCond) (t2 : T2Core) (t3A : SpanBoundArithActionCond) (univPiFinset : ArithActionSpanBoundCond)
    (ltOfLeOfNeSubAddCancel : PrimesIntegralEqCond) (powBd10 : PrimesSubCond)
    (t8 : SubgroupEquivSubCond) (g1 : submonoidAux) (g2 : idealMvPowerSeries_3) : PostCarrier :=
  ⟨dvdRflAlg c1 (ofNat2 c2), t1, t2, t3A, univPiFinset, ltOfLeOfNeSubAddCancel, powBd10, t8, g1, g2⟩
end Arithmetic.E.ValMvP
end
end

/- P.M69616 -/
/- 研究数域上的高度与对数根基之间的关系。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm
open APF RMA NumberField Module modularCard
/-- 由Nat.Primes构造Pair。 -/
abbrev Pair (F : Type) [Field F] : Type := Σ P : Nat.Primes, 𝓞 F →+* WittField P
/-- 由comp构造rkBd。 -/
def Pair.rkBd {F : Type} [Field F] (π : Pair F) : 𝓞 F →+* AlgClosZMod π.1 :=
  WittVector.constantCoeff.comp π.2
/-- 要求Nat.Primes等条件同时成立。 -/
def NumberFieldPrimesCond : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (P : Nat.Primes) (s : Finset (𝓞 F →+* WittField P)), s.card ≤ finrank ℚ F) ∧
  (∀ P : Nat.Primes, ∃ s : Finset (𝓞 F →+* WittField P), finrank ℚ F ≤
      s.card + 2 * padicValInt P (discr F)) ∧
  ∀ (P : Nat.Primes) (a : 𝓞 F) (s : Finset (𝓞 F →+* WittField P)), a ≠ 0 → (∀ τ ∈ s, ¬ IsUnit (τ a)) →
    s.card ≤ padicValInt P (Algebra.norm ℤ a)
/-- 要求秩恒等式。 -/
def PrimesMatrixCond (A : AGG) : Prop :=
  ∀ (P : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (AlgClosZMod P)) (S : A.M.Sub ι),
    FMS.rank (M := (A.res P).M) ((A.red P S).map (t.map fun x => x ^ (P : ℕ))) =
      FMS.rank (M := (A.res P).M) ((A.red P S).map t)
/-- 要求所需的A存在。 -/
def DegCond : Prop := Nonempty AGG → ∃ A : AGG, PrimesMatrixCond A
/-- 取mvPolyFractionRing为t.map (algebraMap (𝓞 F) F)。 -/
abbrev mvPolyFractionRing {F : Type} [Field F] {ι κ : Type} (t : Matrix κ ι (𝓞 F)) : Matrix κ ι F :=
  t.map (algebraMap (𝓞 F) F)
/-- 汇集pl、B_pl_eq_univ等数据。 -/
structure NumberFieldPrimesPlaceDegData (A : AGG) (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] extends GsGeo 𝔽 where
  pl : Nat.Primes → GeoPlace (M.Sub Unit)
  B_pl_eq_univ : ∀ ℓ, (pl ℓ).B = Set.univ
  map_smul_eq_scale_padicValInt : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι], ∀ S ∈ (pl ℓ).T.C ι, ∀ q : ℤ, q ≠ 0 →
    SMS.Sub.map (q • (1 : Matrix ι ι ℤ)) S = (pl ℓ).T.scale (padicValInt ℓ q) S
  realize : ∀ ℓ {ι : Type} [Fintype ι], M.Sub ι →o (pl ℓ).T.toSMS.Sub ι
  realize_eq_pl : ∀ ℓ S, realize ℓ S = (pl ℓ).realize S
  isPurerank : ∀ ℓ {ι} [Fintype ι] (S : M.Sub ι), (pl ℓ).T.IsPure (realize ℓ S) ∧ (pl ℓ).T.locRank (realize ℓ S) =
      FMS.rank S
  realize_directSum : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    realize ℓ (S.directSum S' : M.Sub (ι ⊕ κ)) = (realize ℓ S).directSum (realize ℓ S')
  realize_inf_comap : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    realize ℓ (S ⊓ S'.comap (matZ 𝔽 t)) = realize ℓ S ⊓ (realize ℓ S').comap t
  localAct : ∀ ℓ, (pl ℓ).T.Action (renamingGroup MAI)
  localAct_realize : ∀ ℓ g ι [Fintype ι] (S : M.Sub ι), (localAct ℓ).app g (realize ℓ S) =
      realize ℓ ((act.hom g).app ι S)
  op : ∀ ℓ {ι κ : Type} [Fintype ι] [Fintype κ], Matrix κ ι (𝓞 𝔽) → (pl ℓ).T.toSMS.Sub ι →
      (pl ℓ).T.toSMS.Sub κ
  matrixAux_101 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) S, op ℓ (matZ (𝓞 𝔽) t) S = S.map t
  op_mul : ∀ ℓ {ι κ μ} [Fintype ι] [Fintype κ] [Fintype μ] (t : Matrix μ κ (𝓞 𝔽))
      (s : Matrix κ ι (𝓞 𝔽)) S,
    op ℓ (t * s) S = op ℓ t (op ℓ s S)
  op_sup : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) S S', op ℓ t (S ⊔ S') =
      op ℓ t S ⊔ op ℓ t S'
  op_add : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t t' : Matrix κ ι (𝓞 𝔽)) S, op ℓ (t + t') S ≤
      op ℓ t S ⊔ op ℓ t' S
  matrixSub_2 : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : M.Sub ι),
    op ℓ t (realize ℓ S) ≤ realize ℓ (S.map (mvPolyFractionRing t))
  hADistinct : ∀ (ℓ : Nat.Primes) (a : 𝓞 𝔽) (S : M.Sub Unit), a ≠ 0 →
    (pl ℓ).T.rel (realize ℓ S) (op ℓ (Matrix.of fun _ _ : Unit => a) (pl ℓ).T.o) =
      ENNReal.ofReal (padicValInt ℓ (Algebra.norm ℤ a) / finrank ℚ 𝔽 * FMS.rank S)
  red : ∀ (π : Pair 𝔽) {ι : Type} [Fintype ι], M.Sub ι →o (A.res π.1).M.Sub ι
  rank_red : ∀ π {ι} [Fintype ι] (S : M.Sub ι), FMS.rank (M := (A.res π.1).M) (red π S) = FMS.rank S
  red_act : ∀ π g ι [Fintype ι] (S : M.Sub ι), red π ((act.hom g).app ι S) =
      ((A.res π.1).act.hom g).app ι (red π S)
  red_directSum : ∀ π {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    red π (S.directSum S' : M.Sub (ι ⊕ κ)) = (red π S).directSum (red π S')
  pairMatrix : ∀ (π : Pair 𝔽) {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 𝔽)) (S : M.Sub ι),
    (red π S).map (t.map π.rkBd) ≤ red π (S.map (mvPolyFractionRing t))
  polyIdBd : ∀ (P : Nat.Primes) (s : Finset (𝓞 𝔽 →+* WittField P)) {ι κ} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι ℤ) (S : M.Sub ι),
    ∑ τ ∈ s, (A.res P).M.rel (red ⟨P, τ⟩ (S.map (matZ 𝔽 t))) ((red ⟨P, τ⟩ S).map (matZ _ t)) ≤
      finrank ℚ 𝔽 * (pl P).T.rel (realize P (S.map (matZ 𝔽 t))) ((realize P S).map t)
  ext : A.M.Sub Unit →o M.Sub Unit
  hEqAux_11 : ∀ U, FMS.rank (ext U) = FMS.rank U
  ext_top : ext ⊤ = ⊤
  hMap_44 : ∀ U, A.StepGen U → toGsGeo.StepGen (ext U)
  hRedEq : ∀ π U, red π (ext U) = A.red π.1 U
namespace NumberFieldPrimesPlaceDegData
variable {A : AGG} {F : Type} [Field F] [NumberField F] (B : NumberFieldPrimesPlaceDegData A F) {ι κ : Type}
  [Fintype ι] [Fintype κ]
/-- 由B.pl构造localReal。 -/
def localReal (ℓ : Nat.Primes) (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.realize ℓ (S.map (matZ F t))) ((B.realize ℓ S).map t)
/-- 以求和定义globalReal。 -/
def globalReal (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ≥0∞ :=
  ∑' ℓ : Nat.Primes, ENNReal.ofReal (Real.log ℓ) * B.localReal ℓ t S
/-- 以求和定义globalDefect。 -/
def globalDefect (t : Matrix κ ι ℤ) (S : B.M.Sub ι) : ℝ :=
  ∑' ℓ : Nat.Primes, Real.log ℓ * (B.localReal ℓ t S).toReal
/-- 由CRL.aEqTop推出B.red恒等式。 -/
theorem redEqTop2 (π : Pair F) : B.red π (⊤ : B.M.Sub Unit) = ⊤ :=
  CRL.aEqTop (L := (A.res π.1).M.Sub Unit)
      (((B.rank_red π ⊤).trans B.mass).trans (A.res π.1).mass.symm).ge
/-- 由L2F.mapRank构造reduceFil。 -/
def reduceFil (π : Pair F) (y : B.M.F) : (A.res π.1).M.F :=
  L2F.mapRank (L' := (A.res π.1).M.Sub Unit) (B.red π) (B.rank_red π) (B.redEqTop2 π) y
/-- 由L2F.mapRank构造derivationAux_8。 -/
def derivationAux_8 (y : A.M.F) : B.M.F := L2F.mapRank (L' := B.M.Sub Unit) B.ext B.hEqAux_11 B.ext_top y
/-- 要求Set.range等条件同时成立。 -/
def IsFinGenerated (y : B.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, B.toGsGeo.StepGen (y.step a)
/-- 取X为(B.pl ℓ).T.toLatSys.X。 -/
abbrev X (ℓ : Nat.Primes) := (B.pl ℓ).T.toLatSys.X
/-- 给出MulAction的实例。 -/
instance (ℓ : Nat.Primes) : MulAction (renamingGroup MAI) (B.X ℓ) := (B.localAct ℓ).mulAct
/-- 给出IsIsometricSMul的实例。 -/
instance (ℓ : Nat.Primes) : IsIsometricSMul (renamingGroup MAI) (B.X ℓ) := ⟨(B.localAct ℓ).iso3⟩
/-- 由B.pl构造locJoinDefect。 -/
def locJoinDefect (ℓ : Nat.Primes) (S S' : B.M.Sub ι) : ℝ :=
  ((B.pl ℓ).T.rel (B.realize ℓ (S ⊔ S')) (B.realize ℓ S ⊔ B.realize ℓ S')).toReal
/-- 以求和定义withZeroMultiplicative。 -/
def withZeroMultiplicative (S S' : B.M.Sub Unit) : ℝ := ∑' ℓ : Nat.Primes, Real.log ℓ * B.locJoinDefect ℓ S S'
/-- 取对数定义boundCondPrimesLog。 -/
def boundCondPrimesLog (q : Nat.Primes) (S S' : B.M.Sub Unit) : ℝ := B.withZeroMultiplicative S S' - Real.log q * B.locJoinDefect q S S'
/-- 以积分定义scalarIm。 -/
def scalarIm (ℓ : Nat.Primes) (y z : B.M.F) : ℝ :=
  ∫ c, (⨅ s : Finset ℝ, (B.pl ℓ).T.rel (B.realize ℓ (((APF.RMA.box (y) (z))).step c))
    (s.sup fun a => B.realize ℓ (y.step a ⊓ z.step (c - a)))).toReal
/-- 由B.pl构造grpPrimes。 -/
def grpPrimes (ℓ : Nat.Primes) (S : B.M.Sub ι) (n : B.X ℓ) : ℝ := (B.pl ℓ).T.limTop2 (B.realize ℓ S) n.pt.1
/-- 逐点定义relReal2。 -/
def relReal2 (ℓ : Nat.Primes) (a : 𝓞 F) (U U' : B.M.Sub Unit) : ℝ :=
  ((B.pl ℓ).T.rel (B.realize ℓ U) (B.realize ℓ U' ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a)
      (B.pl ℓ).T.o)).toReal
open Classical in
/-- 以求和定义indepCondNorm。 -/
def indepCondNorm (q : Nat.Primes) (a : 𝓞 F) (U U' : B.M.Sub Unit) : ℝ :=
  ∑ ℓ ∈ (Ultralimits.IndepH.valEqZero7 (Algebra.norm ℤ a).natAbs).erase q, Real.log ℓ * B.relReal2 ℓ a U U'
/-- 由B.pl构造matrixSupportMonomial。 -/
def matrixSupportMonomial (q : Nat.Primes) (z x : B.M.F) : ℝ := (B.pl q).b z ((B.pl q).isUnitIffEval x) - cPair x.negShift z.negShift
/-- 汇集exIsFac、cast等数据。 -/
structure SuppDeg (k : ℕ) extends BinFm.Data B.M k where
  exIsFac : Fin k → Matrix (Fin 2) (Fin 2) ℤ
  cast : ∀ v, g v = matZ F (exIsFac v)
  one : ∀ v, (exIsFac v).det = 1
  fin : ∀ v, B.IsFinGenerated (z v)
  H : ℕ
  bound : ∀ v, maxAbs (exIsFac v) ≤ H
/-- 要求E'.g等条件同时成立。 -/
def SuppDeg.ResH {B : NumberFieldPrimesPlaceDegData A F} {k} (E : B.SuppDeg k) (π : Pair F)
    (E' : BinFm.Data (A.res π.1).M k) : Prop :=
  (∀ v, E'.g v = matZ _ (E.exIsFac v)) ∧ (∀ v, E'.z v = B.reduceFil π (E.z v)) ∧ E'.R = E.R
end NumberFieldPrimesPlaceDegData
/-- 取对数定义normFinrankPadicValInt。 -/
def normFinrankPadicValInt {F : Type} [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F) : ℝ :=
  normFinrank a - padicValInt q (Algebra.norm ℤ a) / finrank ℚ F * Real.log q
/-- 取对数定义logFinrank_2。 -/
def logFinrank_2 (F : Type) [Field F] [NumberField F] : ℝ :=
  9 * (1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscriminant F
/-- 汇集deg、summable等数据。 -/
structure NumberFieldDegSubDegData {A : AGG} (d : ArakDeg A) {F : Type} [Field F] [NumberField F]
    (B : NumberFieldPrimesPlaceDegData A F) where
  deg : ∀ {ι : Type} [Fintype ι], B.M.Sub ι → ℝ
  summable : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : B.M.Sub ι), B.StepGen S →
      B.globalReal t S ≠ ∞
  nonpos : ∀ {ι} [Fintype ι] (S : B.M.Sub ι), B.StepGen S → deg S ≤ 0
  directSum : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : B.M.Sub ι) (S' : B.M.Sub κ), B.StepGen S → B.StepGen S' →
    deg (S.directSum S' : B.M.Sub (ι ⊕ κ)) = deg S + deg S'
  reindex : ∀ {ι κ} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : B.M.Sub ι), B.StepGen S →
    deg (S.map (reindexMat F e) : B.M.Sub κ) = deg S
  act : ∀ g {ι} [Fintype ι] (S : B.M.Sub ι), B.StepGen S → deg ((B.act.hom g).app ι S) = deg S
  evalNe : ∀ {ι κ} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : B.M.Sub ι), B.StepGen S →
          Function.Injective g.mulVec →
    deg S + B.globalDefect g S - FMS.rank S * Real.log (maxAbs g) - logCost g ≤
        deg (S.map (matZ F g) : B.M.Sub κ)
  cut : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : B.M.Sub (ι ⊕ κ)), B.StepGen S →
    deg S + B.globalDefect (projLeftMat ι κ) S - Fintype.card (ι ⊕ κ) * Real.log 2 ≤
      deg (S.comap (matZ F (inclRightMat ι κ)) : B.M.Sub κ) + deg
          (S.map (matZ F (projLeftMat ι κ)) : B.M.Sub ι)
  matrixSub_7 : ∀ {ι} [Fintype ι] (g : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ), B.StepGen S →
      Function.Injective g.mulVec →
    (∀ k i, localHeight (g k i) ≤ c) →
    deg S - Fintype.card ι * (c + logFinrank_2 F + Real.log (1 + Fintype.card ι)) ≤
        deg (S.map (mvPolyFractionRing g) : B.M.Sub ι)
  hDegEq : ∀ U, A.StepGen U → deg (B.ext U) = d.deg U
end Arithmetic.AllDegreesForm
end
end

/- P.M65945 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open scoped NNReal
open Filter Topology
noncomputable section
namespace Arithmetic.E.ValMvP
open APF RMA CAT0
/-- 改写后证明APF.RMA.box恒等式。 -/
private theorem negAddRevEq {L : Type*} [CRL L] (u w : L2F L) : (APF.RMA.box (u.negShift) (w.negShift)) =
    ((APF.RMA.box (u) (w))).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 清分母后证明幂的上界。 -/
theorem powLeMul_27 {r c N a b D d : ℝ} (hr : 0 < r) (hc : 0 ≤ c) (hN : 1 ≤ N)
    (cardAux_126 : c ≤ N * r ^ 2)
    (ha0 : 0 ≤ a) (ha : a ≤ r) (hb0Aux : 0 ≤ b) (hb : b ≤ (N - 1) * r) (hD : N * r ^ 2 - c ≤ r * D)
    (hcnAux : d ^ 2 ≤ (1 - 1 / N) * a ^ 2 + 1 / N * b ^ 2 - 1 / N * (1 - 1 / N) * D ^ 2) : d ^ 2 ≤
        2 * c := by
  have inlInr : 0 < N := by linarith
  have ht0Aux : 0 ≤ 1 / N := by positivity
  have ht1Aux : 1 / N ≤ 1 := by rw [div_le_one inlInr]; exact hN
  have hs : 0 ≤ 1 - 1 / N := by linarith
  have hDl : N * r - c / r ≤ D := by
    have h : N * r - D ≤ c / r := by
      rw [le_div_iff₀ hr]
      nlinarith
    linarith
  have hMulEqSubNonneg : 0 ≤ N * r - c / r := by
    rw [sub_nonneg, div_le_iff₀ hr]
    nlinarith
  have hD2Core : (N * r - c / r) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ hMulEqSubNonneg hDl 2
  have ha2Aux : a ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ha0 ha 2
  have hb2 : b ^ 2 ≤ ((N - 1) * r) ^ 2 := pow_le_pow_left₀ hb0Aux hb 2
  have key : (1 - 1 / N) * r ^ 2 + 1 / N * ((N - 1) * r) ^ 2 - 1 / N * (1 - 1 / N) *
      (N * r - c / r) ^ 2 =
      (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    field_simp
    ring
  have hq : 0 ≤ 1 / N * (c ^ 2 / r ^ 2) := by positivity
  have step : d ^ 2 ≤ (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) := by
    rw [← key]
    have h1 := mul_le_mul_of_nonneg_left ha2Aux hs
    have h2 := mul_le_mul_of_nonneg_left hb2 ht0Aux
    have h3 := mul_le_mul_of_nonneg_left hD2Core (mul_nonneg ht0Aux hs)
    linarith
  have h4 : (1 - 1 / N) * (2 * c - 1 / N * (c ^ 2 / r ^ 2)) ≤ (1 - 1 / N) * (2 * c) :=
    mul_le_mul_of_nonneg_left (by linarith) hs
  nlinarith
section GeoPlace
variable {𝔏 : Type} [CRL 𝔏] (v : GeoPlace 𝔏)
/-- 由v.intgIdL推出差的上界。 -/
theorem subLeDist_10 (y : L2F 𝔏) (n n' : v.T.toLatSys.X) : |v.b y n - v.b y n'| ≤
    radius y.negShift * dist n n' :=
  (v.intgIdL y y).2.2.1.subLeDist11 n n'
/-- 改写后证明距离的上界。 -/
theorem distBound_93 (x Θ : L2F 𝔏) : dist (v.isUnitIffEval ((APF.RMA.box (x) (Θ)))) (v.isUnitIffEval x) ≤ radius Θ.negShift := by
  refine ((v.intgIdL _ _).1).trans_eq ?_
  rw [← negAddRevEq, dist_comm, dist4]
/-- 清分母后证明乘积的上界。 -/
theorem matrixBound_52 (x Θ T : L2F 𝔏) :
    v.b T (v.isUnitIffEval x) + cPair T.negShift Θ.negShift - radius T.negShift * √(2 * (v.b Θ (v.isUnitIffEval x) - cPair x.negShift Θ.negShift)) ≤
      v.b T (v.isUnitIffEval ((APF.RMA.box (x) (Θ)))) := by
  set r := radius Θ.negShift with aevalCoeff_6
  set c := v.b Θ (v.isUnitIffEval x) - cPair x.negShift Θ.negShift
  have hc : 0 ≤ c := by
    have := (v.matEqDist Θ x).1
    rw [matE] at this
    linarith
  have hT0Aux : 0 ≤ radius T.negShift := dist_nonneg
  have hsq : 0 ≤ radius T.negShift * √(2 * c) := mul_nonneg hT0Aux (Real.sqrt_nonneg _)
  have h01Aux := distBound_93 v x Θ
  have hCoeNatCast_3 := subLeDist_10 v T (v.isUnitIffEval ((APF.RMA.box (x) (Θ)))) (v.isUnitIffEval x)
  have hCoeNatCast := matLeMul T.negShift Θ.negShift
  rw [← aevalCoeff_6] at h01Aux hCoeNatCast
  rcases (show (0 : ℝ) ≤ r from dist_nonneg).eq_or_lt with hr0 | hr
  ·
    rw [← hr0] at h01Aux hCoeNatCast
    have h0 : dist (v.isUnitIffEval ((APF.RMA.box (x) (Θ)))) (v.isUnitIffEval x) = 0 := le_antisymm h01Aux dist_nonneg
    rw [h0, mul_zero] at hCoeNatCast_3
    rw [mul_zero] at hCoeNatCast
    have := abs_le.1 hCoeNatCast_3
    have := abs_le.1 hCoeNatCast
    linarith
  set K := v.b T (v.isUnitIffEval x) - cPair T.negShift x.negShift
  have bound : ∀ N : ℕ, 1 ≤ (N : ℝ) → c ≤ N * r ^ 2 →
      v.b T (v.isUnitIffEval x) + cPair T.negShift Θ.negShift - radius T.negShift * √(2 * c) - K / N ≤ v.b T (v.isUnitIffEval ((APF.RMA.box (x) (Θ)))) := by
    intro N hN cardAux_126
    have inlInr : (0 : ℝ) < N := by linarith
    set p₀ := v.isUnitIffEval x
    set p₁ := v.isUnitIffEval ((APF.RMA.box (x) (Θ)))
    set filterEq := v.isUnitIffEval ((APF.RMA.box (x) ((N : ℝ≥0) • Θ)))
    have hCoeNatCast_2 : ((APF.RMA.box (x) ((N : ℝ≥0) • Θ))).negShift = (APF.RMA.box (x.negShift) ((N : ℝ≥0) • Θ.negShift)) := by
      rw [← negAddRevEq, L2F.eqNeSimpEq]
    have ht : (1 / N : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, by rw [div_le_one inlInr]; exact hN⟩
    set m := geodesicPt p₀ filterEq (1 / N)
    have hLogEqBy_13 : dist p₁ filterEq ≤ (N - 1) * r := by
      refine ((v.intgIdL _ _).1).trans ?_
      rw [hCoeNatCast_2, ← negAddRevEq]
      refine (distBd _ _ _ _).trans ?_
      have mvPEqLam : dist Θ.negShift ((N : ℝ≥0) • Θ.negShift) = radius Θ.negShift * ((N : ℝ) - 1) := by
        have h := mulMatGe Θ.negShift 1 (N : ℝ≥0)
        simp only [one_smul, NNReal.coe_one, NNReal.coe_natCast] at h
        rw [h, abs_sub_comm, abs_of_nonneg (by linarith)]
      rw [dist_self, zero_add, mvPEqLam, mul_comm]
    have hSqrtEqBy : cPair Θ.negShift x.negShift + N * r ^ 2 ≤ v.b Θ filterEq := by
      refine le_trans ?_ (v.matEqDist Θ _).1
      rw [hCoeNatCast_2]
      refine le_trans ?_ (matBd _ _ _)
      rw [matE2, matEqPow, NNReal.coe_natCast]
    have hLtOfLeOfLtEq_2 : N * r ^ 2 - c ≤ r * dist p₀ filterEq := by
      have := abs_le.1 (subLeDist_10 v Θ filterEq p₀)
      rw [matE] at hSqrtEqBy
      rw [dist_comm]
      linarith
    have cn := distle p₀ filterEq p₁ ht
    have hm : dist p₁ m ^ 2 ≤ 2 * c := by
      refine powLeMul_27 hr hc hN cardAux_126 dist_nonneg ?_ dist_nonneg hLogEqBy_13 hLtOfLeOfLtEq_2 cn
      exact h01Aux
    have hm' : dist p₁ m ≤ √(2 * c) := Real.le_sqrt_of_sq_le hm
    have mat170 := v.distZero T p₀ filterEq (1 / N) ht
    have hadmAux : cPair T.negShift x.negShift + N * cPair T.negShift Θ.negShift ≤ v.b T filterEq := by
      refine le_trans ?_ (v.matEqDist T _).1
      rw [hCoeNatCast_2]
      refine le_trans ?_ (matBd _ _ _)
      rw [matE2, NNReal.coe_natCast]
    have hlip := abs_le.1 (subLeDist_10 v T m p₁)
    have hMulLeT : radius T.negShift * dist m p₁ ≤ radius T.negShift * √(2 * c) := by
      rw [dist_comm]; exact mul_le_mul_of_nonneg_left hm' hT0Aux
    have hMulLeMulOfNonnegLeftEq_14 : 1 / N * (cPair T.negShift x.negShift + N * cPair T.negShift Θ.negShift) ≤ 1 / N * v.b T filterEq :=
      mul_le_mul_of_nonneg_left hadmAux ht.1
    have e1 : 1 / N * (cPair T.negShift x.negShift + N * cPair T.negShift Θ.negShift) =
        cPair T.negShift x.negShift / N + cPair T.negShift Θ.negShift := by
      field_simp
    have e2 : K / N = 1 / N * v.b T p₀ - cPair T.negShift x.negShift / N := by
      simp only [K]; ring
    rw [e1] at hMulLeMulOfNonnegLeftEq_14
    rw [e2]
    linarith
  have lim : Tendsto (fun N : ℕ => v.b T
      (v.isUnitIffEval x) + cPair T.negShift Θ.negShift - radius T.negShift * √(2 * c) - K / N) atTop
      (𝓝 (v.b T (v.isUnitIffEval x) + cPair T.negShift Θ.negShift - radius T.negShift * √(2 * c))) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat K)
  refine le_of_tendsto lim ?_
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (max 1 (c / r ^ 2))
  refine eventually_atTop.2 ⟨N₀, fun N hN => bound N ?_ ?_⟩
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    linarith [le_max_left 1 (c / r ^ 2)]
  · have : (N₀ : ℝ) ≤ N := by exact_mod_cast hN
    have h := (le_max_right 1 (c / r ^ 2)).trans (hN₀.trans this)
    rwa [div_le_iff₀ (by positivity)] at h
end GeoPlace
/-- 由matrixBound_52推出submonoidAux。 -/
theorem submonoidAux_19 : submonoidAux := fun A q x Θ T => matrixBound_52 (A.pl q) x Θ T
end Arithmetic.E.ValMvP
end
end

/- P.M50986 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam
open APF RMA CAT0 NumberField APF.Ultralimits
/-- 汇集F、A₀等数据。 -/
structure SmMask where
  F : Type
  [detEq_2 : Field F]
  [exNumRk : NumberField F]
  A₀ : AGG
  d₀ : ArakDeg A₀
  B : NumberFieldPrimesPlaceDegData A₀ F
  dg : NumberFieldDegSubDegData d₀ B
/-- 给出Field的实例。 -/
instance (A : SmMask) : Field A.F := A.detEq_2
/-- 给出NumberField的实例。 -/
instance (A : SmMask) : NumberField A.F := A.exNumRk
namespace SmMask
variable (A : SmMask)
/-- 取toGsGeo为A.B.toGsGeo。 -/
abbrev toGsGeo : GsGeo A.F := A.B.toGsGeo
/-- 取M为A.B.toGsGeo.M。 -/
abbrev M : FMS.{0} A.F := A.B.toGsGeo.M
/-- 取arActA为A.B.toGsGeo.act。 -/
abbrev arActA := A.B.toGsGeo.act
/-- 取psIdl为𝓞 A.F。 -/
abbrev psIdl : Type := 𝓞 A.F
/-- 取prodMes为Pair A.F。 -/
abbrev prodMes : Type := Pair A.F
/-- 取dim为Module.finrank ℚ A.F。 -/
def dim : ℝ := Module.finrank ℚ A.F
/-- 取rkBd为A.A₀.res P.1。 -/
abbrev rkBd (P : A.prodMes) := A.A₀.res P.1
/-- 取polyE为A.B.red P。 -/
abbrev polyE (P : A.prodMes) : A.M.Sub Unit →o (A.rkBd P).M.Sub Unit := A.B.red P
/-- 取reduceFil为A.B.reduceFil P y。 -/
abbrev reduceFil (P : A.prodMes) (y : A.M.F) : (A.rkBd P).M.F := A.B.reduceFil P y
/-- 取natNeEval2为A.B.pl q。 -/
abbrev natNeEval2 (q : Nat.Primes) : GeoPlace (A.M.Sub Unit) := A.B.pl q
/-- 取X为A.B.X q。 -/
abbrev X (q : Nat.Primes) := A.B.X q
/-- 要求A.B.toGsGeo.StepGen。 -/
abbrev StepGen (S : A.M.Sub Unit) : Prop := A.B.toGsGeo.StepGen S
/-- 要求Set.range等条件同时成立。 -/
def IsFinGenerated (y : A.M.F) : Prop := (Set.range y.step).Finite ∧ ∀ a, A.StepGen (y.step a)
/-- 取cardPos2为(A.arActA.hom g).app Unit T。 -/
abbrev cardPos2 (g : sgEquiv) (T : A.M.Sub Unit) : A.M.Sub Unit := (A.arActA.hom g).app Unit T
/-- 取idlEqP为A.dg.deg S。 -/
def idlEqP (S : A.M.Sub Unit) : ℝ := A.dg.deg S
/-- 以积分定义D。 -/
def D (y : A.M.F) : ℝ := -∫ a, A.idlEqP (y.step a)
/-- 取对数定义poly2。 -/
def poly2 (q : Nat.Primes) (n : A.X q) (T : A.M.Sub Unit) : ℝ := A.idlEqP T + Real.log q * A.B.grpPrimes q T n
/-- 取对数定义logAux_2。 -/
def logAux_2 (q : Nat.Primes) (n : A.X q) (y : A.M.F) : ℝ := A.D y - Real.log q * (A.natNeEval2 q).b y n
/-- 由A.B.mass推出A.M.mass为一。 -/
theorem mass : A.M.mass = 1 := A.B.mass
/-- 由2推出A.dim至少为一。 -/
theorem one_le_dim : 1 ≤ A.dim := Nat.one_le_cast.2 Module.finrank_pos
/-- 由A.B.rank_red推出秩恒等式。 -/
theorem rank_red (P : A.prodMes) (S : A.M.Sub Unit) : FMS.rank (M := (A.rkBd P).M) (A.polyE P S) = FMS.rank S :=
  A.B.rank_red P S
/-- 由A.B.redEqTop2推出A.polyE恒等式。 -/
theorem redEqTop2 (P : A.prodMes) : A.polyE P ⊤ = ⊤ := A.B.redEqTop2 P
/-- 由A.B.red_act推出基数恒等式。 -/
theorem red_act (P : A.prodMes) (g : sgEquiv) (S : A.M.Sub Unit) : A.polyE P (A.cardPos2 g S) =
    ((A.rkBd P).act.hom g).app Unit (A.polyE P S) :=
  A.B.red_act P g Unit S
/-- 改写后证明A.idlEqP为零。 -/
theorem degEqZero2 : A.idlEqP ⊤ = 0 := by
  rw [idlEqP, ← A.B.ext_top, A.dg.hDegEq _ AGG.sub24, A.d₀.degEqZero2]
/-- 用外延性验证A.idlEqP为零。 -/
theorem degEqZero : A.idlEqP ⊥ = 0 := by
  rw [idlEqP, ← L2F.bot2 (L' := A.M.Sub Unit) A.B.ext A.B.hEqAux_11,
      A.dg.hDegEq _ AGG.sub21, A.d₀.degEqZero]
/-- 由A.dg.nonpos推出A.idlEqP非正。 -/
theorem sMonNonpos {S : A.M.Sub Unit} (h : A.StepGen S) : A.idlEqP S ≤ 0 := A.dg.nonpos S h
/-- 由A.dg.act推出基数恒等式。 -/
theorem cardPosEq (g : sgEquiv) {S : A.M.Sub Unit} (h : A.StepGen S) : A.idlEqP (A.cardPos2 g S) = A.idlEqP S :=
  A.dg.act g S h
/-- 由A.B.localAct推出A.natNeEval2恒等式。 -/
theorem intE3 (ℓ) (g : sgEquiv) (n : A.X ℓ) :
    (A.natNeEval2 ℓ).intE (g • n) = (A.natNeEval2 ℓ).intE n ∧ g • (L2Pt.o : A.X ℓ) = L2Pt.o :=
  ⟨(A.B.localAct ℓ).intE g n.pt.2, (A.B.localAct ℓ).baseActEq g⟩
/-- 用外延性验证A.natNeEval2恒等式。 -/
private theorem hyRangeEq (ℓ) (g : sgEquiv) {y : A.M.F} (hy : (Set.range y.step).Finite) :
    (A.natNeEval2 ℓ).realizeFiltration (A.toGsGeo.actFil g y) = (A.B.localAct ℓ).shiftBdSubty g ((A.natNeEval2 ℓ).realizeFiltration y) := by
  have hy' : (Set.range (A.toGsGeo.actFil g y).step).Finite :=
    (hy.image ((A.arActA.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩)
  have hC : ∀ S, (A.natNeEval2 ℓ).realize S ∈ (A.natNeEval2 ℓ).T.C Unit := fun S => ((A.natNeEval2 ℓ).pure S).1
  refine L2Pt.ext (Subtype.ext ((A.B.localAct ℓ).app16 g
      (fun β => (A.natNeEval2 ℓ).T.scaleC _ _ (hC _))
    ((A.natNeEval2 ℓ).T.L_le_C _ ((A.natNeEval2 ℓ).realizeFiltration y).pt.2) ((A.natNeEval2 ℓ).T.L_le_C _ ((A.natNeEval2 ℓ).realizeFiltration _).pt.2)
        ((A.natNeEval2 ℓ).isLUB_realizeFilt y hy) ?_))
  simp only [(A.B.localAct ℓ).scale g _ _ (hC _)]
  simpa only [← A.B.realize_eq_pl, A.B.localAct_realize, GsGeo.stepEqAct] using (A.natNeEval2 ℓ).isLUB_realizeFilt _ hy'
/-- 改写后证明A.natNeEval2恒等式。 -/
theorem placeEq (ℓ) (g : sgEquiv) (y z : A.M.F) (n : A.X ℓ) :
    (A.natNeEval2 ℓ).isUnitIffEval (A.toGsGeo.actFil g y) = g • (A.natNeEval2 ℓ).isUnitIffEval y ∧
    (A.natNeEval2 ℓ).b (A.toGsGeo.actFil g z) (g • n) = (A.natNeEval2 ℓ).b z n := by
  have key := (A.natNeEval2 ℓ).contPlaceEq _ ((A.B.localAct ℓ).iso3 g) (A.toGsGeo.actFil g)
    (A.toGsGeo.isoAux2 g).continuous (A.toGsGeo.sgAbsEq g)
    (fun y => by rw [L2F.negShift, L2F.negShift, A.toGsGeo.sgMatEq, A.toGsGeo.natAbs3])
    fun _ hy => A.hyRangeEq ℓ g hy
  exact ⟨(key y n).1, (key z n).2⟩
variable {A}
/-- 由bot推出A.StepGen。 -/
theorem sub21 : A.StepGen ⊥ := SMS.GeneratedBy.bot Unit
/-- 由top推出A.StepGen。 -/
theorem sub24 : A.StepGen ⊤ := SMS.GeneratedBy.top Unit
/-- 由inf推出A.StepGen。 -/
theorem smsInf {S S' : A.M.Sub Unit} (h : A.StepGen S) (h' : A.StepGen S') : A.StepGen (S ⊓ S') :=
  SMS.GeneratedBy.inf h h'
/-- 由sup推出A.StepGen。 -/
theorem smsSup {S S' : A.M.Sub Unit} (h : A.StepGen S) (h' : A.StepGen S') : A.StepGen (S ⊔ S') :=
  SMS.GeneratedBy.sup h h'
/-- 由h.arActA推出A.StepGen。 -/
theorem actApp (g : sgEquiv) {S : A.M.Sub Unit} (h : A.StepGen S) : A.StepGen (A.cardPos2 g S) := h.arActA g
variable {y z : A.M.F} {δ : ℝ}
/-- 由fin.insert推出A.IsFinGenerated。 -/
theorem IsFinGenerated.totalEqC {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.StepGen S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.IsFinGenerated y := by
  refine ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 h), fun a => ?_⟩
  rcases h a with e | e | e
  exacts [e ▸ sub24, e ▸ sub21, hs _ e]
/-- 由totalEqC推出A.IsFinGenerated。 -/
theorem IsFinGenerated.subBd6 (hz : A.IsFinGenerated z) (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b =
    y.step a) :
    A.IsFinGenerated y :=
  IsFinGenerated.totalEqC hz.1 (Set.forall_mem_range.2 hz.2) h
/-- 改写后证明A.IsFinGenerated。 -/
theorem IsFinGenerated.aevalIff : A.IsFinGenerated 0 :=
  IsFinGenerated.totalEqC Set.finite_empty (by simp) fun a => by rw [L2F.stepEqBot]; split_ifs <;> simp
/-- 改写后证明A.IsFinGenerated。 -/
theorem IsFinGenerated.adjTop {S : A.M.Sub Unit} (h : A.StepGen S) : A.IsFinGenerated (L2F.ofLatEl S) :=
  IsFinGenerated.totalEqC (Set.finite_singleton S) (by simpa using h) fun a => by
    rw [L2F.stepEqBot2]; split_ifs <;> simp
/-- 改写后证明A.IsFinGenerated。 -/
theorem IsFinGenerated.smul (h : A.IsFinGenerated y) (ξ : ℝ≥0) : A.IsFinGenerated (ξ • y) := by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RMA.zero_smul']; exact IsFinGenerated.aevalIff
  · exact h.subBd6 fun a => .inr (.inr ⟨_, (L2F.stepBd hξ y a).symm⟩)
/-- 由定义得A.IsFinGenerated。 -/
theorem IsFinGenerated.natAbsA (h : A.IsFinGenerated y) (c : ℝ) : A.IsFinGenerated (y.shift c) :=
  h.subBd6 fun _ => .inr (.inr ⟨_, rfl⟩)
/-- 改写后证明A.IsFinGenerated。 -/
theorem IsFinGenerated.inlLeDist (h : A.IsFinGenerated y) (a : ℝ≥0) : A.IsFinGenerated (y.truncate a) :=
  h.subBd6 fun b => by rw [L2F.stepE]; split_ifs <;> simp
/-- 由定义得A.IsFinGenerated。 -/
theorem IsFinGenerated.inlBd (h : A.IsFinGenerated y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.IsFinGenerated (y.discretize δ θ hδ) :=
  h.subBd6 fun _ => .inr (.inr ⟨_, rfl⟩)
/-- 由定义得A.IsFinGenerated。 -/
theorem IsFinGenerated.valStrictBd (h : A.IsFinGenerated y) (g : sgEquiv) : A.IsFinGenerated (A.toGsGeo.actFil g y) :=
  ⟨(h.1.image ((A.arActA.hom g).app Unit)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => actApp g (h.2 a)⟩
/-- 由L2F.rangeStep4推出A.IsFinGenerated。 -/
theorem IsFinGenerated.box (h : A.IsFinGenerated y) (h' : A.IsFinGenerated z) : A.IsFinGenerated ((APF.RMA.box (y) (z))) :=
  ⟨L2F.rangeStep4 h.1 h'.1, L2F.stepMem (𝒟 := {S | A.StepGen S})
      (fun _ => FMS.smsSSup)
    (fun _ => FMS.smsSInf) h.1 h'.1 h.2 h'.2⟩
section Reduction
variable (P : A.prodMes)
/-- 由定义得A.reduceFil恒等式。 -/
theorem resEqRed (y : A.M.F) (a : ℝ) : (A.reduceFil P y).step a = A.polyE P (y.step a) := rfl
/-- 由lipschitzOneEq推出A.reduceFil恒等式。 -/
theorem resE (ξ : ℝ≥0) (y : A.M.F) : A.reduceFil P (ξ • y) = ξ • A.reduceFil P y :=
  L2F.lipschitzOneEq _ _ _ ξ y
/-- 由定义得A.reduceFil恒等式。 -/
theorem res9 (y : A.M.F) (c : ℝ) : A.reduceFil P (y.shift c) = (A.reduceFil P y).shift c := rfl
/-- 由L2F.stepIteEq2推出A.reduceFil恒等式。 -/
theorem res10 (y : A.M.F) (a : ℝ≥0) : A.reduceFil P (y.truncate a) = (A.reduceFil P y).truncate a :=
  L2F.stepIteEq2 _ _ _ a y
/-- 逐点验证A.reduceFil恒等式。 -/
theorem res5 (g : sgEquiv) (y : A.M.F) : A.reduceFil P (A.toGsGeo.actFil g y) =
    (A.rkBd P).actFil g (A.reduceFil P y) :=
  L2F.ext (funext fun a => A.red_act P g (y.step a))
/-- 由L2F.stepIteEq推出A.reduceFil恒等式。 -/
theorem resEqRed2 (S : A.M.Sub Unit) : A.reduceFil P (L2F.ofLatEl S) = L2F.ofLatEl (A.polyE P S) :=
  L2F.stepIteEq _ _ _ S
/-- 由L2F.msSndEq推出A.reduceFil恒等式。 -/
theorem resE2 (y : A.M.F) : (A.reduceFil P y).mom1 = y.mom1 := L2F.msSndEq _ _ _ y
/-- 由L2F.mat18推出radius恒等式。 -/
theorem res3 (y : A.M.F) : radius (A.reduceFil P y) = radius y := (L2F.mat18 _ _ _ y y).2
/-- 由lipschitzWithA推出LipschitzWith。 -/
theorem distBd3 : LipschitzWith 1 (A.reduceFil P) := L2F.lipschitzWithA _ (A.rank_red P) (A.redEqTop2 P)
/-- 由L2F.mat18推出cPair的上界。 -/
theorem matBd4 (y z : A.M.F) : cPair y z ≤ cPair (A.reduceFil P y) (A.reduceFil P z) :=
  (L2F.mat18 _ _ _ y z).1
/-- 由congrArg推出BinFm.IntStep。 -/
theorem suppRes {y : A.M.F} {R : ℕ} (h : BinFm.IntStep y R) : BinFm.IntStep (A.reduceFil P y) R :=
  ⟨fun a => congrArg (A.polyE P) (h.1 a), (congrArg (A.polyE P) h.2.1).trans (A.redEqTop2 P),
    (congrArg (A.polyE P) h.2.2).trans (L2F.bot2 _ (A.rank_red P))⟩
/-- 逐点验证A.reduceFil恒等式。 -/
theorem resEq_27 (y : A.A₀.M.F) : A.reduceFil P (A.B.derivationAux_8 y) = A.A₀.reduceFil P.1 y :=
  L2F.ext (funext fun _ => A.B.hRedEq P _)
end Reduction
section Height
variable (A)
variable {y z : A.M.F}
/-- 由L2F.intgGtStep3推出Integrable。 -/
theorem intgGtDeg (h : A.IsFinGenerated y) : Integrable fun a => A.idlEqP (y.step a) :=
  L2F.intgGtStep3 h.1 A.idlEqP A.degEqZero A.degEqZero2
/-- 由neg_nonneg.2推出A.D非负。 -/
theorem valNonneg4 (h : A.IsFinGenerated y) : 0 ≤ A.D y :=
  neg_nonneg.2 (integral_nonpos fun a => A.dg.nonpos _ (h.2 a))
/-- 化简后证明A.D为零。 -/
theorem depEqOne : A.D 0 = 0 := by
  simp only [D, L2F.stepEqBot, apply_ite A.idlEqP, A.degEqZero2, A.degEqZero, ite_self, integral_zero,
      neg_zero]
/-- 逐点验证A.D恒等式。 -/
theorem degE {S : A.M.Sub Unit} : A.D (L2F.ofLatEl S) = -A.idlEqP S := by
  have e : (fun a => A.idlEqP ((L2F.ofLatEl S).step a)) = (Set.Ioc 0 1).indicator fun _ => A.idlEqP S := by
    funext a
    rcases le_or_gt a 0 with h₀ | h₀
    · rw [L2F.stepEqTop S h₀, A.degEqZero2, Set.indicator_of_notMem (show a ∉ Set.Ioc (0 : ℝ) 1 from fun h => h.1.not_ge h₀)]
    rcases le_or_gt a 1 with h₁ | h₁
    · rw [L2F.stepEqS S h₀ h₁, Set.indicator_of_mem (Set.mem_Ioc.2 ⟨h₀, h₁⟩)]
    · rw [L2F.stepEqBot3 S h₁, A.degEqZero, Set.indicator_of_notMem (show a ∉ Set.Ioc (0 : ℝ) 1 from fun h => h.2.not_gt h₁)]
  rw [D, e, integral_indicator_const _ measurableSet_Ioc]
  simp
/-- 化简后证明A.D恒等式。 -/
theorem actAbsEq (g : sgEquiv) (h : A.IsFinGenerated y) : A.D (A.toGsGeo.actFil g y) = A.D y := by
  simp only [D, idlEqP, GsGeo.stepEqAct, A.dg.act g _ (h.2 _)]
/-- 改写后证明A.D恒等式。 -/
theorem natAbsEqMul2 (ξ : ℝ≥0) (c : ℝ) (y : A.M.F) : A.D ((ξ • y).shift c) = ξ * A.D y := by
  have shift : A.D ((ξ • y).shift c) = A.D (ξ • y) :=
    congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.idlEqP ((ξ • y).step a)) c)
  rw [shift]
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [RMA.zero_smul', A.depEqOne, NNReal.coe_zero, zero_mul]
  · simp only [D, L2F.stepBd hξ]
    rw [Measure.integral_comp_div fun a => A.idlEqP (y.step a), NNReal.abs_eq, smul_eq_mul, mul_neg]
/-- 改写后证明所需的θ存在。 -/
theorem mul24 (h : A.IsFinGenerated y) (hδ : 0 < δ) : ∃ θ ∈ Set.Ico 0 δ, A.D (y.discretize δ θ hδ) ≤
    A.D y := by
  simpa only [D, integral_neg] using L2F.inlBdLeStep h.1 hδ (fun S => -A.idlEqP S)
      (by rw [A.degEqZero, neg_zero])
    (by rw [A.degEqZero2, neg_zero]) fun a => neg_nonneg.2 (A.dg.nonpos _ (h.2 a))
/-- 化简后证明A.D的上界。 -/
theorem negLeNegMonoLe (h : A.IsFinGenerated y) (a : ℝ≥0) : A.D (y.truncate a) ≤ A.D y := by
  refine neg_le_neg (integral_mono (A.intgGtDeg h) (A.intgGtDeg (h.inlLeDist a)) fun b => ?_)
  simp only [L2F.stepE]
  split_ifs
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.degEqZero2.symm
  · exact le_rfl
  · exact (A.dg.nonpos _ (h.2 b)).trans_eq A.degEqZero.symm
/-- 由congrArg推出A.D恒等式。 -/
theorem natAbs5 (y : A.M.F) (c : ℝ) : A.D (y.shift c) = A.D y :=
  congrArg Neg.neg (integral_sub_right_eq_self (fun a => A.idlEqP (y.step a)) c)
/-- 由线性关系推出所需的y'存在。 -/
theorem suppLeDist (xEqZero : A.IsFinGenerated y) {r : ℝ} (hy : y.LowS r) (t : ℝ≥0) :
    ∃ y', A.IsFinGenerated y' ∧ BinFm.IntStep y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ A.D y' ≤ t * A.D y ∧
        dist y' (t • y) ≤ 2 := by
  have mass : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  obtain ⟨θ, hθ, hD⟩ := A.mul24 (xEqZero.smul t) one_pos
  refine ⟨((t • y).discretize 1 θ one_pos).shift (-θ), ((xEqZero.smul t).inlBd θ one_pos).natAbsA _,
    TransIsLtOne.inlOnePos (hy.smul t) hθ, ?_, ?_⟩
  · rw [natAbs5, ← A.natAbsEqMul2 t 0 y, L2F.natAbsEqX]
    exact hD
  · have shift := L2F.dist14 mass ((t • y).discretize 1 θ one_pos) (-θ)
    have round := L2F.distLeMul (θ := θ) one_pos (t • y)
    rw [mass, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).discretize 1 θ one_pos).shift (-θ)) ((t • y).discretize 1 θ one_pos)
        (t • y), hθ.2]
end Height
end SmMask
end Arithmetic.AllDegreesForm.BigOperatorsLam
end
end

/- P.M54509 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BoundCond
open APF APF.Ultralimits APF.PPM RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)
/-- 要求差的上界。 -/
def NumberFieldMvPolyCond_2 : Prop := ∀ (d b b' : ℝ), 0 < d →
  |gsReal d b - gsReal d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))
/-- 要求val恒等式。 -/
def cardOnePt : Prop := ∀ (L : Type) [CRL L] (y : L2F L) (v : ℝ≥0), 0 < v →
  y.rankMes = ProbabilityTheory.gaussianReal 0 v → ∀ c : ℝ, val (y.step c) = gsReal (Real.sqrt v) c
/-- 要求rkDist的上界。 -/
def GsDist : Prop := ∀ (L : Type) [CRL L] (x w : L2F L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.rankMes = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
  rkDist (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)
/-- 要求rkDist的上界。 -/
def subringAux_45 : Prop := ∀ (A : AGG) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0)
    (e r b : ℝ), 0 < v → 0 < r →
  w.rankMes = ProbabilityTheory.gaussianReal 0 v → dist (A.reduceFil P y) w ≤ e →
  rkDist (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)
end Arithmetic.E.BoundCond
namespace Arithmetic.E.BoundCond
/-- 要求该结论。 -/
def StabSubringCond : Prop := SubDegCond → uniformPointsIffValRing
/-- 要求该结论。 -/
def LieSubringCond : Prop := lieAux → SubDegCond → uniformPointsIffValRing → AlgebraicNumbersIsCMCond
/-- 要求R2Core。 -/
def CoefficientNormFamCond : Prop := R1A → R2Core
/-- 要求GsDist。 -/
def SubringSublatticeSubCond : Prop := NumberFieldMvPolyCond_2 → cardOnePt → GsDist
/-- 要求subringAux_45。 -/
def SubringSublatticeSubCond_2 : Prop := GsDist → subringAux_45
end Arithmetic.E.BoundCond
end
end
end

/- P.M36062 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BoundCond
open APF APF.Ultralimits APF.PPM RMA RLat
/-- 由线性关系推出SubDegCond。 -/
theorem hUSup : SubDegCond := by
  intro A d U U' hU hU'
  have sup := d.degBd hU hU'
  rw [Fintype.card_unit, Nat.cast_one] at sup
  have h0 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.locJoinDefect ℓ U U' :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs := d.nonpos _ (AGG.smsSup hU hU')
  have hi := d.nonpos _ (AGG.smsInf hU hU')
  unfold primesLog_3
  exact ⟨h0, by linarith, by linarith, by linarith⟩
/-- 用归纳法证明StabSubringCond。 -/
theorem atomDeg : StabSubringCond := by
  intro hI A d α f D x hx
  induction x with
  | atom a =>
    obtain ⟨expAux_15, ha⟩ := hx
    refine ⟨expAux_15, ?_⟩
    change -d.deg (f a) + 4 ≤ ((1 : ℕ) : ℝ) * (D + 4)
    rw [Nat.cast_one, one_mul]
    linarith
  | sup y z ih ih' =>
    obtain ⟨wyA, valueEqZero_14⟩ := ih hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := ih' hx.2
    obtain ⟨-, -, h, -⟩ := hI A d _ _ wyA wz
    refine ⟨AGG.smsSup wyA wz, ?_⟩
    change -d.deg (y.eval f ⊔ z.eval f) + 4 ≤ ((submAux_177 y + submAux_177 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
  | inf y z ih ih' =>
    obtain ⟨wyA, valueEqZero_14⟩ := ih hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := ih' hx.2
    obtain ⟨-, -, -, h⟩ := hI A d _ _ wyA wz
    refine ⟨AGG.smsInf wyA wz, ?_⟩
    change -d.deg (y.eval f ⊓ z.eval f) + 4 ≤ ((submAux_177 y + submAux_177 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
/-- 由Real.log_le_log推出对数的上界。 -/
private theorem logBound_65 (P : Nat.Primes) : Real.log 2 ≤ Real.log (P : ℕ) :=
  Real.log_le_log two_pos (by exact_mod_cast P.2.two_le)
/-- 改写后证明对数的上界。 -/
private theorem logBound_195 {f : Nat.Primes → ℝ} {η : ℝ} (hη : 0 < η) (P : Nat.Primes)
    (h : η < f P) :
    η * Real.log 2 ≤ Real.log (P : ℕ) * f P := by
  rw [mul_comm η]
  exact mul_le_mul (logBound_65 P) h.le hη.le ((Real.log_pos one_lt_two).le.trans (logBound_65 P))
/-- 用反证法证明lieAux。 -/
theorem logMulPos_2 : lieAux := by
  intro f X η hf hs hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have ev := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hc)
  have hfin : {P : Nat.Primes | η < f P}.Finite :=
    (Filter.eventually_cofinite.1 ev).subset fun P hP => not_lt.2 (logBound_195 hη P hP)
  refine ⟨hfin.toFinset, ?_, fun P hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc (hfin.toFinset.card : ℝ) * (η * Real.log 2) = ∑ P ∈ hfin.toFinset, η * Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ hfin.toFinset, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum fun P hP => logBound_195 hη P (hfin.mem_toFinset.1 hP)
      _ ≤ ∑' P : Nat.Primes, Real.log (P : ℕ) * f P :=
          hs.sum_le_tsum _ fun P _ => mul_nonneg
              ((Real.log_pos one_lt_two).le.trans (logBound_65 P)) (hf P)
      _ ≤ X := hX
  · by_contra h
    exact hP (hfin.mem_toFinset.2 (not_le.1 h))
/-- 用反证法证明PrimesLogCond。 -/
theorem logMulPos : PrimesLogCond := by
  classical
  intro s f X η hf hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  refine ⟨s.filter fun P => η < f P, Finset.filter_subset _ _, ?_, fun P hPs hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc ((s.filter fun P => η < f P).card : ℝ) * (η * Real.log 2)
          = ∑ P ∈ s.filter fun P => η < f P, η * Real.log 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ s.filter fun P => η < f P, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum fun P hP => logBound_195 hη P (Finset.mem_filter.1 hP).2
      _ ≤ ∑ P ∈ s, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ =>
            mul_nonneg ((Real.log_pos one_lt_two).le.trans (logBound_65 P)) (hf P hP)
      _ ≤ X := hX
  · by_contra h
    exact hP (Finset.mem_filter.2 ⟨hPs, not_le.1 h⟩)
/-- 验证所需的a存在。 -/
private theorem submForAllData {α : Type} {q : α → Prop} : ∀ {x : sm6 α}, x.ForAllA q → ∃ a, q a
  | .atom a, h => ⟨a, h⟩
  | .sup x _, h => submForAllData (x := x) h.1
  | .inf x _, h => submForAllData (x := x) h.1
/-- 用归纳法证明所需的B存在。 -/
private theorem mulBoundAux_251 (lieAux_141 : lieAux) (hI : SubDegCond) (hW : uniformPointsIffValRing) (A : AGG) (d : ArakDeg A)
    {α : Type}
    (f : α → A.M.Sub Unit) (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (x : sm6 α)
    (hx : x.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a))) (hN : (submAux_177 x : ℝ) ≤ N) :
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤
        ((submAux_177 x : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → submAux_191 A P f x ≤ ((submAux_177 x : ℝ) - 1) * η := by
  classical
  induction x with
  | atom a =>
    refine ⟨∅, ?_, fun P _ => ?_⟩
    · change ((∅ : Finset Nat.Primes).card : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * _
      simp
    · change (0 : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * η
      simp
  | sup y z ih ih' =>
    have en : ((submAux_177 (sm6.sup y z) : ℕ) : ℝ) = submAux_177 y + submAux_177 z := by
      change ((submAux_177 y + submAux_177 z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (submAux_177 y : ℝ) + submAux_177 z ≤ N := en ▸ hN
    have hCastNonnegEq_29 : (0 : ℝ) ≤ submAux_177 y := Nat.cast_nonneg _
    have neIffSubring : (0 : ℝ) ≤ submAux_177 z := Nat.cast_nonneg _
    obtain ⟨hIh, hBy, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨BoundedDegreeCond_3, hunitAux_5, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨wyA, valueEqZero_14⟩ := hW A d α f D y hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ wyA wz
    unfold primesLog_3 at hi
    have transcendentalZMod : ((submAux_177 y : ℝ) + submAux_177 z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨EffectiveFormInjectiveCond, isOpenAux_33, ho⟩ := lieAux_141 (fun P => A.locJoinDefect P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (AddNeTopLeAdd.summGtLog3 d wyA wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.locJoinDefect P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨hIh ∪ BoundedDegreeCond_3 ∪ EffectiveFormInjectiveCond, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (hIh ∪ BoundedDegreeCond_3) EffectiveFormInjectiveCond
      have c2 := Finset.card_union_le hIh BoundedDegreeCond_3
      have hc : ((hIh ∪ BoundedDegreeCond_3 ∪ EffectiveFormInjectiveCond).card : ℝ) ≤ hIh.card + BoundedDegreeCond_3.card + EffectiveFormInjectiveCond.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have e3A : A.locJoinDefect P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change submAux_191 A P f y + submAux_191 A P f z + A.locJoinDefect P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith
  | inf y z ih ih' =>
    have en : ((submAux_177 (sm6.inf y z) : ℕ) : ℝ) = submAux_177 y + submAux_177 z := by
      change ((submAux_177 y + submAux_177 z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (submAux_177 y : ℝ) + submAux_177 z ≤ N := en ▸ hN
    have hCastNonnegEq_29 : (0 : ℝ) ≤ submAux_177 y := Nat.cast_nonneg _
    have neIffSubring : (0 : ℝ) ≤ submAux_177 z := Nat.cast_nonneg _
    obtain ⟨hIh, hBy, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨BoundedDegreeCond_3, hunitAux_5, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨wyA, valueEqZero_14⟩ := hW A d α f D y hx.1
    obtain ⟨wz, totalDegreeEqElim⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ wyA wz
    unfold primesLog_3 at hi
    have transcendentalZMod : ((submAux_177 y : ℝ) + submAux_177 z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨EffectiveFormInjectiveCond, isOpenAux_33, ho⟩ := lieAux_141 (fun P => A.locJoinDefect P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (AddNeTopLeAdd.summGtLog3 d wyA wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.locJoinDefect P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨hIh ∪ BoundedDegreeCond_3 ∪ EffectiveFormInjectiveCond, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (hIh ∪ BoundedDegreeCond_3) EffectiveFormInjectiveCond
      have c2 := Finset.card_union_le hIh BoundedDegreeCond_3
      have hc : ((hIh ∪ BoundedDegreeCond_3 ∪ EffectiveFormInjectiveCond).card : ℝ) ≤ hIh.card + BoundedDegreeCond_3.card + EffectiveFormInjectiveCond.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have e3A : A.locJoinDefect P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change submAux_191 A P f y + submAux_191 A P f z + A.locJoinDefect P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith
/-- 由线性关系推出LieSubringCond。 -/
theorem nonposMulBound : LieSubringCond := by
  intro lieAux_141 hI hW A d α f D η x hx hη
  obtain ⟨a, expAux_15, ha⟩ := submForAllData hx
  have hD : 0 ≤ D := by linarith [d.nonpos _ expAux_15]
  obtain ⟨B, hB, hP⟩ := mulBoundAux_251 lieAux_141 hI hW A d f D η (submAux_177 x) hη (by linarith) x hx le_rfl
  have hn : (0 : ℝ) ≤ submAux_177 x := Nat.cast_nonneg _
  have hK : 0 ≤ (4 + (submAux_177 x : ℝ) * (D + 4)) / (η * Real.log 2) :=
    div_nonneg (add_nonneg (by norm_num) (mul_nonneg hn (by linarith)))
      (mul_pos hη (Real.log_pos one_lt_two)).le
  refine ⟨B, ?_, fun P h => (hP P h).trans (by linarith)⟩
  rw [mul_div_assoc]
  linarith
end Arithmetic.E.BoundCond
end
end
end

/- P.M27997 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
/-- 改写后证明属于Finset.Ioc。 -/
theorem iocEq_7 (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
      Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]
/-- 改写后证明属于Finset.Ioc。 -/
theorem iocEq_8 (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl
/-- 改写后证明sumSm2恒等式。 -/
theorem stepEq_31 {A : AGG} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [Ultralimits.AMAlg.step10]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]
/-- 由线性关系推出积分恒等式。 -/
theorem stepEq_58 {A : AGG} {y : A.M.F} {R : ℕ} (hy : BinFm.IntStep y R)
    (a : ℤ) (L : ℕ)
    (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ c, χ (y.step c) = (∫ c, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
  have toExtAux_19 : BinFm.IntStep y (R + L + a.natAbs) := hy.lam2 (by omega)
  have hrM : BinFm.IntStep (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) (R + L + a.natAbs) :=
    (Ultralimits.AMAlg.suppMonomial10 a L hy).lam2 (by omega)
  have hyI := toExtAux_19.stepEqIoc χ h₀ h₁
  have hCircleMapEq_2 : ∫ c, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c) =
      ∑ i ∈ Finset.Ioc (-((R + L + a.natAbs : ℕ) : ℤ)) ((R + L + a.natAbs : ℕ) : ℤ),
        χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) := hrM.stepEqIoc χ h₀ h₁
  have hM : ((R + L + a.natAbs : ℕ) : ℤ) = R + L + |a| := by
    simp only [Nat.cast_add, Int.natCast_natAbs]
  rw [hM] at hyI hCircleMapEq_2
  have hR0Aux : (0 : ℤ) ≤ R := Nat.cast_nonneg R
  have hL0Aux : (0 : ℤ) ≤ L := Nat.cast_nonneg L
  have key : ∀ M : ℤ, -M ≤ a → a + L ≤ M → (R : ℤ) ≤ M →
      ∑ i ∈ Finset.Ioc (-M) M, χ (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) M, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
    intro M low high primeCond_23
    have zero : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
        Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℤ) < j := by have := (Finset.mem_Ioc.1 hj).1; omega
      have hj' : (R : ℝ) < (j : ℝ) := by exact_mod_cast hj
      rw [hy.exComputableCase.high _ hj', h₀]
    have hyS := iocEq_7 (fun i => χ (y.step (i : ℝ))) low (show a ≤ M by omega)
    have hIocEqEq_2 := iocEq_7 (fun i => χ (y.step (i : ℝ))) (show a ≤ a + L by omega) high
    have hIocEqEq := iocEq_7 (fun j => χ (y.step (j : ℝ))) high (show M ≤ M + L by omega)
    have hrS := iocEq_7 (fun i =>
        χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ))) low
      (show a ≤ M by omega)
    have hsh := iocEq_8 (fun j => χ (y.step (j : ℝ))) a M L
    have below : ∑ i ∈ Finset.Ioc (-M) a, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [stepEq_31, if_pos (Finset.mem_Ioc.1 hi).2]
    have above : ∑ i ∈ Finset.Ioc a M, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by
        rw [stepEq_31, if_neg (not_le.2 (Finset.mem_Ioc.1 hi).1)]
    linarith
  calc ∫ c, χ (y.step c) = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
        χ (y.step (i : ℝ)) := hyI
    _ = ∑ i ∈ Finset.Ioc (-((R : ℤ) + L + |a|)) ((R : ℤ) + L + |a|),
          χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ)) +
          ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) :=
        key _ (by linarith [neg_abs_le a]) (by linarith [le_abs_self a])
            (by linarith [abs_nonneg a])
    _ = (∫ c, χ ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c)) + ∑ i ∈ Finset.Ioc a (a + L),
        χ (y.step (i : ℝ)) :=
        (congrArg (fun t => t + ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ))) hCircleMapEq_2).symm
/-- 逐点验证sumSm2恒等式。 -/
theorem constEq_7 {A : AGG} (a c : ℝ) (k : ℝ≥0) :
    Ultralimits.AMAlg.sumSm2 a k (L2F.const c : A.M.F) = L2F.const (max (min c a) (c + -(k : ℝ))) := by
  apply L2F.ext
  funext t
  rw [Ultralimits.AMAlg.step10, L2F.constEqBot, L2F.constEqBot, L2F.constEqBot]
  have hk : (0 : ℝ) ≤ k := NNReal.coe_nonneg _
  rcases le_or_gt t a with ht | ht
  · rw [if_pos ht]
    refine if_congr ⟨fun h => le_max_of_le_left (le_min h ht), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · exact h.trans (min_le_left _ _)
    · linarith
  · rw [if_neg (not_le.2 ht)]
    refine if_congr ⟨fun h => le_max_of_le_right (by linarith), fun h => ?_⟩ rfl rfl
    rcases le_max_iff.1 h with h | h
    · linarith [min_le_right c a]
    · linarith
/-- 逐点验证PrimesIntegralEqCond。 -/
theorem subBoundSub : PrimesIntegralEqCond := by
  intro A d q n y R L a hn hfin hlab hL
  have existsRangeAtTop : A.IsFinGenerated (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y) :=
      hfin.subBd6 Ultralimits.AMAlg.stepCond_5
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.mass
  have hStepEqEq := stepEq_58 hlab a L (fun S => d.deg S) d.degEqZero d.degEqZero2
  have fEqSum := stepEq_58 hlab a L (fun S => A.grpPrimes q S n) (subEqZero5 q n)
      (subEqZero4 q hn)
  have hIocEq : ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => d.nonpos _ (hfin.2 _)
  refine ⟨existsRangeAtTop, Ultralimits.AMAlg.suppMonomial10 a L hlab, ?_, ?_, ?_, ?_⟩
  · simp only [ArakDeg.D]
    linarith
  · have center : dist y (L2F.const (L2F.mom1 y)) = radius y.negShift := by
      have e := L2F.distEqPow3 hm y (L2F.mom1 y)
      rw [sub_self, zero_pow two_ne_zero, add_zero] at e
      exact (pow_left_inj₀ dist_nonneg (valNN _) two_ne_zero).1 e
    calc radius (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).negShift
        ≤ dist (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y)
            (L2F.const (max (min (L2F.mom1 y) (a : ℝ)) (L2F.mom1 y + -((L : ℝ≥0) : ℝ)))) :=
          L2F.distBd72 hm _ _
      _ = dist (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y)
            (Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) (L2F.const (L2F.mom1 y) : A.M.F)) := by
              rw [constEq_7]
      _ ≤ dist y (L2F.const (L2F.mom1 y)) := Ultralimits.AMAlg.distBd62 _ _
      _ = radius y.negShift := center
  · intro P
    apply L2F.ext
    funext c
    rw [AGG.resEqRed, Ultralimits.AMAlg.step10, Ultralimits.AMAlg.step10]
    split_ifs <;> rfl
  · obtain ⟨c, hc, powMemO⟩ := (Finset.Ioc a (a + L)).exists_max_image
        (fun j : ℤ => poly2 d q n (y.step (j : ℝ)))
      ⟨a + L, Finset.mem_Ioc.2 ⟨by omega, le_rfl⟩⟩
    refine ⟨c, (Finset.mem_Ioc.1 hc).1, (Finset.mem_Ioc.1 hc).2, ?_⟩
    have hSumLeCardNsmulEq := Finset.sum_le_card_nsmul (Finset.Ioc a (a + L))
        (fun j : ℤ => poly2 d q n (y.step (j : ℝ))) _ powMemO
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at hSumLeCardNsmulEq
    have expand : ∑ i ∈ Finset.Ioc a (a + L), poly2 d q n (y.step (i : ℝ)) =
        ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.grpPrimes q (y.step (i : ℝ)) n := by
      simp only [poly2, Finset.sum_add_distrib, Finset.mul_sum]
    have hb : Real.log q * (∫ c, A.grpPrimes q (y.step c) n) =
        Real.log q * (∫ c, A.grpPrimes q ((Ultralimits.AMAlg.sumSm2 (a : ℝ) (L : ℝ≥0) y).step c) n) +
          Real.log q * ∑ i ∈ Finset.Ioc a (a + L), A.grpPrimes q (y.step (i : ℝ)) n := by
      rw [fEqSum, mul_add]
    simp only [logAux_2, ArakDeg.D]
    rw [stepE5 q existsRangeAtTop.1 hn, stepE5 q hfin.1 hn]
    linarith
end Arithmetic.E.ValMvP
end
end

/- P.M28245 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BoundCond
open APF APF.Ultralimits APF.PPM RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)
namespace SumSubtypeOfMemLogNatEqSum
/-- 整理多项式得对数恒等式。 -/
theorem logEq_13 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors)
      (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring
/-- 由sum_le_sum推出属于Real.log。 -/
theorem infLeC {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)
/-- 由mul_nonneg推出乘积非负。 -/
theorem factorizationNonneg {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤ φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)
end SumSubtypeOfMemLogNatEqSum
open SumSubtypeOfMemLogNatEqSum in
/-- 改写后证明E1Core。 -/
theorem exp5 : E1Core := by
  intro A m φ U U' hφ
  refine ⟨?_, ?_⟩
  · unfold logRel
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [logEq_13]
    unfold logRel
    exact infLeC fun ℓ => AddNeTopLeAdd.relBd20 ℓ (factorizationNonneg hφ ℓ) U U'
open SumSubtypeOfMemLogNatEqSum in
/-- 化简后证明EuPl。 -/
theorem e2 : EuPl := by
  intro A m φ U U' hGt_10 hφ
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd55 ℓ (factorizationNonneg hφ ℓ) U U' hGt_10
end Arithmetic.E.BoundCond
end
end
end

/- P.M80397 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
/-- 用反证法证明属于relOver5。 -/
theorem factorizationBound_2 (h5 : matrixLeSubm) {A : AGG} (d : ArakDeg A) {k : ℕ} (E : SuppDeg A k) {s : ℤ}
    {u G : ℕ}
    (hk : 2 ≤ k) (hs : s ≠ 0) (hu : (u : ℤ) ∣ s) (h0 : E.saMvP (0, 1)) (h1 : E.saMvP ((s : ℚ), 1))
    (ℓ : Nat.Primes) (W : Finset ℤ) :
    ∑ a ∈ W, AddNeTopLeAdd.relOver5 ℓ ((G : ℝ) * u.factorization ℓ) ((E.rHBd (0, 1)).step a)
      ((E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k)) ≤ PadicPure.rangeA2 E ℓ := by
  set f : ℤ → ℝ := fun a => AddNeTopLeAdd.relOver5 ℓ ((G : ℝ) * u.factorization ℓ)
      ((E.rHBd (0, 1)).step a)
    ((E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hI0 : BinFm.IntStep (E.rHBd (0, 1)) E.sumR := by
    have h := E.toData.oneInfty (p := ((0 : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData.stepVarEq h0] at h
  have hI1 : BinFm.IntStep (E.rHBd ((s : ℚ), 1)) E.sumR := by
    have h := E.toData.oneInfty (p := ((s : ℚ), (1 : ℚ))) (by simp)
    rwa [E.toData.stepVarEq h1] at h
  have hEBd2 : (0 : ℝ) ≤ G * k := by positivity
  set I : Finset ℤ := (Finset.range (2 * E.sumR)).image (fun j : ℕ => (E.sumR : ℤ) - j) with hI
  have hout : ∀ a, a ∉ I → f a = 0 := by
    intro a ha
    rcases le_or_gt a (-(E.sumR : ℤ)) with h | h
    · have hc : (a : ℝ) ≤ -(E.sumR : ℝ) := by exact_mod_cast h
      have e0 : (E.rHBd (0, 1)).step (a : ℝ) = ⊤ := by
        have h' := (E.rHBd (0, 1)).anti hc
        rw [hI0.2.1] at h'
        exact top_unique h'
      have e1 : (E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k) = ⊤ := by
        have h' := (E.rHBd ((s : ℚ), 1)).anti  (show (a : ℝ) - G * k ≤ -(E.sumR : ℝ) by linarith)
        rw [hI1.2.1] at h'
        exact top_unique h'
      simp only [hf, AddNeTopLeAdd.relOver5, e0,         e1, CSys.subA]
      rw [(A.pl ℓ).T.rel_eq_zero_of_le le_sup_left, ENNReal.toReal_zero]
    · have hR : (E.sumR : ℤ) < a := by
        by_contra h'
        push_neg at h'
        apply ha
        rw [hI, Finset.mem_image]
        exact ⟨(E.sumR - a).toNat, Finset.mem_range.2 (by omega), by omega⟩
      have hc : (E.sumR : ℝ) + 1 ≤ a := by exact_mod_cast hR
      have e0 : (E.rHBd (0, 1)).step (a : ℝ) = ⊥ := by
        have h' := (E.rHBd (0, 1)).anti hc
        rw [hI0.2.2] at h'
        exact le_bot_iff.1 h'
      simp only [hf, AddNeTopLeAdd.relOver5, e0, AGG.subEqBot]
      rw [(A.pl ℓ).T.rel_eq_zero_of_le bot_le, ENNReal.toReal_zero]
  have hvAux : (padicValInt ℓ (u : ℤ) : ℝ) = (u.factorization ℓ : ℝ) := by
    rw [padicValInt.of_nat, Nat.factorization_def _ ℓ.2]
  have hinAux : ∀ j ∈ Finset.range (2 * E.sumR),
      f ((E.sumR : ℤ) - j) ≤ A.localDefect ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) := by
    intro j _
    have complexAux_9 := h5 A k E ℓ s (u : ℤ) j G hk hs hu h0 h1
    rw [hvAux] at complexAux_9
    have hNeA : A.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) ≠ ⊤ :=
      AGG.matNe ℓ (d.summable _ _ (AGG.finA E.toData E.fin (j + 1)))
    simp only [hf, AddNeTopLeAdd.relOver5, AGG.toRealE]
    push_cast
    exact ENNReal.toReal_mono hNeA complexAux_9
  calc ∑ a ∈ W, f a = ∑ a ∈ W ∩ I, f a :=
        (Finset.sum_subset Finset.inter_subset_left fun a ha hna =>
          hout a fun hI' => hna (Finset.mem_inter.2 ⟨ha, hI'⟩)).symm
    _ ≤ ∑ a ∈ I, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun a _ _ =>
            ENNReal.toReal_nonneg
    _ = ∑ j ∈ Finset.range (2 * E.sumR), f ((E.sumR : ℤ) - j) :=
        Finset.sum_image fun x _ y _ hxy => by simpa using hxy
    _ ≤ ∑ j ∈ Finset.range (2 * E.sumR), A.localDefect ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) :=
        Finset.sum_le_sum hinAux
    _ = PadicPure.rangeA2 E ℓ := rfl
/-- 由整数约束推出ArithCond_153。 -/
theorem boundCondLogRel : ArithCond_153 := by
  intro h1 h5 A d k E s u G L a₀ hk hs hu h0 hs1 hL
  set f : ℤ → ℝ := fun a => BoundCond.logRel A u G ((E.rHBd (0, 1)).step a)
    ((E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k)) with hf
  have hsum : ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a ≤ inrEqSubm d E := by
    calc ∑ a ∈ Finset.Ioc a₀ (a₀ + L), f a
        = ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 u, Real.log ℓ * ∑ a ∈ Finset.Ioc a₀ (a₀ + L),
            AddNeTopLeAdd.relOver5 ℓ ((G : ℝ) * u.factorization ℓ) ((E.rHBd (0, 1)).step a)
              ((E.rHBd ((s : ℚ), 1)).step ((a : ℝ) - G * k)) := by
          simp only [hf, BoundCond.logRel, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 u, Real.log ℓ * PadicPure.rangeA2 E ℓ :=
          Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left
            (factorizationBound_2 h5 d E hk hs hu h0 hs1 ℓ _) (Real.log_natCast_nonneg _)
      _ = ∑ ℓ ∈ Ultralimits.IndepH.valEqZero7 u, PadicPure.rangeA2 E ℓ * Real.log ℓ :=
          Finset.sum_congr rfl fun ℓ _ => mul_comm _ _
      _ ≤ inrEqSubm d E := h1 A d k E h0 _
  have hNeA : (Finset.Ioc a₀ (a₀ + L)).Nonempty := ⟨a₀ + 1, Finset.mem_Ioc.2 ⟨by omega, by omega⟩⟩
  obtain ⟨a, ha, hle⟩ := Finset.exists_le_of_sum_le hNeA (f := fun a => (L : ℝ) * f a)
    (g := fun _ => inrEqSubm d E) (by
      rw [← Finset.mul_sum, Finset.sum_const, Int.card_Ioc, nsmul_eq_mul]
      have hc : ((a₀ + L - a₀).toNat : ℝ) = L := by simp
      rw [hc]
      exact mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg _))
  rw [Finset.mem_Ioc] at ha
  exact ⟨a, ha.1, ha.2, hle⟩
end Arithmetic.E.ValMvP
end
end

/- P.M96506 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation.HomMonomialMapFinsuppProd
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux
section degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
/-- 改写后证明两项为零。 -/
theorem aEqZero_6 {σ R : Type} [CommSemiring R] {r : R} {a : σ →₀ ℕ}
    (h : a ∈ (C r : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at h
  split_ifs at h with h'
  · exact h'.symm
  · exact absurd rfl h
/-- 改写后证明idlEqP为零。 -/
theorem depEqZero_4 (ω : ι → ℝ) : idlEqP p ω (0 : ProjH dep) = 0 := by
  rw [idlEqP, map_zero]
/-- 改写后证明和式恒等式。 -/
theorem addEq_99 (ω : ι → ℝ) (a b : ProjH dep) : idlEqP p ω (a + b) = idlEqP p ω a + idlEqP p ω b := by
  rw [idlEqP, idlEqP, idlEqP, map_add]
/-- 改写后证明idlEqP恒等式。 -/
theorem finsuppEqDep (v : inrE dep) : idlEqP p 1 (Finsupp.single v 1) = natBd p v := by
  rw [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp
variable [Fact p.Prime]
/-- 改写后证明属于smDep。 -/
theorem depMembership_5 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : 0 ≤ γ) : (C r : psIdl K dep) ∈ smDep p dep K ω γ :=
  depIffSupp.2 fun a ha => by rw [aEqZero_6 ha, depEqZero_4]; exact hγ
/-- 改写后证明属于smDep3。 -/
theorem depMemSubmDep_15 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : γ ≤ 0) : (C r : psIdl K dep) ∈ smDep3 p dep K ω γ :=
  depIffSupp3.2 fun a ha => by rw [aEqZero_6 ha, depEqZero_4]; exact hγ
/-- 改写后证明属于smDep。 -/
theorem depMembership_2 {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : psIdl K dep) ∈ smDep p dep K ω γ := by
  rw [← C_1]; exact depMembership_5 1 hγ
/-- 改写后证明属于smDep3。 -/
theorem depMemSubmDep_6 {ω : ι → ℝ} {γ : ℝ} (hγ : γ ≤ 0) : (1 : psIdl K dep) ∈ smDep3 p dep K ω γ := by
  rw [← C_1]; exact depMemSubmDep_15 1 hγ
/-- 改写后证明属于smDep。 -/
theorem depMembership_6 [Nontrivial K] {γ : ℝ} (v : inrE dep) (h : natBd p v ≤ γ) :
    (X v : psIdl K dep) ∈ smDep p dep K 1 γ :=
  depIffSupp.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, finsuppEqDep]; exact h
/-- 改写后证明属于smDep3。 -/
theorem depMemSubmDep_14 [Nontrivial K] {γ : ℝ} (v : inrE dep) (h : γ ≤ natBd p v) :
    (X v : psIdl K dep) ∈ smDep3 p dep K 1 γ :=
  depIffSupp3.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, finsuppEqDep]; exact h
/-- 由hQ推出smDep的上界。 -/
theorem depBound {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : smDep p dep K ω γ ≤ smDep p dep K ω γ' :=
  fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 由hQ推出smDep3的上界。 -/
theorem submDepBound_3 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ' ≤ γ) : smDep3 p dep K ω γ ≤ smDep3 p dep K ω γ' :=
  fun _ hQ => depIffSupp3.2 fun a ha => h.trans (depIffSupp3.1 hQ a ha)
end degrees
section natCastNonneg_2
variable {S σ : Type} [CommRing S]
/-- 用归纳法证明属于Φ.F。 -/
theorem powMemMul_7 (Φ : WVD.MulSubgroups S) {γ : ℤ} {x : S} (hx : x ∈ Φ.F γ) (e : ℕ) :
    x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    convert Φ.mul ih hx using 2
    push_cast; ring
/-- 用归纳法证明属于Φ.F。 -/
theorem prodMemSum_2 (Φ : WVD.MulSubgroups S) (s : Finset σ) (x : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ s, x v ∈ Φ.F (γ v)) : ∏ v ∈ s, x v ^ e v ∈ Φ.F (∑ v ∈ s, (e v : ℤ) * γ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert v s hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact Φ.mul (powMemMul_7 Φ (h v (Finset.mem_insert_self _ _)) _)
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))
variable {p : ℕ} [Fact p.Prime]
/-- 用归纳法证明WVD.AnalyticAtH。 -/
theorem finsuppGtPow {Φ : WVD.MulSubgroups S} {m : ℕ} (s : Finset σ) (z : σ → WittVector p S)
    (e : σ → ℕ) {γ : ℤ}
    (h : ∀ v ∈ s, WVD.AnalyticAtH Φ γ m (z v)) :
    WVD.AnalyticAtH Φ (((∑ v ∈ s, e v : ℕ) : ℤ) * γ) m (∏ v ∈ s, z v ^ e v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (WVD.AnalyticAtH.ackMem : WVD.AnalyticAtH Φ 0 m (1 : WittVector p S))
  | insert v s hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact (((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).ofeqA (by push_cast; ring)
end natCastNonneg_2
section mvPolyAux_64
variable (p : ℕ) {ι : Type} {dep : ι → ℕ} {K A : Type} [CommRing K] [CommRing A] [Algebra K A]
/-- 由P.coeff构造addSubgroupDep。 -/
def addSubgroupDep (M : ℝ → Submodule K A) : AddSubgroup (psIdl A dep) := {
  carrier := {P | ∀ J, P.coeff J ∈ M (idlEqP p 1 J)}, add_mem' {a b} ha hb J := by simpa using add_mem (ha J) (hb J)
  zero_mem' J := by simp
  neg_mem' {a} ha J := by simpa using neg_mem (ha J) }
variable {p}
/-- 由定义得属于addSubgroupDep。 -/
theorem coeffIff_14 {M : ℝ → Submodule K A} {P : psIdl A dep} :
    P ∈ addSubgroupDep p M ↔ ∀ J, P.coeff J ∈ M (idlEqP p 1 J) := Iff.rfl
variable (p dep)
/-- 逐点定义mvPolyAux_29。 -/
def mvPolyAux_29 (M : ℤ → ℝ → Submodule K A) (one : (1 : A) ∈ M 0 0)
    (mul : ∀ γ δ s t, M γ s * M δ t ≤ M (γ + δ) (s + t)) : WVD.MulSubgroups (psIdl A dep) where
  F γ := addSubgroupDep p (M γ)
  one := coeffIff_14.2 fun J => by
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, depEqZero_4]; exact one
    · exact zero_mem _
  mul {γ δ a b} ha hb := coeffIff_14.2 fun J => by
    classical
    rw [coeff_mul]
    refine sum_mem fun x hx => ?_
    have hJA : idlEqP p 1 x.1 + idlEqP p 1 x.2 = idlEqP p 1 J := by
      rw [← addEq_99, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    have := mul γ δ _ _ (Submodule.mul_mem_mul (coeffIff_14.1 ha x.1) (coeffIff_14.1 hb x.2))
    rwa [hJA] at this
end mvPolyAux_64
section outPr
variable {p : ℕ} {K : Type} [Field K] {n : ℕ} {ι κ : Type}
variable (p n) in
/-- 用幂运算定义arithSubmMatrix_31。 -/
def arithSubmMatrix_31 : ℝ := (p : ℝ) / (p : ℝ) ^ n
/-- 由positivity推出arithSubmMatrix_31非负。 -/
theorem valueNonneg_115 : 0 ≤ arithSubmMatrix_31 p n := by
  unfold arithSubmMatrix_31; positivity
/-- 整理多项式得natBd恒等式。 -/
theorem inrEq_5 (v : inrE fun _ : ι => n) : natBd p v = (p : ℝ) ^ v.1.2 * arithSubmMatrix_31 p n := by
  simp only [natBd, arithSubmMatrix_31]; ring
variable (p K n ι) in
/-- 按条件分段定义submAux_293。 -/
def submAux_293 (γ : ℤ) (s : ℝ) : Submodule K (MatCoeffCarrier K n ι) := if (γ : ℝ) * arithSubmMatrix_31 p n ≤ s then ⊤ else ⊥
/-- 化简后证明属于submAux_293。 -/
theorem xMemSubm_3 {γ : ℤ} {s : ℝ} {x : MatCoeffCarrier K n ι} (h : (γ : ℝ) * arithSubmMatrix_31 p n ≤ s) :
    x ∈ submAux_293 p K n ι γ s := by
  simp [submAux_293, h]
/-- 化简后证明两项为零。 -/
theorem xEqZero_21 {γ : ℤ} {s : ℝ} {x : MatCoeffCarrier K n ι} (hx : x ∈ submAux_293 p K n ι γ s)
    (h : ¬ (γ : ℝ) * arithSubmMatrix_31 p n ≤ s) : x = 0 := by
  simpa [submAux_293, h] using hx
variable (p K n ι) in
/-- 逐点定义mvPolySubm_2。 -/
def mvPolySubm_2 : WVD.MulSubgroups (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) :=
  mvPolyAux_29 p _ (submAux_293 p K n ι) (xMemSubm_3 (by simp)) fun γ δ s t => by
    by_cases h1 : (γ : ℝ) * arithSubmMatrix_31 p n ≤ s
    · by_cases h2 : (δ : ℝ) * arithSubmMatrix_31 p n ≤ t
      · have h3 : ((γ : ℝ) + δ) * arithSubmMatrix_31 p n ≤ s + t := by linarith
        simp [submAux_293, h1, h2, h3]
      · simp [submAux_293, h2]
    · simp [submAux_293, h1]
/-- 由定义得属于mvPolySubm_2。 -/
theorem coeffIff_7 {γ : ℤ} {P : psIdl (MatCoeffCarrier K n ι) fun _ : ι => n} :
    P ∈ (mvPolySubm_2 p K n ι).F γ ↔ ∀ J, P.coeff J ∈ submAux_293 p K n ι γ (idlEqP p 1 J) := Iff.rfl
variable [Fact p.Prime]
variable (p K n ι) in
/-- 逐点定义mvPolySubmDep。 -/
def mvPolySubmDep : WVD.MulSubgroups (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) :=
  mvPolyAux_29 p _ (fun γ s => smDep p (fun _ : ι => n) K 1 (γ * arithSubmMatrix_31 p n - s))
      (depMembership_2 (by simp)) fun γ δ s t =>
    Submodule.mul_le.2 fun x hx y hy => by
      have e : ((γ + δ : ℤ) : ℝ) * arithSubmMatrix_31 p n - (s + t) =
          (γ * arithSubmMatrix_31 p n - s) + (δ * arithSubmMatrix_31 p n - t) := by
        push_cast; ring
      show x * y ∈ smDep p (fun _ : ι => n) K 1 (((γ + δ : ℤ) : ℝ) * arithSubmMatrix_31 p n - (s + t))
      rw [e]; exact mulDep hx hy
/-- 由定义得属于mvPolySubmDep。 -/
theorem coeffIff_8 {γ : ℤ} {P : psIdl (MatCoeffCarrier K n ι) fun _ : ι => n} :
    P ∈ (mvPolySubmDep p K n ι).F γ ↔ ∀ J, P.coeff J ∈ smDep p (fun _ : ι => n) K 1
        (γ * arithSubmMatrix_31 p n - idlEqP p 1 J) := Iff.rfl
/-- 由多项式不等式推出Monotone。 -/
theorem monotoneAux_25 : Monotone (mvPolySubmDep p K n ι).F := fun γ δ h _ hP => coeffIff_8.2 fun J => by
  have h' : (γ : ℝ) ≤ δ := by exact_mod_cast h
  refine depBound ?_ (coeffIff_8.1 hP J)
  nlinarith [valueNonneg_115 (p := p) (n := n)]
variable (K) in
/-- 逐点定义submAux_285。 -/
def submAux_285 (r : Pt p κ (MatCoeffCarrier K n ι)) (lo hi e : ℝ) : Submodule K (MatCoeffCarrier K n ι) :=
  (smDep3 p (fun _ : κ => n) K 1 lo ⊓ smDep p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap *
    smDep p (fun _ : ι => n) K 1 e
variable {r : Pt p κ (MatCoeffCarrier K n ι)}
/-- 改写后证明乘积的上界。 -/
theorem submBound_35 {lo₁ hi₁ e₁ lo₂ hi₂ e₂ lo hi e : ℝ} (hl : lo₁ + lo₂ = lo) (hh : hi₁ + hi₂ = hi)
    (he : e₁ + e₂ = e) : submAux_285 K r lo₁ hi₁ e₁ * submAux_285 K r lo₂ hi₂ e₂ ≤ submAux_285 K r lo hi e := by
  subst hl hh he
  unfold submAux_285
  rw [mul_mul_mul_comm]
  have h1 : (smDep3 p (fun _ : κ => n) K 1 lo₁ ⊓ smDep p (fun _ : κ => n) K 1 hi₁).map
      (ev K (fun _ : κ => n) r).toLinearMap *
      (smDep3 p (fun _ : κ => n) K 1 lo₂ ⊓ smDep p (fun _ : κ => n) K 1 hi₂).map
          (ev K (fun _ : κ => n) r).toLinearMap ≤
      (smDep3 p (fun _ : κ => n) K 1 (lo₁ + lo₂) ⊓ smDep p (fun _ : κ => n) K 1 (hi₁ + hi₂)).map
        (ev K (fun _ : κ => n) r).toLinearMap := by
    refine Submodule.mul_le.2 fun a ha b hb => ?_
    obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 ha
    obtain ⟨Q', hQ', rfl⟩ := Submodule.mem_map.1 hb
    refine Submodule.mem_map.2 ⟨Q * Q', Submodule.mem_inf.2 ⟨mulDep4 (Submodule.mem_inf.1 hQ).1
      (Submodule.mem_inf.1 hQ').1, mulDep (Submodule.mem_inf.1 hQ).2
          (Submodule.mem_inf.1 hQ').2⟩, ?_⟩
    simp
  have h2 : smDep p (fun _ : ι => n) K 1 e₁ * smDep p (fun _ : ι => n) K 1 e₂ ≤
      smDep p (fun _ : ι => n) K 1 (e₁ + e₂) :=
    Submodule.mul_le.2 fun a ha b hb => mulDep ha hb
  exact Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul (h1 hx) (h2 hy)
/-- 由2推出submAux_285的上界。 -/
theorem submBound_29 {lo hi e lo' hi' e' : ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') (he : e ≤ e') :
    submAux_285 K r lo hi e ≤ submAux_285 K r lo' hi' e' :=
  Submodule.mul_le.2 fun _ hx _ hy => Submodule.mul_mem_mul
    (Submodule.map_mono (inf_le_inf (submDepBound_3 hl) (depBound hh)) hx) (depBound he hy)
/-- 改写后证明属于submAux_285。 -/
theorem mulMemSubm_5 {lo hi e e' : ℝ} {x y : MatCoeffCarrier K n ι} (hx : x ∈ submAux_285 K r lo hi e)
    (hy : y ∈ smDep p (fun _ : ι => n) K 1 e') : x * y ∈ submAux_285 K r lo hi (e + e') := by
  have h := Submodule.mul_mem_mul hx hy
  unfold submAux_285 at h ⊢
  rw [mul_assoc] at h
  exact (Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu
    ((Submodule.mul_le.2 fun a ha b hb => mulDep ha hb :
      smDep p (fun _ : ι => n) K 1 e * smDep p (fun _ : ι => n) K 1 e' ≤
              smDep p (fun _ : ι => n) K 1 (e + e')) hw)) h
/-- 改写后证明属于submAux_285。 -/
theorem xMemSubm_7 {lo hi e : ℝ} {x : MatCoeffCarrier K n ι} (hl : lo ≤ 0) (hh : 0 ≤ hi)
    (hx : x ∈ smDep p (fun _ : ι => n) K 1 e) : x ∈ submAux_285 K r lo hi e := by
  have h1 : (1 : MatCoeffCarrier K n ι) ∈ (smDep3 p (fun _ : κ => n) K 1 lo ⊓ smDep p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨1, Submodule.mem_inf.2 ⟨depMemSubmDep_6 hl, depMembership_2 hh⟩, by simp⟩
  have h := Submodule.mul_mem_mul h1 hx
  rw [one_mul] at h
  exact h
variable (K r) in
/-- 逐点定义mvPolySubm_5。 -/
def mvPolySubm_5 (c : ℝ) : WVD.MulSubgroups (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) :=
  mvPolyAux_29 p _ (fun γ s => submAux_285 K r (γ * arithSubmMatrix_31 p n - s) (γ * arithSubmMatrix_31 p n)
      (c * (γ * arithSubmMatrix_31 p n) - s))
    (xMemSubm_7 (by simp) (by simp) (depMembership_2 (by simp))) fun γ δ s t =>
      submBound_35 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)
/-- 由定义得属于mvPolySubm_5。 -/
theorem coeffIff_9 {c : ℝ} {γ : ℤ} {P : psIdl (MatCoeffCarrier K n ι) fun _ : ι => n} :
    P ∈ (mvPolySubm_5 K r c).F γ ↔ ∀ J, P.coeff J ∈
      submAux_285 K r (γ * arithSubmMatrix_31 p n - idlEqP p 1 J) (γ * arithSubmMatrix_31 p n)
          (c * (γ * arithSubmMatrix_31 p n) - idlEqP p 1 J) := Iff.rfl
/-- 分情形证明属于mvPolySubm_5。 -/
theorem pMembership_5 {c : ℝ} {γ δ : ℤ} {P : psIdl (MatCoeffCarrier K n ι) fun _ : ι => n}
    (hI : P ∈ (mvPolySubm_2 p K n ι).F γ)
    (hT : P ∈ (mvPolySubmDep p K n ι).F δ) (hδ : (δ : ℝ) = c * γ) (hγ : 0 ≤ γ) : P ∈ (mvPolySubm_5 K r c).F γ :=
  coeffIff_9.2 fun J => by
    by_cases h : (γ : ℝ) * arithSubmMatrix_31 p n ≤ idlEqP p 1 J
    · refine xMemSubm_7 (by linarith) (mul_nonneg (by exact_mod_cast hγ) valueNonneg_115) ?_
      have := coeffIff_8.1 hT J
      rwa [hδ, mul_assoc] at this
    · rw [xEqZero_21 (coeffIff_7.1 hI J) h]; exact zero_mem _
end outPr
section surjectiveEqCoeff
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}
/-- 用外延性验证WittVector.map恒等式。 -/
theorem wittVectorEqSubfield {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →+* S')
    (hφ : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a) (x : α → WittVector p S)
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.map φ (mvPolyWittVector p K x P) = mvPolyWittVector p K (fun a => WittVector.map φ (x a)) P := by
  have e : (WittVector.map φ).comp (mvPolyWittVector p K x) =
      mvPolyWittVector p K (fun a => WittVector.map φ (x a)) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) fun i => ?_
    · ext j
      simp [mvPolyWittVector, WittVector.map_coeff, hφ]
    · simp [mvPolyWittVector]
  exact RingHom.congr_fun e P
/-- 化简后证明系数恒等式。 -/
theorem coeffEq_97 {α S : Type} [CommRing S] [Algebra K S]
    {x x' : α → WittVector p S} {N : ℕ}
    (h : ∀ a, WittVector.truncate N (x a) = WittVector.truncate N (x' a))
    (P : MvPolynomial α (WittVector p K))
    {j : ℕ} (hj : j < N) : (mvPolyWittVector p K x P).coeff j = (mvPolyWittVector p K x' P).coeff j := by
  have e : (WittVector.truncate N).comp (mvPolyWittVector p K x) =
      (WittVector.truncate N).comp (mvPolyWittVector p K x') :=
    MvPolynomial.ringHom_ext (fun w => by simp [mvPolyWittVector]) fun i => by simpa [mvPolyWittVector] using h i
  exact DepVec.wittIffCoeff.1 (RingHom.congr_fun e P) j hj
variable (p K n ι) in
/-- 逐点定义aevalEq_180。 -/
def aevalEq_180 : Pt p ι (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) :=
  Pt.map (C : MatCoeffCarrier K n ι →+* psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) (aevalId p (fun _ : ι => n) K)
variable (p K n ι) in
/-- 逐点定义mvPolyElimInr_5。 -/
def mvPolyElimInr_5 : Pt p ι (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) :=
  aevalEq_180 p K n ι + aevalId p (fun _ : ι => n) (MatCoeffCarrier K n ι)
/-- 改写后证明系数恒等式。 -/
theorem aevalEqEqCoeff_4 (P : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < n) :
    isRelBind p (fun _ : ι => n) K ((mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) P).coeff j) =
      (mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) P).coeff j := by
  have h1 : isRelBind p (fun _ : ι => n) K ((mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) P).coeff j) =
      (WittVector.map (ev K (fun _ : ι => n) (mvPolyElimInr_5 p K n ι) :
          MatCoeffCarrier K n ι →+* psIdl (MatCoeffCarrier K n ι) fun _ : ι => n)
        (mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) P)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1, wittVectorEqSubfield _ (fun a => by simp)]
  exact coeffEq_97 (fun l => wittVecE2 (mvPolyElimInr_5 p K n ι) l) P hj
/-- 由symm推出mvPolyWittVector恒等式。 -/
theorem aevalEqEqWittVector_2 (P : MvPolynomial ι (WittVector p K)) :
    mvPolyWittVector p K (aevalEq_180 p K n ι) P =
      WittVector.map (C : MatCoeffCarrier K n ι →+* psIdl (MatCoeffCarrier K n ι) fun _ : ι => n)
          (mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) P) :=
  (wittVectorEqSubfield _ (fun a => (MvPolynomial.algebraMap_apply a).symm) _ P).symm
/-- 化简后证明WVD.AnalyticAtH。 -/
theorem coeffIffDegreeNonneg {m : ℕ} (a : WittVector p (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n)) :
    WVD.AnalyticAtH (mvPolySubm_2 p K n ι) 0 m a := fun j _ => coeffIff_7.2 fun J => xMemSubm_3 (by
  have := degNonneg (p := p) (ω := 1) (fun _ => zero_le_one) J
  simpa using this)
omit [Fact p.Prime] in
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem aevalEqGt_4 {m : ℕ} (hm : m < n) (l : ι) :
    WVD.AnalyticAtH (mvPolySubm_2 p K n ι) 1 m (aevalId p (fun _ : ι => n) (MatCoeffCarrier K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine coeffIff_7.2 fun J => ?_
  classical
  rw [DepVec.aevalIdL (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · refine xMemSubm_3 ?_
    rw [← h, finsuppEqDep, inrEq_5]
    simp [DepVec.elimInrDep4]
  · exact zero_mem _
/-- 改写后证明属于mvPolySubmDep。 -/
theorem algebraMapMembership_17 (a : K) :
    algebraMap K (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) a ∈ (mvPolySubmDep p K n ι).F 0 := coeffIff_8.2 fun J => by
  classical
  rw [MvPolynomial.algebraMap_apply, coeff_C]
  split_ifs with h
  · rw [← h, depEqZero_4, MvPolynomial.algebraMap_eq]; exact depMembership_5 a (by simp)
  · exact zero_mem _
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem aevalEq_247 {m : ℕ} (hm : m < n) (l : ι) :
    WVD.AnalyticAtH (mvPolySubmDep p K n ι) 1 m (aevalEq_180 p K n ι l) :=
  fun j hj => by
    have hjn : j < n := lt_of_le_of_lt hj hm
    refine coeffIff_8.2 fun J => ?_
    classical
    simp only [aevalEq_180, Pt.map, WittVector.map_coeff,
        DepVec.aevalIdL (dep := fun _ : ι => n) hjn]
    rw [coeff_C]
    split_ifs with h
    · rw [← h, depEqZero_4, sub_zero]
      refine depMembership_6 _ (le_of_eq ?_)
      rw [inrEq_5]; simp [DepVec.elimInrDep4]
    · exact zero_mem _
/-- 改写后证明WVD.AnalyticAtH。 -/
theorem aevalEqGt_3 {m : ℕ} (hm : m < n) (l : ι) :
    WVD.AnalyticAtH (mvPolySubmDep p K n ι) 1 m (aevalId p (fun _ : ι => n) (MatCoeffCarrier K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine coeffIff_8.2 fun J => ?_
  classical
  rw [DepVec.aevalIdL (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · rw [← h, finsuppEqDep, inrEq_5]
    exact depMembership_2 (by simp [DepVec.elimInrDep4])
  · exact zero_mem _
/-- 由aevalEq_247推出WVD.AnalyticAtH。 -/
theorem aevalEq_427 {m : ℕ} (hm : m < n) (l : ι) :
    WVD.AnalyticAtH (mvPolySubmDep p K n ι) 1 m (mvPolyElimInr_5 p K n ι l) :=
  (aevalEq_247 hm l).add (aevalEqGt_3 hm l)
/-- 由线性关系推出WVD.AnalyticAtH。 -/
theorem asSumMapSum {m : ℕ} {z : ι → WittVector p (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n)}
    (hz : ∀ l, WVD.AnalyticAtH (mvPolySubmDep p K n ι) 1 m (z l)) (c : ℕ) (P : MvPolynomial ι (WittVector p K))
    (hP : P.totalDegree ≤ c) : WVD.AnalyticAtH (mvPolySubmDep p K n ι) c m (mvPolyWittVector p K z P) := by
  classical
  rw [P.as_sum, map_sum]
  refine WVD.AnalyticAtH.mprA fun a ha => ?_
  rw [mvPolyWittVector, eval₂Hom_monomial]
  have h1 : WVD.AnalyticAtH (mvPolySubmDep p K n ι) 0 m (WittVector.map (algebraMap K _) (P.coeff a)) :=
    WVD.AnalyticAtH.coeffEqSupp (fun w => algebraMapMembership_17 w) (P.coeff a)
  have h2 := finsuppGtPow (m := m) a.support z (fun l => a l) (γ := 1) fun l _ => hz l
  refine (h1.mul h2).mono monotoneAux_25 ?_
  have h3 : (∑ l ∈ a.support, a l) ≤ c := (le_totalDegree ha).trans hP
  have h4 : ((∑ l ∈ a.support, a l : ℕ) : ℤ) ≤ c := by exact_mod_cast h3
  linarith
/-- 用归纳法证明WVD.AnalyticAtH。 -/
theorem aevalEq_220 {m : ℕ} (hm : m < n) (P : MvPolynomial ι (WittVector p K)) :
    WVD.AnalyticAtH (mvPolySubm_2 p K n ι) 1 m (mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) P - mvPolyWittVector p K
        (aevalEq_180 p K n ι) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [mvPolyWittVector, eval₂Hom_C, sub_self]; exact WVD.AnalyticAtH.aevalIff
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact hP.add hQ
  | mul_X P l hP =>
    have e : mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) (P * X l) - mvPolyWittVector p K (aevalEq_180 p K n ι) (P * X l) =
        mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) P * aevalId p (fun _ : ι => n) (MatCoeffCarrier K n ι) l +
          (mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) P - mvPolyWittVector p K (aevalEq_180 p K n ι) P) * aevalEq_180 p K n
              ι l := by
      simp only [map_mul, mvPolyWittVector, eval₂Hom_X', mvPolyElimInr_5, Pi.add_apply]
      ring
    rw [e]
    exact (((coeffIffDegreeNonneg _).mul (aevalEqGt_4 hm l)).ofeqA (zero_add 1)).add
      ((hP.mul (coeffIffDegreeNonneg _)).ofeqA (add_zero 1))
/-- 改写后证明属于submAux_285。 -/
theorem coeffMemSubm_2 {r : Pt p κ (MatCoeffCarrier K n ι)} (i : κ) {j : ℕ} (hj : j < n) {lo hi e : ℝ}
    (hl : lo ≤ (p : ℝ) ^ j * arithSubmMatrix_31 p n) (hh : (p : ℝ) ^ j * arithSubmMatrix_31 p n ≤ hi) (he : 0 ≤ e) :
    (r i).coeff j ∈ submAux_285 K r lo hi e := by
  have h1 : (r i).coeff j ∈ (smDep3 p (fun _ : κ => n) K 1 lo ⊓ smDep p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨X (DepVec.elimInrDep4 i j hj), Submodule.mem_inf.2
      ⟨depMemSubmDep_14 _ (by rw [inrEq_5]; exact hl), depMembership_6 _ (by rw [inrEq_5]; exact hh)⟩, by
        exact depEqCoeff r _⟩
  have h := Submodule.mul_mem_mul h1 (depMembership_2 (p := p) (dep := fun _ : ι => n) (K := K)
      (ω := 1) he)
  rw [mul_one] at h
  exact h
/-- 整理多项式得属于mvPolySubm_5。 -/
theorem coeffMemPow_4 {r : Pt p κ (MatCoeffCarrier K n ι)} {c : ℝ} (hc : 0 ≤ c) (i : κ) {j : ℕ}
    (hj : j < n) :
    (C ((r i).coeff j) : psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) ∈ (mvPolySubm_5 K r c).F (1 * (p : ℤ) ^ j) :=
  coeffIff_9.2 fun J => by
    classical
    rw [coeff_C]
    split_ifs with h
    · rw [← h, depEqZero_4, sub_zero, sub_zero]
      exact coeffMemSubm_2 i hj (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
        (mul_nonneg hc (mul_nonneg (by positivity) valueNonneg_115))
    · exact zero_mem _
/-- 由整数约束推出属于mvPolySubm_5。 -/
theorem aevalEqMembership_10 (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)
    (hF : ∀ i, (F i).totalDegree ≤ c)
    (i : κ) {j : ℕ} (hj : j < n) :
    isRelBind p (fun _ : ι => n) K ((mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i)).coeff j) ∈
      (mvPolySubm_5 K (fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i)) c).F ((p : ℤ) ^ j) := by
  have hm : n - 1 < n := by omega
  have hjm : j ≤ n - 1 := by omega
  rw [aevalEqEqCoeff_4 _ hj]
  have hT : WVD.AnalyticAtH (mvPolySubmDep p K n ι) c (n - 1)
      (mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) (F i) - mvPolyWittVector p K (aevalEq_180 p K n ι) (F i)) := by
    rw [sub_eq_add_neg]
    exact (asSumMapSum (aevalEq_427 hm) c _ (hF i)).add
      (asSumMapSum (aevalEq_247 hm) c _ (hF i)).exAlgClos
  have hG : WVD.AnalyticAtH (mvPolySubm_5 K (fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) (F i) - mvPolyWittVector p K (aevalEq_180 p K n ι) (F i)) := fun j' hj' =>
    pMembership_5 (aevalEq_220 hm (F i) j' hj') (hT j' hj') (by push_cast; ring) (by positivity)
  have hY : WVD.AnalyticAtH (mvPolySubm_5 K (fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (mvPolyWittVector p K (aevalEq_180 p K n ι) (F i)) := fun j' hj' => by
    rw [aevalEqEqWittVector_2, WittVector.map_coeff]
    exact coeffMemPow_4 (r := fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i))
        (Nat.cast_nonneg c) i
      (by omega)
  have h := (hY.add hG) j hjm
  have e : mvPolyWittVector p K (aevalEq_180 p K n ι) (F i) +
      (mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) (F i) - mvPolyWittVector p K (aevalEq_180 p K n ι) (F i)) =
      mvPolyWittVector p K (mvPolyElimInr_5 p K n ι) (F i) := by abel
  rw [e, one_mul] at h
  exact h
/-- 改写后证明属于mvPolySubm_5。 -/
theorem aevalEqMembership_9 (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ)
    (hF : ∀ i, (F i).totalDegree ≤ c)
    (a : ProjH fun _ : κ => n) :
    isRelBind p (fun _ : ι => n) K
            (ev K (fun _ : κ => n) (fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i))
                (monomial a 1)) ∈
      (mvPolySubm_5 K (fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i)) c).F
        (∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2) := by
  rw [ev, aeval_monomial, map_one, one_mul, map_finsuppProd]
  simp only [map_pow]
  exact prodMemSum_2 _ a.support _ (fun v => a v) _ fun v _ =>
      aevalEqMembership_10 F c hF v.1.1 v.2
omit [Fact p.Prime] in
/-- 整理多项式得idlEqP恒等式。 -/
theorem finsuppEq_12 (a : ProjH fun _ : κ => n) :
    idlEqP p 1 a = ((∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * arithSubmMatrix_31 p n := by
  rw [idlEqP, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [inrEq_5]
  simp only [Pi.one_apply, one_mul, nsmul_eq_mul]
  ring
/-- 由线性关系推出属于submAux_285。 -/
theorem aevalEqMemSubm [Fintype ι] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ)
    (t b : ℝ)
    (hF : ∀ i, (F i).totalDegree ≤ c) (I : ProjH fun _ : ι => n) (a : ProjH fun _ : κ => n)
    (addBoundCls : t ≤ idlEqP p 1 a)
    (hak : idlEqP p 1 a ≤ k) {B : MatCoeffCarrier K n ι} (hB : B ∈ smDep p (fun _ : ι => n) K 1 b) :
    D p K I (ev K (fun _ : κ => n) (fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i))
        (monomial a 1) * B) ∈
      submAux_285 K (fun i => mvPolyWittVector p K (aevalId p (fun _ : ι => n) K) (F i)) (t - idlEqP p 1 I) k
          (b + c * k) := by
  classical
  rw [mulEqHasAntidiagonal]
  refine sum_mem fun x hx => ?_
  have hx' : idlEqP p 1 x.1 + idlEqP p 1 x.2 = idlEqP p 1 I := by
    rw [← addEq_99, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  have h1 := coeffIff_9.1 (aevalEqMembership_9 F c hF a) x.1
  rw [← finsuppEq_12] at h1
  have h3 := mulMemSubm_5 h1 (depMem x.2 hB)
  have hx1 : 0 ≤ idlEqP p 1 x.1 := degNonneg (ω := 1) (fun _ => zero_le_one) _
  have hx2 : 0 ≤ idlEqP p 1 x.2 := degNonneg (ω := 1) (fun _ => zero_le_one) _
  have hTotalLePow : (c : ℝ) * idlEqP p 1 a ≤ c * k := mul_le_mul_of_nonneg_left hak (Nat.cast_nonneg c)
  exact submBound_29 (by linarith) hak (by linarith) h3
end surjectiveEqCoeff
end Arithmetic.submoduleMatrix.ConstSaturation.HomMonomialMapFinsuppProd
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.RationalPointAux HomMonomialMapFinsuppProd
/-- 改写后证明MvPolyWittVectorCond。 -/
theorem primeCharP_9 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    MvPolyWittVectorCond p K n := by
  intro p _ K _ _ n ι κ _ _ F c k t b I A hF hA
  classical
  refine Submodule.mul_induction_on hA (fun x hx y hy => ?_) fun x y hx hy => ?_
  · obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hx
    rw [Q.as_sum, map_sum, Finset.sum_mul, map_sum]
    refine sum_mem fun a ha => ?_
    have e : monomial a (Q.coeff a) = Q.coeff a • monomial a 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ _ (aevalEqMemSubm F c k t b hF I a
      (depIffSupp3.1 (Submodule.mem_inf.1 hQ).1 a ha) (depIffSupp.1 (Submodule.mem_inf.1 hQ).2 a ha) hy)
  · rw [map_add]; exact add_mem hx hy
end Arithmetic.submoduleMatrix.ConstSaturation
end
end
end
