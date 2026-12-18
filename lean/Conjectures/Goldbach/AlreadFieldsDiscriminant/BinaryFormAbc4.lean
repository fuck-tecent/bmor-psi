import Conjectures.Goldbach.AlreadFieldsDiscriminant.UnipotentAveraging2
import Conjectures.Goldbach.AlreadFieldsDiscriminant.LipschitzStepBounds
import Conjectures.Goldbach.AlreadFieldsDiscriminant.NumberFieldAtomBounds2
import Conjectures.Goldbach.AlreadFieldsDiscriminant.BinaryFormAbc2
import Conjectures.Goldbach.AlreadFieldsDiscriminant.Ultralimits6
import Conjectures.Goldbach.AlreadFieldsDiscriminant.DenseGeometryEstimates

/-!
数域 abc 不等式，判别式项与次数项的分离。
原作 Copyright 2026 Levent Alpöge，与匿名合作者及 Claude 合作。
可读版 Copyright 2026 Andrew V. Sutherland。
https://github.com/AndrewVSutherland/alpoge-anon-claude
按 Apache License 2.0 授权，按原样提供，不附任何明示或暗示的担保。
许可全文 https://www.apache.org/licenses/LICENSE-2.0
声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
Mathlib 另按 Apache License 2.0 授权。
移植至 4.36.0，沿用有理数证明中的公共结构，改写记号和实例，并补充中文说明。
原文件位于 Arithmetic/project-13/src 下，各节前的编号对应原路径。
-/

/- P.M33434 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.AMAlg
open RMA L2F IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F}
/-- 要求所需的c存在。 -/
def FilterLamCond (S : IndepH R) (y : ℕ → S.A.M.F) : Prop := ∀ ε > 0, ∃ c : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
  ∃ v : S.A.M.F, v.LowS (c * S.lam i) ∧ dist (y i) v ≤ ε * S.lam i
/-- 由线性关系推出FilterLamCond。 -/
theorem filterUpwardsLamBound_2 (h : S.RepresentsFn y x.1) : FilterLamCond S y := fun ε hε => by
  obtain ⟨c, hc⟩ := h.supEqEq_11.1 ε hε
  refine ⟨c, ?_⟩
  filter_upwards [hc, S.lamBound_3] with i hi h₁
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine ⟨(S.lam i : ℝ≥0) • (S.hySumMem y i).truncate c, mul_comm (c : ℝ) _ ▸ (lowEqLeft _ c).smul _, ?_⟩
  nth_rw 1 [← smul_inv_smul₀ ne (y i)]
  rw [RMA.distE, mul_comm]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)
/-- 由线性关系推出所需的x存在。 -/
theorem filterE2 (h : S.IntLog y) (ht : FilterLamCond S y) : ∃ x : S.X, S.RepresentsFn y x.1 := by
  obtain ⟨x, rep⟩ : ∃ x, S.RepresentsFn y x := by
    obtain ⟨c, hc⟩ := ht 1 one_pos
    refine IntLog.idealBd2 h ⟨1 + c, hc.mono fun i ⟨v, hvAux, opTgt⟩ => ?_⟩
    have short := hvAux.filterLeB (by positivity) (TransIsLtOne.matE7 S.A).le
    exact (dist_triangle (y i) v 0).trans ((add_le_add opTgt short).trans_eq (add_mul _ _ _).symm)
  refine ⟨⟨x, rep.powDvdIdeal fun ε hε => ?_⟩, rep⟩
  obtain ⟨c, hc⟩ := ht (ε / 2) (half_pos hε)
  exact ⟨c, hc.mono fun i ⟨v, hvAux, opTgt⟩ => (distBound_41 hvAux _).trans (by linarith)⟩
/-- 用外延性验证x'恒等式。 -/
theorem xEq_120 (h : S.RepresentsFn y x.1) (h' : S.RepresentsFn y x'.1) : x = x' := by
  obtain ⟨-, _, e⟩ := h
  obtain ⟨-, _, e'⟩ := h'
  exact Subtype.ext (e.trans e'.symm)
/-- 由线性关系推出Tendsto。 -/
theorem tendstoGtDist_8 (h : S.RepresentsFn y x.1) (h' : S.RepresentsFn y' x'.1) (t : ℝ≥0) :
    Tendsto (fun i => dist (y i).negShift (t • (y' i).negShift) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x (t • x'))) := by
  obtain ⟨w, rep, -, opTgt, -⟩ := h'.smul t
  have err := (h.tendstoGtLam.2.2.add (h'.tendstoGtLam.2.2.const_mul (t : ℝ))).add
    (TransIsLtOne.tendstoGtLam_5 S (f := fun _ => 2) (c := 2) (.of_forall fun _ => by simp))
  simp only [mul_zero, add_zero] at err
  refine (h.tendstoGtDist rep).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) err)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, ← mul_div_assoc, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ((dist_dist_dist_le _ _ _ _).trans ?_) (Nat.cast_nonneg _)
  linarith [dist_triangle (w i) (t • y' i) (t • (y' i).negShift), opTgt i, RMA.distE t (y' i) (y' i).negShift]
variable {a : ℕ → ℤ} {k : ℕ → ℕ} {c : ℝ≥0}
/-- 改写后证明乘积恒等式。 -/
private theorem addEqFilter_2 (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    (fun i => ((2 * k i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine IsBigO.trans (.of_bound c (hk.mono fun i hi => ?_)) (TransIsLtOne.lamEqFilter S)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast hi
/-- 由IsBigO.trans推出S.d.D恒等式。 -/
private theorem filterEq_10 (h : S.IntLog y) (fin : ∀ i, S.A.IsFinGenerated (y' i)) (le : ∀ i, S.d.D (y' i) ≤ S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.valNonneg4 (fin i))).trans_le ((le i).trans (le_abs_self _)))) h.height
/-- 由fEqFilter推出midNatAbs恒等式。 -/
private theorem filterEq_23 (y : ℕ → S.A.M.F) :
    (fun i => (midNatAbs (a i) (k i) (y i)).mom1) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  TransIsLtOne.fEqFilter S (TransIsLtOne.tendstoGtLam_5 S (.of_forall fun _ => oneBound_101 _ _ _ (TransIsLtOne.matE7 S.A)))
/-- 由线性关系推出所需的inlAux存在。 -/
theorem inlCondGtInl (h : S.IntLog y) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ inlAux : S.X, S.RepresentsFn (fun i => midNatAbs (a i) (k i) (y i)) inlAux.1 := by
  obtain ⟨ρ, lab, -⟩ := h.range
  have fin := fun i => subBoundNatAbs (a i) (k i) (h.fin i)
  refine filterE2 ⟨fin, ⟨_, fun i => supportMonomial_26 _ _ (TransIsLtOne.matE7 S.A) (lab i), addEqFilter_2 hk⟩,
    filterEq_23 y, filterEq_10 h fin fun i => ?_⟩ fun ε hε => ⟨c, hk.mono fun i hi => ⟨_,
      (castNegAbsNeg _ (k i) _ (TransIsLtOne.matE7 S.A)).mono hi, (dist_self _).trans_le (by positivity)⟩⟩
  linarith [addEq_240 (a i) (k i) (lab i), S.d.valNonneg4 (subBoundNatAbs_2 (a i) (k i) (h.fin i))]
/-- 由线性关系推出所需的ofRealMulVec存在。 -/
theorem inlCondGt_3 (h : S.RepresentsFn y x.1) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ ofRealMulVec : S.X, S.RepresentsFn (fun i => natAbsShift (a i) (k i) (y i)) ofRealMulVec.1 := by
  obtain ⟨ρ, lab, hρ⟩ := h.1.range
  have fin := fun i => subBoundNatAbs_2 (a i) (k i) (h.1.fin i)
  refine filterE2 ⟨fin, ⟨_, fun i => supportMonomial_24 _ _ (TransIsLtOne.matE7 S.A) (lab i), ?_⟩, ?_,
    filterEq_10 h.1 fin fun i => ?_⟩ fun ε hε => ?_
  · simpa only [Nat.cast_add (ρ _)] using hρ.add (addEqFilter_2 hk)
  · refine (h.1.mean.sub (filterEq_23 (a := a) (k := k) y)).congr_left fun i => ?_
    rw [sub_eq_iff_eq_add, ← addE, yEq_20]
  · linarith [addEq_240 (a i) (k i) (lab i), S.d.valNonneg4 (subBoundNatAbs (a i) (k i) (h.1.fin i))]
  · obtain ⟨c', hc'⟩ := filterUpwardsLamBound_2 h ε hε
    refine ⟨c' + c, ?_⟩
    filter_upwards [hc', hk] with i ⟨v, hvAux, opTgt⟩ hi
    obtain ⟨w, hw, valuationIff_2⟩ := distBound_120 (a i) (k i) (y i) (TransIsLtOne.matE7 S.A) hvAux
    exact ⟨w, hw.mono (by push_cast; linarith), valuationIff_2.trans opTgt⟩
/-- 由线性关系推出所需的inlAux存在。 -/
theorem inlEq_29 (h : S.RepresentsFn y x.1) (least : S.ht y = S.D x) (a : ℕ → ℤ)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ inlAux : S.X, S.RepresentsFn (fun i => midNatAbs (a i) (k i) (y i)) inlAux.1 ∧ ∀ z, S.valLePow3.Top (P₀ R) z → S.indepCond x z = S.D x →
      S.ht (fun i => midNatAbs (a i) (k i) (y i)) ≤ S.indepCond inlAux z := by
  obtain ⟨inlAux, hm⟩ := inlCondGtInl (a := a) h.1 hk
  obtain ⟨ofRealMulVec, hr⟩ := inlCondGt_3 (a := a) h hk
  refine ⟨inlAux, hm, fun z top valuationPrimesMulVecLin => ?_⟩
  have chain : ∀ᶠ i in (R.U : Filter ℕ), StepCond_4 (natAbsShift (a i) (k i) (y i)) (midNatAbs (a i) (k i) (y i)) :=
    .of_forall fun i => stepCond_13 _ _ _
  have rootA := hr.addEq_210 hm chain
  have sum := (hr.box hm).1
  simp only [yEq_20] at rootA sum
  obtain rfl : x = (APF.Ultralimits.MetricCone.box (ofRealMulVec) (inlAux)) := xEq_120 h sum
  have sumSm2 : S.indepCond ofRealMulVec z ≤ S.D ofRealMulVec := top ofRealMulVec
  linarith [hr.addEq_196 hm chain z, S.csInfLeInlCondLe hr, show S.ht (fun i => y i) = S.ht y from rfl]
end APF.Ultralimits.AMAlg
end
end

/- P.M09881 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.AMAlg
open RMA L2F IndepH
variable {R : UFTopUnif} {S : IndepH R} {x inlAux z : S.X} {y : ℕ → S.A.M.F} {T : S.sa3}
/-- 由subLeDist_12推出差的上界。 -/
theorem subLeDist_19 (x x' z : S.X) : S.indepCond x z - S.indepCond x' z ≤ dist x x' * Ultralimits.radius z :=
  (S.valLePow3.subLeDist_12 valRingEqOne.1 x x' _).trans_eq (congrArg _ (S.valLePow3.hDistEq_3 _ z valRingEqOne.1))
/-- 由natAbsEqMul推出S.indepCond恒等式。 -/
theorem mulEq_329 (t : ℝ≥0) (x z : S.X) : S.indepCond (t • x) z = t * S.indepCond x z := S.valLePow3.natAbsEqMul _ t x _ valRingEqOne.1
/-- 清分母后证明Tendsto。 -/
theorem tendstoGtLam6 {b : ℕ → ℝ} {β : ℝ} (h : ∀ i, |b i - β * S.lam i| ≤ 1) :
    Tendsto (fun i => b i / S.lam i) (R.U : Filter ℕ) (𝓝 β) := by
  have lim := (TransIsLtOne.tendstoGtLam_5 S (.of_forall h)).add_const β
  rw [zero_add] at lim
  refine lim.congr' (S.lamBound_3.mono fun i hi => ?_)
  field_simp
  ring
/-- 清分母后证明S.mat24等条件同时成立。 -/
theorem matrixBound_70 (h : S.IntLog y) {ϱ : ℝ} (hLamBd3 : 0 < ϱ) (word : ∀ i, S.A.StepGen (T i))
    (le : ∀ i, ϱ * S.lam i * -S.d.deg (T i) ≤ S.d.D (y i)) : S.mat24 T ∧ -(ϱ * S.rHEqSupp T) ≤ S.ht y := by
  have quot : ∀ᶠ i in (R.U : Filter ℕ), 0 < S.lam i * R.J i ∧ -(ϱ * (S.d.deg (T i) / (S.lam i * R.J i))) ≤
      S.d.D (y i) / ((S.lam i : ℝ) ^ 2 * R.J i) := by
    filter_upwards [S.lamBound_3, TransIsLtOne.oneBound_6 R] with i h₁ h₂
    refine ⟨by positivity, le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (le i) (by positivity))⟩
    field_simp
  have tm : S.mat24 T := by
    refine ⟨word, (S.ht y + 1) / ϱ, ?_⟩
    filter_upwards [quot, (IntLog.tendstoBound_3 h).1.eventually_le_const (lt_add_one _)] with i ⟨pos, hi⟩ bound
    rw [← neg_mul, ← le_div_iff₀ pos, neg_le, le_div_iff₀ hLamBd3]
    linarith
  exact ⟨tm, le_of_tendsto_of_tendsto (tm.tendstoGtDeg.const_mul ϱ).neg (IntLog.tendstoBound_3 h).1
    (quot.mono fun _ => And.right)⟩
/-- 改写后证明距离的上界。 -/
theorem distLeStep_3 {a j : ℕ → ℤ} {k : ℕ → ℕ} {ϱ : ℝ≥0} (hm : S.RepresentsFn (fun i => midNatAbs (a i) (k i) (y i)) inlAux.1)
    (hj : ∀ i, a i < j i ∧ j i ≤ a i + k i) (hk : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1)
    (tm : S.mat24 fun i => (y i).step (j i)) :
    dist inlAux (ϱ • S.isAlgIsRing fun i => (y i).step (j i)) ≤
      ϱ * √(val (S.idlInc fun i => (y i).step (a i)) - val (S.idlInc fun i => (y i).step (a i + k i))) := by
  have bound := ((tendstoGtLam6 hk).mul ((S.hyperfilterNeMul.tendstoGtTop8 fun i => (y i).step (a i)).sub
    (S.hyperfilterNeMul.tendstoGtTop8 fun i => (y i).step (a i + k i))).sqrt).add
    (TransIsLtOne.tendstoGtLam_5 S (f := fun _ => 1) (c := 1) (.of_forall fun _ => by simp))
  rw [add_zero] at bound
  refine le_of_tendsto_of_tendsto' (tendstoGtDist_8 hm tm.inlCond_3 ϱ) bound fun i => ?_
  rw [lamAbs, natAbs6 (TransIsLtOne.matE7 S.A), ← eqNeSimpEq, ← mul_smul, div_mul_eq_mul_div, ← add_div]
  refine div_le_div_of_nonneg_right ((distLeStep_4 _ _ _ (TransIsLtOne.matE7 S.A) ?_ ?_ _).trans
    (add_le_add le_rfl (hk i))) (Nat.cast_nonneg _)
  · exact_mod_cast (hj i).1
  · rw [NNReal.coe_natCast]
    exact_mod_cast (hj i).2
end APF.Ultralimits.AMAlg
end
end

/- P.M17323 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA RLat AMAlg
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
/-- 由线性关系推出所需的T存在。 -/
theorem supEqEq_20 (x : S.X) (β : ℝ) {ϱ : ℝ} (hLamBd3 : 0 < ϱ) : ∃ T, S.mat24 T ∧
    (S.supId x).step (β + 2 * ϱ) ≤ S.idlInc T ∧ S.idlInc T ≤ (S.supId x).step (β - ϱ) ∧
    ∀ z, S.valLePow3.Top (P₀ R) z → S.indepCond x z = S.D x →
      -(radius z * √(val ((S.supId x).step (β - ϱ)) - val ((S.supId x).step (β + 2 * ϱ)))) ≤ S.matrixPowerSeries z T := by
  lift ϱ to ℝ≥0 using hLamBd3.le
  obtain ⟨y, rep, least⟩ := S.inlCondEq x
  obtain ⟨ρ, lab, -⟩ := rep.1.range
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℤ, ∀ i, |(a i : ℝ) - β * S.lam i| ≤ 1 :=
    ⟨fun i => ⌈β * S.lam i⌉, fun i => abs_le.2 ⟨by linarith [Int.le_ceil (β * S.lam i)],
      by linarith [Int.ceil_lt_add_one (β * S.lam i)]⟩⟩
  obtain ⟨k, pos, hk⟩ : ∃ k : ℕ → ℕ, (∀ i, 0 < k i) ∧ ∀ i, ϱ * S.lam i ≤ (k i : ℝ) ∧ (k i : ℝ) ≤ ϱ * S.lam i + 1 :=
    ⟨fun i => ⌊(ϱ : ℝ) * S.lam i⌋₊ + 1, fun _ => Nat.succ_pos _, fun i => by
      push_cast
      exact ⟨(Nat.lt_floor_add_one _).le, add_le_add (Nat.floor_le (by positivity)) le_rfl⟩⟩
  have hk' : ∀ i, |(k i : ℝ) - ϱ * S.lam i| ≤ 1 := fun i => abs_le.2 ⟨by linarith [(hk i).1], by linarith [(hk i).2]⟩
  have high := rep.idealInclusionLeCls (tendstoGtLam6 ha) (sub_le_self β hLamBd3.le)
  have low := rep.supEqLeIdealInclusion (β := β + 2 * ϱ) (b := fun i => a i + k i)
    (by simpa only [add_div] using (tendstoGtLam6 ha).add (tendstoGtLam6 hk')) (by linarith)
  obtain ⟨inlAux, hm, valuationPrimesMulVecLin⟩ := inlEq_29 (k := k) (c := 2 * ϱ + 3) rep least a
    (S.lamBound_3.mono fun i hi => by push_cast; linarith [(hk i).2])
  choose j hj hj' powMemO using fun i => aLtDeg (a i) (k i) (rep.1.fin i) (lab i) (pos i)
  have word := fun i => (rep.1.fin i).2 (j i)
  obtain ⟨tm, height⟩ := matrixBound_70 hm.1 hLamBd3 word fun i =>
    (mul_le_mul_of_nonneg_right (hk i).1 (neg_nonneg.2 (S.d.nonpos _ (word i)))).trans (powMemO i)
  refine ⟨_, tm, low.trans (OrderHomClass.mono S.idlInc fun i => (y i).anti (by exact_mod_cast hj' i)),
    (OrderHomClass.mono S.idlInc fun i => (y i).anti (by exact_mod_cast (hj i).le)).trans high, fun z top e => ?_⟩
  have opTgt := (distLeStep_3 hm (fun i => ⟨hj i, hj' i⟩) hk' tm).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (sub_le_sub (strictMonotoneLe high) (strictMonotoneLe low))) hLamBd3.le)
  have evalBd := (subLeDist_19 inlAux _ z).trans (mul_le_mul_of_nonneg_right opTgt dist_nonneg)
  rw [mulEq_329] at evalBd
  refine le_of_mul_le_mul_left ?_ hLamBd3
  rw [matrixPowerSeries]
  linarith [valuationPrimesMulVecLin z top e]
/-- 由线性关系推出S.matrixPowerSeries非正。 -/
private theorem mat24.hMatrixNonpos (h : S.mat24 T) (top : S.valLePow3.Top (P₀ R) z) : S.matrixPowerSeries z T ≤ 0 := by
  have le : S.indepCond (S.isAlgIsRing T) z ≤ S.D (S.isAlgIsRing T) := top _
  rw [matrixPowerSeries]
  linarith [h.inlCondTransEqLe]
/-- 由线性关系推出差的上界。 -/
private theorem mat24.subBound_43 (h : S.mat24 T) (z : S.X) : S.matrixPowerSeries z T - radius z ≤ S.rHEqSupp T := by
  have one : dist (S.isAlgIsRing T) 0 ≤ 1 := by
    refine (supEq_8.radius _).ge.trans (h.supEqEqIdealInclusion ▸ (L2F.rBd2 oneEq_61 _).trans ?_)
    exact (sq_le_one_iff₀ (valNN _)).1 ((L2F.pow5 _).trans_le ((L2F.leTopNonnegLe _).trans_eq oneEq_61))
  have zero : S.indepCond 0 z = 0 := by simpa only [MetricCone.zero_smul', NNReal.coe_zero, zero_mul] using mulEq_329 0 0 z
  have evalBd := (subLeDist_19 (S.isAlgIsRing T) 0 z).trans (mul_le_of_le_one_left dist_nonneg one)
  rw [matrixPowerSeries]
  linarith
/-- 由线性关系推出所需的V存在。 -/
private theorem filterLePow_2 {T : ℕ → S.sa3} (tm : ∀ n, S.mat24 (T n)) {s : S.SubGtCarrier}
    (lim : Tendsto (fun n => rkDist (S.idlInc (T n)) s) atTop (𝓝 0)) {C : ℝ} (bdd : ∀ n, -C ≤ S.rHEqSupp (T n)) :
    ∃ V, S.mat24 V ∧ S.idlInc V = s ∧ ∀ δ, Tendsto (fun n => S.rHEqSupp (T n)) atTop (𝓝 δ) → S.rHEqSupp V = δ := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m, top, hm⟩ := tendstoBd2 R.U R.hU (fun n i =>
      dist (S.rHEqSupp (T n)) (S.d.deg (T n i) / (S.lam i * R.J i)) ≤ 1 / ((n : ℝ) + 1) ∧
      rkDist (T n i) (S.matAckMem s i) ≤ rkDist (S.idlInc (T n)) s + 1 / ((n : ℝ) + 1)) fun n => by
    have pos : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have opTgt := S.hyperfilterNeMul.tendstoGtStep2 (T n) (S.matAckMem s)
    rw [S.idealInclusionEqT] at opTgt
    exact ((Metric.tendsto_nhds.1 (tm n).tendstoGtDeg _ pos).mono fun i hi => (dist_comm _ _).trans_le hi.le).and
      (opTgt.eventually_le_const (lt_add_of_pos_right _ pos))
  replace hm := hm.mono fun i hi => hi _ le_rfl
  have hMatrixEqBy_28 : S.mat24 fun i => T (m i) i := by
    refine ⟨fun i => (tm _).word i, C + 1, ?_⟩
    filter_upwards [hm, S.lamBound_3, TransIsLtOne.oneBound_6 R] with i hi h₁ h₂
    have one : 1 / ((m i : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by simp) (by positivity)
    rw [← neg_mul, ← le_div_iff₀ (by positivity)]
    linarith [(abs_le.1 hi.1).2, bdd (m i)]
  refine ⟨_, hMatrixEqBy_28, ?_, fun δ hδ => tendsto_nhds_unique hMatrixEqBy_28.tendstoGtDeg ((hδ.comp top).congr_dist ?_)⟩
  · refine (aEqB5 (tendsto_nhds_unique (S.hyperfilterNeMul.tendstoGtStep2 _ (S.matAckMem s)) ?_)).trans (S.idealInclusionEqT s)
    exact squeeze_zero' (.of_forall fun _ => valNonneg8 _ _) (hm.mono fun _ hi => hi.2)
      (by simpa only [add_zero, Function.comp_def] using (lim.add small).comp top)
  · exact squeeze_zero' (.of_forall fun _ => dist_nonneg) (hm.mono fun _ hi => hi.1) (small.comp top)
/-- 由线性关系推出所需的T存在。 -/
theorem rkEqSpan (x : S.X) {β : ℝ} (hc : ContinuousAt (fun c => val ((S.supId x).step c)) β) {z₀ : S.X}
    (h₀ : S.valLePow3.Top (P₀ R) z₀) (e₀ : S.indepCond x z₀ = S.D x) : ∃ T, S.idlInc T = (S.supId x).step β ∧
    ∀ z, S.valLePow3.Top (P₀ R) z → S.indepCond x z = S.D x → S.valPrimes z T := by
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
  choose T tm low high bound using fun n => supEqEq_20 x β (pos n)
  set ε : ℕ → ℝ := fun n =>
    val ((S.supId x).step (β - 1 / ((n : ℝ) + 1))) - val ((S.supId x).step (β + 2 * (1 / ((n : ℝ) + 1))))
  have hε : Tendsto ε atTop (𝓝 0) := by
    have left := hc.tendsto.comp (by simpa only [sub_zero] using small.const_sub β)
    have right := hc.tendsto.comp (by simpa only [mul_zero, add_zero] using (small.const_mul 2).const_add β)
    simpa only [sub_self, Function.comp_def] using left.sub right
  have opTgt : ∀ n, rkDist (S.idlInc (T n)) ((S.supId x).step β) ≤ ε n := fun n =>
    sub_le_sub (strictMonotoneLe (sup_le (high n) ((S.supId x).anti (by linarith [pos n]))))
      (strictMonotoneLe (le_inf (low n) ((S.supId x).anti (by linarith [pos n]))))
  have one : ∀ n, √(ε n) ≤ 1 := fun n => Real.sqrt_le_one.2
    ((sub_le_self _ (L2F.padicNonneg _)).trans ((L2F.leTopNonnegLe _).trans_eq oneEq_61))
  obtain ⟨V, hMatrixEqBy_28, cls, deg⟩ := filterLePow_2 tm (squeeze_zero (fun _ => valNonneg8 _ _) opTgt hε)
    (C := 2 * radius z₀) fun n => by
      linarith [(tm n).subBound_43 z₀, bound n z₀ h₀ e₀, mul_le_of_le_one_right (dist_nonneg : 0 ≤ radius z₀) (one n)]
  refine ⟨V, cls, fun z top e => ⟨hMatrixEqBy_28, ?_⟩⟩
  have root : Tendsto (fun n => √(ε n)) atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using hε.sqrt
  have psi : Tendsto (fun n => S.matrixPowerSeries z (T n)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa only [mul_zero, neg_zero] using (root.const_mul (radius z)).neg)
      tendsto_const_nhds (fun n => bound n z top e) fun n => (tm n).hMatrixNonpos top
  have limTop : Tendsto (fun n => S.indepCond (S.isAlgIsRing (T n)) z) atTop (𝓝 (S.indepCond (S.isAlgIsRing V) z)) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (by simpa only [zero_mul] using root.mul_const (radius z)))
    have close : dist (S.isAlgIsRing (T n)) (S.isAlgIsRing V) ≤ √(ε n) :=
      Real.le_sqrt_of_sq_le (((tm n).distLeIdealInclusion hMatrixEqBy_28).trans (cls ▸ opTgt n))
    have := mul_le_mul_of_nonneg_right close (dist_nonneg : 0 ≤ radius z)
    exact abs_sub_le_iff.2 ⟨(subLeDist_19 _ _ z).trans this, (subLeDist_19 _ _ z).trans (dist_comm (S.isAlgIsRing V) _ ▸ this)⟩
  rw [matrixPowerSeries, deg _ (by simpa only [matrixPowerSeries, add_sub_cancel_right] using psi.sub limTop), zero_sub, neg_add_cancel]
end IndepH
end APF.Ultralimits
end
end

/- P.M01460 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
namespace DivAtTopTendstoConstNhds
variable {R : UFTopUnif} {S : IndepH R} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → smVarieties} {z : σ → ℕ → ℝ} {α γ : σ}
  {w : σ × Fin R.n → ℝ≥0} {P : ℕ → ℕ}
/-- 要求指数的上界。 -/
def FilterExpCond_3 (R : UFTopUnif) (w w' : ℕ → ℝ) : Prop :=
  ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (w' i) ≤ Real.exp (w i)
/-- 借助单调性证明指数的上界。 -/
theorem FilterExpCond_3.logBd {w w' : ℕ → ℝ} (h : FilterExpCond_3 R w w') {u : ℕ → ℝ} (hu : ∀ᶠ i in (R.U : Filter ℕ), u i ≤ 2 * R.P₀ i) :
    ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (w' i) ≤ Real.exp (w i) := by
  filter_upwards [h, hu, UFTopUnif.tendstoFilter.eventually_ge_atTop 1] with i hi hu hJA
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi
  calc R.J i * u i ≤ R.J i * (2 * R.P₀ i) := by gcongr
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by gcongr; exact le_self_pow₀ hJA two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring
/-- 由线性关系推出对数的上界。 -/
theorem FilterExpCond_3.logBound_298 {w w' : ℕ → ℝ} (h : FilterExpCond_3 R w w') :
    ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (R.J i) ≤ w i := by
  have hJA := UFTopUnif.tendstoFilter (R := R).eventually_ge_atTop 1
  have one : ∀ᶠ i in (R.U : Filter ℕ), (1 : ℝ) ≤ 2 * R.P₀ i := hJA.mono fun i hi => by
    have ceil : R.J i ^ 10 ≤ R.P₀ i := Nat.le_ceil _
    linarith [one_le_pow₀ (n := 10) hi]
  filter_upwards [h.logBd one, hJA] with i hi hJA
  rwa [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by linarith), mul_comm, ← mul_one (R.J i)]
omit [DecidableEq σ] in
/-- 沿滤子验证R.MesUnif。 -/
theorem FilterExpCond_3.addGtLog (h : FilterExpCond_3 R (z α) (z γ)) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ)
    (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) : R.MesUnif (Z α + coeffEqSupp P • Z γ) (z α) := by
  refine hZImpl.monoOfForall hNeA (h.logBd ?_)
  filter_upwards [hP, UFTopUnif.tendstoFilter.eventually_ge_atTop 1] with i hi hJA
  rw [Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (R.prLePow hi hJA).2.2.2
/-- 由比值定义oneA。 -/
def oneA (S : IndepH R) (z₀ : S.X) (m : ℝ) (k : ℕ) (a : ℝ≥0) : ℝ := dist z₀ (S.truncate a z₀) + √(2 * m / k)
/-- 化简后证明Tendsto。 -/
theorem tendstoGtLam7 (z₀ : S.X) (m : ℝ) : Tendsto (fun j : ℕ => oneA S z₀ m (j + 2) j) atTop (𝓝 0) := by
  have tail := (tendsto_const_nhds (x := z₀)).dist ((S.tendstoGtAtTop_11 z₀).comp tendsto_natCast_atTop_atTop)
  have root := (tendsto_const_nhds (x := 2 * m).div_atTop
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).sqrt
  simpa only [oneA, Function.comp, dist_self, Real.sqrt_zero, add_zero] using tail.add root
/-- 用外延性验证幂的上界。 -/
theorem finGt_3 (hn : 0 < R.n) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) (completionE : FilterExpCond_3 R (z α) (z γ))
    (hw : SubMem (fun j => w (α, j)) fun j => w (γ, j)) {k : ℕ} (hk : 2 ≤ k) (a : ℝ≥0) : R.FilterCond fun P =>
    radius (S.K Z w) ^ 2 - 6 * oneA S (S.K Z w) (eNNRealLeMetric R.n S.κ (fun j => w (α, j)) - eNNRealLeMetric R.n S.κ fun j => w (γ, j)) k a *
      radius (S.K Z w) ≤
    S.valLePow3.limTop (.fin P) (S.K (Function.update Z α (Z α + coeffEqSupp P • Z γ)) w) (S.valLePow3.ν (.fin P) (S.K Z w)) := by
  let N : Fin k → ℤ := fun v => -((v : ℕ) + 1)
  have neg : ∀ v, N v < 0 := fun v => by simp only [N]; omega
  have inj : Function.Injective N := fun v v' e => Fin.ext (by simp only [N] at e; omega)
  have pos : 0 < k := by omega
  obtain ⟨F⟩ := S.logBoundRep hZImpl hNeA completionE.logBound_298 w inj a
  obtain ⟨x₀, y₀, hy₀, e₀, -, upper, distLeMul2⟩ := S.distInlCond hn F hZImpl hNeA pos inj hw 0 1 (UFTopUnif.cGt 0)
    (UFTopUnif.cGt 1) (.of_forall fun _ => ⟨one_ne_zero, isCoprime_one_right, fun v => by simpa using (neg v).ne'⟩)
    ⟨_, by simpa using hZImpl.addGtLog α⟩
  rw [one_smul, zero_smul, add_zero, Function.update_eq_self] at distLeMul2
  refine ((filterLeFin F hk neg hy₀ (e₀.mono fun _ => And.left)).depGt UFTopUnif.filterCondGtFilter).mono
    fun P ⟨stepBd2, subA⟩ => ?_
  have hP := UFTopUnif.finAux_4 subA
  have size := completionE.addGtLog hZImpl hNeA subA
  obtain ⟨x, y, hy, e, -, -, opTgt⟩ := S.distInlCond hn F hZImpl hNeA pos inj hw (coeffEqSupp P) 1 hP.2.1 (UFTopUnif.cGt 1)
    (.of_forall fun i => ⟨one_ne_zero, isCoprime_one_right, fun v =>
      ((mul_one (N v)).trans_lt ((neg v).trans_le (Int.natCast_nonneg (P i)))).ne'⟩) ⟨_, by rwa [one_smul]⟩
  rw [one_smul] at opTgt
  have evalEqZero_3 := LocalGeometry.GradedFam.famAux_2 hZImpl
  have hk' : (0 : ℝ) < k := by exact_mod_cast pos
  refine S.valLePow3.powBoundAux_276 hP (S.valLePow3.sqEqSqDistNonnegEq evalEqZero_3 (evalEqZero_3.famUpdate hNeA ⟨_, size⟩) w) ?_ distLeMul2 opTgt
    (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (S.shortLipschitzWithLe a _) ?_
  · rw [MetricCone.val3, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ hk']
    exact upper
  · rw [S.valLePow3.natAbsEqMul _ _ _ _ hP, MetricCone.val3, NNReal.coe_inv, NNReal.coe_natCast]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (stepBd2 x y hy (e.mono fun _ => And.left)) (inv_pos.2 hk').le)
    ring
/-- 化简后证明R.FilterCond。 -/
theorem finGt (hn : 0 < R.n) (hZImpl : R.LocMeasureCond_2 Z z) (hNeA : α ≠ γ) (completionE : FilterExpCond_3 R (z α) (z γ)) :
    R.FilterCond fun P => S.valLePow3.UpdateCond_3 (.fin P) (coeffEqSupp P) Z α γ := by
  obtain ⟨T, count, sub, dense⟩ := TopologicalSpace.exists_countable_dense_subset
    {w : σ × Fin R.n → ℝ≥0 | SubMem (fun j => w (α, j)) fun j => w (γ, j)}
  have rangeUnion := UFTopUnif.FilterCond.tailGt count fun w hw => UFTopUnif.FilterCond.all fun j : ℕ =>
    finGt_3 (S := S) hn hZImpl hNeA completionE (sub hw) (Nat.le_add_left 2 j) j
  refine (rangeUnion.depGt UFTopUnif.filterCondGtFilter).mono fun P ⟨h, subA⟩ => ?_
  have hP := UFTopUnif.finAux_4 subA
  have size := completionE.addGtLog hZImpl hNeA subA
  have evalEqZero_3 := LocalGeometry.GradedFam.famAux_2 hZImpl
  refine S.valLePow3.updateCond_3 hP evalEqZero_3 hNeA ⟨_, size⟩ dense fun w hw => ?_
  refine S.valLePow3.distLeAntisymmEq hP (S.valLePow3.sqEqSqDistNonnegEq evalEqZero_3 (evalEqZero_3.famUpdate hNeA ⟨_, size⟩) w)
    (le_of_tendsto' (x := atTop) ?_ (h w hw))
  simpa using (((tendstoGtLam7 (S.K Z w) _).const_mul 6).mul_const (radius (S.K Z w))).const_sub (radius (S.K Z w) ^ 2)
end DivAtTopTendstoConstNhds
end APF.Ultralimits
end
end

/- P.M59450 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA
namespace IndepH
variable {R : UFTopUnif} (S : IndepH R)
/-- 由elimGt_3推出所需的Z存在。 -/
private theorem existsEmptyElim {σ : Type} [Fintype σ] {z : σ → ℕ → ℝ} (hz : ∀ α, R.FilterLogCond (z α)) :
    ∃ Z, R.LocMeasureCond_2 Z z :=
  (UFTopUnif.elimGt_3 (σ := Empty) (Z := fun α => α.elim) (fun α => α.elim) hz).imp fun _ => And.left
/-- 由all推出所需的Z存在。 -/
private theorem filterCond_8 {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
    {Q : ∀ m, (Fin m → smVarieties) → (Fin m → ℕ → ℝ) → (ℕ → ℕ) → Prop}
    (h : ∀ m Z z, R.LocMeasureCond_2 Z z → R.FilterCond (Q m Z z)) : R.FilterCond fun P => ∀ m (z : Fin m → ℕ → ℝ),
      (∀ α, z α ∈ 𝔖) → (∀ α, R.FilterLogCond (z α)) → ∃ Z, R.LocMeasureCond_2 Z z ∧ Q m Z z P := by
  refine .all fun m => .tailGt (Set.countable_pi fun _ => count) fun z _ => .instMaxAux fun hz => ?_
  obtain ⟨Z, hZImpl⟩ := existsEmptyElim hz
  exact (h m Z z hZImpl).mono fun P hP => ⟨Z, hZImpl, hP⟩
/-- 化简后证明所需的m存在。 -/
private theorem existsEquivFinCompDef {𝔖 : Set (ℕ → ℝ)} {Q : ∀ m, (Fin m → smVarieties) → (Fin m → ℕ → ℝ) → Prop}
    (h : ∀ m (z : Fin m → ℕ → ℝ), (∀ α, z α ∈ 𝔖) → (∀ α, R.FilterLogCond (z α)) → ∃ Z, R.LocMeasureCond_2 Z z ∧ Q m Z z)
    {σ : Type} [Fintype σ] {Z : σ → smVarieties} {z} (hZImpl : R.LocMeasureCond_2 Z z) (hz : ∀ α, z α ∈ 𝔖) :
    ∃ (m : ℕ) (e : σ ≃ Fin m) (Z₀ : Fin m → smVarieties), R.LocMeasureCond_2 Z₀ (z ∘ e.symm) ∧ R.LocMeasureCond_2 (Z₀ ∘ e) z ∧
      Q m Z₀ (z ∘ e.symm) := by
  let e := Fintype.equivFin σ
  obtain ⟨Z₀, dependsOnAux_13, hQ⟩ := h _ (z ∘ e.symm) (fun _ => hz _) fun _ => hZImpl.2.1 _
  exact ⟨_, e, Z₀, dependsOnAux_13, by simpa [Function.comp_def] using dependsOnAux_13.comp e.toEmbedding, hQ⟩
variable {𝔖 : Set (ℕ → ℝ)} (count : 𝔖.Countable)
include count
/-- 由rangeUnion推出R.FilterCond。 -/
private theorem filterCondGtFin_4 : R.FilterCond fun P => S.valLePow3.RangeValRingCond (.fin P) 𝔖 := by
  have rangeUnion := filterCond_8 count (Q := fun _ Z _ P => S.valLePow3.ScalarColumnImageDepCond (.fin P) (Set.range (S.K Z)))
    fun _ _ _ hZImpl => DivAtTopTendstoConstNhds.filterCondGtFin_2 (.famAux_2 hZImpl)
  refine (rangeUnion.depGt UFTopUnif.filterCondGtFin).mono fun P ⟨h, hP⟩ σ _ Z z hZImpl hz => ?_
  obtain ⟨m, e, Z₀, dependsOnAux_13, dependsOn15, clean⟩ := existsEquivFinCompDef h hZImpl hz
  exact S.valLePow3.rangeAux_48 hP dependsOn15 hZImpl (S.valLePow3.rangeAux_37 (.famAux_2 dependsOnAux_13) e clean)
/-- 由rangeUnion推出fin。 -/
private theorem filterLeExp : R.FilterCond fun P => ∀ (Z : Fin 2 → smVarieties) z, R.LocMeasureCond_2 Z z → (∀ α, z α ∈ 𝔖) →
    (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
    S.valLePow3.ScalarColumnImageDepCond (.fin P) (Set.range (S.valLePow3.K ![Z 0 + Z 1, Z 0])) := by
  have rangeUnion : R.FilterCond fun P => ∀ z ∈ {z : Fin 2 → ℕ → ℝ | ∀ α, z α ∈ 𝔖}, (∀ α, R.FilterLogCond (z α)) →
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) →
      ∃ Z, R.LocMeasureCond_2 Z z ∧ S.valLePow3.ScalarColumnImageDepCond (.fin P) (Set.range (S.K ![Z 0 + Z 1, Z 0])) := by
    refine .tailGt (Set.countable_pi fun _ => count) fun z _ => .instMaxAux fun hz => .instMaxAux fun completionE => ?_
    obtain ⟨Z, hZImpl⟩ := existsEmptyElim hz
    exact (DivAtTopTendstoConstNhds.filterCondGtFin_2 (LocalGeometry.famAux_22 hZImpl completionE)).mono fun P hP => ⟨Z, hZImpl, hP⟩
  refine (rangeUnion.depGt UFTopUnif.filterCondGtFin).mono fun P ⟨h, hP⟩ Z z hZImpl hz completionE => ?_
  obtain ⟨Z₀, dependsOnAux_13, clean⟩ := h z hz hZImpl.2.1 completionE
  exact S.valLePow3.rangeAux_46 hP dependsOnAux_13 hZImpl completionE clean
/-- 分情形证明MatIsSymmCases。 -/
private theorem filterCondFin (hn : 0 < R.n) : R.FilterCond fun P => ∀ w ∈ 𝔖, ∀ w' ∈ 𝔖,
    DivAtTopTendstoConstNhds.FilterExpCond_3 R w w' → S.valLePow3.MatIsSymmCases (.fin P) 𝔖 w w' := by
  have rangeUnion := filterCond_8 count (Q := fun _ Z z P => ∀ α γ, α ≠ γ → DivAtTopTendstoConstNhds.FilterExpCond_3 R (z α) (z γ) →
      S.valLePow3.UpdateCond_3 (.fin P) (coeffEqSupp P) Z α γ)
    fun _ _ _ hZImpl => .all fun _ => .all fun _ => .instMaxAux fun hNeA => .instMaxAux fun completionE => DivAtTopTendstoConstNhds.finGt hn hZImpl hNeA completionE
  refine (rangeUnion.depGt UFTopUnif.filterCondGtFilter).mono fun P ⟨h, subA⟩ w hw w' hw' completionE σ _ _ Z z α γ a hNeA hZImpl hα hγ sumSm2 ha => ?_
  subst hα hγ
  have hz : ∀ δ, z δ ∈ 𝔖 := fun δ => by
    by_cases h₁ : δ = α
    · rwa [h₁]
    by_cases h₂ : δ = γ
    · rwa [h₂]
    exact sumSm2 δ h₁ h₂
  obtain ⟨m, e, Z₀, dependsOnAux_13, dependsOn15, step⟩ := existsEquivFinCompDef h hZImpl hz
  have size := Exists.intro _ (completionE.addGtLog dependsOn15 hNeA subA)
  exact S.valLePow3.updateCond_2 (UFTopUnif.finAux_4 subA) dependsOn15 hZImpl hNeA size (S.valLePow3.updateCond (.famAux_2 dependsOnAux_13) e hNeA
    size (step _ _ (e.injective.ne hNeA) (by simpa using completionE))) a ha
omit count in
/-- 由count推出所需的ℕ存在。 -/
theorem algebE (hn : 0 < R.n) :
    ∀ 𝔖 : Set (ℕ → ℝ), 𝔖.Countable → ∃ 𝒢 : ℕ → Finset ℕ, (∀ i, 𝒢 i ⊆ R.subA i) ∧
    {p : ℕ × ℕ | p.2 ∈ 𝒢 p.1} ∈ R.algMapGt ∧ ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ 𝒢 i) →
      S.valLePow3.ValH 𝔖 P := fun _ count =>
  ((S.filterCondGtFin_4 count).depGt ((S.filterLeExp count).depGt (S.filterCondFin count hn))).jLeRk
end IndepH
end APF.Ultralimits
end
end

/- P.M93477 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
/-- 逐点定义leAddRightGood。 -/
def IndepH.leAddRightGood {R : UFTopUnif} (S : IndepH R) (hn : 0 < R.n) {a b c : ℕ → ℕ}
    (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i)) (hc : R.FilterExp2 (coeffEqSupp c)) :
    DistGtValRingFilterDepth R a b c :=
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  { toLocalGeometry := S.valLePow3
    distGt := S.distGt hn
    good := S.algebE hn
    hMvPolyLeBound := S.ssAux
    S := S.SSCore
    distBd116 := S.subLeDist_26
    tendstoGtMvPoly := S.tendstoGtMvPoly
    infLog := S.infLog a c
    valRingEq_4 := S.valRingEq_4
    valueEqZero_252 := S.valueEqZero_252
    valRingEq_3 := S.valRingEq_3 hac hc
    subLeValRing := S.subLeValRing
    UnifBd := S.mvPolyLeValRing h hc
    κ₁ := S.κ₁
    filterLeLog := S.filterLeLog hn }
end APF.Ultralimits
end
end

/- P.M37072 -/
/- 控制素数集上剩余映射的累计误差。 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open Ultralimits Ultralimits.BddDeg
/-- 由定义得所需的S'存在。 -/
theorem resLim {R : UFTopUnif} (S : IndepH R) (mvPolynomialIff naturalAux_20 : ℕ → ℝ)
    (ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (S.A.res p.2) R.n)
    (lim : Tendsto (fun i => mvPolynomialIff i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (hTendstoGtLam_3 : Tendsto (fun i => naturalAux_20 i / S.lam i) (R.U : Filter ℕ) (𝓝 S.κ₁))
    (zeta : ∀ᶠ p in R.filterPrimes, SmOnePt (ζ p) (mvPolynomialIff p.1) (naturalAux_20 p.1) (S.lam p.1))
    (opTgt : ∀ ε > 0, ∀ᶠ p in R.filterPrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), LocU (fun ω α => E α ω) →
      dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1) :
    ∃ S' : IndepH R, S'.κ = S.κ ∧ S'.κ₁ = S.κ₁ ∧ S'.mvPolynomialIff = mvPolynomialIff ∧
      ∀ q : ∀ p : ℕ × Nat.Primes, ∀ W : ResGeo.ResGG p.2, BotCases (p := p.2) W R.n → Prop,
        (∀ᶠ p in R.filterPrimes, q p _ (ζ p)) → ∀ᶠ p in R.filterPrimes, q p _ (S'.ζ p) :=
  ⟨{ S with
      mvPolynomialIff := mvPolynomialIff
      naturalAux_20 := naturalAux_20
      hTendstoGtLam := lim
      hTendstoGtLam_2 := hTendstoGtLam_3
      ζ := ζ
      lam3 := zeta
      rangeAux_3 := fun _ _ _ k _ hNeA ha hε => SideWindows.filterPrimesLam lim opTgt k hNeA ha hε
      lift := fun z hz j => by
        obtain ⟨L, y, E, size, adm, height, hat, red⟩ := S.lift z hz j
        exact ⟨L, y, E, size, adm, height, hat, SideWindows.distEqFilterPrimes opTgt hat.1 red⟩ },
    rfl, rfl, rfl, fun _ h => h⟩
/-- 由多项式不等式推出所需的S存在。 -/
theorem filterPrimesEq_2 {A : AGG} (d : ArakDeg A) {C} (hA : d.NumMap C) {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1)
    (R : UFTopUnif) : ∃ S : IndepH R, S.κ = (1 - θ ^ 2) / 2 ∧ S.κ₁ = 1 - θ ∧
      ∀ᶠ p in R.filterPrimes, ValMvP (S.ζ p) (S.mvPolynomialIff p.1) := by
  obtain ⟨b, C', Λ, ζ, ζ', hb, both, hκ, hκ₁⟩ := SideWindows.primesRes_3 (andLamBoundGt d hA) R.n h0 h1
  have hT := both.mono fun _ h => h.1
  have largeAux := R.hJA.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  let S : IndepH R := {
    A := A
    d := d
    c₀ := C
    hA := hA
    lam := fun i => lePrimes b (R.J i)
    tendstoGtLam_2 := tendsto_nat_ceil_atTop.comp ((tendstoGtLog_6 (by omega)).comp R.hJA)
    powBd15 := largeAux.mono fun i ht => (le_self_pow₀ (by linarith) (by omega)).trans logBd17
    lamLeExp := by
      filter_upwards [largeAux, R.hJA.eventually (logLePow_6 (b + 1) (by norm_num : (0 : ℝ) < 1 / 20))]
        with i ht le using (logBound_87 ht).trans le
    κ := (1 - θ ^ 2) / 2
    κ₁ := 1 - θ
    hValuePos_7 := by nlinarith
    mvPolynomialIff := fun i => zilberHeights (R.J i) (Λ (R.J i))
    naturalAux_20 := fun i => srMem3 (R.J i) (Λ (R.J i))
    hTendstoGtLam := hκ.comp R.tendstoFilter
    hTendstoGtLam_2 := hκ₁.comp R.tendstoFilter
    ζ := fun p => ζ (R.J p.1) p.2
    lam3 := filterPrimesSubringMembership hT
    rangeAux_3 := fun _ _ _ k _ hNeA ha hε => filterPrimes_5 hT hκ k hNeA ha hε
    lift := fun _ hz j => exliftA hA hb hT hκ hz j }
  have lim := SideWindows.tendstoGtAtTop_36 (g := fun J => zetaA (srMem J) (Λ J)) 2 (fun _ => sq_nonneg _) hκ
    (hT.mono fun _ h => SideWindows.sumBd18 (valNonneg19 h.largeAux).1 (valNonneg19 h.largeAux).2 fun l hl => (h.mem l hl).1)
  have hTendstoGtLam_3 := SideWindows.tendstoGtAtTop_36 (g := fun J => zeta2 (srMem J) (Λ J)) 1 (fun _ => Nat.cast_nonneg _) hκ₁
    (hT.mono fun _ h => by
      simpa only [pow_one] using
        SideWindows.sumBound_56 (valNonneg19 h.largeAux).1 (valNonneg19 h.largeAux).2 fun l hl => (h.mem l hl).1)
  have comapSm3 : ∀ᶠ p in R.filterPrimes, SideWindows.PrNeZeroSide (srMem (R.J p.1)) (Λ (R.J p.1)) (lePrimes b (R.J p.1))
      (ζ' (R.J p.1) p.2) (ζ (R.J p.1) p.2) := by
    filter_upwards [powBoundAux_316, R.tendstoFilterPrimes.eventually (filter3 both)] with p window h using h.2 p.2 window.1 window.2
  have small := (tendstoSubringMembership.const_mul √(2 * R.n)).comp (R.tendstoFilter.comp R.tendstoFilterPrimes)
  rw [mul_zero] at small
  obtain ⟨S', e, e₁, mvPolynomialIff, keep⟩ := resLim S (fun i => zetaA (srMem (R.J i)) (Λ (R.J i)))
    (fun i => zeta2 (srMem (R.J i)) (Λ (R.J i))) (fun p => ζ' (R.J p.1) p.2) (lim.comp R.tendstoFilter)
    (hTendstoGtLam_3.comp R.tendstoFilter) (comapSm3.mono fun _ h => h.lam3) fun ε hε => by
      filter_upwards [comapSm3, small.eventually_le_const hε] with p h le σ _ _ E a hE
      exact (h.opTgt E a hE).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right le (by positivity)) (Nat.cast_nonneg _))
  refine ⟨S', e, e₁, ?_⟩
  rw [mvPolynomialIff]
  exact keep (fun p _ ξ => ValMvP ξ (zetaA (srMem (R.J p.1)) (Λ (R.J p.1)))) (comapSm3.mono fun _ h => h.exact)
end APF.PPM
end
end

/- P.M07370 -/
/- 估计本原元与范数形式所需的参数。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open Ultralimits Ultralimits.IndepH RLat
variable {R : UFTopUnif}
/-- 逐点定义onePosLeRfl_2。 -/
def onePosLeRfl_2 (S : IndepH R) (hn : 0 < R.n) : DistGtValRingFilterDepth R (fun _ => 1) (fun _ => 1) fun _ => 2 :=
  S.leAddRightGood hn (fun _ => ⟨one_pos, le_rfl, rfl, Nat.coprime_one_left 1⟩) (UFTopUnif.cGt _)
/-- 汇集S、hn等数据。 -/
structure Data (X : mat7) (R : UFTopUnif) (τ : Fin 7 → ℝ≥0) where
  S : FSF X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : mat2 R.n → smVarieties
  hElimGt : R.LocMeasureCond_2 Z (zMembership_2 R τ)
  E : ∀ p : ℕ × Nat.Primes, mat2 R.n → MSS → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.FilterPrimesPrimes Z E
namespace Data
variable {X : mat7} {τ : Fin 7 → ℝ≥0} (d : Data X R τ)
/-- 取T为d.S.toIndepH。 -/
abbrev T : IndepH R := d.S.toIndepH
/-- 取s为√d.T.κ。 -/
def s : ℝ := √d.T.κ
/-- 由onePosLeRfl_2构造mvPEqEval。 -/
def mvPEqEval (y : Pt unifOnA) (s t : InrD R.n → ℝ≥0) : d.T.X := existsFiniteDimensionalFinrank (onePosLeRfl_2 d.T d.hn) d.Z y s t
/-- 逐点定义valA2。 -/
def valA2 (y : Pt unifOnA) : d.T.X := d.mvPEqEval y (fun β => τ β.submatId) 0
/-- 由d.T.supId构造val。 -/
def val (x : DepTight (Pt unifOnA) R.n) : d.T.SubGtCarrier := (d.T.supId (d.mvPEqEval x.y x.s x.t)).step (x.β * d.s)
/-- 由d.T.idlInc构造valPrimes。 -/
def valPrimes (z : Pt unifOnA) : Set d.T.SubGtCarrier := {U | ∃ V, d.T.idlInc V = U ∧ d.T.valPrimes (d.valA2 z) V}
/-- 由比值定义ixA。 -/
def ixA (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.SubGtCarrier) : ℝ := d.T.lengthA u (g * d.s) (d.T.matAckMem U) (d.T.matAckMem U') / d.s
/-- 取σ为√(d.T.mvPolynomialIff p.1)。 -/
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.mvPolynomialIff p.1)
/-- 由Real.sqrt_pos.2推出d.s为正。 -/
theorem valuePos_57 : 0 < d.s := Real.sqrt_pos.2 d.T.hValuePos_7
include d in
/-- 由depthAux_9推出IntLog。 -/
theorem depthAux_15 : IntLog R τ 0 := depthAux_9 fun l => (d.hτ l).1
variable {y z : Pt unifOnA} {u : ℕ → ℕ} {g : ℝ}
/-- 由topDep推出d.T.valLePow3.Top。 -/
theorem top (hy : IntLog R τ y) : d.T.valLePow3.Top (P₀ R) (d.valA2 y) :=
  topDep (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy valRingEqOne.1 valRingEqOne.2
/-- 由depEq_20推出d.mvPEqEval恒等式。 -/
theorem depEqEq_2 (hy : IntLog R τ y) {s t : InrD R.n → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y β.submatId = 0) : d.mvPEqEval y s t = d.mvPEqEval 0 s t :=
  depEq_20 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy h
/-- 由depEq_26推出和式恒等式。 -/
theorem addEq_49 (hy : IntLog R τ y) (s s' t t' : InrD R.n → ℝ≥0) :
    d.mvPEqEval y (s + s') (t + t') = (APF.Ultralimits.MetricCone.box (d.mvPEqEval y s t) (d.mvPEqEval y s' t')) :=
  depEq_26 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy s s' t t'
/-- 由depEq_24推出d.mvPEqEval恒等式。 -/
theorem depIdEq (hy : IntLog R τ y) (ξ : ℝ≥0) (s t : InrD R.n → ℝ≥0) : d.mvPEqEval y (ξ • s) (ξ • t) = ξ • d.mvPEqEval y s t :=
  depEq_24 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy ξ s t
/-- 由depEq_21推出d.T.D恒等式。 -/
theorem valuationEq_59 (hy : IntLog R τ y) (s t : InrD R.n → ℝ≥0) : d.T.D (d.mvPEqEval y s t) = cPair (d.mvPEqEval y s t) (d.valA2 y) :=
  depEq_21 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy s t
/-- 由depEqZero_5推出cPair为零。 -/
theorem logE10 (hy : IntLog R τ y) (s t : InrD R.n → ℝ≥0) : cPair (d.mvPEqEval y s 0) (d.mvPEqEval y 0 t) = 0 :=
  depEqZero_5 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy s t
/-- 由depAux_44推出d.T.valLePow3.SmMat3。 -/
theorem mvPEqLam (hy : IntLog R τ y) (t : InrD R.n → ℝ≥0) : d.T.valLePow3.SmMat3 (P₀ R) (d.valA2 y) (d.mvPEqEval y 0 t) :=
  depAux_44 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hElimGt hy valRingEqOne.1 (valRingEqOne.2.symm ▸ one_pos) _ _ _ _
/-- 由overEqUnfoldGt推出d.T.KillingSm。 -/
theorem finrankEqGt (hy : IntLog R τ y) (s t : InrD R.n → ℝ≥0) :
    d.T.KillingSm (d.mvPEqEval y s t) fun p => d.T.ζ p (column (rkBd p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt s t) :=
  d.T.overEqUnfoldGt (fun α => ⟨_, (finrankEqDep_2 d.hElimGt hy).addGtLog α⟩) (finrankEqGt_2 d.hat) _
/-- 沿滤子验证Continuous。 -/
theorem mvPolyEqSubtype {x : DepTight (Pt unifOnA) R.n} (hy : IntLog R τ x.y) (hx : x.ElimInr2) :
    Continuous fun c => APF.val ((d.T.supId (d.mvPEqEval x.y x.s x.t)).step c) := by
  refine (d.finrankEqGt hy _ _).continuousGtSupEq (fun e => ?_) ?_
  · have := (depIff_2 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hy).1 e
    exact hx.elim (· this.1) (· this.2)
  · filter_upwards [d.S.normal, (finrankEqGt_2 (y := x.y) d.hat).1] with p hp hu using hp _ _ hu
/-- 由d.T.indepCond推出属于d.valPrimes。 -/
theorem valuationPrimesMembership (x : DepTight (Pt unifOnA) R.n) (hy : IntLog R τ x.y) (hx : x.ElimInr2) : d.val x ∈ d.valPrimes x.y := by
  have e : d.T.indepCond (d.mvPEqEval x.y x.s x.t) (d.valA2 x.y) = d.T.D (d.mvPEqEval x.y x.s x.t) :=
    le_antisymm (d.top hy _) ((d.valuationEq_59 hy _ _).trans_le (d.T.valLePow3.matrixBound_9 _ _ _ valRingEqOne.1))
  obtain ⟨V, hV, h⟩ := rkEqSpan _ (d.mvPolyEqSubtype hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩
/-- 化简后证明d.valPrimes恒等式。 -/
theorem valuationPrimesEq (y : Pt ℤ) : d.valPrimes (fun l => (y l : unifOnA)) = d.valPrimes 0 := by
  have e : d.T.valLePow3.ν (P₀ R) (d.valA2 fun l => (y l : unifOnA)) = d.T.valLePow3.ν (P₀ R) (d.valA2 0) :=
    infEq_5 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt d.T.evalIff valRingEqOne.1 valRingEqOne.2 y
  simp only [valPrimes, valuationPrimesIff e]
/-- 用归纳法证明d.val的上界。 -/
theorem distBd6 (t : InrD R.n → ℝ≥0) (U : d.T.SubGtCarrier) (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  simp only [val, zero_mul] at h ⊢
  have zero : d.mvPEqEval 0 0 0 = 0 := (depIff_2 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt d.depthAux_15).2 ⟨rfl, rfl⟩
  induction t using Pi.single_induction with
  | zero => rw [zero, supEq_8.aevalIff, L2F.stepEqBot, ite_eq_left le_rfl]; exact le_top
  | add f g hf hg =>
    have := d.addEq_49 d.depthAux_15 0 0 f g
    rw [add_zero] at this
    rw [this, supEq_8.box]
    simpa using (le_inf hf hg).trans (L2F.stepBd6 _ _ 0 0)
  | single β ξ =>
    have := d.depIdEq d.depthAux_15 ξ 0 (Pi.single β 1)
    rw [smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
    rw [this, supEq_8.smul]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [RMA.zero_smul', L2F.stepEqBot, ite_eq_left le_rfl]
      exact le_top
    · rw [L2F.stepBd hξ, zero_div]
      exact h β
/-- 改写后证明d.ixA恒等式。 -/
theorem mulEq_481 (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (V V' : d.T.sa3) :
    d.ixA u g (d.T.idlInc V) (d.T.idlInc V') = d.T.lengthA u (g * d.s) V V' / d.s := by
  rw [ixA, keyBdEq hu (mul_nonneg hg d.valuePos_57.le) (d.T.idealInclusionEqT _) (d.T.idealInclusionEqT _)]
/-- 由线性关系推出d.ixA的上界。 -/
theorem finBd2 (U U' : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) :
    d.ixA u g U U' ≤ (valSr.fin u).depth R * g * rel U U' := by
  have := finBd hu (mul_nonneg hg d.valuePos_57.le) (d.T.matAckMem U) (d.T.matAckMem U')
  rw [idealInclusionEqT, idealInclusionEqT] at this
  rw [ixA, div_le_iff₀ d.valuePos_57]
  linarith
/-- 改写后证明d.ixA的上界。 -/
theorem addBd25 (U U' hGt_10 : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) :
    d.ixA u g U hGt_10 ≤ d.ixA u g U U' + d.ixA u g U' hGt_10 := by
  rw [ixA, ixA, ixA, ← add_div]
  exact div_le_div_of_nonneg_right (tBound_2 hu (mul_nonneg hg d.valuePos_57.le) _ _ _) d.valuePos_57.le
/-- 改写后证明并的上界。 -/
theorem valLeAdd2 (U' : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (hz : IntLog R τ z) :
    ∀ U₁ ∈ d.valPrimes z, ∀ U₂ ∈ d.valPrimes z, d.ixA u g (U₁ ⊔ U₂) U' ≤ d.ixA u g U₁ U' + d.ixA u g U₂ U' := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.hyperfilterNeMul.surj U'
  have := h₁.1.addBound_115 h₂.1 hu (mul_nonneg hg d.valuePos_57.le) V'
  rw [(h₁.valuationPrimesEqZero (d.top hz) h₂).2.2, add_zero] at this
  rw [← idealInc, d.mulEq_481 hu hg, d.mulEq_481 hu hg, d.mulEq_481 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.valuePos_57.le
/-- 改写后证明交的上界。 -/
theorem valLeAdd (U' : d.T.SubGtCarrier) (hu : (valSr.fin u).SrLam R) (hg : 0 ≤ g) (hz : IntLog R τ z) :
    ∀ U₁ ∈ d.valPrimes z, ∀ U₂ ∈ d.valPrimes z, d.ixA u g U' (U₁ ⊓ U₂) ≤ d.ixA u g U' U₁ + d.ixA u g U' U₂ := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.hyperfilterNeMul.surj U'
  have := h₁.1.addBound_124 h₂.1 hu (mul_nonneg hg d.valuePos_57.le) V'
  rw [(h₁.valuationPrimesEqZero (d.top hz) h₂).2.2, add_zero] at this
  rw [← idealInc2, d.mulEq_481 hu hg, d.mulEq_481 hu hg, d.mulEq_481 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.valuePos_57.le
/-- 改写后证明差非正。 -/
theorem intSubr (s : InrD R.n → ℝ≥0) (β : ℝ) (hu : (valSr.fin u).SrLam R) (hd : 0 < (valSr.fin u).depth R)
    (h2 : 2 * (valSr.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : IntLog R τ z) (e : z 6 = coeffEqSupp u)
    (hs : ∀ b, s b = if InrD.submatId b = 6 then 1 else 0) : d.ixA u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (valueNonpos_5 (x := d.mvPEqEval z s 0) (x' := d.mvPEqEval 0 s 0) (β := β * d.s) hu
    (mul_nonneg hg d.valuePos_57.le) (finEq_2 (W := onePosLeRfl_2 d.T d.hn) d.hn d.hτ d.hElimGt hz hu hd h2 e hs)
    (d.T.idealInclusionEqT _).le ?_) d.valuePos_57.le
  rw [idealInclusionEqT, ← sub_mul]
  rfl
/-- 由线性关系推出和式的上界。 -/
theorem finLeSum {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ) (ω : Fin 7 → ℝ≥0) (γ : ℝ) (U K : d.T.SubGtCarrier)
    (hu : ∀ f, (valSr.fin (u f)).SrLam R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (valSr.fin (u f)).LinearIndependentCond_2 R (.fin (u f')))
    (hz : IntLog R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (hU : U ∈ d.valPrimes z) (hK : K ∈ d.valPrimes 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω β.submatId, 0⟩) (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω β.submatId, γ⟩ ≤ K) :
    (∑ f, (valSr.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.ixA (u f) (g f) U K := by
  obtain ⟨V, rfl, hV⟩ := hU
  obtain ⟨V', rfl, hV'⟩ := hK
  have inv : d.mvPEqEval z 0 (fun β => ω β.submatId) = d.mvPEqEval 0 0 fun β => ω β.submatId := d.depEqEq_2 hz fun _ => .inl zero_le
  have e : ((APF.Ultralimits.MetricCone.box (d.valA2 z) (d.mvPEqEval 0 0 (fun β => ω β.submatId))) : d.T.X) = (APF.Ultralimits.MetricCone.box (d.valA2 0) (d.mvPEqEval 0 0 fun β => ω β.submatId)) := by
    rw [valA2, valA2, ← d.addEq_49 d.depthAux_15, ← inv, ← d.addEq_49 hz]
    exact d.depEqEq_2 hz fun β => (hω β.submatId).imp (fun h => by simp [h]) And.right
  have hi₀ := d.logE10 d.depthAux_15 (fun β => τ β.submatId) fun β => ω β.submatId
  have h := IndepH.finLeSum (d.top d.depthAux_15) ((d.valuationEq_59 d.depthAux_15 _ _).trans ((MetricCone.matE _ _).trans hi₀)) hi₀.ge
    (d.mvPEqLam d.depthAux_15 _) (inv ▸ d.mvPEqLam hz _) e hV hV' lo hi (u := u) (g := fun f => g f * d.s)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 d.valuePos_57.le⟩) hd
  simp only [fun f => d.mulEq_481 (hu f).1 (hu f).2 V V']
  rw [← Finset.sum_div, le_div_iff₀ d.valuePos_57]
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  linarith
/-- 化简后证明Tendsto。 -/
theorem tendstoGtLam_24 : Tendsto (fun p : ℕ × Nat.Primes => d.σ p / d.T.lam p.1) R.filterPrimes (𝓝 d.s) := by
  refine (d.T.hTendstoGtLam.sqrt.comp R.tendstoFilterPrimes).congr fun p => ?_
  simp [σ, Real.sqrt_div']
/-- 用归纳法证明所需的V存在。 -/
theorem evalEq_145 {x : sm6 (DepTight (Pt unifOnA) R.n)} (hx : x.ForAllA fun a => IntLog R τ a.y ∧ a.ElimInr2) :
    ∃ V, d.T.idlInc V = x.eval d.val ∧
      d.T.SubalgebraMatrixTendstoLamData V fun p => (x.map (DepTight.map (rkBd p.1 _))).eval (prodGt2 (d.T.ζ p) (d.E p) (d.σ p)) := by
  induction x with
  | atom a =>
    obtain ⟨V, hV, h⟩ := d.valuationPrimesMembership a hx.1 hx.2
    refine ⟨V, hV, (d.finrankEqGt hx.1 a.s a.t).stepGt_5 (d.mvPolyEqSubtype hx.1 hx.2).continuousAt h.1 hV
      (b := fun p => a.β * d.σ p) ?_⟩
    simpa only [mul_div_assoc] using d.tendstoGtLam_24.const_mul a.β
  | sup x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊔ V', by rw [idealInc, hV, hV']; rfl, h.smEqTop h'⟩
  | inf x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊓ V', by rw [idealInc2, hV, hV']; rfl, h.degLeN h'⟩
/-- 由comp推出Tendsto。 -/
theorem tendstoGtLam_3 : Tendsto (fun p : ℕ × Nat.Primes => (d.T.lam p.1 : ℝ)) R.filterPrimes atTop :=
  d.T.tendstoGtLam_3.comp R.tendstoFilterPrimes
/-- 沿滤子验证Tendsto。 -/
theorem exists_ne_zero_ne_one : Tendsto d.σ R.filterPrimes atTop := by
  refine (d.tendstoGtLam_24.pos_mul_atTop d.valuePos_57 d.tendstoGtLam_3).congr' ?_
  filter_upwards [d.tendstoGtLam_3.eventually_gt_atTop 0] with p hp using div_mul_cancel₀ _ hp.ne'
/-- 由线性关系推出幂的上界。 -/
theorem small (C : ℝ) : ∀ᶠ p in R.filterPrimes, (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ) := by
  have subA : ∀ᶠ p in R.filterPrimes, (p.2 : ℕ) ∈ R.subA p.1 := R.filterPrimesIffPrime.2 (R.aMembershipEventuallyMem.mono fun _ h _ => h)
  filter_upwards [d.tendstoGtLam_24.eventually_le_const (lt_add_one _), subA, d.tendstoGtLam_3.eventually_ge_atTop 1,
    d.tendstoGtLam_3.eventually_ge_atTop (|C| * (d.s + 1)), R.tendstoFilterPrimes.eventually d.T.lamLePow_3,
    R.tendstoFilterPrimes.eventually (UFTopUnif.tendstoFilter.eventually_ge_atTop 1)] with p h₁ h₂ h₃ h₄ h₅ h₆
  have h0 : 0 ≤ d.σ p := Real.sqrt_nonneg _
  rw [div_le_iff₀ (by linarith)] at h₁
  have h₇ : |C * d.σ p| ≤ R.J p.1 := by
    rw [abs_mul, abs_of_nonneg h0]
    calc |C| * d.σ p ≤ |C| * (d.s + 1) * d.T.lam p.1 := by rw [mul_assoc]; gcongr
      _ ≤ d.T.lam p.1 * d.T.lam p.1 := by gcongr
      _ ≤ R.J p.1 := by rw [← sq]; exact h₅.1.trans h₅.2
  calc (C * d.σ p) ^ 3 ≤ R.J p.1 ^ 3 := (pow_le_pow_left₀ (abs_nonneg _) h₇ 3).trans' (by
        rw [← abs_pow]; exact le_abs_self _)
    _ ≤ R.J p.1 ^ 10 := pow_le_pow_right₀ h₆ (by norm_num)
    _ ≤ _ := (R.prLePow h₂ h₆).2.1
/-- 沿滤子验证p.2等条件同时成立。 -/
theorem ex : ∀ᶠ p in R.filterPrimes, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧ LocU fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1, d.exists_ne_zero_ne_one.eventually_gt_atTop 0] with p h₁ h₂ h₃
  rw [σ, Real.sq_sqrt (Real.sqrt_pos.1 h₃).le]
  exact ⟨h₁, h₂⟩
/-- 逐点定义prod5。 -/
def prod5 : TightFamily X R τ where
  𝔏 := d.T.SubGtCarrier
  val := d.val
  Tight := d.valPrimes
  ixA := d.ixA
  val_inv _ _ _ _ hy h := by simp only [val, d.depEqEq_2 hy fun β => .inl (h β)]
  corner := d.distBd6
  valuationPrimesMembership := d.valuationPrimesMembership
  hTightMembership_2 _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.idealInc _ _, (h.valuationPrimesEqZero (d.top hz) h').1⟩
  hTightMembership _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.idealInc2 _ _, (h.valuationPrimesEqZero (d.top hz) h').2.1⟩
  valuationPrimesEq := d.valuationPrimesEq
  finBd2 _ _ := d.finBd2
  addBd25 _ _ := d.addBd25
  valLeAdd2 _ _ _ := d.valLeAdd2
  valLeAdd _ _ _ := d.valLeAdd
  con _ _ _ := d.intSubr
  finLeSum u g _ ω γ U K hu hd hz hω _ _ := d.finLeSum u g ω γ U K hu hd hz hω
  W := d.T.A.res
  ζ := d.T.ζ
  σ := d.σ
  E := d.E
  ex := d.ex
  exists_ne_zero_ne_one := d.exists_ne_zero_ne_one
  small := d.small
  red _ _ hx hx' := by
    obtain ⟨V, hV, h⟩ := d.evalEq_145 hx
    obtain ⟨V', hV', h'⟩ := d.evalEq_145 hx'
    exact hV ▸ hV' ▸ h.tendstoGtRel h'
end Data
/-- 由hn推出TightCond。 -/
theorem dataProdEq {X : mat7} (h : ∀ R : UFTopUnif, 0 < R.n → Nonempty (FSF X R)) : TightCond X := by
  intro R τ hn hτ
  obtain ⟨S⟩ := h R hn
  have hτ' : ∀ l, 0 < τ l ∧ τ l < 2 := fun l => ⟨(hτ l).1, (hτ l).2.1⟩
  obtain ⟨Z, hZImpl⟩ := existsMatrixDep R hτ'
  obtain ⟨E, hE⟩ := UFTopUnif.zModLePow hZImpl.1 hZImpl.cardCompTendsto
  exact ⟨Data.prod5 ⟨S, hn, hτ', Z, hZImpl, E, hE⟩⟩
end APF.PPM
end
end

/- P.M78305 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.FpDual.AlgA
open APF APF.PPM.WCP MvPolynomial Arithmetic.modularCard Arithmetic.AllDegreesForm
open Arithmetic.HomogSquarefreeCond (submAux_78 submMaxBeta submAux_99 submAux_77 submMaxBeta_2 totalDegreeNatDegree cardAux submMaxBeta_4 submMaxBeta_3
  submAux_85 InjectiveMvPolyCond_2)
open Arithmetic.HomogSquarefreeCond.AlgA (PrimeCharPCond_14 PrimeDepCond PrimeDepCond_3 PrimeDepCond_9 depAux_2 cardAux_10
  supportFilter residualPow
  depSubm depAsSum)
open APF.PPM.RadicalEqProdPrimeFactorsRadical (ex mulMemBall)
namespace PrimeCharPCond_37
open RootSubPowCharPow PrimeCharPCond_22
section Free
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
variable (p K r m) in
/-- 由WittVector.map构造subringWittVector。 -/
def subringWittVector (u : inrE (arithAux_2 r m)) : Subring (WittVector p (psIdl K (arithAux_2 r m))) :=
  (WittVector.map (supported K {v : inrE (arithAux_2 r m) | v ≠ u}).val.toRingHom).range
/-- 用外延性验证属于subringWittVector。 -/
theorem coeffIff_15 {u : inrE (arithAux_2 r m)} {x : WittVector p (psIdl K (arithAux_2 r m))} :
    x ∈ subringWittVector p K r m u ↔ ∀ j, x.coeff j ∈ supported K {v : inrE (arithAux_2 r m) | v ≠ u} := by
  constructor
  · rintro ⟨x', rfl⟩ j
    rw [WittVector.map_coeff]
    exact (x'.coeff j).2
  · intro h
    refine ⟨WittVector.mk p fun j => ⟨x.coeff j, h j⟩, ?_⟩
    ext j
    simp [WittVector.map_coeff]
/-- 由定义得不属于x.coeff。 -/
theorem uNotMemCoeff {u : inrE (arithAux_2 r m)} {x : WittVector p (psIdl K (arithAux_2 r m))}
    (hx : x ∈ subringWittVector p K r m u) (j : ℕ) : u ∉ (x.coeff j).vars := fun h => by
  have := mem_supported.1 (coeffIff_15.1 hx j) (Finset.mem_coe.2 h)
  exact this rfl
/-- 改写后证明属于subringWittVector。 -/
theorem wittVectorMembership_3 (u : inrE (arithAux_2 r m)) (c : WittVector p K) :
    WittVector.map (C : K →+* psIdl K (arithAux_2 r m)) c ∈ subringWittVector p K r m u :=
  coeffIff_15.2 fun j => by
    rw [WittVector.map_coeff]
    exact Subalgebra.algebraMap_mem _ _
/-- 改写后证明属于subringWittVector。 -/
theorem aevalEqMembership_11 {u : inrE (arithAux_2 r m)} {l : IhCases r} (hl : l ≠ u.1.1) :
    aevalId p (arithAux_2 r m) K l ∈ subringWittVector p K r m u :=
  coeffIff_15.2 fun j => by
    simp only [aevalId, WittVector.coeff_mk]
    split_ifs with h
    · exact (X_mem_supported (R := K)).2 fun he => hl (by rw [← he])
    · exact zero_mem _
/-- 改写后证明属于subringWittVector。 -/
theorem wittVectorMembership_4 {u : inrE (arithAux_2 r m)} {c : psIdl K (arithAux_2 r m)}
    (hc : c ∈ supported K {v : inrE (arithAux_2 r m) | v ≠ u}) :
        WittVector.teichmuller p c ∈ subringWittVector p K r m u :=
  ⟨WittVector.teichmuller p ⟨c, hc⟩, by rw [WittVector.map_teichmuller]; rfl⟩
/-- 用外延性验证所需的w存在。 -/
theorem wMembership_11 [CharP K p] (hInv : PrimeCharPCond_14) (y : WittVector p (psIdl K (arithAux_2 r m))) :
    ∃ w : WittVector p (psIdl K (arithAux_2 r m)),
      WittVector.truncate (m + 1) (y * w) =
        WittVector.truncate (m + 1) (WittVector.teichmuller p (y.coeff 0 ^ (m + 1))) ∧
      (∀ lam : ℝ, 0 ≤ lam → CoeffSubmDepCond p K r m 1 lam y → CoeffSubmDepCond p K r m 1 (m * lam) w) ∧
      ∀ u, y ∈ subringWittVector p K r m u → w ∈ subringWittVector p K r m u := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := hInv p K (arithAux_2 r m) m y
  refine ⟨WittVector.mk p fun j => if j ≤ m then w.coeff j else 0, ?_, ?_, ?_⟩
  · have ht : WittVector.truncate (m + 1)
        (WittVector.mk p fun j => if j ≤ m then w.coeff j else 0) =
        WittVector.truncate (m + 1) w := by
      ext i
      simp [WittVector.coeff_truncate, Nat.lt_succ_iff.mp i.2]
    rw [map_mul, ht, ← map_mul, h1]
  · intro lam hlam hy j hj
    simp only [WittVector.coeff_mk, hj, ↓reduceIte]
    exact h2 1 lam hlam (fun _ => zero_le_one) hy j hj
  · intro u hy
    refine coeffIff_15.2 fun j => ?_
    simp only [WittVector.coeff_mk]
    split_ifs with hj
    · refine mem_supported.2 fun v hvAux => ?_
      intro he
      exact h3 u (fun i _ => uNotMemCoeff hy i) j hj (he ▸ hvAux)
    · exact zero_mem _
end Free
section Algebra
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}
/-- 改写后证明属于smDep。 -/
theorem depMemSubmDep_3 (c : K) : (C c : psIdl K (arithAux_2 r m)) ∈ smDep p (arithAux_2 r m) K 1 0 := by
  classical
  refine depIffSupp.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · rw [← h]
    exact (map_zero (Finsupp.weight fun v : inrE (arithAux_2 r m) =>
        (1 : IhCases r → ℝ) v.1.1 * natBd p v)).le
  · exact absurd rfl ha
/-- 改写后证明aevalAevalEq恒等式。 -/
theorem wittVectorEq_67 {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    aevalAevalEq p K r m (mvPolyWittVector_4 p K r K' g₀ θ s₀ n₀ M) 1 =
      WittVector.map C n₀ * wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) -
        (∏ j, aevalId p (arithAux_2 r m) K (IhCases.zRange j) ^ ex r j) * aevalId p
            (arithAux_2 r m) K IhCases.sumSm2 := by
  rw [prodEqWittVector]
  simp [aevalAevalEq, mvPolyWittVector_4, mvPolyAux_33, eval₂_prod]
omit [Fact p.Prime] in
/-- 改写后证明幂恒等式。 -/
theorem grpOverEq_21 (G : ℕ) :
    grpOver p (arithAux_2 r m) K (mvPolyAux_93 K r) ^ G = ∏ j,
            grpOver_2 p K r m (IhCases.zRange j) ^ ((ex r j - 1) * G) := by
  rw [mvPolyAux_93, map_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [map_pow, ← pow_mul]
  rfl
/-- 化简后证明grpOver恒等式。 -/
theorem grpOverEq_19 [CharP K p] {q : ℕ} (K' : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (s₀ n₀ M : WittVector p K) :
    grpOver p (arithAux_2 r m) K (map (residualPow p K m) (mvPolyWittVector_4 p K r K' g₀ θ s₀ n₀ M 4)) =
      grpOver_2 p K r m IhCases.inlInr_9 * grpOver_2 p K r m IhCases.polynomialMvPoly_4 +
        grpOver_2 p K r m IhCases.inlInr_12 * grpOver_2 p K r m IhCases.valuationEqSubring - C (residualPow p K m M) := by
  simp [mvPolyWittVector_4, mvPolyAux_33, grpOver_2, MvPolynomial.algebraMap_eq]
/-- 改写后证明属于smDep。 -/
theorem grpOverMemSubmDep_13 {h : MvPolynomial (Fin 2) K} {n : ℕ} (hh : h.IsHomogeneous n) :
    grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] h) ∈ smDep p
            (arithAux_2 r m) K 1 n := by
  rw [h.as_sum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hw : d 0 + d 1 = n := by
    have := hh (mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [aeval_monomial, map_mul, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two,
    AlgHom.commutes, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow]
  refine depBound (mulDep (powDep (powOneMemSingletonMem 1 IhCases.polynomialMvPoly_4) (d 0))
    (powDep (powOneMemSingletonMem 1 IhCases.valuationEqSubring) (d 1))) ?_
  rw [← hw]
  simp
/-- 用归纳法证明属于smDep。 -/
theorem rMemSubmDep_2 {n : ℕ} (y : Fin n → IhCases r) (N : Fin n → ℕ) (S : Finset (Fin n))
    {γ : ℝ} :
    ∀ {Q R : psIdl K (arithAux_2 r m)}, Q ∈ smDep p (arithAux_2 r m) K 1 γ →
      Q = (∏ j ∈ S, grpOver_2 p K r m (y j) ^ N j) * R → R ∈ smDep p (arithAux_2 r m) K 1 γ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro Q R hQ h
    rw [Finset.prod_empty, one_mul] at h
    rwa [← h]
  | insert a S ha ih =>
    intro Q R hQ h
    rw [Finset.prod_insert ha, mul_assoc] at h
    have h' := primeCond_2 p K r m (y a) (N a) Q _ 1 γ h hQ
    refine ih (depBound h' ?_) rfl
    simp only [Pi.one_apply, mul_one]
    linarith [(Nat.cast_nonneg (N a) : (0 : ℝ) ≤ N a)]
end Algebra
/-- 由多项式不等式推出乘积的上界。 -/
theorem submLePow_10 {s l m e : ℕ} (he : 2 ≤ e) (hl : 5 * s + 2 ≤ l) :
    (((e - 1) * submAux_77 s l m : ℕ) : ℝ) ≤
      ((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((e : ℝ) - 1) * l - s * e) - (e + m + 1) := by
  obtain ⟨e, rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
  unfold submAux_77 submAux_26
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 2 * s + 1 ≤ l), show e + 2 - 1 =
      e + 1 by omega]
  push_cast
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  nlinarith [mul_nonneg (mul_nonneg hs he0) (sq_nonneg ((m : ℝ) + 1)),
      mul_nonneg he0 (sq_nonneg (m : ℝ)),
    mul_nonneg he0 hm, sq_nonneg (m : ℝ)]
/-- 由多项式不等式推出幂的上界。 -/
theorem powBd218 {q r s l m κ : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    2 * submMaxBeta q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * submMaxBeta_4 s l m ≤
        cardAux_10 q r s l m κ := by
  unfold cardAux_10
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  unfold cardAux
  have exp148 : 16 ≤ r ^ 4 := by
    have := Nat.pow_le_pow_left hr 4
    simpa using this
  have hr2Aux : r ^ 2 ≤ r ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hq4 : q * 16 ≤ q * r ^ 4 := Nat.mul_le_mul_left q exp148
  have hr4 : r ^ 4 ≤ q * r ^ 4 := Nat.le_mul_of_pos_left _ hq
  have hA : 32 ≤ 100 * q * r ^ 4 := by nlinarith
  have hB : 16 * (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) ≤ 100 * q * r ^ 4 := by nlinarith
  have hle : submMaxBeta_4 s l m + submMaxBeta q s l m ≤
      submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 1 q s l m κ (1 + 1) := by omega
  calc (2 * submMaxBeta q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * submMaxBeta_4 s l m) * 16
      = 32 * submMaxBeta q s l m + 16 * (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * submMaxBeta_4 s l m := by ring
    _ ≤ 100 * q * r ^ 4 * submMaxBeta q s l m + 100 * q * r ^ 4 * submMaxBeta_4 s l m :=
        Nat.add_le_add (Nat.mul_le_mul_right _ hA) (Nat.mul_le_mul_right _ hB)
    _ = 100 * q * r ^ 4 * (submMaxBeta_4 s l m + submMaxBeta q s l m) := by ring
    _ ≤ 100 * q * r ^ 4 * (submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 1 q s l m κ
        (1 + 1)) :=
        Nat.mul_le_mul_left _ hle
    _ = 100 * 1 * q * r ^ 4 * (submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 1 q s l m κ
        (1 + 1)) := by
        ring
/-- 用幂运算定义hcoeffHnorm。 -/
def hcoeffHnorm (q r m : ℕ) : ℝ := (m + 1) * q + q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1 + m * q
end PrimeCharPCond_37
open PrimeCharPCond_37 PrimeCharPCond_22 RootSubPowCharPow in
/-- 分情形证明PrimeCharPCond_37。 -/
theorem hRootZeroLeOne : PrimeCharPCond_37 := by
  intro hInv hW hRoot finrankLog_3 clsAux_10 overAux_24 q s l m κ r k hq hr hl hk p _ K _ _ g₀ θ s₀ n₀ M hg₀ hθ hs₀
      hn₀ hM P N₀
    hP hhom
  classical
  by_cases hP0 : P = 0
  · simp [hP0]
  have hω : ∀ l : IhCases r, (0 : ℝ) ≤ (1 : IhCases r → ℝ) l := fun _ => zero_le_one
  have hU : ∀ l : IhCases r, CoeffSubmDepCond p K r m 1 1 (aevalId p (arithAux_2 r m) K l) :=
      fun l => CoeffSubmDepCond.aevalId hW hω l
  have hPdeg : P ∈ smDep p _ K 1 ((totalDegreeNatDegree s l m : ℕ) : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * ((l : ℝ) + s))) = ((totalDegreeNatDegree s l m : ℕ) : ℝ) := by
      unfold totalDegreeNatDegree submAux_26
      push_cast
      ring
    rwa [he] at h
  have hframe : ∀ v (e : ℕ), 1 ≤ e → e ≤ r ^ 2 →
      P ∈ submAux_85 p K m (θ v) e (((8 * (m + 1) ^ 2 : ℕ) : ℝ) * (((e : ℝ) - 1) * l - s * e)) := by
    intro v e h1 h2
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h v e h1 h2
  have hN : N₀ ≤ p ^ m * totalDegreeNatDegree s l m := (powBoundAux_138 hhom).2 _ hP0 hPdeg
  have hKBoundEq := kBound hq hr hk
  have hValueEqZero_19 : (totalDegreeNatDegree s l m : ℝ) ≤ k := by exact_mod_cast hKBoundEq
  have hD1 : 1 ≤ totalDegreeNatDegree s l m := by
    unfold totalDegreeNatDegree submAux_26
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) (by positivity)) (by omega)
  have hk1Aux : 1 ≤ k := hD1.trans hKBoundEq
  have hq0Aux : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hD0 : (0 : ℝ) ≤ totalDegreeNatDegree s l m := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ ((r : ℝ) ^ 2 + 1) * r ^ 2 := by positivity
  have hValueNonneg_23 : 0 ≤ hcoeffHnorm q r m := by unfold hcoeffHnorm; positivity
  obtain ⟨c', hc'⟩ : ∃ c' : WittVector p K, c' * n₀ = 1 := ⟨↑hn₀.unit⁻¹, IsUnit.val_inv_mul hn₀⟩
  obtain ⟨PpCore, hPp⟩ : ∃ PpCore : WittVector p (psIdl K (arithAux_2 r m)),
      PpCore = ∏ j, aevalId p (arithAux_2 r m) K (IhCases.zRange j) ^ ex r j := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : WittVector p (psIdl K (arithAux_2 r m)),
      Y = WittVector.map C c' * PpCore * aevalId p (arithAux_2 r m) K IhCases.sumSm2 := ⟨_, rfl⟩
  have hsplit : wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      WittVector.map C c' * aevalAevalEq p K r m
          (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) 1 + Y := by
    have h1 : WittVector.map (C : K →+* psIdl K (arithAux_2 r m)) c' * WittVector.map C n₀ = 1 := by
      rw [← map_mul, hc', map_one]
    rw [wittVectorEq_67, hY, hPp]
    linear_combination (-wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) * h1
  have hlinAux : ∀ t : WittVector p K, CoeffSubmDepCond p K r m 1 1
      (aevalId p (arithAux_2 r m) K IhCases.valuationEqSubring - WittVector.map C t * aevalId p
          (arithAux_2 r m) K IhCases.polynomialMvPoly_4) := fun t => by
    have h := (hU IhCases.valuationEqSubring).midFldGt hW hω zero_le_one (by norm_num)
      ((CoeffSubmDepCond.const hW hω t).mul hW hω le_rfl zero_le_one (hU IhCases.polynomialMvPoly_4))
    exact h.mono (by norm_num)
  have hy : ∀ v, CoeffSubmDepCond p K r m 1 q (wittVector_14 p K r m g₀ θ v) := fun v => by
    have h := (CoeffSubmDepCond.const (r := r) (m := m) hW hω g₀).mul hW hω le_rfl
      (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      (CoeffSubmDepCond.inlMemInr hW hω zero_le_one (Finset.univ.erase v)
          (fun w => aevalId p (arithAux_2 r m) K IhCases.valuationEqSubring -
        WittVector.map C (θ w) * aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4) fun w _ => hlinAux (θ w))
    unfold wittVector_14
    refine h.mono ?_
    rw [zero_add, mul_one, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
        Fintype.card_fin]
    exact_mod_cast Nat.sub_le q 1
  have hfW : CoeffSubmDepCond p K r m 1 q (wittVector_16 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0))) := by
    rw [prodEqWittVector]
    refine ((CoeffSubmDepCond.const hW hω g₀).mul hW hω le_rfl (mul_nonneg (Nat.cast_nonneg _) zero_le_one)
      (CoeffSubmDepCond.inlMemInr hW hω zero_le_one Finset.univ (fun u => aevalId p (arithAux_2 r m) K IhCases.valuationEqSubring -
        WittVector.map C (θ u) * aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4) fun u _ =>
            hlinAux (θ u))).mono (le_of_eq ?_)
    simp
  have hPowEqBy_118 : CoeffSubmDepCond p K r m 1 (((r : ℝ) ^ 2 + 1) * r ^ 2) PpCore := by
    rw [hPp]
    have h := CoeffSubmDepCond.inlMemInr (p := p) (K := K) (r := r) (m := m) hW hω
        (by positivity : (0 : ℝ) ≤ (r : ℝ) ^ 2)
      Finset.univ (fun j => aevalId p (arithAux_2 r m) K (IhCases.zRange j) ^ ex r j) fun j _ =>
        ((hU _).pow hW hω zero_le_one (ex r j)).mono (by
          rw [mul_one]
          exact_mod_cast (mulMemBall (by omega) j).2)
    refine h.mono (le_of_eq ?_)
    simp
  have hLocGt : CoeffSubmDepCond p K r m 1 (((r : ℝ) ^ 2 + 1) * r ^ 2 + 1) Y := by
    rw [hY]
    refine (((CoeffSubmDepCond.const hW hω c').mul hW hω le_rfl hS0 hPowEqBy_118).mul hW hω
        (by positivity) zero_le_one
      (hU IhCases.sumSm2)).mono (le_of_eq ?_)
    ring
  have hrel : CoeffSubmDepCond p K r m 1 (q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1)
      (aevalAevalEq p K r m (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) 1) := by
    rw [wittVectorEq_67, ← hPp]
    refine (((CoeffSubmDepCond.const hW hω n₀).mul hW hω le_rfl hq0Aux hfW).midFldGt hW hω (by positivity)
        (by positivity)
      (hPowEqBy_118.mul hW hω hS0 zero_le_one (hU IhCases.sumSm2))).mono ?_
    exact max_le (by linarith) (by linarith)
  choose w hw1 hw2Core hPowEq_11 using fun v => wMembership_11 (r := r) (m := m) hInv
      (wittVector_14 p K r m g₀ θ v)
  have hWittVectorEq_5 : ∀ v j, wittVector_14 p K r m g₀ θ v ∈ subringWittVector p K r m
      (PrimeCond_4.bottomCore r m (IhCases.zRange j)) :=
    fun v j => Subring.mul_mem _ (wittVectorMembership_3 _ g₀)
        (Subring.prod_mem _ fun u _ => Subring.sub_mem _
      (aevalEqMembership_11 (by intro h; cases h))
          (Subring.mul_mem _ (wittVectorMembership_3 _ _) (aevalEqMembership_11 (by intro h; cases h))))
  have oneLeExpExp : ∀ v, ∃ R, R ∈ smDep p (arithAux_2 r m) K 1
      ((((m : ℝ) + 1) * q + hcoeffHnorm q r m) * totalDegreeNatDegree s l m) ∧
      (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) * ev K _
          (aevalEq_29 p K r m) P -
          grpOver p (arithAux_2 r m) K (mvPolyAux_93 K r) ^ submAux_77 s l m * R ∈
        submAux_76 p K r m k (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) *
          smDep p (arithAux_2 r m) K 1 ((hcoeffHnorm q r m + m * q + (m + 1) * q) * totalDegreeNatDegree s l m) := by
    intro v
    have hLamNonneg_2 : (0 : ℝ) ≤ ((m : ℝ) + 1) * q := by positivity
    have hc : (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        smDep p (arithAux_2 r m) K 1 (((m : ℝ) + 1) * q / p ^ m) := by
      have := powDep (hy v).hahnEqPS (m + 1)
      rw [mul_div_assoc]
      push_cast at this
      exact this
    have hL := ((CoeffSubmDepCond.lamVec hW hω hLamNonneg_2 hc).mul hW hω hLamNonneg_2 zero_le_one (hU IhCases.polynomialMvPoly_4)).mono
      (show ((m : ℝ) + 1) * q + 1 ≤ hcoeffHnorm q r m by unfold hcoeffHnorm; nlinarith)
    have hwc : CoeffSubmDepCond p K r m 1 (m * q) (w v) := hw2Core v q hq0Aux (hy v)
    have hMulEqAevalEq := hLocGt.mul hW hω (by positivity) (by positivity) hwc
    have hX2 := (((CoeffSubmDepCond.const hW hω (θ v)).mul hW hω le_rfl hValueNonneg_23 hL).add hW hω (by linarith)
        (by positivity)
      hMulEqAevalEq).mono (max_le (by linarith) (by unfold hcoeffHnorm; nlinarith))
    have hE2Core := (((CoeffSubmDepCond.const hW hω c').mul hW hω le_rfl (by positivity) hrel).mul hW hω
        (by positivity)
      (by positivity) hwc).mono (show 0 + (q + ((r : ℝ) ^ 2 + 1) * r ^ 2 + 1) + m * q ≤
          hcoeffHnorm q r m by
        unfold hcoeffHnorm; nlinarith)
    have h1 := hRoot p K r m k q g₀ θ v (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) 1 c' Y
        (w v) P N₀
      (totalDegreeNatDegree s l m) (hcoeffHnorm q r m) (m * q) (hw1 v) hsplit hhom hN hValueEqZero_19 hValueNonneg_23
          (by positivity) hL hX2 hwc
    have hcF : ∀ j, (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1) ∈
        supported K {x : inrE (arithAux_2 r m) | x ≠ PrimeCond_4.bottomCore r m (IhCases.zRange j)} := fun j =>
      Subalgebra.pow_mem _ (coeffIff_15.1 (hWittVectorEq_5 v j) 0) _
    have hLF : ∀ j, WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
        aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4 ∈ subringWittVector p K r m
                (PrimeCond_4.bottomCore r m (IhCases.zRange j)) := fun j =>
      Subring.mul_mem _ (wittVectorMembership_4 (hcF j)) (aevalEqMembership_11 (by intro h; cases h))
    generalize WittVector.teichmuller p ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) *
      aevalId p (arithAux_2 r m) K IhCases.polynomialMvPoly_4 = L at h1 hL hX2 hLF
    generalize WittVector.map C c' * aevalAevalEq p K r m
        (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) 1 *
      w v = E at h1 hE2Core
    have hlowAux := depSubm p K (arithAux_2 r m) m 1 P
        ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E]
      (hcoeffHnorm q r m) (totalDegreeNatDegree s l m) hValueNonneg_23 hω (fun i j hj => by
        fin_cases i
        · exact ⟨hL j hj, by simp⟩
        · exact ⟨hX2 j hj, hE2Core j hj⟩) hPdeg
    have hdivAux : ∀ j, ∃ R, supportFilter p K m P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E] =
        grpOver_2 p K r m (IhCases.zRange j) ^ ((ex r j - 1) * submAux_77 s l m) * R := by
      intro j
      by_cases he : ex r j ≤ 1
      · exact ⟨_, by rw [Nat.sub_eq_zero_of_le he, zero_mul, pow_zero, one_mul]⟩
      replace he : 2 ≤ ex r j := by omega
      have hMulEqAevalEq_2 : Y * w v = aevalId p (arithAux_2 r m) K (IhCases.zRange j) ^ ex r j *
          (WittVector.map C c' * (∏ j' ∈ Finset.univ.erase j,
              aevalId p (arithAux_2 r m) K (IhCases.zRange j') ^ ex r j') *
            aevalId p (arithAux_2 r m) K IhCases.sumSm2 * w v) := by
        rw [hY, hPp, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        ring
      rw [hMulEqAevalEq_2]
      have independentAux_3 : WittVector.map C c' * (∏ j' ∈ Finset.univ.erase j,
          aevalId p (arithAux_2 r m) K (IhCases.zRange j') ^ ex r j') *
          aevalId p (arithAux_2 r m) K IhCases.sumSm2 * w v ∈ subringWittVector p K r m
                  (PrimeCond_4.bottomCore r m (IhCases.zRange j)) :=
        Subring.mul_mem _ (Subring.mul_mem _ (Subring.mul_mem _ (wittVectorMembership_3 _ c')
        (Subring.prod_mem _ fun j' hj' => Subring.pow_mem _ (aevalEqMembership_11 (by
          intro h
          exact Finset.ne_of_mem_erase hj' (Sum.inr_injective h))) _))
        (aevalEqMembership_11 (by intro h; cases h))) (hPowEq_11 v _ (hWittVectorEq_5 v j))
      exact finrankLog_3 p K r m (θ v) (ex r j) _ P (IhCases.zRange j) _ _ _ _
        (hframe v (ex r j) (mulMemBall (by omega) j).1 (mulMemBall (by omega) j).2) (submLePow_10 he hl)
        fun i _ => ⟨uNotMemCoeff (hLF j) i, uNotMemCoeff independentAux_3 i⟩
    generalize supportFilter p K m P ![L, WittVector.map C (θ v) * L + Y * w v] ![0, E] = Q at h1 hlowAux hdivAux
    obtain ⟨R', hR'⟩ := clsAux_10 p K r m (r ^ 2 + 1) (fun j => IhCases.zRange j)
        (fun j => (ex r j - 1) * submAux_77 s l m)
      Q (fun a b h => Sum.inr_injective h) hdivAux
    have hUnivEq_3 := rMemSubmDep_2 _ _ Finset.univ hlowAux hR'
    refine ⟨((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * R',
      depBound (mulDep (powDep hc _) hUnivEq_3) ?_, ?_⟩
    · have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
      have hE : ((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * totalDegreeNatDegree s l m := by
        exact_mod_cast Nat.sub_le _ _
      have h2 : ((p ^ m * totalDegreeNatDegree s l m - N₀ : ℕ) : ℝ) * (((m : ℝ) + 1) * q / p ^ m) ≤
          ((m : ℝ) + 1) * q * totalDegreeNatDegree s l m :=
        calc _ ≤ ((p : ℝ) ^ m * totalDegreeNatDegree s l m) * (((m : ℝ) + 1) * q / p ^ m) :=
              mul_le_mul_of_nonneg_right hE (by positivity)
          _ = ((m : ℝ) + 1) * q * totalDegreeNatDegree s l m := by field_simp
      nlinarith
    · rw [show grpOver p (arithAux_2 r m) K (mvPolyAux_93 K r) ^ submAux_77 s l m *
          (((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * R') =
          ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (m + 1)) ^ (p ^ m * totalDegreeNatDegree s l m - N₀) * Q by
        rw [hR', grpOverEq_21]
        ring]
      exact h1
  choose R hDegreeLeMul hNsmulMemEq using oneLeExpExp
  have hg' : residualPow p K m g₀ ≠ 0 := (hg₀.map (residualPow p K m)).ne_zero
  have hIcoMem : Function.Injective fun v => residualPow p K m (θ v) :=
      fun a b h => hθ (iterateFrobenius_inj K p m h)
  have hLinearIndependent : 2 * (submMaxBeta q s l m : ℝ) + 2 * (hcoeffHnorm q r m + (m + 1) * q) * totalDegreeNatDegree s l m ≤
      cardAux_10 q r s l m κ := by
    have h : ((2 * submMaxBeta q s l m + (8 * q + 2 * r ^ 4 + 2 * r ^ 2 + 2) * submMaxBeta_4 s l m : ℕ) : ℝ) ≤
        cardAux_10 q r s l m κ := by exact_mod_cast powBd218 (s := s) (l := l) (m := m) (κ := κ) hq hr
    have hC : (submMaxBeta_4 s l m : ℝ) = (m + 1) * totalDegreeNatDegree s l m := by
      unfold submMaxBeta_4
      push_cast
      ring
    push_cast at h
    rw [hC] at h
    unfold hcoeffHnorm
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith [mul_nonneg (mul_nonneg hq0Aux (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)) hD0,
      mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * (r : ℝ) ^ 4 + 2 * r ^ 2 + 2) hm0) hD0]
  have realAux_47 : 1 ≤ hcoeffHnorm q r m := by
    unfold hcoeffHnorm
    nlinarith [mul_nonneg hm0 hq0Aux]
  have hK0 : (0 : ℝ) ≤ submMaxBeta q s l m := Nat.cast_nonneg _
  set Z := (Submodule.span K {grpOver p (arithAux_2 r m) K (mvPolyAux_93 K r) ^ submAux_77 s l m} ⊔
    submAux_76 p K r m k (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M)) *
      smDep p (arithAux_2 r m) K 1 (cardAux_10 q r s l m κ : ℝ) with hZImpl
  have hIZ : ∀ {x : psIdl K (arithAux_2 r m)} {γ : ℝ}, γ ≤ cardAux_10 q r s l m κ →
      x ∈ submAux_76 p K r m k (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) * smDep p
          (arithAux_2 r m) K 1 γ →
        x ∈ Z := fun hγ hx =>
    SetLike.le_def.1 (mul_le_mul' le_sup_right fun y hy => depBound hy hγ) hx
  have hXMemSubmDep_2 : ∀ {x : psIdl K (arithAux_2 r m)} {γ : ℝ}, γ ≤ cardAux_10 q r s l m κ →
      x ∈ smDep p (arithAux_2 r m) K 1 γ →
      grpOver p (arithAux_2 r m) K (mvPolyAux_93 K r) ^ submAux_77 s l m * x ∈ Z := fun hγ hx =>
    Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (depBound hx hγ)
  have hSphereMembership_4 : ev K _ (aevalEq_29 p K r m) P ∈ smDep p (arithAux_2 r m) K 1 (totalDegreeNatDegree s l m) := by
    have h := depAsSum p K (arithAux_2 r m) m 1 2 (aevalEq_29 p K r m) 1
        (totalDegreeNatDegree s l m) P zero_le_one hω
      (fun i j hj => by
        fin_cases i
        · simpa [aevalEq_29] using hU IhCases.polynomialMvPoly_4 j hj
        · simpa [aevalEq_29] using hU IhCases.valuationEqSubring j hj) hPdeg
    rwa [one_mul] at h
  have hmono : ∀ i ≤ submMaxBeta q s l m, (grpOver_2 p K r m IhCases.inlInr_9 ^ i *
      grpOver_2 p K r m IhCases.inlInr_12 ^ (submMaxBeta q s l m - i)) *
        (grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ i * grpOver_2 p K r m IhCases.valuationEqSubring ^ (submMaxBeta q s l m - i)) *
          ev K _ (aevalEq_29 p K r m) P ∈ Z := by
    intro i hi
    obtain ⟨hh, permAux_12, hsum⟩ := overAux_24 K q (submMaxBeta_4 s l m) (submMaxBeta q s l m) (residualPow p K m g₀)
      (fun v => residualPow p K m (θ v)) hq hg' hIcoMem (mulBoundAux_58 hl)
          (X 0 ^ i * X 1 ^ (submMaxBeta q s l m - i)) (by
        have := (isHomogeneous_X_pow (R := K) (0 : Fin 2) i).mul
            (isHomogeneous_X_pow (1 : Fin 2) (submMaxBeta q s l m - i))
        rwa [Nat.add_sub_cancel' hi] at this)
    have hEq34 : grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ i * grpOver_2 p K r m IhCases.valuationEqSubring ^ (submMaxBeta q s l m - i) =
        ∑ v, grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
          (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) := by
      have h := congrArg (fun f => grpOver p (arithAux_2 r m) K
          (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] f)) hsum
      simp only [map_pow, map_sum, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
          grpOverEqWittVector] at h
      rw [grpOver_2, grpOver_2, h]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← pow_mul, submMaxBeta_4]
    have hμ : grpOver_2 p K r m IhCases.inlInr_9 ^ i * grpOver_2 p K r m
        IhCases.inlInr_12 ^ (submMaxBeta q s l m - i) ∈
        smDep p (arithAux_2 r m) K 1 (submMaxBeta q s l m) := by
      refine depBound (mulDep (powDep (powOneMemSingletonMem 1 IhCases.inlInr_9) i)
        (powDep (powOneMemSingletonMem 1 IhCases.inlInr_12) _)) (le_of_eq ?_)
      simp [Nat.cast_sub hi]
    rw [hEq34, Finset.mul_sum, Finset.sum_mul]
    refine Z.sum_mem fun v _ => ?_
    have hhv := grpOverMemSubmDep_13 (p := p) (r := r) (m := m) (permAux_12 v)
    have hGrpOverMembership : grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) ∈
        smDep p (arithAux_2 r m) K 1 (submMaxBeta q s l m) :=
      depBound hhv (by exact_mod_cast Nat.sub_le _ _)
    rw [show (grpOver_2 p K r m IhCases.inlInr_9 ^ i * grpOver_2 p K r m
        IhCases.inlInr_12 ^ (submMaxBeta q s l m - i)) *
        (grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
          (wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m))) *
            ev K _ (aevalEq_29 p K r m) P =
        grpOver p (arithAux_2 r m) K (mvPolyAux_93 K r) ^ submAux_77 s l m *
          ((grpOver_2 p K r m IhCases.inlInr_9 ^ i * grpOver_2 p K r m
              IhCases.inlInr_12 ^ (submMaxBeta q s l m - i)) *
            grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) * R v) +
        (grpOver p (arithAux_2 r m) K (aeval ![X IhCases.polynomialMvPoly_4, X IhCases.valuationEqSubring] (hh v)) *
          (grpOver_2 p K r m IhCases.inlInr_9 ^ i * grpOver_2 p K r m
              IhCases.inlInr_12 ^ (submMaxBeta q s l m - i))) *
          ((wittVector_14 p K r m g₀ θ v).coeff 0 ^ (p ^ m * ((m + 1) * totalDegreeNatDegree s l m)) *
              ev K _ (aevalEq_29 p K r m) P -
            grpOver p (arithAux_2 r m) K (mvPolyAux_93 K r) ^ submAux_77 s l m * R v) by ring]
    refine Z.add_mem (hXMemSubmDep_2 ?_ (mulDep (mulDep hμ hGrpOverMembership) (hDegreeLeMul v)))
        (hIZ ?_ (mulMemAdd_5 (hNsmulMemEq v) (mulDep hGrpOverMembership hμ)))
    · nlinarith [mul_nonneg (add_nonneg hValueNonneg_23 (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * q)) hD0]
    · nlinarith [mul_nonneg (add_nonneg hValueNonneg_23 (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) * q)) hD0,
        mul_nonneg (by unfold hcoeffHnorm; nlinarith : (0 : ℝ) ≤
                         hcoeffHnorm q r m + q - m * q + (m + 1) * q) hD0]
  obtain ⟨FrameH, hLbCore⟩ : ∃ FrameH : psIdl K (arithAux_2 r m), FrameH =
      grpOver_2 p K r m IhCases.inlInr_9 * grpOver_2 p K r m IhCases.polynomialMvPoly_4 +
      grpOver_2 p K r m IhCases.inlInr_12 * grpOver_2 p K r m IhCases.valuationEqSubring := ⟨_, rfl⟩
  have hLK : FrameH ^ submMaxBeta q s l m * ev K _ (aevalEq_29 p K r m) P ∈ Z := by
    rw [hLbCore, add_pow, Finset.sum_mul]
    refine Z.sum_mem fun i hi => ?_
    have hi' : i ≤ submMaxBeta q s l m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [show (grpOver_2 p K r m IhCases.inlInr_9 * grpOver_2 p K r m IhCases.polynomialMvPoly_4) ^ i *
        (grpOver_2 p K r m IhCases.inlInr_12 * grpOver_2 p K r m IhCases.valuationEqSubring) ^ (submMaxBeta q s l m - i) *
          ((submMaxBeta q s l m).choose i : psIdl K (arithAux_2 r m)) * ev K _ (aevalEq_29 p K r m) P =
        (submMaxBeta q s l m).choose i • ((grpOver_2 p K r m IhCases.inlInr_9 ^ i *
          grpOver_2 p K r m IhCases.inlInr_12 ^ (submMaxBeta q s l m - i)) *
            (grpOver_2 p K r m IhCases.polynomialMvPoly_4 ^ i * grpOver_2 p K r m IhCases.valuationEqSubring ^ (submMaxBeta q s l m - i)) *
              ev K _ (aevalEq_29 p K r m) P) by rw [nsmul_eq_mul]; ring]
    exact nsmul_mem (hmono i hi') _
  have h4 : FrameH - C (residualPow p K m M) ∈ submAux_76 p K r m k
      (mvPolyWittVector_4 p K r (submMaxBeta_2 q m) g₀ θ s₀ n₀ M) := by
    rw [hLbCore, ← grpOverEq_19]
    exact haveICharP p K r m k _ 4 hk1Aux
  have hSubmDepEqBy_7 : FrameH ∈ smDep p (arithAux_2 r m) K 1 2 := by
    rw [hLbCore]
    refine add_mem (depBound (mulDep (powOneMemSingletonMem 1 _) (powOneMemSingletonMem 1 _)) ?_)
      (depBound (mulDep (powOneMemSingletonMem 1 _) (powOneMemSingletonMem 1 _)) ?_) <;> norm_num
  have hgeom : (∑ i ∈ Finset.range (submMaxBeta q s l m),
      FrameH ^ i * C (residualPow p K m M) ^ (submMaxBeta q s l m - 1 - i)) ∈
      smDep p (arithAux_2 r m) K 1 (2 * submMaxBeta q s l m) := by
    refine Submodule.sum_mem _ fun i hi =>
        depBound (mulDep (powDep hSubmDepEqBy_7 i) (powDep (depMemSubmDep_3 _) _)) ?_
    have : (i : ℝ) ≤ submMaxBeta q s l m := by exact_mod_cast (Finset.mem_range.1 hi).le
    rw [mul_zero, add_zero]
    linarith
  have hCt : C (residualPow p K m M) ^ submMaxBeta q s l m * ev K _ (aevalEq_29 p K r m) P ∈ Z := by
    rw [show C (residualPow p K m M) ^ submMaxBeta q s l m * ev K _ (aevalEq_29 p K r m) P =
        FrameH ^ submMaxBeta q s l m * ev K _ (aevalEq_29 p K r m) P - (FrameH - C (residualPow p K m M)) *
          ((∑ i ∈ Finset.range (submMaxBeta q s l m),
              FrameH ^ i * C (residualPow p K m M) ^ (submMaxBeta q s l m - 1 - i)) *
            ev K _ (aevalEq_29 p K r m) P) by
      linear_combination (ev K _ (aevalEq_29 p K r m) P) *
          (geom_sum₂_mul FrameH (C (residualPow p K m M)) (submMaxBeta q s l m))]
    refine Z.sub_mem hLK (hIZ ?_ (Submodule.mul_mem_mul h4 (mulDep hgeom hSphereMembership_4)))
    nlinarith [mul_le_mul_of_nonneg_right
        (show (1 : ℝ) ≤ 2 * (hcoeffHnorm q r m + (m + 1) * q) by nlinarith) hD0]
  have htMCore : residualPow p K m M ^ submMaxBeta q s l m ≠ 0 := pow_ne_zero _ (hM.map (residualPow p K m)).ne_zero
  rw [show ev K _ (aevalEq_29 p K r m) P = (residualPow p K m M ^ submMaxBeta q s l m)⁻¹ •
      (C (residualPow p K m M) ^ submMaxBeta q s l m * ev K _ (aevalEq_29 p K r m) P) by
    rw [← C_pow, C_mul', inv_smul_smul₀ htMCore]]
  exact Z.smul_mem _ hCt
end Arithmetic.AllDegreesForm.FpDual.AlgA
end
end

/- P.M44421 -/
/- 研究维特坐标多项式的求值及平移。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 finrankAux)
section chain
variable {ι κ φ : Type} {n s k : ℕ}
/-- 由定义得和式恒等式。 -/
theorem nullEq_2 (p : ℕ) [Fact p.Prime] (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n))
    (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n) (j : ℕ) :
    null p (ResGeo.PFC p) n k r τ γ U (j + 1) =
        null p (ResGeo.PFC p) n k r τ γ U j ⊔ submSubfield_8 p n k r τ γ U j :=
  rfl
/-- 分情形证明所需的i存在。 -/
theorem nullNeSubfield (p : ℕ) [Fact p.Prime] (r : Pt p κ (psIdl (ResGeo.PFC p) fun _ : ι => n))
    (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → psIdl (ResGeo.PFC p) fun _ : ι => n) (w : Pt p ι (ResGeo.PFC p)) :
    ∀ (j : ℕ) (F : psIdl (ResGeo.PFC p) fun _ : ι => n), F ∈ null p (ResGeo.PFC p) n k r τ γ U j →
      ev (ResGeo.PFC p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ submSubfield_8 p n k r τ γ U i, ev (ResGeo.PFC p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, hNeA => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (hNeA (by rw [h0, map_zero])).elim
  | j + 1, F, hF, hNeA => by
    rw [nullEq_2] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases hb0Aux : ev (ResGeo.PFC p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (ResGeo.PFC p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact hNeA (by rw [map_add, h, hb0Aux, add_zero])
      obtain ⟨i, hi, G, hG, hG0Aux⟩ := nullNeSubfield p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, hG0Aux⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, hb0Aux⟩
end chain
section constants
/-- 由mvPolyBound推出mvPolyBound非负。 -/
private theorem valueNonneg_52 (k s j : ℕ) : 0 ≤ mvPolyBound k s j := by
  unfold mvPolyBound mvPolyGt eCCore
  split_ifs
  · exact le_rfl
  · positivity
/-- 由eCCore推出eCCore非负。 -/
theorem valueNonneg_99 (k : ℕ) : 0 ≤ eCCore k := by
  unfold eCCore; positivity
/-- 由线性关系推出intermediateFieldIoc的上界。 -/
theorem intermediateFieldBound_3 {k s : ℕ} (hθ : 0 < intermediateFieldAux_2 k s) (j : ℕ) : intermediateFieldAux_2 k s ≤ intermediateFieldIoc k s j := by
  unfold intermediateFieldIoc
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)
/-- 由mul_nonneg推出大小关系。 -/
theorem intermediateFieldBound_2 (k s j : ℕ) : intermediateFieldAux_2 k s ≤ intermediateFieldIoc_2 k s j := by
  unfold intermediateFieldIoc_2
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => valueNonneg_52 k s i))
  unfold mvPolyGt; positivity
/-- 由线性关系推出arithConstantTuple的上界。 -/
theorem unfoldDivLeDivOfNonnegRightLe {k s i j : ℕ} (hij : i ≤ j) : arithConstantTuple k s i ≤ arithConstantTuple k s j := by
  unfold arithConstantTuple
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (valueNonneg_52 k s 1) (valueNonneg_99 k))
  refine pow_le_pow_right₀ ?_ (by omega)
  have : 0 ≤ (k : ℝ) ^ 2 / (3 * eCCore k) :=
      div_nonneg (sq_nonneg _) (by have := valueNonneg_99 k; positivity)
  linarith
end constants
section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
/-- 用外延性验证差恒等式。 -/
theorem univMemFilter (hs : 0 < s) : subgroupAux_10 (ι := ι) (φ := φ) κ (⟨s - 1, by omega⟩ : Fin s) =
    Finset.univ := by
  ext l
  simp only [subgroupAux_10, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases l with m | c | castGt | matrixMvPoly | u
  · trivial
  · trivial
  · trivial
  · exact Fin.le_iff_val_le_val.2 (by have := matrixMvPoly.1.isLt; simp only; omega)
  · trivial
/-- 由多项式不等式推出基数的上界。 -/
theorem cardLePow_7 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : n ≤ k) (hs : s ≤ k) : Fintype.card (inrE (subgroupAux_11 ι κ φ n s)) ≤
        (4 * k ^ 2 + 2 * k + 1) * k := by
  have e : inrE (subgroupAux_11 ι κ φ n s) ≃ Σ l, Fin (subgroupAux_11 ι κ φ n s l) :=
    { toFun := fun v => ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => Fintype.card_fin _)) ?_
  simp only [Fintype.sum_sum_type, subgroupAux_11, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, Fintype.card_unit, mul_one, Fintype.card_sum]
  have h1 := Nat.mul_le_mul hι hn
  have h2 := Nat.mul_le_mul hκ hn
  have h3 := Nat.mul_le_mul hs hφ
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul hs hι) hn
  have h5 : k * k ≤ k * k * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ h
  nlinarith
/-- 改写后证明维数为正。 -/
theorem finrankPos_2 {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (dep : ι → ℕ) {N : ℝ}
    (hN : 0 < N) : 0 < Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N) := by
  rw [Subspace.dual_finrank_eq]
  have h1 : (1 : psIdl (ResGeo.PFC p) dep) ∈ smDep5 p dep (ResGeo.PFC p) N := by
    rw [depIffSupp4]
    intro a ha
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simpa [idlEqP] using hN
  exact Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨1, h1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩
/-- 由线性关系推出属于smDep。 -/
theorem rMemSubmDep {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type}
    [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : psIdl K dep}
    (hR : R ∈ smDep6 p dep K 1 (θ * N)) :
    R ∈ smDep p dep K (valLtOne2 T) (μ * N) ∧ R ∈ smDep p dep K 1 (μ * N) := by
  have hMulEqMulLeMulOfNonnegRight_4 : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [depIffSupp]
    intro a ha
    have h1 : idlEqP p (valLtOne2 T) a ≤ idlEqP p 1 a :=
      suppLeSumLe (fun l => by unfold valLtOne2; split_ifs <;> simp) a
    linarith [(depIffSupp4.1 hR) a ha]
  · rw [depIffSupp]
    intro a ha
    linarith [(depIffSupp4.1 hR) a ha]
end count
end Arithmetic.ConstTuple
end
end
