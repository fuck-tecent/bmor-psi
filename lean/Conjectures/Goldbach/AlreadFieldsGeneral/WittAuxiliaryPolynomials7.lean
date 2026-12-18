import Conjectures.Goldbach.AlreadFieldsGeneral.CharPElimination
import Conjectures.Goldbach.AlreadFieldsGeneral.HasseDerivatives2
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldGaussianGeometry2
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials4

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

/- P.M56936 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
section
noncomputable section
namespace Arithmetic.E.BoundCond
/-- 要求E1Core等条件同时成立。 -/
def LieSubringCond_2 : Prop :=
  E1Core ∧ EuPl ∧ SubDegCond ∧ uniformPointsIffValRing ∧ lieAux ∧ PrimesLogCond ∧ AlgebraicNumbersIsCMCond ∧ R1A ∧ R2Core ∧ NumberFieldMvPolyCond_2 ∧ cardOnePt ∧ GsDist ∧ subringAux_45
end Arithmetic.E.BoundCond
end
end
end

/- P.M51740 -/
/- 估计本原元与范数形式所需的参数。 -/
section
namespace Arithmetic.E
open modularCard AbcStatement
namespace LamStmt
variable {h y c c' a b : ℕ}
/-- 由two_pos推出BelowA。 -/
theorem BelowA.exp (ha : BelowA h y c a) : BelowA (h + 1) y c (2 ^ a) :=
  Nat.pow_le_pow_right two_pos ha
variable (hy : 20 ≤ y) {k : ℕ} (hk : BelowA h y 0 k)
include hy hk
omit hy hk
end LamStmt
open LamStmt
end Arithmetic.E
end

/- P.M35886 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.MvPowerSeriesCond
open Fintype (card)
section Degrees
variable {σ τ K : Type} [Field K]
/-- 改写后证明系数的上界。 -/
private lemma coeffLeAdd {P Q : MvPolynomial τ (MvPolynomial σ K)} {a b : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (hQ : ∀ c, (Q.coeff c).totalDegree ≤ b) (c : τ →₀ ℕ) :
    ((P * Q).coeff c).totalDegree ≤ a + b := by
  classical
  rw [coeff_mul]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (totalDegree_mul _ _).trans (Nat.add_le_add (hP _) (hQ _))
/-- 用归纳法证明系数的上界。 -/
private lemma coeffLeMul {P : MvPolynomial τ (MvPolynomial σ K)} {a : ℕ}
    (hP : ∀ c, (P.coeff c).totalDegree ≤ a) (k : ℕ) (c : τ →₀ ℕ) :
    ((P ^ k).coeff c).totalDegree ≤ k * a := by
  classical
  induction k generalizing c with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact coeffLeAdd ih hP c
/-- 用归纳法证明乘积的上界。 -/
private lemma coeffLeSum {ι : Type} (t : Finset ι)
    (P : ι → MvPolynomial τ (MvPolynomial σ K)) (a : ι → ℕ)
    (hP : ∀ i ∈ t, ∀ c, ((P i).coeff c).totalDegree ≤ a i) (c : τ →₀ ℕ) :
    ((∏ i ∈ t, P i).coeff c).totalDegree ≤ ∑ i ∈ t, a i := by
  classical
  induction t using Finset.induction_on generalizing c with
  | empty =>
    rw [Finset.prod_empty, coeff_one]
    split_ifs <;> simp
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact coeffLeAdd (hP j (Finset.mem_insert_self j t))
      (ih fun i hi => hP i (Finset.mem_insert_of_mem hi)) c
end Degrees
/-- 改写后证明pderiv的上界。 -/
private lemma pderivEqZero {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Fin n) R) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [pderiv_monomial]
  have h1 : ((s - Finsupp.single i 1).sum fun _ => id) ≤ s.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.sum_le_sum fun k _ => by simp
  exact (totalDegree_monomial_le _ _).trans (h1.trans (le_totalDegree hs))
/-- 由totalDegree推出map的上界。 -/
private lemma totalDegreeBound_6 {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial ι R) : (map f P).totalDegree ≤ P.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f P)
/-- 改写后证明M.det.totalDegree的上界。 -/
private lemma detLeCard_2 {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (d : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  have hprodA : (∏ i, M (π i) i).totalDegree ≤ n * d :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => hM (π i) i).trans (by simp))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, totalDegree_neg]
/-- 用归纳法证明PolyH。 -/
private lemma succPowSucc_3 {ι R : Type} [CommRing R] {w : ι → ℕ} {N : ℕ} {P : MvPolynomial ι R}
    (h : PolyH w N P) (k : ℕ) : PolyH w (k * N) (P ^ k) := by
  induction k with
  | zero => simpa using PolyH.C (w := w) 0 (1 : R)
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact ih.mul h
section Spaces
variable (K : Type) [Field K]
/-- 逐点定义submMvPoly_7。 -/
private def submMvPoly_7 (n d : ℕ) : Submodule K (MvPolynomial (Fin n) K) :=
  Submodule.span K (Set.range fun k : Fin n → Fin (d + 1) =>
    monomial (Finsupp.equivFunOnFinite.symm fun i => (k i : ℕ)) (1 : K))
/-- 化简后证明维数的上界。 -/
private lemma finrankLeCard_2 (n d : ℕ) : Module.finrank K (submMvPoly_7 K n d) ≤ (d + 1) ^ n :=
  (finrank_range_le_card (R := K) _).trans (by simp)
/-- 由span_of_finite推出Module.Finite。 -/
private lemma finiteDimensionalSpanOfFinite (n d : ℕ) : Module.Finite K (submMvPoly_7 K n d) :=
  FiniteDimensional.span_of_finite K (Set.finite_range _)
/-- 用外延性验证属于submMvPoly_7。 -/
private lemma pMembership_2 {n d : ℕ} {P : MvPolynomial (Fin n) K}
    (h : ∀ c ∈ P.support, ∀ i, c i ≤ d) :
    P ∈ submMvPoly_7 K n d := by
  classical
  rw [P.as_sum]
  refine Submodule.sum_mem _ fun c hc => ?_
  have hmonAux : monomial c (P.coeff c) = P.coeff c • monomial c (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hmonAux]
  refine Submodule.smul_mem _ _
    (Submodule.subset_span ⟨fun i => ⟨c i, Nat.lt_succ_of_le (h c hc i)⟩, ?_⟩)
  ext i
  simp
/-- 改写后证明大小关系。 -/
private lemma dBound_2 {n d : ℕ} {P : MvPolynomial (Fin n) K} (h : P.totalDegree ≤ d) :
    ∀ c ∈ P.support, ∀ i, c i ≤ d := by
  intro c hc i
  refine le_trans ?_ ((le_totalDegree hc).trans h)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.single_le_sum (f := fun j => c j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
/-- 逐点定义mvPolyAux_296。 -/
private def mvPolyAux_296 {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ) :
    (T × (Fin n → Fin (d + 1)) → K) →ₗ[K] mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m :=
  Fintype.linearCombination K fun x =>
    monomial x.1.1 (monomial (Finsupp.equivFunOnFinite.symm fun i => (x.2 i : ℕ)) (1 : K))
variable {K}
/-- 化简后证明系数恒等式。 -/
private lemma addEqMonomial {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) (b : Fin n × Fin m →₀ ℕ) :
    (mvPolyAux_296 K T d u).coeff b = ∑ x : T × (Fin n → Fin (d + 1)), if x.1.1 = b then
      u x • monomial (Finsupp.equivFunOnFinite.symm fun i => (x.2 i : ℕ)) (1 : K) else 0 := by
  classical
  simp only [mvPolyAux_296, Fintype.linearCombination_apply, coeff_sum, coeff_smul, coeff_monomial]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> simp
/-- 改写后证明属于restrictSupport。 -/
private lemma mvPolyMemRestrictSupport {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) (b : Fin n × Fin m →₀ ℕ) :
    (mvPolyAux_296 K T d u).coeff b ∈ restrictSupport K {a | ∀ i, a i ≤ d} := by
  classical
  rw [addEqMonomial]
  refine Submodule.sum_mem _ fun x _ => ?_
  split_ifs
  · refine Submodule.smul_mem _ _ ((mem_restrictSupport_iff K).2 fun c hc => ?_)
    have hc' := Finset.mem_singleton.1 (support_monomial_subset hc)
    subst hc'
    intro i
    simpa using Nat.lt_succ_iff.1 (x.2 i).isLt
  · exact zero_mem _
/-- 用反证法证明属于给定集合。 -/
private lemma bMemT {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    (u : T × (Fin n → Fin (d + 1)) → K) {b : Fin n × Fin m →₀ ℕ}
    (hb : b ∈ (mvPolyAux_296 K T d u).support) : b ∈ T := by
  classical
  by_contra hT
  refine (mem_support_iff.1 hb) ?_
  rw [addEqMonomial]
  refine Finset.sum_eq_zero fun x _ => ?_
  split_ifs with h
  · exact absurd (h ▸ x.1.2) hT
  · rfl
/-- 逐点验证mvPolyAux_296非零。 -/
private lemma mvPolyNeZero_11 {n m : ℕ} (T : Finset (Fin n × Fin m →₀ ℕ)) (d : ℕ)
    {u : T × (Fin n → Fin (d + 1)) → K} (hu : u ≠ 0) : mvPolyAux_296 K T d u ≠ 0 := by
  classical
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hu
  intro h
  have h1 := congrArg (fun q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m =>
    (q.coeff x₀.1.1).coeff (Finsupp.equivFunOnFinite.symm fun i => (x₀.2 i : ℕ))) h
  simp only [addEqMonomial, hahnEqPS, coeff_sum] at h1
  rw [Finset.sum_eq_single x₀] at h1
  · simp only [↓reduceIte, coeff_smul, coeff_monomial, smul_eq_mul, mul_one] at h1
    exact hx₀ h1
  · intro x _ hx
    split_ifs with hb
    · rw [coeff_smul, coeff_monomial]
      split_ifs with hk
      · exfalso
        apply hx
        have h2 : ∀ i, (x.2 i : ℕ) = x₀.2 i := fun i => by
          simpa using congrArg (fun f : Fin n →₀ ℕ => f i) hk
        exact Prod.ext (Subtype.ext hb) (funext fun i => Fin.ext (h2 i))
      · simp
    · simp
  · simp
end Spaces
/-- 整理多项式得Finsupp.weight的上界。 -/
private lemma finsuppBound_5 {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (analyticAtMatrix p) b ≤ m * ∑ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
  simp only [finsuppEqInl, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun v _ => ?_
  have hsum : ∑ i : Fin n, m * (b v * mvPolynomialWittVector_3 p i v) = m * (b v * p ^ ((v.2 : ℕ) + 1)) := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    simp [mvPolynomialWittVector_3]
  rw [hsum, analyticAtMatrix]
  have hvAux : (v.2 : ℕ) + 1 ≤ m := v.2.isLt
  calc b v * (((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1))
        = ((v.2 : ℕ) + 1) * (b v * p ^ ((v.2 : ℕ) + 1)) := by ring
    _ ≤ m * (b v * p ^ ((v.2 : ℕ) + 1)) := Nat.mul_le_mul_right _ hvAux
/-- 改写后证明Finsupp.weight恒等式。 -/
private lemma finsuppEqSupport {p n m : ℕ} (b : Fin n × Fin m →₀ ℕ) :
    Finsupp.weight (analyticAtMatrix p) b = ∑ v ∈ b.support, b v * analyticAtMatrix p v := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  simp only [smul_eq_mul]
/-- 以乘积定义mvPolyAux_179。 -/
private def mvPolyAux_179 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (b : Fin n × Fin m →₀ ℕ) :
    mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m :=
  C ((∏ i, X i ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b)) *
    Δ ^ (2 * w - 2 * Finsupp.weight (analyticAtMatrix p) b)) * ∏ v ∈ b.support, η v ^ b v
/-- 改写后证明mvPolyAux_86恒等式。 -/
private lemma coeffEq_25 (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w : ℕ)
    (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (T : Finset (Fin n × Fin m →₀ ℕ))
    (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (hq : ∀ b ∈ q.support, b ∈ T) :
    mvPolyAux_86 p K D w Δ η q = ∑ b ∈ T, q.coeff b • mvPolyAux_179 p K D w Δ η b := by
  unfold mvPolyAux_86
  rw [Finset.sum_subset (fun b hb => hq b hb) (fun b _ hb => by rw [notMem_support_iff.1 hb]; simp)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [mvPolyAux_179, smul_eq_C_mul, map_mul, mul_assoc]
/-- 由多项式不等式推出乘积的上界。 -/
private lemma addStrictBound_4 {n g m D A P : ℕ} (hn : 0 < n) (hg : n ≤ g) (hm : 0 < m) (hD : 0 < D) :
    n * P + (n * (D * P) + 2 * (g * m * D * P) * (n * A) +
      4 * (n + 1) * (A + 1) * (g * m * D * P)) <
      7 * (g + 1) * (A + 1) * (g * m * D) * (P + 1) := by
  have hW1Core : n ≤ g * m * D := by
    calc n = n * 1 * 1 := by ring
      _ ≤ g * m * D := Nat.mul_le_mul (Nat.mul_le_mul hg hm) hD
  have hW2Core : n * D ≤ g * m * D := Nat.mul_le_mul_right _ (by nlinarith)
  have hB : n * A ≤ (g + 1) * (A + 1) := Nat.mul_le_mul (by omega) (by omega)
  have hB2 : 2 ≤ (g + 1) * (A + 1) := by nlinarith
  have e1 : n * P ≤ g * m * D * P := Nat.mul_le_mul_right _ hW1Core
  have e2 : n * (D * P) ≤ g * m * D * P := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hW2Core
  have e3A : 2 * (g * m * D * P) * (n * A) ≤ 2 * (g * m * D * P) * ((g + 1) * (A + 1)) :=
    Nat.mul_le_mul_left _ hB
  have e4 : 4 * (n + 1) * (A + 1) * (g * m * D * P) ≤ 4 * (g + 1) * (A + 1) * (g * m * D * P) := by
    gcongr
  have e5 : 2 * (g * m * D * P) ≤ (g + 1) * (A + 1) * (g * m * D * P) := Nat.mul_le_mul_right _ hB2
  have e6 : 0 < (g + 1) * (A + 1) * (g * m * D) :=
    Nat.mul_pos (by positivity) (Nat.mul_pos (Nat.mul_pos (by omega) hm) hD)
  nlinarith
/-- 由多项式不等式推出ArithCond_80。 -/
private lemma ltTwoPowSelfMulLeMulRight : ArithCond_80 := by
  intro g δ l y n hn hy
  have h2 : ∀ k : ℕ, k + 1 ≤ 2 ^ k := fun k => Nat.lt_two_pow_self
  have a3 : l + 10 * g + 10 ≤ 2 ^ l * 2 ^ (4 * g + 4) := by
    have b2A : 10 * g + 10 ≤ 2 ^ (4 * g + 4) := by
      calc 10 * g + 10 ≤ (4 * g + 1) * 2 ^ 4 := by omega
        _ ≤ 2 ^ (4 * g) * 2 ^ 4 := Nat.mul_le_mul_right _ (h2 _)
        _ = 2 ^ (4 * g + 4) := (pow_add _ _ _).symm
    calc l + 10 * g + 10 ≤ (l + 1) * (10 * g + 10) := by nlinarith
      _ ≤ 2 ^ l * 2 ^ (4 * g + 4) := Nat.mul_le_mul (h2 l) b2A
  have hF : 7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) ≤
      2 ^ (2 * l + δ + 6 * g + 8) := by
    have a1 : g + 1 ≤ 2 ^ g := h2 g
    have a2 : 2 ^ δ + 1 ≤ 2 ^ (δ + 1) := by
      rw [pow_succ]
      have := Nat.one_le_two_pow (n := δ)
      omega
    calc 7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10)) ≤
        2 ^ 3 * 2 ^ g * 2 ^ (δ + 1) * (2 ^ g * 2 ^ l * (2 ^ l * 2 ^ (4 * g + 4))) := by
          gcongr
          · norm_num
          · omega
      _ = 2 ^ (2 * l + δ + 6 * g + 8) := by ring
  have hn2 : n ≤ 2 ^ n := (Nat.le_succ n).trans (h2 n)
  have hexpAux : 6 + n + (2 * l + δ + 6 * g + 8) * n ≤ 2 ^ y := by
    have := Nat.mul_le_mul_left (2 * l + δ + 6 * g + 8) hn
    nlinarith
  calc 64 * n * (7 * (g + 1) * (2 ^ δ + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤
      2 ^ 6 * 2 ^ n * (2 ^ (2 * l + δ + 6 * g + 8)) ^ n := by
        gcongr
        norm_num
    _ = 2 ^ (6 + n + (2 * l + δ + 6 * g + 8) * n) := by rw [← pow_mul]; ring
    _ ≤ 2 ^ 2 ^ y := Nat.pow_le_pow_right (by norm_num) hexpAux
/-- 整理多项式得系数的上界。 -/
private lemma coeffLePow (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w d A B : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m)
    (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (hq : ∀ b, (q.coeff b).totalDegree ≤ d)
    (hΔ : Δ.totalDegree ≤ A) (hη : ∀ v c, ((η v).coeff c).totalDegree ≤ B * analyticAtMatrix p v)
    (hwt : ∀ b ∈ q.support, Finsupp.weight (analyticAtMatrix p) b ≤ w) (c : Fin n × Fin m →₀ ℕ) :
    ((mvPolyAux_86 p K D w Δ η q).coeff c).totalDegree ≤
      d + (n * (D * p ^ m) + 2 * w * A + B * w) := by
  classical
  rw [coeffEq_25 p K D w Δ η q.support q (fun b hb => hb), coeff_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun b hb => ?_)
  rw [coeff_smul, smul_eq_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add (hq b) ?_)
  rw [mvPolyAux_179, coeff_C_mul]
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
  · refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · refine (totalDegree_finsetProd _ _).trans ?_
      exact (Finset.sum_le_sum (g := fun _ => D * p ^ m) fun i _ =>
        (totalDegree_X_pow _ _).le.trans (Nat.sub_le _ _)).trans (by simp)
    · exact (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.sub_le _ _) hΔ)
  · refine (coeffLeSum _ _ (fun v => b v * (B * analyticAtMatrix p v))
      (fun v _ c' => coeffLeMul (hη v) _ c') c).trans ?_
    calc ∑ v ∈ b.support, b v * (B * analyticAtMatrix p v) = B * Finsupp.weight (analyticAtMatrix p) b := by
          rw [finsuppEqSupport, Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ => by ring
      _ ≤ B * w := Nat.mul_le_mul_left _ (hwt b hb)
/-- 改写后证明PolyH。 -/
private lemma unfoldMono (p : ℕ) (K : Type) [Field K] {n m : ℕ} (D w N : ℕ)
    (Δ : MvPolynomial (Fin n) K) (η : Fin n × Fin m → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m)
    (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m) (hη : ∀ v, PolyH (analyticAtMatrix p) (analyticAtMatrix p v) (η v))
    (hwt : ∀ b ∈ q.support, Finsupp.weight (analyticAtMatrix p) b ≤ N) :
    PolyH (analyticAtMatrix p) N (mvPolyAux_86 p K D w Δ η q) := by
  unfold mvPolyAux_86
  refine PolyH.mprA fun b hb => ?_
  refine ((PolyH.C 0 _).mul (PolyH.inlMemInr fun v _ => succPowSucc_3 (hη v) (b v))).mono ?_
  rw [zero_add, ← finsuppEqSupport]
  exact hwt b hb
/-- 用反证法证明所需的q存在。 -/
private lemma polynomialCondLtMvPoly (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (hCS : SubmCoeffCond p K)
    (hTsubC : ComputableAddSubgroupCond) (n l y g A : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin (2 ^ l) → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n (2 ^ l))
    (hη : ∀ v, PolyH (analyticAtMatrix p) (analyticAtMatrix p v) (η v) ∧
      ∀ b, ((η v).coeff b).totalDegree ≤ 4 * (n + 1) * (A + 1) * analyticAtMatrix p v)
    (hΔ : Δ.totalDegree ≤ n * A) (hn : 0 < n) (hg : n ≤ g) (hp : 2 * 2 ^ l ≤ p)
    (hAddLeFoldl : 64 * n * (7 * (g + 1) * (A + 1) * (g * 2 ^ l * (l + 10 * g + 10))) ^ n ≤ 2 ^ 2 ^ y) :
    ∃ q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n (2 ^ l), q ≠ 0 ∧
      (∀ b, q.coeff b ∈ submMvPoly_2 p K n (2 ^ l)) ∧
      (∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 10 * n + 10) * p ^ 2 ^ l) ∧
      PolyH (analyticAtMatrix p) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) q ∧
      (∀ (e' : Fin n → ℤ) i₀, PolyH (mvPolynomialWittVector_3 p i₀) ((l + 10 * n + 10 + ∑ i, (e' i).natAbs) * p ^ 2 ^ l)
        (aevalInlEq p _ (2 ^ l) e' i₀ q)) ∧
      ∀ b, (∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) →
        (mvPolyAux_86 p K (l + 10 * g + 10) (g * 2 ^ l * (l + 10 * g + 10) * p ^ 2 ^ l) Δ η
          q).coeff b = 0 := by
  classical
  obtain ⟨w₀, hw⟩ := hTsubC p n l y _ hn hp hAddLeFoldl
  set P := p ^ 2 ^ l with hP
  set D := l + 10 * g + 10 with hD
  set W := g * 2 ^ l * D with hW
  set c := l + 10 * n + 10 with hc
  set T := 7 * (g + 1) * (A + 1) * W * (P + 1) with hT
  have hP0 : 0 < P := pow_pos (Fact.out : p.Prime).pos _
  have hm0 : 0 < 2 ^ l := by positivity
  have hPolyGtAlgebraMap : 0 < W := Nat.mul_pos (Nat.mul_pos (by omega) hm0) (by omega)
  have hT0Aux : 0 < T := Nat.mul_pos (Nat.mul_pos (by positivity) hPolyGtAlgebraMap) (by omega)
  let G : Finset (Fin n × Fin (2 ^ l) →₀ ℕ) := (finsuppBd2 (p := p) n (2 ^ l) w₀).toFinset
  have hG : ∀ b, b ∈ G ↔ Finsupp.weight (analyticAtMatrix p) b ≤ w₀ := fun b => Set.Finite.mem_toFinset _
  have hNcardEqBy : ∀ (Q : (Fin n × Fin (2 ^ l) →₀ ℕ) → Prop) [DecidablePred Q],
      (∀ b, Q b → Finsupp.weight (analyticAtMatrix p) b ≤ w₀) → {b | Q b}.ncard = (G.filter Q).card := by
    intro Q _ hQ
    rw [← Set.ncard_coe_finset]
    congr 1
    ext b
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, hG]
    exact ⟨fun h => ⟨hQ b h, h⟩, fun h => h.2⟩
  let Typ := G.filter fun b => Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧ ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ c * P
  let box : Finset (Fin n → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-(w₀ : ℤ)) w₀
  let S2Core : (Fin n → ℤ) × Fin n → Finset (Fin n × Fin (2 ^ l) →₀ ℕ) := fun condInr => G.filter fun b =>
    Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧ (c + ∑ i, (condInr.1 i).natAbs) * P < Finsupp.weight (mvPolynomialWittVector_3 p condInr.2) b
  let countAux := (box ×ˢ (Finset.univ : Finset (Fin n))).sigma S2Core
  let matrixFromBlocks := G.filter fun b => Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
    ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * P < l * P
  have prodMulDistribHprod : ∀ (e : Fin n → ℤ) (i₀ : Fin n) (b : Fin n × Fin (2 ^ l) →₀ ℕ),
      Finsupp.weight (analyticAtMatrix p) b ≤ w₀ →
      (c + ∑ i, (e i).natAbs) * P < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b → e ∈ box := by
    intro e i₀ b hb hlt
    have h1 : Finsupp.weight (mvPolynomialWittVector_3 p i₀) b ≤ w₀ := (finsuppBound_3 (unfoldLeMulOfPosLeftLe i₀) b).trans hb
    have h2 : ∑ i, (e i).natAbs ≤ (c + ∑ i, (e i).natAbs) * P :=
      (Nat.le_mul_of_pos_right _ hP0).trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ?_
    have h3 : (e i).natAbs ≤ w₀ :=
      (Finset.single_le_sum (fun j _ => Nat.zero_le ((e j).natAbs)) (Finset.mem_univ i)).trans
        (by omega)
    rcases Int.natAbs_eq (e i) with h4 | h4 <;> constructor <;> omega
  have hfin2 : (∑ᶠ (e : Fin n → ℤ) (i₀ : Fin n),
      {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
        (c + ∑ i, (e i).natAbs) * P < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b}.ncard) = countAux.card := by
    rw [Finset.card_sigma]
    simp_rw [finsum_eq_sum_of_fintype]
    rw [finsum_eq_sum_of_support_subset _ (s := box) ?_, Finset.sum_product]
    · exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun i₀ _ => hNcardEqBy _ fun b h => h.1
    · intro e he
      obtain ⟨i₀, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Function.mem_support.1 he)
      obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero hi
      exact Finset.mem_coe.2 (prodMulDistribHprod e i₀ b hb.1 hb.2)
  have hFinsuppBound : {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
      ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ c * P}.ncard = Typ.card := hNcardEqBy _ fun b h => h.1
  have powEq_9 : {b : Fin n × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w₀ ∧
      ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * P < l * P}.ncard = matrixFromBlocks.card :=
    hNcardEqBy _ fun b h => h.1
  rw [hfin2, hFinsuppBound, powEq_9] at hw
  let matrixAux_958 := mvPolyAux_296 K Typ P
  have hQs : ∀ u b, b ∈ (matrixAux_958 u).support → b ∈ Typ :=
    fun u b hb => bMemT Typ P u hb
  have hQc : ∀ u b, (matrixAux_958 u).coeff b ∈ submMvPoly_2 p K n (2 ^ l) :=
    fun u b => mvPolyMemRestrictSupport Typ P u b
  have hDegreeEqWithBot : ∀ u b, ((matrixAux_958 u).coeff b).totalDegree ≤ n * P := by
    intro u b
    have hmem := (mem_restrictSupport_iff K).1 (hQc u b)
    unfold totalDegree
    refine Finset.sup_le fun a ha => ?_
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact (Finset.sum_le_sum (g := fun _ => P) fun i _ => hmem ha i).trans (by simp)
  have hFinsuppEqBy : ∀ b ∈ Typ, Finsupp.weight (analyticAtMatrix p) b ≤ W * P := by
    intro b hb
    have h := (Finset.mem_filter.1 hb).2.2
    calc Finsupp.weight (analyticAtMatrix p) b ≤ 2 ^ l * ∑ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b := finsuppBound_5 b
      _ ≤ 2 ^ l * ∑ _i : Fin n, c * P := Nat.mul_le_mul_left _ (Finset.sum_le_sum fun i _ => h i)
      _ = n * 2 ^ l * c * P := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          ring
      _ ≤ g * 2 ^ l * D * P := Nat.mul_le_mul_right _
          (Nat.mul_le_mul (Nat.mul_le_mul_right _ hg) (by simp only [hc, hD]; omega))
  have hSupportEq_4 : ∀ u, ∀ b ∈ (matrixAux_958 u).support, Finsupp.weight (analyticAtMatrix p) b ≤ w₀ :=
    fun u b hb => (hG b).1 (Finset.mem_filter.1 (hQs u b hb)).1
  let Z := mvPolyAux_179 p K D (W * P) Δ η
  let ProjVarsCond3 : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n (2 ^ l) →ₗ[K] mvPolyWittVector_2 (MvPolynomial (Fin n) K) n (2 ^ l) :=
    ∑ a ∈ Typ, ((lcoeff (MvPolynomial (Fin n) K) a).smulRight (Z a)).restrictScalars K
  have hgateAux : ∀ q, ProjVarsCond3 q = ∑ a ∈ Typ, q.coeff a • Z a := fun q => by
    simp [ProjVarsCond3]
  let ι := {x // x ∈ countAux} ⊕ {x // x ∈ matrixFromBlocks}
  let f : ι → (Typ × (Fin n → Fin (P + 1)) → K) →ₗ[K] MvPolynomial (Fin n) K := Sum.elim
    (fun x => ((lcoeff (MvPolynomial (Fin n) K) x.1.2).comp
      (aevalInlEq p (MvPolynomial (Fin n) K) (2 ^ l) x.1.1.1 x.1.1.2).toLinearMap).restrictScalars K ∘ₗ
        matrixAux_958)
    (fun x => (lcoeff (MvPolynomial (Fin n) K) x.1).restrictScalars K ∘ₗ ProjVarsCond3 ∘ₗ matrixAux_958)
  let submMvPoly_20 : ι → Submodule K (MvPolynomial (Fin n) K) :=
    Sum.elim (fun _ => submMvPoly_7 K n P) (fun _ => submMvPoly_7 K n (T - 1))
  have hf1 : ∀ x u, f (Sum.inl x) u = (aevalInlEq p _ (2 ^ l) x.1.1.1 x.1.1.2 (matrixAux_958 u)).coeff x.1.2 :=
    fun _ _ => rfl
  have hf2 : ∀ x u, f (Sum.inr x) u = (mvPolyAux_86 p K D (W * P) Δ η (matrixAux_958 u)).coeff x.1 := by
    intro x u
    change (ProjVarsCond3 (matrixAux_958 u)).coeff x.1 = _
    rw [hgateAux, coeffEq_25 p K D (W * P) Δ η Typ (matrixAux_958 u) (hQs u)]
  have hXMemBound : ∀ k u, f k u ∈ submMvPoly_20 k := by
    rintro (x | x) u
    · rw [hf1]
      refine pMembership_2 K fun c' hc' i => ?_
      have h := (hCS n (2 ^ l) (MvPolynomial (Fin n) K) x.1.1.1 x.1.1.2 (matrixAux_958 u)).2.1
        (submMvPoly_2 p K n (2 ^ l)) (hQc u) x.1.2
      exact (mem_restrictSupport_iff K).1 h hc' i
    · rw [hf2]
      refine pMembership_2 K (dBound_2 K ?_)
      have h := coeffLePow p K D (W * P) (n * P) (n * A)
        (4 * (n + 1) * (A + 1)) Δ η
        (matrixAux_958 u) (hDegreeEqWithBot u) hΔ (fun v c' => (hη v).2 c') (fun b hb => hFinsuppEqBy b (hQs u b hb)) x.1
      have h2 := addStrictBound_4 (A := A) (P := P) hn hg hm0 (show 0 < D by omega)
      exact Nat.le_sub_one_of_lt (lt_of_le_of_lt h h2)
  have hFiniteDimensionalEq : ∀ k, Module.Finite K (submMvPoly_20 k) := by
    rintro (x | x) <;> exact finiteDimensionalSpanOfFinite K n _
  have hcard : Module.finrank K (Typ × (Fin n → Fin (P + 1)) → K) = Typ.card * (P + 1) ^ n := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_coe, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have coefficientNormAux : T - 1 + 1 = T := Nat.sub_add_cancel hT0Aux
  have hcountA : ∑ k, Module.finrank K (submMvPoly_20 k) <
      Module.finrank K (Typ × (Fin n → Fin (P + 1)) → K) := by
    rw [hcard, Fintype.sum_sum_type]
    calc _ ≤ countAux.card * (P + 1) ^ n + matrixFromBlocks.card * (T - 1 + 1) ^ n := by
          refine Nat.add_le_add ?_ ?_
          · refine (Finset.sum_le_sum (g := fun _ => (P + 1) ^ n) fun x _ =>
              finrankLeCard_2 K n P).trans ?_
            simp
          · refine (Finset.sum_le_sum (g := fun _ => (T - 1 + 1) ^ n) fun x _ =>
              finrankLeCard_2 K n (T - 1)).trans ?_
            simp
      _ = (countAux.card + (7 * (g + 1) * (A + 1) * W) ^ n * matrixFromBlocks.card) * (P + 1) ^ n := by
          rw [coefficientNormAux, hT, mul_pow]
          ring
      _ < Typ.card * (P + 1) ^ n := Nat.mul_lt_mul_of_pos_right hw (by positivity)
  obtain ⟨u, hu0, hu⟩ := finrankBoundUniv K _ _ ι (fun _ => 0) f submMvPoly_20 hFiniteDimensionalEq (fun k u _ => hXMemBound k u)
    hcountA
  refine ⟨matrixAux_958 u, mvPolyNeZero_11 Typ P hu0, hQc u,
    fun b hb i => (Finset.mem_filter.1 (hQs u b hb)).2.2 i, fun b hb => hFinsuppEqBy b (hQs u b hb),
    fun e i₀ b hb => ?_, fun b finsuppSingle_53 => ?_⟩
  · by_contra hlt
    rw [not_le] at hlt
    have hwb : Finsupp.weight (analyticAtMatrix p) b ≤ w₀ := (hCS n (2 ^ l) _ e i₀ (matrixAux_958 u)).1 w₀ (hSupportEq_4 u) b hb
    have hmem : (⟨(e, i₀), b⟩ : (_ : (Fin n → ℤ) × Fin n) × (Fin n × Fin (2 ^ l) →₀ ℕ)) ∈ countAux :=
      Finset.mem_sigma.2 ⟨Finset.mem_product.2 ⟨prodMulDistribHprod e i₀ b hwb hlt, Finset.mem_univ _⟩,
        Finset.mem_filter.2 ⟨(hG b).2 hwb, hwb, hlt⟩⟩
    have h0 := hu (Sum.inl ⟨_, hmem⟩)
    rw [hf1] at h0
    exact (mem_support_iff.1 hb) h0
  · by_cases hwb : Finsupp.weight (analyticAtMatrix p) b ≤ w₀
    · have hmem : b ∈ matrixFromBlocks := Finset.mem_filter.2 ⟨(hG b).2 hwb, hwb, finsuppSingle_53⟩
      have h0 := hu (Sum.inr ⟨b, hmem⟩)
      rwa [hf2] at h0
    · by_contra h0
      exact hwb (unfoldMono p K D (W * P) w₀ Δ η (matrixAux_958 u) (fun v => (hη v).1) (hSupportEq_4 u) b
        (mem_support_iff.2 h0))
/-- 由整数约束推出PrimeCharPCond_63。 -/
theorem hTsubCTotalDegree : PrimeCharPCond_63 := by
  intro p _ K σ ν _ _ _ _ _ _ ρ g δ l y e hCS hTsubC η hη hν hg hρ hp hy
  have hf : ∀ i, (mvPolyWittVector_7 e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold mvPolyWittVector_7
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  have hΔ : (mvPolyAux_85 (p := p) (mvPolyWittVector_7 e ρ)).totalDegree ≤ card (σ ⊕ ν) * 2 ^ δ := by
    unfold mvPolyAux_85
    refine (totalDegreeBound_6 _ _).trans (detLeCard_2 _ _ fun i j => ?_)
    exact (pderivEqZero _ _).trans (hf i)
  have hn : 0 < card (σ ⊕ ν) := by
    rw [Fintype.card_sum]
    omega
  exact polynomialCondLtMvPoly p K hCS hTsubC (card (σ ⊕ ν)) l y g (2 ^ δ) _ η hη hΔ hn hg hp
    (ltTwoPowSelfMulLeMulRight g δ l y _ hg hy)
end Arithmetic.V.SubIffFam
end
end
end

/- P.M25069 -/
/- 在维特坐标上构造辅助多项式。 -/
section
noncomputable section
open scoped ENNReal
namespace Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.ENNRealENNRealCond_2
/-- 由整数约束推出Finsupp.weight。 -/
private theorem eNNReal_11 (p : ℕ) {s m l y t : ℕ} {x : ℝ≥0∞} (hx1 : x ≤ 1)
    (hx : x ^ p ^ m = 2⁻¹) (uniformPoints_2 : y + 4 ≤ l) (i : Fin s) :
    2 ^ t * eNNReal_3 p (m := m) x
        (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ m < l * p ^ m) ≤
      2 ^ (t * (l - y - 3)) *
        ∑' b : Fin s × Fin m →₀ ℕ, x ^ Finsupp.weight (fun v => analyticAtMatrix p v + t * mvPolynomialWittVector_3 p i v) b := by
  obtain ⟨k, rfl⟩ : ∃ k, l = y + 4 + k := ⟨l - (y + 4), by omega⟩
  unfold eNNReal_3
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun b => ?_
  split_ifs with h
  · have hw : Finsupp.weight (fun v => analyticAtMatrix p v + t * mvPolynomialWittVector_3 p i v) b =
        Finsupp.weight (analyticAtMatrix p) b + t * Finsupp.weight (mvPolynomialWittVector_3 p i) b := by
      simp only [finsuppEqInl, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun v _ => by ring
    have hd : Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ k * p ^ m := by
      have : Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ m < (y + 4) * p ^ m + k * p ^ m := by
        rw [← add_mul]; exact h
      omega
    have hexpAux : y + 4 + k - y - 3 = k + 1 := by omega
    have hlowAux : (1 : ℝ≥0∞) ≤ 2 ^ (t * k) * x ^ (t * Finsupp.weight (mvPolynomialWittVector_3 p i) b) := by
      calc (1 : ℝ≥0∞) = 2 ^ (t * k) * x ^ (t * (k * p ^ m)) := by
            rw [show t * (k * p ^ m) = p ^ m * (t * k) by ring, pow_mul x, hx, ← mul_pow,
              ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_pow]
        _ ≤ 2 ^ (t * k) * x ^ (t * Finsupp.weight (mvPolynomialWittVector_3 p i) b) :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one zero_le hx1 (Nat.mul_le_mul_left t hd)) zero_le
    rw [hw, pow_add, hexpAux, mul_add, mul_one, pow_add]
    calc (2 : ℝ≥0∞) ^ t * x ^ Finsupp.weight (analyticAtMatrix p) b
        = 2 ^ t * x ^ Finsupp.weight (analyticAtMatrix p) b * 1 := by rw [mul_one]
      _ ≤ 2 ^ t * x ^ Finsupp.weight (analyticAtMatrix p) b *
            (2 ^ (t * k) * x ^ (t * Finsupp.weight (mvPolynomialWittVector_3 p i) b)) := by gcongr
      _ = 2 ^ (t * k) * 2 ^ t *
            (x ^ Finsupp.weight (analyticAtMatrix p) b * x ^ (t * Finsupp.weight (mvPolynomialWittVector_3 p i) b)) := by ring
  · simp
/-- 用归纳法证明属于Finset.range。 -/
private theorem factorialEq_5 (t n : ℕ) :
    t.factorial * ∏ j ∈ Finset.range n, (j + 1 + t) = (n + t).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show n + 1 + t = n + t + 1 by ring,
      Nat.factorial_succ (n + t)]
    ring
/-- 分情形证明Finsupp.weight。 -/
private theorem factorialBound_19 (p : ℕ) [Fact p.Prime] {s n t : ℕ} (hnp : n + t ≤ p)
    {x : ℝ≥0∞}
    (hx1 : x < 1) (hx : x ^ p ^ (n + 1) = 2⁻¹) (i : Fin s) :
    ((n + t).factorial : ℝ≥0∞) *
        ∑' b : Fin s × Fin (n + 1) →₀ ℕ, x ^ Finsupp.weight (fun v => analyticAtMatrix p v + t * mvPolynomialWittVector_3 p i v) b ≤
      4 * (t.factorial : ℝ≥0∞) * n.factorial *
        ∑' b : Fin s × Fin (n + 1) →₀ ℕ, x ^ Finsupp.weight (analyticAtMatrix p) b := by
  rw [finsuppEqProd, finsuppEqProd]
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hf : ∀ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 1 + t : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 1 + t) * p ^ ((v.2 : ℕ) + 1)) else 1) *
        (1 - x ^ (analyticAtMatrix p v + t * mvPolynomialWittVector_3 p i v))⁻¹ ≤
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) *
        (1 - x ^ analyticAtMatrix p v)⁻¹ := by
    intro v
    by_cases h : v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1
    · have hD : mvPolynomialWittVector_3 p i v = p ^ ((v.2 : ℕ) + 1) := ite_eq_left h.1
      have hW : analyticAtMatrix p v = ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) := rfl
      have hq : 0 < p ^ ((v.2 : ℕ) + 1) := pow_pos (by omega) _
      have hg := WVD.powBoundAux_117 hx1 (α := ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1))
        (β := ((v.2 : ℕ) + 1 + t) * p ^ ((v.2 : ℕ) + 1)) (Nat.mul_pos (Nat.succ_pos _) hq)
        (Nat.mul_pos (by omega) hq)
      rw [ite_eq_left h, ite_eq_left h, hD, hW,
        show ((v.2 : ℕ) + 1) * p ^ ((v.2 : ℕ) + 1) + t * p ^ ((v.2 : ℕ) + 1) =
          ((v.2 : ℕ) + 1 + t) * p ^ ((v.2 : ℕ) + 1) by ring]
      push_cast at hg ⊢
      have hp0 : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ 0 :=
        pow_ne_zero _ (by exact_mod_cast (by omega : p ≠ 0))
      have hptAux : (p : ℝ≥0∞) ^ ((v.2 : ℕ) + 1) ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top p)
      rw [← ENNReal.mul_le_mul_iff_right hp0 hptAux]
      convert hg using 1 <;> ring
    · rw [ite_eq_right h, ite_eq_right h, one_mul, one_mul]
      exact ENNReal.inv_le_inv.2
        (tsub_le_tsub_left (pow_le_pow_of_le_one zero_le hx1.le (Nat.le_add_right _ _)) 1)
  set E := ∑ j ∈ Finset.range n, (j + 1 + t) * p ^ (j + 1) with hBallEq_2
  have hA : ∏ v : Fin s × Fin (n + 1), (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then
        (((v.2 : ℕ) + 1 + t : ℕ) : ℝ≥0∞) * x ^ (((v.2 : ℕ) + 1 + t) * p ^ ((v.2 : ℕ) + 1)) else 1) =
      ((∏ j ∈ Finset.range n, (j + 1 + t) : ℕ) : ℝ≥0∞) * x ^ E := by
    rw [prodEqRange i (fun j => ((j + 1 + t : ℕ) : ℝ≥0∞) * x ^ ((j + 1 + t) * p ^ (j + 1)))]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Nat.cast_prod]
  have hC : ∏ v : Fin s × Fin (n + 1),
      (if v.1 = i ∧ (v.2 : ℕ) + 1 < n + 1 then (((v.2 : ℕ) + 1 : ℕ) : ℝ≥0∞) else 1) =
      (n.factorial : ℝ≥0∞) := by
    rw [prodEqRange i (fun j => ((j + 1 : ℕ) : ℝ≥0∞))]
    rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have hprodA := Finset.prod_le_prod (fun v (_ : v ∈ Finset.univ) => hf v)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hA, hC] at hprodA
  have hE : E ≤ 2 * p ^ (n + 1) := by
    calc E ≤ ∑ j ∈ Finset.range n, (n + t) * p ^ (j + 1) :=
          Finset.sum_le_sum fun j hj => Nat.mul_le_mul_right _ (by simp at hj; omega)
      _ = (n + t) * ∑ j ∈ Finset.range n, p ^ (j + 1) := by rw [Finset.mul_sum]
      _ ≤ (n + t) * (2 * p ^ n) := Nat.mul_le_mul_left _ (rangeLePow_3 hp n)
      _ ≤ p * (2 * p ^ n) := Nat.mul_le_mul_right _ hnp
      _ = 2 * p ^ (n + 1) := by ring
  have hXE : (4⁻¹ : ℝ≥0∞) ≤ x ^ E := by
    calc (4⁻¹ : ℝ≥0∞) = x ^ (2 * p ^ (n + 1)) := by
          rw [mul_comm, pow_mul, hx, ← ENNReal.inv_pow]; norm_num
      _ ≤ x ^ E := pow_le_pow_of_le_one zero_le hx1.le hE
  set G := ∏ v : Fin s × Fin (n + 1), (1 - x ^ (analyticAtMatrix p v + t * mvPolynomialWittVector_3 p i v))⁻¹
  set P := ((∏ j ∈ Finset.range n, (j + 1 + t) : ℕ) : ℝ≥0∞)
  have hfac : ((n + t).factorial : ℝ≥0∞) = t.factorial * P := by
    rw [← factorialEq_5 t n, Nat.cast_mul]
  calc ((n + t).factorial : ℝ≥0∞) * G = t.factorial * (4 * (4⁻¹ * (P * G))) := by
        rw [hfac, ← mul_assoc 4, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul,
          mul_assoc]
    _ ≤ t.factorial * (4 * (x ^ E * (P * G))) := by gcongr
    _ = 4 * t.factorial * (P * x ^ E * G) := by ring
    _ ≤ 4 * t.factorial * (n.factorial * ∏ v : Fin s × Fin (n + 1), (1 - x ^ analyticAtMatrix p v)⁻¹) := by
        gcongr
    _ = _ := by ring
/-- 由整数约束推出幂的上界。 -/
private theorem factorialBound_20 {n l y : ℕ} (hn : n + 1 = 2 ^ l) (uniformPoints_2 : y + 4 ≤ l) :
    2 ^ (2 ^ y * (l - y - 3)) * (2 ^ y).factorial * n.factorial ≤ 4 * (n + 2 ^ y).factorial := by
  have h1 : (2 ^ y).factorial ≤ 2 ^ (2 ^ y * y) := by
    calc (2 ^ y).factorial ≤ (2 ^ y) ^ 2 ^ y := Nat.factorial_le_pow _
      _ = 2 ^ (2 ^ y * y) := by rw [← pow_mul, mul_comm]
  have h2 : n.factorial * 2 ^ (2 ^ y * l) ≤ (n + 2 ^ y).factorial := by
    calc n.factorial * 2 ^ (2 ^ y * l) = n.factorial * (n + 1) ^ 2 ^ y := by
          rw [hn, ← pow_mul, mul_comm l]
      _ ≤ _ := Nat.factorial_mul_pow_le_factorial
  have h3 : 2 ^ (2 ^ y * (l - y - 3)) * 2 ^ (2 ^ y * y) ≤ 2 ^ (2 ^ y * l) := by
    rw [← pow_add, ← mul_add]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (by omega))
  calc 2 ^ (2 ^ y * (l - y - 3)) * (2 ^ y).factorial * n.factorial
      ≤ 2 ^ (2 ^ y * (l - y - 3)) * 2 ^ (2 ^ y * y) * n.factorial := by gcongr
    _ ≤ 2 ^ (2 ^ y * l) * n.factorial := by gcongr
    _ = n.factorial * 2 ^ (2 ^ y * l) := mul_comm _ _
    _ ≤ (n + 2 ^ y).factorial := h2
    _ ≤ 4 * (n + 2 ^ y).factorial := by omega
/-- 由整数约束推出PrimeENNRealCond。 -/
theorem unfoldLtOrGe : PrimeENNRealCond := by
  unfold PrimeENNRealCond
  intro p _ s l x hp _ hx1 hx i y
  rcases Nat.lt_or_ge l (y + 4) with uniformPoints_2 | uniformPoints_2
  · have h0 : eNNReal_3 p (m := 2 ^ l) x
        (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) = 0 := by
      unfold eNNReal_3
      refine ENNReal.tsum_eq_zero.2 fun b => ite_eq_right fun h => ?_
      have : l * p ^ 2 ^ l ≤ (y + 4) * p ^ 2 ^ l := Nat.mul_le_mul_right _ uniformPoints_2.le
      omega
    rw [h0, mul_zero]
    exact zero_le
  have hZImpl : eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) =
      ∑' b : Fin s × Fin (2 ^ l) →₀ ℕ, x ^ Finsupp.weight (analyticAtMatrix p) b := by
    simp [eNNReal_3]
  rw [hZImpl]
  have h1 := eNNReal_11 p (t := 2 ^ y) hx1.le hx uniformPoints_2 i
  refine h1.trans ?_
  have hMinEq_3 : 2 ^ y ≤ 2 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨n, hn⟩ : ∃ n, 2 ^ l = n + 1 :=
    ⟨2 ^ l - 1, (Nat.succ_pred_eq_of_pos (Nat.two_pow_pos l)).symm⟩
  rw [hn] at hx hp hMinEq_3 ⊢
  have h2 := factorialBound_19 p (t := 2 ^ y) (by omega) hx1 hx i
  have h3 := factorialBound_20 hn.symm uniformPoints_2
  have h3Aux : (2 : ℝ≥0∞) ^ (2 ^ y * (l - y - 3)) * (2 ^ y).factorial * n.factorial ≤
      4 * ((n + 2 ^ y).factorial : ℝ≥0∞) := by exact_mod_cast h3
  have hF0 : ((n + 2 ^ y).factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hFtCore : ((n + 2 ^ y).factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← ENNReal.mul_le_mul_iff_right hF0 hFtCore]
  set G := ∑' b : Fin s × Fin (n + 1) →₀ ℕ,
    x ^ Finsupp.weight (fun v => analyticAtMatrix p v + 2 ^ y * mvPolynomialWittVector_3 p i v) b
  set Z := ∑' b : Fin s × Fin (n + 1) →₀ ℕ, x ^ Finsupp.weight (analyticAtMatrix p) b
  calc ((n + 2 ^ y).factorial : ℝ≥0∞) * (2 ^ (2 ^ y * (l - y - 3)) * G)
      = 2 ^ (2 ^ y * (l - y - 3)) * (((n + 2 ^ y).factorial : ℝ≥0∞) * G) := by ring
    _ ≤ 2 ^ (2 ^ y * (l - y - 3)) * (4 * (2 ^ y).factorial * n.factorial * Z) := by gcongr
    _ = 4 * Z * (2 ^ (2 ^ y * (l - y - 3)) * (2 ^ y).factorial * n.factorial) := by ring
    _ ≤ 4 * Z * (4 * ((n + 2 ^ y).factorial : ℝ≥0∞)) := by gcongr
    _ = ((n + 2 ^ y).factorial : ℝ≥0∞) * (16 * Z) := by ring
end Arithmetic.V.SubIffFam
end
section
noncomputable section
open scoped ENNReal
namespace Arithmetic.V.SubIffFam
open Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.elim2.TsumMulRightTsumMulLeft
variable (p : ℕ) [Fact p.Prime]
omit [Fact p.Prime] in
open Classical in
/-- 分情形证明eNNReal_3的上界。 -/
private theorem eNNRealBound_8 {s m : ℕ} (x : ℝ≥0∞) (A B : (Fin s × Fin m →₀ ℕ) → Prop)
    (C : Fin s → (Fin s × Fin m →₀ ℕ) → Prop) (h : ∀ b, A b → B b ∨ ∃ i, C i b) :
    eNNReal_3 p x A ≤ eNNReal_3 p x B + ∑ i, eNNReal_3 p x (C i) := by
  unfold eNNReal_3
  rw [← Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun b => ?_
  by_cases hA : A b
  · rcases h b hA with hB | ⟨i, hC⟩
    · simp only [hA, hB, ite_true]
      exact le_self_add
    · refine le_trans ?_ le_add_self
      refine le_trans ?_ (Finset.single_le_sum
        (f := fun i => if C i b then x ^ Finsupp.weight (analyticAtMatrix p) b else 0)
        (fun _ _ => zero_le) (Finset.mem_univ i))
      simp [hA, hC]
  · simp [hA]
/-- 由整数约束推出和式的上界。 -/
private theorem natAbsLePow_5 (s k : ℕ) :
    ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((2 * k + ∑ i, (e i).natAbs) / 2) ≤ 8 ^ s * 2⁻¹ ^ k := by
  calc _ ≤ ∑' e : Fin s → ℤ, 2⁻¹ ^ k * ∏ i, (2⁻¹ : ℝ≥0∞) ^ ((e i).natAbs / 2) := by
        refine ENNReal.tsum_le_tsum fun e => ?_
        rw [Finset.prod_pow_eq_pow_sum, ← pow_add]
        refine powBoundAux_244 (by norm_num) ?_
        have h : (∑ i, (e i).natAbs / 2) * 2 ≤ ∑ i, (e i).natAbs := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun i _ => Nat.div_mul_le_self _ _
        omega
    _ = 2⁻¹ ^ k * (∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) ^ s := by
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact sumEq_33 (fun n : ℤ => (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2)) s
    _ ≤ 2⁻¹ ^ k * 8 ^ s := by gcongr; exact natAbsBound_3
    _ = _ := mul_comm _ _
/-- 整理多项式得和式的上界。 -/
private theorem finsuppWeight_15 {s l : ℕ} {x Z : ℝ≥0∞}
    (hupAux : ∀ (i : Fin s) (y : ℕ), 2 ^ (y / 2) *
      eNNReal_3 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤ 4 * Z)
    (k : ℕ) :
    ∑' w, x ^ w * ((∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s),
        {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧
          (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b}.ncard : ℕ) :
        ℝ≥0∞) ≤
      ((s * 4 * 8 ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ k * (Z * (1 - x)⁻¹) := by
  have hq : ∀ (e : Fin s → ℤ) (i₀ : Fin s), eNNReal_3 p (m := 2 ^ l) x
      (fun b => (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) ≤
        4 * Z * 2⁻¹ ^ ((2 * k + ∑ i, (e i).natAbs) / 2) := by
    intro e i₀
    have h := aLePow_4 (hupAux i₀ (2 * k + ∑ i, (e i).natAbs))
    rwa [← add_assoc] at h
  calc _ ≤ ∑' w, x ^ w * ∑' e : Fin s → ℤ, ∑ i₀ : Fin s,
          countA {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧
              (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b} := by
        refine ENNReal.tsum_le_tsum fun w => mulBoundAux_56 ?_ _
        refine (sumBound_23 _).trans (ENNReal.tsum_le_tsum fun e => ?_)
        rw [finsum_eq_sum_of_fintype, Nat.cast_sum]
        exact Finset.sum_le_sum fun i₀ _ => ncardLeCount _
    _ = ∑' e : Fin s → ℤ, ∑ i₀ : Fin s, eNNReal_3 p (m := 2 ^ l) x
          (fun b => (l + 2 * k + ∑ i, (e i).natAbs) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i₀) b) *
            (1 - x)⁻¹ := by
        simp only [← ENNReal.tsum_mul_left]
        rw [ENNReal.tsum_comm]
        refine tsum_congr fun e => ?_
        simp only [Finset.mul_sum]
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        exact Finset.sum_congr rfl fun i₀ _ => countEqENNReal p x _
    _ ≤ ∑' e : Fin s → ℤ, ∑ htailAux_5 : Fin s,
          4 * Z * 2⁻¹ ^ ((2 * k + ∑ i, (e i).natAbs) / 2) * (1 - x)⁻¹ :=
        ENNReal.tsum_le_tsum fun e => Finset.sum_le_sum fun i₀ _ =>
          mulBoundAux_68 (hq e i₀) _
    _ = (s * 4 * (Z * (1 - x)⁻¹)) *
          ∑' e : Fin s → ℤ, (2⁻¹ : ℝ≥0∞) ^ ((2 * k + ∑ i, (e i).natAbs) / 2) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun e => ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (s * 4 * (Z * (1 - x)⁻¹)) * (8 ^ s * 2⁻¹ ^ k) :=
        mulBoundAux_56 (natAbsLePow_5 s k) _
    _ = _ := by push_cast; ring
/-- 借助单调性证明和式的上界。 -/
private theorem finsuppWeight_13 {s l y H : ℕ} {x Z : ℝ≥0∞}
    (hlowAux : ∀ i : Fin s, 2 ^ 2 ^ y * eNNReal_3 p (m := 2 ^ l) x
      (fun b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤ 16 * Z) :
    ∑' w, x ^ w * ((H * {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧
        ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l}.ncard : ℕ) : ℝ≥0∞) ≤
      ((H * s * 16 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 2 ^ y * (Z * (1 - x)⁻¹) := by
  calc _ ≤ ∑' w, (H : ℝ≥0∞) * (x ^ w * countA {b : Fin s × Fin (2 ^ l) →₀ ℕ |
          Finsupp.weight (analyticAtMatrix p) b ≤ w ∧
            ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l}) := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        rw [Nat.cast_mul, mul_left_comm]
        gcongr
        exact ncardLeCount _
    _ = H * (eNNReal_3 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
          ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l) * (1 - x)⁻¹) := by
        rw [ENNReal.tsum_mul_left, countEqENNReal]
    _ ≤ H * ((0 + ∑ _i : Fin s, 16 * Z * 2⁻¹ ^ 2 ^ y) * (1 - x)⁻¹) := by
        gcongr
        refine (eNNRealBound_8 p x
          (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
            ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l)
          (fun _ => False)
          (fun i b => Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l)
          fun b hb => Or.inr hb).trans ?_
        refine add_le_add (le_of_eq ?_) (Finset.sum_le_sum fun i _ => aLePow_4 (hlowAux i))
        simp [eNNReal_3]
    _ = _ := by
        simp only [zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
/-- 分情形证明乘积的上界。 -/
private theorem eNNRealFinsupp {s l : ℕ} {x Z : ℝ≥0∞}
    (hZImpl : eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) = Z) (hMem_26 : Z ≠ ⊤)
    (hupAux : ∀ (i : Fin s) (y : ℕ), 2 ^ (y / 2) *
      eNNReal_3 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤ 4 * Z)
    (k : ℕ) (hk : s * 4 * 2 ≤ 2 ^ k) :
    2⁻¹ * (Z * (1 - x)⁻¹) ≤ ∑' w, x ^ w * (({b : Fin s × Fin (2 ^ l) →₀ ℕ |
      Finsupp.weight (analyticAtMatrix p) b ≤ w ∧
        ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l}.ncard : ℕ) :
        ℝ≥0∞) := by
  have hJA : 2⁻¹ * Z ≤ eNNReal_3 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
      ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l) := by
    have h1 := eNNRealBound_8 p x (fun _ => True)
      (fun b : Fin s × Fin (2 ^ l) →₀ ℕ => ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l)
      (fun i b => (l + 2 * k) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) fun b _ => by
        by_cases h : ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l
        · exact Or.inl h
        · simp only [not_forall, not_le] at h
          exact Or.inr h
    rw [hZImpl] at h1
    have h2 : ∑ i : Fin s, eNNReal_3 p (m := 2 ^ l) x
        (fun b => (l + 2 * k) * p ^ 2 ^ l < Finsupp.weight (mvPolynomialWittVector_3 p i) b) ≤ 2⁻¹ * Z := by
      calc _ ≤ ∑ _i : Fin s, 4 * Z * 2⁻¹ ^ k := Finset.sum_le_sum fun i _ => by
              have h := aLePow_4 (hupAux i (2 * k))
              rwa [Nat.mul_div_cancel_left k two_pos] at h
        _ = ((s * 4 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ k * Z := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast
            ring
        _ ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 * Z :=
            mulBoundAux_68
              (powBoundAux_124 (by rw [pow_one, one_mul]; exact hk)) _
        _ = 2⁻¹ * Z := by rw [Nat.cast_one, one_mul, pow_one]
    have h4 : 2⁻¹ * Z + 2⁻¹ * Z ≤ eNNReal_3 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
        ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l) + 2⁻¹ * Z := by
      rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
      exact h1.trans (add_le_add le_rfl h2)
    exact ENNReal.le_of_add_le_add_right (ENNReal.mul_ne_top (by norm_num) hMem_26) h4
  calc 2⁻¹ * (Z * (1 - x)⁻¹) = 2⁻¹ * Z * (1 - x)⁻¹ := (mul_assoc _ _ _).symm
    _ ≤ eNNReal_3 p x (fun b : Fin s × Fin (2 ^ l) →₀ ℕ =>
          ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l) * (1 - x)⁻¹ :=
        mulBoundAux_68 hJA _
    _ = ∑' w, x ^ w * countA {b : Fin s × Fin (2 ^ l) →₀ ℕ | Finsupp.weight (analyticAtMatrix p) b ≤ w ∧
          ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 2 * k) * p ^ 2 ^ l} :=
        (countEqENNReal p x _).symm
    _ = _ := by
        refine tsum_congr fun w => ?_
        apply congrArg (x ^ w * ·)
        symm
        apply ncardEqCount
        exact (finsuppBd2 p w).subset (fun _ hb => hb.1)
/-- 整理多项式得和式的上界。 -/
private theorem sumLeAdd_4 {x β γ : ℝ≥0∞} {B C : ℕ → ℕ} (hB : ∑' w, x ^ w * (B w : ℝ≥0∞) ≤ β)
    (hC : ∑' w, x ^ w * (C w : ℝ≥0∞) ≤ γ) : ∑' w, x ^ w * ((B w + C w : ℕ) : ℝ≥0∞) ≤ β + γ := by
  calc _ = ∑' w, x ^ w * (B w : ℝ≥0∞) + ∑' w, x ^ w * (C w : ℝ≥0∞) := by
        rw [← ENNReal.tsum_add]
        refine tsum_congr fun w => ?_
        push_cast
        ring
    _ ≤ β + γ := add_le_add hB hC
/-- 由整数约束推出幂的上界。 -/
private theorem powBoundAux_392 (s : ℕ) : s * 4 * 8 ^ s * 2 ^ 3 ≤ 1 * 2 ^ (5 * s + 5) := by
  have hs : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
  calc s * 4 * 8 ^ s * 2 ^ 3 ≤ 2 ^ s * 4 * 8 ^ s * 2 ^ 3 := by gcongr
    _ = 2 ^ (4 * s + 5) := by
        rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
        ring
    _ ≤ 1 * 2 ^ (5 * s + 5) := by
        rw [one_mul]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
/-- 用反证法证明PrimeCharPCond_69。 -/
theorem hZtopHtail : PrimeCharPCond_69 := by
  intro hM hD p _ s l y H hs hl hH
  obtain ⟨x, hx0, hx1, hxTAux, hZ0, hZtop, htail⟩ := hM p s l hl
  have hupAux := fun (i : Fin s) (y : ℕ) => (htail i y).1
  have hlowAux := fun i : Fin s => hD p s l x hl hx0 hx1 hxTAux i y
  rw [show l + 10 * s + 10 = l + 2 * (5 * s + 5) by ring]
  have hToRealEqENNReal_3 : eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ 0 :=
    mul_ne_zero hZ0 (ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top))
  have hENNRealNeTop : eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top hZtop (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx1).ne')
  refine existsPushNegENNReal (x := x)
    (Q := eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹)
    (a := ((3 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3) (b := 2⁻¹) _ _ hToRealEqENNReal_3 hENNRealNeTop ?_ ?_ ?_
  · refine (sumLeAdd_4 (finsuppWeight_15 p hupAux (5 * s + 5)) (finsuppWeight_13 p (H := H) hlowAux)).trans ?_
    have c1 : ((s * 4 * 8 ^ s : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (5 * s + 5) ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 :=
      powBoundAux_124 (powBoundAux_392 s)
    have c2 : ((H * s * 16 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 2 ^ y ≤ ((2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 := by
      refine powBoundAux_124 ?_
      calc H * s * 16 * 2 ^ 3 = 2 * (64 * s * H) := by ring
        _ ≤ 2 * 2 ^ 2 ^ y := Nat.mul_le_mul_left 2 hH
    generalize eNNReal_3 p (s := s) (m := 2 ^ l) x (fun _ => True) * (1 - x)⁻¹ = Z' at *
    calc _ ≤ ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 * Z' + ((2 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 * Z' :=
          (add_le_add) (mulBoundAux_68 c1 _) (mulBoundAux_68 c2 _)
      _ = _ := by push_cast; ring
  · refine eNNRealFinsupp p rfl hZtop hupAux (5 * s + 5) ?_
    have hs2Core : s ≤ 2 ^ s := Nat.lt_two_pow_self.le
    calc s * 4 * 2 ≤ 2 ^ s * 2 ^ 3 := by omega
      _ = 2 ^ (s + 3) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (5 * s + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  · by_contra h
    rw [not_lt] at h
    have h1 : ((1 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 1 ≤ ((3 : ℕ) : ℝ≥0∞) * 2⁻¹ ^ 3 := by
      rw [Nat.cast_one, one_mul, pow_one]
      exact h
    have h' := powBoundAux_104 h1
    omega
end Arithmetic.V.SubIffFam
end
end
section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2
open scoped Pointwise
/-- 由整数约束推出PrimeMvPolyCond_15。 -/
theorem elimInrFinsupp : PrimeMvPolyCond_15 := by
  classical
  intro p _ K _ ι _ n e m D q hc ht a ha l
  let w : (inrE fun _ : ι => m + 1) → ℕ := fun v => if v.1.1 = l then p ^ v.1.2 else 0
  change Finsupp.weight w a ≤ (D + 1) * p ^ m
  unfold supportRename at ha
  obtain ⟨b, hb, ha⟩ := Finset.mem_biUnion.mp (support_sum ha)
  obtain ⟨hPowEq_21, h12, a3, h3, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha)
  obtain ⟨a1, h1, a2, h2, rfl⟩ := Finset.mem_add.mp (support_mul _ _ h12)
  have hM1 := IsWeightedHomogeneous.prod (R := K) (w := w) Finset.univ
    (fun i => X (elimInr_2 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b))
    (fun i => (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b) • w (elimInr_2 m (e.symm i)))
    (fun i _ => (isWeightedHomogeneous_X K w _).pow _)
  have hM2 := IsWeightedHomogeneous.prod (R := K) (w := w) b.support
    (fun v => X (elimInr_6 m (e.symm v.1, v.2)) ^ b v)
    (fun v => b v • w (elimInr_6 m (e.symm v.1, v.2)))
    (fun v _ => (isWeightedHomogeneous_X K w _).pow _)
  have hw2Core := hM1 (mem_support_iff.mp h2)
  have hPowEq_11 := hM2 (mem_support_iff.mp h3)
  have hs2Core : (∑ i, (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b) • w (elimInr_2 m (e.symm i))) =
      D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p (e l)) b := by
    have : ∀ i, (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b) • w (elimInr_2 m (e.symm i)) =
        if i = e l then D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b else 0 := by
      intro i
      simp only [w, elimInr_2, pow_zero, smul_eq_mul, Equiv.symm_apply_eq]
      split_ifs <;> simp
    simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hEquivEq : (∑ v ∈ b.support, b v • w (elimInr_6 m (e.symm v.1, v.2))) =
      Finsupp.weight (mvPolynomialWittVector_3 p (e l)) b := by
    rw [Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [w, elimInr_6, mvPolynomialWittVector_3, Equiv.symm_apply_eq]
  obtain ⟨a0, ha0, rfl⟩ := Finset.mem_image.mp
    ((support_rename_of_injective (p := q.coeff b) (f := fun i => elimInr_2 m (e.symm i)) (by
      intro i j hij
      simpa [elimInr_2] using congrArg (fun v : inrE fun _ : ι => m + 1 => v.1.1) hij)) ▸ h1)
  have hw1 :
      Finsupp.weight w (Finsupp.mapDomain (fun i => elimInr_2 m (e.symm i)) a0) ≤ p ^ m := by
    rw [Finsupp.weight_apply,
      Finsupp.sum_mapDomain_index (by simp) (by intros; exact add_mul _ _ _)]
    have hle : a0 ∈ {a : Fin n →₀ ℕ | ∀ i, a i ≤ p ^ m} := by
      have h := hc b
      unfold submMvPoly_2 restrictSupport at h
      exact (show ((q.coeff b).support : Set (Fin n →₀ ℕ)) ⊆ _ from h) ha0
    replace hle := hle (e l)
    calc a0.sum (fun i c => c • w (elimInr_2 m (e.symm i)))
        = a0.sum (fun i c => if i = e l then c else 0) := by
          refine Finsupp.sum_congr fun i _ => ?_
          simp only [w, elimInr_2, pow_zero, smul_eq_mul, Equiv.symm_apply_eq]
          split_ifs <;> simp
      _ ≤ a0 (e l) := by
          rw [Finsupp.sum, Finset.sum_ite_eq']
          split_ifs <;> simp
      _ ≤ p ^ m := hle
  have hbl := ht b hb (e l)
  rw [map_add, map_add, hw2Core, hPowEq_11, hs2Core, hEquivEq]
  rw [add_mul, one_mul]
  omega
end Arithmetic.V.SubIffFam
end
end

/- P.M55976 -/
/- 在维特坐标上构造辅助多项式。 -/
section
section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier)
/-- 用归纳法证明求值恒等式。 -/
private lemma aevalEq_182 {K σ τ : Type} [Field K] (c : MvPolynomial σ K) :
    aeval (fun i => (C (X i) : MvPolynomial τ (MvPolynomial σ K))) c = C c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]
/-- 逐点验证PrimeMvPolyCond_12。 -/
theorem neZeroIffMvPoly : PrimeMvPolyCond_12 := by
  classical
  intro p _ K _ ι n e m D q _ hq
  obtain ⟨b, hb⟩ := ne_zero_iff.mp hq
  let Φ : MatCoeffCarrier K (m + 1) ι →ₐ[K] mvPolyWittVector_2 (MvPolynomial (Fin n) K) n m :=
    aeval fun v => if h : (v.1.2 : ℕ) = 0 then C (X (e v.1.1)) else
      X (e v.1.1, ⟨v.1.2 - 1, by have h' : v.1.2 < m + 1 := v.2; omega⟩)
  have hsum : ∀ b' : Fin n × Fin m →₀ ℕ,
      Φ (rename (fun i => elimInr_2 m (e.symm i)) (q.coeff b') *
        (∏ i, X (elimInr_2 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b')) *
        ∏ v ∈ b'.support, X (elimInr_6 m (e.symm v.1, v.2)) ^ b' v) =
      C (q.coeff b' * ∏ i, X i ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b')) * monomial b' 1 := by
    intro b'
    have h1 : Φ (rename (fun i => elimInr_2 m (e.symm i)) (q.coeff b')) = C (q.coeff b') := by
      simp only [Φ, aeval_rename]
      convert aevalEq_182 (τ := Fin n × Fin m) (q.coeff b') using 2
      congr 1
      funext i
      change C (X (e (e.symm i))) = C (X i)
      rw [e.apply_symm_apply]
    have h2 : Φ (∏ i, X (elimInr_2 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b')) =
        C (∏ i, X i ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b')) := by
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow]
      congr 1
      simp only [Φ]
      rw [aeval_X]
      simp [elimInr_2]
    have h3 :
        Φ (∏ v ∈ b'.support, X (elimInr_6 m (e.symm v.1, v.2)) ^ b' v) = monomial b' 1 := by
      rw [← prod_X_pow_eq_monomial]
      simp only [Φ, map_prod, map_pow, aeval_X]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [elimInr_6]
    rw [map_mul, map_mul, h1, h2, h3, map_mul]
  intro h0
  have key : (Φ (supportRename p K e m D q)).coeff b =
      q.coeff b * ∏ i, X i ^ (D * p ^ m - Finsupp.weight (mvPolynomialWittVector_3 p i) b) := by
    unfold supportRename
    rw [map_sum, coeff_sum, Finset.sum_eq_single b]
    · rw [hsum, coeff_C_mul, coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
    · intro b' _ hNeA
      rw [hsum, coeff_C_mul, coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h hNeA, mul_zero]
    · intro hb'
      exact absurd (mem_support_iff.mpr hb) hb'
  rw [h0, map_zero, hahnEqPS] at key
  exact mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_ne_zero i)) key.symm
end Arithmetic.V.SubIffFam
end
section
noncomputable section
namespace Arithmetic.V.SubIffFam
open MvPolynomial APF.PPM.WCP Arithmetic.submoduleMatrix.elim2
open Arithmetic.submoduleMatrix.RationalPointAux (MatCoeffCarrier mvPolyWittVector)
open Fintype (card)
/-- 化简后证明mvPolyWittVector恒等式。 -/
private lemma renameEq_2 {p : ℕ} [Fact p.Prime] {K S α β : Type} [Field K] [CommRing S]
    [Algebra K S] (f : α → β) (x : β → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    mvPolyWittVector p K x (rename f P) = mvPolyWittVector p K (x ∘ f) P := by
  simp only [mvPolyWittVector, coe_eval₂Hom, eval₂_rename]
/-- 用归纳法证明系数恒等式。 -/
private lemma aevalEqCoeff_3 {p : ℕ} [Fact p.Prime] {K S α : Type} [Field K]
    [CommRing S] [Algebra K S] (x : α → WittVector p S) (P : MvPolynomial α (WittVector p K)) :
    aeval (fun l => (x l).coeff 0) (P.map (WittVector.constantCoeff (p := p) (R := K))) =
      (mvPolyWittVector p K x P).coeff 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [mvPolyWittVector, WittVector.map_coeff]
  | add P Q hP hQ => simp only [map_add, hP, hQ, WittVector.add_coeff_zero]
  | mul_X P i h => simp only [map_X, map_mul, aeval_X, h,
      WittVector.mul_coeff_zero, mvPolyWittVector, coe_eval₂Hom, eval₂_X]
/-- 用外延性验证Matrix.of恒等式。 -/
private lemma matrixEqRename {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] [Fintype ν]
    [DecidableEq ν] {n : ℕ} (e : σ ⊕ ν ≃ Fin n)
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    (Matrix.of fun i j => pderiv j (mvPolyWittVector_7 e ρ i)).det = rename e (matrixDependent ρ) := by
  classical
  have : Fintype σ := Fintype.ofInjective (fun s => e (.inl s)) fun _ _ h =>
    Sum.inl_injective (e.injective h)
  rw [← Matrix.det_submatrix_equiv_self e]
  have h : (Matrix.of fun i j => pderiv j (mvPolyWittVector_7 e ρ i)).submatrix e e =
      Matrix.fromBlocks 1 0 (Matrix.of fun (k : ν) (s : σ) => rename e (pderiv (.inl s) (ρ k)))
        ((Matrix.of fun i j => pderiv (.inr j) (ρ i)).map (rename e)) := by
    ext a b
    rcases a with s | k <;> rcases b with t | k' <;>
      simp [mvPolyWittVector_7, Matrix.one_apply, pderiv_X, Pi.single_apply, pderiv_rename e.injective]
  rw [h, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, matrixDependent, AlgHom.map_det]
  rfl
/-- 化简后证明系数恒等式。 -/
private lemma aevalEqEqElimInr_3 {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) :
    (aevalId p (fun _ : ι => m + 1) K a).coeff 0 = X (elimInr_2 m a) := by
  simp only [aevalId, WittVector.coeff_mk, Nat.succ_pos, ↓reduceDIte]
  rfl
/-- 由整数约束推出系数恒等式。 -/
private lemma aevalEqEq_29 {p : ℕ} {K ι : Type} [Field K] (m : ℕ) (a : ι) (j : Fin m) :
    (aevalId p (fun _ : ι => m + 1) K a).coeff ((j : ℕ) + 1) = X (elimInr_6 m (a, j)) := by
  have h : (j : ℕ) + 1 < m + 1 := by omega
  simp only [aevalId, WittVector.coeff_mk, h, ↓reduceDIte]
  rfl
/-- 由整数约束推出求值恒等式。 -/
private lemma evalEqAeval_6 {p : ℕ} {K A : Type} [Field K] [CommRing A]
    [Algebra K A] {n M : ℕ} (D w : ℕ) (Δ : MvPolynomial (Fin n) K)
    (η : Fin n × Fin M → mvPolyWittVector_2 (MvPolynomial (Fin n) K) n M) (q : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n M)
    (x₀ : Fin n → A) (g y : Fin n × Fin M → A)
    (hη : ∀ v, aeval x₀ Δ ^ (2 * analyticAtMatrix p v) * y v = eval₂ (aeval x₀).toRingHom g (η v))
    (hw : WVD.PolyH (analyticAtMatrix p) w q) :
    eval₂ (aeval x₀).toRingHom g (mvPolyAux_86 p K D w Δ η q) = aeval x₀ Δ ^ (2 * w) *
      ∑ b ∈ q.support, aeval x₀ (q.coeff b) *
        (∏ i, x₀ i ^ (D * p ^ M - Finsupp.weight (mvPolynomialWittVector_3 p i) b)) * ∏ v ∈ b.support, y v ^ b v := by
  unfold mvPolyAux_86
  rw [eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have existsCongr : ∀ v, eval₂ ((aeval x₀ : MvPolynomial (Fin n) K →ₐ[K] A) : _ →+* A) g (η v) =
      aeval x₀ Δ ^ (2 * analyticAtMatrix p v) * y v := fun v => (hη v).symm
  simp only [eval₂_mul, eval₂_C, eval₂_prod, eval₂_pow, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, map_mul, map_prod, map_pow, aeval_X, existsCongr]
  have hprodA : ∏ v ∈ b.support, (aeval x₀ Δ ^ (2 * analyticAtMatrix p v) * y v) ^ b v =
      aeval x₀ Δ ^ (2 * Finsupp.weight (analyticAtMatrix p) b) * ∏ v ∈ b.support, y v ^ b v := by
    rw [Finset.prod_congr rfl fun v _ => by rw [mul_pow, ← pow_mul], Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [smul_eq_mul]
    ring
  have hpowA : aeval x₀ Δ ^ (2 * w - 2 * Finsupp.weight (analyticAtMatrix p) b) *
      aeval x₀ Δ ^ (2 * Finsupp.weight (analyticAtMatrix p) b) = aeval x₀ Δ ^ (2 * w) := by
    rw [← pow_add, Nat.sub_add_cancel (by have := hw b hb; omega)]
  rw [hprodA, ← hpowA]
  ring
section Degree
variable {p : ℕ} [Fact p.Prime] {K ι : Type} [Field K] {dep : ι → ℕ} {ω : ι → ℝ}
/-- 由depIffSupp3.2推出属于smDep3。 -/
private lemma submDepBound_3 {γ γ' : ℝ} (h : γ' ≤ γ) {Q : psIdl K dep} (hQ : Q ∈ smDep3 p dep K ω γ) :
    Q ∈ smDep3 p dep K ω γ' :=
  depIffSupp3.2 fun a ha => h.trans (depIffSupp3.1 hQ a ha)
/-- 用反证法证明属于smDep3。 -/
private lemma depMemSubmDep_6 : (1 : psIdl K dep) ∈ smDep3 p dep K ω 0 := by
  classical
  refine depIffSupp3.2 fun a ha => ?_
  have ha0 : a = 0 := by
    by_contra h
    exact (mem_support_iff.1 ha) (by rw [← C_1, coeff_C]; simp [Ne.symm h])
  subst ha0
  simp [idlEqP]
/-- 用归纳法证明属于smDep3。 -/
private lemma prodMemSubmDep_8 {α : Type} (s : Finset α) (f : α → psIdl K dep) (γ : α → ℝ)
    (h : ∀ i ∈ s, f i ∈ smDep3 p dep K ω (γ i)) : ∏ i ∈ s, f i ∈ smDep3 p dep K ω (∑ i ∈ s, γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (depMemSubmDep_6 : (1 : psIdl K dep) ∈ smDep3 p dep K ω 0)
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact mulDep4 (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
/-- 改写后证明属于smDep3。 -/
private lemma depMemSubmDep_11 (v : inrE dep) (c : ℕ) :
    (X v ^ c : psIdl K dep) ∈ smDep3 p dep K ω (c * (ω v.1.1 * natBd p v)) := by
  classical
  refine depIffSupp3.2 fun a ha => ?_
  rw [X_pow_eq_monomial, support_monomial] at ha
  simp only [one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
  subst ha
  simp [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index]
end Degree
/-- 改写后证明Finsupp.weight恒等式。 -/
private lemma finsuppEqSum_6 {p : ℕ} {n M : ℕ} (b : Fin n × Fin M →₀ ℕ) (i : Fin n) :
    Finsupp.weight (mvPolynomialWittVector_3 p i) b = ∑ j : Fin M, b (i, j) * p ^ ((j : ℕ) + 1) := by
  classical
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_prod_type,
    Fintype.sum_eq_single i fun i' hi' => by simp [mvPolynomialWittVector_3, hi']]
  simp [mvPolynomialWittVector_3]
/-- 逐步推得属于Ideal.span。 -/
private lemma evalMemIdeal_3 {p : ℕ} [Fact p.Prime] {K σ ν A : Type} [Field K] [CommRing A]
    [Algebra K A] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : Pt p ν A)
    (f : MvPolynomial (Fin n) K →+* A) (g : Fin n × Fin M → A)
    (hg : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1)) (L : ℕ)
    (b : Fin n × Fin M →₀ ℕ) (hb : ∀ i, L * p ^ M ≤ Finsupp.weight (mvPolynomialWittVector_3 p i) b) :
    eval₂ f g (monomial b 1) ∈ Ideal.span (ev K (fun _ : ν => M + 1) R ''
      {P | P ∈ smDep3 p (fun _ : ν => M + 1) K 1 (card ν * L : ℕ)}) := by
  classical
  have : Fintype σ := Fintype.ofInjective (fun s => e (.inl s)) fun _ _ h =>
    Sum.inl_injective (e.injective h)
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hRangeNotMem : ∀ (k : ν) (j : Fin M),
      natBd p (elimInr_6 M (k, j)) = (p : ℝ) ^ ((j : ℕ) + 1) / p ^ M := by
    intro k j
    change (p : ℝ) ^ ((j : ℕ) + 1 + 1) / p ^ (M + 1) = _
    rw [pow_succ _ ((j : ℕ) + 1), pow_succ _ M, mul_div_mul_right _ _ hp.ne']
  have key : ∀ i, (L : ℝ) ≤
      ∑ j : Fin M, (b (i, j) : ℝ) * ((p : ℝ) ^ ((j : ℕ) + 1) / p ^ M) := by
    intro i
    have h := hb i
    rw [finsuppEqSum_6] at h
    simp_rw [mul_div_assoc']
    rw [← Finset.sum_div, le_div_iff₀ (pow_pos hp M)]
    exact_mod_cast h
  rw [eval₂_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_prod_type, ← e.prod_comp (fun i => ∏ j : Fin M, g (i, j) ^ b (i, j)),
    Fintype.prod_sum_type]
  refine Ideal.mul_mem_left _ _ (Ideal.subset_span
    ⟨∏ k, ∏ j : Fin M, X (elimInr_6 M (k, j)) ^ b (e (.inr k), j), ?_, ?_⟩)
  · refine submDepBound_3 ?_ (prodMemSubmDep_8 _ _ _ fun k _ => prodMemSubmDep_8 _ _ _ fun j _ =>
      depMemSubmDep_11 (elimInr_6 M (k, j)) (b (e (.inr k), j)))
    calc ((card ν * L : ℕ) : ℝ) = ∑ _k : ν, (L : ℝ) := by simp [Finset.card_univ]
      _ ≤ _ := Finset.sum_le_sum fun k _ => (key (e (.inr k))).trans (le_of_eq
          (Finset.sum_congr rfl fun j _ => by rw [hRangeNotMem]; simp))
  · simp only [map_prod, map_pow, depEqCoeff, hg]
    rfl
/-- 改写后证明属于Ideal.span。 -/
private lemma evalMemIdeal_4 {p : ℕ} [Fact p.Prime] {K σ ν A : Type} [Field K] [CommRing A]
    [Algebra K A] [Fintype ν] {n M : ℕ} (e : σ ⊕ ν ≃ Fin n) (R : Pt p ν A)
    (f : MvPolynomial (Fin n) K →+* A) (g : Fin n × Fin M → A)
    (hg : ∀ k (j : Fin M), g (e (.inr k), j) = (R k).coeff ((j : ℕ) + 1)) (L : ℕ)
    (T : mvPolyWittVector_2 (MvPolynomial (Fin n) K) n M)
    (hT : ∀ b ∈ T.support, ∀ i, L * p ^ M ≤ Finsupp.weight (mvPolynomialWittVector_3 p i) b) :
    eval₂ f g T ∈ Ideal.span (ev K (fun _ : ν => M + 1) R ''
      {P | P ∈ smDep3 p (fun _ : ν => M + 1) K 1 (card ν * L : ℕ)}) := by
  rw [T.as_sum, eval₂_sum]
  refine Ideal.sum_mem _ fun b hb => ?_
  rw [show monomial b (T.coeff b) = C (T.coeff b) * monomial b 1 by rw [C_mul_monomial, mul_one],
    eval₂_mul, eval₂_C]
  exact Ideal.mul_mem_left _ _ (evalMemIdeal_3 e R f g hg L b (hT b hb))
/-- 逐点验证PrimeCharPCond_66。 -/
theorem aevalEqCard : PrimeCharPCond_66 := by
  intro p _ K σ ν _ _ _ _ _ _ ρ l y D w e η hη q _ hw hvan
  set U := aevalId p (fun _ : σ ⊕ ν => 2 ^ l + 1) K with hU
  set x : Pt p (Fin (card (σ ⊕ ν))) (MatCoeffCarrier K (2 ^ l + 1) (σ ⊕ ν)) := fun i => U (e.symm i) with hx
  have hxe : x ∘ e = U := funext fun a => by simp [hx]
  have hΔ : (mvPolyWittVector p K x (Matrix.of fun i j => pderiv j (mvPolyWittVector_7 e ρ i)).det).coeff 0 =
      (mvPolyWittVector p K U (matrixDependent ρ)).coeff 0 := by
    rw [matrixEqRename, renameEq_2, hxe]
  have weierstrassCurve_32 : aeval (fun l => (x l).coeff 0) (mvPolyAux_85 (p := p) (mvPolyWittVector_7 e ρ)) =
      (mvPolyWittVector p K x (Matrix.of fun i j => pderiv j (mvPolyWittVector_7 e ρ i)).det).coeff 0 :=
    aevalEqCoeff_3 x _
  have hlift : (mvPolyWittVector p K U (matrixDependent ρ)).coeff 0 ^ (2 * w) * supportRename p K e (2 ^ l) D q =
      eval₂ (aeval fun l => (x l).coeff 0).toRingHom
        (fun v' => (mvPolyWittVector p K x (mvPolyWittVector_7 e ρ v'.1)).coeff (v'.2 + 1))
        (mvPolyAux_86 p K D w (mvPolyAux_85 (p := p) (mvPolyWittVector_7 e ρ)) η q) := by
    rw [evalEqAeval_6 D w _ η q _ _ (fun v => (x v.1).coeff (v.2 + 1))
      (fun v => by rw [weierstrassCurve_32]; exact hη _ x v) hw, weierstrassCurve_32, hΔ]
    refine congrArg (_ * ·) ?_
    unfold supportRename
    refine Finset.sum_congr rfl fun b _ => ?_
    have hAevalEq_4 : (aeval fun i => (X (elimInr_2 (2 ^ l) (e.symm i)) : MatCoeffCarrier K (2 ^ l + 1) (σ ⊕ ν))) =
        rename fun i => elimInr_2 (2 ^ l) (e.symm i) := algHom_ext fun i => by simp
    simp only [hx, hU, aevalEqEqElimInr_3, aevalEqEq_29, hAevalEq_4]
  unfold AevalEqMatrixDependent
  refine ⟨2 * w, ?_⟩
  rw [hlift]
  refine evalMemIdeal_4 e (fun i => mvPolyWittVector p K U (ρ i)) _ _ (fun k j => ?_) (l - y - 4) _
    fun b hb i => ?_
  · simp only [hx]
    rw [show mvPolyWittVector_7 e ρ (e (.inr k)) = rename e (ρ k) by simp [mvPolyWittVector_7],
      renameEq_2, hxe]
  · have hallAux : ¬ ∃ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b + (y + 4) * p ^ 2 ^ l < l * p ^ 2 ^ l :=
      fun h => (mem_support_iff.1 hb) (hvan b h)
    simp only [not_exists, not_lt] at hallAux
    rw [Nat.sub_sub, Nat.sub_mul]
    exact Nat.sub_le_iff_le_add.2 (hallAux i)
end Arithmetic.V.SubIffFam
end
end
section
namespace Arithmetic.V.SubIffFam
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2 Arithmetic.submoduleMatrix.SubgroupCoreCondCond
open Fintype (card)
/-- 由整数约束推出ArithCond_102。 -/
theorem hcountEquivFin : ArithCond_102 := by
  intro hU htwAux hNeA hvan idealSpan_48 hch hcountA hinv p _ K σ ν _ _ _ _ _ _ ρ g δ l y hν hg hρ hp hy
  set e := Fintype.equivFin (σ ⊕ ν)
  have hf : ∀ i, (mvPolyWittVector_7 e ρ i).totalDegree ≤ 2 ^ δ := by
    intro i
    unfold mvPolyWittVector_7
    rcases e.symm i with s | k
    · simp only [Sum.elim_inl, totalDegree_X]
      exact Nat.one_le_two_pow
    · simp only [Sum.elim_inr]
      exact (totalDegree_rename_le _ _).trans (hρ k)
  obtain ⟨η, fderivAux_23, hNatEmbedding⟩ := hinv p K (card (σ ⊕ ν)) (2 ^ l) (2 ^ δ) (mvPolyWittVector_7 e ρ) hf
  obtain ⟨q, hq0Aux, hc, ht, hw, hbasisAux_3, hk⟩ :=
    hU p K σ ν ρ g δ l y e (hch p K).1 hcountA η fderivAux_23 hν hg hρ hp hy
  have ht' : ∀ b ∈ q.support, ∀ i, Finsupp.weight (mvPolynomialWittVector_3 p i) b ≤ (l + 10 * g + 10) * p ^ 2 ^ l :=
    fun b hb i => (ht b hb i).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨supportRename p K e (2 ^ l) (l + 10 * g + 10) q, hNeA p K _ _ e _ _ q ht' hq0Aux,
    htwAux p K _ _ e _ _ q hc ht', hvan p K σ ν ρ l y _ _ e η hNatEmbedding q ht' hw hk, ?_⟩
  exact idealSpan_48 p K ⟨(hch p K).2.1, (hch p K).2.2.1, (hch p K).2.2.2⟩ _ e l g _ _ _ q hg (by omega)
    (le_trans hg (by rw [mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)))
    hc ht' hw hbasisAux_3
end Arithmetic.V.SubIffFam
end
section
namespace Arithmetic.V.SubIffFam
/-- 由hcountEquivFin推出PrimeCharPCond_40。 -/
theorem arithAux_81 : PrimeCharPCond_40 :=
  hcountEquivFin hTsubCTotalDegree elimInrFinsupp neZeroIffMvPoly
    aevalEqCard hchartNatAbs
end Arithmetic.V.SubIffFam
end
end
