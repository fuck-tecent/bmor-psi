import Conjectures.Goldbach.AlreadFieldsGeneral.PrimeWeightedDegrees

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

/- P.M47483 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {K : Type} [Field K] [Infinite K]
/-- 汇集S、hOneEq_3等数据。 -/
structure LatticeEvaluation (M : FMS.{0} K) (hM : M.mass = 1) where
  S : Type
  [rk : CRL S]
  hOneEq_3 : totalRank S = 1
  ev : K → S →o M.Sub Unit
  evalEqEval2 : ∀ s x, val (ev s x) = val x
  specMapEq_4 : ∀ s, ev s ⊤ = ⊤
  coeffEqSupp : BoundedLatticeHom (M.Sub Unit) S
  hUEq : ∀ s U, ev s (coeffEqSupp U) = U
  dg : S → ℝ≥0∞
  valEqZero43 : ∀ U, dg (coeffEqSupp U) = 0
  cBd2 : ∀ (x : ℕ → S) (y : S) (c : ℝ≥0∞), Tendsto (fun i => RLat.rkDist (x i) y) atTop (𝓝 0) →
    (∀ i, dg (x i) ≤ c) → dg y ≤ c
  drop : ∀ (x y : S) (T : Finset K),
    dg (x ⊔ y) + dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (ev s x ⊓ ev s y) - val (x ⊓ y)) ≤ dg x + dg y
  push : ∀ φ : M.toSMS.Hom M.toSMS, (∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FMS.rank (M := M) (φ.app ι A) = FMS.rank A) →
    ∃ ψ : BoundedLatticeHom S S, (∀ x, val (ψ x) = val x) ∧ (∀ s x, ev s (ψ x) = φ.app Unit (ev s x)) ∧
      ∀ x, dg (ψ x) ≤ dg x
  hn : ∀ {k : ℕ} (D : BinFm.Data M k), ∃ h : L2F S,
    (∀ s a, ev s (h.step a) = ((D.h hM).fiber (s, 1)).step a) ∧
    ∫⁻ a, dg (h.step a) ≤ ENNReal.ofReal (D.h hM).rHEqSupp ∧
    ∀ (U : Fin k → M.Sub Unit) (c : Fin k → K), (∀ v, D.z v = L2F.ofLatEl (U v)) →
      (∀ v, D.g v = BinFm.toZeroMat (c v : OnePoint K)) → ∀ x, dg x ≠ ∞ →
      ∑ v, val (U v ⊓ ev (c v) x) - (dg x).toReal ≤ cPair (L2F.ofLatEl x) h
/-- 给出CRL的实例。 -/
instance {M : FMS.{0} K} {hM : M.mass = 1} (T : LatticeEvaluation M hM) : CRL T.S := T.rk
namespace LatticeEvaluation
variable {M : FMS.{0} K} {hM : M.mass = 1} (L : LatticeEvaluation M hM)
/-- 由L2F.mapRank构造evalEq_14。 -/
def evalEq_14 (s : K) (ξ : L2F L.S) : M.F := L2F.mapRank (L.ev s) (L.evalEqEval2 s) (L.specMapEq_4 s) ξ
/-- 取stepSub_2为∫⁻ a, L.dg (ξ.step a)。 -/
def stepSub_2 (ξ : L2F L.S) : ℝ≥0∞ := ∫⁻ a, L.dg (ξ.step a)
/-- 改写后证明系数恒等式。 -/
theorem orderMonoEq (U : M.Sub Unit) : val (L.coeffEqSupp U) = val U := by rw [← L.evalEqEval2 0, L.hUEq]
/-- 组合各分量定义constantCoeffEq_2。 -/
def constantCoeffEq_2 (x : M.F) : L2F L.S :=
  L2F.mapRank (⟨L.coeffEqSupp, OrderHomClass.mono L.coeffEqSupp⟩ : M.Sub Unit →o L.S) L.orderMonoEq L.coeffEqSupp.map_top' x
variable {ι : Type} [Fintype ι]
/-- 用幂运算定义subalgebraEnd_2。 -/
def subalgebraEnd_2 (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : L2F L.S) : ℝ :=
  (𝔼 i, dist (z i) (L.evalEq_14 (ν i) ξ) ^ 2) / 2 + ϑ * (L.stepSub_2 ξ).toReal
/-- 由cPair构造matrixEvalEq。 -/
def matrixEvalEq (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : L2F L.S) : ℝ :=
  (𝔼 i, cPair (z i) (L.evalEq_14 (ν i) ξ)) - ϑ * (L.stepSub_2 ξ).toReal
/-- 要求L.stepSub_2不等。 -/
def StepSubSubalgebraEndCond (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : L2F L.S) : Prop :=
  L.stepSub_2 ξ ≠ ∞ ∧ ∀ ζ, L.stepSub_2 ζ ≠ ∞ → L.subalgebraEnd_2 ν ϑ z ξ + dist ζ ξ ^ 2 / 2 ≤ L.subalgebraEnd_2 ν ϑ z ζ
end LatticeEvaluation
end APF.ResGeo
end
end

/- P.M09622 -/
/- 研究高度估计所需的辅助条件。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
namespace APF.ResGeo.ExpectConst
open RMA
variable {L : Type*} [CRL L] {x z : L2F L} {R ϑ : ℝ} {r : ℕ}
/-- 由L2F.constEqTop2推出StepH。 -/
theorem negNonposTransLt (hR : 0 ≤ R) : StepH (0 : L2F L) R :=
  ⟨L2F.constEqTop2 (neg_nonpos.2 hR), fun _ ha => L2F.constEqBot3 (hR.trans_lt ha)⟩
/-- 改写后证明radius的上界。 -/
theorem rBound_6 (hL : totalRank L = 1) (hR : 0 ≤ R) (hx : StepH x R) : radius x ≤ R := by
  have := L2F.powBd60 hx.1 hx.2
  rw [hL, mul_one] at this
  exact (abs_le_of_sq_le_sq' this hR).2
/-- 由matLeMul推出cPair的上界。 -/
theorem mulLeOfLeOneLeftOneBoundLe (hL : totalRank L = 1) (S : L) (x : L2F L) : |cPair (L2F.ofLatEl S) x| ≤ radius x :=
  (matLeMul _ _).trans (mul_le_of_le_one_left (valNN x) (oneBd3 hL S))
/-- 化简后证明x.mom1的上界。 -/
theorem rBd5 (hL : totalRank L = 1) (x : L2F L) : |x.mom1| ≤ radius x := by
  simpa [L2F.topEqConst, L2F.matEqMul] using mulLeOfLeOneLeftOneBoundLe hL ⊤ x
/-- 由多项式不等式推出cPair恒等式。 -/
theorem stepEq_18 (hValuePos_4 : 0 < ϑ) (hz : StepStep z ϑ (r * ϑ)) (u : L2F L) :
    cPair z u = -(r * ϑ) * u.mom1 + ϑ * ∑ v : Fin (2 * r), cPair (L2F.ofLatEl (z.step (((v : ℕ) + 1 - r) * ϑ))) u := by
  have msLeVolume := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 2 * r)
    (a := fun k : ℕ => ((k : ℝ) - r) * ϑ) fun k _ => L2F.intervalGtMat z u _ _
  have iteratedPreimage : ∀ k : ℕ, ∫ a in ((k : ℝ) - r) * ϑ..(((k + 1 : ℕ) : ℝ) - r) * ϑ, cPair (L2F.ofLatEl (z.step a)) u =
      ϑ * cPair (L2F.ofLatEl (z.step (((k : ℝ) + 1 - r) * ϑ))) u := fun k => by
    have le : ((k : ℝ) - r) * ϑ ≤ (((k + 1 : ℕ) : ℝ) - r) * ϑ := by push_cast; nlinarith
    rw [intervalIntegral.integral_congr_ae (g := fun _ => cPair (L2F.ofLatEl (z.step (((k : ℝ) + 1 - r) * ϑ))) u)
      (ae_of_all _ fun a ha => ?_), intervalIntegral.integral_const, smul_eq_mul]
    · push_cast; ring
    rw [Set.uIoc_of_le le] at ha
    have ceil : ⌈a / ϑ⌉ = (k : ℤ) + 1 - r := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ hValuePos_4, div_le_iff₀ hValuePos_4]
      push_cast at ha ⊢
      exact ⟨by linarith [ha.1], ha.2⟩
    rw [hz.1 a, ceil, mul_comm]
    push_cast
    rfl
  rw [L2F.mat60 (by positivity) hz.2.1 hz.2.2, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k : ℕ => ϑ * cPair (L2F.ofLatEl (z.step (((k : ℝ) + 1 - r) * ϑ))) u),
    ← Finset.sum_congr rfl fun k _ => iteratedPreimage k, msLeVolume]
  congr 2 <;> push_cast <;> ring
/-- 清分母后证明StepStep。 -/
theorem inlBound_4 (hValuePos_4 : 0 < ϑ) (hz : StepH z R) (hr : R ≤ r * ϑ) : StepStep (z.discretize ϑ 0 hValuePos_4) ϑ (r * ϑ) := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · simp [mul_div_cancel_left₀ _ hValuePos_4.ne']
  · have : -(r * ϑ) / ϑ = ((-r : ℤ) : ℝ) := by push_cast; field_simp
    rw [L2F.inlEqStep, sub_zero, this, Int.ceil_intCast, eq_top_iff, ← hz.1]
    exact z.anti (by push_cast; linarith)
  · refine hz.2 _ ?_
    have := Int.le_ceil (a / ϑ)
    rw [div_le_iff₀ hValuePos_4] at this
    rw [sub_zero]
    linarith
end APF.ResGeo.ExpectConst
end

/- P.M26905 -/
/- 通过有界滤过及其积分估计几何量。 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA L2F
namespace StepH
variable {L : Type*} [CRL L] {x y : L2F L} {R R' : ℝ}
/-- 由top_le_iff.1推出x.step恒等式。 -/
theorem stepEqTop_2 (h : StepH x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ := top_le_iff.1 (h.1 ▸ x.anti ha)
/-- 由h.stepEqTop_2推出StepH。 -/
theorem negLeNegTransLt (h : StepH x R) (hR : R ≤ R') : StepH x R' :=
  ⟨h.stepEqTop_2 (neg_le_neg hR), fun a ha => h.2 a (hR.trans_lt ha)⟩
/-- 用反证法证明该量非负。 -/
theorem valNonneg3 (h : StepH x R) (hm : totalRank L = 1) : 0 ≤ R := by
  by_contra! hR
  have h₁ : (⊤ : L) = ⊥ := h.1.symm.trans (h.2 (-R) (by linarith))
  rw [totalRank, h₁, CRL.val_bot] at hm
  exact zero_ne_one hm
/-- 由线性关系推出StepH。 -/
theorem inlLeDist (A : ℝ≥0) (x : L2F L) : StepH (x.truncate A) A :=
  ⟨by simp [stepE], fun a ha => by
    have : ¬ a ≤ -(A : ℝ) := by linarith [A.coe_nonneg]
    simp [stepE, this, ha.not_ge]⟩
/-- 由线性关系推出StepH。 -/
theorem eqTopIffLeIInf (hx : StepH x R) (hy : StepH y R) : StepH ((APF.RMA.box (x) (y))) (2 * R) := by
  refine ⟨?_, fun c hc => ?_⟩
  · rw [stepEqIcc, eq_top_iff]
    refine le_iInf₂ fun c' hc' => le_iSup_of_le (-R) ?_
    rw [hx.1, hy.stepEqTop_2 (by linarith [mem_Iio.1 hc']), inf_idem]
  · obtain ⟨c', h₁, h₂⟩ := exists_between hc
    rw [stepEqIcc, eq_bot_iff]
    refine iInf₂_le_of_le c' h₂ (iSup_le fun a => ?_)
    rcases lt_or_ge R a with h | h
    · rw [hx.2 a h, bot_inf_eq]
    · rw [hy.2 (c' - a) (by linarith), inf_bot_eq]
/-- 改写后证明乘积的上界。 -/
private theorem aLeAdd_3 {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ 0 + δ * ⌈(a - 0) / δ⌉ := by
  rw [zero_add, sub_zero, mul_comm, ← div_le_iff₀ hδ]
  exact Int.le_ceil _
/-- 由x.anti推出x.discretize的上界。 -/
theorem stepBoundAux_7 {δ : ℝ} (hδ : 0 < δ) (x : L2F L) (a : ℝ) :
    (x.discretize δ 0 hδ).step a ≤ x.step a := x.anti (aLeAdd_3 hδ a)
/-- 由线性关系推出StepH。 -/
theorem discretize (h : StepH x R) {δ : ℝ} (hδ : 0 < δ) : StepH (x.discretize δ 0 hδ) (R + δ) := by
  refine ⟨h.stepEqTop_2 ?_, fun a ha => le_bot_iff.1 ((stepBoundAux_7 hδ x a).trans (h.2 a (by linarith)).le)⟩
  have h₁ := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((-(R + δ) - 0) / δ)) hδ
  rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at h₁
  linarith
/-- 由线性关系推出range。 -/
theorem rangeInlBound_2 (h : StepH x R) {δ : ℝ} (hδ : 0 < δ) : (range (x.discretize δ 0 hδ).step).Finite := by
  refine ((((finite_Icc ⌈-R / δ⌉ ⌊R / δ⌋).image fun k : ℤ => x.step (0 + δ * k)).insert ⊤).insert ⊥).subset ?_
  rintro _ ⟨a, rfl⟩
  rw [inlEqStep]
  generalize ⌈(a - 0) / δ⌉ = k
  rcases lt_or_ge k ⌈-R / δ⌉ with h₁ | h₁
  · rw [Int.lt_ceil, lt_div_iff₀ hδ] at h₁
    exact .inr (.inl (h.stepEqTop_2 (by linarith)))
  rcases lt_or_ge ⌊R / δ⌋ k with h₂ | h₂
  · rw [Int.floor_lt, div_lt_iff₀ hδ] at h₂
    exact .inl (h.2 _ (by linarith))
  exact .inr (.inr ⟨k, ⟨h₁, h₂⟩, rfl⟩)
/-- 整理多项式得cPair恒等式。 -/
theorem matEqRange2 (h : StepH x R) (hR : 0 ≤ R) (S : L) :
    cPair x (ofLatEl S) = (∫ a in -R..R, val (x.step a ⊓ S)) - R * val S := by
  simp only [mat60 hR h.1 h.2, matIdEq, mat29]
  ring
end StepH
variable {L : Type*} [CRL L]
/-- 由x.anti推出IntervalIntegrable。 -/
theorem intervalIntegrableGtStep (x : L2F L) (S : L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c ⊓ S)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => RLat.strictMonotoneLe (inf_le_inf_right S (x.anti h))
/-- 由x.anti推出IntervalIntegrable。 -/
theorem intervalIntegrableGtStep_2 (x : L2F L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => RLat.strictMonotoneLe (x.anti h)
/-- 改写后证明APF.RMA.box的上界。 -/
theorem stepBoundAux_32 {x x' y y' : L2F L} (hx : ∀ a, x.step a ≤ x'.step a) (hy : ∀ a, y.step a ≤ y'.step a) (c : ℝ) :
    ((APF.RMA.box (x) (y))).step c ≤ ((APF.RMA.box (x') (y'))).step c := by
  rw [stepEqIcc, stepEqIcc]
  exact iInf₂_mono fun _ _ => iSup_mono fun a => inf_le_inf (hx _) (hy _)
/-- 由线性关系推出积分的上界。 -/
theorem stepLeDist_2 {x y : L2F L} {R : ℝ} (hm : totalRank L = 1) (hR : 0 ≤ R) (hx : StepH x R)
    (hy : StepH y R) : ∫ a in -R..R, (val (y.step a) - val (x.step a)) ≤ dist y x := by
  have h := matLeDist (ofLatEl (⊤ : L)) y x
  have hn : radius (ofLatEl (⊤ : L)) = 1 := by
    rw [← sq_eq_sq₀ (valNN _) zero_le_one, pow5, one_pow, ← hm, totalRank]
  rw [hn, one_mul, matE _ y, matE _ x, hx.matEqRange2 hR, hy.matEqRange2 hR] at h
  simp only [inf_top_eq] at h
  rw [intervalIntegral.integral_sub (intervalIntegrableGtStep_2 y _ _) (intervalIntegrableGtStep_2 x _ _)]
  linarith
/-- 沿滤子验证Tendsto。 -/
theorem tendstoGeTop (x : L2F L) : Tendsto (fun n : ℕ => x.truncate n) atTop (𝓝 x) := by
  have hsq : Tendsto (fun n : ℕ => ∫ a, (max (|a| - (n : ℝ≥0)) 0) ^ 2 ∂x.rankMes) atTop (𝓝 (∫ _, (0 : ℝ) ∂x.rankMes)) := by
    refine tendsto_integral_of_dominated_convergence (fun a => a ^ 2) (fun n => by fun_prop)
      (memLpA x).integrable_sq (fun n => ae_of_all _ fun a => ?_) (ae_of_all _ fun a => ?_)
    · rw [Real.norm_eq_abs, abs_sq, ← sq_abs a]
      exact pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ (NNReal.coe_nonneg _)) (abs_nonneg a)) 2
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
      rw [NNReal.coe_natCast, max_eq_right (sub_nonpos.2 hn)]
      simp
  simp only [← distEqMax, integral_zero] at hsq
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [dist_comm] using hsq.sqrt
/-- 由cPair推出Continuous。 -/
theorem continuousMatrix_3 {X : Type*} [MetricSpace X] [RMA X] (x : X) : Continuous (cPair x) := by
  unfold cPair radius
  fun_prop
/-- 改写后证明x.truncate恒等式。 -/
private theorem stepEq_99 (x : L2F L) {A : ℝ≥0} {a : ℝ} (h : |a| < A) : (x.truncate A).step a = x.step a := by
  rw [abs_lt] at h
  rw [stepE, ite_eq_right h.1.not_ge, ite_eq_left h.2.le]
/-- 改写后证明积分恒等式。 -/
private theorem stepEq_101 (y : L2F L) {l a : ℝ} (h : l ≤ a) :
    ∫ c in l..a, val (y.step c ⊓ y.step a) = (a - l) * val (y.step a) := by
  rw [intervalIntegral.integral_congr (g := fun _ => val (y.step a)) fun c hc => ?_]
  · simp
  · rw [uIcc_of_le h] at hc
    simp only [inf_eq_right.2 (y.anti hc.2)]
/-- 由线性关系推出乘积的上界。 -/
theorem stepLeMatrix (x : L2F L) (a : ℝ) : a * val (x.step a) ≤ cPair (ofLatEl (x.step a)) x := by
  refine ge_of_tendsto (((continuousMatrix_3 _).tendsto x).comp (tendstoGeTop x)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|] with n hn
  have ha := abs_lt.1 hn
  set y := x.truncate n
  have hy : StepH y n := stepH2 n x
  have e : x.step a = y.step a := (stepEq_99 x (by simpa using hn)).symm
  have h₁ := stepEq_101 y ha.1.le
  have h₂ : 0 ≤ ∫ c in a..n, val (y.step c ⊓ y.step a) :=
    intervalIntegral.integral_nonneg ha.2.le fun _ _ => padicNonneg _
  rw [Function.comp, matE, e, hy.matEqRange2 n.cast_nonneg, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrableGtStep y _ _ a) (intervalIntegrableGtStep y _ a _)]
  linarith
/-- 由线性关系推出差的上界。 -/
theorem matrixLeStep (x : L2F L) (a : ℝ) :
    cPair (ofLatEl ⊤) x - cPair (ofLatEl (x.step a)) x ≤ a * (totalRank L - val (x.step a)) := by
  refine le_of_tendsto ((((continuousMatrix_3 _).sub (continuousMatrix_3 _)).tendsto x).comp (tendstoGeTop x)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|] with n hn
  have ha := abs_lt.1 hn
  set y := x.truncate n
  have hy : StepH y n := stepH2 n x
  have e : x.step a = y.step a := (stepEq_99 x (by simpa using hn)).symm
  have h₁ := stepEq_101 y ha.1.le
  have h₂ : ∫ c in a..n, val (y.step c ⊓ y.step a) = ∫ c in a..n, val (y.step c ⊓ ⊤) := by
    refine intervalIntegral.integral_congr fun c hc => ?_
    rw [uIcc_of_le ha.2.le] at hc
    simp only [inf_eq_left.2 (y.anti hc.1), inf_top_eq]
  have h₃ : ∫ c in -(n : ℝ)..a, val (y.step c ⊓ ⊤) ≤ (a + n) * totalRank L := by
    simpa using intervalIntegral.integral_mono_on ha.1.le (intervalIntegrableGtStep y ⊤ _ _)
      (intervalIntegrable_const (c := totalRank L)) fun _ _ => leTopNonnegLe _
  rw [Function.comp, Pi.sub_apply, matE, matE _ y, e, hy.matEqRange2 n.cast_nonneg, hy.matEqRange2 n.cast_nonneg,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrableGtStep y ⊤ _ a) (intervalIntegrableGtStep y ⊤ a _),
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrableGtStep y (y.step a) _ a) (intervalIntegrableGtStep y (y.step a) a _)]
  change _ - n * totalRank L - _ ≤ _
  linarith
end APF.ResGeo
namespace APF.ResGeo
export APF.ResGeo.StepH (stepBoundAux_7)
end APF.ResGeo
end
end

/- P.M57165 -/
/- 通过有界滤过及其积分估计几何量。 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA L2F RLat
variable {L : Type*} [CRL L]
/-- 汇集bot、top等数据。 -/
structure BotTopRankBoundIntegralEqIntegral (D : L → ℝ≥0∞) : Prop where
  bot : D ⊥ = 0
  top : D ⊤ = 0
  sub : ∀ x y, D (x ⊔ y) + D (x ⊓ y) ≤ D x + D y
  rankBd2 : ∀ (x : ℕ → L) (y : L) (c : ℝ≥0∞), Tendsto (fun i => rkDist (x i) y) atTop (𝓝 0) → (∀ i, D (x i) ≤ c) → D y ≤ c
/-- 汇集bot、top等数据。 -/
structure BotTopEvalBoundIntegralEqIntegral (N : ℝ) (f : L → ℝ) : Prop where
  bot : f ⊥ = 0
  top : f ⊤ = 0
  sub : ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y
  evalBd : ∀ x y, f x - f y ≤ N * rkDist x y
namespace BotTopEvalBoundIntegralEqIntegral
variable {N : ℝ} {f : L → ℝ} {x y : L2F L} {R : ℝ}
/-- 由线性关系推出Antitone。 -/
private theorem antitoneGtStep_2 (hf : BotTopEvalBoundIntegralEqIntegral N f) (x : L2F L) : Antitone fun a => f (x.step a) + N * val (x.step a) := by
  intro a b hab
  have h := hf.evalBd (x.step b) (x.step a)
  rw [subE3 (x.anti hab)] at h
  dsimp only
  linarith
/-- 由x.anti推出Antitone。 -/
private theorem antitoneGtStep_4 (x : L2F L) : Antitone fun a => val (x.step a) := fun _ _ h =>
  RLat.strictMonotoneLe (x.anti h)
/-- 化简后证明Measurable。 -/
theorem msGtStep (hf : BotTopEvalBoundIntegralEqIntegral N f) (x : L2F L) : Measurable fun a => f (x.step a) := by
  simpa using (hf.antitoneGtStep_2 x).measurable.fun_sub ((antitoneGtStep_4 x).measurable.const_mul N)
/-- 化简后证明IntervalIntegrable。 -/
theorem intervalIntegrableGtStep_3 (hf : BotTopEvalBoundIntegralEqIntegral N f) (x : L2F L) (a b : ℝ) :
    IntervalIntegrable (fun c => f (x.step c)) volume a b := by
  simpa using (hf.antitoneGtStep_2 x).intervalIntegrable.sub ((intervalIntegrableGtStep_2 x a b).const_mul N)
/-- 化简后证明Function.support的包含关系。 -/
theorem supportSubsetIoc_2 (hf : BotTopEvalBoundIntegralEqIntegral N f) (hx : StepH x R) : (Function.support fun a => f (x.step a)) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp only [hx.stepEqTop_2 h, hf.top]
  · simp only [hx.2 a h, hf.bot]
/-- 由hx推出Integrable。 -/
theorem intgGtStep4 (hf : BotTopEvalBoundIntegralEqIntegral N f) (hx : StepH x R) : Integrable fun a => f (x.step a) :=
  (integrableOn_iff_integrable_of_support_subset (hf.supportSubsetIoc_2 hx)).1 (hf.intervalIntegrableGtStep_3 x (-R) R).1
/-- 改写后证明integratedDeg恒等式。 -/
private theorem ioiDegEqStep_2 (hf : BotTopEvalBoundIntegralEqIntegral N f) (hx : StepH x R) :
    integratedDeg (fun S => -f S) x = -∫ a, f (x.step a) := by
  simp only [integratedDeg, hf.top, neg_zero, sub_zero, integral_neg]
  rw [← neg_add, add_comm, intervalIntegral.integral_Iic_add_Ioi (hf.intgGtStep4 hx).integrableOn
    (hf.intgGtStep4 hx).integrableOn]
/-- 由线性关系推出积分的上界。 -/
private theorem stepDist (hf : BotTopEvalBoundIntegralEqIntegral N f) (hN : 0 ≤ N) (hm : totalRank L = 1) (hx : StepH x R)
    (hy : StepH y R) (h : ∀ a, x.step a ≤ y.step a) :
    |(∫ a, f (x.step a)) - ∫ a, f (y.step a)| ≤ N * dist y x := by
  have hR : -R ≤ R := by linarith [hx.valNonneg3 hm]
  have hi := (intervalIntegrableGtStep_2 y (-R) R).sub (intervalIntegrableGtStep_2 x (-R) R)
  rw [← intervalIntegral.integral_eq_integral_of_support_subset (hf.supportSubsetIoc_2 hx),
    ← intervalIntegral.integral_eq_integral_of_support_subset (hf.supportSubsetIoc_2 hy),
    ← intervalIntegral.integral_sub (hf.intervalIntegrableGtStep_3 x _ _) (hf.intervalIntegrableGtStep_3 y _ _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (stepLeDist_2 hm (hx.valNonneg3 hm) hx hy) hN)
  rw [← intervalIntegral.integral_const_mul, ← Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le hR (ae_of_all _ fun a _ => ?_) (hi.const_mul N)
  have h₁ := hf.evalBd (x.step a) (y.step a)
  have h₂ := hf.evalBd (y.step a) (x.step a)
  rw [supInfCommEq] at h₂
  rw [subE3 (h a)] at h₁ h₂
  exact abs_le.2 ⟨by linarith, h₁⟩
/-- 由多项式不等式推出积分的上界。 -/
theorem stepBoundAux_55 (hf : BotTopEvalBoundIntegralEqIntegral N f) (hN : 0 ≤ N) (hm : totalRank L = 1) (hx : StepH x R) (hy : StepH y R) :
    ∫ a, f (((APF.RMA.box (x) (y))).step a) ≤ (∫ a, f (x.step a)) + ∫ a, f (y.step a) := by
  have hR := hx.valNonneg3 hm
  have key : ∀ δ > 0, ∫ a, f (((APF.RMA.box (x) (y))).step a) ≤ (∫ a, f (x.step a)) + (∫ a, f (y.step a)) + 4 * N * δ := by
    intro δ hδ
    have hx' := hx.discretize hδ
    have hy' := hy.discretize hδ
    have fin := ioiDegBound_3 (fun S => -f S) (by simp [hf.bot]) (fun a b => by linarith [hf.sub a b])
      (hx.rangeInlBound_2 hδ) (hy.rangeInlBound_2 hδ)
    rw [hf.ioiDegEqStep_2 hx', hf.ioiDegEqStep_2 hy', hf.ioiDegEqStep_2 (hx'.eqTopIffLeIInf hy')] at fin
    have derivationRatFunc_2 : dist x (x.discretize δ 0 hδ) ≤ δ := by simpa [hm] using distLeMul (θ := 0) hδ x
    have valueEqZero_14 : dist y (y.discretize δ 0 hδ) ≤ δ := by simpa [hm] using distLeMul (θ := 0) hδ y
    have dbCore := (distBd x y _ _).trans (add_le_add derivationRatFunc_2 valueEqZero_14)
    have ex := hf.stepDist hN hm hx' (hx.negLeNegTransLt (by linarith)) (stepBoundAux_7 hδ x)
    have eyA := hf.stepDist hN hm hy' (hy.negLeNegTransLt (by linarith)) (stepBoundAux_7 hδ y)
    have evalIdentity := hf.stepDist hN hm (hx'.eqTopIffLeIInf hy') ((hx.eqTopIffLeIInf hy).negLeNegTransLt (by linarith))
      (stepBoundAux_32 (stepBoundAux_7 hδ x) (stepBoundAux_7 hδ y))
    linarith [(abs_le.1 ex).2, (abs_le.1 eyA).2, (abs_le.1 evalIdentity).1, mul_le_mul_of_nonneg_left derivationRatFunc_2 hN,
      mul_le_mul_of_nonneg_left valueEqZero_14 hN, mul_le_mul_of_nonneg_left dbCore hN]
  refine le_of_forall_pos_le_add fun ε hε => (key (ε / (4 * N + 1)) (by positivity)).trans ?_
  gcongr
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith
end BotTopEvalBoundIntegralEqIntegral
/-- 用下确界定义eNNRealOfReal。 -/
def eNNRealOfReal (D : L → ℝ≥0∞) (N : ℕ) (x : L) : ℝ≥0∞ := ⨅ y, D y + ENNReal.ofReal (N * rkDist x y)
/-- 化简后证明eNNRealOfReal的上界。 -/
theorem iInfLeOfLeLe (D : L → ℝ≥0∞) (N : ℕ) (x : L) : eNNRealOfReal D N x ≤ D x :=
  iInf_le_of_le x (by simp [valEqZero30])
/-- 借助单调性证明Monotone。 -/
theorem monotoneGt_3 (D : L → ℝ≥0∞) (x : L) : Monotone fun N => eNNRealOfReal D N x := fun _ _ h =>
  iInf_mono fun y => by gcongr; exact valNonneg157 x y
/-- 由ofReal_add推出乘积恒等式。 -/
private theorem eNNRealEq_16 (N : ℕ) (x y x' y' : L) : ENNReal.ofReal (N * rkDist x y + N * rkDist x' y') =
    ENNReal.ofReal (N * rkDist x y) + ENNReal.ofReal (N * rkDist x' y') :=
  ENNReal.ofReal_add (mul_nonneg N.cast_nonneg (valNonneg157 _ _)) (mul_nonneg N.cast_nonneg (valNonneg157 _ _))
/-- 借助单调性证明eNNRealOfReal的上界。 -/
theorem eNNRealBound_12 (D : L → ℝ≥0∞) (N : ℕ) (x x' : L) :
    eNNRealOfReal D N x ≤ eNNRealOfReal D N x' + ENNReal.ofReal (N * rkDist x x') := by
  rw [eNNRealOfReal, eNNRealOfReal, ENNReal.iInf_add]
  refine iInf_mono fun y => ?_
  rw [add_assoc, ← eNNRealEq_16, ← mul_add, add_comm (rkDist x' y)]
  gcongr
  exact relBd4 x x' y
namespace BotTopRankBoundIntegralEqIntegral
variable {D : L → ℝ≥0∞}
/-- 改写后证明eNNRealOfReal不等。 -/
theorem neTopOfLeNeTopBotNe (hD : BotTopRankBoundIntegralEqIntegral D) (N : ℕ) (x : L) : eNNRealOfReal D N x ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [hD.bot, zero_add]; exact ENNReal.ofReal_ne_top)
    (iInf_le (fun y => D y + ENNReal.ofReal (N * rkDist x y)) ⊥)
/-- 改写后证明交的上界。 -/
private theorem addBound_343 (hD : BotTopRankBoundIntegralEqIntegral D) (N : ℕ) (x x' : L) :
    eNNRealOfReal D N (x ⊔ x') + eNNRealOfReal D N (x ⊓ x') ≤ eNNRealOfReal D N x + eNNRealOfReal D N x' := by
  refine ENNReal.le_iInf_add_iInf fun y y' => ?_
  refine (add_le_add (iInf_le _ (y ⊔ y')) (iInf_le _ (y ⊓ y'))).trans ?_
  rw [add_add_add_comm, add_add_add_comm (D y), ← eNNRealEq_16, ← eNNRealEq_16, ← mul_add, ← mul_add]
  exact add_le_add (hD.sub y y') (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (addBd35 x y x' y') N.cast_nonneg))
/-- 由线性关系推出eNNRealOfReal。 -/
theorem toRealGt (hD : BotTopRankBoundIntegralEqIntegral D) (N : ℕ) : BotTopEvalBoundIntegralEqIntegral N fun x => (eNNRealOfReal D N x).toReal where
  bot := by rw [le_zero_iff.1 ((iInfLeOfLeLe D N ⊥).trans hD.bot.le), ENNReal.toReal_zero]
  top := by rw [le_zero_iff.1 ((iInfLeOfLeLe D N ⊤).trans hD.top.le), ENNReal.toReal_zero]
  sub x y := by
    rw [← ENNReal.toReal_add (hD.neTopOfLeNeTopBotNe N _) (hD.neTopOfLeNeTopBotNe N _),
      ← ENNReal.toReal_add (hD.neTopOfLeNeTopBotNe N _) (hD.neTopOfLeNeTopBotNe N _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD.neTopOfLeNeTopBotNe N _, hD.neTopOfLeNeTopBotNe N _⟩) (hD.addBound_343 N x y)
  evalBd x y := by
    have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hD.neTopOfLeNeTopBotNe N _, ENNReal.ofReal_ne_top⟩)
      (eNNRealBound_12 D N x y)
    rw [ENNReal.toReal_add (hD.neTopOfLeNeTopBotNe N _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (mul_nonneg N.cast_nonneg (valNonneg157 _ _))] at h
    linarith
/-- 沿滤子验证上确界恒等式。 -/
theorem leAntisymmISupLeEq (hD : BotTopRankBoundIntegralEqIntegral D) (x : L) : ⨆ N, eNNRealOfReal D N x = D x := by
  refine le_antisymm (iSup_le fun N => iInfLeOfLeLe D N x) (le_of_forall_gt_imp_ge_of_dense fun c hc => ?_)
  rcases eq_or_ne c ∞ with rfl | hc'
  · exact le_top
  choose y hy using fun N => iInf_lt_iff.1 ((le_iSup (fun N => eNNRealOfReal D N x) N).trans_lt hc)
  refine hD.rankBd2 y x c ?_ fun N => le_self_add.trans (hy N).le
  refine squeeze_zero' (Eventually.of_forall fun N => valNonneg157 _ _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat c.toReal)
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [le_div_iff₀ (Nat.cast_pos.2 hN), mul_comm, supInfCommEq]
  exact (ENNReal.ofReal_le_iff_le_toReal hc').1 (le_add_self.trans (hy N).le)
/-- 化简后证明Measurable。 -/
private theorem measurableGtStep_5 (hD : BotTopRankBoundIntegralEqIntegral D) (N : ℕ) (x : L2F L) :
    Measurable fun a => eNNRealOfReal D N (x.step a) := by
  simpa [ENNReal.ofReal_toReal (hD.neTopOfLeNeTopBotNe N _)] using ((hD.toRealGt N).msGtStep x).ennreal_ofReal
/-- 化简后证明Measurable。 -/
theorem msGtStep (hD : BotTopRankBoundIntegralEqIntegral D) (x : L2F L) : Measurable fun a => D (x.step a) := by
  simpa [hD.leAntisymmISupLeEq] using Measurable.iSup fun N => hD.measurableGtStep_5 N x
/-- 改写后证明积分恒等式。 -/
private theorem stepEqENNReal (hD : BotTopRankBoundIntegralEqIntegral D) (N : ℕ) {x : L2F L} {R : ℝ} (hx : StepH x R) :
    ∫⁻ a, eNNRealOfReal D N (x.step a) = ENNReal.ofReal (∫ a, (eNNRealOfReal D N (x.step a)).toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((hD.toRealGt N).intgGtStep4 hx)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (hD.neTopOfLeNeTopBotNe N _)]
/-- 改写后证明积分的上界。 -/
theorem stepBoundAux_24 (hD : BotTopRankBoundIntegralEqIntegral D) (hm : totalRank L = 1) {x y : L2F L} {R : ℝ} (hx : StepH x R)
    (hy : StepH y R) : ∫⁻ a, D (((APF.RMA.box (x) (y))).step a) ≤ (∫⁻ a, D (x.step a)) + ∫⁻ a, D (y.step a) := by
  have sup : ∫⁻ a, D (((APF.RMA.box (x) (y))).step a) = ⨆ N, ∫⁻ a, eNNRealOfReal D N (((APF.RMA.box (x) (y))).step a) := by
    rw [← lintegral_iSup (fun N => hD.measurableGtStep_5 N _) fun _ _ h a => monotoneGt_3 D _ h]
    simp only [hD.leAntisymmISupLeEq]
  rw [sup]
  refine iSup_le fun N => le_trans ?_
    (add_le_add (lintegral_mono fun a => iInfLeOfLeLe D N _) (lintegral_mono fun a => iInfLeOfLeLe D N _))
  rw [hD.stepEqENNReal N hx, hD.stepEqENNReal N hy, hD.stepEqENNReal N (hx.eqTopIffLeIInf hy)]
  exact (ENNReal.ofReal_le_ofReal ((hD.toRealGt N).stepBoundAux_55 N.cast_nonneg hm hx hy)).trans
    ENNReal.ofReal_add_le
end BotTopRankBoundIntegralEqIntegral
end APF.ResGeo
end
end

/- P.M15594 -/
/- 通过有界滤过及其积分估计几何量。 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA L2F RLat
variable {L : Type*} [CRL L]
/-- 汇集bot、abs_le等数据。 -/
structure BotAbsLeIioInsertData (R : ℝ) (g : L → ℝ) : Prop where
  bot : g ⊥ = 0
  difference_le : ∀ {V W}, V ≤ W → |g W - g V| ≤ R * (val W - val V)
/-- 由线性关系推出cPair。 -/
theorem StepH.botBotGt {z : L2F L} {R : ℝ} (hz : StepH z R) (hR : 0 ≤ R) : BotAbsLeIioInsertData R fun V => cPair z (ofLatEl V) where
  bot := by simp [hz.matEqRange2 hR, CRL.val_bot]
  difference_le {V W} h := by
    have hR' : -R ≤ R := by linarith
    have hi := (intervalIntegrableGtStep z W (-R) R).sub (intervalIntegrableGtStep z V (-R) R)
    have h₁ : 0 ≤ ∫ a in -R..R, (val (z.step a ⊓ W) - val (z.step a ⊓ V)) :=
      intervalIntegral.integral_nonneg hR' fun a _ => sub_nonneg.2 (RLat.strictMonotoneLe (inf_le_inf_left _ h))
    have h₂ := intervalIntegral.integral_mono_on hR' hi (intervalIntegrable_const (c := val W - val V))
      fun a _ => subLeAdd (z.step a) h
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
    rw [intervalIntegral.integral_sub (intervalIntegrableGtStep z W _ _)
      (intervalIntegrableGtStep z V _ _)] at h₁ h₂
    rw [hz.matEqRange2 hR, hz.matEqRange2 hR, abs_le]
    constructor <;> linarith
namespace BotAbsLeIioInsertData
variable {R : ℝ} {g : L → ℝ}
/-- 由线性关系推出差的上界。 -/
theorem subLeMul (hg : BotAbsLeIioInsertData R g) (V W : L) : |g V - g W| ≤ R * rkDist V W := by
  have h₁ := abs_le.1 (hg.difference_le (inf_le_left : V ⊓ W ≤ V))
  have h₂ := abs_le.1 (hg.difference_le (inf_le_right : V ⊓ W ≤ W))
  rw [add27, abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
/-- 由val构造polyMvP2。 -/
private def polyMvP2 (R : ℝ) (g : L → ℝ) (V S : L) : ℝ := 2 * R * val (V ⊓ S) - R * val S - g S
/-- 由线性关系推出polyMvP2的上界。 -/
private theorem infEqRightRootLe (hg : BotAbsLeIioInsertData R g) {V S T : L} (hST : S ≤ T) (hT : T ≤ V) :
    polyMvP2 R g V S ≤ polyMvP2 R g V T := by
  rw [polyMvP2, polyMvP2, inf_eq_right.2 hT, inf_eq_right.2 (hST.trans hT)]
  linarith [(abs_le.1 (hg.difference_le hST)).2]
/-- 由线性关系推出polyMvP2的上界。 -/
private theorem infEqLeftRootLe (hg : BotAbsLeIioInsertData R g) {V S T : L} (hST : S ≤ T) (hS : V ≤ S) :
    polyMvP2 R g V T ≤ polyMvP2 R g V S := by
  rw [polyMvP2, polyMvP2, inf_eq_left.2 hS, inf_eq_left.2 (hS.trans hST)]
  linarith [(abs_le.1 (hg.difference_le hST)).1]
/-- 化简后证明polyMvP2为零。 -/
private theorem botEqZero_4 (hg : BotAbsLeIioInsertData R g) (V : L) : polyMvP2 R g V ⊥ = 0 := by
  simp [polyMvP2, hg.bot, CRL.val_bot]
/-- 分情形证明所需的V存在。 -/
private theorem sumGe (hg : BotAbsLeIioInsertData R g) {n : ℕ} {S : Fin n → L} (hS : Antitone S) (w : Fin n → ℝ≥0) (c : ℝ≥0) :
    ∃ V, c * polyMvP2 R g V ⊤ ≤ ∑ i, w i * polyMvP2 R g V (S i) := by
  by_cases h : ∃ k, (c : ℝ) ≤ ∑ i ∈ Finset.Iic k, (w i : ℝ)
  · obtain ⟨k, hk, hminAux⟩ := (wellFounded_lt (α := Fin n)).has_min {k | (c : ℝ) ≤ ∑ i ∈ Finset.Iic k, (w i : ℝ)} h
    have low : ∑ i ∈ Finset.Iio k, (w i : ℝ) ≤ c := by
      rcases (Finset.Iio k).eq_empty_or_nonempty with e | ne
      · simp [e]
      · obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image _ id ne
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_Iic.2 (hmax i hi))
          fun i _ _ => (w i).coe_nonneg) (le_of_not_ge fun hc => hminAux m hc (Finset.mem_Iio.1 hm))
    have nonneg : ∀ i, k ≤ i → 0 ≤ polyMvP2 R g (S k) (S i) := fun i hi =>
      (hg.botEqZero_4 (S k)).ge.trans (hg.infEqRightRootLe bot_le (hS hi))
    have top_le : ∀ i, i ≤ k → polyMvP2 R g (S k) ⊤ ≤ polyMvP2 R g (S k) (S i) := fun i hi =>
      hg.infEqLeftRootLe le_top (hS hi)
    rw [mem_ofPred_eq, ← Finset.Iio_insert, Finset.sum_insert (by simp)] at hk
    refine ⟨S k, le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.Iic k))
      fun i _ hi => mul_nonneg (w i).coe_nonneg (nonneg i (le_of_not_ge (by simpa using hi))))⟩
    have h₁ : (∑ i ∈ Finset.Iio k, (w i : ℝ)) * polyMvP2 R g (S k) ⊤ ≤
        ∑ i ∈ Finset.Iio k, w i * polyMvP2 R g (S k) (S i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (top_le i (Finset.mem_Iio.1 hi).le) (w i).coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (top_le k le_rfl) (sub_nonneg.2 low)
    have h₃ := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.2 hk) (nonneg k le_rfl)
    rw [← Finset.Iio_insert, Finset.sum_insert (by simp)]
    linarith
  · have hsum : ∑ i, (w i : ℝ) ≤ c := by
      rcases n with _ | n
      · simp
      · simpa using le_of_not_ge fun hc => h ⟨⊤, hc⟩
    have nonpos : polyMvP2 R g ⊥ ⊤ ≤ 0 := (hg.infEqLeftRootLe le_top le_rfl).trans (hg.botEqZero_4 ⊥).le
    refine ⟨⊥, (mul_le_mul_of_nonpos_right hsum nonpos).trans ?_⟩
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg.infEqLeftRootLe le_top bot_le) (w i).coe_nonneg
/-- 由线性关系推出和式的上界。 -/
theorem bound (hg : BotAbsLeIioInsertData R g) (hR : 0 ≤ R) (hm : totalRank L = 1) {n : ℕ} {S : Fin n → L} (hS : Antitone S)
    (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : L2F L) (hx : ∀ z, cPair z x = ∑ i, w i * cPair z (ofLatEl (S i)) - c * z.mom1) :
    ∑ i, w i * g (S i) - c * g ⊤ ≤ 3 * R * radius x := by
  obtain ⟨V, hV⟩ := hg.sumGe hS w c
  have valLePow : ∀ U : L, |cPair (ofLatEl U) x| ≤ radius x := fun U => by
    refine (matLeMul _ _).trans (mul_le_of_le_one_left (valNN x) ?_)
    rw [← sq_le_one_iff₀ (valNN _), pow5, ← hm]
    exact leTopNonnegLe U
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.1 (valLePow V)).2 hR
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.1 (valLePow ⊤)).1 hR
  simp only [hx, mat29, matIdEq, top_inf_eq, mul_sub, Finset.mul_sum] at h₁ h₂
  simp only [polyMvP2, inf_top_eq, mul_sub, Finset.sum_sub_distrib] at hV
  have e₁ : ∑ i, (w i : ℝ) * (2 * R * val (V ⊓ S i)) = 2 * ∑ i, R * (w i * val (V ⊓ S i)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have e₂ : ∑ i, (w i : ℝ) * (R * val (S i)) = ∑ i, R * (w i * val (S i)) :=
    Finset.sum_congr rfl fun i _ => by ring
  linarith
/-- 由线性关系推出StepH。 -/
theorem eqTopIffLeIInf_2 (hg : BotAbsLeIioInsertData R g) {h : L2F L} (htop : g ⊤ ≤ cPair (ofLatEl ⊤) h)
    (hstepA : ∀ a, cPair (ofLatEl (h.step a)) h ≤ g (h.step a)) : StepH h R := by
  refine ⟨?_, fun a ha => CRL.aEqBot2 ?_⟩
  · rw [h.left, eq_top_iff]
    refine le_iInf₂ fun a ha => (CRL.aEqTop2 ?_).ge
    have h₁ := matrixLeStep h a
    have h₂ := (abs_le.1 (hg.difference_le (le_top : h.step a ≤ ⊤))).1
    have h₃ : 0 ≤ (a + R) * (totalRank L - val (h.step a)) := by
      rw [totalRank] at *
      linarith [hstepA a]
    exact sub_nonpos.1 (nonpos_of_mul_nonneg_right h₃ (by linarith [mem_Iio.1 ha]))
  · have h₁ := stepLeMatrix h a
    have h₂ := (abs_le.1 (hg.difference_le (bot_le : ⊥ ≤ h.step a))).2
    rw [hg.bot, CRL.val_bot] at h₂
    have h₃ : (a - R) * val (h.step a) ≤ 0 := by linarith [hstepA a]
    exact nonpos_of_mul_nonpos_right h₃ (sub_pos.2 ha)
end BotAbsLeIioInsertData
end APF.ResGeo
end
end

/- P.M78503 -/
/- 通过有界滤过及其积分估计几何量。 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA L2F RLat
variable {K : Type}
/-- 改写后证明乘积的上界。 -/
theorem UnivFilterH.mulBoundAux_73 {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π : ℝ} (hν : UnivFilterH ν π) {f : K → ℝ}
    (hf : ∀ s, 0 ≤ f s) {B : ℝ} (hB : ∀ T : Finset K, ∑ s ∈ T, f s ≤ B) : (𝔼 i, f (ν i)) ≤ π * B := by
  classical
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hπ : 0 ≤ π * Fintype.card ι := (Nat.cast_nonneg _).trans (hν (ν (Classical.arbitrary ι)))
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hcard, Finset.sum_comp f ν, mul_right_comm]
  refine le_trans (Finset.sum_le_sum fun s _ => ?_)
    ((Finset.mul_sum _ _ _).ge.trans (mul_le_mul_of_nonneg_left (hB (Finset.univ.image ν)) hπ))
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by convert hν s) (hf s)
namespace LatticeEvaluation
variable [Field K] [Infinite K] {M : FMS.{0} K} {hM : M.mass = 1} (L : LatticeEvaluation M hM)
/-- 改写后证明L.dg。 -/
theorem botMapBot : BotTopRankBoundIntegralEqIntegral L.dg where
  bot := by rw [← map_bot L.coeffEqSupp, L.valEqZero43]
  top := by rw [← TopHomClass.map_top L.coeffEqSupp, L.valEqZero43]
  sub x y := by simpa using L.drop x y ∅
  rankBd2 := L.cBd2
/-- 改写后证明L.ev恒等式。 -/
theorem botEq_27 (s : K) : L.ev s ⊥ = ⊥ := CRL.aEqBot2 (by rw [L.evalEqEval2, CRL.val_bot])
/-- 由val构造logA。 -/
def logA (s : K) (x y : L.S) : ℝ := val (L.ev s x ⊓ L.ev s y) - val (x ⊓ y)
/-- 改写后证明L.logA非负。 -/
theorem logNonneg_7 (s : K) (x y : L.S) : 0 ≤ L.logA s x y := by
  rw [logA, ← L.evalEqEval2 s, sub_nonneg]
  exact RLat.strictMonotoneLe ((L.ev s).mono.map_inf_le x y)
variable {L} in
/-- 由1推出并不等。 -/
theorem eNNRealAddNeTopNe {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) : L.dg (x ⊔ y) ≠ ∞ ∧ L.dg (x ⊓ y) ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (L.botMapBot.sub x y))
variable {L} in
/-- 由线性关系推出属于L.logA。 -/
theorem logLeToReal {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) (T : Finset K) : ∑ s ∈ T, L.logA s x y ≤
    (L.dg x).toReal + (L.dg y).toReal - (L.dg (x ⊔ y)).toReal - (L.dg (x ⊓ y)).toReal := by
  obtain ⟨h₁, h₂⟩ := eNNRealAddNeTopNe hx hy
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (L.drop x y T)
  simp only [← logA.eq_1] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => L.logNonneg_7 s x y, ENNReal.toReal_add hx hy,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h₁, h₂⟩) ENNReal.ofReal_ne_top, ENNReal.toReal_add h₁ h₂,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun s _ => L.logNonneg_7 s x y)] at h
  linarith
section BoundCond
variable {L} {ξ : L2F L.S} {R : ℝ}
/-- 由ae_lt_top推出L.dg不等。 -/
theorem stepDistinct_2 (h : L.stepSub_2 ξ ≠ ∞) : ∀ᵐ a, L.dg (ξ.step a) ≠ ∞ :=
  (ae_lt_top (L.botMapBot.msGtStep ξ) h).mono fun _ h => h.ne
/-- 由msGtStep推出Integrable。 -/
theorem integrableGtStep_12 (h : L.stepSub_2 ξ ≠ ∞) : Integrable fun a => (L.dg (ξ.step a)).toReal :=
  integrable_toReal_of_lintegral_ne_top (L.botMapBot.msGtStep ξ).aemeasurable h
/-- 化简后证明Function.support的包含关系。 -/
private theorem supportSubsetIoc (hξ : StepH ξ R) :
    (Function.support fun a => (L.dg (ξ.step a)).toReal) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp only [hξ.stepEqTop_2 h, L.botMapBot.top, ENNReal.toReal_zero]
  · simp only [hξ.2 a h, L.botMapBot.bot, ENNReal.toReal_zero]
/-- 改写后证明积分恒等式。 -/
theorem stepEqStepSub (hξ : StepH ξ R) (h : L.stepSub_2 ξ ≠ ∞) :
    ∫ a in -R..R, (L.dg (ξ.step a)).toReal = (L.stepSub_2 ξ).toReal := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset (supportSubsetIoc hξ),
    integral_toReal (L.botMapBot.msGtStep ξ).aemeasurable ((stepDistinct_2 h).mono fun _ h => h.lt_top), stepSub_2]
/-- 改写后证明L.stepSub_2不等。 -/
theorem stepSubDistinct (hξ : StepH ξ R) (fin : ∀ a, L.dg (ξ.step a) ≠ ∞)
    (int : IntervalIntegrable (fun a => (L.dg (ξ.step a)).toReal) volume (-R) R) : L.stepSub_2 ξ ≠ ∞ := by
  have h := (integrableOn_iff_integrable_of_support_subset (supportSubsetIoc hξ)).1 int.1
  have e := ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
  simp only [ENNReal.ofReal_toReal (fin _)] at e
  rw [stepSub_2, ← e]
  exact ENNReal.ofReal_ne_top
/-- 改写后证明L.stepSub_2的上界。 -/
theorem stepSubBound (A : ℝ≥0) (ξ : L2F L.S) : L.stepSub_2 (ξ.truncate A) ≤ L.stepSub_2 ξ := by
  refine lintegral_mono fun a => ?_
  rw [stepE]
  split_ifs
  exacts [L.botMapBot.top.le.trans zero_le, le_rfl, L.botMapBot.bot.le.trans zero_le]
end BoundCond
variable {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) {π R : ℝ}
/-- 由cPair构造lab。 -/
def lab (x : L.S) : ℝ := 𝔼 i, cPair (z i) (ofLatEl (L.ev (ν i) x))
/-- 按条件分段定义eReal_6。 -/
def eReal_6 (x : L.S) : EReal := if L.dg x = ∞ then ⊥ else (L.lab ν z x - ϑ * (L.dg x).toReal : ℝ)
variable {z}
/-- 改写后证明L.lab。 -/
theorem lab_11 (hR : 0 ≤ R) (hz : ∀ i, StepH (z i) R) : BotAbsLeIioInsertData R (L.lab ν z) where
  bot := by simp only [lab, L.botEq_27, ((hz _).botBotGt hR).bot, Finset.expect_const_zero]
  difference_le {V W} h := by
    rw [lab, lab, ← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)
    simpa only [L.evalEqEval2] using ((hz i).botBotGt hR).difference_le ((L.ev (ν i)).mono h)
/-- 由线性关系推出和式的上界。 -/
private theorem matrixBound_205 {y : M.F} (hR : 0 ≤ R) (hy : StepH y R) (s : K) (x x' : L.S) :
    cPair y (ofLatEl (L.ev s x)) + cPair y (ofLatEl (L.ev s x')) ≤
      cPair y (ofLatEl (L.ev s (x ⊔ x'))) + cPair y (ofLatEl (L.ev s (x ⊓ x'))) + 2 * R * L.logA s x x' := by
  have h₁ := matBd20 y (L.ev s x) (L.ev s x')
  simp only [matE _ y] at h₁
  have h₂ := (abs_le.1 ((hy.botBotGt hR).difference_le ((L.ev s).mono.le_map_sup x x'))).1
  have h₃ := (abs_le.1 ((hy.botBotGt hR).difference_le ((L.ev s).mono.map_inf_le x x'))).2
  have e : val (L.ev s (x ⊔ x')) - val (L.ev s x ⊔ L.ev s x') = L.logA s x x' := by
    have m₁ := RLat.val_sup_add_val_inf x x'
    have m₂ := RLat.val_sup_add_val_inf (L.ev s x) (L.ev s x')
    rw [L.evalEqEval2, L.evalEqEval2] at m₂
    rw [logA, L.evalEqEval2]
    linarith
  rw [e] at h₂
  rw [L.evalEqEval2, ← logA] at h₃
  linarith
variable {ν ϑ}
omit [Nonempty ι] in
/-- 由ite_eq_right推出L.eReal_6恒等式。 -/
theorem eRealEqLab {x : L.S} (h : L.dg x ≠ ∞) :
    L.eReal_6 ν ϑ z x = (L.lab ν z x - ϑ * (L.dg x).toReal : ℝ) := ite_eq_right h
omit [Nonempty ι] in
/-- 改写后证明L.eReal_6恒等式。 -/
theorem eRealEqLab_2 : L.eReal_6 ν ϑ z ⊤ = L.lab ν z ⊤ := by
  rw [L.eRealEqLab (by simp [L.botMapBot.top]), L.botMapBot.top, ENNReal.toReal_zero, mul_zero, sub_zero]
omit [Nonempty ι] in
/-- 借助单调性证明L.eReal_6的上界。 -/
private theorem eRealLeLab_2 (hValuePos_4 : 0 ≤ ϑ) (N : ℕ) (x : L.S) :
    L.eReal_6 ν ϑ z x ≤ (L.lab ν z x - ϑ * (eNNRealOfReal L.dg N x).toReal : ℝ) := by
  rcases eq_or_ne (L.dg x) ∞ with h | h
  · rw [eReal_6, ite_eq_left h]; exact bot_le
  · rw [L.eRealEqLab h, EReal.coe_le_coe_iff]
    gcongr
    exact iInfLeOfLeLe _ N x
omit [Nonempty ι] in
/-- 由L.eRealLeLab_2推出L.eReal_6的上界。 -/
theorem eRealLeLab (hValuePos_4 : 0 ≤ ϑ) (x : L.S) : L.eReal_6 ν ϑ z x ≤ L.lab ν z x :=
  (L.eRealLeLab_2 hValuePos_4 0 x).trans (EReal.coe_le_coe_iff.2 (sub_le_self _ (mul_nonneg hValuePos_4 ENNReal.toReal_nonneg)))
/-- 由线性关系推出和式的上界。 -/
private theorem eRealBound (hν : UnivFilterH ν π) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (hz : ∀ i, StepH (z i) R)
    (x y : L.S) : L.eReal_6 ν ϑ z x + L.eReal_6 ν ϑ z y ≤ L.eReal_6 ν ϑ z (x ⊔ y) + L.eReal_6 ν ϑ z (x ⊓ y) := by
  rcases eq_or_ne (L.dg x) ∞ with hx | hx
  · rw [eReal_6, ite_eq_left hx, EReal.bot_add]; exact bot_le
  rcases eq_or_ne (L.dg y) ∞ with hy | hy
  · rw [add_comm, eReal_6, ite_eq_left hy, EReal.bot_add]; exact bot_le
  obtain ⟨h₁, h₂⟩ := eNNRealAddNeTopNe hx hy
  rw [L.eRealEqLab hx, L.eRealEqLab hy, L.eRealEqLab h₁, L.eRealEqLab h₂, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  have hLabBound : L.lab ν z x + L.lab ν z y ≤
      L.lab ν z (x ⊔ y) + L.lab ν z (x ⊓ y) + 2 * R * 𝔼 i, L.logA (ν i) x y := by
    simp only [lab, Finset.mul_expect, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun i _ => L.matrixBound_205 hR (hz i) (ν i) x y
  have mean := hν.mulBoundAux_73 (fun s => L.logNonneg_7 s x y) (logLeToReal hx hy)
  have h₃ := mul_le_mul_of_nonneg_left mean (by positivity : 0 ≤ 2 * R)
  have h₄ := mul_le_mul_of_nonneg_right hπ (by simpa only [Finset.sum_empty] using logLeToReal hx hy ∅)
  linarith
/-- 用反证法证明UpperSemicontinuous。 -/
private theorem upperSemicontinuousMetricSpace (hValuePos_4 : 0 < ϑ) (hR : 0 ≤ R) (hz : ∀ i, StepH (z i) R) :
    @UpperSemicontinuous L.S _ (RLat.metSpace (L := L.S)).toUniformSpace.toTopologicalSpace _ (L.eReal_6 ν ϑ z) := by
  let := RLat.metSpace (L := L.S)
  intro x
  refine upperSemicontinuousAt_iff.2 fun c hc => ?_
  obtain ⟨r, hr, hrc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨N, hN⟩ : ∃ N, L.lab ν z x - ϑ * (eNNRealOfReal L.dg N x).toReal < r := by
    by_contra! hN
    have valLePow : L.dg x ≤ ENNReal.ofReal ((L.lab ν z x - r) / ϑ) := by
      rw [← L.botMapBot.leAntisymmISupLeEq]
      refine iSup_le fun N => ?_
      rw [← ENNReal.ofReal_toReal (L.botMapBot.neTopOfLeNeTopBotNe N x)]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hValuePos_4).2 (by linarith [hN N]))
    have pos : 0 ≤ (L.lab ν z x - r) / ϑ := div_nonneg (by
      linarith [hN 0, mul_nonneg hValuePos_4.le (ENNReal.toReal_nonneg (a := eNNRealOfReal L.dg 0 x))]) hValuePos_4.le
    rw [L.eRealEqLab (ne_top_of_le_ne_top ENNReal.ofReal_ne_top valLePow), EReal.coe_lt_coe_iff] at hr
    have := (le_div_iff₀ hValuePos_4).1 (ENNReal.toReal_le_of_le_ofReal pos valLePow)
    linarith
  have c₁ : Continuous (L.lab ν z) :=
    (LipschitzWith.of_dist_le' (K := R) fun x y => (L.lab_11 ν hR hz).subLeMul x y).continuous
  have c₂ : Continuous fun x => (eNNRealOfReal L.dg N x).toReal :=
    (LipschitzWith.of_le_add_mul' N fun x y => sub_le_iff_le_add'.1 ((L.botMapBot.toRealGt N).evalBd x y)).continuous
  filter_upwards [(c₁.sub (c₂.const_mul ϑ)).continuousAt.eventually_lt_const hN] with y hy
  exact ((L.eRealLeLab_2 hValuePos_4.le N y).trans_lt (EReal.coe_lt_coe_iff.2 hy)).trans hrc
/-- 用归纳法证明属于EReal。 -/
private theorem eRealLeSum {κ : Type*} (s : Finset κ) (w : κ → ℝ≥0) {d : κ → EReal} {g : κ → ℝ}
    (h : ∀ i, d i ≤ g i) : ∑ i ∈ s, ((w i : ℝ) : EReal) * d i ≤ (∑ i ∈ s, w i * g i : ℝ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, EReal.coe_add, EReal.coe_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h i) (EReal.coe_nonneg.2 (w i).coe_nonneg)) ih
/-- 改写后证明所需的h存在。 -/
theorem labDistinct (hν : UnivFilterH ν π) (hValuePos_4 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (hz : ∀ i, StepH (z i) R) :
    ∃ h : L2F L.S, StepH h R ∧
      (∀ x, L.dg x ≠ ∞ → L.lab ν z x - ϑ * (L.dg x).toReal ≤ cPair (ofLatEl x) h) ∧ ∀ a, L.dg (h.step a) ≠ ∞ ∧
        L.lab ν z (h.step a) - ϑ * (L.dg (h.step a)).toReal = cPair (ofLatEl (h.step a)) h := by
  have botBotGt := L.lab_11 ν hR hz
  obtain ⟨h, hle, heq⟩ := degBoundAux_10 (L.eReal_6 ν ϑ z)
    (by rw [L.eRealEqLab (by simp [L.botMapBot.bot])]; simp [botBotGt.bot, L.botMapBot.bot])
    (by rw [L.eRealEqLab_2]; exact EReal.coe_ne_bot _)
    (fun x => ((L.eRealLeLab hValuePos_4.le x).trans_lt (EReal.coe_lt_top _)).ne)
    (L.eRealBound hν hR hπ hz) (L.upperSemicontinuousMetricSpace hValuePos_4 hR hz) (3 * R) fun n S w c x hS hx => by
      refine le_trans ?_ (EReal.coe_le_coe_iff.2 (botBotGt.bound hR L.hOneEq_3 hS w c x hx))
      rw [L.eRealEqLab_2, EReal.coe_sub, EReal.coe_mul]
      refine EReal.sub_le_sub ?_ le_rfl
      exact eRealLeSum _ w fun i => L.eRealLeLab hValuePos_4.le (S i)
  have fin : ∀ a, L.dg (h.step a) ≠ ∞ := fun a hd => by
    have := heq a
    rw [eReal_6, ite_eq_left hd] at this
    exact EReal.bot_ne_coe _ this
  refine ⟨h, botBotGt.eqTopIffLeIInf_2 ?_ fun a => ?_, fun x hx => ?_, fun a => ⟨fin a, ?_⟩⟩
  · simpa only [L.eRealEqLab_2, EReal.coe_le_coe_iff] using hle ⊤
  · simpa only [heq, EReal.coe_le_coe_iff] using L.eRealLeLab (ν := ν) (z := z) hValuePos_4.le (h.step a)
  · simpa only [L.eRealEqLab hx, EReal.coe_le_coe_iff] using hle x
  · simpa only [L.eRealEqLab (fin a), EReal.coe_eq_coe_iff] using heq a
end LatticeEvaluation
end APF.ResGeo
end
end

/- P.M36315 -/
/- 比较不同素数处的剩余几何及点的约化。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
namespace LatticeEvaluation
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {hM : M.mass = 1} (L : LatticeEvaluation M hM)
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R : ℝ}
/-- 由定义得L.evalEq_14恒等式。 -/
private theorem evalEqEqStep (s : K) (ξ : L2F L.S) (a : ℝ) : (L.evalEq_14 s ξ).step a = L.ev s (ξ.step a) := rfl
/-- 逐点验证L.evalEq_14恒等式。 -/
theorem evalEqEqX (s : K) (x : M.F) : L.evalEq_14 s (L.constantCoeffEq_2 x) = x :=
  L2F.ext (funext fun a => L.hUEq s (x.step a))
/-- 由lintegral_congr推出L.stepSub_2为零。 -/
theorem valueEqZero_192 (x : M.F) : L.stepSub_2 (L.constantCoeffEq_2 x) = 0 :=
  (lintegral_congr fun a => L.valEqZero43 (x.step a)).trans lintegral_zero
/-- 用外延性验证L.evalEq_14为零。 -/
private theorem evalEqEqZero (s : K) : L.evalEq_14 s 0 = 0 := by
  refine L2F.ext (funext fun a => ?_)
  rw [evalEqEqStep, L2F.stepEqBot, L2F.stepEqBot, apply_ite (L.ev s), L.specMapEq_4, L.botEq_27]
/-- 改写后证明L.stepSub_2为零。 -/
private theorem valueEqZero_279 : L.stepSub_2 0 = 0 := by
  refine (lintegral_congr fun a => ?_).trans lintegral_zero
  rw [L2F.stepEqBot, apply_ite L.dg, L.botMapBot.top, L.botMapBot.bot, ite_self]
/-- 用外延性验证L.evalEq_14恒等式。 -/
theorem evalEqEq_8 (s : K) (c : ℝ≥0) (ξ : L2F L.S) : L.evalEq_14 s (c • ξ) = c • L.evalEq_14 s ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul', zero_smul', evalEqEqZero]
  · refine L2F.ext (funext fun a => ?_)
    rw [evalEqEqStep, L2F.stepBd hc, L2F.stepBd hc, evalEqEqStep]
/-- 由定义得L.evalEq_14恒等式。 -/
theorem evalEqEq_21 (s : K) (c : ℝ) (ξ : L2F L.S) : L.evalEq_14 s (ξ.shift c) = (L.evalEq_14 s ξ).shift c := rfl
/-- 由L2F.mat18推出radius恒等式。 -/
theorem evalEqEq_11 (s : K) (ξ : L2F L.S) : radius (L.evalEq_14 s ξ) = radius ξ := (L2F.mat18 _ _ _ ξ ξ).2
/-- 由L2F.mat18推出cPair的上界。 -/
private theorem matrixBound_163 (s : K) (ξ ζ : L2F L.S) : cPair ξ ζ ≤ cPair (L.evalEq_14 s ξ) (L.evalEq_14 s ζ) :=
  (L2F.mat18 _ _ _ ξ ζ).1
/-- 由线性关系推出距离的上界。 -/
theorem distBound_40 (s : K) (ξ ζ : L2F L.S) : dist (L.evalEq_14 s ξ) (L.evalEq_14 s ζ) ≤ dist ξ ζ := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, intIoi, intIoi, evalEqEq_11, evalEqEq_11]
  linarith [L.matrixBound_163 s ξ ζ]
/-- 改写后证明StepH的等价刻画。 -/
theorem stepCondIff (s : K) {ξ : L2F L.S} : StepH (L.evalEq_14 s ξ) R ↔ StepH ξ R := by
  refine ⟨fun h => ⟨CRL.aEqTop2 ?_, fun a ha => CRL.aEqBot2 ?_⟩, fun h => ⟨?_, fun a ha => ?_⟩⟩
  · rw [totalRank, ← L.evalEqEval2 s, ← L.evalEqEval2 s, ← evalEqEqStep, h.1, L.specMapEq_4]
  · rw [← L.evalEqEval2 s, ← evalEqEqStep, h.2 a ha, CRL.val_bot]
  · rw [evalEqEqStep, h.1, L.specMapEq_4]
  · rw [evalEqEqStep, h.2 a ha, L.botEq_27]
/-- 改写后证明L.stepSub_2恒等式。 -/
theorem mulEq_109 (c : ℝ≥0) (ξ : L2F L.S) : L.stepSub_2 (c • ξ) = c * L.stepSub_2 ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul', valueEqZero_279, ENNReal.coe_zero, zero_mul]
  · have hc' : (c : ℝ)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.2 hc)
    have h := lintegral_map (μ := volume) (L.botMapBot.msGtStep ξ) (measurable_mul_const (c : ℝ)⁻¹)
    rw [Real.map_volume_mul_right hc', lintegral_smul_measure, inv_inv, NNReal.abs_eq, ENNReal.ofReal_coe_nnreal,
      smul_eq_mul] at h
    simp only [stepSub_2, L2F.stepBd hc, div_eq_mul_inv, h]
/-- 由L.dg推出L.stepSub_2恒等式。 -/
theorem natAbsEq_16 (c : ℝ) (ξ : L2F L.S) : L.stepSub_2 (ξ.shift c) = L.stepSub_2 ξ :=
  lintegral_sub_right_eq_self (fun a => L.dg (ξ.step a)) c
/-- 由stepBoundAux_24推出L.stepSub_2的上界。 -/
theorem stepSubBound_2 {ξ ζ : L2F L.S} (hξ : StepH ξ R) (hζ : StepH ζ R) : L.stepSub_2 ((APF.RMA.box (ξ) (ζ))) ≤ L.stepSub_2 ξ + L.stepSub_2 ζ :=
  L.botMapBot.stepBoundAux_24 L.hOneEq_3 hξ hζ
/-- 由线性关系推出属于cPair。 -/
private theorem matrixLeToReal_3 {ξ : L2F L.S} (hR : 0 ≤ R) (hξ : StepH ξ R) (h₁ : L.stepSub_2 ξ ≠ ∞) {y : L.S}
    (hy : L.dg y ≠ ∞) (T : Finset K) : ∑ s ∈ T, (cPair (L2F.ofLatEl (L.ev s y)) (L.evalEq_14 s ξ) - cPair (L2F.ofLatEl y) ξ) ≤
      (L.stepSub_2 ξ).toReal + 2 * R * (L.dg y).toReal := by
  have int : ∀ s, IntervalIntegrable (fun a => L.logA s (ξ.step a) y) volume (-R) R := fun s =>
    (intervalIntegrableGtStep (L.evalEq_14 s ξ) (L.ev s y) _ _).sub (intervalIntegrableGtStep ξ y _ _)
  have cardBd2 : ∀ s, cPair (L2F.ofLatEl (L.ev s y)) (L.evalEq_14 s ξ) - cPair (L2F.ofLatEl y) ξ = ∫ a in -R..R, L.logA s (ξ.step a) y := by
    intro s
    rw [matE, matE _ ξ, ((L.stepCondIff s).2 hξ).matEqRange2 hR, hξ.matEqRange2 hR, L.evalEqEval2, sub_sub_sub_cancel_right,
      ← intervalIntegral.integral_sub (intervalIntegrableGtStep _ _ _ _)
        (intervalIntegrableGtStep _ _ _ _)]
    rfl
  have hD := (integrableGtStep_12 h₁).intervalIntegrable (a := -R) (b := R)
  have mono := intervalIntegral.integral_mono_ae_restrict (by linarith : -R ≤ R)
    (IntervalIntegrable.sum T fun s _ => int s) (hD.add (intervalIntegrable_const (c := (L.dg y).toReal)))
    (ae_restrict_of_ae ((stepDistinct_2 h₁).mono fun a ha => by
      have := logLeToReal ha hy T
      rw [Finset.sum_apply]
      linarith [(L.dg (ξ.step a ⊔ y)).toReal_nonneg, (L.dg (ξ.step a ⊓ y)).toReal_nonneg]))
  simp only [Finset.sum_apply] at mono
  rw [intervalIntegral.integral_finsetSum fun s _ => int s, intervalIntegral.integral_add hD intervalIntegrable_const,
    stepEqStepSub hξ h₁, intervalIntegral.integral_const, smul_eq_mul] at mono
  simp only [cardBd2]
  linarith
/-- 由线性关系推出属于cPair。 -/
theorem matrixLeToReal_2 {ξ ζ : L2F L.S} (hR : 0 ≤ R) (hξ : StepH ξ R) (hζ : StepH ζ R) (h₁ : L.stepSub_2 ξ ≠ ∞)
    (h₂ : L.stepSub_2 ζ ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (cPair (L.evalEq_14 s ξ) (L.evalEq_14 s ζ) - cPair ξ ζ) ≤ 2 * R * ((L.stepSub_2 ξ).toReal + (L.stepSub_2 ζ).toReal) := by
  have int : ∀ s, IntervalIntegrable (fun a => cPair (L2F.ofLatEl (L.ev s (ξ.step a))) (L.evalEq_14 s ζ) -
      cPair (L2F.ofLatEl (ξ.step a)) ζ) volume (-R) R := fun s =>
    (L2F.intervalGtMat (L.evalEq_14 s ξ) _ _ _).sub (L2F.intervalGtMat ξ _ _ _)
  have cardBd2 : ∀ s, cPair (L.evalEq_14 s ξ) (L.evalEq_14 s ζ) - cPair ξ ζ =
      ∫ a in -R..R, (cPair (L2F.ofLatEl (L.ev s (ξ.step a))) (L.evalEq_14 s ζ) - cPair (L2F.ofLatEl (ξ.step a)) ζ) := by
    intro s
    have hs := (L.stepCondIff s).2 hξ
    rw [L2F.mat60 hR hs.1 hs.2, L2F.mat60 hR hξ.1 hξ.2, evalEq_14, evalEq_14, L2F.msSndEq, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (L2F.intervalGtMat _ _ _ _)
        (L2F.intervalGtMat _ _ _ _)]
    rfl
  have hD := ((integrableGtStep_12 h₁).intervalIntegrable (a := -R) (b := R)).const_mul (2 * R)
  have mono := intervalIntegral.integral_mono_ae_restrict (by linarith : -R ≤ R)
    (IntervalIntegrable.sum T fun s _ => int s) ((intervalIntegrable_const (c := (L.stepSub_2 ζ).toReal)).add hD)
    (ae_restrict_of_ae ((stepDistinct_2 h₁).mono fun a ha => by
      rw [Finset.sum_apply]
      exact L.matrixLeToReal_3 hR hζ h₂ ha T))
  simp only [Finset.sum_apply] at mono
  rw [intervalIntegral.integral_finsetSum fun s _ => int s, intervalIntegral.integral_add intervalIntegrable_const hD,
    intervalIntegral.integral_const_mul, stepEqStepSub hξ h₁, intervalIntegral.integral_const, smul_eq_mul] at mono
  simp only [cardBd2]
  linarith
/-- 由mulBoundAux_73推出差的上界。 -/
theorem matrixLeToReal {ξ ζ : L2F L.S} (hν : UnivFilterH ν π) (hR : 0 ≤ R) (hξ : StepH ξ R) (hζ : StepH ζ R)
    (h₁ : L.stepSub_2 ξ ≠ ∞) (h₂ : L.stepSub_2 ζ ≠ ∞) :
    (𝔼 i, (cPair (L.evalEq_14 (ν i) ξ) (L.evalEq_14 (ν i) ζ) - cPair ξ ζ)) ≤
      π * (2 * R * ((L.stepSub_2 ξ).toReal + (L.stepSub_2 ζ).toReal)) :=
  hν.mulBoundAux_73 (f := fun s => cPair (L.evalEq_14 s ξ) (L.evalEq_14 s ζ) - cPair ξ ζ) (fun s => sub_nonneg.2 (L.matrixBound_163 s ξ ζ))
    (L.matrixLeToReal_2 hR hξ hζ h₁ h₂)
/-- 由线性关系推出距离的上界。 -/
theorem distLeMatrix_7 (s : K) (ξ ζ : L2F L.S) : dist (L.evalEq_14 s ((APF.RMA.box (ξ) (ζ)))) ((APF.RMA.box (L.evalEq_14 s ξ) (L.evalEq_14 s ζ))) ^ 2 ≤
    2 * (cPair (L.evalEq_14 s ξ) (L.evalEq_14 s ζ) - cPair ξ ζ) := by
  have mulReal : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h₁ := CAT0.distle ξ ζ ξ mulReal
  have h₂ := CAT0.distle ξ ζ ζ mulReal
  have cn := CAT0.distle (L.evalEq_14 s ξ) (L.evalEq_14 s ζ) (L.evalEq_14 s (CAT0.mid ξ ζ)) mulReal
  have l₁ := pow_le_pow_left₀ dist_nonneg (L.distBound_40 s (CAT0.mid ξ ζ) ξ) 2
  have l₂ := pow_le_pow_left₀ dist_nonneg (L.distBound_40 s (CAT0.mid ξ ζ) ζ) 2
  have e₁ := intIoi ξ ζ
  have e₂ := intIoi (L.evalEq_14 s ξ) (L.evalEq_14 s ζ)
  rw [evalEqEq_11, evalEqEq_11] at e₂
  rw [dist_self, dist_comm ξ (CAT0.geodesicPt _ _ _), ← CAT0.mid] at h₁
  rw [dist_self, dist_comm ζ (CAT0.geodesicPt _ _ _), dist_comm ζ ξ, ← CAT0.mid] at h₂
  rw [← CAT0.mid] at cn
  rw [box, box, evalEqEq_8, dist_smul_eq_mul, mul_pow, NNReal.coe_ofNat]
  linarith
/-- 整理多项式得L.subalgebraEnd_2恒等式。 -/
private theorem subalgebraEndEqCompletionEq (z : ι → M.F) (ξ : L2F L.S) :
    L.subalgebraEnd_2 ν ϑ z ξ = (𝔼 i, radius (z i) ^ 2) / 2 - L.matrixEvalEq ν ϑ z ξ + radius ξ ^ 2 / 2 := by
  simp only [subalgebraEnd_2, matrixEvalEq, intIoi, evalEqEq_11, Finset.expect_sub_distrib, Finset.expect_add_distrib,
    Fintype.expect_const, ← Finset.mul_expect]
  ring
/-- 由线性关系推出幂的等价刻画。 -/
private theorem matrixLePow_19 {z : ι → M.F} {ξ : L2F L.S} : L.StepSubSubalgebraEndCond ν ϑ z ξ ↔ L.stepSub_2 ξ ≠ ∞ ∧
    ∀ ζ, L.stepSub_2 ζ ≠ ∞ → L.matrixEvalEq ν ϑ z ζ - cPair ζ ξ ≤ L.matrixEvalEq ν ϑ z ξ - radius ξ ^ 2 := by
  refine and_congr_right fun _ => forall₂_congr fun ζ _ => ?_
  rw [subalgebraEndEqCompletionEq, subalgebraEndEqCompletionEq, intIoi]
  constructor <;> intro h <;> linarith
/-- 用外延性验证cPair恒等式。 -/
private theorem top3 {L : Type*} [CRL L] (x : L2F L) : cPair (L2F.ofLatEl ⊤) x = x.mom1 := by
  have e : (L2F.ofLatEl ⊤ : L2F L) = L2F.const 1 := by
    refine L2F.ext (funext fun a => ?_)
    rw [L2F.stepEqBot2, L2F.constEqBot]
    split_ifs with h₀ h₁
    exacts [rfl, absurd (h₀.trans zero_le_one) h₁, rfl, rfl]
  rw [e, L2F.matEqMul, one_mul]
/-- 由intervalGtMat推出IntervalIntegrable。 -/
private theorem intervalIntegrableGtMatrix_3 (s : K) (ξ : L2F L.S) (y : M.F) (a b : ℝ) :
    IntervalIntegrable (fun c => cPair (L2F.ofLatEl (L.ev s (ξ.step c))) y) volume a b :=
  L2F.intervalGtMat (L.evalEq_14 s ξ) y a b
omit [Nonempty ι] in
/-- 改写后证明IntervalIntegrable。 -/
private theorem intervalIntegrableGtLab (z : ι → M.F) (ξ : L2F L.S) (a b : ℝ) :
    IntervalIntegrable (fun c => L.lab ν z (ξ.step c)) volume a b := by
  simp only [lab, Fintype.expect_eq_sum_div_card, matE (z _)]
  refine IntervalIntegrable.div_const ?_ _
  rw [← Finset.sum_fn]
  exact IntervalIntegrable.sum _ fun i _ => L.intervalIntegrableGtMatrix_3 (ν i) ξ (z i) a b
omit [Nonempty ι] in
/-- 改写后证明L.matrixEvalEq恒等式。 -/
private theorem labEq_20 (z : ι → M.F) {ξ : L2F L.S} (hR : 0 ≤ R) (hξ : StepH ξ R) (h : L.stepSub_2 ξ ≠ ∞) :
    L.matrixEvalEq ν ϑ z ξ = -R * L.lab ν z ⊤ + ∫ a in -R..R, (L.lab ν z (ξ.step a) - ϑ * (L.dg (ξ.step a)).toReal) := by
  have cardBd2 : ∀ i, cPair (z i) (L.evalEq_14 (ν i) ξ) =
      -R * cPair (z i) (L2F.ofLatEl ⊤) + ∫ a in -R..R, cPair (L2F.ofLatEl (L.ev (ν i) (ξ.step a))) (z i) := fun i => by
    have hs := (L.stepCondIff (ν i)).2 hξ
    rw [matE, L2F.mat60 hR hs.1 hs.2, matE (z i), top3]
    rfl
  rw [intervalIntegral.integral_sub (L.intervalIntegrableGtLab z ξ _ _)
    ((integrableGtStep_12 h).intervalIntegrable.const_mul ϑ), intervalIntegral.integral_const_mul,
    stepEqStepSub hξ h, matrixEvalEq, ← add_sub_assoc]
  simp only [cardBd2, lab, L.specMapEq_4, Finset.expect_add_distrib, ← Finset.mul_expect, matE (z _) (L2F.ofLatEl (L.ev _ _))]
  simp only [Fintype.expect_eq_sum_div_card, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_finsetSum fun i _ => L.intervalIntegrableGtMatrix_3 (ν i) ξ (z i) _ _]
omit [Nonempty ι] in
/-- 化简后证明L.matrixEvalEq的上界。 -/
private theorem matrixBound_202 (hValuePos_4 : 0 ≤ ϑ) {z : ι → M.F} {h : L2F L.S}
    (H : ∀ (ζ : L2F L.S) (A : ℝ≥0), StepH ζ A → L.stepSub_2 ζ ≠ ∞ → L.matrixEvalEq ν ϑ z ζ ≤ cPair h ζ) {ζ : L2F L.S}
    (hζ : L.stepSub_2 ζ ≠ ∞) : L.matrixEvalEq ν ϑ z ζ ≤ cPair h ζ := by
  have ev : ∀ s, Continuous (L.evalEq_14 s) := fun s =>
    (LipschitzWith.mk_one (L.distBound_40 s)).continuous
  have cont : Continuous fun ξ => (𝔼 i, cPair (z i) (L.evalEq_14 (ν i) ξ)) - ϑ * (L.stepSub_2 ζ).toReal := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact ((continuous_finsetSum _ fun i _ => (continuousMatrix_3 _).comp (ev _)).div_const _).sub continuous_const
  refine le_of_tendsto_of_tendsto' ((cont.tendsto ζ).comp (tendstoGeTop ζ))
    (((continuousMatrix_3 h).tendsto ζ).comp (tendstoGeTop ζ)) fun n => ?_
  refine le_trans ?_ (H _ n (stepH2 n ζ) (ne_top_of_le_ne_top hζ (stepSubBound n ζ)))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ (stepSubBound n ζ)) hValuePos_4) _
/-- 由线性关系推出所需的ξ存在。 -/
theorem exMatIsUnit (hν : UnivFilterH ν π) (hValuePos_4 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (z : ι → M.F)
    (hz : ∀ i, StepH (z i) R) : ∃ ξ, L.StepSubSubalgebraEndCond ν ϑ z ξ ∧ StepH ξ R := by
  obtain ⟨h, hh, hle, heq⟩ := L.labDistinct hν hValuePos_4 hR hπ hz
  have top : L.lab ν z ⊤ = h.mom1 := by
    have e := (heq (-R)).2
    rwa [hh.1, L.botMapBot.top, ENNReal.toReal_zero, mul_zero, sub_zero, top3] at e
  have fin : L.stepSub_2 h ≠ ∞ := by
    refine stepSubDistinct hh (fun a => (heq a).1) ?_
    have int := ((L.intervalIntegrableGtLab (ν := ν) z h (-R) R).sub
      (L2F.intervalGtMat h h (-R) R)).div_const ϑ
    simpa only [← (heq _).2, sub_sub_cancel, mul_div_cancel_left₀ _ hValuePos_4.ne'] using int
  have self : L.matrixEvalEq ν ϑ z h = radius h ^ 2 := by
    simp only [L.labEq_20 z hR hh fin, ← matEqPow, L2F.mat60 hR hh.1 hh.2, top, (heq _).2]
  refine ⟨h, L.matrixLePow_19.2 ⟨fin, fun ζ hζ => ?_⟩, hh⟩
  rw [self, sub_self, sub_nonpos, matE]
  refine L.matrixBound_202 hValuePos_4.le (fun ζ A hA hζ => ?_) hζ
  rw [L.labEq_20 z A.coe_nonneg hA hζ, matE, L2F.mat60 A.coe_nonneg hA.1 hA.2, top]
  refine add_le_add le_rfl (intervalIntegral.integral_mono_ae_restrict (by linarith [A.coe_nonneg])
    ((L.intervalIntegrableGtLab z ζ _ _).sub ((integrableGtStep_12 hζ).intervalIntegrable.const_mul ϑ))
    (L2F.intervalGtMat ζ h _ _) ?_)
  exact ae_restrict_of_ae ((stepDistinct_2 hζ).mono fun a ha => hle _ ha)
variable {L} {z z' : ι → M.F} {ξ finIdx : L2F L.S}
/-- 由线性关系推出L.matrixEvalEq恒等式。 -/
theorem StepSubSubalgebraEndCond.powEq_53 (h : L.StepSubSubalgebraEndCond ν ϑ z ξ) : L.matrixEvalEq ν ϑ z ξ = radius ξ ^ 2 := by
  obtain ⟨fin, h⟩ := L.matrixLePow_19.1 h
  have h₀ := h 0 (by rw [valueEqZero_279]; exact ENNReal.zero_ne_top)
  have h₂ := h ((2 : ℝ≥0) • ξ) (by rw [mulEq_109]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top fin)
  have e₀ : L.matrixEvalEq ν ϑ z 0 = 0 := by simp [matrixEvalEq, evalEqEqZero, valueEqZero_279, matEqZero]
  have e₂ : L.matrixEvalEq ν ϑ z ((2 : ℝ≥0) • ξ) = 2 * L.matrixEvalEq ν ϑ z ξ := by
    simp only [matrixEvalEq, evalEqEq_8, mulEq_109, matE2, ← Finset.mul_expect, ENNReal.toReal_mul, ENNReal.coe_toReal,
      NNReal.coe_ofNat]
    ring
  rw [e₀, matEqZero2] at h₀
  rw [e₂, mat4, matEqPow, NNReal.coe_ofNat] at h₂
  linarith
/-- 由线性关系推出L.matrixEvalEq的上界。 -/
theorem StepSubSubalgebraEndCond.finrankBound_22 (h : L.StepSubSubalgebraEndCond ν ϑ z ξ) {ζ : L2F L.S} (hζ : L.stepSub_2 ζ ≠ ∞) : L.matrixEvalEq ν ϑ z ζ ≤ cPair ζ ξ := by
  linarith [(L.matrixLePow_19.1 h).2 ζ hζ, h.powEq_53]
/-- 由线性关系推出L.subalgebraEnd_2的上界。 -/
theorem StepSubSubalgebraEndCond.subalgebraEndLeIntegralClosure (h : L.StepSubSubalgebraEndCond ν ϑ z ξ) : L.subalgebraEnd_2 ν ϑ z ξ ≤ (𝔼 i, radius (z i) ^ 2) / 2 := by
  rw [subalgebraEndEqCompletionEq, h.powEq_53]
  linarith [sq_nonneg (radius ξ)]
/-- 由线性关系推出距离的上界。 -/
theorem StepSubSubalgebraEndCond.evalBd (h : L.StepSubSubalgebraEndCond ν ϑ z ξ) (h' : L.StepSubSubalgebraEndCond ν ϑ z' finIdx) : dist ξ finIdx ≤ 𝔼 i, dist (z i) (z' i) := by
  have distBd4 : (𝔼 i, (cPair (z i) (L.evalEq_14 (ν i) ξ) - cPair (z' i) (L.evalEq_14 (ν i) ξ) - cPair (z i) (L.evalEq_14 (ν i) finIdx) +
      cPair (z' i) (L.evalEq_14 (ν i) finIdx))) ≤ 𝔼 i, dist (z i) (z' i) * dist ξ finIdx :=
    Finset.expect_le_expect fun i _ =>
      (matLeDist3 _ _ _ _).trans (mul_le_mul_of_nonneg_left (L.distBound_40 _ _ _) dist_nonneg)
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.expect_mul] at distBd4
  have h₁ := h.finrankBound_22 h'.1
  have h₂ := h'.finrankBound_22 h.1
  have h₃ := h.powEq_53
  have h₄ := h'.powEq_53
  have sq : dist ξ finIdx * dist ξ finIdx ≤ (𝔼 i, dist (z i) (z' i)) * dist ξ finIdx := by
    rw [← sq, intIoi]
    rw [matE] at h₁
    simp only [matrixEvalEq] at h₁ h₂ h₃ h₄
    linarith
  rcases (dist_nonneg (x := ξ) (y := finIdx)).eq_or_lt with e | pos
  · exact e.ge.trans (Finset.expect_nonneg fun i _ => dist_nonneg)
  · exact le_of_mul_le_mul_right sq pos
omit [Infinite K] in
/-- 由L2F.dist30推出距离恒等式。 -/
private theorem distEq_71 (φ : M.toSMS.Hom M.toSMS) (hφ : ∀ A : M.Sub Unit, FMS.rank (M := M) (φ.app Unit A) = FMS.rank A)
    (x y : M.F) : dist (FMS.mapF φ hφ x) (FMS.mapF φ hφ y) = dist x y :=
  L2F.dist30 _ _ _ (map_inf (φ.app Unit)) x y
/-- 逐点验证所需的Ψ存在。 -/
private theorem pullDivisibility (L : LatticeEvaluation M hM) (φ : M.toSMS.Hom M.toSMS)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FMS.rank (M := M) (φ.app ι A) = FMS.rank A) :
    ∃ Ψ : L2F L.S → L2F L.S, Isometry Ψ ∧ (∀ ζ s, L.evalEq_14 s (Ψ ζ) = FMS.mapF φ (hφ Unit) (L.evalEq_14 s ζ)) ∧
      (∀ ζ, L.stepSub_2 (Ψ ζ) ≤ L.stepSub_2 ζ) ∧ ∀ ζ R, StepH ζ R → StepH (Ψ ζ) R := by
  obtain ⟨ψ, hvAux, htRank, torsionPoints⟩ := L.push φ hφ
  refine ⟨L2F.mapRank (⟨ψ, OrderHomClass.mono ψ⟩ : L.S →o L.S) hvAux ψ.map_top',
    Isometry.of_dist_eq (L2F.dist30 _ _ _ (map_inf ψ)), fun ζ s => L2F.ext (funext fun a => htRank s _),
    fun ζ => lintegral_mono fun a => torsionPoints _, fun ζ R h => ⟨?_, fun a ha => ?_⟩⟩
  · rw [L2F.stepE2, h.1]; exact ψ.map_top'
  · rw [L2F.stepE2, h.2 a ha]; exact ψ.map_bot'
/-- 逐点验证所需的Ψ存在。 -/
theorem appSub_2 (L : LatticeEvaluation M hM) (φ φ' : M.toSMS.Hom M.toSMS)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FMS.rank (M := M) (φ.app ι A) = FMS.rank A)
    (hφ' : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FMS.rank (M := M) (φ'.app ι A) = FMS.rank A)
    (inv : ∀ A : M.Sub Unit, φ'.app Unit (φ.app Unit A) = A) :
    ∃ Ψ : L2F L.S → L2F L.S, Isometry Ψ ∧ (∀ ζ s, L.evalEq_14 s (Ψ ζ) = FMS.mapF φ (hφ Unit) (L.evalEq_14 s ζ)) ∧
      (∀ ζ, L.stepSub_2 (Ψ ζ) ≤ L.stepSub_2 ζ) ∧ (∀ ζ R, StepH ζ R → StepH (Ψ ζ) R) ∧
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ζ ζ' : L2F L.S), 0 ≤ ϑ →
        L.StepSubSubalgebraEndCond ν ϑ z ζ → L.StepSubSubalgebraEndCond ν ϑ (fun i => FMS.mapF φ (hφ Unit) (z i)) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, iso, ev, dg, range⟩ := L.pullDivisibility φ hφ
  obtain ⟨toAffinePoint_50, -, evalEqZero_5, kLeFinrank, -⟩ := L.pullDivisibility φ' hφ'
  refine ⟨Ψ, iso, ev, dg, range, fun ν ϑ z ζ ζ' hValuePos_4 h h' => ?_⟩
  have back : ∀ x, FMS.mapF φ' (hφ' Unit) (FMS.mapF φ (hφ Unit) x) = x := fun x =>
    L2F.ext (funext fun a => inv _)
  have h₁ : L.subalgebraEnd_2 ν ϑ (fun i => FMS.mapF φ (hφ Unit) (z i)) (Ψ ζ) ≤ L.subalgebraEnd_2 ν ϑ z ζ := by
    simp only [subalgebraEnd_2, ev, distEq_71]
    gcongr
    exacts [h.1, dg ζ]
  have h₂ : L.subalgebraEnd_2 ν ϑ z (toAffinePoint_50 ζ') ≤ L.subalgebraEnd_2 ν ϑ (fun i => FMS.mapF φ (hφ Unit) (z i)) ζ' := by
    simp only [subalgebraEnd_2, evalEqZero_5, ← distEq_71 φ' (hφ' Unit) (FMS.mapF φ (hφ Unit) _), back]
    gcongr
    exacts [h'.1, kLeFinrank ζ']
  have h₃ := h.2 (toAffinePoint_50 ζ') (ne_top_of_le_ne_top h'.1 (kLeFinrank ζ'))
  have h₄ := h'.2 (Ψ ζ) (ne_top_of_le_ne_top h.1 (dg ζ))
  have h₅ : dist (Ψ ζ) ζ' ^ 2 ≤ 0 := by linarith [sq_nonneg (dist (toAffinePoint_50 ζ') ζ)]
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h₅.antisymm (sq_nonneg _)))).symm
end LatticeEvaluation
end APF.ResGeo
end
end

/- P.M24947 -/
/- 对射影直线标号的幺幂平移取平均。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {K : Type} [Field K] {M : FMS.{0} K} {ι : Type} [Fintype ι]
/-- 改写后证明BinFm.IntStep。 -/
theorem ceilNonposOne (U : M.Sub Unit) : BinFm.IntStep (L2F.ofLatEl U : M.F) 1 := by
  refine ⟨fun a => ?_, L2F.stepEqTop U (by norm_num), L2F.stepEqBot3 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [L2F.stepEqBot2, h₀, h₁]
/-- 由BinFm.toZeroMat构造dataAux_2。 -/
def dataAux_2 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (U : Fin k → M.Sub Unit) : BinFm.Data M k where
  g v := BinFm.toZeroMat (c v : OnePoint K)
  det v := onePtNeZero (c v)
  pairwise_point_ne := pairwiseNeOnePt h
  z v := L2F.ofLatEl (U v)
  R _ := 1
  int v := ceilNonposOne (U v)
/-- 由z.step构造subAux_72。 -/
def subAux_72 (ϑ : ℝ) (r : ℕ) (z : M.F) (v : Fin (2 * r)) : M.Sub Unit := z.step (((v : ℕ) + 1 - r) * ϑ)
variable [Infinite K]
open Classical in
/-- 按条件分段定义injectiveData。 -/
def injectiveData (hM : M.mass = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (s : K) : M.F :=
  if h : Function.Injective (ν ∘ σ) then
    (ϑ • ((dataAux_2 (ν ∘ σ) h fun v => subAux_72 ϑ r (z (σ v)) v).h hM).fiber (s, 1)).shift (-(r * ϑ))
  else 0
open Classical in
/-- 按条件分段定义injectiveData_2。 -/
def injectiveData_2 (hM : M.mass = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  if h : Function.Injective (ν ∘ σ) then
    ϑ ^ 2 * ((dataAux_2 (ν ∘ σ) h fun v => subAux_72 ϑ r (z (σ v)) v).h hM).rHEqSupp
  else 0
end APF.ResGeo
end
end

/- P.M31256 -/
/- 对射影直线标号的幺幂平移取平均。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.ExpectConst
open RMA
variable {K : Type} [Field K] {M : FMS.{0} K}
variable [Infinite K] (hM : M.mass = 1) {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit)
/-- 由D.oneInftyEq推出D.TotalTop恒等式。 -/
theorem sumEq_319 (D : BinFm.Data M k) : D.TotalTop (D.h hM) = (D.h hM).limCofinite (D.h hM) ∧ ∀ p ≠ 0,
    BinFm.IntStep ((D.h hM).fiber p) D.sumR ∧ ((D.h hM).fiber p).mom1 = ∑ v, (D.z v).mom1 ∧
      radius ((D.h hM).fiber p) ^ 2 = (D.h hM).limCofinite (D.h hM) :=
  ⟨D.oneInftyEq, fun _ hp => ⟨D.oneInfty hp, D.sum3 hp, (D.saturatedFil.pow8 hp).symm⟩⟩
/-- 取expMemC为(dataAux_2 c hc U).h hM。 -/
abbrev expMemC : BinFm.SaturatedFil M := (dataAux_2 c hc U).h hM
/-- 由定义得expMemC恒等式。 -/
theorem sumEq_76 (s : K) : ((expMemC hM hc U).fiber (s, 1)).mom1 = ∑ v, val (U v) := by
  refine (((sumEq_319 hM (dataAux_2 c hc U)).2 _ (valNeZero4 s)).2.1).trans ?_
  exact Finset.sum_congr rfl fun v _ => L2F.matIdEq (U v)
/-- 由sumEq_319推出幂恒等式。 -/
theorem powEq_118 (s : K) : radius ((expMemC hM hc U).fiber (s, 1)) ^ 2 = (expMemC hM hc U).limCofinite (expMemC hM hc U) :=
  ((sumEq_319 hM (dataAux_2 c hc U)).2 _ (valNeZero4 s)).2.2
/-- 改写后证明expMemC恒等式。 -/
theorem stepEqTop_7 (s : K) : ((expMemC hM hc U).fiber (s, 1)).step 0 = ⊤ := by
  let D₀ : BinFm.Data M k := { dataAux_2 c hc U with z := fun _ => 0, R := fun _ => 0, int := fun _ => ceilNonpos }
  have top : ((D₀.h hM).fiber (s, 1)).step (-(D₀.sumR : ℝ)) = ⊤ :=
    ((sumEq_319 hM D₀).2 _ (valNeZero4 s)).1.2.1
  have sumR : D₀.sumR = 0 := Finset.sum_const_zero
  rw [sumR, Nat.cast_zero, neg_zero] at top
  rw [eq_top_iff, ← top]
  refine BinFm.SatF.iSupMonoSubmSysLe (BinFm.stepBd12 D₀ (dataAux_2 c hc U) rfl (fun v a => ?_) 0) _
  change (0 : M.F).step a ≤ (L2F.ofLatEl (U v)).step a
  rw [L2F.stepEqBot, L2F.stepEqBot2]
  split_ifs <;> simp
/-- 改写后证明expMemC恒等式。 -/
theorem stepEqBot_6 (s : K) {a : ℝ} (ha : (k : ℝ) < a) : ((expMemC hM hc U).fiber (s, 1)).step a = ⊥ := by
  have lab : BinFm.IntStep ((expMemC hM hc U).fiber (s, 1)) (dataAux_2 c hc U).sumR :=
    ((sumEq_319 hM (dataAux_2 c hc U)).2 _ (valNeZero4 s)).1
  have sumR : (dataAux_2 c hc U).sumR = k := by simp [BinFm.Data.sumR, dataAux_2]
  rw [sumR] at lab
  rw [lab.1, eq_bot_iff, ← lab.2.2]
  refine L2F.anti _ ?_
  have : (k : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  exact_mod_cast this
/-- 改写后证明幂的上界。 -/
theorem powLeMatrix_14 (s : K) : radius ((expMemC hM hc U).fiber (s, 1)) ^ 2 + (expMemC hM hc U).rHEqSupp ≤
    ∑ v, cPair (L2F.ofLatEl (U v)) ((expMemC hM hc U).fiber (c v, 1)) := by
  have deg : (dataAux_2 c hc U).TotalTop (expMemC hM hc U) = (expMemC hM hc U).limCofinite (expMemC hM hc U) :=
    (sumEq_319 hM (dataAux_2 c hc U)).1
  rw [powEq_118, ← deg, BinFm.Data.TotalTop, sub_add_cancel]
  refine Finset.sum_le_sum fun v _ => ?_
  simpa [dataAux_2, onePtE5] using
    (BinFm.limLeMat (onePtNeZero (c v)) (expMemC hM hc U) (L2F.ofLatEl (U v)) 1 (ceilNonposOne (U v))).2
/-- 改写后证明距离至多为一。 -/
theorem distLeOne_5 (v : Fin k) (s : K) :
    dist ((expMemC hM hc U).fiber (s, 1)) ((expMemC hM hc (Function.update U v ⊥)).fiber (s, 1)) ≤ 1 := by
  refine (BinFm.distBd11 (dataAux_2 c hc U) (dataAux_2 c hc (Function.update U v ⊥)) rfl _ (valNeZero4 s)).trans ?_
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [dataAux_2, Function.update_of_ne hw]) (by simp)]
  simpa [dataAux_2, L2F.botEqZero, radius] using oneBd3 (L := M.Sub Unit) hM (U v)
/-- 化简后证明expMemC恒等式。 -/
theorem updateEqSuccAboveRightInjective {k : ℕ} {c : Fin (k + 1) → K} (hc : Function.Injective c) (U : Fin (k + 1) → M.Sub Unit)
    (v : Fin (k + 1)) (s : K) : (expMemC hM hc (Function.update U v ⊥)).fiber (s, 1) =
      (expMemC hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).fiber (s, 1) := by
  have := BinFm.natAbs4 (dataAux_2 _ (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove))
    (dataAux_2 c hc (Function.update U v ⊥)) v.succAboveEmb 0 (fun w => ⟨1, (one_smul _ _).symm⟩)
    (fun w => by simp [dataAux_2]) (fun w hw => ?_) (s, 1) 1 one_ne_zero
  · simpa using this
  · obtain rfl : w = v := by simpa using hw
    simp [dataAux_2, L2F.botEqZero]
/-- 逐点验证距离的上界。 -/
theorem distBound_145 {c' : Fin k → K} (hc' : Function.Injective c') (U' : Fin k → M.Sub Unit) (v : Fin k)
    (h : ∀ w ≠ v, c w = c' w ∧ U w = U' w) (s : K) :
    dist ((expMemC hM hc U).fiber (s, 1)) ((expMemC hM hc' U').fiber (s, 1)) ≤ 2 := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := v.pos; omega⟩
  have h₁ := distLeOne_5 hM hc U v s
  have h₂ := distLeOne_5 hM hc' U' v s
  have polynomialEqMvPolynomial : c' ∘ v.succAbove = c ∘ v.succAbove := funext fun w => (h _ (v.succAbove_ne w)).1.symm
  have toFunFinsupp : U' ∘ v.succAbove = U ∘ v.succAbove := funext fun w => (h _ (v.succAbove_ne w)).2.symm
  rw [updateEqSuccAboveRightInjective] at h₁ h₂
  simp only [polynomialEqMvPolynomial, toFunFinsupp] at h₂
  linarith [dist_triangle_right ((expMemC hM hc U).fiber (s, 1)) ((expMemC hM hc' U').fiber (s, 1))
    ((expMemC hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).fiber (s, 1))]
end APF.ResGeo.ExpectConst
end
end

/- P.M80147 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.DegreeOfOneDegreeOfZero
open NumberField Module MvPolynomial
section ExpSr
variable {R : Type} [CommRing R] {r : ℕ}
/-- 化简后证明DegreeCoeffCond的等价刻画。 -/
theorem subIff_27 {m : ℕ} {η η' : MvPolynomial (Fin r) R} : DegreeCoeffCond m η η' ↔ DegreeCoeffCond m (η - η') 0
    := by
  unfold DegreeCoeffCond
  simp [sub_eq_zero]
/-- 由hμ推出DegreeCoeffCond。 -/
theorem DegreeCoeffCond.trans' {m : ℕ} {η η' η'' : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m η η') (h' : DegreeCoeffCond m
    η' η'') :
    DegreeCoeffCond m η η'' := fun μ hμ => (h μ hμ).trans (h' μ hμ)
/-- 由hμ推出DegreeCoeffCond。 -/
theorem DegreeCoeffCond.symm' {m : ℕ} {η η' : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m η η') : DegreeCoeffCond m η' η :=
  fun μ hμ => (h μ hμ).symm
/-- 由hμ推出DegreeCoeffCond。 -/
theorem DegreeCoeffCond.mono {m k : ℕ} {η η' : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m η η') (hk : k ≤ m) :
    DegreeCoeffCond k η η' :=
  fun μ hμ => h μ (lt_of_lt_of_le hμ hk)
/-- 化简后证明DegreeCoeffCond。 -/
theorem DegreeCoeffCond.add {m : ℕ} {α β γ ε : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m α β) (h' : DegreeCoeffCond m γ ε) :
    DegreeCoeffCond m (α + γ) (β + ε) := by
  intro μ hμ
  simp [h μ hμ, h' μ hμ]
/-- 改写后证明DegreeCoeffCond。 -/
theorem DegreeCoeffCond.mprA {ι : Type} {m : ℕ} (t : Finset ι) {α β : ι → MvPolynomial (Fin r) R}
    (h : ∀ i ∈ t, DegreeCoeffCond m (α i) (β i)) : DegreeCoeffCond m (∑ i ∈ t, α i) (∑ i ∈ t, β i) := by
  intro μ hμ
  rw [coeff_sum, coeff_sum]
  exact Finset.sum_congr rfl fun i hi => h i hi μ hμ
/-- 改写后证明DegreeCoeffCond。 -/
theorem DegreeCoeffCond.polyAbs {m : ℕ} {α β : MvPolynomial (Fin r) R} (c : R) (h : DegreeCoeffCond m α β) :
    DegreeCoeffCond m (C c * α) (C c * β) := by
  intro μ hμ
  rw [coeff_C_mul, coeff_C_mul, h μ hμ]
/-- 分情形证明DegreeCoeffCond。 -/
theorem coeffMulSumEqZero {m k : ℕ} {α β : MvPolynomial (Fin r) R} (h : DegreeCoeffCond m α 0) (h' : DegreeCoeffCond k β
    0) :
    DegreeCoeffCond (m + k) (α * β) 0 := by
  intro μ hμ
  have e : (0 : MvPolynomial (Fin r) R).coeff μ = 0 := by simp
  rw [coeff_mul, e]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  have hd : x.1.degree + x.2.degree < m + k := by rw [← map_add, hx]; exact hμ
  by_cases h1 : x.1.degree < m
  · simp [h x.1 h1]
  · simp [h' x.2 (by omega)]
/-- 由整数约束推出DegreeCoeffCond。 -/
theorem DegreeCoeffCond.mul {m k : ℕ} {α β α' β' : MvPolynomial (Fin r) R} (h : DegreeCoeffCond (m + 1) α β) (h0 :
    DegreeCoeffCond m α 0)
    (h' : DegreeCoeffCond (k + 1) α' β') (h0Aux : DegreeCoeffCond k α' 0) : DegreeCoeffCond (m + k + 1) (α * α') (β * β') := by
  have hβ : DegreeCoeffCond m β 0 := DegreeCoeffCond.trans' (DegreeCoeffCond.symm' (DegreeCoeffCond.mono h (Nat.le_succ m))) h0
  rw [subIff_27] at h h' ⊢
  have e : α * α' - β * β' = (α - β) * α' + β * (α' - β') := by ring
  rw [e]
  have h1 := coeffMulSumEqZero h h0Aux
  have h2 := coeffMulSumEqZero hβ h'
  have h3 := DegreeCoeffCond.add (DegreeCoeffCond.mono h1 (show m + k + 1 ≤ m + 1 + k by omega))
    (DegreeCoeffCond.mono h2 (show m + k + 1 ≤ m + (k + 1) by omega))
  rwa [add_zero] at h3
/-- 用归纳法证明DegreeCoeffCond等条件同时成立。 -/
theorem DegreeCoeffCond.pow {k : ℕ} {α β : MvPolynomial (Fin r) R} (h : DegreeCoeffCond (k + 1) α β) (h0 : DegreeCoeffCond k α
    0) (n : ℕ) :
    DegreeCoeffCond (n * k + 1) (α ^ n) (β ^ n) ∧ DegreeCoeffCond (n * k) (α ^ n) 0 := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun μ hμ => by simp at hμ⟩
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact ⟨DegreeCoeffCond.mul ih.1 ih.2 h h0, coeffMulSumEqZero ih.2 h0⟩
/-- 用归纳法证明DegreeCoeffCond等条件同时成立。 -/
theorem DegreeCoeffCond.prodMemCard_2 {ι : Type} (t : Finset ι) {α β : ι → MvPolynomial (Fin r) R} (n : ι → ℕ)
    (h : ∀ i ∈ t, DegreeCoeffCond 2 (α i) (β i)) (h0 : ∀ i ∈ t, DegreeCoeffCond 1 (α i) 0) :
    DegreeCoeffCond (∑ i ∈ t, n i + 1) (∏ i ∈ t, α i ^ n i) (∏ i ∈ t, β i ^ n i) ∧
      DegreeCoeffCond (∑ i ∈ t, n i) (∏ i ∈ t, α i ^ n i) 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun _ _ => rfl, fun μ hμ => by simp at hμ⟩
  | insert i t hi ih =>
    have hp := DegreeCoeffCond.pow (h i (Finset.mem_insert_self i t)) (h0 i (Finset.mem_insert_self i t)) (n
        i)
    simp only [mul_one] at hp
    have ih' := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      (fun j hj => h0 j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Finset.prod_insert hi]
    exact ⟨DegreeCoeffCond.mul hp.1 hp.2 ih'.1 ih'.2, coeffMulSumEqZero hp.2 ih'.2⟩
/-- 由整数约束推出DegreeCoeffCond。 -/
theorem sumMemFinsuppAntidiag {a : ℕ} {η : MvPolynomial (Fin r) R} (h : DegreeCoeffCond a η 0) :
    DegreeCoeffCond (a + 1) η (∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, monomial μ (η.coeff μ)) := by
  intro ν hν
  rw [coeff_sum]
  simp only [coeff_monomial]
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hν) with hlt | heq
  · rw [h ν hlt, show (0 : MvPolynomial (Fin r) R).coeff ν = 0 by simp]
    refine (Finset.sum_eq_zero fun μ hμ => ite_eq_right_iff.mpr fun hμν => ?_).symm
    subst hμν
    exfalso
    rw [Finset.mem_finsuppAntidiag] at hμ
    have : μ.degree = a := by rw [Finsupp.degree_eq_sum]; exact hμ.1
    omega
  · rw [Finset.sum_eq_single ν]
    · simp
    · intro μ _ hNeA
      exact ite_eq_right_iff.mpr fun h => absurd h hNeA
    · intro hν'
      exfalso
      apply hν'
      rw [Finset.mem_finsuppAntidiag]
      exact ⟨by rw [← Finsupp.degree_eq_sum]; exact heq, Finset.subset_univ _⟩
end ExpSr
section Taylor
variable {F : Type} [Field F] [NumberField F] {r : ℕ}
omit [NumberField F] in
/-- 用归纳法证明DegreeCoeffCond。 -/
theorem mvPolyAeval_19 (s : Fin r → 𝓞 F) (Q : MvPolynomial (Fin r) ℤ) :
    DegreeCoeffCond 1 (mvPolyAux_25 s Q) (C (aeval s Q)) := by
  intro μ hμ
  have hμ0 : μ = 0 := by
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hμ
    exact hμ
  subst hμ0
  rw [coeff_zero_C, ← constantCoeff_eq]
  unfold mvPolyAux_25
  induction Q using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]
omit [NumberField F] in
/-- 由map_add推出和式恒等式。 -/
theorem addEq_76 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    mvPolyAux_25 s (P + Q) = mvPolyAux_25 s P + mvPolyAux_25 s Q := map_add _ P Q
omit [NumberField F] in
/-- 由map_mul推出乘积恒等式。 -/
theorem mulEq_143 (s : Fin r → 𝓞 F) (P Q : MvPolynomial (Fin r) ℤ) :
    mvPolyAux_25 s (P * Q) = mvPolyAux_25 s P * mvPolyAux_25 s Q := map_mul _ P Q
omit [NumberField F] in
/-- 由map_sum推出和式恒等式。 -/
theorem mvPolyEq_104 {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin r) ℤ) :
    mvPolyAux_25 s (∑ i ∈ t, P i) = ∑ i ∈ t, mvPolyAux_25 s (P i) := map_sum _ P t
omit [NumberField F] in
/-- 化简后证明乘积恒等式。 -/
theorem mvPolyEq_92 {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin
    r) ℤ)
    (n : ι → ℕ) : mvPolyAux_25 s (∏ i ∈ t, P i ^ n i) = ∏ i ∈ t, mvPolyAux_25 s (P i) ^ n i := by
  simp only [mvPolyAux_25, map_prod, map_pow]
omit [NumberField F] in
/-- 由map_prod推出乘积恒等式。 -/
theorem prodEq_11 {ι : Type} (s : Fin r → 𝓞 F) (t : Finset ι) (P : ι → MvPolynomial (Fin r) ℤ) :
    mvPolyAux_25 s (∏ i ∈ t, P i) = ∏ i ∈ t, mvPolyAux_25 s (P i) := map_prod _ P t
omit [NumberField F] in
/-- 用归纳法证明所需的q存在。 -/
theorem existsMvPoly_3 {ι : Type} [Fintype ι] (s : Fin r → 𝓞 F)
    (κ : ι → MvPolynomial (Fin r) ℤ) (hκ : ∀ j, aeval s (κ j) = 0) (n : ℕ) (x : MvPolynomial (Fin
        r) ℤ)
    (hx : x ∈ Ideal.span (Set.range κ) ^ n) : ∃ q : (Fin n → ι) → 𝓞 F,
      DegreeCoeffCond (n + 1) (mvPolyAux_25 s x) (∑ f, C (q f) * mvPolyAux_25 s (∏ k, κ (f k))) := by
  classical
  have hOneStrictBound_3 : ∀ j, DegreeCoeffCond 1 (mvPolyAux_25 s (κ j)) 0 := fun j => by
    have h := mvPolyAeval_19 s (κ j)
    rwa [hκ j, map_zero] at h
  have hzeroA : ∀ α : MvPolynomial (Fin r) (𝓞 F), DegreeCoeffCond 0 α 0 := fun _ μ hμ => absurd hμ
      (Nat.not_lt_zero _)
  have hprodA : ∀ (i : ℕ) (f : Fin i → ι), DegreeCoeffCond i (mvPolyAux_25 s (∏ k, κ (f k))) 0 := by
    intro i
    induction i with
    | zero => exact fun _ => hzeroA _
    | succ i ih =>
      intro f
      have h := coeffMulSumEqZero (hOneStrictBound_3 (f 0)) (ih (fun k => f k.succ))
      rw [show 1 + i = i + 1 by omega] at h
      simpa only [Fin.prod_univ_succ, mvPolyAux_25, map_mul] using h
  have htermA : ∀ (i : ℕ) (q : (Fin i → ι) → 𝓞 F),
      DegreeCoeffCond i (∑ f, C (q f) * mvPolyAux_25 s (∏ k, κ (f k))) 0 := by
    intro i q
    have h := DegreeCoeffCond.mprA (m := i) (Finset.univ : Finset (Fin i → ι))
      (α := fun f => C (q f) * mvPolyAux_25 s (∏ k, κ (f k))) (β := fun _ => 0)
      (fun f _ => by simpa only [zero_add] using coeffMulSumEqZero (hzeroA (C (q f))) (hprodA i f))
    simpa only [Finset.sum_const_zero] using h
  refine Submodule.pow_induction_on_left' (M := Ideal.span (Set.range κ))
    (C := fun n x _ => ∃ q : (Fin n → ι) → 𝓞 F,
      DegreeCoeffCond (n + 1) (mvPolyAux_25 s x) (∑ f, C (q f) * mvPolyAux_25 s (∏ k, κ (f k)))) ?_ ?_ ?_ hx
  · intro Q
    refine ⟨fun _ => aeval s Q, ?_⟩
    simpa [mvPolyAux_25] using mvPolyAeval_19 s Q
  · rintro x y i - - ⟨q, hq⟩ ⟨q', hq'⟩
    refine ⟨q + q', ?_⟩
    have h := DegreeCoeffCond.add hq hq'
    rw [← Finset.sum_add_distrib] at h
    simpa only [mvPolyAux_25, map_add, Pi.add_apply, add_mul] using h
  · rintro m hm i x - ⟨q, hq⟩
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hm
    set A : MvPolynomial (Fin r) (𝓞 F) := ∑ j, C (aeval s (c j)) * mvPolyAux_25 s (κ j) with hAEqAdd
    set sm39 : MvPolynomial (Fin r) (𝓞 F) := ∑ f, C (q f) * mvPolyAux_25 s (∏ k, κ (f k)) with hBdefCore
    have hA : DegreeCoeffCond 2 (mvPolyAux_25 s (∑ j, c j * κ j)) A := by
      have h := DegreeCoeffCond.mprA (m := 2) (Finset.univ : Finset ι)
        (α := fun j => mvPolyAux_25 s (c j) * mvPolyAux_25 s (κ j))
        (β := fun j => C (aeval s (c j)) * mvPolyAux_25 s (κ j))
        (fun j _ => DegreeCoeffCond.mul (m := 0) (k := 1) (mvPolyAeval_19 s (c j)) (hzeroA _)
          (fun μ _ => rfl) (hOneStrictBound_3 j))
      rw [hAEqAdd]
      simpa only [mvPolyAux_25, map_sum, map_mul] using h
    have hA0Core : DegreeCoeffCond 1 A 0 := by
      have h := DegreeCoeffCond.mprA (m := 1) (Finset.univ : Finset ι)
        (α := fun j => C (aeval s (c j)) * mvPolyAux_25 s (κ j)) (β := fun _ => 0)
        (fun j _ => by simpa only [zero_add] using coeffMulSumEqZero (hzeroA (C (aeval s (c j)))) (hOneStrictBound_3
            j))
      rw [hAEqAdd]
      simpa only [Finset.sum_const_zero] using h
    have hm0 : DegreeCoeffCond 1 (mvPolyAux_25 s (∑ j, c j * κ j)) 0 := DegreeCoeffCond.trans' (DegreeCoeffCond.mono hA (by
        norm_num)) hA0Core
    have hx0 : DegreeCoeffCond i (mvPolyAux_25 s x) 0 := DegreeCoeffCond.trans' (DegreeCoeffCond.mono hq (Nat.le_succ i)) (htermA i q)
    have h := DegreeCoeffCond.mul (m := 1) (k := i) hA hm0 hq hx0
    rw [show 1 + i + 1 = i.succ + 1 by omega] at h
    refine ⟨fun g => aeval s (c (g 0)) * q (fun k => g k.succ), ?_⟩
    have hsum : A * sm39 = ∑ g : Fin (i + 1) → ι,
        C (aeval s (c (g 0)) * q (fun k => g k.succ)) * mvPolyAux_25 s (∏ k, κ (g k)) := by
      rw [hAEqAdd, hBdefCore, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
      refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (i + 1) => ι) _ _ ?_
      rintro ⟨j, f⟩
      simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ, Fin.cons_succ,
        mvPolyAux_25, map_mul]
      ring
    rw [← hsum]
    simpa only [mvPolyAux_25, map_mul] using h
end Taylor
section Bounds
variable {r : ℕ} {ℓ : ℝ}
/-- 由h.1推出DegreeOfCoeffCond。 -/
theorem DegreeOfCoeffCond.mono {k k' : ℕ} {P : MvPolynomial (Fin r) ℤ} {B B' : ℝ} (h : DegreeOfCoeffCond ℓ k P B) (hk :
    k ≤ k')
    (hB : B ≤ B') : DegreeOfCoeffCond ℓ k' P B' :=
  ⟨fun i => (h.1 i).trans hk, fun μ => (h.2 μ).trans hB⟩
/-- 逐步推得DegreeOfCoeffCond。 -/
theorem DegreeOfCoeffCond.add {k : ℕ} {P P' : MvPolynomial (Fin r) ℤ} {B B' : ℝ} (h : DegreeOfCoeffCond ℓ k P B)
    (h' : DegreeOfCoeffCond ℓ k P' B') : DegreeOfCoeffCond ℓ k (P + P') (B + B') := by
  refine ⟨fun i => (degreeOf_add_le i P P').trans (max_le (h.1 i) (h'.1 i)), fun μ => ?_⟩
  rw [show (P + P').coeff μ = P.coeff μ + P'.coeff μ by simp, Int.cast_add]
  calc |((P.coeff μ : ℤ) : ℝ) + ((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|((P.coeff μ : ℤ) : ℝ)| + |((P'.coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) :=
        mul_le_mul_of_nonneg_right (abs_add_le _ _) (Real.exp_pos _).le
    _ = |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) + |((P'.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ
        * μ.degree) :=
        (add_mul) _ _ _
    _ ≤ B + B' := add_le_add (h.2 μ) (h'.2 μ)
/-- 用归纳法证明DegreeOfCoeffCond。 -/
theorem DegreeOfCoeffCond.mprA {ι : Type} {k : ℕ} (t : Finset ι) {P : ι → MvPolynomial (Fin r) ℤ} {B : ι → ℝ}
    (h : ∀ i ∈ t, DegreeOfCoeffCond ℓ k (P i) (B i)) : DegreeOfCoeffCond ℓ k (∑ i ∈ t, P i) (∑ i ∈ t, B i) := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨fun i => by simp [degreeOf_zero], fun μ => by simp⟩
  | @insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact DegreeOfCoeffCond.add (h j (Finset.mem_insert_self j t)) (ih fun i hi => h i
        (Finset.mem_insert_of_mem hi))
/-- 改写后证明DegreeOfCoeffCond。 -/
theorem degreeOfOneCoeffOne : DegreeOfCoeffCond (r := r) ℓ 0 1 1 := by
  classical
  refine ⟨fun i => by simp [degreeOf_one], fun μ => ?_⟩
  rw [coeff_one]
  split_ifs with hμ
  · subst hμ
    simp
  · simp
/-- 用归纳法证明DegreeOfCoeffCond。 -/
theorem DegreeOfCoeffCond.pow
    (hmul : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), DegreeOfCoeffCond ℓ k P B → DegreeOfCoeffCond ℓ k'
        P' B' →
      DegreeOfCoeffCond ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')))
    {p : MvPolynomial (Fin r) ℤ} {k : ℕ} {b : ℝ} (hb : 0 ≤ b) (h : DegreeOfCoeffCond ℓ k p b) (n : ℕ) :
    DegreeOfCoeffCond ℓ (n * k) (p ^ n) (b ^ n * Real.exp (k * r * (n : ℝ) ^ 2)) := by
  induction n with
  | zero => simpa using (degreeOfOneCoeffOne (r := r) (ℓ := ℓ))
  | succ n ih =>
    have h1 := hmul (n * k) k (p ^ n) p _ _ ih h
    rw [← pow_succ] at h1
    refine DegreeOfCoeffCond.mono h1 (le_of_eq (by ring)) ?_
    have hMulNonneg : (0 : ℝ) ≤ k * r := by positivity
    calc Real.exp (((n * k : ℕ) : ℝ) * r) * (b ^ n * Real.exp (k * r * (n : ℝ) ^ 2) * b)
        = b ^ (n + 1) * Real.exp (((n * k : ℕ) : ℝ) * r + k * r * (n : ℝ) ^ 2) := by
          rw [Real.exp_add, pow_succ]; ring
      _ ≤ b ^ (n + 1) * Real.exp (k * r * ((n + 1 : ℕ) : ℝ) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hb _)
          push_cast
          nlinarith [mul_nonneg hMulNonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
/-- 用归纳法证明DegreeOfCoeffCond。 -/
theorem DegreeOfCoeffCond.prodMemCard_2
    (hmul : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), DegreeOfCoeffCond ℓ k P B → DegreeOfCoeffCond ℓ k'
        P' B' →
      DegreeOfCoeffCond ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')))
    {ι : Type} (t : Finset ι) (p : ι → MvPolynomial (Fin r) ℤ) (n : ι → ℕ) {k : ℕ} {b : ℝ} (hb : 0
        ≤ b)
    (h : ∀ i ∈ t, DegreeOfCoeffCond ℓ k (p i) b) :
    DegreeOfCoeffCond ℓ ((∑ i ∈ t, n i) * k) (∏ i ∈ t, p i ^ n i)
      (b ^ (∑ i ∈ t, n i) * Real.exp (k * r * ((∑ i ∈ t, n i : ℕ) : ℝ) ^ 2)) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (degreeOfOneCoeffOne (r := r) (ℓ := ℓ))
  | @insert j t hj ih =>
    have ih' := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    set N := ∑ i ∈ t, n i
    set m := n j
    have hp := DegreeOfCoeffCond.pow hmul hb (h j (Finset.mem_insert_self j t)) m
    rcases Nat.eq_zero_or_pos m with hm | hm
    · rw [hm, pow_zero, one_mul, zero_add]
      exact ih'
    · have h1 := hmul (N * k) (m * k) _ _ _ _ ih' hp
      rw [mul_comm (∏ i ∈ t, p i ^ n i)] at h1
      refine DegreeOfCoeffCond.mono h1 (le_of_eq (by ring)) ?_
      have hMulNonneg : (0 : ℝ) ≤ k * r := by positivity
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have hN : (0 : ℝ) ≤ N := by positivity
      calc Real.exp (((N * k : ℕ) : ℝ) * r) * (b ^ N * Real.exp (k * r * (N : ℝ) ^ 2) *
            (b ^ m * Real.exp (k * r * (m : ℝ) ^ 2)))
          = b ^ (m + N) * Real.exp (((N * k : ℕ) : ℝ) * r + k * r * (N : ℝ) ^ 2 + k * r * (m : ℝ)
              ^ 2) := by
            rw [Real.exp_add, Real.exp_add, pow_add]; ring
        _ ≤ b ^ (m + N) * Real.exp (k * r * ((m + N : ℕ) : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg hb _)
            push_cast
            nlinarith [mul_nonneg (mul_nonneg hMulNonneg hN) (by linarith : (0 : ℝ) ≤ 2 * m - 1)]
end Bounds
end Arithmetic.AllDegreesForm.DegreeOfOneDegreeOfZero
end
end

/- P.M80423 -/
/- 用整数环的生成元和分母控制代数整数的大小。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm
open NumberField Module MvPolynomial DegreeOfOneDegreeOfZero
section Field
variable (F : Type) [Field F] [NumberField F]
/-- 由h1推出logRootDiscriminant非负。 -/
private theorem valueNonneg_250 : 0 ≤ logRootDiscriminant F := by
  unfold logRootDiscriminant
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    exact_mod_cast this
  exact div_nonneg (Real.log_nonneg h1) (Nat.cast_nonneg _)
/-- 由多项式不等式推出维数的上界。 -/
private theorem unfoldFinrankLe : 2 ≤ finrankExp F := by
  unfold finrankExp
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp (valueNonneg_250 F)
  have hd2Core : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
  nlinarith
/-- 由线性关系推出logAux_4至少为一。 -/
private theorem oneBound_57 : 1 ≤ logAux_4 F := by
  unfold logAux_4
  have h6Aux : (1 : ℝ) ≤ Real.log 6 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h3 : Real.log 6 ≤ Real.log (3 * finrankExp F) :=
    Real.log_le_log (by norm_num) (by linarith [unfoldFinrankLe F])
  linarith [valueNonneg_250 F]
/-- 由多项式不等式推出维数的上界。 -/
private theorem finrankLeExpLog : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ expLog F := by
  unfold expLog
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  set L := Real.log (finrank ℚ F) with hL
  have hL0Aux : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F))
  have h8Aux : (8 : ℝ) ≤ Real.exp 4 := by
    have h2 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith
  have hsq : (finrank ℚ F : ℝ) ^ 2 = Real.exp (2 * L) := by
    rw [show 2 * L = (2 : ℕ) * L by norm_num, Real.exp_nat_mul, hL, Real.exp_log hd]
  calc 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp 4 * Real.exp (2 * L) := by
        rw [hsq]; exact mul_le_mul_of_nonneg_right h8Aux (Real.exp_pos _).le
    _ = Real.exp (4 + 2 * L) := by rw [Real.exp_add]
    _ ≤ Real.exp (4 * (1 + L) ^ 2) := Real.exp_le_exp.2 (by nlinarith)
variable {F}
/-- 改写后证明共轭绝对值的上界。 -/
private theorem houseBound_31 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq w x]
  simpa [house] using norm_le_pi_norm (canonicalEmbedding F x) w.embedding
/-- 改写后证明共轭绝对值的上界。 -/
private theorem numberFieldLeR {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _
variable (F)
/-- 由多项式不等式推出所需的δ存在。 -/
private theorem differentIdealNeHouse_2 : ∃ δ : 𝓞 F, δ ∈ differentIdeal ℤ (𝓞 F) ∧ δ ≠ 0 ∧
    house (δ : F) ≤ Real.exp (logAux_4 F) ∧ house ((δ : F)⁻¹) ≤ 1 := by
  classical
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hD : (0 : ℝ) < |(discr F : ℝ)| := by
    have := Int.one_le_abs (discr_ne_zero F)
    have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast this
    linarith
  have hNeA : ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) :
      FractionalIdeal (nonZeroDivisors (𝓞 F)) F) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.2 differentIdeal_ne_bot
  have hnorm : ((FractionalIdeal.absNorm
      ((differentIdeal ℤ (𝓞 F) : Ideal (𝓞 F)) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) :
          ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (logRootDiscriminant F) ^ w.mult := by
    rw [FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F),
        Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]
    unfold logRootDiscriminant
    rw [mul_div_cancel₀ _ hd.ne', Real.exp_log hD]
    exact le_of_eq (by simp [Nat.cast_natAbs])
  obtain ⟨u, hu, hbal_2⟩ := hnormValuePos F _ (fun _ => Real.exp (logRootDiscriminant F)) hNeA
    (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, hδ, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have hμ := unfoldFinrankLe F
  have he : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp (valueNonneg_250 F)
  have hlowAux : ∀ w : InfinitePlace F, 1 ≤ w (δ : F) := fun w => by
    have := (hbal_2 w).1
    have h2 : 1 ≤ finrankExp F * Real.exp (logRootDiscriminant F) := by nlinarith
    exact h2.trans this
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  refine ⟨δ, hδ, ?_, ?_, ?_⟩
  · rintro rfl
    have := hlowAux (InfinitePlace.mk σ)
    simp only [map_zero] at this
    norm_num at this
  · refine numberFieldLeR fun w => (hbal_2 w).2.trans (le_of_eq ?_)
    unfold logAux_4
    rw [Real.exp_add, Real.exp_log (by linarith)]
  · refine numberFieldLeR fun w => ?_
    rw [map_inv₀]
    exact inv_le_one_of_one_le₀ (hlowAux w)
end Field
section ExpHalfOneLeFloorIff
/-- 用外延性验证基数的上界。 -/
private theorem finsuppAntidiagLeCard (r a : ℕ) :
    ((Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a).card : ℝ) ≤ ((a : ℝ) + 1) ^ r := by
  classical
  have hle : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a, ∀ i, μ i < a + 1 := by
    intro μ hμ i
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := Finset.single_le_sum (f := (μ : Fin r → ℕ)) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ i)
    rw [hμ.1] at h
    omega
  have hcard : (Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a).card ≤ (a + 1) ^ r := by
    calc _ ≤ (Finset.univ : Finset (Fin r → Fin (a + 1))).card := by
          refine Finset.card_le_card_of_injOn
            (fun μ i => if h : μ i < a + 1 then (⟨μ i, h⟩ : Fin (a + 1)) else 0)
                (by intro _ _; simp) ?_
          intro μ hμ ν hν hμν
          ext i
          have h := congrFun hμν i
          simpa [hle μ hμ i, hle ν hν i] using h
      _ = (a + 1) ^ r := by simp
  exact_mod_cast hcard
/-- 由多项式不等式推出指数的上界。 -/
private theorem expBound_113 (a r : ℕ) (Λ B D N : ℝ) (hΛ : 1 ≤ Λ) (hr : (r : ℝ) ≤ Λ) (hB : 1 ≤ B)
    (hD0 : 0 ≤ D)
    (hD : D ≤ Real.exp Λ) (hN : N ≤ ((a : ℝ) + 1) ^ r) :
    (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) +
      N * (Real.exp r * ((D * (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) +
            Real.exp (2 * Λ)) *
        (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) ≤
    Real.exp (70 * (a + 1) ^ 2 * Λ) * B := by
  have hL0Aux : 0 ≤ Λ := by linarith
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hB0 : 0 ≤ B := by linarith
  have hPowEqPowLePowRight_3 : 2 ≤ Real.exp Λ := by linarith [Real.add_one_le_exp Λ]
  have hExpEqBy_14 : (4 : ℝ) ≤ Real.exp 2 := by
    have h1 := Real.add_one_le_exp 1
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  have h4 : (4 : ℝ) ^ (r * a) ≤ Real.exp (2 * a * Λ) := by
    calc (4 : ℝ) ^ (r * a) ≤ Real.exp 2 ^ (r * a) := pow_le_pow_left₀ (by norm_num) hExpEqBy_14 _
      _ = Real.exp (((r * a : ℕ) : ℝ) * 2) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (2 * a * Λ) := Real.exp_le_exp.2
          (by push_cast; nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hN' : N ≤ Real.exp (a * Λ) := by
    calc N ≤ ((a : ℝ) + 1) ^ r := hN
      _ ≤ Real.exp a ^ r := pow_le_pow_left₀ (by positivity)
          (by linarith [Real.add_one_le_exp (a : ℝ)]) _
      _ = Real.exp (r * a) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp (a * Λ) := Real.exp_le_exp.2
          (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hr' : Real.exp r ≤ Real.exp Λ := Real.exp_le_exp.2 hr
  have h8Aux : Real.exp (8 * Λ) ^ a = Real.exp (a * (8 * Λ)) := (Real.exp_nat_mul _ _).symm
  have hOrderBound : Real.exp (40 * Λ) ^ a = Real.exp (a * (40 * Λ)) := (Real.exp_nat_mul _ _).symm
  have hExpEq_58 : Real.exp (2 * r * a ^ 2) ≤ Real.exp (2 * a ^ 2 * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have hExpEq_59 : Real.exp (2 * (a * 2) * r) ≤ Real.exp (4 * a * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr ha])
  have hExpEq_77 : Real.exp (4 * r * a ^ 2) ≤ Real.exp (4 * a ^ 2 * Λ) :=
    Real.exp_le_exp.2 (by nlinarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))])
  have two : ∀ E x y : ℝ, x ≤ B * Real.exp E → y ≤ B * Real.exp E → x + y ≤
      B * Real.exp (E + Λ) := by
    intro E x y hx hy
    have := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_3 (mul_nonneg hB0 (Real.exp_pos E).le)
    rw [Real.exp_add]
    nlinarith only [this, hx, hy]
  have one_le : ∀ E : ℝ, 0 ≤ E → ∀ x : ℝ, x ≤ Real.exp E → x ≤ B * Real.exp E := by
    intro E _ x hx
    nlinarith only [Real.exp_pos E, hx, hB]
  rw [h8Aux, hOrderBound]
  have hinAux : D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ) ≤ Real.exp ((a + 3) * Λ) := by
    have e1 : Real.exp Λ * Real.exp ((a + 1) * Λ) = Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have e2 : Real.exp (2 * Λ) ≤ Real.exp ((a + 2) * Λ) := Real.exp_le_exp.2
        (by nlinarith only [mul_nonneg ha hL0Aux, mul_nonneg (sq_nonneg (a : ℝ)) hL0Aux, hL0Aux])
    have e3A : Real.exp ((a + 3) * Λ) = Real.exp Λ * Real.exp ((a + 2) * Λ) := by
      rw [← Real.exp_add]; ring_nf
    have e4 := mul_le_mul_of_nonneg_right hD (Real.exp_pos ((a + 1) * Λ)).le
    have e5 := mul_le_mul_of_nonneg_right hPowEqPowLePowRight_3 (Real.exp_pos ((a + 2) * Λ)).le
    nlinarith only [e1, e2, e3A, e4, e5]
  have coefficientNormAux : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
      (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp r * ((D * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
        (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul hr'
          (mul_le_mul hinAux (mul_le_mul_of_nonneg_left hExpEq_58 (Real.exp_pos _).le)
        (by positivity) (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le) (by positivity)
            (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp Λ * (Real.exp ((a + 3) * Λ) *
          (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) =
              Real.exp ((2 * a ^ 2 + 11 * a + 4) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    refine one_le _ (by positivity) _ (hle.trans (heq.le.trans (Real.exp_le_exp.2 ?_)))
    nlinarith only [mul_nonneg ha hL0Aux, mul_nonneg (sq_nonneg (a : ℝ)) hL0Aux, hL0Aux]
  have hEb : B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
      B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) := by
    have hle : (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
        (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * r * a ^ 2)))) ≤
        Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) := by
      refine mul_le_mul h4 (mul_le_mul_of_nonneg_left (mul_le_mul hExpEq_59
        (mul_le_mul_of_nonneg_left hExpEq_58 (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le)
        (Real.exp_pos _).le) (by positivity) (Real.exp_pos _).le
    have heq : Real.exp (2 * a * Λ) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (4 * a * Λ) * (Real.exp (a * (8 * Λ)) * Real.exp (2 * a ^ 2 * Λ)))) =
        Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ) := by
      simp only [← Real.exp_add]; ring_nf
    have hE : 0 ≤ (2 * a ^ 2 + 15 * a + 1) * Λ := by positivity
    refine two _ _ _ ?_ (one_le _ hE _ (hle.trans heq.le))
    exact le_mul_of_one_le_right hB0 (Real.one_le_exp hE)
  set MatrixMulApplyCond := B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
      (Real.exp (2 * (a * 2) * r) * (Real.exp (a * (8 * Λ)) * Real.exp
          (2 * r * a ^ 2)))) with expAux_165
  have hFinsuppAntidiag : 0 ≤ MatrixMulApplyCond := by positivity
  have dirAux_12 : D * MatrixMulApplyCond + Real.exp (2 * Λ) ≤ B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) := by
    have hMap_3 : Real.exp Λ * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ) =
        Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← Real.exp_add]; ring_nf
    refine two _ _ _ ?_ (one_le _ (by positivity) _ (Real.exp_le_exp.2
        (by nlinarith only [mul_nonneg ha hL0Aux, mul_nonneg (sq_nonneg (a : ℝ)) hL0Aux, hL0Aux])))
    calc D * MatrixMulApplyCond ≤ Real.exp Λ * (B * Real.exp ((2 * a ^ 2 + 15 * a + 1) * Λ + Λ)) :=
          mul_le_mul hD hEb hFinsuppAntidiag (Real.exp_pos _).le
      _ = B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ) := by rw [← hMap_3]; ring
  have hT2Core : N * (Real.exp r * ((D * MatrixMulApplyCond + Real.exp (2 * Λ)) *
      (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤
          B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
    have hle : N * (Real.exp r * ((D * MatrixMulApplyCond + Real.exp (2 * Λ)) *
        (Real.exp (a * (40 * Λ)) * Real.exp (4 * r * a ^ 2)))) ≤
        Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) *
          (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
      refine mul_le_mul hN' (mul_le_mul hr'
          (mul_le_mul dirAux_12 (mul_le_mul_of_nonneg_left hExpEq_77 (Real.exp_pos _).le)
        (by positivity) (by positivity)) (by positivity) (Real.exp_pos _).le) (by positivity)
            (Real.exp_pos _).le
    have heq : Real.exp (a * Λ) * (Real.exp Λ * ((B * Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ)) *
          (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) =
              B * Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) := by
      have : Real.exp ((6 * a ^ 2 + 56 * a + 5) * Λ) = Real.exp (a * Λ) * (Real.exp Λ *
          (Real.exp ((2 * a ^ 2 + 15 * a + 3) * Λ + Λ) *
              (Real.exp (a * (40 * Λ)) * Real.exp (4 * a ^ 2 * Λ)))) := by
        simp only [← Real.exp_add]; ring_nf
      rw [this]; ring
    exact hle.trans heq.le
  have hsum := two _ _ _ coefficientNormAux hT2Core
  refine hsum.trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hB0
  nlinarith only [mul_nonneg ha hL0Aux, mul_nonneg (sq_nonneg (a : ℝ)) hL0Aux, hL0Aux]
end ExpHalfOneLeFloorIff
/-- 由多项式不等式推出该结论。 -/
theorem sizeLog : ArithAllDegreesFormCond_31 := by
  intro hN hV hK hD hPow F _ _ r a s ℓ Λ B hP hB P matrixAux_954 hle
  classical
  obtain ⟨hValueNonneg_25, hMulBound_27, hΛ⟩ := hP.size
  have hs := hP.normLeHeight
  have diffExp : 0 ≤ Real.log (expLog F) := by unfold expLog; rw [Real.log_exp]; positivity
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hLogEqBy_23 : logAux_4 F ≤ Λ := by linarith
  have realAux_47 : 1 ≤ Λ := (oneBound_57 F).trans hLogEqBy_23
  have hDegree : (r : ℝ) ≤ Λ := by linarith [oneBound_57 F]
  have hbl : 8 * (finrank ℚ F : ℝ) ^ 2 ≤ Real.exp Λ := by
    refine (finrankLeExpLog F).trans ?_
    calc expLog F = Real.exp (Real.log (expLog F)) :=
          (Real.exp_log (by unfold expLog; positivity)).symm
      _ ≤ Real.exp Λ := Real.exp_le_exp.2 (by linarith [oneBound_57 F])
  obtain ⟨δ, hByEq_23, hMvPolyDistinct_6, hMinLeRightEq, hAlgOfSizeEq_3⟩ := differentIdealNeHouse_2 F
  have hHouseEqExpLeExp_2 : house (δ : F) ≤ Real.exp Λ := hMinLeRightEq.trans (Real.exp_le_exp.2 hLogEqBy_23)
  choose RangeIsAlgClosedCond finsuppAntidiagAux_2 finsuppAntidiagAux using hD F r s ℓ Λ δ hP hByEq_23 hHouseEqExpLeExp_2
  have hsurj : Function.Surjective (valueAux s) := fun x => (hP.matrixCard.lift x).imp fun c hc => hc.1
  have hmem := hPow F r a s δ hMvPolyDistinct_6 hsurj (fun i => ⟨RangeIsAlgClosedCond i, finsuppAntidiagAux_2 i⟩) P matrixAux_954
  obtain ⟨κ, hFinsuppAntidiag_2, hLogFactorial⟩ := hK F r s ℓ Λ hP
  have hValueNonneg_22 : ∀ j, aeval s (κ j) = 0 := fun j => by
    have h : κ j ∈ evalEqZero_4 s := hFinsuppAntidiag_2 ▸ Ideal.subset_span ⟨j, rfl⟩
    exact RingHom.mem_ker.1 h
  rw [← hFinsuppAntidiag_2] at hmem
  obtain ⟨q, hq⟩ := existsMvPoly_3 s κ hValueNonneg_22 a P hmem
  have hAddStrictBound_2 : δ ^ a ≠ 0 := pow_ne_zero _ hMvPolyDistinct_6
  choose c hc using fun f => huFractionalIdeal F (q f) (δ ^ a) hAddStrictBound_2
  obtain ⟨ofRealMulVec, hxr⟩ : ∃ ofRealMulVec : (Fin a → Fin (4 ^ r)) → 𝓞 F, ∀ f, ofRealMulVec f = q f - c f * δ ^ a :=
      ⟨_, fun _ => rfl⟩
  have hFinrankExpEqBy : finrankExp F ≤ Real.exp Λ := by
    refine le_trans ?_ (Real.exp_le_exp.2 hLogEqBy_23)
    unfold logAux_4
    rw [Real.exp_add, Real.exp_log (by linarith [unfoldFinrankLe F])]
    have := Real.one_le_exp (valueNonneg_250 F)
    nlinarith [unfoldFinrankLe F]
  have hHouseEqBy_11 : ∀ f, house ((ofRealMulVec f : 𝓞 F) : F) ≤ Real.exp ((a + 1) * Λ) := by
    intro f
    have hHouseEqBy_10 : house (((δ ^ a : 𝓞 F)) : F) ≤ Real.exp (a * Λ) := by
      push_cast
      calc house ((δ : F) ^ a) ≤ house (δ : F) ^ a := (house_pow _ _).le
        _ ≤ Real.exp Λ ^ a := pow_le_pow_left₀ (house_nonneg _) hHouseEqExpLeExp_2 a
        _ = Real.exp (a * Λ) := (Real.exp_nat_mul Λ a).symm
    apply numberFieldLeR
    intro w
    rw [hxr f]
    calc w ((q f - c f * δ ^ a : 𝓞 F) : F) ≤ finrankExp F * w ((δ ^ a : 𝓞 F) : F) := hc f w
      _ ≤ Real.exp Λ * Real.exp (a * Λ) :=
          mul_le_mul hFinrankExpEqBy ((houseBound_31 w _).trans hHouseEqBy_10) (by positivity) (by positivity)
      _ = Real.exp ((a + 1) * Λ) := by rw [← Real.exp_add]; ring_nf
  have hMulLeOne_3 : ∀ j, DegreeCoeffCond 1 (mvPolyAux_25 s (κ j)) 0 := fun j => by
    simpa [hValueNonneg_22 j] using mvPolyAeval_19 s (κ j)
  have hOneLeMul_2 : ∀ f : Fin a → Fin (4 ^ r), DegreeCoeffCond a (mvPolyAux_25 s (∏ k, κ (f k))) 0 := fun f => by
    have h := (DegreeCoeffCond.prodMemCard_2 Finset.univ (α := fun k => mvPolyAux_25 s (κ (f k)))
      (β := fun k => mvPolyAux_25 s (κ (f k))) (fun _ => 1) (fun k _ => fun _ _ => rfl)
          (fun k _ => hMulLeOne_3 (f k))).2
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h
    rwa [prodEq_11]
  obtain ⟨specCommRingCat_9, hValueNonneg_4⟩ : ∃ η : MvPolynomial (Fin r) (𝓞 F), η = ∑ f,
      C (c f) * mvPolyAux_25 s (∏ k, κ (f k)) :=
    ⟨_, rfl⟩
  have hValueNonneg_21 : DegreeCoeffCond a specCommRingCat_9 0 := by
    have h := DegreeCoeffCond.mprA Finset.univ (fun f _ => DegreeCoeffCond.polyAbs (c f) (hOneLeMul_2 f))
    simpa [← hValueNonneg_4] using h
  have hsplit : (∑ f, C (q f) * mvPolyAux_25 s (∏ k, κ (f k))) =
      ∑ f, C (ofRealMulVec f) * mvPolyAux_25 s (∏ k, κ (f k)) + C (δ ^ a) * specCommRingCat_9 := by
    rw [hValueNonneg_4, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hxr f]
    simp only [map_sub, map_mul]
    ring
  have hmainA : DegreeCoeffCond (a + 1) (mvPolyAux_25 s P)
      (∑ f, C (ofRealMulVec f) * mvPolyAux_25 s (∏ k, κ (f k)) + C (δ ^ a) * specCommRingCat_9) :=
    hsplit ▸ hq
  have hhom := sumMemFinsuppAntidiag hValueNonneg_21
  have hMvPolyEq_67 : ∀ i, DegreeCoeffCond 1 (mvPolyAux_25 s (RangeIsAlgClosedCond i)) 0 := fun i => by
    refine DegreeCoeffCond.trans' (DegreeCoeffCond.mono (finsuppAntidiagAux_2 i) (by norm_num)) ?_
    intro μ hμ
    have : μ = 0 := by rwa [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hμ
    subst this
    simp [coeff_C_mul, coeff_X]
  have hPi : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
      DegreeCoeffCond (a + 1) (mvPolyAux_25 s (∏ i, RangeIsAlgClosedCond i ^ μ i)) (C (δ ^ a) * monomial μ 1) ∧
      DegreeCoeffCond a (mvPolyAux_25 s (∏ i, RangeIsAlgClosedCond i ^ μ i)) 0 := by
    intro μ hμ
    rw [Finset.mem_finsuppAntidiag] at hμ
    have h := DegreeCoeffCond.prodMemCard_2 Finset.univ (α := fun i => mvPolyAux_25 s (RangeIsAlgClosedCond i)) (β := fun i => C δ * X i)
      (fun i => μ i) (fun i _ => finsuppAntidiagAux_2 i) (fun i _ => hMvPolyEq_67 i)
    simp only [hμ.1] at h
    have e2 : (∏ i, (C δ * X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) = C (δ ^ a) * monomial μ 1 := by
      have hm : (monomial μ (1 : 𝓞 F)) = ∏ i, (X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i := by
        rw [monomial_eq, C_1, one_mul, Finsupp.prod_fintype]
        intro i; simp
      rw [hm, ← hμ.1, ← Finset.prod_pow_eq_pow_sum, map_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [mul_pow, map_pow]
    rw [mvPolyEq_92, ← e2]
    exact h
  have hlift : ∀ x : 𝓞 F, ∃ Q : MvPolynomial (Fin r) ℤ,
      DegreeOfCoeffCond ℓ 1 Q (8 * (finrank ℚ F : ℝ) ^ 2 * house (x : F) + Real.exp (2 * Λ)) ∧
          aeval s Q = x := by
    intro x
    obtain ⟨ofRealIdentity, hcx, hw⟩ := hV F r s ℓ Λ hP x
    obtain ⟨Q, hQ, hQs⟩ := (hN F r 1 1 1 s ℓ _ 0 hs).2.2 ofRealIdentity hw
    exact ⟨Q, hQ, hQs.trans hcx⟩
  choose Lx hOneLeLog hliftAux_3 using fun f => hlift (ofRealMulVec f)
  choose Le hLe hliftCoeff using fun μ : Fin r →₀ ℕ => hlift (specCommRingCat_9.coeff μ)
  have hmulN : ∀ (k k' : ℕ) (P P' : MvPolynomial (Fin r) ℤ) (B B' : ℝ), DegreeOfCoeffCond ℓ k P B →
      DegreeOfCoeffCond ℓ k' P' B' →
      DegreeOfCoeffCond ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) :=
    fun k k' P P' B B' => (hN F r k k' 0 s ℓ B B' hs).2.1 P P'
  have hKle : ∀ f : Fin a → Fin (4 ^ r), DegreeOfCoeffCond ℓ (a * 2) (∏ k, κ (f k))
      (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := fun f => by
    have h := DegreeOfCoeffCond.prodMemCard_2 hmulN Finset.univ (fun k => κ (f k)) (fun _ => 1) (k := 2)
      (Real.exp_pos _).le (fun k _ => hLogFactorial (f k))
    simp only [pow_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        mul_one] at h
    convert h using 2
  refine ⟨∑ f, Lx f * ∏ k, κ (f k) +
    ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i, RangeIsAlgClosedCond i ^ μ i, ?_, ?_⟩
  · have h1 : DegreeCoeffCond (a + 1) (mvPolyAux_25 s (∑ f, Lx f * ∏ k, κ (f k)))
        (∑ f, C (ofRealMulVec f) * mvPolyAux_25 s (∏ k, κ (f k))) := by
      rw [mvPolyEq_104]
      refine DegreeCoeffCond.mprA _ fun f _ => ?_
      rw [mulEq_143]
      have h := DegreeCoeffCond.mul (m := 0) (k := a) (α := mvPolyAux_25 s (Lx f)) (β := C (ofRealMulVec f))
        (by simpa [hliftAux_3 f] using mvPolyAeval_19 s (Lx f))
            (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (fun _ _ => rfl) (hOneLeMul_2 f)
      rwa [zero_add] at h
    have h2 : DegreeCoeffCond (a + 1) (mvPolyAux_25 s (∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, Le μ * ∏ i,
        RangeIsAlgClosedCond i ^ μ i))
        (C (δ ^ a) * ∑ μ ∈ Finset.finsuppAntidiag Finset.univ a, monomial μ (specCommRingCat_9.coeff μ)) := by
      rw [mvPolyEq_104, Finset.mul_sum]
      refine DegreeCoeffCond.mprA _ fun μ hμ => ?_
      rw [mulEq_143]
      have h := DegreeCoeffCond.mul (m := 0) (k := a) (α := mvPolyAux_25 s (Le μ)) (β := C (specCommRingCat_9.coeff μ))
        (by simpa [hliftCoeff μ] using mvPolyAeval_19 s (Le μ))
            (fun μ hμ => absurd hμ (Nat.not_lt_zero _))
        (hPi μ hμ).1 (hPi μ hμ).2
      rw [zero_add] at h
      convert h using 1
      rw [C_mul_monomial, C_mul_monomial, C_mul_monomial, mul_one, mul_comm]
    have h3 := DegreeCoeffCond.polyAbs (δ ^ a) (DegreeCoeffCond.symm' hhom)
    have h4 := DegreeCoeffCond.add h1 (DegreeCoeffCond.trans' h2 h3)
    rw [← addEq_76] at h4
    exact DegreeCoeffCond.trans' h4 (DegreeCoeffCond.symm' hmainA)
  · have coefficientNormAux : ∀ f : Fin a → Fin (4 ^ r), DegreeOfCoeffCond ℓ (4 * a + 1) (Lx f * ∏ k, κ (f k))
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 * Real.exp ((a + 1) * Λ) + Real.exp (2 * Λ)) *
          (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := fun f => by
      have h := hmulN 1 (a * 2) _ _ _ _ (hOneLeLog f) (hKle f)
      refine DegreeOfCoeffCond.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact hHouseEqBy_11 f
    have hS1 := DegreeOfCoeffCond.mprA Finset.univ (fun f _ => coefficientNormAux f)
    have hcoefCore : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        house ((specCommRingCat_9.coeff μ : 𝓞 F) : F) ≤ B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
      intro μ hμ
      have hdegAux : μ.degree = a := by
        rw [Finset.mem_finsuppAntidiag] at hμ; rw [Finsupp.degree_eq_sum]; exact hμ.1
      have hc := hmainA μ (by omega)
      have hc' : (mvPolyAux_25 s P).coeff μ =
          ∑ f, ofRealMulVec f * (mvPolyAux_25 s (∏ k, κ (f k))).coeff μ + δ ^ a * specCommRingCat_9.coeff μ := by
        rw [hc, show ∀ p q : MvPolynomial (Fin r) (𝓞 F), (p + q).coeff μ =
            p.coeff μ + q.coeff μ from
          fun p q => by simp, coeff_sum, coeff_C_mul]
        simp only [coeff_C_mul]
      have hMvPolyEq_17 : (δ : F) ≠ 0 := by exact_mod_cast hMvPolyDistinct_6
      have he : ((specCommRingCat_9.coeff μ : 𝓞 F) : F) = ((δ : F)⁻¹) ^ a *
          (((mvPolyAux_25 s P).coeff μ : F) + (-1 : ℤ) * ∑ f, ((ofRealMulVec f : 𝓞 F) : F) *
            (((mvPolyAux_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) := by
        have hinv : (δ : F) ^ a * ((δ : F)⁻¹) ^ a = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hMvPolyEq_17, one_pow]
        rw [hc']; push_cast; linear_combination (-((specCommRingCat_9.coeff μ : 𝓞 F) : F)) * hinv
      have hA : house (((mvPolyAux_25 s P).coeff μ : 𝓞 F) : F) ≤ B := by
        have h := hle μ (by omega)
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hKc : ∀ f : Fin a → Fin (4 ^ r),
          house ((((mvPolyAux_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F)) : F) ≤
          Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)) := by
        intro f
        have h := (hN F r (a * 2) 0 (a + 1) s ℓ _ 0 hs).1 _ (hKle f) μ (by omega)
        push_cast at h
        refine le_trans ?_ h
        exact le_mul_of_one_le_right (house_nonneg _) (Real.one_le_exp (by positivity))
      have hS : house (∑ f, ((ofRealMulVec f : 𝓞 F) : F) *
          (((mvPolyAux_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)) ≤
          (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))) := by
        refine (house_sum_le_sum_house _ _).trans ?_
        refine (Finset.sum_le_sum fun f _ => (house_mul_le _ _).trans
          (mul_le_mul (hHouseEqBy_11 f) (hKc f) (house_nonneg _) (by positivity))).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        rw [← pow_mul]
      rw [he]
      calc house (((δ : F)⁻¹) ^ a * (((mvPolyAux_25 s P).coeff μ : F) + (-1 : ℤ) * ∑ f,
            ((ofRealMulVec f : 𝓞 F) : F) *
            (((mvPolyAux_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F)))
          ≤ house ((δ : F)⁻¹) ^ a * (house (((mvPolyAux_25 s P).coeff μ : 𝓞 F) : F) + house
              (((-1 : ℤ) : F)) *
            house (∑ f, ((ofRealMulVec f : 𝓞 F) : F) *
                (((mvPolyAux_25 s (∏ k, κ (f k))).coeff μ : 𝓞 F) : F))) := by
            refine (house_mul_le _ _).trans ?_
            rw [← house_pow]
            exact mul_le_mul_of_nonneg_left
                ((house_add_le _ _).trans (add_le_add le_rfl (house_mul_le _ _)))
              (house_nonneg _)
        _ ≤ 1 ^ a * (B + 1 * ((4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
            (Real.exp (2 * (a * 2) * r) *
                (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2)))))) := by
            simp only [house_intCast, abs_neg, abs_one, Int.cast_one, one_mul]
            exact mul_le_mul (pow_le_pow_left₀ (house_nonneg _) hAlgOfSizeEq_3 a) (by linarith [hA, hS])
              (add_nonneg (house_nonneg _) (house_nonneg _)) (by positivity)
        _ = _ := by ring
    have hT2Core : ∀ μ ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Fin r)) a,
        DegreeOfCoeffCond ℓ (4 * a + 1) (Le μ * ∏ i, RangeIsAlgClosedCond i ^ μ i)
        (Real.exp r * ((8 * (finrank ℚ F : ℝ) ^ 2 *
            (B + (4 : ℝ) ^ (r * a) * (Real.exp ((a + 1) * Λ) *
          (Real.exp (2 * (a * 2) * r) * (Real.exp (8 * Λ) ^ a * Real.exp (2 * r * a ^ 2))))) +
          Real.exp (2 * Λ)) * (Real.exp (40 * Λ) ^ a * Real.exp (4 * r * a ^ 2)))) := fun μ hμ => by
      have hsum : ∑ i, μ i = a := (Finset.mem_finsuppAntidiag.1 hμ).1
      have hHmulNEq := DegreeOfCoeffCond.prodMemCard_2 hmulN Finset.univ RangeIsAlgClosedCond (fun i => μ i) (k := 4) (Real.exp_pos _).le
        (fun i _ => finsuppAntidiagAux i)
      simp only [hsum, Nat.cast_ofNat] at hHmulNEq
      have h := hmulN 1 (a * 4) _ _ _ _ (hLe μ) hHmulNEq
      refine DegreeOfCoeffCond.mono h (by omega) ?_
      rw [Nat.cast_one, one_mul]
      gcongr
      exact hcoefCore μ hμ
    have coeff52 := DegreeOfCoeffCond.add hS1 (DegreeOfCoeffCond.mprA _ hT2Core)
    refine DegreeOfCoeffCond.mono coeff52 le_rfl ?_
    rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    rw [← pow_mul]
    exact expBound_113 a r Λ B _ _ realAux_47 hDegree hB (by positivity) hbl (finsuppAntidiagLeCard r a)
end Arithmetic.AllDegreesForm
end
end
