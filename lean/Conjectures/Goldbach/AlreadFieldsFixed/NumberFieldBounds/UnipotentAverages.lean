import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ConvexGeometry

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：依据第十三项目的原证明和可读版重排依赖，迁移至 4.36.0 并补充中文说明。
-/

/-! 对幺幂矩阵的平移取平均，控制射影直线坐标的重合与距离。 由有界滤过的阶梯积分估计局部次数，并比较相邻滤过的取值。 对不同素数处的剩余几何统一选取点与约化映射。 -/

/- P.M47483 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA

variable {K : Type} [Field K] [Infinite K]

/-- 将 S、hOneEq_3 等组织成一组数据。 -/
structure SubHom (M : FMS.{0} K) (hM : M.mass = 1) where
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
private abbrev fieldProjectionType47483 {T : Sort*} (_ : T) := T
instance fieldProjection47483Aux1Part0 : fieldProjectionType47483 @SubHom.rk := @SubHom.rk

namespace SubHom
variable {M : FMS.{0} K} {hM : M.mass = 1} (L : SubHom M hM)
def evalEq_14 (s : K) (ξ : L2F L.S) : M.F := L2F.mapRank (L.ev s) (L.evalEqEval2 s) (L.specMapEq_4 s) ξ
def stepSub_2 (ξ : L2F L.S) : ℝ≥0∞ := ∫⁻ a, L.dg (ξ.step a)
theorem orderMonoEq (U : M.Sub Unit) : val (L.coeffEqSupp U) = val U := by rw [← L.evalEqEval2 0, L.hUEq]
def constantCoeffEq_2 (x : M.F) : L2F L.S :=
  L2F.mapRank (⟨L.coeffEqSupp, OrderHomClass.mono L.coeffEqSupp⟩ : M.Sub Unit →o L.S) L.orderMonoEq L.coeffEqSupp.map_top' x
variable {ι : Type} [Fintype ι]
def subalgebraEnd_2 (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : L2F L.S) : ℝ :=
  (𝔼 i, dist (z i) (L.evalEq_14 (ν i) ξ) ^ 2) / 2 + ϑ * (L.stepSub_2 ξ).toReal
def matrixEvalEq (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : L2F L.S) : ℝ :=
  (𝔼 i, cPair (z i) (L.evalEq_14 (ν i) ξ)) - ϑ * (L.stepSub_2 ξ).toReal
def StepSubSubalgebraEndCond (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ξ : L2F L.S) : Prop :=
  L.stepSub_2 ξ ≠ ∞ ∧ ∀ ζ, L.stepSub_2 ζ ≠ ∞ → L.subalgebraEnd_2 ν ϑ z ξ + dist ζ ξ ^ 2 / 2 ≤ L.subalgebraEnd_2 ν ϑ z ζ
end SubHom

end APF.ResGeo
end
end

/- P.M09622 -/
section
open MeasureTheory
open scoped NNReal BigOperators
namespace APF.ResGeo.ExpectConst
open RMA

variable {L : Type*} [CRL L] {x z : L2F L} {R ϑ : ℝ} {r : ℕ}

theorem negNonposTransLt (hR : 0 ≤ R) : StepH (0 : L2F L) R :=
  ⟨L2F.constEqTop2 (neg_nonpos.2 hR), fun _ ha => L2F.constEqBot3 (hR.trans_lt ha)⟩

theorem rBound_6 (hL : totalRank L = 1) (hR : 0 ≤ R) (hx : StepH x R) : radius x ≤ R := by
  have := L2F.powBd60 hx.1 hx.2
  rw [hL, mul_one] at this
  exact (abs_le_of_sq_le_sq' this hR).2

theorem mulLeOfLeOneLeftOneBoundLe (hL : totalRank L = 1) (S : L) (x : L2F L) : |cPair (L2F.ofLatEl S) x| ≤ radius x :=
  (matLeMul _ _).trans (mul_le_of_le_one_left (valNN x) (oneBd3 hL S))

theorem rBd5 (hL : totalRank L = 1) (x : L2F L) : |x.mom1| ≤ radius x := by
  simpa [L2F.topEqConst, L2F.matEqMul] using mulLeOfLeOneLeftOneBoundLe hL ⊤ x

/-- 求出 cPair z u 的等价表达式。 -/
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
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA L2F

namespace StepH
variable {L : Type*} [CRL L] {x y : L2F L} {R R' : ℝ}

theorem stepEqTop_2 (h : StepH x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ := top_le_iff.1 (h.1 ▸ x.anti ha)

theorem negLeNegTransLt (h : StepH x R) (hR : R ≤ R') : StepH x R' :=
  ⟨h.stepEqTop_2 (neg_le_neg hR), fun a ha => h.2 a (hR.trans_lt ha)⟩

theorem valNonneg3 (h : StepH x R) (hm : totalRank L = 1) : 0 ≤ R := by
  by_contra! hR
  have h₁ : (⊤ : L) = ⊥ := h.1.symm.trans (h.2 (-R) (by linarith))
  rw [totalRank, h₁, CRL.val_bot] at hm
  exact zero_ne_one hm

theorem inlLeDist (A : ℝ≥0) (x : L2F L) : StepH (x.truncate A) A :=
  ⟨by simp [stepE], fun a ha => by
    have : ¬ a ≤ -(A : ℝ) := by linarith [A.coe_nonneg]
    simp [stepE, this, ha.not_ge]⟩

theorem eqTopIffLeIInf (hx : StepH x R) (hy : StepH y R) : StepH (APF.RMA.box x y) (2 * R) := by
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

private theorem aLeAdd_3 {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : a ≤ 0 + δ * ⌈(a - 0) / δ⌉ := by
  rw [zero_add, sub_zero, mul_comm, ← div_le_iff₀ hδ]
  exact Int.le_ceil _

end StepH
open StepH
variable {L : Type*} [CRL L]
theorem stepBoundAux_7 {δ : ℝ} (hδ : 0 < δ) (x : L2F L) (a : ℝ) :
    (x.discretize δ 0 hδ).step a ≤ x.step a := x.anti (aLeAdd_3 hδ a)

namespace StepH
variable {x y : L2F L} {R R' : ℝ}
theorem inlBd (h : StepH x R) {δ : ℝ} (hδ : 0 < δ) : StepH (x.discretize δ 0 hδ) (R + δ) := by
  refine ⟨h.stepEqTop_2 ?_, fun a ha => le_bot_iff.1 ((stepBoundAux_7 hδ x a).trans (h.2 a (by linarith)).le)⟩
  have h₁ := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one ((-(R + δ) - 0) / δ)) hδ
  rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at h₁
  linarith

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

theorem matEqRange2 (h : StepH x R) (hR : 0 ≤ R) (S : L) :
    cPair x (ofLatEl S) = (∫ a in -R..R, val (x.step a ⊓ S)) - R * val S := by
  simp only [mat60 hR h.1 h.2, matIdEq, mat29]
  ring

end StepH

variable {L : Type*} [CRL L]

theorem intervalIntegrableGtStep (x : L2F L) (S : L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c ⊓ S)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => RLat.strictMonotoneLe (inf_le_inf_right S (x.anti h))

theorem intervalIntegrableGtStep_2 (x : L2F L) (a b : ℝ) :
    IntervalIntegrable (fun c => val (x.step c)) volume a b :=
  Antitone.intervalIntegrable fun _ _ h => RLat.strictMonotoneLe (x.anti h)

theorem stepBoundAux_32 {x x' y y' : L2F L} (hx : ∀ a, x.step a ≤ x'.step a) (hy : ∀ a, y.step a ≤ y'.step a) (c : ℝ) :
    (APF.RMA.box x y).step c ≤ (APF.RMA.box x' y').step c := by
  rw [stepEqIcc, stepEqIcc]
  exact iInf₂_mono fun _ _ => iSup_mono fun a => inf_le_inf (hx _) (hy _)

theorem stepLeDist_2 {x y : L2F L} {R : ℝ} (hm : totalRank L = 1) (hR : 0 ≤ R) (hx : StepH x R)
    (hy : StepH y R) : ∫ a in -R..R, (val (y.step a) - val (x.step a)) ≤ dist y x := by
  have h := matLeDist (ofLatEl (⊤ : L)) y x
  have hn : radius (ofLatEl (⊤ : L)) = 1 := by
    rw [← sq_eq_sq₀ (valNN _) zero_le_one, pow5, one_pow, ← hm, totalRank]
  rw [hn, one_mul, matE _ y, matE _ x, hx.matEqRange2 hR, hy.matEqRange2 hR] at h
  simp only [inf_top_eq] at h
  rw [intervalIntegral.integral_sub (intervalIntegrableGtStep_2 y _ _) (intervalIntegrableGtStep_2 x _ _)]
  linarith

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

theorem continuousMatrix_3 {X : Type*} [MetricSpace X] [RMA X] (x : X) : Continuous (cPair x) := by
  unfold cPair radius
  fun_prop

private theorem stepEq_99 (x : L2F L) {A : ℝ≥0} {a : ℝ} (h : |a| < A) : (x.truncate A).step a = x.step a := by
  rw [abs_lt] at h
  rw [stepE, ite_eq_right h.1.not_ge, ite_eq_left h.2.le]

private theorem stepEq_101 (y : L2F L) {l a : ℝ} (h : l ≤ a) :
    ∫ c in l..a, val (y.step c ⊓ y.step a) = (a - l) * val (y.step a) := by
  rw [intervalIntegral.integral_congr (g := fun _ => val (y.step a)) fun c hc => ?_]
  · simp
  · rw [uIcc_of_le h] at hc
    simp only [inf_eq_right.2 (y.anti hc.2)]

theorem stepLeMatrix (x : L2F L) (a : ℝ) : a * val (x.step a) ≤ cPair (ofLatEl (x.step a)) x := by
  refine ge_of_tendsto (((continuousMatrix_3 _).tendsto x).comp (tendstoGeTop x)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|] with n hn
  have ha := abs_lt.1 hn
  set y := x.truncate n
  have hy : StepH y n := StepH.inlLeDist n x
  have e : x.step a = y.step a := (stepEq_99 x (by simpa using hn)).symm
  have h₁ := stepEq_101 y ha.1.le
  have h₂ : 0 ≤ ∫ c in a..n, val (y.step c ⊓ y.step a) :=
    intervalIntegral.integral_nonneg ha.2.le fun _ _ => padicNonneg _
  rw [Function.comp, matE, e, hy.matEqRange2 n.cast_nonneg, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrableGtStep y _ _ a) (intervalIntegrableGtStep y _ a _)]
  linarith

/-- 以 a * (totalRank L - val (x.step a)) 为上界。 -/
theorem matrixLeStep (x : L2F L) (a : ℝ) :
    cPair (ofLatEl ⊤) x - cPair (ofLatEl (x.step a)) x ≤ a * (totalRank L - val (x.step a)) := by
  refine le_of_tendsto ((((continuousMatrix_3 _).sub (continuousMatrix_3 _)).tendsto x).comp (tendstoGeTop x)) ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop |a|] with n hn
  have ha := abs_lt.1 hn
  set y := x.truncate n
  have hy : StepH y n := StepH.inlLeDist n x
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
end
end

/- P.M57165 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA L2F RLat

variable {L : Type*} [CRL L]

structure BotTopRankBoundIntegralEqIntegral (D : L → ℝ≥0∞) : Prop where
  bot : D ⊥ = 0
  top : D ⊤ = 0
  sub : ∀ x y, D (x ⊔ y) + D (x ⊓ y) ≤ D x + D y
  rankBd2 : ∀ (x : ℕ → L) (y : L) (c : ℝ≥0∞), Tendsto (fun i => rkDist (x i) y) atTop (𝓝 0) → (∀ i, D (x i) ≤ c) → D y ≤ c

structure BotTopEvalBoundIntegralEqIntegral (N : ℝ) (f : L → ℝ) : Prop where
  bot : f ⊥ = 0
  top : f ⊤ = 0
  sub : ∀ x y, f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y
  evalBd : ∀ x y, f x - f y ≤ N * rkDist x y

namespace BotTopEvalBoundIntegralEqIntegral
variable {N : ℝ} {f : L → ℝ} {x y : L2F L} {R : ℝ}

private theorem antitoneGtStep_2 (hf : BotTopEvalBoundIntegralEqIntegral N f) (x : L2F L) : Antitone fun a => f (x.step a) + N * val (x.step a) := by
  intro a b hab
  have h := hf.evalBd (x.step b) (x.step a)
  rw [subE3 (x.anti hab)] at h
  dsimp only
  linarith

private theorem antitoneGtStep_4 (x : L2F L) : Antitone fun a => val (x.step a) := fun _ _ h =>
  RLat.strictMonotoneLe (x.anti h)

theorem msGtStep (hf : BotTopEvalBoundIntegralEqIntegral N f) (x : L2F L) : Measurable fun a => f (x.step a) := by
  simpa using (hf.antitoneGtStep_2 x).measurable.fun_sub ((antitoneGtStep_4 x).measurable.const_mul N)

theorem intervalIntegrableGtStep_3 (hf : BotTopEvalBoundIntegralEqIntegral N f) (x : L2F L) (a b : ℝ) :
    IntervalIntegrable (fun c => f (x.step c)) volume a b := by
  simpa using (hf.antitoneGtStep_2 x).intervalIntegrable.sub ((intervalIntegrableGtStep_2 x a b).const_mul N)

theorem supportSubsetIoc_2 (hf : BotTopEvalBoundIntegralEqIntegral N f) (hx : StepH x R) : (Function.support fun a => f (x.step a)) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp only [hx.stepEqTop_2 h, hf.top]
  · simp only [hx.2 a h, hf.bot]

theorem intgGtStep4 (hf : BotTopEvalBoundIntegralEqIntegral N f) (hx : StepH x R) : Integrable fun a => f (x.step a) :=
  (integrableOn_iff_integrable_of_support_subset (hf.supportSubsetIoc_2 hx)).1 (hf.intervalIntegrableGtStep_3 x (-R) R).1

private theorem ioiDegEqStep_2 (hf : BotTopEvalBoundIntegralEqIntegral N f) (hx : StepH x R) :
    integratedDeg (fun S => -f S) x = -∫ a, f (x.step a) := by
  simp only [integratedDeg, hf.top, neg_zero, sub_zero, integral_neg]
  rw [← neg_add, add_comm, intervalIntegral.integral_Iic_add_Ioi (hf.intgGtStep4 hx).integrableOn
    (hf.intgGtStep4 hx).integrableOn]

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

/-- 给出 ∫ a, f ((APF.RMA.box x y).step a) 的上界。 -/
theorem stepBoundAux_55 (hf : BotTopEvalBoundIntegralEqIntegral N f) (hN : 0 ≤ N) (hm : totalRank L = 1) (hx : StepH x R) (hy : StepH y R) :
    ∫ a, f ((APF.RMA.box x y).step a) ≤ (∫ a, f (x.step a)) + ∫ a, f (y.step a) := by
  have hR := hx.valNonneg3 hm
  have key : ∀ δ > 0, ∫ a, f ((APF.RMA.box x y).step a) ≤ (∫ a, f (x.step a)) + (∫ a, f (y.step a)) + 4 * N * δ := by
    intro δ hδ
    have hx' := hx.inlBd hδ
    have hy' := hy.inlBd hδ
    have fin := ioiDegBound_3 (fun S => -f S) (by simp [hf.bot]) (fun a b => by linarith [hf.sub a b])
      (hx.rangeInlBound_2 hδ) (hy.rangeInlBound_2 hδ)
    rw [hf.ioiDegEqStep_2 hx', hf.ioiDegEqStep_2 hy', hf.ioiDegEqStep_2 (hx'.eqTopIffLeIInf hy')] at fin
    have derivationRatFunc_2 : dist x (x.discretize δ 0 hδ) ≤ δ := by simpa [hm] using distLeMul (θ := 0) hδ x
    have valueEqZero_14 : dist y (y.discretize δ 0 hδ) ≤ δ := by simpa [hm] using distLeMul (θ := 0) hδ y
    have dbImpl := (distBd x y _ _).trans (add_le_add derivationRatFunc_2 valueEqZero_14)
    have ex := hf.stepDist hN hm hx' (hx.negLeNegTransLt (by linarith)) (stepBoundAux_7 hδ x)
    have eyA := hf.stepDist hN hm hy' (hy.negLeNegTransLt (by linarith)) (stepBoundAux_7 hδ y)
    have evalIdentity := hf.stepDist hN hm (hx'.eqTopIffLeIInf hy') ((hx.eqTopIffLeIInf hy).negLeNegTransLt (by linarith))
      (stepBoundAux_32 (stepBoundAux_7 hδ x) (stepBoundAux_7 hδ y))
    linarith [(abs_le.1 ex).2, (abs_le.1 eyA).2, (abs_le.1 evalIdentity).1, mul_le_mul_of_nonneg_left derivationRatFunc_2 hN,
      mul_le_mul_of_nonneg_left valueEqZero_14 hN, mul_le_mul_of_nonneg_left dbImpl hN]
  refine le_of_forall_pos_le_add fun ε hε => (key (ε / (4 * N + 1)) (by positivity)).trans ?_
  gcongr
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith

end BotTopEvalBoundIntegralEqIntegral

def eNNRealOfReal (D : L → ℝ≥0∞) (N : ℕ) (x : L) : ℝ≥0∞ := ⨅ y, D y + ENNReal.ofReal (N * rkDist x y)

theorem iInfLeOfLeLe (D : L → ℝ≥0∞) (N : ℕ) (x : L) : eNNRealOfReal D N x ≤ D x :=
  iInf_le_of_le x (by simp [valEqZero30])

theorem monotoneGt_3 (D : L → ℝ≥0∞) (x : L) : Monotone fun N => eNNRealOfReal D N x := fun _ _ h =>
  iInf_mono fun y => by gcongr; exact valNonneg157 x y

private theorem eNNRealEq_16 (N : ℕ) (x y x' y' : L) : ENNReal.ofReal (N * rkDist x y + N * rkDist x' y') =
    ENNReal.ofReal (N * rkDist x y) + ENNReal.ofReal (N * rkDist x' y') :=
  ENNReal.ofReal_add (mul_nonneg N.cast_nonneg (valNonneg157 _ _)) (mul_nonneg N.cast_nonneg (valNonneg157 _ _))

theorem eNNRealBound_12 (D : L → ℝ≥0∞) (N : ℕ) (x x' : L) :
    eNNRealOfReal D N x ≤ eNNRealOfReal D N x' + ENNReal.ofReal (N * rkDist x x') := by
  rw [eNNRealOfReal, eNNRealOfReal, ENNReal.iInf_add]
  refine iInf_mono fun y => ?_
  rw [add_assoc, ← eNNRealEq_16, ← mul_add, add_comm (rkDist x' y)]
  gcongr
  exact relBd4 x x' y

namespace BotTopRankBoundIntegralEqIntegral
variable {D : L → ℝ≥0∞}

theorem neTopOfLeNeTopBotNe (hD : BotTopRankBoundIntegralEqIntegral D) (N : ℕ) (x : L) : eNNRealOfReal D N x ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [hD.bot, zero_add]; exact ENNReal.ofReal_ne_top)
    (iInf_le (fun y => D y + ENNReal.ofReal (N * rkDist x y)) ⊥)

private theorem addBound_343 (hD : BotTopRankBoundIntegralEqIntegral D) (N : ℕ) (x x' : L) :
    eNNRealOfReal D N (x ⊔ x') + eNNRealOfReal D N (x ⊓ x') ≤ eNNRealOfReal D N x + eNNRealOfReal D N x' := by
  refine ENNReal.le_iInf_add_iInf fun y y' => ?_
  refine (add_le_add (iInf_le _ (y ⊔ y')) (iInf_le _ (y ⊓ y'))).trans ?_
  rw [add_add_add_comm, add_add_add_comm (D y), ← eNNRealEq_16, ← eNNRealEq_16, ← mul_add, ← mul_add]
  exact add_le_add (hD.sub y y') (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (addBd35 x y x' y') N.cast_nonneg))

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

private theorem measurableGtStep_5 (hD : BotTopRankBoundIntegralEqIntegral D) (N : ℕ) (x : L2F L) :
    Measurable fun a => eNNRealOfReal D N (x.step a) := by
  simpa [ENNReal.ofReal_toReal (hD.neTopOfLeNeTopBotNe N _)] using ((hD.toRealGt N).msGtStep x).ennreal_ofReal

theorem msGtStep (hD : BotTopRankBoundIntegralEqIntegral D) (x : L2F L) : Measurable fun a => D (x.step a) := by
  simpa [hD.leAntisymmISupLeEq] using Measurable.iSup fun N => hD.measurableGtStep_5 N x

private theorem stepEqENNReal (hD : BotTopRankBoundIntegralEqIntegral D) (N : ℕ) {x : L2F L} {R : ℝ} (hx : StepH x R) :
    ∫⁻ a, eNNRealOfReal D N (x.step a) = ENNReal.ofReal (∫ a, (eNNRealOfReal D N (x.step a)).toReal) := by
  rw [ofReal_integral_eq_lintegral_ofReal ((hD.toRealGt N).intgGtStep4 hx)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg)]
  simp only [ENNReal.ofReal_toReal (hD.neTopOfLeNeTopBotNe N _)]

theorem stepBoundAux_24 (hD : BotTopRankBoundIntegralEqIntegral D) (hm : totalRank L = 1) {x y : L2F L} {R : ℝ} (hx : StepH x R)
    (hy : StepH y R) : ∫⁻ a, D ((APF.RMA.box x y).step a) ≤ (∫⁻ a, D (x.step a)) + ∫⁻ a, D (y.step a) := by
  have sup : ∫⁻ a, D ((APF.RMA.box x y).step a) = ⨆ N, ∫⁻ a, eNNRealOfReal D N ((APF.RMA.box x y).step a) := by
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
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA L2F RLat

variable {L : Type*} [CRL L]

structure BotAbsLeIioInsertData (R : ℝ) (g : L → ℝ) : Prop where
  bot : g ⊥ = 0
  variationBound : ∀ {V W}, V ≤ W → |g W - g V| ≤ R * (val W - val V)

theorem StepH.botBotGt {z : L2F L} {R : ℝ} (hz : StepH z R) (hR : 0 ≤ R) : BotAbsLeIioInsertData R fun V => cPair z (ofLatEl V) where
  bot := by simp [hz.matEqRange2 hR, CRL.val_bot]
  variationBound {V W} h := by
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

theorem subLeMul (hg : BotAbsLeIioInsertData R g) (V W : L) : |g V - g W| ≤ R * rkDist V W := by
  have h₁ := abs_le.1 (hg.variationBound (inf_le_left : V ⊓ W ≤ V))
  have h₂ := abs_le.1 (hg.variationBound (inf_le_right : V ⊓ W ≤ W))
  rw [add27, abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private def polyMvP2 (R : ℝ) (g : L → ℝ) (V S : L) : ℝ := 2 * R * val (V ⊓ S) - R * val S - g S

private theorem infEqRightRootLe (hg : BotAbsLeIioInsertData R g) {V S T : L} (hST : S ≤ T) (hT : T ≤ V) :
    polyMvP2 R g V S ≤ polyMvP2 R g V T := by
  rw [polyMvP2, polyMvP2, inf_eq_right.2 hT, inf_eq_right.2 (hST.trans hT)]
  linarith [(abs_le.1 (hg.variationBound hST)).2]

private theorem infEqLeftRootLe (hg : BotAbsLeIioInsertData R g) {V S T : L} (hST : S ≤ T) (hS : V ≤ S) :
    polyMvP2 R g V T ≤ polyMvP2 R g V S := by
  rw [polyMvP2, polyMvP2, inf_eq_left.2 hS, inf_eq_left.2 (hS.trans hST)]
  linarith [(abs_le.1 (hg.variationBound hST)).1]

private theorem botEqZero_4 (hg : BotAbsLeIioInsertData R g) (V : L) : polyMvP2 R g V ⊥ = 0 := by
  simp [polyMvP2, hg.bot, CRL.val_bot]

/-- 构造满足和式条件的 V。 -/
private theorem sumGe (hg : BotAbsLeIioInsertData R g) {n : ℕ} {S : Fin n → L} (hS : Antitone S) (w : Fin n → ℝ≥0) (c : ℝ≥0) :
    ∃ V, c * polyMvP2 R g V ⊤ ≤ ∑ i, w i * polyMvP2 R g V (S i) := by
  -- 按条件 h 是否成立分支。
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
    rw [mem_ofPred_eq, ← Finset.insert_Iio, Finset.sum_insert (by simp)] at hk
    refine ⟨S k, le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (Finset.Iic k))
      fun i _ hi => mul_nonneg (w i).coe_nonneg (nonneg i (le_of_not_ge (by simpa using hi))))⟩
    have h₁ : (∑ i ∈ Finset.Iio k, (w i : ℝ)) * polyMvP2 R g (S k) ⊤ ≤
        ∑ i ∈ Finset.Iio k, w i * polyMvP2 R g (S k) (S i) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (top_le i (Finset.mem_Iio.1 hi).le) (w i).coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_left (top_le k le_rfl) (sub_nonneg.2 low)
    have h₃ := mul_le_mul_of_nonneg_right (sub_le_iff_le_add.2 hk) (nonneg k le_rfl)
    rw [← Finset.insert_Iio, Finset.sum_insert (by simp)]
    linarith
  · have hsum : ∑ i, (w i : ℝ) ≤ c := by
      rcases n with _ | n
      · simp
      · simpa using le_of_not_ge fun hc => h ⟨⊤, hc⟩
    have nonpos : polyMvP2 R g ⊥ ⊤ ≤ 0 := (hg.infEqLeftRootLe le_top le_rfl).trans (hg.botEqZero_4 ⊥).le
    refine ⟨⊥, (mul_le_mul_of_nonpos_right hsum nonpos).trans ?_⟩
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg.infEqLeftRootLe le_top bot_le) (w i).coe_nonneg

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

/-- 用线性估计证明 StepH h R。 -/
theorem eqTopIffLeIInf_2 (hg : BotAbsLeIioInsertData R g) {h : L2F L} (htop : g ⊤ ≤ cPair (ofLatEl ⊤) h)
    (hstepA : ∀ a, cPair (ofLatEl (h.step a)) h ≤ g (h.step a)) : StepH h R := by
  refine ⟨?_, fun a ha => CRL.aEqBot2 ?_⟩
  · rw [h.left, eq_top_iff]
    refine le_iInf₂ fun a ha => (CRL.aEqTop2 ?_).ge
    have h₁ := matrixLeStep h a
    have h₂ := (abs_le.1 (hg.variationBound (le_top : h.step a ≤ ⊤))).1
    have h₃ : 0 ≤ (a + R) * (totalRank L - val (h.step a)) := by
      rw [totalRank] at *
      linarith [hstepA a]
    exact sub_nonpos.1 (nonpos_of_mul_nonneg_right h₃ (by linarith [mem_Iio.1 ha]))
  · have h₁ := stepLeMatrix h a
    have h₂ := (abs_le.1 (hg.variationBound (bot_le : ⊥ ≤ h.step a))).2
    rw [hg.bot, CRL.val_bot] at h₂
    have h₃ : (a - R) * val (h.step a) ≤ 0 := by linarith [hstepA a]
    exact nonpos_of_mul_nonpos_right h₃ (sub_pos.2 ha)

end BotAbsLeIioInsertData

end APF.ResGeo
end
end

/- P.M78503 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA L2F RLat

variable {K : Type}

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

namespace SubHom
variable [Field K] [Infinite K] {M : FMS.{0} K} {hM : M.mass = 1} (L : SubHom M hM)

theorem botMapBot : BotTopRankBoundIntegralEqIntegral L.dg where
  bot := by rw [← map_bot L.coeffEqSupp, L.valEqZero43]
  top := by rw [← TopHomClass.map_top L.coeffEqSupp, L.valEqZero43]
  sub x y := by simpa using L.drop x y ∅
  rankBd2 := L.cBd2

theorem botEq_27 (s : K) : L.ev s ⊥ = ⊥ := CRL.aEqBot2 (by rw [L.evalEqEval2, CRL.val_bot])

def logA (s : K) (x y : L.S) : ℝ := val (L.ev s x ⊓ L.ev s y) - val (x ⊓ y)

theorem logNonneg_7 (s : K) (x y : L.S) : 0 ≤ L.logA s x y := by
  rw [logA, ← L.evalEqEval2 s, sub_nonneg]
  exact RLat.strictMonotoneLe ((L.ev s).mono.map_inf_le x y)

variable {L} in
theorem eNNRealAddNeTopNe {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) : L.dg (x ⊔ y) ≠ ∞ ∧ L.dg (x ⊓ y) ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (L.botMapBot.sub x y))

variable {L} in
theorem logLeToReal {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) (T : Finset K) : ∑ s ∈ T, L.logA s x y ≤
    (L.dg x).toReal + (L.dg y).toReal - (L.dg (x ⊔ y)).toReal - (L.dg (x ⊓ y)).toReal := by
  obtain ⟨h₁, h₂⟩ := eNNRealAddNeTopNe hx hy
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (L.drop x y T)
  simp only [← logA.eq_1] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => L.logNonneg_7 s x y, ENNReal.toReal_add hx hy,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h₁, h₂⟩) ENNReal.ofReal_ne_top, ENNReal.toReal_add h₁ h₂,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun s _ => L.logNonneg_7 s x y)] at h
  linarith

section BdH
variable {L} {ξ : L2F L.S} {R : ℝ}

theorem stepDistinct_2 (h : L.stepSub_2 ξ ≠ ∞) : ∀ᵐ a, L.dg (ξ.step a) ≠ ∞ :=
  (ae_lt_top (L.botMapBot.msGtStep ξ) h).mono fun _ h => h.ne

theorem integrableGtStep_12 (h : L.stepSub_2 ξ ≠ ∞) : Integrable fun a => (L.dg (ξ.step a)).toReal :=
  integrable_toReal_of_lintegral_ne_top (L.botMapBot.msGtStep ξ).aemeasurable h

private theorem supportSubsetIoc (hξ : StepH ξ R) :
    (Function.support fun a => (L.dg (ξ.step a)).toReal) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp only [hξ.stepEqTop_2 h, L.botMapBot.top, ENNReal.toReal_zero]
  · simp only [hξ.2 a h, L.botMapBot.bot, ENNReal.toReal_zero]

theorem stepEqStepSub (hξ : StepH ξ R) (h : L.stepSub_2 ξ ≠ ∞) :
    ∫ a in -R..R, (L.dg (ξ.step a)).toReal = (L.stepSub_2 ξ).toReal := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset (supportSubsetIoc hξ),
    integral_toReal (L.botMapBot.msGtStep ξ).aemeasurable ((stepDistinct_2 h).mono fun _ h => h.lt_top), stepSub_2]

theorem stepSubDistinct (hξ : StepH ξ R) (fin : ∀ a, L.dg (ξ.step a) ≠ ∞)
    (int : IntervalIntegrable (fun a => (L.dg (ξ.step a)).toReal) volume (-R) R) : L.stepSub_2 ξ ≠ ∞ := by
  have h := (integrableOn_iff_integrable_of_support_subset (supportSubsetIoc hξ)).1 int.1
  have e := ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
  simp only [ENNReal.ofReal_toReal (fin _)] at e
  rw [stepSub_2, ← e]
  exact ENNReal.ofReal_ne_top

theorem stepSubBound (A : ℝ≥0) (ξ : L2F L.S) : L.stepSub_2 (ξ.truncate A) ≤ L.stepSub_2 ξ := by
  refine lintegral_mono fun a => ?_
  rw [stepE]
  split_ifs
  exacts [L.botMapBot.top.le.trans zero_le, le_rfl, L.botMapBot.bot.le.trans zero_le]

end BdH

variable {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) {π R : ℝ}

def lab (x : L.S) : ℝ := 𝔼 i, cPair (z i) (ofLatEl (L.ev (ν i) x))

def eReal_6 (x : L.S) : EReal := if L.dg x = ∞ then ⊥ else (L.lab ν z x - ϑ * (L.dg x).toReal : ℝ)

variable {z}

theorem lab_11 (hR : 0 ≤ R) (hz : ∀ i, StepH (z i) R) : BotAbsLeIioInsertData R (L.lab ν z) where
  bot := by simp only [lab, L.botEq_27, ((hz _).botBotGt hR).bot, Finset.expect_const_zero]
  variationBound {V W} h := by
    rw [lab, lab, ← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)
    simpa only [L.evalEqEval2] using ((hz i).botBotGt hR).variationBound ((L.ev (ν i)).mono h)

private theorem matrixBound_205 {y : M.F} (hR : 0 ≤ R) (hy : StepH y R) (s : K) (x x' : L.S) :
    cPair y (ofLatEl (L.ev s x)) + cPair y (ofLatEl (L.ev s x')) ≤
      cPair y (ofLatEl (L.ev s (x ⊔ x'))) + cPair y (ofLatEl (L.ev s (x ⊓ x'))) + 2 * R * L.logA s x x' := by
  have h₁ := matBd20 y (L.ev s x) (L.ev s x')
  simp only [matE _ y] at h₁
  have h₂ := (abs_le.1 ((hy.botBotGt hR).variationBound ((L.ev s).mono.le_map_sup x x'))).1
  have h₃ := (abs_le.1 ((hy.botBotGt hR).variationBound ((L.ev s).mono.map_inf_le x x'))).2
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
theorem eRealEqLab {x : L.S} (h : L.dg x ≠ ∞) :
    L.eReal_6 ν ϑ z x = (L.lab ν z x - ϑ * (L.dg x).toReal : ℝ) := ite_eq_right h

omit [Nonempty ι] in
theorem eRealEqLab_2 : L.eReal_6 ν ϑ z ⊤ = L.lab ν z ⊤ := by
  rw [L.eRealEqLab (by simp [L.botMapBot.top]), L.botMapBot.top, ENNReal.toReal_zero, mul_zero, sub_zero]

omit [Nonempty ι] in
private theorem eRealLeLab_2 (hValuePos_4 : 0 ≤ ϑ) (N : ℕ) (x : L.S) :
    L.eReal_6 ν ϑ z x ≤ (L.lab ν z x - ϑ * (eNNRealOfReal L.dg N x).toReal : ℝ) := by
  rcases eq_or_ne (L.dg x) ∞ with h | h
  · rw [eReal_6, ite_eq_left h]; exact bot_le
  · rw [L.eRealEqLab h, EReal.coe_le_coe_iff]
    gcongr
    exact iInfLeOfLeLe _ N x

omit [Nonempty ι] in
theorem eRealLeLab (hValuePos_4 : 0 ≤ ϑ) (x : L.S) : L.eReal_6 ν ϑ z x ≤ L.lab ν z x :=
  (L.eRealLeLab_2 hValuePos_4 0 x).trans (EReal.coe_le_coe_iff.2 (sub_le_self _ (mul_nonneg hValuePos_4 ENNReal.toReal_nonneg)))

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

/-- 用反证法证明UpperSemicontinuous的等式。 -/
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

private theorem eRealLeSum {κ : Type*} (s : Finset κ) (w : κ → ℝ≥0) {d : κ → EReal} {g : κ → ℝ}
    (h : ∀ i, d i ≤ g i) : ∑ i ∈ s, ((w i : ℝ) : EReal) * d i ≤ (∑ i ∈ s, w i * g i : ℝ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, EReal.coe_add, EReal.coe_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h i) (EReal.coe_nonneg.2 (w i).coe_nonneg)) ih

/-- 选取 h 使 StepH h R。 -/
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

end SubHom

end APF.ResGeo
end
end

/- P.M36315 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA

namespace SubHom
variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {hM : M.mass = 1} (L : SubHom M hM)
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R : ℝ}

private theorem evalEqEqStep (s : K) (ξ : L2F L.S) (a : ℝ) : (L.evalEq_14 s ξ).step a = L.ev s (ξ.step a) := rfl

theorem evalEqEqX (s : K) (x : M.F) : L.evalEq_14 s (L.constantCoeffEq_2 x) = x :=
  L2F.ext (funext fun a => L.hUEq s (x.step a))

theorem valueEqZero_192 (x : M.F) : L.stepSub_2 (L.constantCoeffEq_2 x) = 0 :=
  (lintegral_congr fun a => L.valEqZero43 (x.step a)).trans lintegral_zero

private theorem evalEqEqZero (s : K) : L.evalEq_14 s 0 = 0 := by
  refine L2F.ext (funext fun a => ?_)
  rw [evalEqEqStep, L2F.stepEqBot, L2F.stepEqBot, apply_ite (L.ev s), L.specMapEq_4, L.botEq_27]

private theorem valueEqZero_279 : L.stepSub_2 0 = 0 := by
  refine (lintegral_congr fun a => ?_).trans lintegral_zero
  rw [L2F.stepEqBot, apply_ite L.dg, L.botMapBot.top, L.botMapBot.bot, ite_self]

theorem evalEqEq_8 (s : K) (c : ℝ≥0) (ξ : L2F L.S) : L.evalEq_14 s (c • ξ) = c • L.evalEq_14 s ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul', zero_smul', evalEqEqZero]
  · refine L2F.ext (funext fun a => ?_)
    rw [evalEqEqStep, L2F.stepBd hc, L2F.stepBd hc, evalEqEqStep]

theorem evalEqEq_21 (s : K) (c : ℝ) (ξ : L2F L.S) : L.evalEq_14 s (ξ.shift c) = (L.evalEq_14 s ξ).shift c := rfl

theorem evalEqEq_11 (s : K) (ξ : L2F L.S) : radius (L.evalEq_14 s ξ) = radius ξ := (L2F.mat18 _ _ _ ξ ξ).2

private theorem matrixBound_163 (s : K) (ξ ζ : L2F L.S) : cPair ξ ζ ≤ cPair (L.evalEq_14 s ξ) (L.evalEq_14 s ζ) :=
  (L2F.mat18 _ _ _ ξ ζ).1

theorem distBound_40 (s : K) (ξ ζ : L2F L.S) : dist (L.evalEq_14 s ξ) (L.evalEq_14 s ζ) ≤ dist ξ ζ := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, intIoi, intIoi, evalEqEq_11, evalEqEq_11]
  linarith [L.matrixBound_163 s ξ ζ]

theorem stepCondIff (s : K) {ξ : L2F L.S} : StepH (L.evalEq_14 s ξ) R ↔ StepH ξ R := by
  refine ⟨fun h => ⟨CRL.aEqTop2 ?_, fun a ha => CRL.aEqBot2 ?_⟩, fun h => ⟨?_, fun a ha => ?_⟩⟩
  · rw [totalRank, ← L.evalEqEval2 s, ← L.evalEqEval2 s, ← evalEqEqStep, h.1, L.specMapEq_4]
  · rw [← L.evalEqEval2 s, ← evalEqEqStep, h.2 a ha, CRL.val_bot]
  · rw [evalEqEqStep, h.1, L.specMapEq_4]
  · rw [evalEqEqStep, h.2 a ha, L.botEq_27]

theorem mulEq_109 (c : ℝ≥0) (ξ : L2F L.S) : L.stepSub_2 (c • ξ) = c * L.stepSub_2 ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul', valueEqZero_279, ENNReal.coe_zero, zero_mul]
  · have hc' : (c : ℝ)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.2 hc)
    have h := lintegral_map (μ := volume) (L.botMapBot.msGtStep ξ) (measurable_mul_const (c : ℝ)⁻¹)
    rw [Real.map_volume_mul_right hc', lintegral_smul_measure, inv_inv, NNReal.abs_eq, ENNReal.ofReal_coe_nnreal,
      smul_eq_mul] at h
    simp only [stepSub_2, L2F.stepBd hc, div_eq_mul_inv, h]

theorem natAbsEq_16 (c : ℝ) (ξ : L2F L.S) : L.stepSub_2 (ξ.shift c) = L.stepSub_2 ξ :=
  lintegral_sub_right_eq_self (fun a => L.dg (ξ.step a)) c

theorem stepSubBound_2 {ξ ζ : L2F L.S} (hξ : StepH ξ R) (hζ : StepH ζ R) : L.stepSub_2 (APF.RMA.box ξ ζ) ≤ L.stepSub_2 ξ + L.stepSub_2 ζ :=
  L.botMapBot.stepBoundAux_24 L.hOneEq_3 hξ hζ

/-- 用线性估计证明极化配对的比较关系。 -/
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

/-- 用线性估计证明极化配对的比较关系。 -/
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

theorem matrixLeToReal {ξ ζ : L2F L.S} (hν : UnivFilterH ν π) (hR : 0 ≤ R) (hξ : StepH ξ R) (hζ : StepH ζ R)
    (h₁ : L.stepSub_2 ξ ≠ ∞) (h₂ : L.stepSub_2 ζ ≠ ∞) :
    (𝔼 i, (cPair (L.evalEq_14 (ν i) ξ) (L.evalEq_14 (ν i) ζ) - cPair ξ ζ)) ≤
      π * (2 * R * ((L.stepSub_2 ξ).toReal + (L.stepSub_2 ζ).toReal)) :=
  hν.mulBoundAux_73 (f := fun s => cPair (L.evalEq_14 s ξ) (L.evalEq_14 s ζ) - cPair ξ ζ) (fun s => sub_nonneg.2 (L.matrixBound_163 s ξ ζ))
    (L.matrixLeToReal_2 hR hξ hζ h₁ h₂)

theorem distLeMatrix_7 (s : K) (ξ ζ : L2F L.S) : dist (L.evalEq_14 s (APF.RMA.box ξ ζ)) (APF.RMA.box (L.evalEq_14 s ξ) (L.evalEq_14 s ζ)) ^ 2 ≤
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

private theorem subalgebraEndEqCompletionEq (z : ι → M.F) (ξ : L2F L.S) :
    L.subalgebraEnd_2 ν ϑ z ξ = (𝔼 i, radius (z i) ^ 2) / 2 - L.matrixEvalEq ν ϑ z ξ + radius ξ ^ 2 / 2 := by
  simp only [subalgebraEnd_2, matrixEvalEq, intIoi, evalEqEq_11, Finset.expect_sub_distrib, Finset.expect_add_distrib,
    Fintype.expect_const, ← Finset.mul_expect]
  ring

private theorem matrixLePow_19 {z : ι → M.F} {ξ : L2F L.S} : L.StepSubSubalgebraEndCond ν ϑ z ξ ↔ L.stepSub_2 ξ ≠ ∞ ∧
    ∀ ζ, L.stepSub_2 ζ ≠ ∞ → L.matrixEvalEq ν ϑ z ζ - cPair ζ ξ ≤ L.matrixEvalEq ν ϑ z ξ - radius ξ ^ 2 := by
  refine and_congr_right fun _ => forall₂_congr fun ζ _ => ?_
  rw [subalgebraEndEqCompletionEq, subalgebraEndEqCompletionEq, intIoi]
  constructor <;> intro h <;> linarith

private theorem top3 {L : Type*} [CRL L] (x : L2F L) : cPair (L2F.ofLatEl ⊤) x = x.mom1 := by
  have e : (L2F.ofLatEl ⊤ : L2F L) = L2F.const 1 := by
    refine L2F.ext (funext fun a => ?_)
    rw [L2F.stepEqBot2, L2F.constEqBot]
    split_ifs with h₀ h₁
    exacts [rfl, absurd (h₀.trans zero_le_one) h₁, rfl, rfl]
  rw [e, L2F.matEqMul, one_mul]

private theorem intervalIntegrableGtMatrix_3 (s : K) (ξ : L2F L.S) (y : M.F) (a b : ℝ) :
    IntervalIntegrable (fun c => cPair (L2F.ofLatEl (L.ev s (ξ.step c))) y) volume a b :=
  L2F.intervalGtMat (L.evalEq_14 s ξ) y a b

omit [Nonempty ι] in
private theorem intervalIntegrableGtLab (z : ι → M.F) (ξ : L2F L.S) (a b : ℝ) :
    IntervalIntegrable (fun c => L.lab ν z (ξ.step c)) volume a b := by
  simp only [lab, Fintype.expect_eq_sum_div_card, matE (z _)]
  refine IntervalIntegrable.div_const ?_ _
  rw [← Finset.sum_fn]
  exact IntervalIntegrable.sum _ fun i _ => L.intervalIntegrableGtMatrix_3 (ν i) ξ (z i) a b

omit [Nonempty ι] in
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
  refine le_trans ?_ (H _ n (StepH.inlLeDist n ζ) (ne_top_of_le_ne_top hζ (stepSubBound n ζ)))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ (stepSubBound n ζ)) hValuePos_4) _

/-- 选取 ξ 使 L.StepSubSubalgebraEndCond ν ϑ z ξ。 -/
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

theorem StepSubSubalgebraEndCond.finrankBound_22 (h : L.StepSubSubalgebraEndCond ν ϑ z ξ) {ζ : L2F L.S} (hζ : L.stepSub_2 ζ ≠ ∞) : L.matrixEvalEq ν ϑ z ζ ≤ cPair ζ ξ := by
  linarith [(L.matrixLePow_19.1 h).2 ζ hζ, h.powEq_53]

theorem StepSubSubalgebraEndCond.subalgebraEndLeIntegralClosure (h : L.StepSubSubalgebraEndCond ν ϑ z ξ) : L.subalgebraEnd_2 ν ϑ z ξ ≤ (𝔼 i, radius (z i) ^ 2) / 2 := by
  rw [subalgebraEndEqCompletionEq, h.powEq_53]
  linarith [sq_nonneg (radius ξ)]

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
private theorem distEq_71 (φ : M.toSMS.Hom M.toSMS) (hφ : ∀ A : M.Sub Unit, FMS.rank (M := M) (φ.app Unit A) = FMS.rank A)
    (x y : M.F) : dist (FMS.mapF φ hφ x) (FMS.mapF φ hφ y) = dist x y :=
  L2F.dist30 _ _ _ (map_inf (φ.app Unit)) x y

private theorem pullDivisibility (L : SubHom M hM) (φ : M.toSMS.Hom M.toSMS)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), FMS.rank (M := M) (φ.app ι A) = FMS.rank A) :
    ∃ Ψ : L2F L.S → L2F L.S, Isometry Ψ ∧ (∀ ζ s, L.evalEq_14 s (Ψ ζ) = FMS.mapF φ (hφ Unit) (L.evalEq_14 s ζ)) ∧
      (∀ ζ, L.stepSub_2 (Ψ ζ) ≤ L.stepSub_2 ζ) ∧ ∀ ζ R, StepH ζ R → StepH (Ψ ζ) R := by
  obtain ⟨ψ, hvAux, htRank, torsionPoints⟩ := L.push φ hφ
  refine ⟨L2F.mapRank (⟨ψ, OrderHomClass.mono ψ⟩ : L.S →o L.S) hvAux ψ.map_top',
    Isometry.of_dist_eq (L2F.dist30 _ _ _ (map_inf ψ)), fun ζ s => L2F.ext (funext fun a => htRank s _),
    fun ζ => lintegral_mono fun a => torsionPoints _, fun ζ R h => ⟨?_, fun a ha => ?_⟩⟩
  · rw [L2F.stepE2, h.1]; exact ψ.map_top'
  · rw [L2F.stepE2, h.2 a ha]; exact ψ.map_bot'

/-- 逐点验证 L2F L.S, Isometry Ψ 等条件。 -/
theorem appSub_2 (L : SubHom M hM) (φ φ' : M.toSMS.Hom M.toSMS)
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

end SubHom

end APF.ResGeo
end
end

/- P.M24947 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA

variable {K : Type} [Field K] {M : FMS.{0} K} {ι : Type} [Fintype ι]

theorem ceilNonposOne (U : M.Sub Unit) : BinFm.IntStep (L2F.ofLatEl U : M.F) 1 := by
  refine ⟨fun a => ?_, L2F.stepEqTop U (by norm_num), L2F.stepEqBot3 U (by norm_num)⟩
  have h₀ : ((⌈a⌉ : ℤ) : ℝ) ≤ 0 ↔ a ≤ 0 := by rw [← Int.ceil_nonpos (a := a)]; norm_cast
  have h₁ : ((⌈a⌉ : ℤ) : ℝ) ≤ 1 ↔ a ≤ 1 := by rw [← Int.cast_one, Int.cast_le, Int.ceil_le]
  simp only [L2F.stepEqBot2, h₀, h₁]
def dataAux_2 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (U : Fin k → M.Sub Unit) : BinFm.Data M k where
  g v := BinFm.toZeroMat (c v : OnePoint K)
  det v := onePtNeZero (c v)
  pairwise_point_ne := pairwiseNeOnePt h
  z v := L2F.ofLatEl (U v)
  R _ := 1
  int v := ceilNonposOne (U v)
def subAux_72 (ϑ : ℝ) (r : ℕ) (z : M.F) (v : Fin (2 * r)) : M.Sub Unit := z.step (((v : ℕ) + 1 - r) * ϑ)
variable [Infinite K]
open Classical in
def injectiveData (hM : M.mass = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (s : K) : M.F :=
  if h : Function.Injective (ν ∘ σ) then
    (ϑ • ((dataAux_2 (ν ∘ σ) h fun v => subAux_72 ϑ r (z (σ v)) v).h hM).fiber (s, 1)).shift (-(r * ϑ))
  else 0
open Classical in
def injectiveData_2 (hM : M.mass = 1) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  if h : Function.Injective (ν ∘ σ) then
    ϑ ^ 2 * ((dataAux_2 (ν ∘ σ) h fun v => subAux_72 ϑ r (z (σ v)) v).h hM).rHEqSupp
  else 0

end APF.ResGeo
end
end

/- P.M31256 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.ExpectConst
open RMA

variable {K : Type} [Field K] {M : FMS.{0} K}

variable [Infinite K] (hM : M.mass = 1) {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit)

theorem sumEq_319 (D : BinFm.Data M k) : D.TotalTop (D.h hM) = (D.h hM).limCofinite (D.h hM) ∧ ∀ p ≠ 0,
    BinFm.IntStep ((D.h hM).fiber p) D.sumR ∧ ((D.h hM).fiber p).mom1 = ∑ v, (D.z v).mom1 ∧
      radius ((D.h hM).fiber p) ^ 2 = (D.h hM).limCofinite (D.h hM) :=
  ⟨D.oneInftyEq, fun _ hp => ⟨D.oneInfty hp, D.sum3 hp, (D.saturatedFil.pow8 hp).symm⟩⟩

abbrev expMemC : BinFm.SaturatedFil M := (dataAux_2 c hc U).h hM

theorem sumEq_76 (s : K) : ((expMemC hM hc U).fiber (s, 1)).mom1 = ∑ v, val (U v) := by
  refine (((sumEq_319 hM (dataAux_2 c hc U)).2 _ (valNeZero4 s)).2.1).trans ?_
  exact Finset.sum_congr rfl fun v _ => L2F.matIdEq (U v)

theorem powEq_118 (s : K) : radius ((expMemC hM hc U).fiber (s, 1)) ^ 2 = (expMemC hM hc U).limCofinite (expMemC hM hc U) :=
  ((sumEq_319 hM (dataAux_2 c hc U)).2 _ (valNeZero4 s)).2.2

theorem stepEqTop_7 (s : K) : ((expMemC hM hc U).fiber (s, 1)).step 0 = ⊤ := by
  let D₀ : BinFm.Data M k := { dataAux_2 c hc U with z := fun _ => 0, R := fun _ => 0, int := fun _ => ceilNonpos }
  have top : ((D₀.h hM).fiber (s, 1)).step (-(D₀.sumR : ℝ)) = ⊤ :=
    ((sumEq_319 hM D₀).2 _ (valNeZero4 s)).1.2.1
  have dEqAdd : D₀.sumR = 0 := Finset.sum_const_zero
  rw [dEqAdd, Nat.cast_zero, neg_zero] at top
  rw [eq_top_iff, ← top]
  refine BinFm.SatF.iSupMonoSubmSysLe (BinFm.stepBd12 D₀ (dataAux_2 c hc U) rfl (fun v a => ?_) 0) _
  change (0 : M.F).step a ≤ (L2F.ofLatEl (U v)).step a
  rw [L2F.stepEqBot, L2F.stepEqBot2]
  split_ifs <;> simp

theorem stepEqBot_6 (s : K) {a : ℝ} (ha : (k : ℝ) < a) : ((expMemC hM hc U).fiber (s, 1)).step a = ⊥ := by
  have lab : BinFm.IntStep ((expMemC hM hc U).fiber (s, 1)) (dataAux_2 c hc U).sumR :=
    ((sumEq_319 hM (dataAux_2 c hc U)).2 _ (valNeZero4 s)).1
  have dEqAdd : (dataAux_2 c hc U).sumR = k := by simp [BinFm.Data.sumR, dataAux_2]
  rw [dEqAdd] at lab
  rw [lab.1, eq_bot_iff, ← lab.2.2]
  refine L2F.anti _ ?_
  have : (k : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  exact_mod_cast this

theorem powLeMatrix_14 (s : K) : radius ((expMemC hM hc U).fiber (s, 1)) ^ 2 + (expMemC hM hc U).rHEqSupp ≤
    ∑ v, cPair (L2F.ofLatEl (U v)) ((expMemC hM hc U).fiber (c v, 1)) := by
  have deg : (dataAux_2 c hc U).TotalTop (expMemC hM hc U) = (expMemC hM hc U).limCofinite (expMemC hM hc U) :=
    (sumEq_319 hM (dataAux_2 c hc U)).1
  rw [powEq_118, ← deg, BinFm.Data.TotalTop, sub_add_cancel]
  refine Finset.sum_le_sum fun v _ => ?_
  simpa [dataAux_2, onePtE5] using
    (BinFm.limLeMat (onePtNeZero (c v)) (expMemC hM hc U) (L2F.ofLatEl (U v)) 1 (ceilNonposOne (U v))).2

theorem distLeOne_5 (v : Fin k) (s : K) :
    dist ((expMemC hM hc U).fiber (s, 1)) ((expMemC hM hc (Function.update U v ⊥)).fiber (s, 1)) ≤ 1 := by
  refine (BinFm.distBd11 (dataAux_2 c hc U) (dataAux_2 c hc (Function.update U v ⊥)) rfl _ (valNeZero4 s)).trans ?_
  rw [Finset.sum_eq_single v (fun w _ hw => by simp [dataAux_2, Function.update_of_ne hw]) (by simp)]
  simpa [dataAux_2, L2F.botEqZero, radius] using oneBd3 (L := M.Sub Unit) hM (U v)

theorem updateEqSuccAboveRightInjective {k : ℕ} {c : Fin (k + 1) → K} (hc : Function.Injective c) (U : Fin (k + 1) → M.Sub Unit)
    (v : Fin (k + 1)) (s : K) : (expMemC hM hc (Function.update U v ⊥)).fiber (s, 1) =
      (expMemC hM (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove)).fiber (s, 1) := by
  have := BinFm.natAbs4 (dataAux_2 _ (hc.comp v.succAbove_right_injective) (U ∘ v.succAbove))
    (dataAux_2 c hc (Function.update U v ⊥)) v.succAboveEmb 0 (fun w => ⟨1, (one_smul _ _).symm⟩)
    (fun w => by simp [dataAux_2]) (fun w hw => ?_) (s, 1) 1 one_ne_zero
  · simpa using this
  · obtain rfl : w = v := by simpa using hw
    simp [dataAux_2, L2F.botEqZero]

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

/- P.M51599 -/
section
open scoped BigOperators
namespace APF.ResGeo.ExpectConst
open Finset

variable {ι α : Type} [Fintype ι] [Nonempty ι] [Fintype α] [DecidableEq α]

theorem updateEqEq (g : ι → ℝ) (v : α) : (𝔼 σ : α → ι, g (σ v)) = 𝔼 i, g i := by
  rw [← update4 (fun σ => g (σ v)) v]
  simp

variable {K : Type} {ν : ι → K} {π : ℝ}

open Classical in
theorem posCardLe_2 (hν : UnivFilterH ν π) (c : K) : (𝔼 i, if ν i = c then (1 : ℝ) else 0) ≤ π := by
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [Fintype.expect_eq_sum_div_card, sum_boole, div_le_iff₀ pos]
  exact hν c

theorem cardBdNonneg (hν : UnivFilterH ν π) : 0 ≤ π := by
  classical
  exact (expect_nonneg fun i _ => by positivity).trans (posCardLe_2 hν (ν (Classical.arbitrary ι)))

open Classical in
theorem updateEqExpectLeLe (hν : UnivFilterH ν π) {v w : α} (h : w ≠ v) :
    (𝔼 σ : α → ι, if ν (σ v) = ν (σ w) then (1 : ℝ) else 0) ≤ π := by
  rw [← update4 _ v]
  refine expect_le univ_nonempty fun σ _ => ?_
  simpa [Function.update_of_ne h] using posCardLe_2 hν (ν (σ w))

open Classical in
/-- 以 k ^ 2 / 2 * π 为上界。 -/
theorem injectiveLePow (hν : UnivFilterH ν π) (k : ℕ) :
    (𝔼 σ : Fin k → ι, if Function.Injective (ν ∘ σ) then (0 : ℝ) else 1) ≤ k ^ 2 / 2 * π := by
  have point : ∀ σ : Fin k → ι, (if Function.Injective (ν ∘ σ) then (0 : ℝ) else 1) ≤
      (∑ p ∈ (univ : Finset (Fin k)).offDiag, if ν (σ p.1) = ν (σ p.2) then (1 : ℝ) else 0) / 2 := fun σ => by
    split_ifs with h
    · exact div_nonneg (sum_nonneg fun _ _ => by positivity) zero_le_two
    · obtain ⟨v, w, hvw, ne⟩ := Function.not_injective_iff.1 h
      have sub : ({(v, w), (w, v)} : Finset (Fin k × Fin k)) ⊆ univ.offDiag := by
        simp [insert_subset_iff, ne, ne.symm]
      have := sum_le_sum_of_subset_of_nonneg (f := fun p => if ν (σ p.1) = ν (σ p.2) then (1 : ℝ) else 0) sub
        fun _ _ _ => by positivity
      rw [sum_pair (by simp [ne]), ite_eq_left (by exact hvw), ite_eq_left (by exact hvw.symm)] at this
      linarith
  refine (expect_le_expect fun σ _ => point σ).trans ?_
  rw [← expect_div, expect_sum_comm]
  have mvPLeCard := sum_le_card_nsmul (univ : Finset (Fin k)).offDiag
    (fun p => 𝔼 σ : Fin k → ι, if ν (σ p.1) = ν (σ p.2) then (1 : ℝ) else 0) π
    fun p hp => updateEqExpectLeLe hν (mem_offDiag.1 hp).2.2.symm
  have card : (((univ : Finset (Fin k)).offDiag.card : ℕ) : ℝ) ≤ k ^ 2 := by
    rw [offDiag_card, card_fin, sq]
    exact_mod_cast Nat.sub_le _ _
  rw [nsmul_eq_mul] at mvPLeCard
  have := mul_le_mul_of_nonneg_right card (cardBdNonneg hν)
  linarith

end APF.ResGeo.ExpectConst
end

/- P.M40256 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.ResGeo.ExpectConst
open RMA Finset

variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {ι : Type} [Fintype ι]
variable (hM : M.mass = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {σ : Fin (2 * r) → ι}

abbrev lab (ϑ : ℝ) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) (v : Fin (2 * r)) : M.Sub Unit :=
  subAux_72 ϑ r (z (σ v)) v

omit [Fintype ι] in
theorem injectiveDataEqLab (h : Function.Injective (ν ∘ σ)) (s : K) :
    injectiveData hM ν ϑ r z σ s = (ϑ • (expMemC hM h (lab ϑ r z σ)).fiber (s, 1)).shift (-(r * ϑ)) := dite_eq_left h
omit [Fintype ι] in
theorem injectiveDataEqZero_2 (h : ¬ Function.Injective (ν ∘ σ)) (s : K) : injectiveData hM ν ϑ r z σ s = 0 := dite_eq_right h
omit [Fintype ι] in
theorem injectiveDataEqLab_2 (h : Function.Injective (ν ∘ σ)) : injectiveData_2 hM ν ϑ r z σ = ϑ ^ 2 * (expMemC hM h (lab ϑ r z σ)).rHEqSupp :=
  dite_eq_left h
omit [Fintype ι] in
theorem injectiveDataEqZero (h : ¬ Function.Injective (ν ∘ σ)) : injectiveData_2 hM ν ϑ r z σ = 0 := dite_eq_right h

omit [Fintype ι] in
theorem matrixEq_280 (h : Function.Injective (ν ∘ σ)) (s : K) (u : M.F) :
    cPair u (injectiveData hM ν ϑ r z σ s) = -(r * ϑ) * u.mom1 + ϑ * cPair u ((expMemC hM h (lab ϑ r z σ)).fiber (s, 1)) := by
  rw [injectiveDataEqLab hM h, L2F.matE26, matE2, add_comm]

omit [Fintype ι] in
theorem injectiveDataEqLab_3 (h : Function.Injective (ν ∘ σ)) (s : K) :
    (injectiveData hM ν ϑ r z σ s).mom1 = -(r * ϑ) + ϑ * ∑ v, val (lab ϑ r z σ v) := by
  have : totalRank (M.Sub Unit) = 1 := hM
  rw [injectiveDataEqLab hM h, L2F.natAbsEqAdd, L2F.mul2, sumEq_76, this, mul_one, add_comm]

omit [Fintype ι] in
theorem injectiveDataEq_3 (h : Function.Injective (ν ∘ σ)) (s : K) : radius (injectiveData hM ν ϑ r z σ s) ^ 2 =
    -(r * ϑ) * (injectiveData hM ν ϑ r z σ s).mom1 +
      ϑ * (-(r * ϑ) * ∑ v, val (lab ϑ r z σ v) + ϑ * radius ((expMemC hM h (lab ϑ r z σ)).fiber (s, 1)) ^ 2) := by
  rw [← matEqPow, matrixEq_280 hM h, matE, matrixEq_280 hM h, sumEq_76, matEqPow]

omit [Fintype ι] in
theorem stepCondInjectiveData_2 (σ : Fin (2 * r) → ι) (s : K) : StepH (injectiveData hM ν ϑ r z σ s) (r * ϑ) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · rw [injectiveDataEqZero_2 hM h]
    exact negNonposTransLt (by positivity)
  rw [injectiveDataEqLab hM h]
  rcases eq_or_ne ϑ 0 with rfl | hValuePos_4
  · simpa [RMA.zero_smul'] using negNonposTransLt (L := M.Sub Unit) le_rfl
  have pos : (0 : ℝ) < ϑ := by positivity
  refine ⟨?_, fun a ha => ?_⟩
  · rw [L2F.natAbsEqStep, L2F.stepBd hValuePos_4, sub_self, zero_div, stepEqTop_7]
  · rw [L2F.natAbsEqStep, L2F.stepBd hValuePos_4, stepEqBot_6]
    rw [lt_div_iff₀ pos]
    push_cast
    linarith

omit [Fintype ι] in
theorem injectiveDataLeMul (σ : Fin (2 * r) → ι) (s : K) : radius (injectiveData hM ν ϑ r z σ s) ≤ r * ϑ :=
  rBound_6 hM (by positivity) (stepCondInjectiveData_2 hM σ s)

omit [Fintype ι] in
theorem injectiveDataBound (h : Function.Injective (ν ∘ σ)) (s : K) :
    radius (injectiveData hM ν ϑ r z σ s) ^ 2 + injectiveData_2 hM ν ϑ r z σ ≤ -(r * ϑ) * (injectiveData hM ν ϑ r z σ s).mom1 +
      ϑ * ∑ v, cPair (L2F.ofLatEl (lab ϑ r z σ v)) (injectiveData hM ν ϑ r z σ (ν (σ v))) := by
  have := mul_le_mul_of_nonneg_left (powLeMatrix_14 hM h (lab ϑ r z σ) s) (sq_nonneg (ϑ : ℝ))
  simp only [injectiveDataEq_3 hM h, injectiveDataEqLab_2 hM h, matrixEq_280 hM h, L2F.matIdEq, sum_add_distrib, ← mul_sum]
  simp only [Function.comp] at this ⊢
  linarith

omit [Fintype ι] in
theorem distLeMul_73 (v : Fin (2 * r)) (i : ι) (h : Function.Injective (ν ∘ σ))
    (h' : Function.Injective (ν ∘ Function.update σ v i)) (s : K) :
    dist (injectiveData hM ν ϑ r z (Function.update σ v i) s) (injectiveData hM ν ϑ r z σ s) ≤ 2 * ϑ := by
  rw [injectiveDataEqLab hM h, injectiveDataEqLab hM h', L2F.dist17, RMA.dist_smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right (distBound_145 hM h' _ h _ v (fun w hw => ?_) s) ϑ.2
  simp [lab, Function.update_of_ne hw]

open Classical in
def suppLeLog (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ := if Function.Injective (ν ∘ σ) then 0 else 1

omit [Fintype ι] in
theorem matrixLeUpdate (v : Fin (2 * r)) (i : ι) (U : M.Sub Unit) (s : K) :
    cPair (L2F.ofLatEl U) (injectiveData hM ν ϑ r z (Function.update σ v i) s) - cPair (L2F.ofLatEl U) (injectiveData hM ν ϑ r z σ s) ≤
      2 * ϑ + r * ϑ * suppLeLog ν (Function.update σ v i) + r * ϑ * suppLeLog ν σ := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have b₁ := (abs_le.1 ((mulLeOfLeOneLeftOneBoundLe hm U _).trans (injectiveDataLeMul hM (ν := ν) (ϑ := ϑ) (z := z) σ s))).1
  have b₂ := (abs_le.1 ((mulLeOfLeOneLeftOneBoundLe hm U _).trans
    (injectiveDataLeMul hM (ν := ν) (ϑ := ϑ) (z := z) (Function.update σ v i) s))).2
  have h₀ : (0 : ℝ) ≤ ϑ := ϑ.2
  have h₁ : (0 : ℝ) ≤ r * ϑ := by positivity
  by_cases h : Function.Injective (ν ∘ σ) <;> by_cases h' : Function.Injective (ν ∘ Function.update σ v i) <;>
    simp only [suppLeLog, h, h', ite_true, ite_false, mul_zero, mul_one, add_zero]
  · exact (matLeDist _ _ _).trans ((mul_le_of_le_one_left dist_nonneg (oneBd3 hm U)).trans
      (distLeMul_73 hM v i h h' s))
  · rw [injectiveDataEqZero_2 hM h', matEqZero]; linarith
  · rw [injectiveDataEqZero_2 hM h, matEqZero]; linarith
  · rw [injectiveDataEqZero_2 hM h, injectiveDataEqZero_2 hM h', matEqZero]; linarith

variable [Nonempty ι]

omit [Field K] [Infinite K] in
theorem powBoundAux_139 (hν : UnivFilterH ν π) : (𝔼 σ : Fin (2 * r) → ι, suppLeLog ν σ) ≤ 2 * r ^ 2 * π := by
  refine (injectiveLePow hν (2 * r)).trans_eq ?_
  push_cast
  ring

theorem matrixLePow_7 (hν : UnivFilterH ν π) (v : Fin (2 * r)) :
    (𝔼 σ : Fin (2 * r) → ι, (cPair (L2F.ofLatEl (lab ϑ r z σ v)) (injectiveData hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i)))) ≤ 2 * ϑ + 4 * r ^ 3 * π * ϑ := by
  have step : (𝔼 σ : Fin (2 * r) → ι, 𝔼 i,
      (cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z (Function.update σ v i) (ν i)) -
        cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i)))) ≤
      𝔼 σ : Fin (2 * r) → ι, 𝔼 i, (2 * ϑ + r * ϑ * suppLeLog ν (Function.update σ v i) + r * ϑ * suppLeLog ν σ) :=
    expect_le_expect fun σ _ => expect_le_expect fun i _ => matrixLeUpdate hM v i _ _
  simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    update4 (suppLeLog ν) v] at step
  rw [expect_sub_distrib, ← update4 _ v]
  simp only [lab, Function.update_self]
  have := mul_le_mul_of_nonneg_left (powBoundAux_139 (r := r) hν) (show (0 : ℝ) ≤ r * ϑ by positivity)
  linarith

def intCoeff (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (σ : Fin (2 * r) → ι) : ℝ :=
  radius (injectiveData hM ν ϑ r z σ 0) ^ 2 - (𝔼 i, cPair (z i) (injectiveData hM ν ϑ r z σ (ν i))) + injectiveData_2 hM ν ϑ r z σ

omit [Nonempty ι] in
theorem valueEqZero_227 (h : ¬ Function.Injective (ν ∘ σ)) : intCoeff hM ν ϑ r z σ = 0 := by
  simp [intCoeff, injectiveDataEqZero_2 hM h, injectiveDataEqZero hM h, matEqZero, valEqZero8]

theorem rangeLeAdd_3 (hValuePos_4 : 0 < ϑ) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ)) (σ : Fin (2 * r) → ι) :
    intCoeff hM ν ϑ r z σ ≤ ϑ * ∑ v, (cPair (L2F.ofLatEl (lab ϑ r z σ v)) (injectiveData hM ν ϑ r z σ (ν (σ v))) -
      𝔼 i, cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i))) := by
  by_cases h : Function.Injective (ν ∘ σ)
  swap
  · simp [valueEqZero_227 hM h, injectiveDataEqZero_2 hM h, matEqZero]
  have key := injectiveDataBound hM (ϑ := ϑ) (z := z) h 0
  have cellA : ∀ i, cPair (z i) (injectiveData hM ν ϑ r z σ (ν i)) = -(r * ϑ) * (injectiveData hM ν ϑ r z σ 0).mom1 +
      ϑ * ∑ v, cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (injectiveData hM ν ϑ r z σ (ν i)) := fun i => by
    rw [stepEq_18 hValuePos_4 (hz i), injectiveDataEqLab_3 hM h, injectiveDataEqLab_3 hM h]
    rfl
  simp only [intCoeff, cellA, expect_add_distrib, ← mul_expect, Fintype.expect_const, expect_sum_comm,
    sum_sub_distrib]
  linarith

theorem powBoundAux_164 (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, intCoeff hM ν ϑ r z σ) ≤ 4 * r * ϑ ^ 2 + 8 * r ^ 4 * π * ϑ ^ 2 := by
  refine (expect_le_expect fun σ _ => rangeLeAdd_3 hM hValuePos_4 hz σ).trans ?_
  rw [← mul_expect, expect_sum_comm]
  have := sum_le_card_nsmul univ _ _ fun v _ => matrixLePow_7 hM (ϑ := ϑ) (r := r) (z := z) hν v
  refine (mul_le_mul_of_nonneg_left this ϑ.2).trans_eq ?_
  simp only [card_fin, nsmul_eq_mul, NNReal.val_eq_coe]
  push_cast
  ring

end APF.ResGeo.ExpectConst
end
end

/- P.M18710 -/
section
open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ExpectConst
open RMA Finset

theorem integralLeToReal {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ} (hf : IntervalIntegrable f volume a b)
    {g : ℝ → ℝ≥0∞} (hg : ∫⁻ t, g t ≠ ∞) (h : ∀ t, ENNReal.ofReal (f t) ≤ g t) :
    ∫ t in a..b, f t ≤ (∫⁻ t, g t).toReal := by
  rw [intervalIntegral.integral_of_le hab, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf.1]
  exact (sub_le_self _ ENNReal.toReal_nonneg).trans
    (ENNReal.toReal_mono hg ((setLIntegral_le_lintegral _ _).trans (lintegral_mono h)))

variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {hM : M.mass = 1} (L : SubHom M hM)

theorem evalEqEq_27 (s : K) (ξ : L2F L.S) : (L.evalEq_14 s ξ).mom1 = ξ.mom1 := L2F.msSndEq _ _ _ ξ

/-- 构造满足极化配对条件的 H。 -/
theorem exliftA {k : ℕ} {c : Fin k → K} (hc : Function.Injective c) (U : Fin k → M.Sub Unit) :
    ∃ H : L2F L.S, (∀ s, L.evalEq_14 s H = (expMemC hM hc U).fiber (s, 1)) ∧ L.stepSub_2 H ≤ ENNReal.ofReal (expMemC hM hc U).rHEqSupp ∧
      ∀ (ξ : L2F L.S) (R : ℝ), 0 ≤ R → StepH ξ R → L.stepSub_2 ξ ≠ ∞ →
        ∑ v, cPair (L2F.ofLatEl (U v)) (L.evalEq_14 (c v) ξ) - (L.stepSub_2 ξ).toReal ≤ cPair ξ H := by
  obtain ⟨H, htRank, torsionPoints, hdegAux⟩ := L.hn (dataAux_2 c hc U)
  have ev : ∀ s, L.evalEq_14 s H = (expMemC hM hc U).fiber (s, 1) := fun s => L2F.ext (funext (htRank s))
  refine ⟨H, ev, torsionPoints, fun ξ R hR hξ fin => ?_⟩
  have mean : H.mom1 = ∑ v, val (U v) := by rw [← evalEqEq_27 L 0, ev, sumEq_76]
  have node : ∀ v, cPair (L2F.ofLatEl (U v)) (L.evalEq_14 (c v) ξ) =
      -R * val (U v) + ∫ a in -R..R, cPair (L2F.ofLatEl ((L.evalEq_14 (c v) ξ).step a)) (L2F.ofLatEl (U v)) := fun v => by
    have := (L.stepCondIff (c v)).2 hξ
    rw [matE, L2F.mat60 hR this.1 this.2, L2F.matIdEq]
  have revA := fun v => L2F.intervalGtMat (L.evalEq_14 (c v) ξ) (L2F.ofLatEl (U v)) (-R) R
  have hIntegrableEqInt := L2F.intervalGtMat ξ H (-R) R
  have rangeInt : IntervalIntegrable (fun a => ∑ v, cPair (L2F.ofLatEl ((L.evalEq_14 (c v) ξ).step a)) (L2F.ofLatEl (U v)))
      volume (-R) R := (IntervalIntegrable.sum univ fun v _ => revA v).congr fun a _ => by simp
  have key := integralLeToReal (by linarith) (rangeInt.sub hIntegrableEqInt) fin fun a => by
    rcases eq_or_ne (L.dg (ξ.step a)) ∞ with h | h
    · rw [h]; exact le_top
    refine ENNReal.ofReal_le_of_le_toReal ?_
    have := hdegAux U c (fun _ => rfl) (fun _ => rfl) _ h
    simp only [L2F.mat29, inf_comm _ (U _)]
    exact sub_le_comm.1 this
  rw [intervalIntegral.integral_sub rangeInt hIntegrableEqInt, intervalIntegral.integral_finsetSum fun v _ => revA v] at key
  rw [L2F.mat60 hR hξ.1 hξ.2, mean]
  simp only [node, sum_add_distrib, ← mul_sum, SubHom.stepSub_2]
  linarith

variable {L} {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F} {ξ : L2F L.S}

def matrixLab (L : SubHom M hM) (ν : ι → K) (ϑ : ℝ≥0) (r : ℕ) (z : ι → M.F) (ξ : L2F L.S) (σ : Fin (2 * r) → ι) : ℝ :=
  -(r * ϑ) * ξ.mom1 + ϑ * (∑ v, cPair (L2F.ofLatEl (lab ϑ r z σ v)) (L.evalEq_14 (ν (σ v)) ξ) - (L.stepSub_2 ξ).toReal)

theorem matrixLabEq (hValuePos_4 : 0 < ϑ) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ)) (ξ : L2F L.S) :
    (𝔼 σ : Fin (2 * r) → ι, matrixLab L ν ϑ r z ξ σ) = L.matrixEvalEq ν ϑ z ξ := by
  have coord : ∀ v, (𝔼 σ : Fin (2 * r) → ι, cPair (L2F.ofLatEl (lab ϑ r z σ v)) (L.evalEq_14 (ν (σ v)) ξ)) =
      𝔼 i, cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (L.evalEq_14 (ν i) ξ) := fun v =>
    updateEqEq (fun i => cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (L.evalEq_14 (ν i) ξ)) v
  have cellA : ∀ i, cPair (z i) (L.evalEq_14 (ν i) ξ) =
      -(r * ϑ) * ξ.mom1 + ϑ * ∑ v, cPair (L2F.ofLatEl (subAux_72 ϑ r (z i) v)) (L.evalEq_14 (ν i) ξ) := fun i => by
    rw [stepEq_18 hValuePos_4 (hz i), evalEqEq_27]
    rfl
  simp only [matrixLab, SubHom.matrixEvalEq, cellA, expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const,
    expect_sum_comm, coord]
  ring

omit [Fintype ι] [Nonempty ι] in
theorem matrixLabLePow (hξ : StepH ξ (r * ϑ)) (σ : Fin (2 * r) → ι) : matrixLab L ν ϑ r z ξ σ ≤ 3 * (r * ϑ) ^ 2 := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have h₀ : (0 : ℝ) ≤ r * ϑ := by positivity
  have idealEqLog := rBound_6 L.hOneEq_3 h₀ hξ
  have mean := (abs_le.1 ((rBd5 L.hOneEq_3 ξ).trans idealEqLog)).1
  have algMapIff := sum_le_card_nsmul univ (fun v => cPair (L2F.ofLatEl (lab ϑ r z σ v)) (L.evalEq_14 (ν (σ v)) ξ)) (r * ϑ)
    fun v _ => (le_abs_self _).trans ((mulLeOfLeOneLeftOneBoundLe hm _ _).trans ((L.evalEqEq_11 _ ξ).trans_le idealEqLog))
  rw [card_fin, nsmul_eq_mul] at algMapIff
  push_cast at algMapIff
  have h₁ := mul_le_mul_of_nonneg_left ((sub_le_self _ (L.stepSub_2 ξ).toReal_nonneg).trans algMapIff) ϑ.coe_nonneg
  have h₂ := mul_le_mul_of_nonneg_left mean h₀
  rw [matrixLab]
  linarith

theorem rangeCoeNonneg (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, StepH (z i) (r * ϑ))
    (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ) : StepH ξ (r * ϑ) := by
  obtain ⟨finIdx, h', range⟩ := L.exMatIsUnit hν (show (0 : ℝ) < ϑ from hValuePos_4) (R := r * ϑ) (by positivity)
    (by nlinarith [ϑ.coe_nonneg]) z hz
  have : dist ξ finIdx ≤ 0 := by simpa using hξ.evalBd h'
  rwa [dist_le_zero.1 this]

theorem distLeMatrixLab (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ) (range : StepH ξ (r * ϑ)) {σ : Fin (2 * r) → ι}
    (h : Function.Injective (ν ∘ σ)) : ∃ Ξ : L2F L.S, (∀ s, L.evalEq_14 s Ξ = injectiveData hM ν ϑ r z σ s) ∧
      dist Ξ ξ ^ 2 ≤ intCoeff hM ν ϑ r z σ + radius ξ ^ 2 - matrixLab L ν ϑ r z ξ σ := by
  obtain ⟨H, htRank, torsionPoints, hdegAux⟩ := exliftA L h (lab ϑ r z σ)
  have ev : ∀ s, L.evalEq_14 s ((ϑ • H).shift (-(r * ϑ))) = injectiveData hM ν ϑ r z σ s := fun s => by
    rw [L.evalEqEq_21, L.evalEqEq_8, htRank, injectiveDataEqLab hM h]
  refine ⟨_, ev, ?_⟩
  have top22 : L.stepSub_2 H ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top torsionPoints
  have hNatAbsEqMul : L.stepSub_2 ((ϑ • H).shift (-(r * ϑ))) = ϑ * L.stepSub_2 H := by rw [L.natAbsEq_16, L.mulEq_109]
  have up := hξ.finrankBound_22 (ζ := (ϑ • H).shift (-(r * ϑ))) (hNatAbsEqMul ▸ ENNReal.mul_ne_top ENNReal.coe_ne_top top22)
  have dg := mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (valNonneg59 _) torsionPoints) (sq_nonneg (ϑ : ℝ))
  have low := mul_le_mul_of_nonneg_left (hdegAux ξ _ (by positivity) range hξ.1) ϑ.coe_nonneg
  have prod : cPair ((ϑ • H).shift (-(r * ϑ))) ξ = ϑ * cPair ξ H + -(r * ϑ) * ξ.mom1 := by
    rw [L2F.mat33, mat4, matE]
  simp only [SubHom.matrixEvalEq, ev, hNatAbsEqMul, ENNReal.toReal_mul, ENNReal.coe_toReal] at up
  simp only [Function.comp] at low
  rw [intIoi, intCoeff, ← ev 0, L.evalEqEq_11, injectiveDataEqLab_2 hM h, matrixLab]
  linarith

/-- 分情况证明 ℝ, (∀ σ, 0 ≤ err σ) 等条件。 -/
theorem distLeErr_2 (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ : 2 * r * π ≤ 1) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ))
    (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ) : ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 4 * r * ϑ ^ 2 + 14 * r ^ 4 * π * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (injectiveData hM ν ϑ r z σ s) (L.evalEq_14 s ξ) ^ 2 ≤ err σ := by
  have range := rangeCoeNonneg hValuePos_4 hν hπ (fun i => (hz i).2) hξ
  have opTgt : ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (injectiveData hM ν ϑ r z σ s) (L.evalEq_14 s ξ) ^ 2 ≤
      intCoeff hM ν ϑ r z σ + radius ξ ^ 2 - matrixLab L ν ϑ r z ξ σ := fun σ h s => by
    obtain ⟨Ξ, ev, powerSeriesCoeff_13⟩ := distLeMatrixLab hξ range h
    rw [← ev]
    exact (pow_le_pow_left₀ dist_nonneg (L.distBound_40 s Ξ ξ) 2).trans powerSeriesCoeff_13
  refine ⟨fun σ => intCoeff hM ν ϑ r z σ + radius ξ ^ 2 - matrixLab L ν ϑ r z ξ σ + 3 * (r * ϑ) ^ 2 * suppLeLog ν σ,
    fun σ => ?_, ?_, fun σ h s => ?_⟩
  · by_cases h : Function.Injective (ν ∘ σ)
    · simpa [suppLeLog, h] using (sq_nonneg _).trans (opTgt σ h 0)
    · have := matrixLabLePow (ν := ν) (z := z) range σ
      simp only [suppLeLog, h, ite_false, valueEqZero_227 hM h]
      linarith [sq_nonneg (radius ξ)]
  · simp only [expect_add_distrib, expect_sub_distrib, ← mul_expect, Fintype.expect_const, matrixLabEq hValuePos_4 hz,
      hξ.powEq_53]
    have h₁ := powBoundAux_164 hM hValuePos_4 hν hz
    have h₂ := mul_le_mul_of_nonneg_left (powBoundAux_139 (r := r) hν) (show (0 : ℝ) ≤ 3 * (r * ϑ) ^ 2 by positivity)
    linarith
  · simpa [suppLeLog, h] using opTgt σ h s

end APF.ResGeo.ExpectConst
end
end

/- P.M50908 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA ExpectConst

variable {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {ι : Type} [Fintype ι]

variable [Nonempty ι] (hM : M.mass = 1) {ν : ι → K} {ϑ : ℝ≥0} {r : ℕ} {π : ℝ} {z : ι → M.F}
omit [Nonempty ι] [Fintype ι] in
theorem injectiveDataNonneg (σ) : 0 ≤ injectiveData_2 hM ν ϑ r z σ := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [injectiveDataEqLab_2 hM h]
    exact mul_nonneg (sq_nonneg _) (valNonneg59 _)
  · rw [injectiveDataEqZero hM h]
omit [Nonempty ι] [Fintype ι] in
theorem stepCondInjectiveData (σ s) : StepH (injectiveData hM ν ϑ r z σ s) (r * ϑ) := stepCondInjectiveData_2 hM σ s
omit [Nonempty ι] [Fintype ι] in
theorem injectiveDataEq_2 (σ s s') : radius (injectiveData hM ν ϑ r z σ s) = radius (injectiveData hM ν ϑ r z σ s') := by
  by_cases h : Function.Injective (ν ∘ σ)
  · rw [← sq_eq_sq₀ (valNN _) (valNN _)]
    simp only [injectiveDataEq_3 hM h, injectiveDataEqLab_3 hM h, powEq_118]
  · rw [injectiveDataEqZero_2 hM h, injectiveDataEqZero_2 hM h]
omit [Nonempty ι] [Fintype ι] in
theorem matrixBound_38 (hValuePos_4 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ u : M.F)
    (h₀ : StepStep z₀ ϑ (r * ϑ)) (hu : ∀ i a, cPair (L2F.ofLatEl ((z i).step a)) u = cPair (L2F.ofLatEl (z₀.step a)) u) (s : K) :
    cPair z₀ u ≤ cPair (injectiveData hM ν ϑ r z σ s) u := by
  have pos := BinFm.aId (dataAux_2 _ h (ExpectConst.lab ϑ r z σ)) _ (valNeZero4 s) u
  rw [stepEq_18 hValuePos_4 h₀, matE (injectiveData hM ν ϑ r z σ s), matrixEq_280 hM h, matE u]
  refine add_le_add_right (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ pos) ϑ.coe_nonneg) _
  exact Finset.sum_congr rfl fun v _ => (hu (σ v) _).symm
omit [Nonempty ι] [Fintype ι] in
theorem injectiveDataEq (hValuePos_4 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (z₀ : M.F)
    (h₀ : StepStep z₀ ϑ (r * ϑ)) (hu : ∀ i a, val ((z i).step a) = val (z₀.step a)) (s : K) :
    (injectiveData hM ν ϑ r z σ s).mom1 = z₀.mom1 := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have cellA := stepEq_18 hValuePos_4 h₀ (L2F.const 1)
  simp only [L2F.cardEqC, matE _ (L2F.const 1), L2F.matEqMul, L2F.matIdEq, hm, one_mul, mul_one] at cellA
  rw [injectiveDataEqLab_3 hM h, cellA]
  simp only [ExpectConst.lab, subAux_72, hu]
  rfl

private theorem unifLeCard {c : ℝ} (hc : c ≤ 80) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    4 * r * (ϑ : ℝ) ^ 2 + c * r ^ 4 * π * ϑ ^ 2 ≤ 5 * r * ϑ ^ 2 := by
  have h₁ : c * r ^ 3 * π ≤ 1 := le_trans (by gcongr) hπ
  have h₂ := mul_le_mul_of_nonneg_right h₁ (show (0 : ℝ) ≤ r * ϑ ^ 2 by positivity)
  linarith

private theorem finrankLeMult {m : ℕ} (hm₀ : m ≠ 0) (hm : m ≤ 3) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) :
    80 * r ^ m * π ≤ 1 := by
  have : (r : ℝ) ^ m ≤ r ^ 3 := by
    rcases r.eq_zero_or_pos with rfl | hr
    · simp [hm₀]
    · exact pow_le_pow_right₀ (Nat.one_le_cast.2 hr) hm
  exact le_trans (by gcongr) hπ

theorem injectiveDataLePow (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ : 80 * r ^ 3 * π ≤ 1) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ)) :
    (𝔼 σ : Fin (2 * r) → ι, (radius (injectiveData hM ν ϑ r z σ 0) ^ 2 -
      (𝔼 i, cPair (z i) (injectiveData hM ν ϑ r z σ (ν i))) + injectiveData_2 hM ν ϑ r z σ)) ≤ 5 * r * ϑ ^ 2 :=
  (powBoundAux_164 hM hValuePos_4 hν hz).trans (unifLeCard (by norm_num) (cardBdNonneg hν) hπ)
theorem distLeErr (L : SubHom M hM) (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ : 80 * r ^ 3 * π ≤ 1)
    (hz : ∀ i, StepStep (z i) ϑ (r * ϑ)) {ξ : L2F L.S} (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * ϑ ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → ∀ s, dist (injectiveData hM ν ϑ r z σ s) (L.evalEq_14 s ξ) ^ 2 ≤ err σ := by
  have hπ₀ := cardBdNonneg hν
  have hπ₁ := finrankLeMult one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨err, h₀, h₁, h₂⟩ := distLeErr_2 hValuePos_4 hν (by linarith) hz hξ
  exact ⟨err, h₀, h₁.trans (unifLeCard (by norm_num) hπ₀ hπ), h₂⟩

section Compare
variable {N : FMS.{0} K} (hN : N.mass = 1) (φ : M.toSMS.Hom N.toSMS)
  (hφ : ∀ A : M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A)

omit [Infinite K] in
private theorem distEq_71 (x y : M.F) : dist (FMS.mapF φ hφ x) (FMS.mapF φ hφ y) = dist x y :=
  L2F.dist30 _ _ _ (map_inf (φ.app Unit)) x y

omit [Fintype ι] [Nonempty ι] in
private theorem injectiveDataEq_4 (hValuePos_4 : 0 < ϑ) {σ : Fin (2 * r) → ι} (h : Function.Injective (ν ∘ σ)) (s : K) :
    injectiveData hN ν ϑ r (fun i => FMS.mapF φ hφ (z i)) σ s = FMS.mapF φ hφ (injectiveData hM ν ϑ r z σ s) := by
  have hom := BinFm.appD φ hφ (dataAux_2 _ h (ExpectConst.lab ϑ r z σ))
    (dataAux_2 _ h (ExpectConst.lab ϑ r (fun i => FMS.mapF φ hφ (z i)) σ)) rfl (fun v => ?_) (s, 1)
  · rw [injectiveDataEqLab hN h, injectiveDataEqLab hM h, hom]
    apply L2F.ext
    funext a
    simp only [FMS.mapF, L2F.natAbsEqStep, L2F.stepBd hValuePos_4.ne', L2F.stepE2]
  · apply L2F.ext
    funext a
    change (L2F.ofLatEl (φ.app Unit (ExpectConst.lab ϑ r z σ v))).step a = φ.app Unit ((L2F.ofLatEl (ExpectConst.lab ϑ r z σ v)).step a)
    simp only [L2F.stepEqBot2]
    split_ifs
    exacts [(φ.app Unit).map_top'.symm, rfl, (φ.app Unit).map_bot'.symm]

omit [Field K] [Infinite K] in
private theorem jLeRk (hν : UnivFilterH ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {f : (Fin (2 * r) → ι) → ℝ} {B : ℝ}
    (hB : 0 < B) (h₀ : ∀ σ, 0 ≤ f σ) (hf : (𝔼 σ, f σ) ≤ B) : ∃ σ, Function.Injective (ν ∘ σ) ∧ f σ ≤ 2 * B := by
  have hπ₂ := finrankLeMult two_ne_zero (by norm_num) (cardBdNonneg hν) hπ
  have mean : (𝔼 σ, (f σ + 4 * B * suppLeLog ν σ)) ≤ 2 * B := by
    rw [Finset.expect_add_distrib, ← Finset.mul_expect]
    have : (𝔼 σ : Fin (2 * r) → ι, suppLeLog ν σ) ≤ 1 / 4 := (powBoundAux_139 hν).trans (by linarith)
    nlinarith
  obtain ⟨σ, -, hσ⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty mean
  by_cases h : Function.Injective (ν ∘ σ)
  · exact ⟨σ, h, by simpa [suppLeLog, h] using hσ⟩
  · simp only [suppLeLog, h, ite_false] at hσ
    linarith [h₀ σ]

/-- 以 7 * √r * ϑ 为上界。 -/
private theorem distLeMul_83 (L : SubHom M hM) (L' : SubHom N hN) (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) (hr : 0 < r) (hz : ∀ i, StepStep (z i) ϑ (r * ϑ))
    (hz' : ∀ i, StepStep (FMS.mapF φ hφ (z i)) ϑ (r * ϑ)) {ξ : L2F L.S} {finIdx : L2F L'.S} (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ)
    (hAevalIffEval : L'.StepSubSubalgebraEndCond ν ϑ (fun i => FMS.mapF φ hφ (z i)) finIdx) (s : K) :
    dist (FMS.mapF φ hφ (L.evalEq_14 s ξ)) (L'.evalEq_14 s finIdx) ≤ 7 * √r * ϑ := by
  obtain ⟨e, e₀, e₁, e₂⟩ := distLeErr hM L hValuePos_4 hν hπ hz hξ
  obtain ⟨e', realAux_104, e₁', e₂'⟩ := distLeErr hN L' hValuePos_4 hν hπ hz' hAevalIffEval
  obtain ⟨σ, h, hσ⟩ := jLeRk hν hπ (f := fun σ => e σ + e' σ) (B := 10 * r * ϑ ^ 2) (by positivity)
    (fun σ => add_nonneg (e₀ σ) (realAux_104 σ)) (by rw [Finset.expect_add_distrib]; linarith)
  have h₁ := e₂ σ h s
  have h₂ := e₂' σ h s
  rw [← distEq_71 φ hφ] at h₁
  rw [injectiveDataEq_4 hM hN φ hφ hValuePos_4 h] at h₂
  refine (dist_triangle_left _ _ (FMS.mapF φ hφ (injectiveData hM ν ϑ r z σ s))).trans ?_
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
  have : (0 : ℝ) ≤ r * ϑ ^ 2 := by positivity
  nlinarith [sq_nonneg (dist (FMS.mapF φ hφ (injectiveData hM ν ϑ r z σ s)) (FMS.mapF φ hφ (L.evalEq_14 s ξ)) -
    dist (FMS.mapF φ hφ (injectiveData hM ν ϑ r z σ s)) (L'.evalEq_14 s finIdx))]
end Compare

omit hM in
private theorem inlBoundBound {hM : M.mass = 1} (L : SubHom M hM) (hValuePos_4 : (0 : ℝ) < ϑ) (hν : UnivFilterH ν π)
    (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hr : R ≤ r * ϑ) (hz : ∀ i, StepH (z i) R) {ξ : L2F L.S}
    (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ) : ∃ ζ, L.StepSubSubalgebraEndCond ν ϑ (fun i => (z i).discretize ϑ 0 hValuePos_4) ζ ∧ dist ξ ζ ≤ ϑ := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  have hπ₀ := cardBdNonneg hν
  have hπ₁ := finrankLeMult one_ne_zero (by norm_num) hπ₀ hπ
  have : 0 ≤ r * π := by positivity
  obtain ⟨ζ, hζ, -⟩ := L.exMatIsUnit hν hValuePos_4 (R := r * ϑ) (by positivity) (by nlinarith) _
    fun i => (inlBound_4 hValuePos_4 (hz i) hr).2
  refine ⟨ζ, hζ, (hξ.evalBd hζ).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)⟩
  simpa [hm] using L2F.distLeMul (θ := 0) hValuePos_4 (z i)

/-- 以 9 * √r * ϑ 为上界。 -/
theorem appStepCond {N : FMS.{0} K} (hN : N.mass = 1) (φ : M.toSMS.Hom N.toSMS)
    (hφ : ∀ A : M.Sub Unit, FMS.rank (M := N) (φ.app Unit A) = FMS.rank A) (L : SubHom M hM) (L' : SubHom N hN)
    (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ : 80 * r ^ 3 * π ≤ 1) {R : ℝ} (hR : 0 ≤ R) (hr : R + ϑ ≤ r * ϑ)
    (hz : ∀ i, StepH (z i) R) {ξ : L2F L.S} {finIdx : L2F L'.S} (hξ : L.StepSubSubalgebraEndCond ν ϑ z ξ)
    (hAevalIffEval : L'.StepSubSubalgebraEndCond ν ϑ (fun i => FMS.mapF φ hφ (z i)) finIdx) (s : K) :
    dist (FMS.mapF φ hφ (L.evalEq_14 s ξ)) (L'.evalEq_14 s finIdx) ≤ 9 * √r * ϑ := by
  have pos : (0 : ℝ) < ϑ := hValuePos_4
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have hr' : R ≤ r * ϑ := by linarith
  have hz' : ∀ i, StepH (FMS.mapF φ hφ (z i)) R := fun i =>
    ⟨(congrArg (φ.app Unit) (hz i).1).trans (map_top _), fun a ha =>
      (congrArg (φ.app Unit) ((hz i).2 a ha)).trans (map_bot _)⟩
  obtain ⟨ζ, hζ, d⟩ := inlBoundBound L pos hν hπ hr' hz hξ
  obtain ⟨ζ', hζ', d'⟩ := inlBoundBound L' pos hν hπ hr' hz' hAevalIffEval
  have cellA := distLeMul_83 hM hN φ hφ L L' hValuePos_4 hν hπ (by exact_mod_cast hr₁)
    (fun i => inlBound_4 pos (hz i) hr') (fun i => inlBound_4 pos (hz' i) hr') hζ hζ' s
  have h₁ := (distEq_71 φ hφ _ _).trans_le ((L.distBound_40 s ξ ζ).trans d)
  have h₂ := (L'.distBound_40 s finIdx ζ').trans d'
  have h₃ := dist_triangle4_right (FMS.mapF φ hφ (L.evalEq_14 s ξ)) (L'.evalEq_14 s finIdx) (FMS.mapF φ hφ (L.evalEq_14 s ζ)) (L'.evalEq_14 s ζ')
  have h₄ : (ϑ : ℝ) ≤ √r * ϑ := le_mul_of_one_le_left pos.le (Real.one_le_sqrt.2 hr₁)
  linarith

end APF.ResGeo
end
end

/- P.M40626 -/
section
open scoped BigOperators
noncomputable section
namespace APF.ResGeo.MatIsSymmCases
open Finset ExpectConst

variable {ι K : Type} [Fintype ι] {ν : ι → K} {π : ℝ}

theorem cardAux_37 [Nonempty ι] (h : Function.Injective ν) : UnivFilterH ν (1 / Fintype.card ι) := fun c => by
  classical
  have pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  rw [one_div, inv_mul_cancel₀ pos.ne', Nat.cast_le_one]
  exact card_le_one.2 fun i hi j hj => h ((mem_filter.1 hi).2.trans (mem_filter.1 hj).2.symm)

open Classical in
def injectiveAux_38 [Zero K] (ν : ι → K) {k : ℕ} (σ : Fin k → ι) : ℝ :=
  if Function.Injective (ν ∘ σ) ∧ ∀ v, ν (σ v) ≠ 0 then 0 else 1

omit [Fintype ι] in
theorem injectiveNonneg [Zero K] {k : ℕ} (σ : Fin k → ι) : 0 ≤ injectiveAux_38 ν σ := by
  unfold injectiveAux_38
  split_ifs <;> norm_num

omit [Fintype ι] in
theorem injectiveNeZero_2 [Zero K] {k : ℕ} {σ : Fin k → ι} (h : injectiveAux_38 ν σ < 1) :
    Function.Injective (ν ∘ σ) ∧ ∀ v, ν (σ v) ≠ 0 := by
  by_contra hn
  simp only [injectiveAux_38, hn, ite_false, lt_self_iff_false] at h

/-- 以 (k ^ 2 / 2 + k) * π 为上界。 -/
theorem injectiveLePow_2 [Nonempty ι] [Zero K] (hν : UnivFilterH ν π) (k : ℕ) :
    (𝔼 σ : Fin k → ι, injectiveAux_38 ν σ) ≤ (k ^ 2 / 2 + k) * π := by
  classical
  have point : ∀ σ : Fin k → ι, injectiveAux_38 ν σ ≤ (if Function.Injective (ν ∘ σ) then (0 : ℝ) else 1) +
      ∑ v, if ν (σ v) = 0 then (1 : ℝ) else 0 := fun σ => by
    have h₀ : (0 : ℝ) ≤ ∑ v, if ν (σ v) = 0 then (1 : ℝ) else 0 := sum_nonneg fun _ _ => by positivity
    by_cases h : Function.Injective (ν ∘ σ)
    swap
    · simp only [injectiveAux_38, h, false_and, ite_false]
      linarith
    by_cases h' : ∀ v, ν (σ v) ≠ 0
    · simp [injectiveAux_38, h, h']
    obtain ⟨v, hvAux⟩ : ∃ v, ν (σ v) = 0 := by simpa using h'
    have := single_le_sum (f := fun v => if ν (σ v) = 0 then (1 : ℝ) else 0) (fun _ _ => by positivity) (mem_univ v)
    simpa only [injectiveAux_38, h, h', hvAux, and_false, ite_true, ite_false, zero_add] using this
  refine (expect_le_expect fun σ _ => point σ).trans ?_
  rw [expect_add_distrib, expect_sum_comm, add_mul]
  refine add_le_add (injectiveLePow hν k) ?_
  have := sum_le_card_nsmul univ _ π fun (v : Fin k) _ =>
    (updateEqEq (fun i => if ν i = 0 then (1 : ℝ) else 0) v).trans_le (posCardLe_2 hν 0)
  simpa only [card_fin, nsmul_eq_mul] using this

end APF.ResGeo.MatIsSymmCases
end
end
