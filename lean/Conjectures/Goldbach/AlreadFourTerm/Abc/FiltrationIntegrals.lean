import Conjectures.Goldbach.AlreadFourTerm.Abc.WittExponentials
import Conjectures.Goldbach.AlreadFourTerm.Abc.IntegerDistributions
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M10585 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
open RMA
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {k : ℕ}
structure RangeHeightNormTrivData (d : ArakDeg A) (E : AGG.SuppDeg A (k + 1)) (ρ : ℕ) (D₀ n₀ : ℝ) : Prop where
  exIsFac : ∀ v, E.exIsFac v = !![1, ((v : ℕ) : ℤ); 0, 1]
  range : ∀ v, E.R v = ρ
  height : ∀ v, d.D (E.z v) = D₀
  norm : ∀ v, radius (E.z v).negShift = n₀
variable {E : AGG.SuppDeg A (k + 1)} {ρ : ℕ} {D₀ n₀ : ℝ}
namespace RangeHeightNormTrivData
theorem range8 (h : RangeHeightNormTrivData d E ρ D₀ n₀) (v : Fin (k + 1)) (p : ℤ × ℤ) : E.u v p = p.1 + (v : ℕ) * p.2 := by
  simp [AGG.SuppDeg.u, h.exIsFac]
theorem exMvPEval (h : RangeHeightNormTrivData d E ρ D₀ n₀) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2) : E.saMvP (atTopElim p) := by
  have h₁' : (0 : ℚ) < p.1 := by exact_mod_cast h₁
  have h₂' : (0 : ℚ) < p.2 := by exact_mod_cast h₂
  refine ⟨fun e => h₁'.ne' (congrArg Prod.fst e), fun v => ?_⟩
  have : E.degNeEval v (atTopElim p) = p.1 + (v : ℕ) * p.2 := by simp [BinFm.Data.degNeEval, E.cast, h.exIsFac, matZ, atTopElim]
  rw [this]
  positivity
theorem logLeFinrank_4 (h : RangeHeightNormTrivData d E ρ D₀ n₀) (hF : d.IsCoprimeSupp C) {p : ℤ × ℤ} (h₁ : 0 < p.1) (h₂ : 0 < p.2)
    (isRelBind : IsCoprime p.1 p.2) : ∑ v, A.mvP4 (E.u v p) (E.rHBd (atTopElim p)) (E.z v) ≤
      A.mvP4 p.1 (E.rHBd (atTopElim p)) (E.z 0) +
        k * (ht p * n₀ * radius (E.rHBd (atTopElim p)).negShift + log7 C (k + 1) ρ E.H) := by
  have bound := (hF E ρ p (.triv A) h.range isRelBind (h.exMvPEval h₁ h₂) (by simp [AGG.CharZeroInj.triv])).2.1
  have tail := Finset.sum_le_card_nsmul Finset.univ _ _ fun (v : Fin k) _ => h.norm v.succ ▸ bound v.succ
  rw [Fin.sum_univ_succ, h.range8 0]
  simpa [mul_add] using tail
theorem trivEqAdd (h : RangeHeightNormTrivData d E ρ D₀ n₀) : ∑ v, d.suppLog (.triv A) (E.z v) = (k + 1) * D₀ := by
  simp [d.trivE, h.height]
end RangeHeightNormTrivData
theorem logEq_129 {u : ℕ} (hu : 1 ≤ u) : ht (u, 1) = Real.log u := by simp [ht, hu]
theorem logEq_135 {u : ℕ} (hu : 1 ≤ u) : ht (1, u) = Real.log u := by simp [ht, hu]
theorem maxEqZero_2 {u : ℕ} (hu : 1 ≤ u) {m : ℤ} (hm : (u : ℤ) ≤ m) :
    max (Real.log u - Real.log |(m : ℝ)|) 0 = 0 := by
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hm' : (u : ℝ) ≤ m := by exact_mod_cast hm
  exact max_eq_right (sub_nonpos.2 (Real.log_le_log hu' (hm'.trans (le_abs_self _))))
theorem RangeHeightNormTrivData.fin (h : RangeHeightNormTrivData d E ρ D₀ n₀) (hF : d.IsCoprimeSupp C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * radius (E.rHBd (atTopElim (u, 1))).negShift ^ 2 - k * (Real.log u * n₀ * radius (E.rHBd (atTopElim (u, 1))).negShift) +
      d.D (E.rHBd (atTopElim (u, 1))) - (k + 1) * D₀ - (k + 1) * log7 C (k + 1) ρ E.H ≤
    A.mvP4 u (E.rHBd (atTopElim (u, 1))) (E.z 0) := by
  have h₁ : (0 : ℤ) < u := by omega
  have main := (hF E ρ (u, 1) (.triv A) h.range isCoprime_one_right (h.exMvPEval h₁ one_pos)
    (by simp [AGG.CharZeroInj.triv])).1
  have expIdentityMemSubalgebra := h.logLeFinrank_4 hF (p := (u, 1)) h₁ one_pos isCoprime_one_right
  have hMax3 : ∑ v, max (ht (u, 1) - Real.log |(E.u v (u, 1) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v _ => by
      rw [logEq_129 (by omega)]
      exact maxEqZero_2 (by omega) (by rw [h.range8]; simp)
  rw [hMax3, h.trivEqAdd, d.trivE] at main
  rw [logEq_129 (by omega)] at main expIdentityMemSubalgebra
  linarith
theorem RangeHeightNormTrivData.degLeN (h : RangeHeightNormTrivData d E ρ D₀ n₀) (hF : d.IsCoprimeSupp C) {u : ℕ} (hu : 2 ≤ u) :
    Real.log u * radius (E.rHBd (atTopElim (1, u))).negShift ^ 2 - k * (Real.log u * n₀ * radius (E.rHBd (atTopElim (1, u))).negShift) +
      d.D (E.rHBd (atTopElim (1, u))) - (k + 1) * D₀ - (k + 1) * log7 C (k + 1) ρ E.H ≤
    d.logBd16 (E.rHBd (atTopElim (1, u))) (E.z 0) ((k + 1) * ρ) ρ u := by
  have h₂ : (0 : ℤ) < u := by omega
  have main := (hF E ρ (1, u) (.triv A) h.range isCoprime_one_left (h.exMvPEval one_pos h₂)
    (by simp [AGG.CharZeroInj.triv])).2.2 0 (by rw [h.exIsFac, Matrix.one_fin_two]; simp) (by simp; omega)
  have expIdentityMemSubalgebra := h.logLeFinrank_4 hF (p := (1, u)) one_pos h₂ isCoprime_one_left
  have zero : A.mvP4 1 (E.rHBd (atTopElim (1, u))) (E.z 0) = 0 := by
    simpa using AGG.mvPLog one_ne_zero (E.rHBd (atTopElim (1, u))) (E.z 0)
  have hMax3 : ∑ v with v ≠ 0, max (ht (1, u) - Real.log |(E.u v (1, u) : ℝ)|) 0 = 0 :=
    Finset.sum_eq_zero fun v hvAux => by
      have hv' : (1 : ℤ) ≤ (v : ℕ) := by
        have : (v : ℕ) ≠ 0 := fun e => (Finset.mem_filter.1 hvAux).2 (Fin.ext e)
        omega
      rw [logEq_135 (by omega)]
      exact maxEqZero_2 (by omega) (by rw [h.range8]; nlinarith)
  rw [hMax3, h.trivEqAdd, d.trivE] at main
  rw [logEq_135 (by omega)] at main expIdentityMemSubalgebra
  simp only [Int.cast_natCast, Int.cast_one, div_one, zero] at main expIdentityMemSubalgebra
  linarith
end APF.Ultralimits.IsCoprimeOneLeftIsCoprimeOneRightTheory
end
end
/- P.M47483 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {K : Type} [Field K] [Infinite K]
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
/- P.M21864 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {B : Type} [Fintype B] [DecidableEq B] {p : ℕ} [Fact p.Prime]
private theorem cardEqNcard (j s : B → ℕ) :
    Fintype.card (sm39 p j s) = {I : WCP.ProjH (elimInrDep j) | ∀ β, WCP.domDeg p I β ≤ s β}.ncard :=
  Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq {I : WCP.ProjH (elimInrDep j) | ∀ β, WCP.domDeg p I β ≤ s β})
private theorem cardPos_11 (j s : B → ℕ) : 0 < Fintype.card (sm39 p j s) :=
  Fintype.card_pos_iff.2 ⟨⟨0, fun β => by simp [WCP.domDeg]⟩⟩
theorem existsOutPrime_2 (j : B → ℕ) (c : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ s : ℕ, ∀ (M : FMS.{0} (midCl p)) (w : SubRead M j c), Nonempty (LiftSubLiftInfCellData w s η) := by
  obtain ⟨s, castNonnegDivNonneg⟩ := ncardBd4 p (Fact.out : p.Prime).pos j (fun β => c * p ^ j β) hη
  rw [← cardEqNcard j s, ← cardEqNcard j fun β => s β + c * p ^ j β] at castNonnegDivNonneg
  refine ⟨Finset.univ.sup fun β => s β + c * p ^ j β, fun M w => ?_⟩
  have bound : ∀ β, s β + c * p ^ j β ≤ Finset.univ.sup fun β => s β + c * p ^ j β := fun β =>
    Finset.le_sup (f := fun β => s β + c * p ^ j β) (Finset.mem_univ β)
  have pos : (0 : ℝ) < Fintype.card (sm39 p j s) := Nat.cast_pos.2 (cardPos_11 j s)
  obtain ⟨C⟩ := algNumsEqConj w s
  obtain ⟨Z⟩ : Nonempty (ProbabilityRepMem.FldZeroZero C.𝕄 (Fintype.card (sm39 p j s) : ℝ)⁻¹) :=
    ProbabilityRepMem.tendstoNeRep C.𝕄 (Fintype.card (sm39 p j s) : ℝ≥0)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.2 (cardPos_11 j s).ne'))
  obtain ⟨a, ha⟩ := ProbabilityRepMem.exRepSm C Z
  refine ⟨{ N := Z.N, a := a, lift := Z.lift, lift_inf := Z.infEqRk, lift_top := Z.liftEqCastSucc
            hLiftBound S := ?_, logLePow S := ?_, liftBd := ha.liftBd bound, liftLePow := ha.liftLePow bound, move := ha.move }⟩
  ·
    let incl : sm39 p j s → sm39 p j fun β => s β + c * p ^ j β := fun I => ⟨I.1, fun β => (I.2 β).trans le_self_add⟩
    have inj : Function.Injective incl := fun _ _ e => Subtype.ext (Subtype.mk.inj e)
    have low := Z.depLeLift (inv_pos.2 pos).le inj
      (fun x hx => C.base x fun I hI => hx I fun ⟨I', e⟩ => hI (e ▸ I'.2)) S
    rwa [inv_mul_cancel_left₀ pos.ne'] at low
  ·
    have nonneg : 0 ≤ rank S := ENNReal.toReal_nonneg
    refine (Z.liftLeDep (inv_pos.2 pos).le S).trans ?_
    rw [← mul_assoc, inv_mul_eq_div]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).2 castNonnegDivNonneg) nonneg
end APF.PPM.WittGeo
end
end
/- P.M29448 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
variable {dep}
def toLexA (p : ℕ) (dep : ι → ℕ) (N : ℝ) : Type := {a : WCP.ProjH dep // WCP.finsuppWt p 1 a < N}
theorem depAux_94 (p : ℕ) [Fact p.Prime] (N : ℝ) : Finite (toLexA p dep N) :=
  (show Set.Finite {a : WCP.ProjH dep | WCP.finsuppWt p 1 a < N} from (WCP.finsuppBd2 (w := fun β : WCP.inrE dep => (1 : ι → ℝ) β.1.1 / (p : ℝ) ^ β.1.2)
    (fun _ => div_pos one_pos (pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _)) N).subset
    fun {a} (ha : WCP.finsuppWt p 1 a < N) => ha.le).to_subtype
instance (p : ℕ) [Fact p.Prime] (N : ℝ) : Fintype (toLexA p dep N) := @Fintype.ofFinite _ (depAux_94 p N)
structure WittDualLift (p : ℕ) [Fact p.Prime] {A : Type} [Ring A] [Algebra (midCl p) A] (T : WCP.ProjH (WCP.elimInrDep dep) →₀ A) (D : ℕ)
    (N : ℝ) where
  π : ∀ N : ℝ, WCP.psIdl (midCl p) dep →ₗ[midCl p] WCP.DualCarrier p dep (midCl p) N
  e : (ι → ℤ) → WCP.psIdl (midCl p) dep
  ϱ : WCP.psIdl (midCl p) dep →ₐ[midCl p] A
  μ : WCP.psIdl (midCl p) dep →ₐ[midCl p] A
  dist : WCP.DepSurjDep p dep (midCl p) π e
  lift : WCP.Lift p (midCl p) D T e ϱ fun β => μ (MvPolynomial.X β)
  bas : Module.Basis (toLexA p dep N) (midCl p) (WCP.DualCarrier p dep (midCl p) N)
  xEqY_25 : ∀ a, bas a = π N (MvPolynomial.monomial a.1 1)
structure SrCan (dep : ι → ℕ) where
  p : ℕ
  [hp : Fact p.Prime]
  Ω : FMS.{0} (midCl p)
  κ : ℝ
  X : MatZeroLocus p Ω (fIff dep) κ
  P : BindD
  ok : P.SrLam (fIff dep) κ
  ddA : ℕ
  m : distLeAdd X P ddA
  cut : P.R + P.Δ + 3 ≤ p
  h : WittDualLift p (dep := dep) m.a.T ddA P.N
private abbrev fieldProjectionType29448 {T : Sort*} (_ : T) := T
instance fieldProjection29448Aux1Part0 : fieldProjectionType29448 @SrCan.hp := @SrCan.hp
namespace SrCan
variable (S : SrCan dep)
def elimInrDep_6 : ℝ := ∏ β : WCP.inrE dep, (S.p : ℝ) ^ β.1.2
def submodAux_35 : ℕ := ⌈S.P.N⌉₊
def intBd (t : WCP.inrE dep → ℕ) : Set (WCP.inrE dep → ℕ) := {d | ∀ β, d β / S.p ^ S.ddA = t β}
def oneLeVal (t : WCP.inrE dep → ℕ) : S.m.N.Sub Unit := S.m.a.G.midFldGt (S.intBd t)
def MatAlg (s : WCP.inrE dep → ℕ) (f : S.m.N.toSMS.saEnd) : Prop :=
  ∀ d, f * S.m.a.G.π d = S.m.a.G.π (d + S.p ^ S.ddA • s) * f
def mulEq (β : WCP.inrE dep) : S.m.N.toSMS.saEnd := S.h.μ (MvPolynomial.X β) ^ S.p ^ β.1.2
def cardEqLinMap : S.m.N.Sub Unit := Sub.sub18 (S.h.μ (∏ β, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.submodAux_35))) ⊥
structure GeneralPositionA (t : WCP.inrE dep → ℕ) (C : ℝ) : Prop where
  low : ∀ β, 2 * S.P.Δ ≤ t β / (S.p : ℝ) ^ β.1.2
  high : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ
  mass : |S.elimInrDep_6 * rank (S.oneLeVal t) - S.P.r| ≤ C * S.P.ε * S.P.r
  ker : S.elimInrDep_6 * rank (S.oneLeVal t ⊓ S.cardEqLinMap) ≤ C * S.P.ε * S.P.r
def matDep2 : Matrix Unit (toLexA S.p dep S.P.N) S.m.N.toSMS.saEnd := fun _ a => S.h.ϱ (MvPolynomial.monomial a.1 1)
def existsAlgIndepOnInjective (t : WCP.inrE dep → ℕ) (Z : S.Ω.Sub Unit) : S.m.N.Sub (toLexA S.p dep S.P.N) :=
  (S.oneLeVal t).pow _ ⊓ Sub.sub53 S.matDep2 (S.m.lift Z)
def subDep (t : WCP.inrE dep → ℕ) (b : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) : S.m.N.Sub (toLexA S.p dep S.P.N) :=
  single2 (b.map S.h.bas.equivFun.toLinearMap) (S.oneLeVal t)
def subAux_73 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.Ω.Sub Unit :=
  S.X.M S.P ⊓ S.X.Y (fun β => z β.1.1) (eval3 (evalEqZero3 dep T)) 0 ((evalEqZero3 dep T).card * S.P.A - θ) ⊔ S.X.psIdl S.P
def submodDep_11 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N) :=
  WCP.natEqPoly S.p dep (midCl S.p) S.P.N (WCP.smDep4 dep (midCl S.p) (WCP.wittVec2 S.p (midCl S.p) z) (WCP.valLtOne2 T) θ)
def subAux_74 (ω : ι → ℝ≥0) (γ : ℝ) : S.Ω.Sub Unit := S.X.M S.P ⊓ S.X.Y 0 0 (fun β => ω β.1.1) γ ⊔ S.X.psIdl S.P
def submodDep_12 (ω : ι → ℝ≥0) (γ : ℝ) : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N) :=
  WCP.natEqPoly S.p dep (midCl S.p) S.P.N (WCP.smDep6 S.p dep (midCl S.p) (fun l => ω l) γ)
end SrCan
def DepCond_6 (dep : ι → ℕ) (Q : SrCan dep → ℝ → Prop) : Prop :=
  ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ S : SrCan dep, S.P.ε ≤ ε₀ → Q S C
end APF.PPM.WittGeo
end
end
/- P.M42264 -/
section
noncomputable section
namespace APF.PPM.WittGeo.RestrictRight
open MvPolynomial
theorem existsMvPoly_2 {K A σ : Type} [CommRing K] [Ring A] [Algebra K A] (ν : σ → A) (h : ∀ a b, Commute (ν a) (ν b)) :
    ∃ μ : MvPolynomial σ K →ₐ[K] A, ∀ a, μ (X a) = ν a := by
  have hcomm : IsMulCommutative (Algebra.adjoin K (Set.range ν)) := by
    refine Algebra.isMulCommutative_adjoin K ?_
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ _
    exact h a b
  let A' : Type := Algebra.adjoin K (Set.range ν)
  let _ : CommRing A' := { (inferInstance : Ring A') with mul_comm := hcomm.is_comm.comm }
  let f : A' →ₐ[K] A := (Algebra.adjoin K (Set.range ν)).val
  refine ⟨f.comp (aeval fun a => (⟨ν a, Algebra.subset_adjoin ⟨a, rfl⟩⟩ : A')), fun a => ?_⟩
  rw [AlgHom.comp_apply, aeval_X]
  rfl
theorem smEqMap {K V σ : Type} [Field K] [AddCommGroup V] [Module K V] (π : MvPolynomial σ K →ₗ[K] V)
    (s : Set (σ →₀ ℕ)) (surj : Function.Surjective π) (ker : LinearMap.ker π = restrictSupport K sᶜ) :
    ∃ b : Module.Basis s K V, ∀ a, b a = π (monomial a.1 1) := by
  have span : Submodule.span K (Set.range fun a : s => (monomial a.1 1 : MvPolynomial σ K)) = restrictSupport K s := by
    rw [restrictSupport_eq_span, Set.image_eq_range]
  have li : LinearIndependent K fun a : s => (monomial a.1 1 : MvPolynomial σ K) :=
    (basisMonomials σ K).linearIndependent.comp (fun a : s => a.1) Subtype.val_injective
  have finSuccEquivGtScalarColumnImage : Disjoint (restrictSupport K s) (restrictSupport K sᶜ) := by
    refine Submodule.disjoint_def.2 fun x hx hx' => support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
    exact hx' ha (hx ha)
  have cod : restrictSupport K s ⊔ restrictSupport K sᶜ = ⊤ := by
    rw [restrictSupport_eq_span, restrictSupport_eq_span, ← Submodule.span_union, ← Set.image_union,
      ← restrictSupport_eq_span, Set.union_compl_self, restrictSupport_univ]
  refine ⟨Module.Basis.mk (li.map (f := π) (by rwa [span, ker])) ?_, fun a => Module.Basis.mk_apply _ _ a⟩
  rw [Set.range_comp, ← Submodule.map_span, span, ← LinearMap.range_eq_top.2 surj, ← Submodule.map_top, ← cod,
    Submodule.map_sup, ← ker]
  exact sup_le le_rfl (fun _ ⟨x, hx, e⟩ => by rw [← e, LinearMap.mem_ker.1 hx]; exact Submodule.zero_mem _)
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
variable {K : Type} [Field K] [Infinite K] {E : Type} [Ring E] [Algebra K E] {t : WCP.ProjH dep →₀ E}
omit [DecidableEq ι] [Infinite K] in
theorem monomialEqUniv (μ : WCP.psIdl K dep →ₐ[K] E) (a : WCP.ProjH dep) :
    μ (monomial a 1) = (Finset.univ.toList.map fun β => μ (X β) ^ a β).prod := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ fun _ => pow_zero _, ← Finset.prod_map_toList,
    map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun β _ => map_pow μ _ _)
end APF.PPM.WittGeo.RestrictRight
end
end
/- P.M83421 -/
section
noncomputable section
namespace APF.PPM.WittGeo.RestrictRight
open FMS SMS
variable {K : Type} [Field K] {M : FMS.{0} K} {ι : Type} (G : SASupp M ι)
section shift
variable {f : M.toSMS.saEnd} {φ : ι → ι} (h : ∀ i, f * G.π i = G.π (φ i) * f) {s s' : Set ι}
include h
end shift
def sm89 (e' e : M.toSMS.saEnd) : Submodule K M.toSMS.saEnd :=
  { carrier := {f | e' * f * e = 0}
  , add_mem' {f g} (hf : _ = _) (hg : _ = _) := show _ = _ by rw [mul_add, add_mul, hf, hg, add_zero]
    zero_mem' := show _ = _ by rw [mul_zero, zero_mul]
    smul_mem' c f (hf : _ = _) := show _ = _ by rw [mul_smul_comm, smul_mul_assoc, hf, smul_zero] }
theorem submodIffMul_2 {e' e f : M.toSMS.saEnd} : f ∈ sm89 e' e ↔ e' * f * e = 0 := .rfl
end APF.PPM.WittGeo.RestrictRight
end
end
/- P.M15542 -/
section
noncomputable section
namespace APF.FlatR.TagTranspose
variable {C R A B : Type}
theorem tagEq_3 (e : mvMat A) (c : ℝ) : (e.up c).matGroup = e.matGroup.up c := rfl
end APF.FlatR.TagTranspose
end
end
/- P.M84161 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
variable {Γ Δ : Type}
namespace Box
variable {q q' : ℕ} (B : Box q q')
end Box
theorem locEqCoord (q l : ℕ) (I : Finset MAI) :
    ∃ (g : MixRen) (l' : ℕ), coordIdx q l' ∉ I ∧ moveVar g (coordVar q l) = coordVar q l' := by
  obtain ⟨g, I', hd, τ, hg, -, hI, -⟩ := exDisjoint {coordIdx q l} I
  refine ⟨g, τ (q - 2) l, fun h => Finset.disjoint_left.1 hd ?_ (Finset.mem_union_right _ h), ?_⟩
  · exact hI ▸ Finset.mem_image_of_mem (equivPerm4 τ) (Finset.mem_singleton_self (coordIdx q l))
  · rw [moveVar, hg]
    rfl
theorem fEqCoeff {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : MSS → ZMod q} {Z : MSS → Δ} (hX : LocU X)
    (hi : Indep X Z) : ∃ (E : MSS → ZMod m) (Q : MSS → Fin (q / m)), LocU (pairV E Q) ∧ Indep (pairV E Q) Z ∧
      eventProb (fun ω => lieLeNorm X ω ≠ lieLeNorm E ω + m * (Q ω : ℕ)) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, hEi, hτ⟩ := AbsLeEqCard.expBd5 (m := m) rfl hX hi
  exact ⟨E, fun ω => (AbsLeEqCard.zMod_35 _).symm (K ω),
    hE.comp (uniqueSymmApply ((Equiv.refl _).prodCongr (AbsLeEqCard.zMod_35 _).symm)),
    AbsLeEqCard.indep3 hEi fun _ _ e => congrArg (Prod.map id (AbsLeEqCard.zMod_35 _).symm) e, hτ⟩
private theorem oneBound_58 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, s.J ^ 20 ≤ s.algMap n C₀ ∧
    ∀ p : sm12 C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.algMap n C₀ := by
  filter_upwards [mulLePow2 n h, cBd 1] with s hs hJA
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by linarith [one_le_pow₀ (n := C₀) hJA]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2, fun p => le_trans ?_ hs.2.2⟩
  push_cast
  gcongr
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem aLePow2 {J a q : ℝ} (hJA : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q) (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have h10Aux : (64 : ℝ) ≤ J ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hJA 10)
  refine ⟨(le_mul_of_one_le_right ha (one_le_pow₀ (by linarith))).trans h, ?_⟩
  rw [inv_pow, ← mul_div_assoc, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
  calc 64 * a * J ^ 5 ≤ J ^ 10 * a * J ^ 5 := by gcongr
    _ = a * J ^ 15 := by ring
    _ ≤ q := h
private theorem zModLeFinrankBound (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (q : ℕ) [NeZero q] (X : MSS → ZMod q)
    (c : ℤ), s.algMap n C₀ ≤ q → LocU X → ∀ p : sm12 C₀ s.J, ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), LocU E ∧
      eventProb (fun ω => E ω ≠ sm2 _ (fun ω => lieLeNorm X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [oneBound_58 n h, cBd 2] with s hs hJA q _ X c hq hX p
  have hq' : (s.algMap n C₀ : ℝ) ≤ q := by exact_mod_cast hq
  have dep131 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := aLePow2 hJA (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, hEImpl⟩ := AbsLeEqCard.sgEqApp (Nat.cast_le.1 hm) hX (AbsLeEqCard.indepGt hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (uniqueSymmApply (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (AbsLeEqCard.smInlLe hEImpl fun ω e => by simp [sm2, lieLeNorm, e]).trans ?_⟩
  linarith [(by positivity : 0 ≤ (((p.1 : ℕ) ^ n : ℕ) : ℝ) / q)]
theorem arSubIff (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (q : ℕ) [NeZero q] (X : MSS → ZMod q),
    s.algMap n C₀ ≤ q → LocU X → MatPosBits s n C₀ (lieLeNorm X) := by
  filter_upwards [zModLeFinrankBound n h, cBd 0] with s hs hJA q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
theorem MatPosBits.hat : ∀ᶠ s : Sc in subIff2, ∀ {n C₀ : ℕ} {V : MSS → ℤ}, MatPosBits s n C₀ V → ∀ p : sm12 C₀ s.J,
    ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimes s E V := by
  filter_upwards [cBd 2] with s hJA n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2 * s.J⁻¹ ^ 5 ≤ s.J * s.J⁻¹ ^ 5 := by gcongr
    _ = s.J⁻¹ ^ 4 := by field_simp
theorem nLeLam (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.tiA c := by
  filter_upwards [lamBd 3 (4 * c), cBd 1, cLeLam 1] with s hc hJA hl τ N h0 hτ hN
  have hJ0Aux : 0 < s.J := by linarith
  have hi : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJA
  have h32 : s.J⁻¹ ^ 3 ≤ s.J⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hi (by norm_num)
  have hH : Real.binEntropy τ ≤ 2 * s.J⁻¹ :=
    (AbsLeEqCard.binLeMul h0 (hτ.trans (pow_le_one₀ (by positivity) hi))).trans
      (by gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, hτ.trans h32⟩)
  have hAlgMapMemE : τ * N ≤ s.J⁻¹ :=
    calc τ * N ≤ τ * s.J := by gcongr
      _ ≤ s.J⁻¹ ^ 2 * s.J := by gcongr; exact hτ.trans h32
      _ = s.J⁻¹ := by field_simp
  have hsq : √(Real.binEntropy τ + τ * N) ≤ s.lam⁻¹ ^ (2 * c) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (show _ ≤ 3 * s.J⁻¹ by linarith) ?_⟩
    rw [← pow_mul, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ hJ0Aux (by positivity), one_mul,
      show 2 * c * 2 = 4 * c by ring]
    exact hc
  calc s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.lam ^ c * s.lam⁻¹ ^ (2 * c) := by gcongr
    _ = s.tiA c := by rw [Sc.tiA, two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity)]; simp
open Classical in
private theorem locIff_2P1483 {J z : ℝ} {L : MSS → ℤ} : MesUnif J z L ↔ Loc L ∧ ∀ A : Set ℤ, |eventProb (fun ω => L ω ∈ A) -
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤ J⁻¹ ^ 5 := by
  have box : ∀ A : Set ℤ, (𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0) =
      (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1) := fun A => by
    have c : (Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊).card = 2 * ⌊Real.exp z⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, c, ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    push_cast
    rfl
  have count : ∀ {I : Finset MAI}, DependsOn L (I : Set MAI) → ∀ A : Set ℤ,
      eventProb (fun ω => L ω ∈ A) = sz3 I fun ω => L ω ∈ A := fun hI A => smUnivEq fun _ _ e => by rw [hI e]
  simp only [box]
  exact ⟨fun ⟨I, hI, h⟩ => ⟨⟨I, dependsIffInr.2 hI⟩, fun A => count (dependsIffInr.2 hI) A ▸ h A⟩,
    fun ⟨⟨I, hI⟩, h⟩ => ⟨I, dependsIffInr.1 hI, fun A => count hI A ▸ h A⟩⟩
private theorem sizeBound_4P2377 {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using hz)
  omega
open Classical in
private theorem iccIdentityP1483 {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : eventProb (fun ω => sm60 z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := AbsLeEqCard.coord2 (sizeBound_4P2377 hz) l
  refine (AbsLeEqCard.indepGtCongrGt hX fun x => (x.val : ℤ) + -⌊Real.exp z⌋₊ ∈ A).trans
    ((AbsLeEqCard.zEqIco _ _ fun a => if a ∈ A then (1 : ℝ) else 0).trans (Finset.expect_congr ?_ fun _ _ => rfl))
  ext a
  rw [Finset.mem_Ico, Finset.mem_Icc]
  omega
private theorem loc9 (z : ℝ) (l : ℕ) : Loc (sm60 z l) :=
  Loc.comp ⟨_, dependsCoord _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem MesUnif.mulEqCard (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (z : ℝ) (L : MSS → ℤ),
    s.logSubIff n C₀ ≤ z → MesUnif s.J z L → MatPosBits s n C₀ L := by
  filter_upwards [zModLeFinrankBound n h, mulLePow2 n h, evalEqDep 1] with s hs hD ht z L hz hL
  have hz0Aux : 0 ≤ z := by linarith [hD.1]
  refine ⟨hL.detLog, fun p => ?_⟩
  have hq : s.algMap n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have : s.algMap n C₀ ≤ ⌊Real.exp z⌋₊ :=
      Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  obtain ⟨E, hE, hτ⟩ := hs _ _ ⌊Real.exp z⌋₊ hq (AbsLeEqCard.coord2 (sizeBound_4P2377 hz0Aux) 0) p
  obtain ⟨I, hI, hI'⟩ := AbsLeEqCard.polyNeNum (loc9 z 0) hL.detLog
  obtain ⟨g, -, hg⟩ := renamingBd hI hI' (ε := s.J⁻¹ ^ 5) fun A => by
    rw [iccIdentityP1483 hz0Aux]
    exact (abs_sub_le_iff.1 ((locIff_2P1483.1 hL).2 A)).2
  replace hτ := (locE2 g (AbsLeEqCard.locGt hE.1 (loc9 z 0) fun e v => e ≠ (v : ZMod _))).trans_le hτ
  refine ⟨moveVar g E, hE.locA g, le_trans (AbsLeEqCard.addBd5 fun ω h₁ h₂ => ?_) ((add_le_add hτ hg).trans_eq (by ring))⟩
  rw [sm2, ← not_not.1 h₂]
  exact h₁
theorem addNeLog (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (z : ℝ) (l l' : ℕ), 30 * s.logSubIff n C₀ ≤ z →
    exp36 (z / 2 + s.logSubIff n C₀) l ≠ exp36 (z - Real.log (expSubIff z)) l' →
    let X := sm60 (z / 2 + s.logSubIff n C₀) l
    let Y := sm60 (z - Real.log (expSubIff z)) l'
    let L := fun ω => X ω + expSubIff z * Y ω
    MesUnif s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : MixRen,
      eventProb (fun ω => moveVar g (pairV X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : sm12 C₀ s.J, ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), LocU E ∧ Indep E L ∧
      eventProb (fun ω => E ω ≠ sm2 _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [oneBound_58 n h, cBd 2, lamBd2] with s hs hJA hpos z l l' hz ne X Y L
  set D : ℝ := (s.algMap n C₀ : ℝ)
  have dep131 : ∀ a : ℝ, a ≤ s.J ^ 5 → a * s.J ^ 15 ≤ D := fun a ha =>
    le_trans (by rw [show 20 = 5 + 15 from rfl, pow_add]; gcongr) hs.1
  have isCM4 : s.J ≤ s.J ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hD : 2 ≤ D := (hJA.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hs.1
  have hD0 : 0 < D := by linarith
  have eD : Real.exp (s.logSubIff n C₀) = D := Real.exp_log hD0
  have hΔ : 0 ≤ s.logSubIff n C₀ := Real.log_nonneg (by linarith)
  have hx : D ^ 2 ≤ Real.exp (z / 2) := by
    rw [← eD, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hQ : 0 < expSubIff z := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
  have ez : Real.exp z = Real.exp (z / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨⟨hA, hB, hM₁, hM₂⟩, hk, e₁, e₂, e₃, e₄⟩ := AbsLeEqCard.addBd70 hD hx (A := ⌊Real.exp (z / 2 + s.logSubIff n C₀)⌋₊)
    (B := ⌊Real.exp (z - Real.log (expSubIff z))⌋₊) (Q := expSubIff z) (M := ⌊Real.exp z⌋₊) (by rw [Real.exp_add, eD]) rfl
    (by rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hQ), ez]) (by rw [ez]) rfl
  have : NeZero (expSubIff z) := ⟨hQ.ne'⟩
  have : NeZero ((2 * ⌊Real.exp (z / 2 + s.logSubIff n C₀)⌋₊ + 1) / expSubIff z) := ⟨fun e => by
    rw [e, Nat.cast_zero] at hk
    linarith⟩
  have hXY := indepIff.2 ⟨AbsLeEqCard.coord2 (l := l) (by omega), AbsLeEqCard.coord2 (l := l') (by omega),
    AbsLeEqCard.indepCoord ne⟩
  have small := (aLePow2 hJA zero_le_one (dep131 1 (by linarith)) hD0).2
  have e6 : 6 / D = 6 * (1 / D) := by ring
  have h0 : 0 ≤ 1 / D := by positivity
  refine ⟨locIff_2P1483.2 ⟨AbsLeEqCard.locGt (loc9 _ l) (loc9 _ l') fun a b => a + expSubIff z * b, fun A =>
    (AbsLeEqCard.iccLeAdd rfl hXY hM₁ hM₂ A).trans (by linarith)⟩, fun v hvAux => ?_, fun p => ?_⟩
  · obtain ⟨g, hg⟩ := AbsLeEqCard.locLeAdd hXY v
    refine ⟨g, hg.trans ?_⟩
    have hv' := (aLePow2 hJA (abs_nonneg (v : ℝ)) (dep131 _ (by linarith [hpos.2.2])) hD0).2
    calc _ ≤ |(v : ℝ)| * (2 / D) := by rw [mul_div_assoc]; gcongr
      _ = 2 * (|(v : ℝ)| / D) := by ring
      _ ≤ _ := by linarith [(by positivity : 0 ≤ |(v : ℝ)| / D)]
  ·
    have hm : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * 4 * s.J ^ 15 ≤ D := by
      refine le_trans ?_ (hs.2 p)
      rw [mul_assoc, show 20 = 5 + 15 from rfl, pow_add]
      gcongr
      exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hJA 5)
    obtain ⟨hm₁, hm₂⟩ := aLePow2 hJA (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (le_trans (by linarith) hk) (by linarith)
    obtain ⟨E, hE, hi, hτ⟩ := AbsLeEqCard.zLeAdd rfl (Nat.cast_le.1 hm₁) hXY
    have hJ0Aux : 0 ≤ s.J⁻¹ ^ 5 := by positivity
    exact ⟨E, hE, hi, hτ.trans (by linarith)⟩
end APF.ResGeo
end
end
/- P.M72875 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
variable {Γ Δ Θ : Type}
theorem neCommGt (Z Z' : MSS → Γ) : eventProb (fun ω => Z ω ≠ Z' ω) = eventProb fun ω => Z' ω ≠ Z ω := propextSmEq fun _ => ne_comm
end APF.ResGeo.ENNIsDns
end
end
/- P.M14974 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA CAT0 ENNIsDns
variable {Γ Δ Θ Λ : Type}
namespace ShareSmul
variable {K : Type} [Field K] {W : GsGeo K}
section Order
variable [Fintype Γ]
theorem distEq_64 {x y : (MSS → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : MSS → Γ} (hE : LocU E) (hEImpl : LocU E') :
    dist (x E') (y E') = dist (x E) (y E) := by
  obtain ⟨g, rfl⟩ := algNumsEqConj hE hEImpl
  rw [← hx g E hE, ← hy g E hE, dist_smul]
variable [AddCommGroup Γ]
theorem hEHi_2 {δ : ℝ} {x : (MSS → Γ) → W.M.F} (hx : Eqv x) {Z : MSS → Δ} {f : Δ → Γ} {y : W.M.F}
    (h : IndepDist δ x Z f y) (g : MixRen) : IndepDist δ x (moveVar g Z) f (g • y) := by
  intro E hE hi
  have hEImpl := hE.locA g⁻¹
  have hi' : Indep (moveVar g⁻¹ E) Z := zId8 g Z ▸ hi.locA g⁻¹
  have sum : g • x (fun ω => moveVar g⁻¹ E ω + f (Z ω)) = x fun ω => moveVar g (moveVar g⁻¹ E) ω + f (moveVar g Z ω) :=
    hx g _ (shift (f := f ∘ Z) hEImpl hi' fun _ _ e => congrArg f e).1
  have := h _ hEImpl hi'
  rwa [← dist_smul g, isoWithEq, isoWithEq, sum, hx g _ hEImpl, zId7] at this
variable [W.IsDense]
end Order
variable [W.IsDense]
end ShareSmul
end APF.ResGeo
end
end
/- P.M22128 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.MvPCases
open RMA
structure toAffPt2 (s : Sc) : Prop where
  t : 100 ≤ s.t
  lam : 100 * s.t ^ 2 ≤ s.lam
  J : s.lam ≤ s.J
theorem subIff6 : ∀ᶠ s : Sc in subIff2, toAffPt2 s := by
  filter_upwards [evalEqDep 100, evalE9 100 2, lamBd2] with s h₁ h₂ h₃ using ⟨h₁, h₂, h₃.2.2⟩
namespace toAffPt2
variable {s : Sc} (h : toAffPt2 s)
include h
theorem valPos5 : 0 < s.t := by linarith [h.t]
theorem mulLePow10 : 100 * s.t ≤ s.t ^ 2 := by nlinarith [h.t]
theorem facBd : 100 ≤ s.lam := by nlinarith [h.t, h.lam, h.mulLePow10]
theorem logBd2 : 1 ≤ s.lam := by linarith [h.facBd]
theorem lamStrictBd : 0 < s.lam := by linarith [h.facBd]
theorem valPos4 (a : ℕ) : 0 < s.erA a := pow_pos (inv_pos.2 h.valPos5) a
theorem valuePos_21 (c : ℕ) : 0 < s.tiA c := pow_pos (inv_pos.2 h.lamStrictBd) c
theorem powLeLeOneInvPosLe {a b : ℕ} (hab : a ≤ b) : s.erA b ≤ s.erA a :=
  pow_le_pow_of_le_one (inv_pos.2 h.valPos5).le (inv_le_one_of_one_le₀ (by linarith [h.t])) hab
theorem powLeLeOneInvPosLe2 {a b : ℕ} (hab : a ≤ b) : s.tiA b ≤ s.tiA a :=
  pow_le_pow_of_le_one (inv_pos.2 h.lamStrictBd).le (inv_le_one_of_one_le₀ h.logBd2) hab
theorem oneBd14 (c : ℕ) : s.tiA c ≤ 1 := h.powLeLeOneInvPosLe2 (Nat.zero_le c)
theorem lamEqOne : s.lam * s.tiA 1 = 1 := by rw [Sc.tiA, pow_one, mul_inv_cancel₀ h.lamStrictBd.ne']
theorem pow20 (r a : ℕ) : s.t ^ r * s.erA (a + r) = s.erA a := by
  rw [Sc.erA, Sc.erA, pow_add, mul_left_comm, ← mul_pow, mul_inv_cancel₀ h.valPos5.ne', one_pow, mul_one]
theorem addBd26 (a : ℕ) : 100 * s.erA (a + 1) ≤ s.erA a := by
  rw [← h.pow20 1 a, pow_one]
  exact mul_le_mul_of_nonneg_right h.t (h.valPos4 _).le
theorem mulBd8 {a b : ℕ} (hab : a < b) : 100 * s.erA b ≤ s.erA a :=
  le_trans (mul_le_mul_of_nonneg_left (h.powLeLeOneInvPosLe hab) (by norm_num)) (h.addBd26 a)
theorem mulLeOne2 {a : ℕ} (ha : 0 < a) : 100 * s.erA a ≤ 1 := h.mulBd8 ha
theorem derivle {a b : ℕ} (hab : a ≤ b) : s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h.logBd2 hab
theorem lamBd7 {a b : ℕ} (hab : a < b) : 100 * s.lam ^ a ≤ s.lam ^ b :=
  calc 100 * s.lam ^ a ≤ s.lam * s.lam ^ a := mul_le_mul_of_nonneg_right h.facBd (pow_pos h.lamStrictBd a).le
    _ = s.lam ^ (a + 1) := (pow_succ' _ _).symm
    _ ≤ s.lam ^ b := h.derivle hab
theorem oneLeLam (a : ℕ) : 1 ≤ s.lam ^ a := one_le_pow₀ h.logBd2
theorem lamBd8 {a b m : ℕ} (ha : a < m) (hb : b < m) : s.lam ^ a + s.lam ^ b ≤ s.lam ^ m := by
  linarith [h.lamBd7 ha, h.lamBd7 hb, h.oneLeLam m]
theorem lamBd10 : 100 * (s.lam * s.t ^ 2) ≤ s.lam ^ 2 := by nlinarith [h.lam, h.lamStrictBd]
theorem powBd52 : s.J ≤ s.J ^ 3 := le_self_pow₀ (h.logBd2.trans h.J) three_ne_zero
theorem powBoundAux_72 : s.J ≤ 2 * s.J ^ 2 := by nlinarith [h.J, h.logBd2]
end toAffPt2
theorem logBound_62 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) (m : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ k ≤ m,
    400 * Real.log (s.algMap n C₀ ^ k + 2 : ℕ) ≤ s.t ^ 2 := by
  filter_upwards [mulLePow2 n h, evalEqDep (400 * ((m + 1) * ((n + 4) * C₀ + 21))), evalEqDep 1] with s hD ht h1 k hk
  have hb : (3 : ℝ) ≤ s.algMap n C₀ := by
    have := Real.log_le_self (x := s.algMap n C₀) (Nat.cast_nonneg _)
    have := hD.1
    unfold Sc.logSubIff at this
    linarith
  have hpowA : (1 : ℝ) ≤ s.algMap n C₀ ^ k := one_le_pow₀ (by linarith)
  have hle : ((s.algMap n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.algMap n C₀ ^ (m + 1) :=
    calc ((s.algMap n C₀ ^ k + 2 : ℕ) : ℝ) ≤ s.algMap n C₀ * s.algMap n C₀ ^ k := by push_cast; nlinarith
      _ ≤ s.algMap n C₀ ^ (m + 1) := by rw [← pow_succ']; exact pow_le_pow_right₀       (by linarith) (by omega)
  calc 400 * Real.log (s.algMap n C₀ ^ k + 2 : ℕ) ≤ 400 * ((m + 1) * s.logSubIff n C₀) := by
        have := Real.log_le_log (by positivity) hle
        rw [Real.log_pow] at this
        push_cast at this ⊢
        unfold Sc.logSubIff
        linarith
    _ ≤ 400 * ((m + 1) * (((n + 4) * C₀ + 21) * s.t)) := by gcongr; exact hD.2.1
    _ = 400 * ((m + 1) * ((n + 4) * C₀ + 21)) * s.t := by ring
    _ ≤ s.t ^ 2 := by rw [sq]; gcongr
theorem oneBound_58 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in subIff2, 1 ≤ s.algMap n C₀ := by
  filter_upwards [mulLePow2 n h, evalEqDep 1] with s hD ht
  refine Nat.one_le_iff_ne_zero.2 fun h0 => ?_
  have := hD.1
  rw [Sc.logSubIff, h0, Nat.cast_zero, Real.log_zero] at this
  linarith
theorem existsEpsilonMono {C₀ : ℕ} {J ε : ℝ} {α : sm12 C₀ J → Type*} [∀ p, Nonempty (α p)] {Q : ∀ p, α p → Prop}
    (h : EvalGtNcard ε fun p => ∃ x, Q p x) : ∃ f : ∀ p, α p, EvalGtNcard ε fun p => Q p (f p) :=
  ⟨fun p => Classical.epsilon (Q p), h.mono le_rfl fun _ hp => Classical.epsilon_spec hp⟩
theorem locAux_13 {q : ℕ} {X : MSS → ZMod q} (h : Loc X) : Loc (lieLeNorm X) := h.comp fun x => (x.val : ℤ)
theorem qBd {q : ℕ} [NeZero q] (X : MSS → ZMod q) (ω : MSS) : |(lieLeNorm X ω : ℝ)| ≤ q := by
  rw [lieLeNorm, Int.cast_natCast, Nat.abs_cast]
  exact_mod_cast (ZMod.val_lt _).le
theorem eIdL {Γ : Type} (g : MixRen) (Z : MSS → Γ) : moveVar g⁻¹ (moveVar g Z) = Z :=
  funext fun ω => congrArg Z (g.1.symm_apply_apply ω)
theorem zE4 {Γ : Type} (g : MixRen) (Z : MSS → Γ) : moveVar g (moveVar g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)
theorem mDistinct (q : ℕ) (m : MAI) : ∃ l, m ≠ coordIdx q l :=
  (iNotMem q {m}).imp fun _ h e => h (Finset.mem_singleton.2 e.symm)
theorem existsValCond {Y : Type*} {St : ℕ → Y → Prop} {ValH : Y → Prop} {N : Y → ℝ} {M : ℕ} {κ N₀ : ℝ}
    (hκ : 0 ≤ κ) (hN : ∀ y, 0 ≤ N y) (hM : N₀ < M * κ) (start : ∃ y, St 0 y ∧ N y ≤ N₀)
    (step : ∀ i < M, ∀ y, St i y → N y ≤ N₀ → ValH y ∨ ∃ y', St (i + 1) y' ∧ N y' ≤ N y - κ) :
    ∃ i < M, ∃ y, St i y ∧ ValH y := by
  by_contra none
  have sFinA : ∀ i ≤ M, ∃ y, St i y ∧ N y ≤ N₀ - i * κ := by
    intro i hi
    induction i with
    | zero => simpa using start
    | succ i ih =>
      obtain ⟨y, hy, indepAux_45⟩ := ih (by omega)
      have : 0 ≤ (i : ℝ) * κ := by positivity
      rcases step i hi y hy (by linarith) with good | ⟨y', hy', hN'⟩
      · exact absurd ⟨i, hi, y, hy, good⟩ none
      · exact ⟨y', hy', by push_cast; linarith⟩
  obtain ⟨y, -, hy⟩ := sFinA M le_rfl
  linarith [hN y]
end APF.ResGeo.MvPCases
end
end
/- P.M94441 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E
open APF APF.Ultralimits
def SubmodCond_46 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
  LocMes Z z π → ∀ e : τ ↪ σ, LocMes (Z ∘ e) (z ∘ e) π
def SubmodSizedCond_3 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
  LocMes Z z π → ∀ α, Sized (Z α) (z α) π
def SubmodSubgroupEquivCond_9 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
  LocMes Z z π → ∀ g : sgEquiv, LocMes (submodAux_21 g Z) z π
def SubmodLocCond_6 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (z : σ → ℝ) (π π' : ℝ),
  LocMes Z z π → (∀ α, Loc (Z' α)) → saMvP Z Z' π' → LocMes Z' z (π + π')
def SubmodCond_30 : Prop := ∀ {σ τ : Type} [Fintype σ] (Z Z' : σ → sm16) (π : ℝ), saMvP Z Z' π →
  ∀ f : τ → (σ → ℤ) → ℤ, saMvP (fun β ω => f β fun α => Z α ω) (fun β ω => f β fun α => Z' α ω) π
def SubmodSizedCond_2 : Prop := ∀ (X : sm16) (x π : ℝ), Sized X x π →
    eventProb (fun ω => Real.exp x < |(X ω : ℝ)|) ≤ π
def SubmodDependsOnCond_2 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
    LocMes Z z π →
  ∀ (α : σ) (f : (σ → ℤ) → ℤ), DependsOn f ({α}ᶜ : Set σ) → ∀ N : ℝ,
    (∀ v : σ → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → |(f v : ℝ)| ≤ N) →
    LocMes (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) z (π + 2 * N / Real.exp (z α))
def SubmodDisjointCond : Prop := ∀ {τ : Type} [Fintype τ] (I : Finset MAI) (w : τ → ℝ),
  ∃ (V : τ → sm16) (I' : Finset MAI), Disjoint I I' ∧ DependsMes V w I'
def SubmodDisjointCond_2 : Prop := ∀ {σ τ : Type} [Fintype σ] [Fintype τ] (Z : σ → sm16) (z : σ → ℝ) (π π' : ℝ)
  (V Y : τ → sm16) (w N : τ → ℝ) (I I' : Finset MAI),
  DependsMes V w I' → Disjoint I I' → (∀ β, DependsOn (Y β) (I : Set MAI)) →
      (∀ α, DependsOn (Z α) (I : Set MAI)) →
  LocMes Z z π → (∀ β, 0 ≤ N β) → eventProb (fun ω => ∃ β, N β < |(Y β ω : ℝ)|) ≤ π' →
  LocMes (Sum.elim Z fun β ω => V β ω + Y β ω) (Sum.elim z w) (π + π' + ∑ β, 2 * N β / Real.exp (w β))
def SubmodDependsOnCond_4 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (I : Finset MAI) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set MAI)) → (∀ α, DependsOn (Z' α) (I : Set MAI)) →
      fderivEqAdd (castGtNeSec Z) (castGtNeSec Z') ≤ π →
  ∃ g : sgEquiv, Renaming g.1 I ∧ saMvP (submodAux_21 g Z) Z' π
def SubmodLocCond_5 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (π : ℝ),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → fderivEqAdd (castGtNeSec Z) (castGtNeSec Z') ≤ π → ∃ g : sgEquiv, saMvP (submodAux_21 g Z) Z' π
def SubmodSizedCond : Prop := ∀ (X : sm16) (x π : ℝ), Sized X x π → 0 ≤ x →
  ∃ g : sgEquiv, eventProb (fun ω => moveVar g (ResGeo.sm60 x 0) ω ≠ X ω) ≤ π
def SubmodExpCond : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ), LocMes Z z π →
  ∀ Q : σ → ℕ, (∀ α, 1 ≤ Q α) → MesEquiv Z Q (π + ∑ α, if Q α =
      1 then 0 else 2 * (Q α : ℝ) / Real.exp (z α))
def NeZeroSubmodCond_6 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (π : ℝ),
  (∀ α, Loc (Z α)) → MesEquiv Z (fun _ => q) π → ∃ E, ZMod2 q Z E π
def NeZeroSubmodCond_12 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (I K : Finset MAI) (π : ℝ),
  (∀ α, DependsOn (Z α) (I : Set MAI)) → MesEquiv Z (fun _ => q) π →
  ∃ (E : σ → MSS → ZMod q) (I' : Finset MAI), Disjoint K I' ∧
      (∀ α, DependsOn (E α) ((I : Set MAI) ∪ I')) ∧ ZMod2 q Z E π
def NeZeroSubmodCond_4 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z Z' : σ → sm16)
    (E : σ → MSS → ZMod q)
  (p π : ℝ), ZMod2 q Z E p → saMvP Z Z' π → ZMod2 q Z' E (p + π)
def NeZeroSubmodCond_7 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (E : σ → MSS → ZMod q) (p : ℝ),
  ZMod2 q Z E p → (∀ α, Loc (Z α)) → ∀ g : sgEquiv, ZMod2 q (submodAux_21 g Z) (fun α => moveVar g (E α)) p
def NeZeroSubmodCond_8 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ)
    [NeZero q]
  (Z : σ → sm16) (E : σ → MSS → ZMod q) (p : ℝ) (Y : τ → sm16) (Φ : (σ → ZMod q) →+ (τ → ZMod q)),
  ZMod2 q Z E p → Function.Surjective Φ →
      (∀ ω, Φ (fun α => (Z α ω : ZMod q)) = fun β => (Y β ω : ZMod q)) →
  ZMod2 q Y (fun β ω => Φ (fun α => E α ω) β) p
def NeZeroSubmodCond_5 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (E : σ → MSS → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), ZMod2 q Z E p → α ≠ γ → IsUnit (β : ZMod q) →
  ZMod2 q (sm42 Z α γ β χ) (Function.update E α fun ω =>
      (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) p
def NeZeroSubmodCond_10 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (E' : σ → MSS → ZMod q) (p : ℝ)
  (α γ : σ) (β χ : ℤ), α ≠ γ → IsUnit (β : ZMod q) → ZMod2 q (sm42 Z α γ β χ) E' p →
  ∃ E, ZMod2 q Z E p ∧ E' = Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω
def NeZeroSubmodCond_9 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (E E' : σ → MSS → ZMod q)
  (p p' : ℝ), ZMod2 q Z E p → ZMod2 q Z E' p' → p + p' ≤ 1 / 2 → ∀ α,
  ResGeo.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * Real.log q
def SubmodCond_29 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (π : ℝ), saMvP Z Z' π → saMvP Z' Z π
def ZSubmodCond : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' Z'' : σ → sm16) (π π' : ℝ), saMvP Z Z' π →
    saMvP Z' Z'' π' → saMvP Z Z'' (π + π')
def NeZeroSubmodCond_2 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (Z : σ → sm16)
    (E : σ → MSS → ZMod q) (p p' : ℝ),
  ZMod2 q Z E p → p ≤ p' → ZMod2 q Z E p'
def NeZeroSubmodCond_11 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (q : ℕ)
    [NeZero q]
  (Z : σ → sm16) (E : σ → MSS → ZMod q) (p : ℝ), ZMod2 q Z E p → ∀ e : τ ↪ σ,
      ZMod2 q (Z ∘ e) (E ∘ e) p
def SubmodSubgroupEquivCond_8 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (π : ℝ) (g : sgEquiv),
  (∀ α, Loc (Z α)) → (∀ α, Loc (Z' α)) → saMvP Z Z' π → saMvP (submodAux_21 g Z) (submodAux_21 g Z') π
def SubgroupEquivSubmodCond_2 : Prop := ∀ {σ : Type} (g g' : sgEquiv) (Z : σ → sm16), submodAux_21 (g * g') Z = submodAux_21 g (submodAux_21 g' Z)
def SubmodCond_55 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → sm16) (z : σ → ℝ) (π π' : ℝ), LocMes Z z π →
    π ≤ π' → LocMes Z z π'
def SubmodExpCond_3 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → sm16) (z : σ → ℝ) (π : ℝ),
    LocMes Z z π →
  ∀ (α γ : σ), α ≠ γ → ∀ χ : ℤ, LocMes (sm42 Z α γ 1 χ) z (π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α))
def SubmodSubgroupEquivCond_5 : Prop := ∀ {σ : Type} [Fintype σ] (Z Z' : σ → sm16) (z : σ → ℝ) (π π' : ℝ),
  LocMes Z z π → LocMes Z' z π' → ∃ g : sgEquiv, saMvP (submodAux_21 g Z) Z' (π + π')
def SubmodCondZSubmod : Prop :=
  SubmodCond_46 ∧ SubmodSizedCond_3 ∧ SubmodSubgroupEquivCond_9 ∧ SubmodLocCond_6 ∧ SubmodCond_30 ∧ SubmodSizedCond_2 ∧ SubmodDependsOnCond_2 ∧ SubmodDisjointCond ∧
      SubmodDisjointCond_2 ∧ SubmodSubgroupEquivCond_8 ∧ SubgroupEquivSubmodCond_2 ∧
  SubmodDependsOnCond_4 ∧ SubmodLocCond_5 ∧ SubmodSizedCond ∧ SubmodExpCond ∧ NeZeroSubmodCond_6 ∧ NeZeroSubmodCond_12 ∧ NeZeroSubmodCond_4 ∧ NeZeroSubmodCond_7 ∧ NeZeroSubmodCond_8 ∧
      NeZeroSubmodCond_5 ∧
  NeZeroSubmodCond_10 ∧ NeZeroSubmodCond_9 ∧ SubmodCond_29 ∧ ZSubmodCond ∧ NeZeroSubmodCond_2 ∧ NeZeroSubmodCond_11 ∧ SubmodCond_55 ∧ SubmodExpCond_3 ∧ SubmodSubgroupEquivCond_5
end Arithmetic.E
end
end
/- P.M51753 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
theorem isProbabilityMeasureAux_2 {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {g : α → β} (hg : Measurable g) :
    IsProbabilityMeasure (μ.map g) :=
  ⟨by rw [Measure.map_apply hg MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
theorem isProbMeasAux3 {σ : Type} [Fintype σ] {Z : σ → sm16} (l : ∀ α, Loc (Z α)) :
    IsProbabilityMeasure (castGtNeSec Z) :=
  isProbabilityMeasureAux_2 (msGt2 l)
theorem unfoldMeasure : SubmodCond_46 := by
  intro σ τ _ _ Z z π h e
  refine ⟨fun b => h.1 (e b), ?_⟩
  have hl := msGt2 h.1
  have h1 : castGtNeSec (Z ∘ e) = (castGtNeSec Z).map (fun x b => x (e b)) := by
    unfold castGtNeSec
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : (Measure.pi fun b => mes4 ((z ∘ e) b)) =
      (Measure.pi fun α => mes4 (z α)).map (fun x b => x (e b)) :=
    (mes11 (fun α => mes4 (z α)) e).symm
  rw [h1, h2]
  have := isProbMeasAux3 h.1
  exact (ciSupLeApplyLe _ _ _).trans h.2
theorem unfoldMeasure_2 : SubmodSizedCond_3 := by
  intro σ _ Z z π h α
  refine ⟨h.1 α, ?_⟩
  have hl := msGt2 h.1
  have h1 : prodMes.map (Z α) = (castGtNeSec Z).map (fun x => x α) := by
    unfold castGtNeSec
    rw [Measure.map_map Measurable.of_discrete hl]
    rfl
  have h2 : mes4 (z α) = (Measure.pi fun α => mes4 (z α)).map (fun x => x α) :=
    ((measurePreserving_eval (fun α => mes4 (z α)) α).map_eq).symm
  rw [h1, h2]
  have := isProbMeasAux3 h.1
  exact (ciSupLeApplyLe _ _ _).trans h.2
theorem locSubmod : SubmodSubgroupEquivCond_9 := by
  intro σ _ Z z π h g
  refine ⟨fun α => (h.1 α).locA g, ?_⟩
  have e : castGtNeSec (submodAux_21 g Z) = castGtNeSec Z := by
    have h' := Measure.map_map (μ := prodMes) (msGt2 h.1) (msSm g⁻¹)
    rw [mesEqInfPiEq] at h'
    exact h'.symm
  rw [e]
  exact h.2
theorem locProductSubmods : SubmodLocCond_6 := by
  intro σ _ Z Z' z π π' h l' hoff
  refine ⟨l', ?_⟩
  have := isProbMeasAux3 h.1
  have := isProbMeasAux3 l'
  have h1 : fderivEqAdd (castGtNeSec Z') (castGtNeSec Z) ≤ π' := by
    refine (realBd3 (ResGeo.Loc.prodSubms l') (ResGeo.Loc.prodSubms h.1)).trans (le_trans ?_ hoff)
    refine measureReal_mono (fun ω hω => ?_)
    by_contra hc
    simp only [Set.mem_ofPred_eq, not_exists, not_not] at hc
    exact hω (funext fun α => (hc α).symm)
  have h2 := addBd17 (castGtNeSec Z') (castGtNeSec Z) (Measure.pi fun α => mes4 (z α))
  linarith [h.2]
end Arithmetic.E.inrE
end
end
/- P.M33282 -/
section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits APF.Ultralimits.IdxDiscrete
theorem dependsOnGtUniv {ρ : Type} {Z : ρ → sm16} {I : Finset MAI}
    (h : ∀ α, DependsOn (Z α) (I : Set MAI)) :
    DependsOn (fun ω α => Z α ω) (I : Set MAI) := by
  intro x y hxy
  exact funext fun α => h α hxy
theorem prodEq_52 {Γ Δ : Type} [MeasurableSpace Γ] [MeasurableSpace Δ]
    [DiscreteMeasurableSpace Γ]
    [DiscreteMeasurableSpace Δ] [Countable Γ] [Countable Δ] {f : MSS → Γ} {g : MSS → Δ}
    {I I' : Finset MAI}
    (hf : DependsOn f (I : Set MAI)) (hg : DependsOn g (I' : Set MAI)) (hd : Disjoint I I') :
    prodMes.map (fun ω => (f ω, g ω)) = (prodMes.map f).prod (prodMes.map g) :=
  (indepFunA (APF.ResGeo.indepA hf hg hd)).map_prod_eq_prod_map_map
    (msA ⟨I, hf⟩).aemeasurable (msA ⟨I', hg⟩).aemeasurable
theorem measureLeExp_8 {σ τ : Type} [Fintype σ] [Fintype τ] (IsIntegralSubgroupCond : MSS → σ → ℤ)
    (PosDefCond FinrankCondition : MSS → τ → ℤ) (w N : τ → ℝ)
    (loc68 : Loc IsIntegralSubgroupCond) (natural2 : Loc PosDefCond) (locFinrankCondition : Loc FinrankCondition) (hN : ∀ β, 0 ≤ N β)
    (hind : prodMes.map (fun ω => (FinrankCondition ω, (IsIntegralSubgroupCond ω, PosDefCond ω))) =
      (Measure.pi fun β => mes4 (w β)).prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))) :
    fderivEqAdd (prodMes.map fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω)))
             ((Measure.pi fun β => mes4 (w β)).prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))) ≤
      (∑ β, 2 * N β / Real.exp (w β)) + prodMes.real {ω | ∃ β, N β < |(PosDefCond ω β : ℝ)|} := by
  have submoduleSubfield_3 : Loc fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω) := loc68.evalEqZero natural2
  have hLocEqSubmodSubfield : Loc fun ω => (FinrankCondition ω, (IsIntegralSubgroupCond ω, PosDefCond ω)) := locFinrankCondition.evalEqZero submoduleSubfield_3
  have hm : (prodMes.map fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω))) =
      ((Measure.pi fun β => mes4 (w β)).prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))).map
        (fun c => (c.1 + c.2.2, c.2)) := by
    rw [← hind, Measure.map_map Measurable.of_discrete (msA hLocEqSubmodSubfield)]
    rfl
  have hUnivGtGood : (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)).real {v | ∃ β, N β < |(v.2 β : ℝ)|} =
      prodMes.real {ω | ∃ β, N β < |(PosDefCond ω β : ℝ)|} := by
    rw [map_measureReal_apply (msA submoduleSubfield_3) MeasurableSet.of_discrete]
    rfl
  rw [hm, ← hUnivGtGood]
  refine prodLeReal (Measure.pi fun β => mes4 (w β)) (Measure.pi fun β => mes4 (w β))
    (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)) (fun v x => x + v.2) {v | ∃ β, N β < |(v.2 β : ℝ)|}
    (Finset.sum_nonneg fun β _ => by have := hN β; positivity) fun v hvAux => ?_
  have hv' : ∀ β, |(v.2 β : ℝ)| ≤ N β := fun β => not_lt.1 fun h => hvAux ⟨β, h⟩
  have e : (Measure.pi fun β => mes4 (w β)).map (fun x => x + v.2) =
      Measure.pi fun β => (mes4 (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x : ℤ) => x + v.2 β) fun _ =>
        Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (mesLeSum _ _).trans (Finset.sum_le_sum fun β _ => (mesLeExp2 (w β) (v.2 β)).trans ?_)
  gcongr
  exact hv' β
theorem elimLeExp_2 {σ τ : Type} [Fintype σ] [Fintype τ] (IsIntegralSubgroupCond : MSS → σ → ℤ)
    (PosDefCond FinrankCondition : MSS → τ → ℤ) (z : σ → ℝ)
    (w N : τ → ℝ) (π π' : ℝ) (loc68 : Loc IsIntegralSubgroupCond) (natural2 : Loc PosDefCond) (locFinrankCondition : Loc FinrankCondition) (hN : ∀ β, 0 ≤ N β)
    (hind : prodMes.map (fun ω => (FinrankCondition ω, (IsIntegralSubgroupCond ω, PosDefCond ω))) =
      (Measure.pi fun β => mes4 (w β)).prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)))
    (hc : fderivEqAdd (prodMes.map IsIntegralSubgroupCond) (Measure.pi fun α => mes4 (z α)) ≤ π)
    (hUnivGtGood : prodMes.real {ω | ∃ β, N β < |(PosDefCond ω β : ℝ)|} ≤ π') :
    fderivEqAdd (prodMes.map fun ω i => Sum.elim (IsIntegralSubgroupCond ω) (FinrankCondition ω + PosDefCond ω) i)
             (Measure.pi fun i => mes4 (Sum.elim z w i)) ≤
      π + π' + ∑ β, 2 * N β / Real.exp (w β) := by
  have submoduleSubfield_3 : Loc fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω) := loc68.evalEqZero natural2
  have liftAux_8 : Loc fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω)) :=
      (locFinrankCondition.evalEqZero submoduleSubfield_3).comp fun c => (c.1 + c.2.2, c.2)
  set P := Measure.pi fun β => mes4 (w β) with hP
  set g : (τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1 with hg
  set h : (σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2 with hh
  have h1 := measureLeExp_8 IsIntegralSubgroupCond PosDefCond FinrankCondition w N loc68 natural2 locFinrankCondition hN hind
  have h2 := ciSupLeApplyLe (prodMes.map fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω)))
      (P.prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))) g
  have e1 : (prodMes.map fun ω => (FinrankCondition ω + PosDefCond ω, (IsIntegralSubgroupCond ω, PosDefCond ω))).map g =
      prodMes.map fun ω i => Sum.elim (IsIntegralSubgroupCond ω) (FinrankCondition ω + PosDefCond ω) i := by
    rw [Measure.map_map Measurable.of_discrete (msA liftAux_8)]
    rfl
  have e2 : (P.prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))).map g = ((prodMes.map IsIntegralSubgroupCond).prod P).map h := by
    calc (P.prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))).map g
        = ((P.prod (prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω))).map Prod.swap).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.map_map Measurable.of_discrete measurable_swap]
          rfl
      _ = ((prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)).prod P).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.prod_swap]
      _ = (((prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)).prod P).map (Prod.map Prod.fst id)).map h := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
          rfl
      _ = (((prodMes.map fun ω => (IsIntegralSubgroupCond ω, PosDefCond ω)).map Prod.fst).prod (P.map id)).map h := by
          rw [Measure.map_prod_map _ _ Measurable.of_discrete measurable_id]
      _ = ((prodMes.map IsIntegralSubgroupCond).prod P).map h := by
          rw [Measure.map_id, Measure.map_map measurable_fst (msA submoduleSubfield_3)]
          rfl
  have e3A : Measure.pi (fun i => mes4 (Sum.elim z w i)) =
      ((Measure.pi fun α => mes4 (z α)).prod P).map h := by
    rw [hh, hP, ArHeights6.mesId15]
    congr 1
    funext i
    cases i <;> rfl
  have h3 := ciSupLeApplyLe ((prodMes.map IsIntegralSubgroupCond).prod P) ((Measure.pi fun α => mes4 (z α)).prod P) h
  have h4 := prodLeAdd (prodMes.map IsIntegralSubgroupCond) (Measure.pi fun α => mes4 (z α)) P P
  rw [valEqZero39, add_zero] at h4
  rw [e1, e2] at h2
  rw [e3A]
  have h5 := addBd17 (prodMes.map fun ω i => Sum.elim (IsIntegralSubgroupCond ω) (FinrankCondition ω + PosDefCond ω) i)
      (((prodMes.map IsIntegralSubgroupCond).prod P).map h)
    (((Measure.pi fun α => mes4 (z α)).prod P).map h)
  linarith
theorem derivationDetLaw : SubmodDisjointCond_2 := by
  intro σ τ _ _ Z z π π' V Y w N I I' hV hd hY hZImpl hc hN hUnivGtGood
  have der3 := dependsOnGtUniv hZImpl
  have detLaw := dependsOnGtUniv hY
  have mvPolyAux_44 := dependsOnGtUniv hV.1
  have dA : DependsOn (fun ω => ((fun α => Z α ω), fun β => Y β ω)) (I : Set MAI) := by
    intro x y hxy
    exact Prod.ext (der3 hxy) (detLaw hxy)
  have hind := prodEq_52 mvPolyAux_44 dA hd.symm
  have hVl : (prodMes.map fun ω β => V β ω) = Measure.pi fun β => mes4 (w β) := hV.2
  rw [hVl] at hind
  refine ⟨?_, ?_⟩
  · rintro (α | β)
    · exact hc.1 α
    · exact (ResGeo.Loc.evalEqZero ⟨I', hV.1 β⟩ ⟨I, hY β⟩).comp fun c => c.1 + c.2
  · have e : castGtNeSec (Sum.elim Z fun β ω => V β ω + Y β ω) =
        prodMes.map fun ω i => Sum.elim (fun α => Z α ω) ((fun β => V β ω) + fun β => Y β ω) i := by
      unfold castGtNeSec
      congr 1
      funext ω i
      cases i <;> rfl
    rw [e]
    exact elimLeExp_2 (fun ω α => Z α ω) (fun ω β => Y β ω) (fun ω β => V β ω) z w N π π'
        ⟨I, der3⟩ ⟨I, detLaw⟩
      ⟨I', mvPolyAux_44⟩ hN hind hc.2 hUnivGtGood
end Arithmetic.E.inrE
end
end
/- P.M52114 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA
section Exact
variable {L : Type*} [CRL L]
private theorem powLeExp6 {t σ a : ℝ} (ht : 2 ≤ t) (ha : 0 < a) (hσ : 0 ≤ σ) (h : 10 * √t * σ ≤ a) :
    (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-t) := by
  have hk : (⌈t⌉₊ : ℝ) ≤ 2 * t := by linarith [Nat.ceil_lt_add_one (show 0 ≤ t by linarith)]
  have sq : 100 * t * σ ^ 2 ≤ a ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, mul_pow, Real.sq_sqrt (by linarith), show (10 : ℝ) ^ 2 = 100 by norm_num] at this
  have ratio : 2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2 ≤ Real.exp (-1) := by
    refine le_trans ?_ (Real.exp_neg_one_gt_d9.le.trans' (show (1 : ℝ) / 25 ≤ _ by norm_num))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg σ)]
  calc (2 * ⌈t⌉₊ * σ ^ 2 / a ^ 2) ^ ⌈t⌉₊ ≤ Real.exp (-1) ^ ⌈t⌉₊ := by gcongr
    _ = Real.exp (-⌈t⌉₊) := by rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ Real.exp (-t) := Real.exp_le_exp.2 (neg_le_neg (Nat.le_ceil t))
theorem distBd23 (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ {L : Type} [CRL L] (x : L2F L) (a : ℝ≥0), IntgFac x →
    (a : ℝ) ≤ s.lam ^ c → 10 * √s.t * radius x ≤ a → dist x (x.truncate a) ≤ s.tiA c := by
  filter_upwards [lamBd2, lamBd 1 (4 * c), antitoneBd] with s ⟨ht, hl, hJA⟩ hJcAux ⟨_, _, tiA, _⟩ L _ x a hx ha hσ
  have hAlgNeZero : 0 < s.lam := by linarith
  have hJ0Aux : 0 < s.J := by linarith
  rcases eq_or_lt_of_le (zero_le (a := a)) with rfl | pos
  · have root : 0 < 10 * √s.t := by positivity
    have zero : x = 0 := iffEqZeroDist.1   (le_antisymm (nonpos_of_mul_nonpos_right hσ root) (valNN x))
    have range : StepH x (0 : ℝ≥0) := zero ▸ ⟨L2F.constEqTop2 (by simp), fun _ => L2F.constEqBot3⟩
    rw [range.lamE2, dist_self]
    exact (tiA c).le
  refine (pow_le_pow_iff_left₀ dist_nonneg (tiA c).le two_ne_zero).1 ?_
  calc dist x (x.truncate a) ^ 2 ≤ a ^ 2 * (2 * ⌈s.t⌉₊ * radius x ^ 2 / a ^ 2) ^ ⌈s.t⌉₊ :=
        hx.dist15 le_rfl pos (Nat.ceil_pos.2 (by linarith))
    _ ≤ (s.lam ^ c) ^ 2 * Real.exp (-s.t) := by
        gcongr
        exact powLeExp6 ht pos (valNN x) hσ
    _ = (s.lam ^ c) ^ 2 * s.J⁻¹ := by rw [Real.exp_neg, Sc.t, Real.exp_log hJ0Aux]
    _ ≤ (s.lam ^ c) ^ 2 * (s.lam ^ (4 * c))⁻¹ := by gcongr; simpa using hJcAux
    _ = s.tiA c ^ 2 := by rw [Sc.tiA, inv_pow]; field
end Exact
section Model
variable {K : Type} [Field K] {W : GsGeo K}
end Model
theorem submodSizeSubmodCond {K : Type} [Field K] {W : GsGeo K} {Γ : Type} {Z : MSS → Γ} (h : Loc Z) : IntgFac (entF W Z) :=
  lawReal (setoidKer h)
theorem actStepCondEq {K : Type} [Field K] {W : GsGeo K} (g : MixRen) (a : ℝ≥0) (u : W.M.F) :
    g • u.truncate a = (g • u).truncate a := L2F.stepIteEq2 _ (W.rank_act g Unit) (W.act.hom g).appEqTop a u
theorem StepH.stabProj {K : Type} [Field K] {W : GsGeo K} {Γ : Type} (Z : MSS → Γ) {u : W.M.F} {R : ℝ}
    (h : StepH u R) : StepH (stabProj Z u) R := by
  lift R to ℝ≥0 using h.szLePow W.mass
  have cc := (smMatCl (X := W.M.F) Z).1.projSmul (smMatCl Z).2
  have fix : StabFix Z ((ResGeo.stabProj Z u).truncate R) := fun g hg =>
    (actStepCondEq g R _).trans (congrArg _ (CAT0.projMem cc u g hg))
  have opTgt := (L2F.lipschitzGtLam R).dist_le_mul u (ResGeo.stabProj Z u)
  rw [h.lamE2, NNReal.coe_one, one_mul] at opTgt
  rw [ResGeo.stabProj, ← CAT0.pEqProj cc fix opTgt]
  exact stepH2 R _
end APF.ResGeo
end
end
