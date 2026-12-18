import Conjectures.Goldbach.AlreadFourTerm.Abc.UnipotentAverages
import Conjectures.Goldbach.AlreadFourTerm.Abc.GaussianLimits3
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M62856 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
variable {K : Type} [Field K] [Infinite K]
section Sums
variable {M : FMS.{0} K} {hM : M.mass = 1} {L : SubHom M hM} {u : ℕ → L2F L.S} {R D : ℝ}
theorem negNonposTransLt {S : Type*} [CRL S] : StepH (0 : L2F S) 0 :=
  ⟨L2F.constEqTop2 neg_zero.le, fun _ ha => L2F.constEqBot3 ha⟩
theorem evalEqEqZero (L : SubHom M hM) (s : K) : L.evalEq_14 s 0 = 0 := by simpa using L.evalEqEq_8 s 0 0
theorem valueEqZero_279 (L : SubHom M hM) : L.stepSub_2 0 = 0 := by simpa using L.mulEq_109 0 0
theorem stepCondNeStepSub (hR : 0 ≤ R) (hu : ∀ l, StepH (u l) R ∧ L.stepSub_2 (u l) ≠ ∞ ∧ (L.stepSub_2 (u l)).toReal ≤ D) (k : ℕ) :
    StepH (succBoxMem u k) (k * R) ∧ L.stepSub_2 (succBoxMem u k) ≠ ∞ ∧ (L.stepSub_2 (succBoxMem u k)).toReal ≤ k * D := by
  induction k with
  | zero => simpa [succBoxMem, valueEqZero_279] using negNonposTransLt
  | succ k ih =>
    have hValueEqZero_15 : 0 ≤ k * R := by positivity
    have dg := toRealDistinct (R := k * R + R) (ih.1.mono (by linarith)) ((hu k).1.mono (by linarith)) ih.2.1
      (hu k).2.1
    rw [succBoxMem, Nat.cast_succ, add_one_mul, add_one_mul]
    exact ⟨ih.1.box (hu k).1, dg.1, dg.2.trans (add_le_add ih.2.2 (hu k).2.2)⟩
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π ε : ℝ}
theorem distLeMul_55 (hν : UnivFilterH ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, StepH (u l) R ∧ L.stepSub_2 (u l) ≠ ∞ ∧ (L.stepSub_2 (u l)).toReal ≤ D) {N : ℕ} (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) {k : ℕ} (hk : k ≤ N) :
    mulExpect (fun i => dist (L.evalEq_14 (ν i) (succBoxMem u k)) (succBoxMem (fun l => L.evalEq_14 (ν i) (u l)) k)) ≤ k * ε := by
  induction k with
  | zero => simp [succBoxMem, evalEqEqZero, mulExpect]
  | succ k ih =>
    have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans (hu 0).2.2
    obtain ⟨range, fin, dg⟩ := stepCondNeStepSub hR hu k
    have step := distBound_147 (R := N * R) (ε := ε) hν (by positivity) (range.mono (by gcongr; linarith))
      ((hu k).1.mono (le_mul_of_one_le_left hR (by linarith [k.cast_nonneg (α := ℝ)]))) fin (hu k).2.1 hε₀ <| by
        have : (L.stepSub_2 (succBoxMem u k)).toReal + (L.stepSub_2 (u k)).toReal ≤ N * D := by nlinarith [(hu k).2.2]
        calc _ ≤ 2 * (π * (2 * (N * R) * (N * D))) := by gcongr
          _ = 4 * π * N ^ 2 * R * D := by ring
          _ ≤ ε ^ 2 := hε
    refine ((sqrtLeSqrtExpectLeExpectLe (fun _ => dist_nonneg) fun i => ?_).trans (addBound_235 _ _)).trans
      ((add_le_add step (ih (by omega))).trans_eq (by push_cast; ring))
    refine (dist_triangle _ (APF.RMA.box (L.evalEq_14 (ν i) (succBoxMem u k)) (L.evalEq_14 (ν i) (u k))) _).trans (add_le_add le_rfl ?_)
    simpa [succBoxMem] using distBd (L.evalEq_14 (ν i) (succBoxMem u k)) (L.evalEq_14 (ν i) (u k))
      (succBoxMem (fun l => L.evalEq_14 (ν i) (u l)) k) (L.evalEq_14 (ν i) (u k))
theorem stepSubDistinct_2 (hν : UnivFilterH ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, StepH (u l) R ∧ L.stepSub_2 (u l) ≠ ∞ ∧ (L.stepSub_2 (u l)).toReal ≤ D) {N : ℕ} (hN : 0 < N) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) : L.stepSub_2 (spanList u N) ≠ ∞ ∧ (L.stepSub_2 (spanList u N)).toReal ≤ D ∧
    mulExpect (fun i => dist (L.evalEq_14 (ν i) (spanList u N)) (spanList (fun l => L.evalEq_14 (ν i) (u l)) N)) ≤ ε := by
  obtain ⟨-, fin, dg⟩ := stepCondNeStepSub hR hu N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [spanList, L.mulEq_109, L.evalEqEq_8, RMA.distE, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv,
    NNReal.coe_natCast]
  refine ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top fin, (inv_mul_le_iff₀ hN').2 dg, ?_⟩
  rw [mulEq_335 (by positivity), inv_mul_le_iff₀ hN']
  exact distLeMul_55 hν hπ hR hu hε₀ hε le_rfl
end Sums
variable {W : GsGeo K}
theorem subEqApp (L : SubHom W.M W.mass) (g : MixRen) : ∃ Ψ : L2F L.S → L2F L.S,
    (∀ ζ s, L.evalEq_14 s (Ψ ζ) = g • L.evalEq_14 s ζ) ∧ (∀ ζ, L.stepSub_2 (Ψ ζ) ≤ L.stepSub_2 ζ) ∧ (∀ ζ R, StepH ζ R → StepH (Ψ ζ) R) ∧
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → W.M.F) (ζ ζ' : L2F L.S), 0 ≤ ϑ →
      L.StepSubSubalgebraEndCond ν ϑ z ζ → L.StepSubSubalgebraEndCond ν ϑ (fun i => g • z i) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, -, h⟩ := L.appSub_2 (W.act.hom g) (W.act.hom g⁻¹) (W.rank_act g) (W.rank_act g⁻¹) fun A => by
    rw [← W.act.mul, inv_mul_cancel, W.act.one]
  exact ⟨Ψ, h⟩
variable [W.IsDense] {Γ Δ : Type} {E : MSS → Γ} {Z : MSS → Δ}
omit [Infinite K] in
theorem distLePow_45 {arRoth : ℕ → MSS → Γ} {g : ℕ → MixRen} (h : SmRight Z arRoth g) (hi : Indep (arRoth 0) Z) {x z : W.M.F}
    (hN : IsPolar x) (hx : StabFix (arRoth 0) x) (hz : StabFix Z z) {N : ℕ} (hN₀ : 0 < N) :
    dist (spanList (fun l => g l • (APF.RMA.box x z)) N) z ^ 2 ≤ radius (APF.RMA.box x z) ^ 2 / N := by
  have fix : StabFix (pairV Z (arRoth 0)) (APF.RMA.box x z) :=
    smMatGt (hx.mono fun _ _ e => congrArg Prod.snd e) (hz.mono fun _ _ e => congrArg Prod.fst e)
  have mean := (distLeTendsto h fix).1 N hN₀
  rwa [projMatEq hi (fun _ _ e => e) hN hx hz, vId5 hz] at mean
theorem finEqRk [Fintype Γ] (L : SubHom W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ π R A τ κ ε : ℝ} {x ptSm z : ι → W.M.F} {ξ : L2F L.S} (hν : UnivFilterH ν π) (hπ : 0 ≤ π) (hValuePos_4 : 0 ≤ ϑ) (hR : 0 ≤ R)
    (hE : LocU E) (hi : Indep E Z) (hx : ∀ i, IsPolar (x i) ∧ StabFix E (x i) ∧ dist (ptSm i) (x i) ≤ τ) (hz : ∀ i, StabFix Z (z i))
    (hA : ∀ i, radius (APF.RMA.box (ptSm i) (z i)) ≤ A) (h : L.StepSubSubalgebraEndCond ν ϑ (fun i => (APF.RMA.box (ptSm i) (z i))) ξ) (hξ : StepH ξ R) {N : ℕ}
    (hN : 0 < N) (hInfinitePlaceNonneg : 0 ≤ κ) (hκ : (A + τ) ^ 2 / N ≤ κ ^ 2) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * (L.stepSub_2 ξ).toReal ≤ ε ^ 2) : ∃ ζ, L.stepSub_2 ζ ≠ ∞ ∧
      L.subalgebraEnd_2 ν ϑ z ζ ≤ L.subalgebraEnd_2 ν ϑ (fun i => (APF.RMA.box (ptSm i) (z i))) ξ + A * (τ + κ + ε) + (τ + κ + ε) ^ 2 / 2 := by
  obtain ⟨arRoth, g, rfl, hArAddGt⟩ := addGt11 hE hi
  choose Ψ ev dg range _ using fun l => subEqApp L (g l)
  obtain ⟨fin, hFinFib, fib⟩ := stepSubDistinct_2 (u := fun l => Ψ l ξ) hν hπ hR (fun l => ⟨range l ξ R hξ,
    ne_top_of_le_ne_top h.1 (dg l ξ), ENNReal.toReal_mono h.1 (dg l ξ)⟩) hN hε₀ hε
  have hτ : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2
  have hDistBoundEq : ∀ i, dist (APF.RMA.box (x i) (z i)) (APF.RMA.box (ptSm i) (z i)) ≤ τ := fun i =>
    (distBd _ _ _ _).trans (by simpa [dist_comm] using (hx i).2.2)
  refine ⟨_, fin, ?_⟩
  have triA : completionE L ν z (spanList (fun l => Ψ l ξ) N) ≤ completionE L ν (fun i => (APF.RMA.box (ptSm i) (z i))) ξ + (τ + κ + ε) := by
    refine (addBound_106 (add_nonneg hτ hInfinitePlaceNonneg) (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add_right (add_le_add_right fib _) _)
    have long : radius (APF.RMA.box (x i) (z i)) ≤ A + τ := by linarith [distBound_65 (APF.RMA.box (x i) (z i)) (APF.RMA.box (ptSm i) (z i)), hDistBoundEq i, hA i]
    have oneInf : dist (spanList (fun l => g l • (APF.RMA.box (x i) (z i))) N) (z i) ≤ κ := by
      refine (abs_le_of_sq_le_sq' ((distLePow_45 hArAddGt hi (hx i).1 (hx i).2.1 (hz i) hN).trans (le_trans ?_ hκ)) hInfinitePlaceNonneg).2
      gcongr
      exact valNN _
    have prodEqCard : dist (spanList (fun l => g l • (APF.RMA.box (x i) (z i))) N) (spanList (fun l => L.evalEq_14 (ν i) (Ψ l ξ)) N) ≤
        τ + dist (APF.RMA.box (ptSm i) (z i)) (L.evalEq_14 (ν i) ξ) := distBound_113 _ _ _ (by positivity) fun l _ => by
      rw [ev, dist_smul]
      linarith [dist_triangle (APF.RMA.box (x i) (z i)) (APF.RMA.box (ptSm i) (z i)) (L.evalEq_14 (ν i) ξ), hDistBoundEq i]
    beta_reduce
    linarith [dist_triangle4_left (spanList (fun l => g l • (APF.RMA.box (x i) (z i))) N) (spanList (fun l => L.evalEq_14 (ν i) (Ψ l ξ)) N) (z i)
      (L.evalEq_14 (ν i) (spanList (fun l => Ψ l ξ) N)), dist_comm (L.evalEq_14 (ν i) (spanList (fun l => Ψ l ξ) N))
      (spanList (fun l => L.evalEq_14 (ν i) (Ψ l ξ)) N)]
  have sq := pow_le_pow_left₀ (valueNonneg_81 _) triA 2
  have cross := mul_le_mul_of_nonneg_right (completionEqLeToReal h hValuePos_4 hA).1 (show 0 ≤ τ + κ + ε by positivity)
  have hMulLeMulOfNonnegLeftEq_53 := mul_le_mul_of_nonneg_left hFinFib hValuePos_4
  rw [subalgebraEndEqCompletionEq, subalgebraEndEqCompletionEq]
  linarith
end APF.ResGeo.InjNat
end
end
/- P.M72481 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
variable {K : Type} [Field K] [Infinite K] {W : GsGeo K} [W.IsDense] {L : SubHom W.M W.mass}
  {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] {ν : ι → K} {E : MSS → Γ} {Z : MSS → Δ}
private theorem dLeMul {ϑ P d B : ℝ} (hP : 0 ≤ P) (hValuePos_4 : 1 ≤ ϑ * P) (hd : 0 ≤ d) (h : ϑ * d ≤ B) :
    d ≤ B * P := by nlinarith [mul_le_mul_of_nonneg_right h hP, mul_le_mul_of_nonneg_right hValuePos_4 hd]
private theorem powLeAdd_21 {a b m : ℝ} (hm : 0 ≤ m) (ha : a ^ 2 ≤ 8 * m + 20) (hb : b ^ 2 ≤ 12 * m + 1) :
    (a + b + 3) ^ 2 ≤ 100 * (m + 1) := by nlinarith [sq_nonneg (a - b), sq_nonneg (a - 3), sq_nonneg (b - 3)]
theorem distLeAdd_8 {π P τ ϑ R m : ℝ} {N : ℕ} {x ptSm z : ι → W.M.F} {x₀ : W.M.F} {c₀ : K} {χ mvPolyAux_1018 ξ : L2F L.S}
    (hν : UnivFilterH ν π) (hπ : 0 ≤ π) (hP : 1 ≤ P) (hValuePos_4 : 1 ≤ ϑ * P) (hRP : R ≤ P) (hτ : P * τ ≤ 1 / 20) (hN : 0 < N)
    (hκ : P ^ 2 ≤ N * τ ^ 2) (hε : 16 * π * N ^ 2 * P ^ 4 ≤ τ ^ 2) (hE : LocU E) (hi : Indep E Z)
    (hx : ∀ i, IsPolar (x i) ∧ StabFix E (x i) ∧ StepH (ptSm i) R ∧ dist (ptSm i) (x i) ≤ τ) (n₀ : IsPolar x₀) (f₀ : StabFix E x₀)
    (hz : ∀ i, StabFix Z (z i) ∧ StepH (z i) R ∧ radius (z i) ≤ m) (hχ : StepH χ R) (fin : L.stepSub_2 χ ≠ ∞)
    (stepSub_4 : ϑ * (L.stepSub_2 χ).toReal ≤ 1) (opTgt : ∀ i, dist (L.evalEq_14 (ν i) χ) (x i) ≤ 3) (distLeMul2 : dist (L.evalEq_14 c₀ χ) x₀ ≤ 3)
    (h₀ : L.StepSubSubalgebraEndCond ν ϑ z mvPolyAux_1018) (r₀ : StepH mvPolyAux_1018 R) (submoduleMatrixEvalIdentity : ∀ c, StabFix Z (L.evalEq_14 c mvPolyAux_1018))
    (h : L.StepSubSubalgebraEndCond ν ϑ (fun i => (APF.RMA.box (ptSm i) (z i))) ξ) (r : StepH ξ (2 * R)) :
    dist (L.evalEq_14 c₀ ξ) (APF.RMA.box x₀ (L.evalEq_14 c₀ mvPolyAux_1018)) ^ 2 ≤ 100 * (m + 1) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hP₀ : 0 ≤ P := by linarith
  have hLeTransEq_21 : 0 ≤ ϑ := by nlinarith
  have isSymm32 : 0 ≤ τ := dist_nonneg.trans (hx i₀).2.2.2
  have hτ₁ : τ ≤ 1 / 20 := by nlinarith
  have hm : 0 ≤ m := (valNN _).trans (hz i₀).2.2
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have aevalEqAeval : ∀ i, radius (z i) ≤ P := fun i => ((hz i).2.1.filterLeB W.mass).1.trans hRP
  have hR : 0 ≤ R := (valNN _).trans ((hz i₀).2.1.filterLeB W.mass).1
  have hPointSubmodEq_5 : ∀ i, radius (APF.RMA.box (ptSm i) (z i)) ≤ 2 * P := fun i => by
    linarith [spanLeCard (ptSm i) (z i), ((hx i).2.2.1.filterLeB W.mass).1, aevalEqAeval i]
  have hENNRealEq_7 := dLeMul hP₀ hValuePos_4 ENNReal.toReal_nonneg stepSub_4
  have d₀ := dLeMul hP₀ hValuePos_4 ENNReal.toReal_nonneg (completionEqLeToReal h₀ hLeTransEq_21 aevalEqAeval).2
  have d := dLeMul hP₀ hValuePos_4 ENNReal.toReal_nonneg (completionEqLeToReal h hLeTransEq_21 hPointSubmodEq_5).2
  have drop : 2 * (π * (2 * R * ((L.stepSub_2 χ).toReal + (L.stepSub_2 mvPolyAux_1018).toReal))) ≤ (1 / 2) ^ 2 :=
    calc _ ≤ 2 * (π * (2 * P * (P ^ 3 + P ^ 3))) := by
          have : P ≤ P ^ 3 := le_self_pow₀ hP (by norm_num)
          gcongr <;> nlinarith
      _ ≤ 16 * π * 1 ^ 2 * P ^ 4 := by nlinarith [show 0 ≤ π * P ^ 4 by positivity]
      _ ≤ 16 * π * N ^ 2 * P ^ 4 := by gcongr
      _ ≤ (1 / 2) ^ 2 := by nlinarith
  have up := evalEqZero3 (β := 7 / 2) hν hLeTransEq_21 hR (by norm_num) (fun i => (hz i).2.2) hχ fin (x := ptSm) (fun i => by
    linarith [dist_triangle_right (ptSm i) (L.evalEq_14 (ν i) χ) (x i), (hx i).2.2.2, opTgt i]) h₀ r₀ (by norm_num) drop
  obtain ⟨ζ, hLow_2, low⟩ := finEqRk L (κ := 3 * τ) (ε := τ) hν hπ hLeTransEq_21 (by linarith) hE hi
    (fun i => ⟨(hx i).1, (hx i).2.1, (hx i).2.2.2⟩) (fun i => (hz i).1) hPointSubmodEq_5 h r hN (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; nlinarith) isSymm32 <|
    calc _ ≤ 4 * π * N ^ 2 * (2 * P) * ((2 * P) ^ 2 / 2 * P) := by gcongr
      _ = 16 * π * N ^ 2 * P ^ 4 := by ring
      _ ≤ τ ^ 2 := hε
  have close : dist (APF.RMA.box χ mvPolyAux_1018) ξ ^ 2 ≤ 8 * m + 20 := by
    have h₁ := h.2 _ (toRealDistinct hχ r₀ fin h₀.1).1
    have h₂ := h₀.2 ζ hLow_2
    nlinarith [sq_nonneg (dist ζ mvPolyAux_1018)]
  have fib := distLePow_14 hν hR hχ fin r₀ h₀.1 (mBound_10 h₀ hLeTransEq_21 fun i => (hz i).2.2) opTgt distLeMul2
    (fun i => (matE _ _).trans (matEqZero3 hi (hx i).1 (hx i).2.1 (submoduleMatrixEvalIdentity _)))
    ((matE _ _).trans (matEqZero3 hi n₀ f₀ (submoduleMatrixEvalIdentity _))) drop
  refine le_trans (pow_le_pow_left₀ dist_nonneg ?_ 2) (powLeAdd_21 hm close (fib.trans (by linarith)))
  have last : dist (APF.RMA.box (L.evalEq_14 c₀ χ) (L.evalEq_14 c₀ mvPolyAux_1018)) (APF.RMA.box x₀ (L.evalEq_14 c₀ mvPolyAux_1018)) ≤ 3 :=
    (distBd _ _ _ _).trans (by simpa using distLeMul2)
  linarith [dist_triangle4 (L.evalEq_14 c₀ ξ) (L.evalEq_14 c₀ (APF.RMA.box χ mvPolyAux_1018)) (APF.RMA.box (L.evalEq_14 c₀ χ) (L.evalEq_14 c₀ mvPolyAux_1018)) (APF.RMA.box x₀ (L.evalEq_14 c₀ mvPolyAux_1018)),
    L.distBound_40 c₀ ξ (APF.RMA.box χ mvPolyAux_1018), dist_comm ξ (APF.RMA.box χ mvPolyAux_1018)]
end APF.ResGeo.InjNat
end
end
/- P.M07549 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
theorem expBd2 {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) : winMass η ≤ η := by
  have pos : 0 < 1 - η / 4 := by linarith
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ pos]
  nlinarith
theorem lamBound_16 : ∀ᶠ s : Sc in subIff2, winMass s.srMem ≤ 1 / 100 ∧ (hiN s.srMem s.lam : ℝ) ≤ 2 * s.lam := by
  filter_upwards [evalEqDep 10, cLeLam 0] with s ht hl
  have h₀ : 0 ≤ s.srMem := sq_nonneg _
  have h₁ : s.srMem ≤ 1 / 100 :=
    calc s.srMem ≤ (10 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (inv_nonneg.2 (le_trans (by norm_num) ht))
          (inv_anti₀ (by norm_num) ht) 2
      _ = 1 / 100 := by norm_num
  refine ⟨(expBd2 h₀ (by linarith)).trans h₁, ?_⟩
  rw [hiN, Real.coe_toNNReal _ (by unfold hiEnd; positivity), hiEnd]
  nlinarith
theorem powBoundAux_123 {C₀ : ℕ} (h₀ : 10 ≤ C₀) {J : ℝ} (hJA : 1 ≤ J) (p : sm12 C₀ J) : J ^ 2 ≤ (p.1 : ℕ) :=
  (pow_le_pow_right₀ hJA (by omega)).trans p.2.1
open Classical in
theorem univLeAdd_3 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (m : ℕ) (c : K) :
    (Finset.univ.filter fun i : Fin (m + 1) => boxMod2 K i = c).card ≤ (m + 1) / p + 1 := by
  rw [← Finset.card_range ((m + 1) / p + 1)]
  refine Finset.card_le_card_of_injOn (fun i => ((i : ℕ) + 1) / p) (fun i _ => ?_) fun i hi j hj e => ?_
  · exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right i.2)))
  · have mod : (i : ℕ) + 1 ≡ j + 1 [MOD p] :=
      (CharP.natCast_eq_natCast K p).1 ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
    have : (i : ℕ) + 1 = j + 1 := by
      rw [← Nat.div_add_mod (i + 1) p, ← Nat.div_add_mod (j + 1) p, mod, show (i + 1) / p = (j + 1) / p from e]
    exact Fin.ext (by omega)
theorem subIffAlgClosure {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ p : sm12 C₀ s.J,
    UnivFilterH (boxMod2 (AlgebraicClosure (ZMod (p.1 : ℕ))) (m := s.boxSubmodZMod C₀)) s.J⁻¹ := by
  filter_upwards [cBd 2] with s hJA p c
  have pos : 0 < s.J := by linarith
  have hp : 2 * s.J ≤ (p.1 : ℕ) := le_trans (by nlinarith) (powBoundAux_123 h₀ (by linarith) p)
  have hm : 2 * s.J ≤ (s.boxSubmodZMod C₀ + 1 : ℕ) :=
    calc 2 * s.J ≤ s.J ^ 2 := by nlinarith
      _ ≤ s.J ^ (3 * C₀) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ _ := by exact_mod_cast (Nat.lt_floor_add_one _).le
  have card : ((((s.boxSubmodZMod C₀ + 1) / (p.1 : ℕ) + 1 : ℕ)) : ℝ) ≤ s.J⁻¹ * (s.boxSubmodZMod C₀ + 1 : ℕ) :=
    calc _ ≤ ((s.boxSubmodZMod C₀ + 1 : ℕ) : ℝ) / (p.1 : ℕ) + 1 := by rw [Nat.cast_succ]; gcongr; exact Nat.cast_div_le
      _ ≤ (s.boxSubmodZMod C₀ + 1 : ℕ) / (2 * s.J) + (s.boxSubmodZMod C₀ + 1 : ℕ) / (2 * s.J) := by
          gcongr
          exact (one_le_div (by positivity)).2 hm
      _ = _ := by field_simp; ring
  rw [Fintype.card_fin]
  exact le_trans (by exact_mod_cast univLeAdd_3 _ _ _ c) card
theorem logBound_57 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (k : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ k' ≤ k,
    100 * Real.log (s.logLeRk2 n C₀ k') ≤ s.t ^ 3 := by
  filter_upwards [mulLePow2 n (C₀ := C₀) (by omega), evalEqDep (100 * (k * ((n + 4) * C₀ + 21) + 2)), evalEqDep 1, cBd 1]
    with s ⟨_, hD, _⟩ ht h1 hJA k' hk
  have base : (1 : ℝ) ≤ s.algMap n C₀ := (one_le_pow₀ hJA).trans (Nat.le_ceil _)
  have hpowA : (1 : ℝ) ≤ (s.algMap n C₀ : ℝ) ^ k := one_le_pow₀ base
  have oneLeLog_6 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have : Real.log (s.logLeRk2 n C₀ k') ≤ (k * ((n + 4) * C₀ + 21) + 2) * s.t :=
    calc Real.log (s.logLeRk2 n C₀ k') ≤ Real.log (3 * (s.algMap n C₀ : ℝ) ^ k) := by
          refine Real.log_le_log (by exact_mod_cast Nat.succ_pos _) ?_
          rw [Sc.logLeRk2]
          push_cast
          linarith [pow_le_pow_right₀ base hk]
      _ = Real.log 3 + k * s.logSubIff n C₀ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Sc.logSubIff]
      _ ≤ 2 * s.t + k * (((n + 4) * C₀ + 21) * s.t) := by gcongr; linarith
      _ = _ := by ring
  calc _ ≤ 100 * (k * ((n + 4) * C₀ + 21) + 2) * s.t := by linarith
    _ ≤ s.t * s.t := by gcongr
    _ ≤ s.t ^ 3 := by rw [← sq]; exact pow_le_pow_right₀ h1 (by norm_num)
theorem logBound_50 (n C₀ : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ p : sm12 C₀ s.J, Real.log (((p.1 : ℕ) ^ n : ℕ)) ≤ s.J := by
  filter_upwards [evalE9 (n * (C₀ + 1)) 1, lamBd2] with s hl ⟨ht, _, hJA⟩ p
  have hEqAux_41 : 2 ≤ s.J := by linarith
  have : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * s.t :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) := by
          refine Real.log_le_log (by exact_mod_cast p.1.2.pos) (p.2.2.trans ?_)
          rw [pow_succ']
          gcongr
      _ = (C₀ + 1) * s.t := by rw [Real.log_pow, Sc.t]; push_cast; ring
  rw [Nat.cast_pow, Real.log_pow]
  calc _ ≤ n * ((C₀ + 1) * s.t) := by gcongr
    _ ≤ s.J := by linarith
theorem addLePow_8 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ k,
    ((s.boxSubmodZMod C₀ + 1 : ℕ) * (s.logLeRk2 n C₀ k : ℝ)) / s.logLeRk2 n C₀ (k + 1) ≤ s.J⁻¹ ^ 4 := by
  filter_upwards [mulLePow2 n (C₀ := C₀) (by omega), cBd 1] with s ⟨_, _, hb⟩ hJA k
  have one : 1 ≤ s.J ^ C₀ := one_le_pow₀ hJA
  have base : (1 : ℝ) ≤ s.algMap n C₀ := (one_le_pow₀ hJA).trans (Nat.le_ceil _)
  have hpowA : (1 : ℝ) ≤ (s.algMap n C₀ : ℝ) ^ k := one_le_pow₀ base
  have nodes : ((s.boxSubmodZMod C₀ + 1 : ℕ) : ℝ) ≤ 2 * (s.J ^ C₀) ^ 3 := by
    have : (s.boxSubmodZMod C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
    rw [pow_mul'] at this
    push_cast
    linarith [one_le_pow₀ (n := 3) one]
  have facBd : 6 * (s.J ^ C₀) ^ 3 * s.J ^ 4 ≤ s.algMap n C₀ :=
    calc _ ≤ (2 * s.J ^ C₀) ^ 3 * s.J ^ 4 := by gcongr; nlinarith [one_le_pow₀ (n := 3) one]
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by gcongr <;> linarith
      _ ≤ _ := hb
  rw [inv_pow, ← one_div, div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos _) (by positivity), one_mul]
  simp only [Sc.logLeRk2, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat] at nodes ⊢
  calc _ ≤ 2 * (s.J ^ C₀) ^ 3 * (3 * (s.algMap n C₀ : ℝ) ^ k) * s.J ^ 4 := by gcongr; linarith
    _ = (s.algMap n C₀ : ℝ) ^ k * (6 * (s.J ^ C₀) ^ 3 * s.J ^ 4) := by ring
    _ ≤ (s.algMap n C₀ : ℝ) ^ k * s.algMap n C₀ := by gcongr
    _ ≤ _ := by rw [pow_succ]; linarith
set_option maxRecDepth 4096 in
theorem powLeMul_2 : ∀ᶠ s : Sc in subIff2, (s.polyMvP 16 : ℝ) = s.tiA 16 ∧ s.tiA 16 * s.lam ^ 4 ≤ 1 ∧ s.tiA 16 ≤ 1 ∧ s.tiA 17 ≤ 1 / 2 ∧
    ∀ r : ℕ, r * s.tiA 16 ≤ s.lam ^ 4 → 80 * (r : ℝ) ^ 3 * s.J⁻¹ ≤ 1 ∧ 9 * √r * s.tiA 16 ≤ 1 / 2 := by
  filter_upwards [cLeLam 1, lamBd 80 60, lamBd4 324 4 11, lamBd4 2 0 16] with s hl hJA h₁ h₂
  have pos : 0 < s.lam := by linarith
  have hLtOfLtOfLeEq_17 : 0 < s.J := lt_of_lt_of_le (by positivity) hJA
  have hUnfoldEq_5 : ∀ c, 0 < s.tiA c := fun c => by unfold Sc.tiA; positivity
  have ti₁ : ∀ c, s.tiA c ≤ 1 := fun c => pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hl)
  have small : s.tiA 16 * s.lam ^ 4 ≤ 1 / 324 := by linarith [ti₁ 11]
  refine ⟨Real.coe_toNNReal _ (hUnfoldEq_5 16).le, by linarith, ti₁ 16, by linarith [ti₁ 16], fun r hr => ⟨?_, ?_⟩⟩
  · have steps : (r : ℝ) ≤ s.lam ^ 20 := by
      rw [Sc.tiA, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hr
      exact hr.trans_eq (by ring)
    calc _ ≤ 80 * (s.lam ^ 20) ^ 3 * (80 * s.lam ^ 60)⁻¹ := by gcongr
      _ = 1 := by field_simp
  · refine (abs_le_of_sq_le_sq' ?_ (by norm_num)).2
    rw [mul_pow, mul_pow, Real.sq_sqrt r.cast_nonneg]
    nlinarith [mul_le_mul_of_nonneg_right hr (hUnfoldEq_5 16).le]
theorem lamBound_23 (a : ℕ) : ∀ᶠ s : Sc in subIff2, 3 + 20 * √(2 * s.t ^ 2 * s.lam + 1) ≤ s.erA a * s.lam := by
  filter_upwards [evalE9 (43 ^ 2) (2 * (a + 1)), lamBd2] with s h ⟨ht, hl, _⟩
  have root : 43 * s.t ^ (a + 1) ≤ √s.lam := Real.le_sqrt_of_sq_le (by rw [mul_pow, ← pow_mul']; exact h)
  have one : 1 ≤ s.t * √s.lam := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.2 (by linarith))
  have sq : (s.t * √s.lam) ^ 2 = s.t ^ 2 * s.lam := by rw [mul_pow, Real.sq_sqrt (by linarith)]
  have main : √(2 * s.t ^ 2 * s.lam + 1) ≤ 2 * (s.t * √s.lam) := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [Sc.erA, inv_pow, le_inv_mul_iff₀ (by positivity)]
  calc _ ≤ s.t ^ a * (43 * (s.t * √s.lam)) := by gcongr; linarith
    _ = 43 * s.t ^ (a + 1) * √s.lam := by ring
    _ ≤ √s.lam * √s.lam := by gcongr
    _ = s.lam := Real.mul_self_sqrt (by linarith)
end APF.ResGeo.InjNat
end
end
/- P.M41727 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
namespace sm6
variable {α β γ : Type}
section ihA4
variable {L : Type*} [Lattice L] (f : α → L)
theorem ForAllA.evalBd2 {S : Set L} (hs : ∀ x ∈ S, ∀ y ∈ S, x ⊔ y ∈ S) (hi : ∀ x ∈ S, ∀ y ∈ S, x ⊓ y ∈ S) {x : sm6 α}
    (hx : x.ForAllA fun a => f a ∈ S) : x.eval f ∈ S := by
  induction x with
  | atom a => exact hx
  | sup x y ih ih' => exact hs _ (ih hx.1) _ (ih' hx.2)
  | inf x y ih ih' => exact hi _ (ih hx.1) _ (ih' hx.2)
theorem submodEq_52 (g : α → sm6 β) (x₀ : sm6 α) (l : List (sm6 α)) :
    (sm118 x₀ l).accCard g = sm118 (x₀.accCard g) (l.map (accCard g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (inf _) ih
end ihA4
end sm6
abbrev InrD (n : ℕ) := Option (Fin 6 × Fin n)
def InrD.submatId {n : ℕ} : InrD n → Fin 7
  | none => 6
  | some q => q.1.castSucc
def InrD.matDep {n : ℕ} : InrD n → ℕ
  | none => 0
  | some q => q.2
abbrev mat2 (n : ℕ) := InrD n × Bool
abbrev sm3 (n : ℕ) := mat2 n × Fin n → ℝ≥0
def rkE {A M : Type} [SMul A M] [Add M] {n : ℕ} (y : Pt A) (E : mat2 n → M) : mat2 n → M
  | (β, false) => E (β, false) + y β.submatId • E (β, true)
  | (β, true) => E (β, true)
def wt {n : ℕ} (s t : InrD n → ℝ≥0) : sm3 n := fun q =>
  if (q.2 : ℕ) = q.1.1.matDep then (if q.1.2 then t q.1.1 else s q.1.1) else 0
def sgEval (n : ℕ) (T : Finset (Fin 7)) : ℕ := (Finset.univ.filter fun β : InrD n => β.submatId ∈ T).card
structure DepTight (V : Type) (n : ℕ) where
  y : V
  s : InrD n → ℝ≥0
  t : InrD n → ℝ≥0
  β : ℝ
def DepTight.map {V V' : Type} {n : ℕ} (f : V → V') (x : DepTight V n) : DepTight V' n := ⟨f x.y, x.s, x.t, x.β⟩
def DepTight.ElimInr2 {V : Type} {n : ℕ} (x : DepTight V n) : Prop := x.s ≠ 0 ∨ x.t ≠ 0
def prodGt2 {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} (ζ : Ultralimits.BotCases W n)
    (E : mat2 n → Ultralimits.MSS → ZMod (p ^ n)) (σ : ℝ) (x : DepTight (Pt (ZMod (p ^ n))) n) : W.M.Sub Unit :=
  (ζ (rkE x.y E) (wt x.s x.t)).step (x.β * σ)
inductive IhCases (V : Type)
  | t (z : V) (T : Finset (Fin 7)) (θ : ℝ)
  | c (ω : Fin 7 → ℝ≥0) (γ : ℝ)
def IhCases.map {V V' : Type} (f : V → V') : IhCases V → IhCases V'
  | .t z T θ => .t (f z) T θ
  | .c ω γ => .c ω γ
def IhCases.SrLam {V : Type} : IhCases V → Prop
  | .t _ T θ => T.Nonempty ∧ 0 ≤ θ
  | .c ω γ => (∀ l, ω l ≤ 1) ∧ (∃ l, 1 / 2 ≤ ω l) ∧ 0 ≤ γ
namespace UFRep
variable (s : UFRep) (n : ℕ) {V : Type} [Zero V]
def intE (β : InrD n) (α : ℝ) : DepTight V n := ⟨0, Pi.single β 1, Pi.single β 1, α⟩
def evRange (ω : Fin 7 → ℝ≥0) (γ : ℝ) : DepTight V n := ⟨0, 0, fun β => ω β.submatId, γ * s.N⟩
def opTgt (z : V) (T : Finset (Fin 7)) (θ : ℝ) : DepTight V n :=
  ⟨z, fun β => if β.submatId ∈ T then 1 else 0, 0, sgEval n T * s.A - θ * s.N⟩
def M : sm6 (DepTight V n) :=
  .sm118 (.atom (intE n none s.A)) ((Finset.univ : Finset (InrD n)).toList.map fun β =>
    .atom (intE n β s.A) ⊓ .atom ⟨0, 0, Pi.single β 1, 0⟩)
def psIdl : sm6 (DepTight V n) :=
  s.M n ⊓ .sm45 (.atom (s.evRange n 1 1)) ((Finset.univ : Finset (InrD n)).toList.map fun β =>
    .atom (intE n β (s.A + s.ε * s.N)))
def S : IhCases V → sm6 (DepTight V n)
  | .t z T θ => (s.M n ⊓ .atom (s.opTgt n z T θ)) ⊔ s.psIdl n
  | .c ω γ => (s.M n ⊓ .atom (s.evRange n ω γ)) ⊔ s.psIdl n
end UFRep
end APF.PPM
end
end
/- P.M57832 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open Ultralimits
abbrev primeSubmod := ∀ (p : ℕ) [Fact p.Prime] (n : ℕ), ℝ →
  sm6 (IhCases (Pt (ZMod (p ^ n)))) → sm6 (IhCases (Pt (ZMod (p ^ n)))) → ℝ
abbrev mat7 := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (n : ℕ), BotCases W n → ℝ → Prop
def ackMem : Finset (Fin 7) := {0, 1, 4, 5, 6}
def univToList_2 {A : Type} [CommRing A] (v : Fin 3) (z : Fin 2 → A) : Pt A :=
  ![z 0, z 1, z 0, z 1, 0, 0, ![z 0, z 1, z 0 + z 1] v]
def normLePow (d B : ℕ) : List (Fin d → ℤ) :=
  (Finset.univ : Finset (Fin d → Fin (B + 1))).toList.map fun z i => ((z i : ℕ) : ℤ)
def up (A : Type) [IntCast A] (x : sm6 (IhCases (Pt ℤ))) : sm6 (IhCases (Pt A)) :=
  x.map (IhCases.map fun z l => (z l : A))
structure FrameElim where
  n : ℕ
  r₀ : ℕ
  B : ℕ
  θ : ℝ
  g : ℕ → ℝ
  hZeroGe : ℝ≥0
  signType3 : ℝ≥0
  γ₁ : ℝ
  g₂ : ℝ
  γ₂ : ℝ
  primrecGtUnpair2 : ℝ
namespace FrameElim
variable (c : FrameElim)
def expEq_19 : Fin 7 → ℝ≥0 := ![0, 0, 0, 0, 1, 1, 1]
def w₁ : Fin 7 → ℝ≥0 := ![c.hZeroGe, c.signType3, 0, 0, 0, 0, 0]
def w₂ : Fin 7 → ℝ≥0 := ![c.hZeroGe, c.signType3, c.hZeroGe, c.signType3, 0, 0, 0]
def h {V : Type} : sm6 (IhCases V) := .atom (.c expEq_19 c.θ)
def o (γ : ℝ) : sm6 (IhCases (Pt ℤ)) := .atom (.t 0 {6} γ)
def a (v : Fin 3) (e : ℕ) : sm6 (IhCases (Pt ℤ)) :=
  .sm45 (.atom (.t (sig v e 0) ackMem (5 * c.θ))) ((normLePow 3 c.B).map fun z => .atom (.t (sig v e z) ackMem (5 * c.θ)))
def d (v : Fin 3) : sm6 (IhCases (Pt ℤ)) :=
  .sm45 (.atom (.t (univToList_2 v 0) Finset.univ (3 * c.θ)))
    ((normLePow 2 c.B).map fun z => .atom (.t (univToList_2 v z) Finset.univ (3 * c.θ)))
open Classical in
def types : Finset (Fin 3 × ℕ) := (Finset.univ ×ˢ Finset.Icc 1 (c.r₀ ^ 2)).filter fun q => 0 < c.g q.2
def k₁ : sm6 (IhCases (Pt ℤ)) :=
  .sm45 (c.h ⊔ .atom (.c c.w₁ c.γ₁)) (c.types.toList.map fun q => c.a q.1 q.2 ⊓ o (c.g q.2 + 4 * c.θ))
def k₂ : sm6 (IhCases (Pt ℤ)) :=
  .sm45 (c.h ⊔ .atom (.c c.w₂ c.γ₂)) ([1, 2].map fun v => c.k₁ ⊓ c.d v ⊓ o (c.g₂ + 2 * c.θ))
structure DualDualConeCondFreeRingData (D : primeSubmod) (p : ℕ) [Fact p.Prime] (N : ℝ) : Prop where
  free : ∀ (z z' : Pt (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, z l = z' l) → 0 ≤ θ' →
    D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T θ')) = 0
  zMod_182 : ∀ (z z' : Pt (ZMod (p ^ c.n))) (T T' : Finset (Fin 7)) θ', T ⊆ T' → (∀ l ∈ T, (l : ℕ) < 4 → z l = z' l) →
    0 ≤ θ' → D p c.n N (.atom (.t z T' θ')) (.atom (.t z' T (θ' + c.θ)) ⊔ c.h) = 0
  hAtomEqZero : ∀ q ∈ c.types, ∀ z, D p c.n N (.atom (.t (sig q.1 q.2 z) ackMem (4 * c.θ))) (up _ (c.a q.1 q.2)) = 0
  hAtomEqZero_2 : ∀ v z, D p c.n N (.atom (.t (univToList_2 v z) Finset.univ (2 * c.θ))) (up _ (c.d v)) = 0
  zModIsUnit_2 : ∀ x y : ZMod (p ^ c.n), IsUnit y → IsUnit (x + y) →
    c.primrecGtUnpair2 ≤ D p c.n N (.atom (.t ![x, y, x, y, 0, 0, 0] Finset.univ c.θ)) (up _ c.k₂)
end FrameElim
def SignTypeCond_3 (D : primeSubmod) : Prop :=
  ∃ C : ℝ, ∀ (r₀ : ℕ) (L : ℝ) (hZeroGe signType3 : ℝ≥0), 1 ≤ r₀ → hZeroGe ≤ 3 / 5 → 1 / 2 ≤ signType3 → signType3 ≤ 3 / 5 →
    ∃ (c : FrameElim) (T Λ N₀ P₀ : ℝ), c.r₀ = r₀ ∧ c.hZeroGe = hZeroGe ∧ c.signType3 = signType3 ∧ 0 < c.n ∧ 0 < T ∧ L ≤ Λ ∧ 0 < c.θ ∧ 0 < c.primrecGtUnpair2 ∧
      (∀ e : ℕ, 1 ≤ e → e ≤ r₀ ^ 2 → T * ((e - 1) * Λ - C * e) ≤ c.g e) ∧
      0 ≤ c.γ₁ ∧ c.γ₁ ≤ T * ((hZeroGe + signType3) * Λ + C) ∧ 0 ≤ c.γ₂ ∧ c.γ₂ < c.g₂ ∧
      ∀ (p : ℕ) [Fact p.Prime] (N : ℝ), P₀ ≤ p → N₀ ≤ N → N ^ 3 ≤ p → c.DualDualConeCondFreeRingData D p N
def SubmodForAllDataCond_2 (X : mat7) (D : primeSubmod) : Prop :=
  ∀ (n : ℕ) {V : Type} (𝒲 : List (sm6 (IhCases V) × sm6 (IhCases V))) (η : ℝ), 0 < n →
    (∀ q ∈ 𝒲, q.1.ForAllA IhCases.SrLam ∧ q.2.ForAllA IhCases.SrLam) → 0 < η →
    ∃ (s : UFRep) (v₀ σ₀ : ℝ), 0 < v₀ ∧ ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : BotCases W n) (σ : ℝ)
      (E : mat2 n → MSS → ZMod (p ^ n)) (y : V → Pt (ZMod (p ^ n))),
      X p W n ζ (σ ^ 2) → LocU (fun ω α => E α ω) → σ₀ ≤ σ → σ ^ 3 ≤ p →
      let val := fun x : sm6 (DepTight (Pt (ZMod (p ^ n))) n) => x.eval (prodGt2 ζ E σ)
      let primesAux_25 := RLat.rel (val (s.M n)) (val (s.psIdl n))
      v₀ ≤ primesAux_25 ∧ ∀ q ∈ 𝒲,
        |RLat.rel (val ((q.1.map (IhCases.map y)).accCard (s.S n))) (val ((q.2.map (IhCases.map y)).accCard (s.S n))) -
          primesAux_25 * D p n (s.N * σ) (q.1.map (IhCases.map y)) (q.2.map (IhCases.map y))| ≤ η * primesAux_25
def IntLog (R : UFTopUnif) (τ : Fin 7 → ℝ≥0) (x : Pt unifOnA) : Prop :=
  ∀ l, R.FilterExp2 (x l) ∧ R.logLeRk2 (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l
def rkBd (i m : ℕ) (x : Pt unifOnA) : Pt (ZMod m) := fun l => (x l i : ZMod m)
structure PadicFrobenius (X : mat7) (R : UFTopUnif) (τ : Fin 7 → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : CRL 𝔏]
  val : DepTight (Pt unifOnA) R.n → 𝔏
  Tight : Pt unifOnA → Set 𝔏
  ixA : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, IntLog R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : InrD R.n → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  valuationPrimesMembership : ∀ x : DepTight (Pt unifOnA) R.n, IntLog R τ x.y → x.ElimInr2 → val x ∈ Tight x.y
  hTightMembership_2 : ∀ z, IntLog R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  hTightMembership : ∀ z, IntLog R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  valuationPrimesEq : ∀ y : Pt ℤ, Tight (fun l => (y l : unifOnA)) = Tight 0
  finBd2 : ∀ u g S S', (valSr.fin u).SrLam R → 0 ≤ g → ixA u g S S' ≤ (valSr.fin u).depth R * g * RLat.rel S S'
  addBd25 : ∀ u g S S' S'', (valSr.fin u).SrLam R → 0 ≤ g → ixA u g S S'' ≤ ixA u g S S' + ixA u g S' S''
  valLeAdd2 : ∀ u g z S', (valSr.fin u).SrLam R → 0 ≤ g → IntLog R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    ixA u g (S₁ ⊔ S₂) S' ≤ ixA u g S₁ S' + ixA u g S₂ S'
  valLeAdd : ∀ u g z S, (valSr.fin u).SrLam R → 0 ≤ g → IntLog R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    ixA u g S (S₁ ⊓ S₂) ≤ ixA u g S S₁ + ixA u g S S₂
  con : ∀ u g z s β, (valSr.fin u).SrLam R → 0 < (valSr.fin u).depth R → 2 * (valSr.fin u).depth R < τ 6 → 0 ≤ g → IntLog R τ z →
    z 6 = coeffEqSupp u → (∀ b, s b = if InrD.submatId b = 6 then 1 else 0) → ixA u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  finLeSum : ∀ {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ) z (ω : Fin 7 → ℝ≥0) (γ : ℝ) S K,
    (∀ f, (valSr.fin (u f)).SrLam R ∧ 0 ≤ g f) → Pairwise (fun f f' => (valSr.fin (u f)).LinearIndependentCond_2 R (.fin (u f'))) →
    IntLog R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z → K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω β.submatId, 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω β.submatId, γ⟩ ≤ K →
    (∑ f, (valSr.fin (u f)).depth R * g f - γ) * RLat.rel S K ≤ ∑ f, ixA (u f) (g f) S K
  W : ∀ P : Nat.Primes, ResGeo.ResGG P
  ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, mat2 R.n → MSS → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.filterPrimes, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ LocU fun ω α => E p α ω
  facBd : Tendsto σ R.filterPrimes atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.filterPrimes, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : sm6 (DepTight (Pt unifOnA) R.n), x.ForAllA (fun a => IntLog R τ a.y ∧ a.ElimInr2) →
    x'.ForAllA (fun a => IntLog R τ a.y ∧ a.ElimInr2) →
    Tendsto (fun p : ℕ × Nat.Primes => RLat.rel ((x.map (DepTight.map (rkBd p.1 _))).eval (prodGt2 (ζ p) (E p) (σ p)))
      ((x'.map (DepTight.map (rkBd p.1 _))).eval (prodGt2 (ζ p) (E p) (σ p)))) R.filterPrimes (𝓝 (RLat.rel (x.eval val) (x'.eval val)))
private abbrev fieldProjectionType57832 {T : Sort*} (_ : T) := T
instance fieldProjection57832Aux1Part0 : fieldProjectionType57832 @PadicFrobenius.rk := @PadicFrobenius.rk
def TightCond (X : mat7) : Prop :=
  ∀ (R : UFTopUnif) (τ : Fin 7 → ℝ≥0), 0 < R.n → (∀ l, 0 < τ l ∧ τ l < 2 ∧ ∃ q : ℚ, (τ l : ℝ) = q) → Nonempty (PadicFrobenius X R τ)
end APF.PPM
end
end
/- P.M61107 -/
section
namespace APF.PPM
def matrixAux_219 : mat7 := fun _ _ _ _ _ ζ κ => ValMvP ζ κ
end APF.PPM
end
/- P.M66472 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
open RMA APF.ResGeo
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {κ : ℝ}
private def elimInr_62 (n : ℕ) : InrD n → PPM.WCP.inrE (PPM.WCP.depAux_17 n)
  | none => PPM.WCP.elimInr_5 n
  | some q => PPM.WCP.elimInr_10 q
private theorem elimInrEqSubmatrixEq (β : InrD n) : (elimInr_62 n β).1 = (β.submatId, β.matDep) := by cases β <;> rfl
private theorem bijectiveElimInr (n : ℕ) : Function.Bijective (elimInr_62 n) := by
  constructor
  · intro β β' h
    have h' : (β.submatId, β.matDep) = (β'.submatId, β'.matDep) := by rw [← elimInrEqSubmatrixEq, ← elimInrEqSubmatrixEq, h]
    obtain ⟨hl, hj⟩ := Prod.mk.inj h'
    rcases β with _ | ⟨l, j⟩ <;> rcases β' with _ | ⟨l', j'⟩
    · rfl
    · exact absurd hl.symm (Fin.castSucc_lt_last l').ne
    · exact absurd hl (Fin.castSucc_lt_last l).ne
    · exact congrArg some (Prod.ext (Fin.castSucc_injective _ hl) (Fin.ext hj))
  · rintro ⟨⟨l, j⟩, hj⟩
    induction l using Fin.lastCases with
    | last =>
      have : j = 0 := by simpa [PPM.WCP.depAux_17] using hj
      subst this
      exact ⟨none, rfl⟩
    | cast l =>
      have hl : l.castSucc ≠ (6 : Fin 7) := (Fin.castSucc_lt_last l).ne
      exact ⟨some (l, ⟨j, by simpa [PPM.WCP.depAux_17, hl] using hj⟩), rfl⟩
theorem isLeftIff (n : ℕ) : ∃ e : PPM.WCP.inrE (PPM.WCP.depAux_17 n) ≃ InrD n, ∀ β, (e β).submatId = β.1.1 ∧ (e β).matDep = β.1.2 := by
  refine ⟨(Equiv.ofBijective _ (bijectiveElimInr n)).symm, fun β => ?_⟩
  obtain ⟨β, rfl⟩ := (bijectiveElimInr n).2 β
  rw [Equiv.ofBijective_symm_apply_apply, elimInrEqSubmatrixEq]
  exact ⟨rfl, rfl⟩
def comapMap2 (n : ℕ) : PPM.WCP.inrE (PPM.WCP.depAux_17 n) ≃ InrD n := (isLeftIff n).choose
theorem eqvAux_18 (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) : (comapMap2 n β).submatId = β.1.1 := ((isLeftIff n).choose_spec β).1
theorem matrixDepEq_5 (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) : (comapMap2 n β).matDep = β.1.2 := ((isLeftIff n).choose_spec β).2
def elimInrSubmod (E : mat2 n → MSS → ZMod (p ^ n)) : PPM.WCP.inrE (PPM.WCP.depAux_17 n) × Bool → MSS → ZMod (p ^ n) :=
  fun q => E (comapMap2 n q.1, q.2)
private def elimInrMatrix (n : ℕ) : PPM.WCP.inrE (PPM.WCP.depAux_17 n) × Bool ≃ mat2 n := (comapMap2 n).prodCongr (Equiv.refl Bool)
omit [Fact p.Prime] in
private theorem arrowCongrEquivGt {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (i : τ ≃ σ)
    {E : σ → MSS → ZMod (p ^ n)} (h : LocU fun ω α => E α ω) : LocU fun ω α => E (i α) ω :=
  h.comp (uniqueSymmApply (i.symm.arrowCongr (Equiv.refl _)))
omit [Fact p.Prime] in
theorem elimInrFIffGt {E : mat2 n → MSS → ZMod (p ^ n)} (h : LocU fun ω α => E α ω) : LocU fun ω α => elimInrSubmod E α ω :=
  arrowCongrEquivGt (elimInrMatrix n) h
theorem fIffLtN (hn : 0 < n) (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) : fIff _ β < n := by
  refine β.2.trans_le ?_
  unfold PPM.WCP.depAux_17
  split_ifs
  exacts [hn, le_rfl]
theorem subLeRexp (hn : 0 < n) (l : Fin 7) : ∃ β : PPM.WCP.inrE (PPM.WCP.depAux_17 n), β.1.1 = l := by
  refine ⟨⟨(l, 0), ?_⟩, rfl⟩
  unfold PPM.WCP.depAux_17
  split_ifs
  exacts [one_pos, hn]
theorem memFilterMemUniv (hn : 0 < n) {T : Finset (Fin 7)} (h : T.Nonempty) : (evalEqZero3 (PPM.WCP.depAux_17 n) T).Nonempty := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨β, rfl⟩ := subLeRexp hn l
  exact ⟨β, Finset.mem_filter.2 ⟨Finset.mem_univ β, hl⟩⟩
private theorem depE3 (T : Finset (Fin 7)) : sgEval n T = (evalEqZero3 (PPM.WCP.depAux_17 n) T).card :=
  (Finset.card_equiv (comapMap2 n) fun β => by simp [evalEqZero3, eqvAux_18]).symm
section Finite
variable {Ω L B : Type} [MeasurableSpace Ω] [CRL L] (C : MsSpaceCell Ω L) {F : B → Set Ω}
private theorem cellEqInf (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋂ β ∈ t, F β) = t.inf fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.hCellEqTop
  | insert β t _ ih =>
    rw [Finset.set_biInter_insert, C.hCellE _ _ (hF β) (t.measurableSet_biInter fun β _ => hF β), ih,
      Finset.inf_insert]
private theorem cellEqSup (hF : ∀ β, MeasurableSet (F β)) (t : Finset B) :
    C.cell (⋃ β ∈ t, F β) = t.sup fun β => C.cell (F β) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using C.cellEqBot
  | insert β t _ ih =>
    rw [Finset.set_biUnion_insert, C.hCell2 _ _ (hF β) (t.measurableSet_biUnion fun β _ => hF β), ih,
      Finset.sup_insert]
variable [Fintype B]
private theorem cellIff5 (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    S ≤ C.cell {ω | ∀ β, ω ∈ F β} ↔ ∀ β, S ≤ C.cell (F β) := by
  have e : {ω | ∀ β, ω ∈ F β} = ⋂ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cellEqInf C hF]
  simp
private theorem cellIff4 (hF : ∀ β, MeasurableSet (F β)) {S : L} :
    C.cell {ω | ∃ β, ω ∈ F β} ≤ S ↔ ∀ β, C.cell (F β) ≤ S := by
  have e : {ω | ∃ β, ω ∈ F β} = ⋃ β ∈ Finset.univ, F β := by ext ω; simp
  rw [e, cellEqSup C hF]
  simp
end Finite
section SubgroupCoreConditionCondition
variable (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) (ω : srA (PPM.WCP.inrE (PPM.WCP.depAux_17 n)))
private theorem singleEq_101 : (Pi.single (comapMap2 n β) 1 : InrD n → ℝ≥0) ∘ comapMap2 n = Pi.single β 1 := by
  ext β'
  simp [Pi.single_apply]
private theorem single37 : degNeEval (Pi.single β 1) (Pi.single β 1) ω = morGt ω β := by
  simp [degNeEval, morGt, Pi.single_apply, apply_ite NNReal.toReal, Finset.sum_add_distrib]
private theorem single35 : degNeEval 0 (Pi.single β 1) ω = (ω β).2 := by
  simp [degNeEval, Pi.single_apply, apply_ite NNReal.toReal]
private theorem mvPolyEqSum_4 : degNeEval 0 1 ω = ∑ β, (ω β).2 := by
  simp [degNeEval]
end SubgroupCoreConditionCondition
variable {E : mat2 n → MSS → ZMod (p ^ n)} (d : CardSubMemH ζ κ (fIff (PPM.WCP.depAux_17 n)) (elimInrSubmod E)) (σ : ℝ)
omit [Fact p.Prime] in
private theorem finrankEqEq_16 (y : Pt (ZMod (p ^ n))) (E : mat2 n → MSS → ZMod (p ^ n)) :
    rkE y E ∘ elimInrMatrix n = smZMod57 (fun β => ((y β.1.1).val : ℤ)) (elimInrSubmod E) := by
  funext ⟨β, b⟩
  cases b
  · simp [elimInrMatrix, rkE, smZMod57, elimInrSubmod, eqvAux_18]
  · rfl
include d in
theorem mul166 (x : DepTight (Pt (ZMod (p ^ n))) n) : prodGt2 ζ E σ x =
    d.midMem.Y (fun β => ((x.y β.1.1).val : ℤ)) (x.s ∘ comapMap2 n) (x.t ∘ comapMap2 n) (x.β * σ) := by
  obtain ⟨κ₁, l, hζ⟩ := d.ex.zeta
  have valE2 : LocU fun ω α => rkE x.y E α ω := by
    have h := arrowCongrEquivGt (elimInrMatrix n).symm (d.smModGt8 fun β => ((x.y β.1.1).val : ℤ))
    simpa only [← finrankEqEq_16, Function.comp_apply, Equiv.apply_symm_apply] using h
  have sub := hζ.sub (rkE x.y E) (elimInrMatrix n).toEmbedding (wt x.s x.t) valE2
    fun q hq => absurd ((elimInrMatrix n).surjective q.1) hq
  have weights : (fun q : (PPM.WCP.inrE (PPM.WCP.depAux_17 n) × Bool) × Fin n => wt x.s x.t (elimInrMatrix n q.1, q.2)) =
      smZMod56 n (fIff _) (x.s ∘ comapMap2 n) (x.t ∘ comapMap2 n) := by
    funext q
    simp [wt, smZMod56, elimInrMatrix, matrixDepEq_5]
  rw [Equiv.coe_toEmbedding, finrankEqEq_16, weights] at sub
  exact congrArg (fun y : W.M.F => y.step (x.β * σ)) sub
private theorem cell3 (s t : InrD n → ℝ≥0) (c : ℝ) :
    prodGt2 ζ E σ ⟨0, s, t, c⟩ = d.midMem.C.cell {ω | c * σ ≤ degNeEval (s ∘ comapMap2 n) (t ∘ comapMap2 n) ω} := by
  rw [mul166 d, ← d.midMem.one7]
  simp only [Pi.zero_apply, ZMod.val_zero, Nat.cast_zero]
  rfl
private theorem intEqCell (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) (α : ℝ) :
    prodGt2 ζ E σ (UFRep.intE n (comapMap2 n β) α) = d.midMem.C.cell {ω | α * σ ≤ morGt ω β} := by
  simp only [UFRep.intE, cell3 d, singleEq_101, single37]
private theorem singleEqCell (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) :
    prodGt2 ζ E σ ⟨0, 0, Pi.single (comapMap2 n β) 1, 0⟩ = d.midMem.C.cell {ω | 0 ≤ (ω β).2} := by
  simp only [cell3 d, singleEq_101, Pi.zero_comp, single35, zero_mul]
private theorem msSetBd3 (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) (a : ℝ) : MeasurableSet {ω : srA _ | a ≤ morGt ω β} :=
  measurableSet_le measurable_const ((measurable_pi_apply β).comp msMorGt)
private theorem msSetBd4 (β : PPM.WCP.inrE (PPM.WCP.depAux_17 n)) : MeasurableSet {ω : srA _ | 0 ≤ (ω β).2} :=
  measurableSet_le measurable_const (by fun_prop)
variable {σ} {s : UFRep} {P : BindD} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
include hA in
theorem dep25 : (s.M n).eval (prodGt2 ζ E σ) = d.midMem.M P := by
  refine eq_of_forall_le_iff fun S => ?_
  have cell := cellIff5 d.midMem.C (S := S) fun β => (msSetBd3 (n := n) β P.A).inter (msSetBd4 β)
  simp only [d.midMem.C.hCellE _ _ (msSetBd3 _ _) (msSetBd4 _), le_inf_iff] at cell
  refine Iff.trans ?_ cell.symm
  simp only [UFRep.M, sm6.smIffEval2, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const,
    sm6.eval20, sm6.atomE, le_inf_iff, (comapMap2 n).forall_congr_right.symm, intEqCell d, singleEqCell d, hA]
  refine and_iff_right_of_imp fun h => ?_
  rw [← (comapMap2 n).apply_symm_apply none, intEqCell d]
  exact (h _).1
include hA hN hΔ
theorem dep24 : (s.psIdl n).eval (prodGt2 ζ E σ) = d.midMem.psIdl P := by
  have hMsSetEqBy : MeasurableSet {ω : srA (PPM.WCP.inrE (PPM.WCP.depAux_17 n)) | ∃ β, P.A + P.Δ ≤ morGt ω β} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun β => msSetBd3 β _
  have hMsSet3 : MeasurableSet {ω : srA (PPM.WCP.inrE (PPM.WCP.depAux_17 n)) | P.N ≤ ∑ β, (ω β).2} :=
    measurableSet_le measurable_const (by fun_prop)
  have cut : prodGt2 ζ E σ (s.evRange n 1 1) = d.midMem.C.cell {ω | P.N ≤ ∑ β, (ω β).2} := by
    simp only [UFRep.evRange, cell3 d, ← mvPolyEqSum_4, one_mul, hN]
    rfl
  have scale : (s.A + s.ε * s.N) * σ = P.A + P.Δ := by rw [hΔ, hA, hN]; ring
  rw [UFRep.psIdl, sm6.eval20, dep25 d hA, MatZeroLocus.psIdl, BindD.sr50, d.midMem.C.hCellE _ _ P.msSetSr (hMsSetEqBy.union hMsSet3),
    d.midMem.C.hCell2 _ _ hMsSetEqBy hMsSet3]
  refine congrArg _ (eq_of_forall_ge_iff fun S => ?_)
  rw [sup_le_iff, and_comm]
  refine Iff.trans ?_ (and_congr_right' (cellIff4 d.midMem.C fun β => msSetBd3 (n := n) β (P.A + P.Δ)).symm)
  simp only [sm6.smIffEval, List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, sm6.atomE,
    (comapMap2 n).forall_congr_right.symm, intEqCell d, cut, scale]
theorem depE7 (z : Pt (ZMod (p ^ n))) (T : Finset (Fin 7)) (θ : ℝ) : (s.S n (.t z T θ)).eval (prodGt2 ζ E σ) =
    d.midMem.M P ⊓ d.midMem.Y (fun β => ((z β.1.1).val : ℤ)) (eval3 (evalEqZero3 _ T)) 0
      ((evalEqZero3 (PPM.WCP.depAux_17 n) T).card * P.A - θ * P.N) ⊔ d.midMem.psIdl P := by
  have weight : (fun β : InrD n => if β.submatId ∈ T then (1 : ℝ≥0) else 0) ∘ comapMap2 n = eval3 (evalEqZero3 _ T) := by
    funext β
    simp [eval3, evalEqZero3, eqvAux_18]
  have scale : (sgEval n T * s.A - θ * s.N) * σ = (evalEqZero3 (PPM.WCP.depAux_17 n) T).card * P.A - θ * P.N := by
    rw [depE3, hA, hN]; ring
  simp only [UFRep.S, sm6.eval23, sm6.eval20, sm6.atomE, dep25 d hA, dep24 d hA hN hΔ, mul166 d, UFRep.opTgt,
    weight, scale, Pi.zero_comp]
theorem valMap (ω : Fin 7 → ℝ≥0) (γ : ℝ) : (s.S n (.c ω γ)).eval (prodGt2 ζ E σ) =
    d.midMem.M P ⊓ d.midMem.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ d.midMem.psIdl P := by
  have weight : (fun β : InrD n => ω β.submatId) ∘ comapMap2 n = fun β => ω β.1.1 := funext fun β => congrArg ω (eqvAux_18 β)
  simp only [UFRep.S, sm6.eval23, sm6.eval20, sm6.atomE, dep25 d hA, dep24 d hA hN hΔ, UFRep.evRange, cell3 d,
    d.midMem.one7, weight, Pi.zero_comp, hN, mul_assoc]
end APF.PPM.WittGeo
end
end
/- P.M01690 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)
variable {p K m} {r : ℕ} {l T T' s s' δ δ' : ℝ} {P P' : psIdl K (depA 2 (m + 1))}
omit [Fact p.Prime] in
private theorem smIffSupp {Q : psIdl K (depA 3 (m + 1))} :
    Q ∈ sm101 p K m s ↔ ∀ a ∈ Q.support, s ≤ (a (succPos m) : ℝ) / (p : ℝ) ^ m := Iff.rfl
omit [Fact p.Prime] in
private theorem qMemSm {Q : psIdl K (depA 3 (m + 1))} (h : Q ∈ sm101 p K m s) (hs : s' ≤ s) :
    Q ∈ sm101 p K m s' :=
  smIffSupp.2 fun a ha => hs.trans (smIffSupp.1 h a ha)
omit [Fact p.Prime] in
private theorem qMemSubmod_3 (Q : psIdl K (depA 3 (m + 1))) (hs : s ≤ 0) : Q ∈ sm101 p K m s :=
  smIffSupp.2 fun _ _ => hs.trans (by positivity)
omit [Fact p.Prime] in
private theorem mulMemSubmod_9 {Q R : psIdl K (depA 3 (m + 1))} (h : Q ∈ sm101 p K m s) (h' : R ∈ sm101 p K m s') :
    Q * R ∈ sm101 p K m (s + s') := by
  refine smIffSupp.2 fun a ha => ?_
  obtain ⟨b, hb, c, hc, rfl⟩ := suppEqAdd ha
  rw [Finsupp.add_apply, Nat.cast_add, add_div]
  exact add_le_add (smIffSupp.1 h b hb) (smIffSupp.1 h' c hc)
omit [Fact p.Prime] in
private theorem depBound {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} {γ γ' : ℝ} {Q : psIdl K dep}
    (h : Q ∈ smDep p dep K ω γ) (hγ : γ ≤ γ') : Q ∈ smDep p dep K ω γ' :=
  depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hγ
omit [Fact p.Prime] in
private theorem depMembership_2 {ι : Type} {dep : ι → ℕ} {ω : ι → ℝ} : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
  simpa using powDep (p := p) (ω := ω) (γ := 0) (Q := (0 : psIdl K dep)) (zero_mem _) 0
private theorem valNonneg32 {ι : Type} {dep : ι → ℕ} (a : ProjH dep) : 0 ≤ idlEqP p 1 a :=
  degNonneg (fun _ => zero_le_one) a
private theorem pMemSubmod_8 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ sm122 p K m v e g) (hg : g' ≤ g) :
    P ∈ sm122 p K m v e g' :=
  smIffSig.2 fun I => qMemSm (smIffSig.1 h I) (by linarith)
private theorem pMemSubmod_6 (v : Fin 3) (e : ℕ) (P : psIdl K (depA 2 (m + 1))) : P ∈ sm122 p K m v e 0 := by
  refine smIffSig.2 fun I => qMemSubmod_3 _ ?_
  have : 0 ≤ ((e : ℝ) + m + 1) * idlEqP p 1 I := mul_nonneg (by positivity) (valNonneg32 I)
  linarith
theorem mulMemSubmod_18 {v : Fin 3} {e : ℕ} {g g' : ℝ} (h : P ∈ sm122 p K m v e g) (h' : P' ∈ sm122 p K m v e g') :
    P * P' ∈ sm122 p K m v e (g + g') := by
  refine smIffSig.2 fun I => ?_
  rw [mulEqHasAntidiagonal, map_sum]
  refine Submodule.sum_mem _ fun q hq => ?_
  have hI : idlEqP p 1 I = idlEqP p 1 q.1 + idlEqP p 1 q.2 := by
    rw [← mLeAdd, Finset.HasAntidiagonal.mem_antidiagonal.1 hq]
  rw [map_mul]
  refine qMemSm (mulMemSubmod_9 (smIffSig.1 h q.1) (smIffSig.1 h' q.2)) (le_of_eq ?_)
  rw [hI]; ring
theorem addMemSubmod_7 : (1 : psIdl K (depA 2 (m + 1))) ∈ sm14 p K m r l 0 s := by
  refine pMemSm.2 ⟨fun i => ?_, fun v e _ _ => ?_⟩
  · rw [zero_mul]; exact depMembership_2
  · rw [zero_mul]; exact pMemSubmod_6 v e 1
theorem mulMemSubmod_24 (h : P ∈ sm14 p K m r l T s) (h' : P' ∈ sm14 p K m r l T' s) : P * P' ∈ sm14 p K m r l (T + T') s := by
  obtain ⟨hd, hvAux⟩ := pMemSm.1 h
  obtain ⟨hd', hv'⟩ := pMemSm.1 h'
  refine pMemSm.2 ⟨fun i => ?_, fun v e he torsionPoints_2 => ?_⟩
  · rw [add_mul]; exact mulDep (hd i) (hd' i)
  · rw [add_mul]; exact mulMemSubmod_18 (hvAux v e he torsionPoints_2) (hv' v e he torsionPoints_2)
theorem submodMembership_23 (h : P ∈ sm14 p K m r l T s) {I : ProjH (depA 2 (m + 1))} (hI : 2 * (m + 1) * idlEqP p 1 I ≤ T) :
    D p K I P ∈ sm14 p K m r l T (s + 1) := by
  obtain ⟨hd, hvAux⟩ := pMemSm.1 h
  have hI0 : 0 ≤ idlEqP p 1 I := valNonneg32 I
  have hT : 0 ≤ T := le_trans (by positivity) hI
  refine pMemSm.2 ⟨fun i => depBound (depMem I (hd i)) ?_, fun v e he torsionPoints_2 => pMemSubmod_8 (smMem31 (hvAux v e he torsionPoints_2) I) ?_⟩
  · have : 0 ≤ idlEqP p (valLtOne2 {i}) I := degNonneg (fun l => by unfold valLtOne2; split_ifs <;> norm_num) I
    linarith
  · have heAux : (1 : ℝ) ≤ e := by exact_mod_cast he
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h1 : (e : ℝ) + m + 1 ≤ 2     * (m + 1) * e := by nlinarith
    have h2 : ((e : ℝ) + m + 1) *     idlEqP p 1 I ≤ 2 * (m + 1) * e * idlEqP p 1 I := mul_le_mul_of_nonneg_right h1 hI0
    have h3 : 2 * (m + 1) * idlEqP p 1 I * e ≤ T * e := mul_le_mul_of_nonneg_right hI (by linarith)
    linarith
theorem submodBound_33 (hl : 0 ≤ l) (hs : 0 ≤ s) (h0 : 0 ≤ T') (hT : T' ≤ T) (hd : (T - T') * l ≤ T) :
    sm14 p K m r l T' s ≤ sm14 p K m r l T (s + 1) := by
  intro P h
  obtain ⟨hdegAux, hvAux⟩ := pMemSm.1 h
  refine pMemSm.2 ⟨fun i => depBound (hdegAux i) ?_, fun v e he torsionPoints_2 => pMemSubmod_8 (hvAux v e he torsionPoints_2) ?_⟩
  · have : T' * (l + s) ≤ T * (l + s) := mul_le_mul_of_nonneg_right hT (by linarith)
    linarith
  · have heAux : (1 : ℝ) ≤ e := by exact_mod_cast he
    have h1 : (T - T') * l * (e -     1) ≤ T * (e - 1) := mul_le_mul_of_nonneg_right hd (by linarith)
    have h2 : 0 ≤ (T - T') * s * e    := mul_nonneg (mul_nonneg (by linarith) hs) (by linarith)
    linarith
theorem submodLeAdd : sm14 p K m r l T s ≤ smDep p _ K 1 (2 * (T * (l + s))) := by
  intro P h
  obtain ⟨hd, -⟩ := pMemSm.1 h
  refine depIffSupp.2 fun a ha => ?_
  have hsum : idlEqP p 1 a = idlEqP p (valLtOne2 {0}) a + idlEqP p (valLtOne2 {1}) a := by
    simp [depE, valLtOne2, Fin.sum_univ_two]
  have h0 := depIffSupp.1 (hd 0) a ha
  have h1 := depIffSupp.1 (hd 1) a ha
  linarith
variable (p m) in
private def depAux_41 (v : inrE (depA 3 (m + 1))) : ℤ := if v.1.1 = 1 then 0 else (p : ℤ) ^ v.1.2
omit [Fact p.Prime] in
private theorem univGt (σ : ℤ) (t : Fin 3) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) (if t = 1 then 0 else σ) m (aevalId p (depA 3 (m + 1)) K t) := by
  intro j hj
  have hj' : j < depA 3 (m + 1) t := Nat.lt_succ_of_le hj
  let w : inrE (depA 3 (m + 1)) := ⟨(t, j), hj'⟩
  have hc : (aevalId p (depA 3 (m + 1)) K t).coeff j = X w := by
    rw [aevalId, WittVector.coeff_mk, dite_eq_left hj']
  have hw : (if t = 1 then 0 else σ) * (p : ℤ) ^ j = σ * depAux_41 p m w := by
    by_cases ht : t = 1 <;> simp [depAux_41, w, ht]
  rw [hc, hw]
  exact WVD.mvPMem2 (R := K) (fun v => σ * depAux_41 p m v) w
private theorem univSig (σ : ℤ) (v : Fin 3) (e : ℕ) (i : Fin 2) :
    WVD.AnalyticAtH (WVD.mvP14 K fun v => σ * depAux_41 p m v) σ m (sigA p K m v e i) := by
  have h0 := univGt (p := p) (K := K) (m := m) σ 0
  have h1 := univGt (p := p) (K := K) (m := m) σ 1
  have h2 := univGt (p := p) (K := K) (m := m) σ 2
  rw [ite_eq_right (by decide)] at h0 h2
  rw [ite_eq_left rfl] at h1
  have hl := ((h1.pow e).mul h2).ofeqA (δ := σ) (by ring)
  have hsub := hl.add h0.exAlgClos
  rw [← sub_eq_add_neg] at hsub
  fin_cases v <;> fin_cases i
  exacts [hl, h0, h0, hl, hsub, h0]
private theorem finsuppEqSum_12 {v : Fin 3} {e : ℕ} {a : ProjH (depA 2 (m + 1))} {c : K}
    {b : ProjH (depA 3 (m + 1))} (hb : b ∈ (ev K _ (sigA p K m v e) (monomial a c)).support) :
    Finsupp.weight (depAux_41 p m) b = ∑ i, (domDeg p a i : ℤ) := by
  have key : ∀ σ : ℤ, σ * Finsupp.weight (depAux_41 p m) b ≤ σ * ∑ i, (domDeg p a i : ℤ) := by
    intro σ
    have htRank : ev K _ (sigA p K m v e) (monomial a c) ∈
        (WVD.mvP14 K fun v => σ * depAux_41 p m v).F (σ * ∑ i, (domDeg p a i : ℤ)) := by
      refine depMem7 (K := K) (dep := depA 2 (m + 1)) (WVD.mvP14 K fun v => σ * depAux_41 p m v) (WVD.monotoneMvP _)
        (fun c => ?_) (z := sigA p K m v e) (g := fun _ => σ) (fun i j hj => ?_) fun a' ha' => ?_
      · rw [algebraMap_eq]; exact WVD.mvPMem _ c
      · exact univSig σ v e i j (Nat.le_of_lt_succ hj)
      · rw [Finset.mem_singleton.1 (support_monomial_subset ha'), Finset.mul_sum]
    have hle := WVD.mvPIffSupp.1 htRank b hb
    have hσ : Finsupp.weight (fun v => σ * depAux_41 p m v) b = σ * Finsupp.weight (depAux_41 p m) b := by
      simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, mul_smul_comm]
    rwa [hσ] at hle
  have h1 := key 1
  have h2 := key (-1)
  linarith
private theorem finsuppEq_32 {v : Fin 3} {e : ℕ} {I : ProjH (depA 2 (m + 1))} {b : ProjH (depA 3 (m + 1))}
    (hb : b ∈ (ev K _ (sigA p K m v e) (D p K I P)).support) :
    ∃ a ∈ P.support, idlEqP p 1 a = (Finsupp.weight (depAux_41 p m) b : ℤ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) + idlEqP p 1 I := by
  classical
  rw [(D p K I P).as_sum, map_sum] at hb
  obtain ⟨a', ha', hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
  obtain ⟨a, ha, htwAux⟩ := add12 ha'
  refine ⟨a, ha, ?_⟩
  rw [finsuppEqSum_12 hb']
  simp only [depE, htwAux, Pi.add_apply, Pi.one_apply, Fin.sum_univ_two]
  push_cast
  ring
private theorem pMemSubmod_5 {v : Fin 3} {e : ℕ} {g γ : ℝ} (h : P + P' ∈ sm122 p K m v e g)
    (hP : ∀ a ∈ P.support, idlEqP p 1 a = γ) (hP' : ∀ a ∈ P'.support, idlEqP p 1 a ≠ γ) : P ∈ sm122 p K m v e g := by
  refine smIffSig.2 fun I => smIffSupp.2 fun b hb => smIffSupp.1 (smIffSig.1 h I) b ?_
  have hb' : b ∉ (ev K _ (sigA p K m v e) (D p K I P')).support := fun hb' => by
    obtain ⟨a, ha, hd⟩ := finsuppEq_32 hb
    obtain ⟨a', ha', hd'⟩ := finsuppEq_32 hb'
    exact hP' a' ha' (by rw [hd', ← hd, hP a ha])
  rw [map_add, map_add, mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    notMem_support_iff.1 hb', add_zero]
  exact mem_support_iff.1 hb
theorem submodDistinct (h : P ∈ sm14 p K m r l T s) (h0 : P ≠ 0) :
    ∃ P₁ γ, P₁ ≠ 0 ∧ P₁ ∈ sm14 p K m r l T s ∧ P₁ ∈ smDep2 p _ K 1 γ := by
  classical
  obtain ⟨hd, hvAux⟩ := pMemSm.1 h
  obtain ⟨a₀, ha₀⟩ := support_nonempty.2 h0
  set P₁ := weightedHomogeneousComponent (fun v => (1 : Fin 2 → ℝ) v.1.1 * natBd p v) (idlEqP p 1 a₀) P
  have hc : ∀ a, P₁.coeff a = if idlEqP p 1 a = idlEqP p 1 a₀ then P.coeff a else 0 := fun a =>
    coeff_weightedHomogeneousComponent _ _ _
  have hsupp : ∀ a ∈ P₁.support, idlEqP p 1 a = idlEqP p 1 a₀ ∧ a ∈ P.support := fun a ha => by
    rw [mem_support_iff, hc] at ha
    simpa using ha
  have hrestA : ∀ a ∈ (P - P₁).support, idlEqP p 1 a ≠ idlEqP p 1 a₀ := fun a ha hdegAux => by
    rw [mem_support_iff, coeff_sub, hc, ite_eq_left hdegAux, sub_self] at ha
    exact ha rfl
  refine ⟨P₁, idlEqP p 1 a₀, fun hz => ?_, pMemSm.2 ⟨fun i => ?_, fun v e he torsionPoints_2 => ?_⟩,
    depIffSupp2.2 fun a ha => (hsupp a ha).1⟩
  · have := hc a₀
    rw [hz, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
    exact mem_support_iff.1 ha₀ this.symm
  · exact depIffSupp.2 fun a ha => depIffSupp.1 (hd i) a (hsupp a ha).2
  · refine pMemSubmod_5 (P' := P - P₁) ?_ (fun a ha => (hsupp a ha).1) hrestA
    rw [add_sub_cancel]
    exact hvAux v e he torsionPoints_2
theorem mulMemSubmod_25 (h : P ∈ sm123 p K m r l T s δ) (h' : P' ∈ sm123 p K m r l T' s δ') :
    P * P' ∈ sm123 p K m r l (T + T') s (δ + δ') := by
  have hmul : sm123 p K m r l T s δ * sm123 p K m r l T' s δ' ≤ sm123 p K m r l (T + T') s (δ + δ') := by
    rw [sm123, sm123, Submodule.span_mul_span]
    refine Submodule.span_mono ?_
    rintro _ ⟨_, ⟨Q, hQ, A, hA, rfl⟩, _, ⟨Q', hQ', A', hA', rfl⟩, rfl⟩
    exact ⟨Q * Q', mulMemSubmod_24 hQ hQ', A * A', mulDep hA hA', by ring⟩
  exact hmul (Submodule.mul_mem_mul h h')
theorem powMemSubmod_8 (h : P ∈ sm123 p K m r l T s δ) (k : ℕ) : P ^ k ∈ sm123 p K m r l (k * T) s (k * δ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul, zero_mul]
    exact Submodule.subset_span ⟨1, addMemSubmod_7, 1, depMembership_2, (mul_one 1).symm⟩
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact mulMemSubmod_25 ih h
theorem submodBound_40 (h : sm14 p K m r l T s ≤ sm14 p K m r l T' s') (hδ : δ ≤ δ') :
    sm123 p K m r l T s δ ≤ sm123 p K m r l T' s' δ' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨Q, hQ, A, hA, rfl⟩
  exact ⟨Q, h hQ, A, depBound hA hδ, rfl⟩
end APF.PPM.WCP
end
end
/- P.M34780 -/
section
noncomputable section
namespace APF.PPM.WCP.XNeZeroWt
open MvPolynomial
open scoped Polynomial
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}
variable (K m) in
def totalDegreeEqAeval_2 : psIdl K (depA 3 (m + 1)) →ₐ[K] (psIdl K (depA 3 (m + 1)))[X] :=
  aeval fun v => if v = succPos m then Polynomial.X else Polynomial.C (X v)
theorem evalEqQ (Q : psIdl K (depA 3 (m + 1))) : (totalDegreeEqAeval_2 K m Q).eval (X (succPos m)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [totalDegreeEqAeval_2]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, totalDegreeEqAeval_2, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]
theorem mLeSuccPos_2 {Q : psIdl K (depA 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ totalDegreeEqAeval_2 K m Q)
    {a : ProjH (depA 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (succPos m) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (succPos m) ^ M * R.eval (X (succPos m)) := by
    rw [← evalEqQ Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (succPos m) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle
variable (K m) in
abbrev BindD : Type := FractionRing (psIdl K (depA 3 (m + 1)))
variable (K m) in
def polynomialMapAlgHom : psIdl K (depA 3 (m + 1)) →ₐ[K] (BindD K m)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (psIdl K (depA 3 (m + 1))) (BindD K m))).comp (totalDegreeEqAeval_2 K m)
theorem algebraMapEq_224 (Q : psIdl K (depA 3 (m + 1))) : polynomialMapAlgHom K m Q = (totalDegreeEqAeval_2 K m Q).map (algebraMap _ (BindD K m)) := rfl
theorem mLeSuccPos {Q : psIdl K (depA 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ polynomialMapAlgHom K m Q)
    {a : ProjH (depA 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (succPos m) := by
  refine mLeSuccPos_2 ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (BindD K m)) (IsFractionRing.injective _ _) (Polynomial.monic_X_pow M),
    Polynomial.map_pow, Polynomial.map_X]
  exact h
theorem aevalEqEqSuccPos_3 {S : Type} [CommRing S] (φ : psIdl K (depA 3 (m + 1)) →+* S) (l : Fin 3) :
    (Pt.map φ (aevalId p (depA 3 (m + 1)) K) l).coeff 0 = φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  rw [Pt.map, WittVector.map_coeff, aevalId, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]
theorem succPosEqPoly : polynomialMapAlgHom K m (X (succPos m)) = Polynomial.X := by
  rw [algebraMapEq_224, totalDegreeEqAeval_2, aeval_X, ite_eq_left rfl, Polynomial.map_X]
theorem evalNeZero_16 {v : inrE (depA 3 (m + 1))} (hvAux : v ≠ succPos m) : (polynomialMapAlgHom K m (X v)).eval 0 ≠ 0 := by
  rw [algebraMapEq_224, totalDegreeEqAeval_2, aeval_X, ite_eq_right hvAux, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)
theorem addLeSuccPos [CharP K p] [Infinite K] {μ₁ μ₂ T : ℕ} {Q : psIdl K (depA 2 (m + 1))}
    (hP : WVD.elim2 (mat227 (WittVector p K)) m μ₁ μ₂ T (rename (fun v : inrE (depA 2 (m + 1)) => v.1) Q))
    (v : Fin 3) {e : ℕ} (he : ¬ p ∣ e) (I : ProjH (depA 2 (m + 1))) {a : ProjH (depA 3 (m + 1))}
    (ha : a ∈ (ev K _ (sigA p K m v e) (D p K I Q)).support) :
    μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I ≤ a (succPos m) := by
  have : Infinite (BindD K m) := Infinite.of_injective _ (algebraMap K (BindD K m)).injective
  refine mLeSuccPos ?_ ha
  have hNeA : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : inrE (depA 3 (m + 1))) ≠ succPos m :=
    fun l hl h => hl (congrArg (fun w : inrE (depA 3 (m + 1)) => w.1.1) h)
  rw [sfE, sigEqAct]
  refine polynomialDvdArithAction hP v (matEqOne39 _ v) he ?_ ?_ ?_ I
  · rw [aevalEqEqSuccPos_3]; exact succPosEqPoly
  · rw [aevalEqEqSuccPos_3]; exact evalNeZero_16 (hNeA 2 (by decide))
  · rw [aevalEqEqSuccPos_3]; exact evalNeZero_16 (hNeA 0 (by decide))
theorem finsuppEq_14 {d : ℕ} (i : Fin d) (a : ProjH (depA d (m + 1))) :
    idlEqP p (valLtOne2 {i}) a =
      (Finsupp.weight (WVD.wittVector_8 p i) (a.mapDomain fun v : inrE (depA d (m + 1)) => v.1) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [idlEqP, natBd, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : v.1.1 = i
  · simp only [valLtOne2, WVD.wittVector_8, h, Finset.mem_singleton, ite_true, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, pow_succ]
    field_simp
  · simp [valLtOne2, WVD.wittVector_8, h]
end APF.PPM.WCP.XNeZeroWt
end
end
/- P.M16865 -/
section
noncomputable section
namespace APF.PPM.WCP
open MvPolynomial
theorem existsPrimeCharP : ∃ s₀ : ℕ, ∀ l : ℕ, ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Infinite K]
    [CharP K p] (r T : ℕ), r < p → (m + 1) * (m + 2) ≤ T → ∃ P, P ≠ 0 ∧ P ∈ sm14 p K m r l T s₀ := by
  obtain ⟨c, hc⟩ := WVD.existsPrimeCharP 2 3
  refine ⟨c + 2, fun l => ?_⟩
  obtain ⟨m, hm⟩ := hc l
  refine ⟨m, fun p _ K _ _ _ r T hr hT => ?_⟩
  obtain ⟨P, hP⟩ := hm p (T * p ^ m) (Nat.mul_le_mul_right _ hT) K (XNeZeroWt.mat227 (WittVector p K))
  obtain ⟨Q, rfl⟩ := XNeZeroWt.elimInrIffLab hP.supp
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hT0Aux : (0 : ℝ) ≤ T * (p : ℝ) ^ m := by positivity
  refine ⟨Q, fun h => hP.ne (by rw [h, map_zero]), pMemSm.2 ⟨fun i => depIffSupp.2 fun a ha => ?_, ?_⟩⟩
  ·
    have hupAux := hP.up 0 i
    rw [show XNeZeroWt.mat227 (WittVector p K) 0 = 1 from rfl, WVD.arEqEval, WVD.depEqQ] at hupAux
    have hinj : Function.Injective fun v : inrE (depA 2 (m + 1)) => v.1 := Subtype.val_injective
    have h := hupAux _ (by rw [support_rename_of_injective hinj]; exact Finset.mem_image_of_mem _ ha)
    rw [XNeZeroWt.finsuppEq_14, div_le_iff₀ hq]
    refine (Nat.cast_le.2 h).trans ?_
    push_cast
    nlinarith
  ·
    intro v e he torsionPoints_2
    refine smIffSig.2 fun I a ha => ?_
    have h := XNeZeroWt.addLeSuccPos hP v (Nat.not_dvd_of_pos_of_lt he (torsionPoints_2.trans_lt hr)) I ha
    rw [tsub_le_iff_right, tsub_le_iff_right] at h
    have h' := (Nat.cast_le (α := ℝ)).2 h
    push_cast at h'
    have hce : (0 : ℝ) ≤ T * (p : ℝ) ^ m * (c * (e - 1)) :=
      mul_nonneg hT0Aux (mul_nonneg (Nat.cast_nonneg c) (sub_nonneg.2 (Nat.one_le_cast.2 he)))
    change (_ : ℝ) ≤ _
    rw [XNeZeroWt.sum14, le_div_iff₀ hq, sub_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ hq.ne']
    push_cast
    nlinarith
end APF.PPM.WCP
end
end
/- P.M52671 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {L L' : Type} [CRL L] [CRL L'] {O M : L} {f : L → L'} {c e : ℝ} {α : Type} {s : α → L} {b : α → L'}
private theorem submodForAllData {q : α → Prop} {x : sm6 α} (hx : x.ForAllA q) : ∃ a, q a := by
  induction x with
  | atom a => exact ⟨a, hx⟩
  | sup x y ih _ => exact ih hx.1
  | inf x y ih _ => exact ih hx.1
private theorem addBound_200 (a a' b b' : L) : RLat.rkDist (a ⊔ b) (a' ⊔ b') ≤ RLat.rkDist a a' + RLat.rkDist b b' := by
  have h := RLat.relLeAddLe2 b b' a'
  rw [sup_comm b, sup_comm b'] at h
  linarith [RLat.relBd4 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), RLat.relLeAddLe2 a a' b]
private theorem addBound_156 (a a' b b' : L) : RLat.rkDist (a ⊓ b) (a' ⊓ b') ≤ RLat.rkDist a a' + RLat.rkDist b b' := by
  have h := RLat.relLeAddLe b b' a'
  rw [inf_comm b, inf_comm b'] at h
  linarith [RLat.relBd4 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), RLat.relLeAddLe a a' b]
private theorem relLeAdd2 (a a' b b' : L) :
    |RLat.rel a b - RLat.rel a' b'| ≤ RLat.rkDist a a' + RLat.rkDist b b' := by
  rw [RLat.rel2, RLat.rel2, abs_le]
  constructor <;> linarith [RLat.relBd2 a a' b, RLat.relBd2 a' b' b, RLat.relBd2 a' a b',
    RLat.relBd2 a b b', RLat.relNonneg a a', RLat.relNonneg a' a, RLat.relNonneg b b',
    RLat.relNonneg b' b]
private theorem mulBoundAux_213 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {S S' : L} (h : O ≤ S ∧ S ≤ M)
    (h' : O ≤ S' ∧ S' ≤ M) : RLat.rkDist (f (S ⊔ S')) (f S ⊔ f S') ≤ 4 * e := by
  have hO : O ≤ S ⊔ S' := h.1.trans le_sup_left
  have mono : ∀ T, T ≤ S ⊔ S' → f T ≤ f (S ⊔ S') := fun T hT => by
    rw [← inf_eq_left, ← inf T _ hO, inf_eq_left.2 hT]
  have e₁ := abs_le.1 (len _ hO (sup_le h.2 h'.2))
  have e₂ := abs_le.1 (len _ (le_inf h.1 h'.1) (inf_le_left.trans h.2))
  have e₃ := abs_le.1 (len _ h.1 h.2)
  have e₄ := abs_le.1 (len _ h'.1 h'.2)
  rw [inf S S' h'.1] at e₂
  rw [RLat.supInfCommEq, RLat.subE3 (sup_le (mono S le_sup_left) (mono S' le_sup_right))]
  linarith [RLat.val_sup_add_val_inf S S', RLat.val_sup_add_val_inf (f S) (f S')]
theorem evalLeMul_4 (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x : sm6 α}
    (hx : x.ForAllA fun a => (O ≤ s a ∧ s a ≤ M) ∧ RLat.rkDist (f (s a)) (b a) ≤ e) :
    (O ≤ x.eval s ∧ x.eval s ≤ M) ∧ RLat.rkDist (f (x.eval s)) (x.eval b) ≤ (5 * saMvP2 x - 4) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := submodForAllData hx
    exact (RLat.valNonneg8 ..).trans ha
  induction x with
  | atom a => exact ⟨hx.1, hx.2.trans_eq (by simp only [saMvP2]; push_cast; ring)⟩
  | sup x y ih ih' =>
    obtain ⟨valuationBound, derivationRatFunc_2⟩ := ih hx.1
    obtain ⟨my, valueEqZero_14⟩ := ih' hx.2
    refine ⟨⟨valuationBound.1.trans le_sup_left, sup_le valuationBound.2 my.2⟩, ?_⟩
    have h₁ := mulBoundAux_213 inf len valuationBound my
    have h₂ := addBound_200 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    have h₃ := RLat.relBd4 (f (x.eval s ⊔ y.eval s)) (f (x.eval s) ⊔ f (y.eval s)) (x.eval b ⊔ y.eval b)
    simp only [sm6.eval, saMvP2]
    push_cast
    linarith
  | inf x y ih ih' =>
    obtain ⟨valuationBound, derivationRatFunc_2⟩ := ih hx.1
    obtain ⟨my, valueEqZero_14⟩ := ih' hx.2
    refine ⟨⟨le_inf valuationBound.1 my.1, inf_le_left.trans valuationBound.2⟩, ?_⟩
    have h₂ := addBound_156 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b)
    simp only [sm6.eval, saMvP2, inf _ _ my.1]
    push_cast
    linarith
theorem relEval (inf : ∀ S S', O ≤ S' → f (S ⊓ S') = f S ⊓ f S')
    (len : ∀ S, O ≤ S → S ≤ M → |val (f S) - (val S - c)| ≤ e) {x y : sm6 α}
    (hx : x.ForAllA fun a => (O ≤ s a ∧ s a ≤ M) ∧ RLat.rkDist (f (s a)) (b a) ≤ e)
    (hy : y.ForAllA fun a => (O ≤ s a ∧ s a ≤ M) ∧ RLat.rkDist (f (s a)) (b a) ≤ e) :
    |RLat.rel (x.eval s) (y.eval s) - RLat.rel (x.eval b) (y.eval b)| ≤ 5 * (saMvP2 x + saMvP2 y) * e := by
  have he : 0 ≤ e := by
    obtain ⟨a, -, ha⟩ := submodForAllData hx
    exact (RLat.valNonneg8 ..).trans ha
  obtain ⟨valuationBound, derivationRatFunc_2⟩ := evalLeMul_4 inf len hx
  obtain ⟨my, valueEqZero_14⟩ := evalLeMul_4 inf len hy
  have e₁ := abs_le.1 (len _ valuationBound.1 valuationBound.2)
  have e₂ := abs_le.1 (len _ (le_inf valuationBound.1 my.1) (inf_le_left.trans valuationBound.2))
  have e₃ := abs_le.1 (relLeAdd2 (f (x.eval s)) (x.eval b) (f (y.eval s)) (y.eval b))
  rw [inf _ _ my.1] at e₂
  simp only [RLat.rel] at e₃ ⊢
  rw [abs_le]
  constructor <;> linarith
end APF.PPM.WittGeo
end
end
/- P.M71008 -/
section
noncomputable section
namespace APF.PPM
def evalNeZero_5 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {n : ℕ} (z : Pt (ZMod (p ^ n))) : WCP.Pt p (Fin 7) K :=
  WCP.wittVec2 p K fun l => ((z l).val : ℤ)
def submodSubfield_11 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) (N : ℝ) :
    IhCases (Pt (ZMod (p ^ n))) → Submodule K (WCP.DualCarrier p (WCP.depAux_17 n) K N)
  | .t z T θ => WCP.natEqPoly p (WCP.depAux_17 n) K N (WCP.smDep4 (WCP.depAux_17 n) K (evalNeZero_5 p K z) (WCP.valLtOne2 T) (θ * N))
  | .c ω γ => WCP.natEqPoly p (WCP.depAux_17 n) K N (WCP.smDep6 p (WCP.depAux_17 n) K (fun l => (ω l : ℝ)) (γ * N))
def relativeFinrank {K V : Type} [Field K] [AddCommGroup V] [Module K V] (A B : Submodule K V) : ℝ :=
  (Module.finrank K ↥(A ⊔ B) : ℝ) - Module.finrank K B
def primeSubmod_2 : primeSubmod := fun p _ n N x y =>
  relativeFinrank (x.eval (submodSubfield_11 p (ResGeo.PFC p) n N)) (y.eval (submodSubfield_11 p (ResGeo.PFC p) n N)) /
    Module.finrank (ResGeo.PFC p) (WCP.DualCarrier p (WCP.depAux_17 n) (ResGeo.PFC p) N)
end APF.PPM
end
end
/- P.M61225 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
def SrCan.Pair (S : SrCan dep) (Z : S.Ω.Sub Unit) (b : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) : Prop :=
  (∃ z T θ, (evalEqZero3 dep T).Nonempty ∧ Z = S.subAux_73 z T θ ∧ b = S.submodDep_11 z T θ) ∨
  ∃ (ω : ι → ℝ≥0) (γ : ℝ), (∀ l, ω l ≤ 1) ∧ (∃ β : WCP.inrE dep, 1 / 2 ≤ ω β.1.1) ∧ Z = S.subAux_74 ω γ ∧ b = S.submodDep_12 ω γ
private theorem evalEq_200 {L L' α : Type} [Lattice L] [Lattice L'] {g : L → L'} (sup : ∀ a b, g (a ⊔ b) = g a ⊔ g b)
    (inf : ∀ a b, g (a ⊓ b) = g a ⊓ g b) (b : α → L) (x : sm6 α) : (x.eval fun a => g (b a)) = g (x.eval b) := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp only [sm6.eval, ih, ih', sup]
  | inf x y ih ih' => simp only [sm6.eval, ih, ih', inf]
namespace SrCan
variable (S : SrCan dep) (t : WCP.inrE dep → ℕ) (b b' : Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N))
private theorem subDepEq_6 : S.subDep t (b ⊔ b') = S.subDep t b ⊔ S.subDep t b' := by
  rw [subDep, Submodule.map_sup, singleEqEq_5, subDep, subDep]
private theorem subDepEq_7 : S.subDep t (b ⊓ b') = S.subDep t b ⊓ S.subDep t b' := by
  rw [subDep, Submodule.map_inf _ S.h.bas.equivFun.injective, singleEqEq_3, subDep, subDep]
private theorem finrankEq_7 : rank (S.subDep t b) = Module.finrank (midCl S.p) b * rank (S.oneLeVal t) := by
  rw [subDep, singleEqRk, LinearEquiv.finrank_map_eq]
private theorem rkEqDep2 :
    Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N) = Fintype.card (toLexA S.p dep S.P.N) :=
  Module.finrank_eq_card_basis S.h.bas
private theorem cardPos : 0 < Fintype.card (toLexA S.p dep S.P.N) :=
  Fintype.card_pos_iff.2 ⟨⟨0, by simpa [WCP.finsuppWt] using S.valPos7⟩⟩
private theorem cardNonneg_6 : 0 ≤ relativeFinrank b b' ∧ relativeFinrank b b' ≤ Fintype.card (toLexA S.p dep S.P.N) := by
  have := S.h.bas.finiteDimensional_of_finite
  have low : (Module.finrank (midCl S.p) b' : ℝ) ≤ Module.finrank (midCl S.p) ↥(b ⊔ b') :=
    Nat.cast_le.2 (Submodule.finrank_mono le_sup_right)
  have high : (Module.finrank (midCl S.p) ↥(b ⊔ b') : ℝ) ≤ Fintype.card (toLexA S.p dep S.P.N) :=
    Nat.cast_le.2 ((Submodule.finrank_le _).trans_eq S.rkEqDep2)
  rw [relativeFinrank]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank (midCl S.p) b')]
private theorem analyticAtFinrank {e : ℝ} (total : |Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P| ≤ e) :
    |relativeFinrank b b' * rank (S.oneLeVal t) -
      S.X.analyticAtA S.P * (relativeFinrank b b' / Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N))| ≤ e := by
  have pos : (0 : ℝ) < Fintype.card (toLexA S.p dep S.P.N) := Nat.cast_pos.2 S.cardPos
  obtain ⟨low, high⟩ := S.cardNonneg_6 b b'
  have factor : relativeFinrank b b' * rank (S.oneLeVal t) - S.X.analyticAtA S.P * (relativeFinrank b b' / Fintype.card (toLexA S.p dep S.P.N)) =
      relativeFinrank b b' / Fintype.card (toLexA S.p dep S.P.N) *
        (Fintype.card (toLexA S.p dep S.P.N) * rank (S.oneLeVal t) - S.X.analyticAtA S.P) := by
    field_simp
  rw [S.rkEqDep2, factor, abs_mul, abs_of_nonneg (div_nonneg low pos.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one pos).2 high)).trans total
end SrCan
theorem SrCan.relEqEval (S : SrCan dep) (t : WCP.inrE dep → ℕ) {α : Type}
    (b : α → Submodule (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N)) (x y : sm6 α) :
    RLat.rel (x.eval fun a => S.subDep t (b a)) (y.eval fun a => S.subDep t (b a)) =
      relativeFinrank (x.eval b) (y.eval b) * rank (S.oneLeVal t) := by
  rw [evalEq_200 (S.subDepEq_6 t) (S.subDepEq_7 t), evalEq_200 (S.subDepEq_6 t) (S.subDepEq_7 t), RLat.relEqSub2, ← S.subDepEq_6,
    subCardEq, subCardEq, S.finrankEq_7, S.finrankEq_7, relativeFinrank, sub_mul]
private theorem DepCond_6.depGt {Q Q' : SrCan dep → ℝ → Prop} (h : DepCond_6 dep Q) (h' : DepCond_6 dep Q')
    (mono : ∀ S C C', C ≤ C' → Q S C → Q S C') (mono' : ∀ S C C', C ≤ C' → Q' S C → Q' S C') :
    DepCond_6 dep fun S C => Q S C ∧ Q' S C := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := h
  obtain ⟨C', hDep_13, -, hε', h'⟩ := h'
  exact ⟨max C C', min ε₀ hDep_13, le_max_of_le_left hC, lt_min hε hε', fun S hS =>
    ⟨mono S _ _ (le_max_left ..) (h S (hS.trans (min_le_left ..))),
      mono' S _ _ (le_max_right ..) (h' S (hS.trans (min_le_right ..)))⟩⟩
private theorem SrCan.analyticAtBound (S : SrCan dep) {C C' : ℝ} (h : C ≤ C') :
    C * S.P.ε * S.X.analyticAtA S.P ≤ C' * S.P.ε * S.X.analyticAtA S.P := by
  gcongr
  exacts [S.analyticAtPos.le, S.ok.ε_pos.le]
private theorem subDepLeMax (dep : ι → ℕ) (C₀ : ℝ) : DepCond_6 dep fun S C => ∀ t, S.GeneralPositionA t C₀ → ∀ Z b, S.Pair Z b →
    (S.X.psIdl S.P ≤ Z ∧ Z ≤ S.X.M S.P) ∧ RLat.rkDist (S.existsAlgIndepOnInjective t Z) (S.subDep t b) ≤ C * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C, ε₀, hC, hε, h⟩ := (depLeAnalyticAt dep C₀).depGt (elimInrGe dep C₀)
    (fun S _ _ le h t ht z T θ hT => (h t ht z T θ hT).trans (S.analyticAtBound le))
    (fun S _ _ le h t ht ω γ h₁ h₂ => (h t ht ω γ h₁ h₂).trans (S.analyticAtBound le))
  refine ⟨C, ε₀, hC, hε, fun S hS t ht Z b pair => ?_⟩
  rcases pair with ⟨z, T, θ, hT, rfl, rfl⟩ | ⟨ω, γ, h₁, h₂, rfl, rfl⟩
  · exact ⟨S.leSupRightSupLeLe z T θ, (h S hS).1 t ht z T θ hT⟩
  · exact ⟨S.leSupRightSupLeLe_2 ω γ, (h S hS).2 t ht ω γ h₁ h₂⟩
theorem forAllDataGtPair (dep : ι → ℕ) : DepCond_6 dep fun S C => ∀ (α : Type) (Z : α → S.Ω.Sub Unit) b (x y : sm6 α),
    (x.ForAllA fun a => S.Pair (Z a) (b a)) → (y.ForAllA fun a => S.Pair (Z a) (b a)) →
    |RLat.rel (x.eval Z) (y.eval Z) - S.X.analyticAtA S.P * (relativeFinrank (x.eval b) (y.eval b) /
      Module.finrank (midCl S.p) (WCP.DualCarrier S.p dep (midCl S.p) S.P.N))| ≤ C * (saMvP2 x + saMvP2 y) * S.P.ε * S.X.analyticAtA S.P := by
  obtain ⟨C₀, ε₀, -, hε₀, gen⟩ := appE2 dep
  obtain ⟨C, ε₁, hC, hε₁, h⟩ := (((subDepLeMax dep C₀).depGt (zBound dep C₀)
    (fun S _ _ le h t ht Z b pair => ⟨(h t ht Z b pair).1, (h t ht Z b pair).2.trans (S.analyticAtBound le)⟩)
    fun S _ _ le h t ht Z h₁ h₂ => (h t ht Z h₁ h₂).trans (S.analyticAtBound le)).depGt (disjointUnionA dep C₀)
    (fun S _ _ le h => ⟨fun t ht Z b pair => ⟨(h.1 t ht Z b pair).1, (h.1 t ht Z b pair).2.trans (S.analyticAtBound le)⟩,
      fun t ht Z h₁ h₂ => (h.2 t ht Z h₁ h₂).trans (S.analyticAtBound le)⟩)
    fun S _ _ le h t ht => (h t ht).trans (S.analyticAtBound le))
  refine ⟨6 * C, min ε₀ ε₁, by positivity, lt_min hε₀ hε₁, fun S hS α Z b x y hx hy => ?_⟩
  obtain ⟨t, ht⟩ := gen S (hS.trans (min_le_left ..))
  obtain ⟨⟨encodeBd, addBd58⟩, mass⟩ := h S (hS.trans (min_le_right ..))
  have unifEqRoot := relEval (f := S.existsAlgIndepOnInjective t) (b := fun a => S.subDep t (b a)) (fun Z _ => S.liftInfMatrixDepEq t Z) (addBd58 t ht)
    (hx.mono fun a => encodeBd t ht _ _) (hy.mono fun a => encodeBd t ht _ _)
  have finrankDim_2 := S.analyticAtFinrank t (x.eval b) (y.eval b) (mass t ht)
  have err : 0 ≤ C * S.P.ε * S.X.analyticAtA S.P := (abs_nonneg _).trans finrankDim_2
  have size : (1 : ℝ) ≤ saMvP2 x + saMvP2 y := by exact_mod_cast (oneBd17 x).trans (Nat.le_add_right ..)
  rw [S.relEqEval] at unifEqRoot
  calc _ ≤ _ := abs_sub_le _ (relativeFinrank (x.eval b) (y.eval b) * rank (S.oneLeVal t)) _
    _ ≤ 5 * (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) + (saMvP2 x + saMvP2 y) * (C * S.P.ε * S.X.analyticAtA S.P) :=
      (add_le_add) unifEqRoot (finrankDim_2.trans (le_mul_of_one_le_left err size))
    _ = _ := by ring
end APF.PPM.WittGeo
end
end
/- P.M21260 -/
section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open WittGeo
private theorem mulVecLinAux_3 {α β : Type} {q : β → Prop} {f : α → β} {x : sm6 α} (h : x.ForAllA fun a => q (f a)) :
    (x.map f).ForAllA q := sm6.ForAllA.accCard (q := fun a => q (f a)) (q' := q) (g := fun a => .atom (f a)) (fun _ ha => ha) h
private theorem mulPosIffOfPosLeft {V V' : Type} (f : V → V') {a : IhCases V} (h : a.SrLam) : (a.map f).SrLam := by
  cases a <;> exact h
private theorem largeAux {ρ a : ℝ} : ∃ σ₁ : ℝ, ∀ σ, σ₁ ≤ σ → ρ * σ + a * σ + 3 ≤ σ ^ 3 ∧ 2 < σ ^ 3 := by
  refine ⟨max 2 (|ρ + a| + 2), fun σ h => ?_⟩
  have h₂ : 2 ≤ σ := (le_max_left _ _).trans h
  have h₃ : ρ + a + 2 ≤ σ := by linarith [le_abs_self (ρ + a), (le_max_right _ _).trans h]
  have h₄ : σ ^ 2 ≤ σ ^ 3 := by nlinarith
  constructor <;> nlinarith
section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : Ultralimits.BotCases W n} {σ : ℝ}
  {E : mat2 n → ResGeo.MSS → ZMod (p ^ n)} (d : CardSubMemH ζ (σ ^ 2) (fIff (PPM.WCP.depAux_17 n)) (elimInrSubmod E)) {P : BindD}
private theorem equivFinE (ok : P.SrLam (fIff (PPM.WCP.depAux_17 n)) (σ ^ 2)) (hCutEqMin : P.R + P.Δ + 3 ≤ p) (hp : p ≠ 2) :
    ∃ (D : ℕ) (m : distLeAdd d.midMem P D), Nonempty (WittDualLift p (dep := PPM.WCP.depAux_17 n) m.a.T D P.N) := by
  obtain ⟨c, hc⟩ := d.exAtTop hp
  obtain ⟨D, hD, hD'⟩ := (hc.and (atTopAux_4 d.midMem ok c)).exists
  obtain ⟨m⟩ := hD' hD
  have hΔ : 0 < P.Δ := (mul_pos_iff_of_pos_left ok.ε_pos).1 (lt_of_lt_of_le (by norm_num) ok.facBd)
  have hN : 0 < P.N := (mul_pos_iff_of_pos_left ok.ε_pos).1 (ok.variableChangeEq ▸ hΔ)
  exact ⟨D, m, depSurj (dep := PPM.WCP.depAux_17 n) m.a.rep (fun I β => m.evRange hCutEqMin I β) (by linarith [ok.hMulBound_2])⟩
variable (ok : P.SrLam (fIff (PPM.WCP.depAux_17 n)) (σ ^ 2)) (hCutEqMin : P.R + P.Δ + 3 ≤ p) {D : ℕ} {m : distLeAdd d.midMem P D}
  (h : WittDualLift p (dep := PPM.WCP.depAux_17 n) m.a.T D P.N)
abbrev WittGeo.mulPosIffOfPosLeft_2 : SrCan (PPM.WCP.depAux_17 n) := ⟨p, W.M, σ ^ 2, d.midMem, P, ok, D, m, hCutEqMin, h⟩
private theorem evalEqZero (hn : 0 < n) {s : UFRep} (hA : P.A = s.A * σ) (hN : P.N = s.N * σ) (hΔ : P.Δ = s.ε * P.N)
    (a : IhCases (Pt (ZMod (p ^ n)))) (ha : a.SrLam) :
    (mulPosIffOfPosLeft_2 d ok hCutEqMin h).Pair ((s.S n a).eval (prodGt2 ζ E σ)) (submodSubfield_11 p (ResGeo.PFC p) n P.N a) := by
  cases a with
  | t z T θ => exact .inl ⟨fun l => ((z l).val : ℤ), T, θ * P.N, memFilterMemUniv hn ha.1, depE7 d hA hN hΔ z T θ, rfl⟩
  | c ω γ =>
    obtain ⟨l, hl⟩ := ha.2.1
    obtain ⟨β, rfl⟩ := subLeRexp hn l
    exact .inr ⟨ω, γ * P.N, ha.1, ⟨β, hl⟩, valMap d hA hN hΔ ω γ, rfl⟩
end Prime
theorem sumMemMap : SubmodForAllDataCond_2 matrixAux_219 primeSubmod_2 := by
  intro n V 𝒲 η hn hok hη
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := forAllDataGtPair (WCP.depAux_17 n)
  set k : ℝ := (𝒲.map fun q => ((saMvP2 q.1 : ℝ) + saMvP2 q.2)).sum with hk
  have hk₀ : ∀ x ∈ 𝒲.map fun q => ((saMvP2 q.1 : ℝ) + saMvP2 q.2), 0 ≤ x := by
    intro x hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    positivity
  have hAddLeB : ∀ q ∈ 𝒲, ((saMvP2 q.1 : ℝ) + saMvP2 q.2) ≤ k := fun q hq =>
    List.single_le_sum hk₀ _ (List.mem_map_of_mem hq)
  have hk₁ : 0 ≤ k := List.sum_nonneg hk₀
  set b : ℝ := (Fintype.card (WCP.inrE (WCP.depAux_17 n)) : ℝ) with hb
  have hb₀ : 0 ≤ b := Nat.cast_nonneg _
  set ε := min ε₀ (min (1 / (100 * (b + 1))) (η / (C * k + 1))) with hε
  have εpos : 0 < ε := by positivity
  have comapAlgebraMap_12 : 100 * (b + 1) * ε ≤ 1 := by
    have : ε ≤ 1 / (100 * (b + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    rwa [le_div_iff₀ (by positivity), mul_comm] at this
  have hMulEqBy_88 : C * k * ε ≤ η := by
    have : ε ≤ η / (C * k + 1) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    nlinarith
  obtain ⟨A, ρ, v₀, σ₀, hA, hvAux, par⟩ := volumeEq (fIff (WCP.depAux_17 n)) εpos comapAlgebraMap_12
  obtain ⟨σ₁, hPowEq_12⟩ := largeAux (ρ := ρ) (a := ε * (ε / A))
  refine ⟨⟨A, ε, hA, εpos⟩, v₀ / 2, max σ₀ σ₁, by positivity, ?_⟩
  intro p _ _ W ζ σ E y ex valE2 hσ hp val primesAux_25
  obtain ⟨P, InrGtCond, EmptyCarrier, subringAux_36, hEmptyCarrierSubring, ok, intE⟩ := par σ ((le_max_left _ _).trans hσ)
  obtain ⟨cut, two⟩ := hPowEq_12 σ ((le_max_right _ _).trans hσ)
  have hMulEq_53 : P.Δ = ε * P.N := hEmptyCarrierSubring ▸ ok.variableChangeEq
  have hCutEqMin : P.R + P.Δ + 3 ≤ p := by
    rw [subringAux_36, hMulEq_53, EmptyCarrier, ← mul_assoc ε]
    exact cut.trans hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact absurd (two.trans_le hp) (by norm_num)
  obtain ⟨fromBlocksE⟩ := ValMvP.blocks ex (fIff (PPM.WCP.depAux_17 n)) (elimInrSubmod E) (fIffLtN hn) (elimInrFIffGt valE2)
  let d : CardSubMemH ζ (σ ^ 2) (fIff (PPM.WCP.depAux_17 n)) (elimInrSubmod E) := ⟨ex, fIffLtN hn, elimInrFIffGt valE2, fromBlocksE⟩
  obtain ⟨D, m, ⟨h⟩⟩ := equivFinE d ok hCutEqMin hp2
  let S := mulPosIffOfPosLeft_2 d ok hCutEqMin h
  have analyticAtA : primesAux_25 = S.X.analyticAtA S.P := congrArg₂ RLat.rel (dep25 d InrGtCond) (dep24 d InrGtCond EmptyCarrier hMulEq_53)
  have pair := evalEqZero d ok hCutEqMin h hn (s := ⟨A, ε, hA, εpos⟩) InrGtCond EmptyCarrier hMulEq_53
  refine ⟨?_, fun q hq => ?_⟩
  · have opTgt := (abs_le.1 S.analyticAtLeCard).1
    have small : 10 * b * P.ε ≤ 1 / 2 := by rw [hEmptyCarrierSubring]; nlinarith
    have pos : 0 ≤ P.r * volume.real (coeffCond (PPM.WCP.inrE (PPM.WCP.depAux_17 n)) P.N) := hvAux.le.trans intE
    rw [analyticAtA]
    change -(10 * b * P.ε * (P.r * volume.real (coeffCond _ P.N))) ≤ S.X.analyticAtA S.P - P.r * volume.real (coeffCond _ P.N) at opTgt
    nlinarith
  · have key := H S (hEmptyCarrierSubring.le.trans (min_le_left _ _)) _ (fun a => (UFRep.S ⟨A, ε, hA, εpos⟩ n a).eval (prodGt2 ζ E σ))
      (submodSubfield_11 p (ResGeo.PFC p) n P.N) (q.1.map (IhCases.map y)) (q.2.map (IhCases.map y))
      (mulVecLinAux_3 ((hok q hq).1.mono fun a ha => pair _ (mulPosIffOfPosLeft y ha)))
      (mulVecLinAux_3 ((hok q hq).2.mono fun a ha => pair _ (mulPosIffOfPosLeft y ha)))
    have hPosEq_4 : UFRep.N ⟨A, ε, hA, εpos⟩ * σ = P.N := EmptyCarrier.symm
    simp only [val, sm6.evalId8]
    rw [hPosEq_4, analyticAtA]
    refine key.trans (mul_le_mul_of_nonneg_right ?_ S.analyticAtPos.le)
    rw [atomSupEq, atomSupEq]
    change C * _ * P.ε ≤ η
    rw [hEmptyCarrierSubring]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hAddLeB q hq) hC) εpos.le).trans hMulEqBy_88
end APF.PPM
end
end
/- P.M56484 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial
open APF.PPM (sm6 relativeFinrank)
namespace IhCases
variable {ι V : Type}
end IhCases
section
variable {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ) (y : V → ι → ℤ)
def submodSubfield_11 : IhCases ι V → Submodule (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N)
  | .t z T θ => natEqPoly p dep _ N (smDep4 dep _ (wittVec2 p _ (y z)) (valLtOne2 T) (θ * N))
  | .c ω γ => natEqPoly p dep _ N (smDep6 p dep _ (fun l => (ω l : ℝ)) (γ * N))
def comapA (x x' : sm6 (IhCases ι V)) : ℝ :=
  relativeFinrank (x.eval (submodSubfield_11 p dep N y)) (x'.eval (submodSubfield_11 p dep N y)) / Module.finrank (ResGeo.PFC p) (DualCarrier p dep (ResGeo.PFC p) N)
end
namespace FinRules
variable (T : FinRules)
def RulesSumCond_2 (p : ℕ) [Fact p.Prime] (N : ℝ) (y : T.V → T.ι → ℤ) (dp : T.V → T.ι → ℝ) : Prop :=
  ∀ r ∈ T.rules, ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * comapA p T.dep N y r.S (r.K T.o) ≤
    (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (comapA p T.dep N y r.S f.P + comapA p T.dep N y r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / T.k
structure Val (Q : ℕ) (J : ℝ) (y : T.V → T.ι → ℤ) : Prop where
  zero : y T.o = 0
  adm : ∀ v l, intHt (y v l) ≤ (T.τ l - 1 / T.k) * J
  small : ∀ v ∈ T.small, ∀ l, Q * intHt (y v l) ≤ J
  wt : ∀ r ∈ T.rules, ∀ l, r.ω l = T.τ l ∨ r.ω l = 0 ∧ y r.z l = 0
  mvPIffVal : ∀ r ∈ T.rules, (∀ f ∈ r.pl, 0 < y r.z f.ϖ ∧ J / T.k ≤ intHt (y r.z f.ϖ) ∧
          2 * intHt (y r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) * J) ∧
    r.pl.Pairwise fun f f' => IsCoprime (y r.z f.ϖ) (y r.z f'.ϖ)
def ValConj (J₀ Q : ℕ) : Prop :=
  ∀ J : ℝ, J₀ ≤ J → ∀ y, T.Val Q J y → ∀ M : ℤ, M ≠ 0 → intHt M ≤ T.k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (N : ℝ), ¬ (p : ℤ) ∣ M ∧ T.k < p ∧ T.k ≤ N ∧ N ^ 3 ≤ p ∧
      T.RulesSumCond_2 p N y fun v l => intHt (y v l) / J
end FinRules
def ComputableMonotoneCond : Prop := ∀ T : FinRules, T.ArBd → ∃ J₀ Q : ℕ, T.ValConj J₀ Q
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n k : ℕ)
end
open NumberField in
def NumFieldFinrankCond_11 (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ intHt (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (intHt (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → intHt M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ResGeo.PFC p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, grpOver p _ _ (X (u j, i))) ^ g j) s,
        ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0
end Arithmetic
end
end
end
/- P.M38138 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.G
open APF APF.Ultralimits
open APF.PPM (sm6 mat7 UFRep)
section tightA
variable {ι : Type} (dep : ι → ℕ)
variable {dep}
def DepTight.ElimInr2 {V : Type} (x : DepTight dep V) : Prop := x.s ≠ 0 ∨ x.t ≠ 0
namespace UFRep
variable (dep) (s : UFRep) [Fintype ι] [DecidableEq ι] {V : Type} [Zero V]
end UFRep
end tightA
section PairUpper
variable {ι : Type}
def NatAbsMin (R : UFTopUnif) (τ : ι → ℝ≥0) (x : ι → unifOnA) : Prop :=
  ∀ l, R.FilterExp2 (x l) ∧ R.logLeRk2 (fun i => Real.log (max 1 |(x l i : ℝ)|)) < τ l
def LogMaxCond (R : UFTopUnif) (x : ι → unifOnA) : Prop :=
  ∀ l, R.FilterExp2 (x l) ∧ R.logLeRk2 (fun i => Real.log (max 1 |(x l i : ℝ)|)) = 0
def residueFieldValSubring (i m : ℕ) (x : ι → unifOnA) : ι → ZMod m := fun l => (x l i : ZMod m)
variable [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
structure MatrixDepTightData (X : mat7) (R : UFTopUnif) (τ : ι → ℝ≥0) : Type 1 where
  𝔏 : Type
  [rk : CRL 𝔏]
  val : DepTight dep (ι → unifOnA) → 𝔏
  Tight : (ι → unifOnA) → Set 𝔏
  ixA : (ℕ → ℕ) → ℝ → 𝔏 → 𝔏 → ℝ
  val_inv : ∀ y s t β, NatAbsMin R τ y → s ≤ t → val ⟨y, s, t, β⟩ = val ⟨0, s, t, β⟩
  corner : ∀ (t : InrD dep → ℝ≥0) S, (∀ β, S ≤ val ⟨0, 0, Pi.single β 1, 0⟩) → S ≤ val ⟨0, 0, t, 0⟩
  valuationPrimesMembership : ∀ x : DepTight dep (ι → unifOnA), NatAbsMin R τ x.y → x.ElimInr2 → val x ∈ Tight x.y
  valuationPrimesMembership_2 : ∀ x : DepTight dep (ι → unifOnA), LogMaxCond R x.y → x.ElimInr2 → val x ∈ Tight 0
  hTightMembership_2 : ∀ z, NatAbsMin R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊔ S' ∈ Tight z
  hTightMembership : ∀ z, NatAbsMin R τ z → ∀ S ∈ Tight z, ∀ S' ∈ Tight z, S ⊓ S' ∈ Tight z
  finBd2 : ∀ u g S S', (valSr.fin u).SrLam R → 0 ≤ g → ixA u g S S' ≤
      (valSr.fin u).depth R * g * RLat.rel S S'
  addBd25 : ∀ u g S S' S'', (valSr.fin u).SrLam R → 0 ≤ g → ixA u g S S'' ≤ ixA u g S S' + ixA u g S' S''
  valLeAdd2 : ∀ u g z S', (valSr.fin u).SrLam R → 0 ≤ g → NatAbsMin R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    ixA u g (S₁ ⊔ S₂) S' ≤ ixA u g S₁ S' + ixA u g S₂ S'
  valLeAdd : ∀ u g z S, (valSr.fin u).SrLam R → 0 ≤ g → NatAbsMin R τ z → ∀ S₁ ∈ Tight z, ∀ S₂ ∈ Tight z,
    ixA u g S (S₁ ⊓ S₂) ≤ ixA u g S S₁ + ixA u g S S₂
  con : ∀ u g z s β (l : ι), dep l = 1 → (valSr.fin u).SrLam R → 0 < (valSr.fin u).depth R →
      2 * (valSr.fin u).depth R < τ l →
    0 ≤ g → NatAbsMin R τ z → z l = coeffEqSupp u → (∀ b, s b = if InrD.submatId b = l then 1 else 0) →
    ixA u g (val ⟨z, s, 0, β⟩) (val ⟨0, s, 0, β - g⟩) ≤ 0
  finLeSum : ∀ {κ : Type} [Fintype κ] (u : κ → ℕ → ℕ) (g : κ → ℝ) z (ω : ι → ℝ≥0)
      (γ : ℝ) S K,
    (∀ f, (valSr.fin (u f)).SrLam R ∧ 0 ≤ g f) →
        Pairwise (fun f f' => (valSr.fin (u f)).LinearIndependentCond_2 R (.fin (u f'))) →
    NatAbsMin R τ z → (∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) → ω ≠ 0 → 0 ≤ γ → S ∈ Tight z →
        K ∈ Tight 0 →
    S ≤ val ⟨0, 0, fun β => ω (InrD.submatId β), 0⟩ → (S ⊔ K) ⊓ val ⟨0, 0, fun β => ω (InrD.submatId β), γ⟩ ≤ K →
    (∑ f, (valSr.fin (u f)).depth R * g f - γ) * RLat.rel S K ≤ ∑ f, ixA (u f) (g f) S K
  W : ∀ P : Nat.Primes, ResGeo.ResGG P
  ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (W p.2) R.n
  σ : ℕ × Nat.Primes → ℝ
  E : ∀ p : ℕ × Nat.Primes, mat2 dep → ResGeo.MSS → ZMod ((p.2 : ℕ) ^ R.n)
  ex : ∀ᶠ p in R.filterPrimes, X p.2 (W p.2) R.n (ζ p) (σ p ^ 2) ∧ ResGeo.LocU fun ω α => E p α ω
  facBd : Tendsto σ R.filterPrimes atTop
  small : ∀ C : ℝ, ∀ᶠ p in R.filterPrimes, (C * σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ)
  red : ∀ x x' : sm6 (DepTight dep (ι → unifOnA)), x.ForAllA (fun a => NatAbsMin R τ a.y ∧ a.ElimInr2) →
    x'.ForAllA (fun a => NatAbsMin R τ a.y ∧ a.ElimInr2) →
    Tendsto (fun p : ℕ × Nat.Primes => RLat.rel
        ((x.map (DepTight.map (residueFieldValSubring p.1 _))).eval (prodGt2 (ζ p) (E p) (σ p)))
      ((x'.map (DepTight.map (residueFieldValSubring p.1 _))).eval (prodGt2 (ζ p) (E p) (σ p)))) R.filterPrimes
      (𝓝 (RLat.rel (x.eval val) (x'.eval val)))
private abbrev fieldProjectionType38138 {T : Sort*} (_ : T) := T
instance fieldProjection38138Aux1Part0 : fieldProjectionType38138 @MatrixDepTightData.rk := @MatrixDepTightData.rk
variable {dep}
def MatrixDepTightData.eval {X : mat7} {R : UFTopUnif} {τ : ι → ℝ≥0} (W : MatrixDepTightData dep X R τ) (s : UFRep)
    {V : Type} (Y : V → ι → unifOnA)
    (x : sm6 (IhCases ι V)) : W.𝔏 :=
  (x.accCard fun a => UFRep.S dep s (ptA Y a)).eval W.val
end PairUpper
section Mod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : ResGeo.ResGG p} {n : ℕ}
def relDep (s : UFRep) (ζ : Ultralimits.BotCases W n) (E : mat2 dep → ResGeo.MSS → ZMod (p ^ n)) (σ : ℝ) : ℝ :=
  RLat.rel ((UFRep.M dep s (V := ι → ZMod (p ^ n))).eval (prodGt2 ζ E σ))
      ((UFRep.psIdl dep s (V := ι → ZMod (p ^ n))).eval (prodGt2 ζ E σ))
end Mod
end Arithmetic.G
end
end
/- P.M81763 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.DepthAsymptoticsTheory
open AsymptoticsMeasureRealNonnegTheory
variable {R : UFTopUnif} {σ : Type} [Fintype σ]
noncomputable def sqrtBd (R : UFTopUnif) (z : σ → ℕ → ℝ) : Set (ℕ → ℝ) :=
  Set.range fun p : σ × ℕ => fun i => z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)
omit [Fintype σ] in
theorem towerConstantsSqrtBound (z : σ → ℕ → ℝ) (α : σ) : LimitGeometry.TowerConstsAux R (sqrtBd R z) (z α) := fun k => ⟨(α, k), rfl⟩
def DerMid (W : LimitGeometry R) (Z : σ → smVarieties) (z : σ → ℕ → ℝ) (k : σ → ℕ) (a : σ × Fin R.n → ℝ≥0) (e : ℝ) : Prop :=
  ∀ (P : ℕ → ℕ) (Z₂ : σ → smVarieties), (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) → W.ValH (sqrtBd R z) P →
    R.LocMeasureCond_2 Z₂ z → (∀ α, R.RealZMODCond (fun i => P i ^ k α) (Z α) (Z₂ α)) →
    dist (W.ν (.fin P) (W.K Z a)) (W.ν (.fin P) (W.K Z₂ a)) ≤ e
theorem mulLeCard2 {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) {m : ℕ} {u : Fin m → ℕ → ℕ} (h0 : ∀ b i, 0 < u b i)
    {w : ℝ} (hw : 0 < w) (hu : ∀ b, Tendsto (fun i => Real.log (u b i) / R.J i) (R.U : Filter ℕ) (𝓝 w))
    (hcop : ∀ i, Pairwise fun b b' => Nat.Coprime (u b i) (u b' i)) {k : σ → ℕ} (hk : ∀ α, 0 < k α)
    (ht : ∀ α, m * (k α * w) < R.logLeRk2 (z α)) :
    ∃ H : Fin m → Set ProjVarsAux, UFTopUnif.ProjectiveVarietiesPairwiseCond H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, R.RealZMODCond (fun i => u b i ^ k α) (Z α) (g • Z α) := by
  have hkjA := fun α => tendstoGtLog_15 Finset.univ h0 hu (k α)
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hkjA
  refine projectiveVarietiesMemReal h.1 (fun b α i => u b i ^ k α) ?_
    (h.detNeMap (fun α i => ∏ b, u b i ^ k α) (fun α i => ?_) (fun α => filterUpwardsEventually (hkjA α)) fun α => ?_)
  · filter_upwards [eventually_all.2 fun b => filterAux_17 hw (hu b)] with i hi
    exact ⟨fun b α => (hi b).trans (Nat.le_self_pow (hk α).ne' _),
      fun α b b' h => Nat.Coprime.pow _ _ (hcop i h)⟩
  · exact Finset.prod_pos fun b _ => pow_pos (h0 b i) _
  · exact Or.inr ((UFTopUnif.limsupReal (hkjA α)).trans_lt (ht α))
theorem mvPId10 (W : LimitGeometry R) {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) {k : σ → ℕ} {a : σ × Fin R.n → ℝ≥0}
    {e : ℝ} (st : DerMid W Z z k a e) {Ps : ℕ → Finset ℕ} (hIcoInclusion : ∀ i, Ps i ⊆ R.subA i)
    (hgood : ∀ P : ℕ → ℕ, (∀ᶠ i in (R.U : Filter ℕ), P i ∈ Ps i) → W.ValH (sqrtBd R z) P)
    (ok : (valSr.fin fun i => ∏ P ∈ Ps i, P).SrLam R) (G : Subgroup ProjVarsAux)
    (hG : ∀ g ∈ G, ∀ α, R.RealZMODCond (fun i => (∏ P ∈ Ps i, P) ^ k α) (Z α) (g • Z α)) :
    ∃ p : W.B (.fin fun i => ∏ P ∈ Ps i, P), (∀ g ∈ G, g • p = p) ∧ dist p (W.ν _ (W.K Z a)) ≤ e := by
  have : IsIsometricSMul G (W.B (.fin fun i => ∏ P ∈ Ps i, P)) := ⟨fun g => isometry_smul _ (g : ProjVarsAux)⟩
  obtain ⟨p, fix, opTgt⟩ := CAT0.distLeR (G := G) (W.ν (.fin fun i => ∏ P ∈ Ps i, P) (W.K Z a)) e
    fun g => by
      rw [Subgroup.smul_def, ← W.subgroupEquiv_5 _ _ _ ok, W.impSmulGt _ _ _ fun α => ⟨_, h.addGtLog α⟩, dist_comm]
      refine W.distLeE Ps _ _ _ (fun i P hP => (Finset.mem_filter.1 (hIcoInclusion i hP)).2) ok fun P hP => ?_
      refine st P _ (hP.mono fun i hi => hIcoInclusion i hi) (hgood P hP) (h.smul g) fun α => ?_
      exact realZMODCond_5 (hG g g.2 α) (hP.mono fun i hi => pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem _ hi) _)
  exact ⟨p, fun g hg => fix ⟨g, hg⟩, opTgt⟩
theorem unionEqNumField {a' b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a' b c) {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) {k : σ → ℕ}
    {a : σ × Fin R.n → ℝ≥0} {e : ℝ} (st : DerMid W.toLimitGeometry Z z k a e) (hk : ∀ α, 0 < k α) (m : ℕ) {w : ℝ}
    (hw : 0 < w) (ht : ∀ α, m * (k α * w) < R.logLeRk2 (z α)) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (valSr.fin (u β)).SrLam R ∧ (valSr.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∃ H : Fin m → Set ProjVarsAux, UFTopUnif.ProjectiveVarietiesPairwiseCond H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ (W.K Z a)) ≤ e := by
  obtain ⟨𝒢, hIcoInclusion, hDepGtE, hgood⟩ := W.good (sqrtBd R z) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, -, hTendstoGtLog⟩ :=
    R.pairwiseGtDisjoint_2 𝒢 hIcoInclusion hDepGtE 1 (UFTopUnif.cGt 1) (fun _ => one_pos) m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (hIcoInclusion i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, hcongrA⟩ := mulLeCard2 h (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw hTendstoGtLog hcop hk ht
  have point := fun β => (hH.projectiveVarietiesEq β).elim fun G hG => (mvPId10 W.toLimitGeometry h st
    (fun i => (hPs β i).trans (hIcoInclusion i)) (fun P hP => hgood P (hP.mono fun i hi => hPs β i hi))
    (finAux_6 hw (hTendstoGtLog β)) G fun g hg α => hcongrA β g (hG ▸ hg) α).imp fun p hp =>
      And.intro (fun g (hg : g ∈ H β) => hp.1 g (by rwa [← hG] at hg)) hp.2
  choose pt fix opTgt using point
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨finAux_6 hw (hTendstoGtLog β), UFTopUnif.limsupReal (hTendstoGtLog β)⟩, hcop,
    fun β i => ?_, ⟨H, hH, fix⟩, opTgt⟩
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP P' hP' h => ?_)
    fun P hP => (prime β i P hP).squarefree
  exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (prime β i P hP) (prime β i P' hP')).2 h)
end APF.Ultralimits.DepthAsymptoticsTheory
end
/- P.M96906 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.DepthAsymptoticsTheory
open AsymptoticsMeasureRealNonnegTheory
variable {R : UFTopUnif} {σ : Type} [Fintype σ]
theorem distBd82 (W : LimitGeometry R) {Z : σ → smVarieties} (h : LimitGeometry.FamA R Z) :
    ∃ C : ℝ, ∀ a a' : σ × Fin R.n → ℝ≥0, (∀ p, |(a p : ℝ) - a' p| ≤ 1) → dist (W.K Z a) (W.K Z a') ≤ C := by
  refine ⟨√(∑ _α : σ, ∑ j : Fin R.n, ∑ j' : Fin R.n, (min (j : ℕ) j' + 1) * W.κ), fun a a' ha => ?_⟩
  refine Real.le_sqrt_of_sq_le ?_
  rw [W.distEqMin h]
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
  refine mul_le_of_le_one_left (mul_nonneg (by positivity) W.hValuePos_7.le) ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans (ha _)
omit [Fintype σ] in
theorem elimSmulApply (o : σ → Fin R.n) (t : σ → ℝ≥0) (r : ℕ) (p : σ × Fin R.n) :
    |(elimAux_19 o (fun α => (⌊(r : ℝ) * t α⌋₊ : ℝ≥0)) p : ℝ) - ((r : ℝ≥0) • elimAux_19 o t) p| ≤ 1 := by
  simp only [elimAux_19, elim7, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · push_cast
    have h₁ := Nat.floor_le (show (0 : ℝ) ≤ r * t p.1 by positivity)
    have h₂ := Nat.lt_floor_add_one ((r : ℝ) * t p.1)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp
theorem distStrictBd (W : LimitGeometry R) {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, 0 < t α) {e : ℝ} (he : 0 < e) :
    ∃ (r : ℕ) (k : σ → ℕ), 0 < r ∧ (∀ α, 0 < k α ∧ (k α : ℝ) ≤ r * t α) ∧
      DerMid W Z z k (elimAux_19 o fun α => k α) (e * r) ∧
      dist (W.K Z (elimAux_19 o fun α => k α)) ((r : ℝ≥0) • W.K Z (elimAux_19 o t)) ≤ e * r := by
  have evalEqZero_3 := LimitGeometry.FamA.famAux_2 h
  obtain ⟨C, hC⟩ := distBd82 W evalEqZero_3
  have facBd : ∀ {s : ℝ}, 0 < s → ∀ c : ℝ, ∀ᶠ r : ℕ in atTop, c ≤ r * s := fun hs c =>
    (tendsto_natCast_atTop_atTop.atTop_mul_const hs).eventually_ge_atTop c
  obtain ⟨r, hr, one, signE, step⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun α =>
    facBd (NNReal.coe_pos.2 (ht α)) 1).and ((facBd he C).and (W.realZMODCondLeMul (σ := σ) (∑ α, t α) he)))).exists
  have hk : ∀ α, (⌊(r : ℝ) * t α⌋₊ : ℝ) ≤ r * t α := fun α => Nat.floor_le (by positivity)
  refine ⟨r, fun α => ⌊(r : ℝ) * t α⌋₊, hr, fun α => ⟨Nat.floor_pos.2 (one α), hk α⟩,
    fun P Z₂ hP hg h₂ hc => step o _ (fun α => (hk α).trans ?_) hP hg (towerConstantsSqrtBound z) h h₂ hc, ?_⟩
  · exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun α => (t α : ℝ)) (fun α _ => (t α).coe_nonneg) (Finset.mem_univ α))
      r.cast_nonneg
  · rw [← W.combEqFamEq evalEqZero_3, mul_comm e]
    exact (hC _ _ (elimSmulApply o t r)).trans signE
theorem tNeZMod {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c) {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.logLeRk2 (z α)) {e v : ℝ} (he : 0 < e) (hvAux : 0 < v) :
    ∃ τ : W.toLimitGeometry.CharZeroInj, τ.m * v ≤ 1 ∧ τ.𝔞 = v * (idealEqLog (W.K Z (elimAux_19 o t)) + 2 * e) ∧
      ∀ x, matA x (W.K Z (elimAux_19 o t)) - (v * idealEqLog (W.K Z (elimAux_19 o t)) + 2 * e) * idealEqLog x ≤ τ.mvP4 x := by
  set ω := W.K Z (elimAux_19 o t)
  obtain ⟨r, k, hr, hk, st, close⟩ := distStrictBd W.toLimitGeometry h o (fun α => (ht α).1) he
  obtain ⟨m, hm, hm'⟩ := expBound_23 one_pos hvAux
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hkjA : ∀ α, m * (k α * (v / r)) < R.logLeRk2 (z α) := fun α => by
    have hα : (0 : ℝ) < t α := (ht α).1
    calc m * (k α * (v / r)) ≤ m * (r * t α * (v / r)) := by gcongr; exact (hk α).2
      _ = m * v * t α := by field_simp
      _ < 1 * t α := by gcongr
      _ ≤ R.logLeRk2 (z α) := (one_mul _).trans_le (ht α).2
  obtain ⟨u, pt, ok, isRelBind, squarefreePull, fixed, opTgt⟩ := unionEqNumField W h st (fun α => (hk α).1) m (div_pos hvAux hr') hkjA
  have valuationIff_2 : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • ω)) ≤ r * (2 * e) := fun β => by
    have := (dist_triangle _ _ _).trans (add_le_add (opTgt β) ((W.hDistBound _ _ _ (ok β).1).trans close))
    linarith
  have hValBd : ∀ β, (valSr.fin (u β)).depth R * dist (pt β) (W.ν _ 0) ≤ v * (idealEqLog ω + 2 * e) := fun β => by
    have h₁ := distLeAdd_21 W.toLimitGeometry (ok β).1 _ _ (valuationIff_2 β)
    rw [(ok β).2, div_mul_eq_mul_div, div_le_iff₀ hr', mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans_eq ?_) hvAux.le
    rw [NNReal.coe_natCast, ← mul_add, mul_comm]
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => isRelBind i h, squarefreePull, fixed, _, hValBd⟩,
    hm.le, rfl, fun x => ?_⟩
  have one : ∀ β, v * (matA x ω - 2 * e * idealEqLog x) ≤ (valSr.fin (u β)).depth R * W.limTop _ x (pt β) := fun β => by
    rw [(ok β).2]
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (matrixBound_96 W.toLimitGeometry (ok β).1 x _ _ (valuationIff_2 β)) (div_pos hvAux hr').le)
    rw [NNReal.coe_natCast]
    field_simp
  have total := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, mul_sub] at total
  refine le_trans ?_ total
  have round : (1 - m * v) * matA x ω ≤ v * (idealEqLog x * idealEqLog ω) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (MetricCone.matLeMul x ω) (abs_nonneg _) hvAux.le
  have tail : m * v * (2 * e * idealEqLog x) ≤ 2 * e * idealEqLog x :=
    mul_le_of_le_one_left (mul_nonneg (by positivity) dist_nonneg) hm.le
  linarith
theorem powPos_3 (M A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists
theorem powBoundAux_174 {m v : ℝ} (hm : 0 ≤ m) (hvAux : 0 < v) (h : m * v ≤ 1) : m ^ (3 / 4 : ℝ) * v ≤ v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hvAux]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm hvAux.le]
  exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one (by positivity) h (by norm_num))
end APF.Ultralimits.DepthAsymptoticsTheory
end
/- P.M01155 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace DistGtValSubringFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c) {σ : Type} [Fintype σ]
theorem boundLeMvPoly {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.logLeRk2 (z α))
    {ε : ℝ} (hε : 0 < ε) : ∃ τ : W.toLimitGeometry.CharZeroInj, τ.bound ≤ ε ∧
      ∀ x, matA x (W.K Z (elimAux_19 o t)) - ε * idealEqLog x ≤ τ.mvP4 x := by
  set M := idealEqLog (W.K Z (elimAux_19 o t))
  have hM : 0 ≤ M := dist_nonneg
  obtain ⟨v, hvAux, hv₁, hv₂⟩ := DepthAsymptoticsTheory.powPos_3 M (5 * (M + 2 * (ε / 4))) (half_pos hε)
  obtain ⟨τ, count, hValBd, mvP4⟩ := DepthAsymptoticsTheory.tNeZMod W h o ht (e := ε / 4) (by positivity) hvAux
  refine ⟨τ, ?_, fun x => le_trans ?_ (mvP4 x)⟩
  · calc τ.bound = 5 * (M + 2 * (ε / 4)) * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) := by
          rw [LimitGeometry.CharZeroInj.bound, hValBd]
          ring
      _ ≤ 5 * (M + 2 * (ε / 4)) * v ^ (1 / 4 : ℝ) := by
          gcongr 5 * _ * ?_
          exact DepthAsymptoticsTheory.powBoundAux_174 τ.m.cast_nonneg hvAux count
      _ ≤ ε := by linarith
  · gcongr
    linarith
theorem distNonnegLeOfForallPosLeAddLe {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.logLeRk2 (z α))
    (x : W.X) : matA x (W.K Z (elimAux_19 o t)) ≤ W.D x := by
  have hx : 0 ≤ idealEqLog x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, bound, mvP4⟩ := W.boundLeMvPoly h o ht (ε := δ / (2 * idealEqLog x + 1)) (by positivity)
  have small : δ / (2 * idealEqLog x + 1) * (2 * idealEqLog x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.hMvPolyLeBound τ x, mvP4 x, mul_le_mul_of_nonneg_right bound hx]
end DistGtValSubringFilterDepth
end APF.Ultralimits
end
/- P.M67495 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsIsLittleOLogIdAtTopTheory
open UFTopUnif
variable {R : UFTopUnif} {a b c : ℕ → ℕ}
variable {r : ℕ} {𝔭 𝔮 : valSr} {u v w : ℕ → ℕ}
theorem multiplicityBound (hWeightedHomogComponent : 𝔭.SrLam R) : ∀ᶠ i in (R.U : Filter ℕ), (𝔭.finInf i : ℝ) ≤ 𝔭.u i := by
  filter_upwards [hWeightedHomogComponent.1] with i hu
  cases 𝔭 with
  | fin u => simp [valSr.finInf, valSr.u]
  | inf u => simpa [valSr.finInf] using one_le_two.trans hu
variable (W : DistGtValSubringFilterDepth R a b c)
end APF.Ultralimits.AsymptoticsIsLittleOLogIdAtTopTheory
end
/- P.M27372 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.AsymptoticsMeasureRealNonnegTheory
open UFTopUnif
variable {R : UFTopUnif}
theorem xLeY_5 {x y : ℝ} (K : ℝ) (h : ∀ ε : ℝ≥0, 0 < ε → ε ≤ 1 → x ≤ y + ε * K) : x ≤ y := by
  have lim : Tendsto (fun ε : ℝ≥0 => y + ε * K) (𝓝[>] 0) (𝓝 y) :=
    ((by fun_prop : Continuous fun ε : ℝ≥0 => y + ε * K).tendsto' 0 y (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)] with ε pos le
  exact h ε pos le
theorem filterAux_36 {f g : ℕ → ℝ} {s t : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (hg : Tendsto (fun i => g i / R.J i) (R.U : Filter ℕ) (𝓝 t)) (h : s < t) :
    ∀ᶠ i in (R.U : Filter ℕ), f i ≤ g i := by
  filter_upwards [hf.eventually_lt hg h, IdxDiscrete.valuePos_18] with i hi hJA
  exact ((div_lt_div_iff_of_pos_right hJA).1 hi).le
theorem filterIsLittleOPowLogIdAtTop {f : ℕ → ℝ} {s : ℝ} (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s))
    (h0 : 0 < s) (h2 : s < 2) : R.FilterLogCond f :=
  (tEq_2 (filterAux_36 ((Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendstoFilter)
    hf h0) h2 hf).1
theorem belowGtExp {Y : smVarieties} (hY : R.MatDer Y) {f : ℕ → ℝ} {s : ℝ}
    (hf : Tendsto (fun i => f i / R.J i) (R.U : Filter ℕ) (𝓝 s)) (h0 : 0 < s) :
    R.BelowA Y fun i => Real.exp (f i) / R.J i := by
  refine FilterRealCond.mono' (hY (s / 2) (half_pos h0)) (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [filterAux_36 (AsymptoticsIsLittleOLogIdAtTopTheory.tendstoGtLog_18 (s / 2) 1) hf (half_lt_self h0), IdxDiscrete.valuePos_18] with i hi hJA
  refine measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine lt_of_le_of_lt ?_ hω
  rw [le_div_iff₀ hJA, ← Real.exp_log hJA, ← Real.exp_add, Real.exp_log hJA]
  exact Real.exp_le_exp.2 (by linarith)
theorem indMono {Z Y : smVarieties} {z} (hZImpl : R.MesUnif Z z) (hz : 0 < R.logLeRk2 z) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.MatDer Y) : R.MesUnif (Z + Y) z := by
  have ind : R.ProdRealCond Z fun _ : Unit => Y := by
    refine hi.mono (fun _ => valNonneg27 _ _) fun i => ?_
    have := ciSupLeApplyLe (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i)))
      (Prod.map id fun y (_ : Unit) => y)
    rwa [Measure.map_map Measurable.of_discrete ((msA (hZImpl.1 () i)).prodMk (msA (hY i))),
      ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
      Measure.map_map Measurable.of_discrete (msA (hY i))] at this
  refine (addGt_9 hZImpl (fun _ => hY) ind (fun _ y => y ()) ⟨1, ?_⟩).1
  simpa only [one_mul] using belowGtExp hb (hZImpl.2.1 ()).tendstoGtTop5 hz
theorem valEqS {s : ℝ} (hs : 0 < s) : ∃ u, (valSr.inf u).SrLam R ∧ (valSr.inf u).depth R = s := by
  let u : ℕ → ℕ := fun i => ⌈Real.exp (s * R.J i)⌉₊
  have low : ∀ i, Real.exp (s * R.J i) ≤ u i := fun i => Nat.le_ceil _
  have up : ∀ᶠ i in (R.U : Filter ℕ), (u i : ℝ) ≤ Real.exp (s * R.J i + 1 * Real.log (R.J i)) := by
    filter_upwards [tendstoFilter.eventually_ge_atTop 2] with i hJA
    have one : 1 ≤ Real.exp (s * R.J i) := Real.one_le_exp (by positivity)
    have ceil : (u i : ℝ) < Real.exp (s * R.J i) + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
    rw [one_mul, Real.exp_add, Real.exp_log (by positivity)]
    nlinarith
  have depth : (valSr.inf u).depth R = s := by
    refine UFTopUnif.limsupReal
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' (AsymptoticsIsLittleOLogIdAtTopTheory.tendstoGtLog_18 s 0) (AsymptoticsIsLittleOLogIdAtTopTheory.tendstoGtLog_18 s 1) ?_ ?_)
    · filter_upwards [IdxDiscrete.valuePos_18] with i hJA
      refine div_le_div_of_nonneg_right ?_ hJA.le
      rw [zero_mul, add_zero]
      exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (low i))).2 (low i)
    · filter_upwards [up, IdxDiscrete.valuePos_18] with i hi hJA
      exact div_le_div_of_nonneg_right ((Real.log_le_iff_le_exp ((Real.exp_pos _).trans_le (low i))).2 hi) hJA.le
  refine ⟨u, ⟨?_, ⟨s + 1, ?_⟩, fun _ _ => depth ▸ hs⟩, depth⟩
  · filter_upwards [IdxDiscrete.valuePos_18] with i hJA
    exact Nat.lt_ceil.2 (by simpa using mul_pos hs hJA)
  · filter_upwards [up, IdxDiscrete.valuePos_18] with i hi hJA
    rw [Int.cast_natCast, Nat.abs_cast]
    refine hi.trans (Real.exp_le_exp.2 ?_)
    linarith [Real.log_le_self hJA.le]
noncomputable def zModGtSub (R : UFTopUnif) (𝔭 : valSr) (z : ℕ → ℝ) (α : ℕ) (i : ℕ) : ℝ :=
  z i - α * (Real.log (𝔭.u i) + 5 * Real.log (R.J i))
variable {𝔭 : valSr} {z : ℕ → ℝ}
theorem zEq_31 : zModGtSub R 𝔭 z 0 = z := by
  funext i
  simp [zModGtSub]
private theorem tendstoGtLog2 (hWeightedHomogComponent : 𝔭.SrLam R) (k : ℝ) : Tendsto
    (fun i => (Real.log (𝔭.u i) + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 (𝔭.depth R)) := by
  simpa only [add_div, mul_div_assoc, mul_zero, add_zero, valSr.depth] using
    hWeightedHomogComponent.2.1.filterGtLog.1.add (AsymptoticsIsLittleOLogIdAtTopTheory.tendstoGtLog_16.const_mul k)
theorem tendstoGtFilter_2 (hWeightedHomogComponent : 𝔭.SrLam R) (hz : R.FilterLogCond z) (α : ℕ) :
    Tendsto (fun i => zModGtSub R 𝔭 z α i / R.J i) (R.U : Filter ℕ) (𝓝 (R.logLeRk2 z - α * 𝔭.depth R)) := by
  simpa only [zModGtSub, sub_div, mul_div_assoc] using hz.tendstoGtTop5.sub ((tendstoGtLog2 hWeightedHomogComponent 5).const_mul (α : ℝ))
variable {a b c : ℕ → ℕ} (W : DistGtValSubringFilterDepth R a b c)
theorem univA (hn : 0 < R.n) (hWeightedHomogComponent : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) (hz : R.FilterLogCond z) {ρ : ℕ}
    (hρ : (ρ + 1) * 𝔭.depth R < R.logLeRk2 z) : W.toLimitGeometry.DepLamCond 𝔭 Set.univ ρ (zModGtSub R 𝔭 z) := by
  have above : ∀ α ≤ ρ, 𝔭.depth R < R.logLeRk2 z - α * 𝔭.depth R := fun α hα => by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hα) hd.le
    linarith
  have size : ∀ α ≤ ρ, R.FilterLogCond (zModGtSub R 𝔭 z α) := fun α hα =>
    filterIsLittleOPowLogIdAtTop (tendstoGtFilter_2 hWeightedHomogComponent hz α) (hd.trans (above α hα))
      ((sub_le_self _ (by positivity)).trans_lt hz.valueNonneg_55.2)
  refine ⟨fun α hα => ⟨trivial, size α hα⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine W.univAux_8 hn hWeightedHomogComponent hd (size α hα.le) (size _ hα) ?_ (Eventually.of_forall fun i => le_of_eq ?_)
    · simpa only [one_mul] using filterAux_36 (tendstoGtLog2 hWeightedHomogComponent 1) (tendstoGtFilter_2 hWeightedHomogComponent hz _) (above (α + 1) hα)
    · simp only [zModGtSub]
      push_cast
      ring
  · filter_upwards [AsymptoticsIsLittleOLogIdAtTopTheory.multiplicityBound hWeightedHomogComponent, hWeightedHomogComponent.1, tendstoFilter.eventually_ge_atTop 1] with i hm hu hJA
    have e : zModGtSub R 𝔭 z α i = Real.log (R.J i ^ 5 * 𝔭.u i) + zModGtSub R 𝔭 z (α + 1) i := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
      simp only [zModGtSub]
      push_cast
      ring
    rw [e, Real.exp_add, Real.exp_log (by positivity)]
    calc R.J i * 𝔭.finInf i * _ ≤ R.J i * 𝔭.u i * _ := by gcongr
      _ ≤ _ := by
        gcongr
        exact le_self_pow₀ hJA (by norm_num)
end APF.Ultralimits.AsymptoticsMeasureRealNonnegTheory
end
