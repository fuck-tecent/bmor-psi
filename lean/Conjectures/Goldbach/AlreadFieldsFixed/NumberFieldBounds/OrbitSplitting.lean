import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ScaleBounds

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

/-! 拆分轨道中的点，追踪映射前后的距离与维数。 沿指定滤子选取尺度，使估计中所需的不等式最终同时成立。 对不同素数处的剩余几何统一选取点与约化映射。 -/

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

/-- 以 k * ε 为上界。 -/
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

/-- 选取 ζ 使 L.stepSub_2 ζ ≠ ∞。 -/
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

/-- 以 100 * (m + 1) 为上界。 -/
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

/- P.M27192 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA

variable {K : Type} [Field K] [Infinite K] {W : GsGeo K}

theorem distBound_69 (L : SubHom W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ} (hValuePos_4 : 0 ≤ ϑ)
    (g : MixRen) {z z' : ι → W.M.F} {ξ finIdx : L2F L.S} (h : L.StepSubSubalgebraEndCond ν ϑ z ξ) (h' : L.StepSubSubalgebraEndCond ν ϑ z' finIdx) {δ : ℝ}
    (hd : ∀ i, dist (g • z i) (z' i) ≤ δ)
    (hπ : ∃ π R, UnivFilterH ν π ∧ 0 < ϑ ∧ 0 ≤ R ∧ 2 * R * π ≤ ϑ ∧ ∀ i, StepH (z i) R) (c : K) :
    dist (g • L.evalEq_14 c ξ) (L.evalEq_14 c finIdx) ≤ δ := by
  obtain ⟨π, R, hν, pos, hR, hπ, hz⟩ := hπ
  obtain ⟨Ψ, ev, -, -, push⟩ := InjNat.subEqApp L g
  obtain ⟨ζ, hζ, -⟩ := L.exMatIsUnit hν pos hR hπ (fun i => g • z i) fun i => (stepH3 (δ := 0) g).1 (hz i)
  rw [← ev, ← push ν ϑ z ξ ζ hValuePos_4 h hζ]
  exact (L.distBound_40 c ζ finIdx).trans ((hζ.evalBd h').trans (Finset.expect_le Finset.univ_nonempty fun i _ => hd i))
theorem submodMatrix_47 (L : SubHom W.M W.mass) {ι Γ : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ : ℝ} (hValuePos_4 : 0 ≤ ϑ)
    {Z : MSS → Γ} {z : ι → W.M.F} (hz : ∀ i, StabFix Z (z i)) {ξ : L2F L.S} (h : L.StepSubSubalgebraEndCond ν ϑ z ξ) (c : K) :
    StabFix Z (L.evalEq_14 c ξ) := fun g hg => by
  obtain ⟨Ψ, ev, -, -, push⟩ := InjNat.subEqApp L g
  rw [← ev, ← push ν ϑ z ξ ξ hValuePos_4 h (by simpa only [hz _ g hg] using h)]

private theorem lamBound_30 (c : ℕ) : ∀ᶠ s : Sc in subIff2, 20 ≤ s.lam ∧ 0 < s.J ∧ ∃ N : ℕ, 0 < N ∧
    (s.lam ^ c) ^ 2 ≤ N * s.tiA (c + 1) ^ 2 ∧ 16 * s.J⁻¹ * N ^ 2 * (s.lam ^ c) ^ 4 ≤ s.tiA (c + 1) ^ 2 := by
  filter_upwards [cLeLam 20, cBd 1, lamBd 64 (14 * c + 6)] with s hl hJ₁ hJA
  have pos : 0 < s.lam := by linarith
  have one : 1 ≤ s.lam ^ (4 * c + 2) := one_le_pow₀ (by linarith)
  have low := Nat.le_ceil (s.lam ^ (4 * c + 2))
  have up : (⌈s.lam ^ (4 * c + 2)⌉₊ : ℝ) ≤ 2 * s.lam ^ (4 * c + 2) := by
    linarith [Nat.ceil_lt_add_one (zero_le_one.trans one)]
  refine ⟨hl, by linarith, ⌈s.lam ^ (4 * c + 2)⌉₊, Nat.ceil_pos.2 (by positivity), ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right low (sq_nonneg _))
    rw [Sc.tiA, inv_pow]
    field_simp
    ring
  · calc _ ≤ 16 * (64 * s.lam ^ (14 * c + 6))⁻¹ * (2 * s.lam ^ (4 * c + 2)) ^ 2 * (s.lam ^ c) ^ 4 := by gcongr
      _ = s.tiA (c + 1) ^ 2 := by rw [Sc.tiA, inv_pow]; field_simp; ring

/-- 以 100 * (m + 1) 为上界。 -/
theorem split (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ {K : Type} [Field K] [Infinite K] (W : GsGeo K) [W.IsDense]
    (L : SubHom W.M W.mass) {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] (ν : ι → K) (ϑ R m : ℝ)
    (E : MSS → Γ) (Z : MSS → Δ) (x ptSm z : ι → W.M.F) (x₀ : W.M.F) (c₀ : K) (χ mvPolyAux_1018 ξ : L2F L.S),
    UnivFilterH ν s.J⁻¹ → s.tiA c ≤ ϑ → R ≤ s.lam ^ c → 0 ≤ m → LocU E → Indep E Z →
    (∀ i, IsPolar (x i) ∧ StabFix E (x i) ∧ StepH (ptSm i) R ∧ dist (ptSm i) (x i) ≤ s.tiA (c + 1)) → IsPolar x₀ → StabFix E x₀ →
    (∀ i, StabFix Z (z i) ∧ StepH (z i) R ∧ radius (z i) ≤ m) →
    StepH χ R → L.stepSub_2 χ ≠ ∞ → ϑ * (L.stepSub_2 χ).toReal ≤ 1 →
    (∀ i, dist (L.evalEq_14 (ν i) χ) (x i) ≤ 3) → dist (L.evalEq_14 c₀ χ) x₀ ≤ 3 →
    L.StepSubSubalgebraEndCond ν ϑ z mvPolyAux_1018 → StepH mvPolyAux_1018 R → L.StepSubSubalgebraEndCond ν ϑ (fun i => (APF.RMA.box (ptSm i) (z i))) ξ → StepH ξ (2 * R) →
    dist (L.evalEq_14 c₀ ξ) (APF.RMA.box x₀ (L.evalEq_14 c₀ mvPolyAux_1018)) ^ 2 ≤ 100 * (m + 1) := by
  filter_upwards [lamBound_30 c] with s ⟨hl, hJA, N, hN, hκ, hε⟩ K _ _ W _ L ι Γ Δ _ _ _ ν ϑ R m E Z x ptSm z x₀ c₀ χ mvPolyAux_1018 ξ
    hν hValuePos_4 hR _ hE hi hx n₀ f₀ hz hχ fin stepSub_4 opTgt distLeMul2 h₀ r₀ h r
  have pos : 0 < s.lam := by linarith
  have hLeTransEq_21 : 0 ≤ ϑ := le_trans (by unfold Sc.tiA; positivity) hValuePos_4
  have hLamEqBy_3 : 1 ≤ ϑ * s.lam ^ c := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hValuePos_4 (by positivity))
    rw [Sc.tiA, ← mul_pow, inv_mul_cancel₀ pos.ne', one_pow]
  have hτ : s.lam ^ c * s.tiA (c + 1) ≤ 1 / 20 := by
    rw [Sc.tiA, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ pos.ne', one_pow, one_mul, one_div]
    gcongr
  exact InjNat.distLeAdd_8 hν (by positivity) (one_le_pow₀ (by linarith)) hLamEqBy_3 hR hτ hN hκ hε hE hi hx n₀ f₀ hz hχ fin stepSub_4
    opTgt distLeMul2 h₀ r₀ (submodMatrix_47 L hLeTransEq_21 (fun i => (hz i).1) h₀) h r

end APF.ResGeo
end
end

/- P.M75852 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA

theorem distBound_51 {X : Type} [MetricSpace X] [MulAction MixRen X] [IsIsometricSMul MixRen X] (g : MixRen) (x y : X) :
    dist (g • x) x ≤ dist (g • y) y + 2 * dist x y := by
  linarith [dist_triangle4 (g • x) (g • y) y x, dist_smul g x y, dist_comm y x]

section
variable {K : Type} [Field K] [Infinite K] {W : GsGeo K} {ι Δ : Type} [Fintype ι]

def LowAct (L : SubHom W.M W.mass) (ν : ι → K) (ϑ R τ D : ℝ) (Z : MSS → Δ) (z : ι → W.M.F) (u : W.M.F) : Prop :=
  ∀ {Γ : Type} [Fintype Γ] (E : MSS → Γ) (x ptSm : ι → W.M.F) (x₀ : W.M.F) (χ : L2F L.S) (g : MixRen) (δ : ℝ),
    LocU E → Indep E Z → (∀ i, IsPolar (x i) ∧ StabFix E (x i) ∧ StepH (ptSm i) R ∧ dist (ptSm i) (x i) ≤ τ) → IsPolar x₀ →
    StabFix E x₀ → StepH χ R → L.stepSub_2 χ ≠ ∞ → ϑ * (L.stepSub_2 χ).toReal ≤ 1 → (∀ i, dist (L.evalEq_14 (ν i) χ) (x i) ≤ 3) →
    dist (L.evalEq_14 0 χ) x₀ ≤ 3 → (∀ i, dist (g • (APF.RMA.box (ptSm i) (z i))) (APF.RMA.box (ptSm i) (z i)) ≤ δ) →
    dist (g • (APF.RMA.box x₀ u)) (APF.RMA.box x₀ u) ≤ δ + D
end

theorem lamPos_2 : ∀ᶠ s : Sc in subIff2, 0 < s.tiA 16 ∧ 0 ≤ s.lam ∧ 2 * (2 * s.lam ^ 5) * s.J⁻¹ ≤ s.tiA 16 := by
  filter_upwards [cLeLam 1, lamBd 4 21] with s hl hJA
  have pos : 0 < s.lam := by linarith
  refine ⟨by unfold Sc.tiA; positivity, pos.le, ?_⟩
  calc _ ≤ 2 * (2 * s.lam ^ 5) * (4 * s.lam ^ 21)⁻¹ := by gcongr
    _ = s.tiA 16 := by rw [Sc.tiA, inv_pow]; field_simp; ring

/-- 逐步推得半径的比较关系。 -/
theorem arithmeticSubIff_11 : ∀ᶠ s : Sc in subIff2, ∀ {K : Type} [Field K] [Infinite K] (W : GsGeo K) [W.IsDense]
    (L : SubHom W.M W.mass) {ι Δ : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (m : ℝ) (Z : MSS → Δ)
    (z : ι → W.M.F) (mvPolyAux_1018 : L2F L.S), UnivFilterH ν s.J⁻¹ → (∀ i, StabFix Z (z i) ∧ StepH (z i) (s.lam ^ 5) ∧ radius (z i) ≤ m) →
    L.StepSubSubalgebraEndCond ν (s.tiA 16) z mvPolyAux_1018 → StepH mvPolyAux_1018 (s.lam ^ 5) →
    LowAct L ν (s.tiA 16) (s.lam ^ 5) (s.tiA 17) (20 * √(m + 1)) Z z (L.evalEq_14 0 mvPolyAux_1018) := by
  filter_upwards [split 16, lamPos_2, cLeLam 1] with s hs ⟨hValuePos_4, hl, hπ⟩ hl₁ K _ _ W _ L ι Δ _ _ ν m Z z mvPolyAux_1018 hν hz h₀ r₀
    Γ _ E x ptSm x₀ χ g δ hE hi hx n₀ f₀ hχ fin dg opTgt distLeMul2 hg
  have hm : 0 ≤ m := (valNN _).trans (hz (Classical.arbitrary ι)).2.2
  have range : ∀ i, StepH (APF.RMA.box (ptSm i) (z i)) (2 * s.lam ^ 5) := fun i => two_mul (s.lam ^ 5) ▸ (hx i).2.2.1.box (hz i).2.1
  obtain ⟨ξ, h, r⟩ := L.exMatIsUnit hν hValuePos_4 (by positivity) hπ _ range
  have close := hs W L ν _ _ m E Z x ptSm z x₀ 0 χ mvPolyAux_1018 ξ hν le_rfl (pow_le_pow_right₀ hl₁ (by norm_num)) hm hE hi hx n₀ f₀
    hz hχ fin dg opTgt distLeMul2 h₀ r₀ h r
  have close' : dist (L.evalEq_14 0 ξ) (APF.RMA.box x₀ (L.evalEq_14 0 mvPolyAux_1018)) ≤ 10 * √(m + 1) := by
    refine (abs_le_of_sq_le_sq' (close.trans_eq ?_) (by positivity)).2
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have move := distBound_69 L hValuePos_4.le g h h hg ⟨_, _, hν, hValuePos_4, by positivity, hπ, range⟩ 0
  linarith [distBound_51 g (APF.RMA.box x₀ (L.evalEq_14 0 mvPolyAux_1018)) (L.evalEq_14 0 ξ), dist_comm (L.evalEq_14 0 ξ) (APF.RMA.box x₀ (L.evalEq_14 0 mvPolyAux_1018))]

end APF.ResGeo.InjNat
end
end

/- P.M54683 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA

section Vars
variable {q : ℕ} [NeZero q] {Θ Γ : Type} {X : MSS → ZMod q} {Z : MSS → Θ}

theorem indepGt_7 (hX : LocU X) (hi : Indep X Z) (f : Θ → ℤ) :
    LocU (mvPPoly2 X fun ω => f (Z ω)) ∧ Indep (mvPPoly2 X fun ω => f (Z ω)) Z :=
  hi.mvPDvdEval hX fun c => Equiv.addRight (f c : ZMod q)

omit [NeZero q] in
theorem injGt (f : Θ → ℤ) : DetBy (mvPPoly2 X fun ω => f (Z ω)) (pairV X Z) := fun _ _ e => by
  simp only [mvPPoly2, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

theorem smInj {A : MSS → Γ} : DetBy A (pairV A Z) := fun _ _ e => (Prod.mk.inj e).1
theorem smInj2 {A : MSS → Γ} : DetBy Z (pairV A Z) := fun _ _ e => (Prod.mk.inj e).2
theorem smInjSm : DetBy Z Z := fun _ _ e => e
end Vars

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstsAux W n lam η}
  {q : ℕ} [NeZero q] {j : ℕ} {δ : ℝ} {yo : (MSS → ZMod q) → W.M.F} {Θ : Type} {X : MSS → ZMod q} {Z : MSS → Θ}

theorem distBound_176 (h : sm7 T j δ yo) (hX : LocU X) (hi : Indep X Z) {X' : MSS → ZMod q} (hX' : LocU X')
    (hi' : Indep X' (pairV X Z)) {g : MixRen} (mvPolynomialInl : moveVar g X = fun ω => X ω + X' ω) (hLocEq_13 : moveVar g X' = X') (dualNumberModel_2 : moveVar g Z = Z)
    (f : Θ → ℤ) {y : W.M.F} (hy : StabFix Z y) :
    dist (g • (APF.RMA.box (hiN η lam • entF W X') (APF.RMA.box (yo (mvPPoly2 X fun ω => f (Z ω))) y)))
      (APF.RMA.box (hiN η lam • entF W X') (APF.RMA.box (yo (mvPPoly2 X fun ω => f (Z ω))) y)) ≤ δ := by
  obtain ⟨hV, -⟩ := indepGt_7 hX hi f
  have zMemF : StabFix X' (hiN η lam • entF W X') := smMat7 (smMat3 hX'.1) _
  have exMatFull : moveVar g (mvPPoly2 X fun ω => f (Z ω)) = fun ω => (mvPPoly2 X fun ω => f (Z ω)) ω + X' ω := funext fun ω => by
    have e₁ : X (g.1.symm ω) = X ω + X' ω := congrFun mvPolynomialInl ω
    have e₂ : Z (g.1.symm ω) = Z ω := congrFun dualNumberModel_2 ω
    simp only [mvPPoly2, Function.comp, e₁, e₂, add_right_comm]
  rw [(dist3 hi' ((matH hX'.1).smul _) zMemF ((h.eqv.evalEqU hV).mono (injGt f)) (hy.mono smInj2)).2,
    isoWithEq, isoWithEq, zMemF g hLocEq_13, hy g dualNumberModel_2, h.eqv g _ hV, exMatFull]
  refine (distBd _ _ _ _).trans ?_
  rw [dist_self, add_zero, boxMidEqL, boxMidEqL _ (yo (mvPPoly2 _ _))]
  exact h.up _ _ (indepIff.2 ⟨hV, hX', (hi'.mono smInjSm (injGt f)).symm⟩)

/-- 逐点验证和的等式。 -/
theorem locGtLam (h : sm7 T j δ yo) (hX : LocU X) (hi : Indep X Z) {ι : Type} [Fintype ι] (f : ι → Θ → ℤ) {y : W.M.F}
    (hy : StabFix Z y) {L : SubHom W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} {ϑ R τ D : ℝ} {u : W.M.F}
    (hu : StabFix (pairV X Z) u) (hs : LowAct L ν ϑ R τ D (pairV X Z) (fun i => (APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) y)) u)
    {a : ℝ≥0} (ha : (hiN η lam : ℝ) * a ≤ R) (hτ : τ ≤ 3)
    (clip : ∀ X' : MSS → ZMod q, LocU X' → hiN η lam * dist (entF W X') ((entF W X').truncate a) ≤ τ) :
    DistSm (δ + 2 * τ + D) (locA3 X (stabProj X u)) fun X => hiN η lam • entF W X := by
  obtain ⟨X', hX', hi'⟩ := isRatLeSqrt (ZMod q) (hX.1.evalEqZero hi.2.1)
  obtain ⟨g, mvPolynomialInl, dualNumberModel_2⟩ := locE5 hX (hi'.elimA hi).2 fun c => Equiv.addRight c.1
  have hLocEq_13 : moveVar g X' = X' := congrArg (Prod.fst ∘ ·) dualNumberModel_2
  set x := hiN η lam • entF W X'
  set ptSm := hiN η lam • (entF W X').truncate a
  have top2 : IsPolar x := (matH hX'.1).smul _
  have fix : StabFix X' x := smMat7 (smMat3 hX'.1) _
  have range : StepH ptSm R := ((stepH2 a _).smul _).mono ha
  have opTgt : dist ptSm x ≤ τ := by rw [RMA.distE, dist_comm]; exact clip X' hX'
  have exMatFull := hs X' (fun _ => x) (fun _ => ptSm) x (L.constantCoeffEq_2 ptSm) g (δ + 2 * τ) hX' hi' (fun _ => ⟨top2, fix, range, opTgt⟩)
    top2 fix ((L.stepCondIff 0).1 (by rwa [L.evalEqEqX])) (by simp [L.valueEqZero_192]) (by simp [L.valueEqZero_192])
    (fun _ => by rw [L.evalEqEqX]; linarith) (by rw [L.evalEqEqX]; linarith) fun i => by
      have hDistBoundEq := distBd ptSm (APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) y) x (APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) y)
      rw [dist_self] at hDistBoundEq
      linarith [distBound_51 g (APF.RMA.box ptSm (APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) y)) (APF.RMA.box x (APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) y)),
        distBound_176 h hX hi hX' hi' mvPolynomialInl hLocEq_13 (congrArg (Prod.snd ∘ ·) dualNumberModel_2) (f i) hy]
  have hLocEqAdd_4 : moveVar g (pairV X' X) = pairV X' fun ω => X ω + X' ω :=
    funext fun ω => Prod.ext (congrFun hLocEq_13 ω) (congrFun mvPolynomialInl ω)
  have proj := (distBound_70 (g := g) (Z := pairV X' X) (hLocEqAdd_4 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (add_right_cancel (e₂.trans (congrArg _ e₁.symm)))) (hLocEqAdd_4 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext e₁ (congrArg₂ _ e₂ e₁)) (APF.RMA.box x u)).trans exMatFull
  obtain ⟨eqv, self⟩ := eqvEqY hX (smMat11 X u)
  rw [distUEq hi' smInj top2 fix hu, isoWithEq, fix g hLocEq_13, ← self, eqv g X hX, mvPolynomialInl, boxMidEqL, boxMidEqL x] at proj
  exact sumA3 eqv (fun g E hE => by rw [smul_comm, locE g hE.1])
    (indepIff.2 ⟨hX, hX', (hi'.mono smInjSm smInj).symm⟩) proj

end APF.ResGeo.InjNat
end
end

/- P.M78143 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA

variable {Γ Δ Θ : Type}

theorem zAux {Γ' : Type} {A : MSS → Γ} {B : MSS → Δ} {Z : MSS → Γ'} (hA : DetBy A Z) (hB : DetBy B Z) :
    DetBy (pairV A B) Z := fun _ _ e => Prod.ext (hA _ _ e) (hB _ _ e)

theorem submodMatrixMonoEq {K : Type} [Field K] {W : GsGeo K} [W.IsDense] {A : MSS → Γ} {B : MSS → Δ} {Z : MSS → Θ}
    (hA : Indep A (pairV B Z)) (hB : Indep B Z) {a b y d : W.M.F} (sumLeMul : IsPolar a) (fa : StabFix A a) (nb : IsPolar b)
    (fb : StabFix B b) (xEqZero : StabFix Z y) (fd : StabFix Z d) : (APF.RMA.box (APF.RMA.box a b) (APF.RMA.box y d)) = (APF.RMA.box (APF.RMA.box a y) (APF.RMA.box b d)) := by
  have modelAux_50 : StabFix (pairV B Z) b := fb.mono smInj
  have closeA : StabFix (pairV B Z) y := xEqZero.mono smInj2
  have hFiniteDimensionalEq_3 : StabFix (pairV B Z) d := fd.mono smInj2
  rw [← (dist3 hA sumLeMul fa modelAux_50 (smMatGt closeA hFiniteDimensionalEq_3)).2, ← (dist3 hA sumLeMul fa closeA (smMatGt modelAux_50 hFiniteDimensionalEq_3)).2,
    boxMidEqL y (APF.RMA.box b d), ← (dist3 hB nb fb fd xEqZero).2, boxMidEqL d]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstsAux W n lam η}
  {j : ℕ} {E₁ E₂ : MSS → ZMod (p ^ n)}

abbrev poly2 (T : TowerConstsAux W n lam η) (j : ℕ) (E₁ E₂ : MSS → ZMod (p ^ n)) (s : ℤ) : W.M.F :=
  (APF.RMA.box (T.q j (isHomMap E₁ E₂ s)) (hiN η lam • T.G j E₂))

omit [Fact p.Prime] in
theorem indepAux_22 {Z : MSS → Θ} (h₁ : LocU E₁) (hi : Indep E₁ (pairV E₂ Z)) (s : ℤ) :
    LocU (isHomMap E₁ E₂ s) ∧ Indep (isHomMap E₁ E₂ s) (pairV E₂ Z) :=
  hi.mvPDvdEval h₁ fun c => Equiv.addRight ((s : ZMod (p ^ n)) * c.1)

theorem shiftMod (h : LocU (pairV E₁ E₂)) (s : ℤ) : LocU (pairV (isHomMap E₁ E₂ s) E₂) := by
  obtain ⟨h₁, h₂, hi⟩ := indepIff.1 h
  obtain ⟨u, i⟩ := indepAux_22 h₁ (hi.mono smInjSm (zAux smInjSm smInjSm)) s
  exact indepIff.2 ⟨u, h₂, i.mono smInjSm smInj⟩

theorem matrixCondPoly (hj : j < n) (h : LocU (pairV E₁ E₂)) (s : ℤ) :
    IsPolar (poly2 T j E₁ E₂ s) ∧ StabFix (pairV E₁ E₂) (poly2 T j E₁ E₂ s) := by
  obtain ⟨u, h₂, i⟩ := indepIff.1 (shiftMod h s)
  have algMap5 := (T.hLt2 j hj).eqv.evalEqU u
  have sg16 := smMat7 ((T.eqvReflMat j hj.le).eqv.evalEqU h₂) (hiN η lam)
  refine ⟨(polyIffMat i ((T.hLt2 j hj).isCentered _ u) algMap5 sg16).2 (((T.eqvReflMat j hj.le).isCentered _ h₂).smul _),
    smMatGt (algMap5.mono fun _ _ e => ?_) (sg16.mono smInj2)⟩
  simp only [isHomMap, (Prod.mk.inj e).1, (Prod.mk.inj e).2]

variable {q : ℕ} [NeZero q] {δ : ℝ} {yo : (MSS → ZMod q) → W.M.F} {X : MSS → ZMod q} {Z : MSS → Θ}

abbrev rkBd (p n : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ n) := (x.val : ZMod (p ^ n))

/-- 以 δ + κ 为上界。 -/
theorem distLeAdd_30 (hj : j < n) (h : sm7 T j δ yo) (hX : LocU X) (hi : Indep X Z) {E : MSS → ZMod (p ^ n)} (hE : LocU E)
    (evenFm : DetBy E Z) (h₁ : LocU E₁) (h₂ : LocU E₂) (i₁ : Indep E₁ (pairV E₂ (pairV X Z))) (i₂ : Indep E₂ (pairV X Z))
    {g : MixRen} (g₁ : moveVar g E₁ = fun ω => E₁ ω + rkBd p n (X ω)) (g₂ : moveVar g E₂ = fun ω => E₂ ω + E ω)
    (dualNumberModel_2 : moveVar g (pairV X Z) = pairV X Z) (s : ℤ) (f : Θ → ℤ) {τ κ : ℝ}
    (wrap : eventProb (fun ω => rkBd p n (X ω) + s * E ω ≠ rkBd p n (mvPPoly2 X (fun ω => f (Z ω)) ω)) ≤ τ)
    (mod : ∀ L L', LocU L → LocU L' → eventProb (fun ω => L ω ≠ L' ω) ≤ τ → dist (T.q j L) (T.q j L') ≤ κ) :
    dist (g • (APF.RMA.box (poly2 T j E₁ E₂ s) (APF.RMA.box (yo (mvPPoly2 X fun ω => f (Z ω))) (hiN η lam • T.G j E))))
      (APF.RMA.box (poly2 T j E₁ E₂ s) (APF.RMA.box (yo (mvPPoly2 X fun ω => f (Z ω))) (hiN η lam • T.G j E))) ≤ δ + κ := by
  obtain ⟨hV, -⟩ := indepGt_7 hX hi f
  obtain ⟨hL, iL⟩ := indepAux_22 h₁ i₁ s
  set V := mvPPoly2 X fun ω => f (Z ω)
  have fVA : DetBy V (pairV X Z) := injGt f
  have hAdjoinEq : DetBy E (pairV X Z) := fun _ _ e => evenFm _ _ (Prod.mk.inj e).2
  have iVImpl : Indep (isHomMap E₁ E₂ s) V := iL.mono smInjSm fun _ _ e => fVA _ _ (Prod.mk.inj e).2
  have q := T.hLt2 j hj
  have G := T.eqvReflMat j hj.le
  have xEqZero : StabFix (pairV X Z) (yo V) := (h.eqv.evalEqU hV).mono fVA
  have fd : StabFix (pairV X Z) (hiN η lam • T.G j E) := smMat7 ((G.eqv.evalEqU hE).mono hAdjoinEq) _
  have flat := (T.hLe_15 j hj.le).smul (hiN η lam) E₂ E (indepIff.2 ⟨h₂, hE, i₂.mono smInjSm hAdjoinEq⟩)
  rw [submodMatrixMonoEq iL i₂ (q.isCentered _ hL) (q.eqv.evalEqU hL) ((G.isCentered _ h₂).smul _) (smMat7 (G.eqv.evalEqU h₂) _) xEqZero fd,
    isoWithEq, isoWithEq, isoWithEq, xEqZero g dualNumberModel_2, fd g dualNumberModel_2, q.eqv g _ hL, smul_comm g, G.eqv g _ h₂, g₂, flat]
  refine (distBd _ _ _ _).trans ?_
  have shift := h.degEv V hV _ hL iVImpl
  have hL' : LocU fun ω => isHomMap E₁ E₂ s ω + rkBd p n (V ω) := (iVImpl.mvPDvdEval hL fun c => Equiv.addRight (rkBd p n c)).1
  have opTgt := mod _ _ (hL.locA g) hL' (le_of_eq_of_le (congrArg eventProb (funext fun ω => ?_)) wrap)
  · have triA := distBd (T.q j (moveVar g (isHomMap E₁ E₂ s))) (yo V) (T.q j fun ω => isHomMap E₁ E₂ s ω + rkBd p n (V ω)) (yo V)
    rw [dist_self] at triA ⊢
    linarith [dist_triangle (APF.RMA.box (T.q j (moveVar g (isHomMap E₁ E₂ s))) (yo V))
      (APF.RMA.box (T.q j fun ω => isHomMap E₁ E₂ s ω + rkBd p n (V ω)) (yo V)) (APF.RMA.box (T.q j (isHomMap E₁ E₂ s)) (yo V))]
  · have e₁ : E₁ (g.1.symm ω) = E₁ ω + rkBd p n (X ω) := congrFun g₁ ω
    have e₂ : E₂ (g.1.symm ω) = E₂ ω + E ω := congrFun g₂ ω
    have e : moveVar g (isHomMap E₁ E₂ s) ω = isHomMap E₁ E₂ s ω + (rkBd p n (X ω) + s * E ω) := by
      simp only [isHomMap, Function.comp, e₁, e₂]
      ring
    rw [e, ne_eq, add_right_inj]

omit [NeZero q] in
/-- 逐点验证距离的比较关系。 -/
theorem distBound_181 (hj : j < n) (h₁ : LocU E₁) (h₂ : LocU E₂) (i₁ : Indep E₁ (pairV E₂ (pairV X Z)))
    (i₂ : Indep E₂ (pairV X Z)) {g : MixRen} (g₁ : moveVar g E₁ = fun ω => E₁ ω + rkBd p n (X ω)) (mvPolynomialInl : moveVar g X = X)
    {u : W.M.F} (hu : StabFix (pairV X Z) u) :
    dist (APF.RMA.box (T.q j (fun ω => E₁ ω + rkBd p n (X ω))) (stabProj X u)) (APF.RMA.box (T.q j E₁) (stabProj X u)) ≤
      dist (g • (APF.RMA.box (poly2 T j E₁ E₂ 0) u)) (APF.RMA.box (poly2 T j E₁ E₂ 0) u) := by
  have q := T.hLt2 j hj
  have G := T.eqvReflMat j hj.le
  have sg16 : StabFix E₂ (hiN η lam • T.G j E₂) := smMat7 (G.eqv.evalEqU h₂) _
  have zero : isHomMap E₁ E₂ 0 = E₁ := funext fun ω => by simp [isHomMap]
  have hLocEqAdd_4 : moveVar g (pairV E₁ X) = pairV (fun ω => E₁ ω + rkBd p n (X ω)) X :=
    funext fun ω => Prod.ext (congrFun g₁ ω) (congrFun mvPolynomialInl ω)
  have proj := distBound_70 (g := g) (Z := pairV E₁ X) (hLocEqAdd_4 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (add_right_cancel (e₁.trans (congrArg _ (congrArg _ e₂.symm)))) e₂) (hLocEqAdd_4 ▸ fun ω ω' e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (congrArg₂ _ e₁ (congrArg _ e₂)) e₂) (APF.RMA.box (poly2 T j E₁ E₂ 0) u)
  refine le_of_eq_of_le ?_ proj
  rw [poly2, zero, ← (dist3 i₁ (q.isCentered _ h₁) (q.eqv.evalEqU h₁) (sg16.mono smInj) (hu.mono smInj2)).2,
    boxMonoEq i₁ i₂ smInj (q.isCentered _ h₁) (q.eqv.evalEqU h₁) ((G.isCentered _ h₂).smul _) sg16 hu, isoWithEq, q.eqv g _ h₁, g₁,
    smMat11 X u g mvPolynomialInl]

/-- 逐步推得关于和的断言。 -/
theorem finrankBoundLoc (hj : j < n) (h : sm7 T j δ yo) (hX : LocU X) (hi : Indep X Z) {ε : Θ → ZMod (p ^ n)}
    (hE : LocU fun ω => ε (Z ω)) {ι : Type} [Fintype ι] (c : ι → ℤ) (f : ι → Θ → ℤ) {y : W.M.F}
    {L : SubHom W.M W.mass} {ν : ι → AlgebraicClosure (ZMod p)} (hν : ∀ i, ν i = c i) {ϑ R τ τ' κ D : ℝ}
    {u : W.M.F} (hu : StabFix (pairV X Z) u)
    (hs : LowAct L ν ϑ R τ D (pairV X Z) (fun i => (APF.RMA.box (yo (mvPPoly2 X fun ω => f i (Z ω))) y)) u)
    (hy : dist y (hiN η lam • T.G j fun ω => ε (Z ω)) ≤ τ) {a : ℝ≥0} (ha : (a : ℝ) ≤ R)
    (clip : ∀ E₁ E₂ s, LocU (pairV E₁ E₂) → dist (poly2 T j E₁ E₂ s) ((poly2 T j E₁ E₂ s).truncate a) ≤ τ)
    (evalEqMap : ∀ E₁ E₂, LocU (pairV E₁ E₂) → ∃ χ : L2F L.S, StepH χ R ∧ L.stepSub_2 χ ≠ ∞ ∧ ϑ * (L.stepSub_2 χ).toReal ≤ 1 ∧
      ∀ s : ℤ, dist (L.evalEq_14 (s : AlgebraicClosure (ZMod p)) χ) (poly2 T j E₁ E₂ s) ≤ 3)
    (wrap : ∀ i, eventProb (fun ω => rkBd p n (X ω) + c i * ε (Z ω) ≠ rkBd p n (mvPPoly2 X (fun ω => f i (Z ω)) ω)) ≤ τ')
    (mod : ∀ L L', LocU L → LocU L' → eventProb (fun ω => L ω ≠ L' ω) ≤ τ' → dist (T.q j L) (T.q j L') ≤ κ)
    (X' : MSS → ZMod q) (hX' : LocU X') :
    IndepDist (δ + κ + 4 * τ + D) (T.q j) X' (rkBd p n) (locA3 X (stabProj X u) X') := by
  obtain ⟨E₂, h₂, i₂⟩ := isRatLeSqrt (ZMod (p ^ n)) (hX.1.evalEqZero hi.2.1)
  obtain ⟨E₁, h₁, i₁⟩ := isRatLeSqrt (ZMod (p ^ n)) (h₂.1.evalEqZero i₂.2.1)
  have h₁₂ : LocU (pairV E₁ E₂) := indepIff.2 ⟨h₁, h₂, i₁.mono smInjSm smInj⟩
  have i₁₂ := (i₁.elimA i₂).1
  obtain ⟨g, inlA2, dualNumberModel_2⟩ := locE5 h₁₂ i₁₂ fun z => Equiv.addRight (rkBd p n z.1, ε z.2)
  have g₁ : moveVar g E₁ = fun ω => E₁ ω + rkBd p n (X ω) := congrArg (Prod.fst ∘ ·) inlA2
  have g₂ : moveVar g E₂ = fun ω => E₂ ω + ε (Z ω) := congrArg (Prod.snd ∘ ·) inlA2
  obtain ⟨χ, range, fin, dg, opTgt⟩ := evalEqMap E₁ E₂ h₁₂
  have exMatFull := hs (pairV E₁ E₂) (fun i => poly2 T j E₁ E₂ (c i)) (fun i => (poly2 T j E₁ E₂ (c i)).truncate a)
    (poly2 T j E₁ E₂ 0) χ g (δ + κ + 4 * τ) h₁₂ i₁₂ (fun i => ⟨(matrixCondPoly hj h₁₂ _).1, (matrixCondPoly hj h₁₂ _).2,
      (stepH2 a _).mono ha, dist_comm _ _ |>.trans_le (clip E₁ E₂ _ h₁₂)⟩) (matrixCondPoly hj h₁₂ 0).1
    (matrixCondPoly hj h₁₂ 0).2 range fin dg (fun i => hν i ▸ opTgt (c i)) (by simpa using opTgt 0) fun i => by
      set v := yo (mvPPoly2 X fun ω => f i (Z ω))
      have inner := distBd v y v (hiN η lam • T.G j fun ω => ε (Z ω))
      have dualNum2 := distBd ((poly2 T j E₁ E₂ (c i)).truncate a) (APF.RMA.box v y) (poly2 T j E₁ E₂ (c i))
        (APF.RMA.box v (hiN η lam • T.G j fun ω => ε (Z ω)))
      rw [dist_self] at inner
      rw [dist_comm (L2F.truncate _ _)] at dualNum2
      linarith [distBound_51 g (APF.RMA.box ((poly2 T j E₁ E₂ (c i)).truncate a) (APF.RMA.box v y))
        (APF.RMA.box (poly2 T j E₁ E₂ (c i)) (APF.RMA.box v (hiN η lam • T.G j fun ω => ε (Z ω)))), clip E₁ E₂ (c i) h₁₂,
        distLeAdd_30 hj h hX hi hE (fun _ _ e => congrArg ε e) h₁ h₂ i₁ i₂ g₁ g₂ dualNumberModel_2 (c i) (f i) (wrap i) mod]
  obtain ⟨eqv, self⟩ := eqvEqY hX (smMat11 X u)
  refine hiHX (T.hLt2 j hj).eqv eqv (E := E₁) (X := X) (indepIff.2 ⟨h₁, hX, i₁.mono smInjSm
    fun _ _ e => (Prod.mk.inj (Prod.mk.inj e).2).1⟩) ?_ X' hX'
  rw [self]
  exact (distBound_181 hj h₁ h₂ i₁ i₂ g₁ (congrArg (Prod.fst ∘ ·) dualNumberModel_2) hu).trans exMatFull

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

/-- 以 s.J⁻¹ ^ 4 为上界。 -/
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

/- P.M00348 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA

section MvPBall
variable {K : Type} [Field K] {M : FMS.{0} K}

theorem distBound_169 (hM : M.mass = 1) (R : ℕ) (z : M.F) : dist z (BinFm.roundedTruncation R z) ≤ dist z (z.truncate R) + 1 := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  refine (dist_triangle _ (z.truncate R) _).trans (add_le_add le_rfl ?_)
  simpa [hm, BinFm.roundedTruncation] using L2F.distLeMul (θ := 0) one_pos (z.truncate R)

def dAux5 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (R : ℕ) (z : Fin k → M.F) : BinFm.Data M k where
  g v := BinFm.toZeroMat (c v : OnePoint K)
  det v := onePtNeZero (c v)
  pairwise_point_ne := pairwiseNeOnePt h
  z v := BinFm.roundedTruncation R (z v)
  R _ := R
  int v := BinFm.rangeStep R (z v)

variable [Infinite K] {hM : M.mass = 1}

theorem powBoundAux_101 (hM : M.mass = 1) {k : ℕ} (D : BinFm.Data M k) : D.saturatedFil.rHEqSupp ≤ (D.sumR : ℝ) ^ 2 / 4 := by
  have pt : ((0, 1) : K × K) ≠ 0 := by simp
  set N := radius (D.saturatedFil.fiber (0, 1))
  have fib : ∀ p ≠ 0, radius (D.saturatedFil.fiber p) = N := fun p hp => by
    rw [← sq_eq_sq₀ (valNN _) (valNN _), ← D.saturatedFil.pow8 hp, ← D.saturatedFil.pow8 pt]
  have con : ∀ v, D.saturatedFil.matUnder (D.g v) (D.z v) (D.R v) ≤ D.R v * N := fun v => by
    have ne : ((-D.g v 0 1, D.g v 0 0) : K × K) ≠ 0 := fun e => D.det v <| by
      rw [Prod.mk_eq_zero, neg_eq_zero] at e
      rw [Matrix.det_fin_two, e.1, e.2, zero_mul, zero_mul, sub_zero]
    refine (BinFm.limLeMat (D.det v) D.saturatedFil _ _ (D.int v)).2.trans ((le_abs_self _).trans ((matLeMul _ _).trans ?_))
    rw [fib _ ne]
    exact mul_le_mul_of_nonneg_right ((leBotIffLtCeil (D.int v)).filterLeB hM).1 (valNN _)
  have sum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => con v
  have deg := D.oneInftyEq
  rw [BinFm.Data.TotalTop, D.saturatedFil.pow8 pt] at deg
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← BinFm.Data.sumR] at sum
  nlinarith [sq_nonneg (D.sumR - 2 * N)]

theorem toRealDistinct_2 (L : SubHom M hM) {k : ℕ} (D : BinFm.Data M k) : ∃ h : L2F L.S,
    (∀ s, L.evalEq_14 s h = D.saturatedFil.fiber (s, 1)) ∧ StepH h D.sumR ∧ L.stepSub_2 h ≠ ∞ ∧ (L.stepSub_2 h).toReal ≤ (D.sumR : ℝ) ^ 2 / 4 := by
  obtain ⟨h, ev, dg, -⟩ := L.hn D
  have fib : ∀ s, L.evalEq_14 s h = D.saturatedFil.fiber (s, 1) := fun s => L2F.ext (funext (ev s))
  refine ⟨h, fib, (L.stepCondIff 0).1 ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top dg, ?_⟩
  · rw [fib]
    exact leBotIffLtCeil (D.oneInfty (by simp))
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) (dg.trans (ENNReal.ofReal_le_ofReal (powBoundAux_101 hM D)))
end MvPBall

/-- 选取 χ 使 StepH χ R。 -/
theorem existsRootLam {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {hM : M.mass = 1} (L : SubHom M hM) (p : ℕ)
    [Fact p.Prime] [CharP K p] [PerfectRing K p] {k : ℕ} (hk : 0 < k)
    (hc : Function.Injective fun v : Fin k => ((((v : ℕ) : ℤ)) : K)) (Φ : ℤ → M.F) (R : ℕ) {β τ : ℝ}
    (clip : ∀ s, dist (Φ s) ((Φ s).truncate R) ≤ τ)
    (hβ : ∀ s, dist (hZImpl p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s) ≤ k * β) :
    ∃ χ : L2F L.S, StepH χ R ∧ L.stepSub_2 χ ≠ ∞ ∧ (L.stepSub_2 χ).toReal ≤ k * R ^ 2 / 4 ∧
      ∀ s : ℤ, dist (L.evalEq_14 (s : K) χ) (Φ s) ≤ τ + 1 + β := by
  have pos : (0 : ℝ) < k := by exact_mod_cast hk
  set D := dAux5 _ hc R fun v : Fin k => Φ (v : ℕ)
  have dEqAdd : (D.sumR : ℝ) = k * R := by simp [BinFm.Data.sumR, D, dAux5]
  obtain ⟨h, fib, range, fin, dg⟩ := toRealDistinct_2 L D
  refine ⟨(k : ℝ≥0)⁻¹ • h, ?_, ?_, ?_, fun s => ?_⟩
  · simpa [dEqAdd, pos.ne'] using range.smul (k : ℝ≥0)⁻¹
  · rw [L.mulEq_109]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top fin
  · rw [L.mulEq_109, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_le_iff₀ pos]
    exact dg.trans_eq (by rw [dEqAdd]; ring)
  · have evalBd : dist (hZImpl p (fun v : Fin k => (v : ℕ)) D.z s) (hZImpl p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ≤
        k * (τ + 1) := by
      refine (distBd19 p hc _ _ s).trans ((Finset.sum_le_card_nsmul _ _ (τ + 1) fun v _ => ?_).trans_eq
        (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      rw [dist_comm]
      exact (distBound_169 hM R _).trans (add_le_add_left (clip _) 1)
    have aMemU_2 : Φ s = (k : ℝ≥0)⁻¹ • (k : ℝ≥0) • Φ s := by
      rw [← mul_smul, inv_mul_cancel₀ (by exact_mod_cast hk.ne'), one_smul]
    rw [L.evalEqEq_8, fib, ← rangeBdOnePtEq p hc hM D (fun _ => rfl) s, aMemU_2, RMA.distE, NNReal.coe_inv,
      NNReal.coe_natCast, inv_mul_le_iff₀ pos]
    linarith [dist_triangle (hZImpl p (fun v : Fin k => (v : ℕ)) D.z s)
      (hZImpl p (fun v : Fin k => (v : ℕ)) (fun v => Φ (v : ℕ)) s) ((k : ℝ≥0) • Φ s), hβ s]

end APF.ResGeo.InjNat
end
end

/- P.M88393 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA

variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}

abbrev FamA (A : AGG) (n C₀ : ℕ) (s : Sc) := ∀ p : sm12 C₀ s.J, DenseD (p := p.1) (A.res p.1) n s.lam s.srMem
def RedFun {s : Sc} (𝒮 : FamA A n C₀ s) (ς e : ℝ) (y : A.M.F)
    (x : ∀ p : sm12 C₀ s.J, (MSS → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F) (V : MSS → ℤ) : Prop :=
  EvalGtNcard ς fun p => ∀ E, FilterPrimesPrimes s E V → dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (x p E)) ≤ e

section Inc
variable {p : ℕ} [Fact p.Prime] [NeZero p] {sm29 : ResGG p} {lam η : ℝ} (S : DenseD sm29 n lam η)
end Inc

namespace RedFun
variable {s : Sc} {𝒮 : FamA A n C₀ s} {ς e : ℝ} {y : A.M.F}
  {x : ∀ p : sm12 C₀ s.J, (MSS → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F} {V : MSS → ℤ}
theorem mono (h : RedFun 𝒮 ς e y x V) {ratMono_2 e' : ℝ} (renaming10 : ς ≤ ratMono_2) (he : e ≤ e') : RedFun 𝒮 ratMono_2 e' y x V :=
  EvalGtNcard.mono h renaming10 fun _ H E hE => (H E hE).trans he
theorem g (h : RedFun 𝒮 ς e y x V) (hx : ∀ p, Eqv (x p)) (hV : Loc V) (g : MixRen) :
    RedFun 𝒮 ς e (g • y) x (moveVar g V) := EvalGtNcard.mono h le_rfl fun p H E hE => by
  have back : ∀ {Γ : Type} (Z : MSS → Γ), moveVar g⁻¹ (moveVar g Z) = Z ∧ moveVar g (moveVar g⁻¹ Z) = Z := fun Z =>
    ⟨funext fun ω => congrArg Z (g.1.symm_apply_apply ω), funext fun ω => congrArg Z (g.1.apply_symm_apply ω)⟩
  have hat := hE.locA (hV.locA g) g⁻¹
  rw [(back V).1] at hat
  rw [← (back E).2, ← hx p g _ hat.1, DenseD.appTopEq, res7, dist_smul]
  exact H _ hat
end RedFun
private theorem smBd14 (n C₀ : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ p : sm12 C₀ s.J,
    Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ s.J := by
  filter_upwards [evalE9 (n * (C₀ + 1)) 1, lamBd2, cBd 2] with s hl ⟨ht, _, hJA⟩ h2 p
  have hp : ((p.1 : ℕ) : ℝ) ≤ s.J ^ (C₀ + 1) := by
    rw [pow_succ']
    exact p.2.2.trans (by gcongr)
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have := Real.log_le_log (by exact_mod_cast p.1.2.pos) hp
  rw [Real.log_pow] at this
  calc n * Real.log (p.1 : ℕ) ≤ n * (((C₀ + 1 : ℕ) : ℝ) * s.t) := by gcongr; exact this
    _ = n * (C₀ + 1) * s.t ^ 1 := by push_cast; ring
    _ ≤ s.J := hl.trans hJA
/-- 在给定条件下推出 RedFun 𝒮 ς (e + s.tiA c) y x V'。 -/
theorem arSubIff8 (h₀ : 10 ≤ C₀) (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (ς e : ℝ) (y : A.M.F) x
    (V V' : MSS → ℤ), (∀ p, Eqv (x p) ∧ Le (x p) (entF (𝒮 p).W)) → MatPosBits s n C₀ V' →
    eventProb (fun ω => V ω ≠ V' ω) ≤ 2 * s.J⁻¹ ^ 5 → RedFun 𝒮 ς e y x V → RedFun 𝒮 ς (e + s.tiA c) y x V' := by
  filter_upwards [nLeLam (c + 1), smBd14 n C₀, cBd 4, cLeLam 4, antitoneBd]
    with s binBd card hJA hl ⟨_, _, _, anti⟩ 𝒮 ς e y x V V' hx mulEqCard hVV' h
  refine EvalGtNcard.mono h le_rfl fun p H E hE => ?_
  obtain ⟨E₀, valE2, opTgt⟩ := mulEqCard.2 p
  have j0A : 0 ≤ s.J⁻¹ := by positivity
  have hPSGt : s.J⁻¹ ≤ 1 / 4 := by rw [one_div]; gcongr
  have hat : FilterPrimesPrimes s E₀ V := by
    refine ⟨valE2, (ENNIsDns.addBd5 opTgt hVV' fun ω h₁ h₂ => ?_).trans ?_⟩
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, sm2, sm2, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left hPSGt (pow_nonneg j0A 4)]
  have mat15 : eventProb (fun ω => E₀ ω ≠ E ω) ≤ s.J⁻¹ ^ 3 := by
    refine (ENNIsDns.addBd5 opTgt hE.2 fun ω h₁ h₂ => ?_).trans ?_
    · rw [not_not] at h₁ h₂ ⊢
      rw [h₁, h₂]
    · nlinarith [mul_le_mul_of_nonneg_left hPSGt (pow_nonneg j0A 4), mul_le_mul_of_nonneg_left hPSGt (pow_nonneg j0A 3),
        pow_nonneg j0A 3]
  have mulReal : s.J⁻¹ ^ 3 ≤ 1 / 2 := (pow_le_pow_left₀ j0A hPSGt 3).trans (by norm_num)
  have le : DistSm 0 (x p) fun E => (1 : ℝ≥0) • entF (𝒮 p).W E := by simpa only [one_smul] using valIffComap.1 (hx p).2
  have move := distLeBinEnt (hx p).1 le valE2 hE.1 mat15 mulReal
  have dimA := (binBd _ _ (pow_nonneg j0A 3) le_rfl (card p)).trans (anti (Nat.le_succ c))
  have four : 4 ≤ s.lam ^ (c + 1) := hl.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))
  refine (dist_triangle _ _ _).trans (add_le_add (H E₀ hat) ?_)
  rw [DenseD.dist8]
  refine move.trans (le_trans ?_ dimA)
  rw [mul_zero, zero_add, NNReal.coe_one, mul_one]
  gcongr

variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀
/-- 选取 y' 使 IsRat d y' (s.t + 1) B。 -/
theorem arSubIff3 (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (ς e R B : ℝ) (y : A.M.F) x (V : MSS → ℤ),
    (∀ p E, LocU E → IntgFac (x p E) ∧ radius (x p E) ≤ 1 ∧ (x p E).mom1 = 0) → MatPosBits s n C₀ V → ς < 1 → e ≤ 1 / 2 →
    IsRat d y R B → RedFun 𝒮 ς e y x V →
    ∃ y', IsRat d y' (s.t + 1) B ∧ RedFun 𝒮 ς (e + s.tiA c) y' x V := by
  filter_upwards [distBd23 (c + 1), MatPosBits.hat, valPos13 h₀, evalEqDep 100, lamBd2, lamBd4 2 0 0, antitoneBd]
    with s clip hat hn ht ⟨_, tendstoGtCoeff, _⟩ small ⟨_, _, _, anti⟩ 𝒮 ς e R B y x V hx mulEqCard renaming10 he hy h
  set a := s.t.toNNReal
  have ha : (a : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  have root : 10 * √s.t ≤ s.t := by
    have : 10 ≤ √s.t := Real.le_sqrt_of_sq_le (by linarith)
    nlinarith [Real.mul_self_sqrt (show 0 ≤ s.t by linarith)]
  have opTgt : ∀ p E, LocU E → dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (x p E)) ≤ e →
      dist (A.reduceFil p.1 (y.truncate a)).negShift ((𝒮 p).evalEqZero2 (x p E)) ≤ e + s.tiA (c + 1) ∧
        |(y.truncate a).mom1| ≤ e + s.tiA (c + 1) := fun p E hE H => by
    obtain ⟨sub, hn, mean⟩ := hx p E hE
    have h₁ := clip (x p E) a sub (ha.trans_le (tendstoGtCoeff.trans (le_self_pow₀ (by linarith) (Nat.succ_ne_zero c))))
      ((mul_le_of_le_one_right (by positivity) hn).trans (root.trans_eq ha.symm))
    have h₂ := (L2F.lipschitzGtLam a).dist_le_mul (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (x p E))
    rw [← DenseD.dist8, DenseD.smLocEq3, dist_comm] at h₁
    rw [NNReal.coe_one, one_mul, ← AGG.res10] at h₂
    have h₃ := (dist_triangle _ _ _).trans (add_le_add (h₂.trans H) h₁)
    have h₄ := distBd2 (L := (A.res p.1).M.Sub Unit) (A.res p.1).mass (A.reduceFil p.1 (y.truncate a))
      (((𝒮 p).coneIdMatIdEq _).1.trans mean)
    rw [AGG.resE2] at h₄
    exact ⟨h₄.1.trans h₃, h₄.2.trans h₃⟩
  obtain ⟨p, hp⟩ := EvalGtNcard.jLeRk h renaming10 hn
  obtain ⟨E, hE⟩ := hat mulEqCard p
  have mean := (opTgt p E hE.1 (hp E hE)).2
  have mulReal : s.tiA (c + 1) ≤ 1 / 2 := by
    have := anti (show 0 + 0 + 1 ≤ c + 1 by omega)
    rw [pow_zero, Sc.tiA, Sc.tiA, pow_zero] at small
    rw [Sc.tiA, Sc.tiA] at this
    rw [Sc.tiA]
    linarith
  refine ⟨_, (hy.inlLeDist hA a).mono (by linarith) le_rfl, EvalGtNcard.mono h le_rfl fun p H E hE => ?_⟩
  rw [Lift.res6]
  exact (opTgt p E hE.1 (H E hE)).1.trans (by linarith [anti (Nat.le_succ c)])
theorem bLeIsRat (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) {Γ : Type} (Z : MSS → Γ) (v : A.M.F)
    (R B : ℝ) (existsAnalyticAtMulPos : ∀ p, (𝒮 p).W.M.F), Loc Z → IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (stabProj Z v) ≤ s.tiA c ∧ EvalGtNcard (s.tiA c) fun p =>
      dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj Z (existsAnalyticAtMulPos p))) ≤ dist (A.reduceFil p.1 v) ((𝒮 p).evalEqZero2 (existsAnalyticAtMulPos p)) + s.tiA c := by
  obtain ⟨C', hC'⟩ := Lift.bLeIsRat2 hA h₀ (c + 1)
  refine ⟨C', ?_⟩
  filter_upwards [hC', lamBd4 3 0 c, cLeLam 1, antitoneBd]
    with s mean small hl ⟨_, _, pos, _⟩ 𝒮 Γ Z v R B existsAnalyticAtMulPos hZImpl hvAux hR hB
  rw [pow_zero, mul_one, add_zero] at small
  have mvPowerSeriesConstantCoeff_5 := pos (c + 1)
  obtain ⟨I, hI, hIP⟩ := ((Lift.distBd27 hZImpl v mvPowerSeriesConstantCoeff_5).and
    (eventually_all.2 fun p => Lift.distBd27 hZImpl (existsAnalyticAtMulPos p) mvPowerSeriesConstantCoeff_5)).exists
  have := Lift.sg26 Z I
  obtain ⟨w, hw, opTgt, hMeanRat⟩ := mean (Lift.sg23 Z I) v R B hvAux (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  refine ⟨w, hw, (dist_triangle _ _ _).trans ((add_le_add opTgt hI).trans (by linarith)),
    hMeanRat.mono (by linarith) fun p h₁ => ?_⟩
  have h₂ := Lift.distBd59 (Lift.sg23 Z I) (A.reduceFil p.1 v) ((𝒮 p).evalEqZero2 (existsAnalyticAtMulPos p))
  have h₃ := hIP p
  rw [← DenseD.dist8, DenseD.proj8] at h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans (by linarith))
theorem isRelBind (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (v : A.M.F) (R B : ℝ) (existsAnalyticAtMulPos : ∀ p, (𝒮 p).W.M.F),
    IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 → EvalGtNcard (s.tiA c) fun p =>
      radius (polyIff (existsAnalyticAtMulPos p)) ≤ dist (A.reduceFil p.1 v) ((𝒮 p).evalEqZero2 (existsAnalyticAtMulPos p)) + s.tiA c := by
  obtain ⟨C', hC'⟩ := bLeIsRat (n := n) hA h₀ (c + 1)
  filter_upwards [hC', lamBd4 2 0 c, cLeLam 1, antitoneBd]
    with s proj small hl ⟨_, _, pos, anti⟩ 𝒮 v R B existsAnalyticAtMulPos hvAux hR hB
  rw [pow_zero, mul_one, add_zero] at small
  obtain ⟨w, -, opTgt, hMeanRat⟩ := proj 𝒮 (fun _ => ()) v R B existsAnalyticAtMulPos ⟨∅, fun _ _ _ => rfl⟩ hvAux
    (hR.trans (pow_le_pow_right₀ hl c.le_succ)) hB
  rw [polyIffE2, (matIffPolyIff v).1 (matH2 hvAux.mean)] at opTgt
  refine hMeanRat.mono (anti c.le_succ) fun p h => ?_
  rw [polyIffE2] at h
  have := dist_triangle_left ((𝒮 p).evalEqZero2 (polyIff (existsAnalyticAtMulPos p))) 0 (A.reduceFil p.1 w)
  rw [← radius, ← radius, ((𝒮 p).coneIdMatIdEq _).2, (resE2 p.1 w).2, radius.eq_1 w] at this
  linarith
/-- 构造满足对数条件的 C'。 -/
theorem submodMatrixLeLam (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) {q q' : ℕ} (B : Box q q') (z : A.M.F)
    (R D : ℝ) (valueNonpos : ∀ p, (𝒮 p).W.M.F), 2 ≤ q → 2 ≤ q' → Real.log q + Real.log q' ≤ s.t ^ 2 → IsRat d z R D →
    R ≤ s.lam ^ c → D ≤ s.J → (∀ p, StabFix (pairV B.X B.Y) (valueNonpos p)) →
    ∃ w, IsRat d w (3 * R + 3 * s.lam * s.t ^ 2) (3 * D + s.lam ^ C') ∧ dist w (stabProj B.X w) ≤ s.tiA c ∧
      radius w ≤ 3 * radius z + 2 * s.lam * √(Real.log q + Real.log q') + 20 ∧ EvalGtNcard (s.tiA c) fun p =>
        let e := 3 * dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) + 20
        let u := ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)
        dist (B.g 6 • A.reduceFil p.1 w) ((𝒮 p).evalEqZero2 (stabProj B.smZMod5 u)) ≤ e ∧ radius (polyIff u) ≤ e ∧ radius (polyIff (stabProj B.smZMod5 u)) ≤ e := by
  obtain ⟨C₁, pre⟩ := Lift.exSubIffIsRat hA h₀ (c + 3)
  obtain ⟨C₂, proj⟩ := bLeIsRat (n := n) hA h₀ (c + 3)
  set m := C₁ + C₂
  refine ⟨m + 1, ?_⟩
  filter_upwards [pre, proj, isRelBind (n := n) hA h₀ (c + 3), Lift.smBd4 h₀, cLeLam 18, evalE9 1 2, evalEqDep 1,
    lamBd 3 m, cBd 2, lamBd4 5 0 c, antitoneBd]
    with s pre proj isRelBind idealLeOne hl tendstoGtCoeff ht hm hJA small ⟨_, _, pos, anti⟩ 𝒮 q q' B z R D valueNonpos hq hq' partEnt hz hR hD fix
  have h1 : 1 ≤ s.lam := by linarith
  have rkEqSm : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have hOneBd28 : s.tiA (c + 3) ≤ 1 := by simpa [Sc.tiA] using anti (Nat.zero_le (c + 3))
  have real90 : 5 * s.tiA (c + 3) ≤ s.tiA c := by
    rw [pow_zero, mul_one] at small
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₂ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨rkEqSm (by omega), rkEqSm (by omega), by positivity⟩
  have low : 18 ≤ s.lam * s.t ^ 2 := hl.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ ht))
  have range : 3 * R + 3 * s.lam * s.t ^ 2 ≤ s.lam ^ (c + 3) := by
    nlinarith [step c, step (c + 2), rkEqSm (show c + 1 ≤ c + 2 by omega), rkEqSm (show 2 ≤ c + 2 by omega),
      mul_le_mul_of_nonneg_left tendstoGtCoeff (show 0 ≤ s.lam by linarith), pow_nonneg (show 0 ≤ s.lam by linarith) c]
  have height : 3 * D + 3 * s.lam ^ m ≤ 2 * s.J ^ 2 := by nlinarith
  rw [← Lift.logE7 B hq hq'] at partEnt ⊢
  obtain ⟨v, hPreAr2, hPreArith_3, hPreAr⟩ := pre (fun i => B.g (toNNRealSubm i) • z) R D B.I (toNNRealSubm3 s.srMem s.lam) (fun _ => hz.g hA _)
    (hR.trans (rkEqSm (by omega))) hD partEnt (Lift.lamBound_21 (by linarith))
  obtain ⟨u, hProjSz, hSymbol_5, hProjSz2⟩ := proj 𝒮 (smSz B.I) v _ _ (fun p => (APF.RMA.box (hZImpl p.1 (fun i => (toNNRealSubm i : ℤ))
    (fun i => B.g (toNNRealSubm i) • valueNonpos p) 6) (toNNRealSubm3 s.srMem s.lam • negFil (𝒮 p).W B.I))) (smSz4 _).1 hPreAr2 (by linarith)
    (by linarith)
  have hLoc3 : Loc B.smZMod5 := Loc.locA ⟨_, dependsCoord q B.natural3⟩ _
  obtain ⟨w, sm67, hBoxRat_2, hBoxRat⟩ := proj 𝒮 B.smZMod5 u _ _ (fun p => ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)) hLoc3 hProjSz
    (by linarith) (by linarith)
  have hAr3 := isRelBind 𝒮 u _ _ (fun p => ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p)) hProjSz (by linarith) (by linarith)
  have hSubmodZModEq_4 := isRelBind 𝒮 w _ _ (fun p => stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B (valueNonpos p))) sm67 (by linarith) (by linarith)
  refine ⟨(B.g 6)⁻¹ • w, (sm67.g hA _).mono (by linarith) (by linarith [step m]), ?_, ?_,
    ((((hPreAr.depGt hProjSz2).depGt hBoxRat).depGt hAr3).depGt hSubmodZModEq_4).mono (by linarith) ?_⟩
  ·
    have cc := (smMatCl (X := A.M.F) B.smZMod5).1.projSmul (smMatCl B.smZMod5).2
    rw [← dist_smul (B.g 6), loc3, smul_inv_smul]
    exact ((CAT0.distBd14 cc w (CAT0.projMem cc u)).trans hBoxRat_2).trans (by linarith [pos (c + 3)])
  · have genEq : ∀ (g : MixRen) (y : A.M.F), radius (g • y) = radius y := fun g y => by
      rw [radius, radius, ← dist_smul g y, valEqZero4]
    have h₁ := Lift.distLeMulNNRealLe B.smZMod5 u
    have h₂ := Lift.distLeMulNNRealLe (smSz B.I) v
    simp only [genEq, Fin.sum_univ_three] at hPreArith_3 ⊢
    unfold radius at h₁ h₂ hPreArith_3 ⊢
    linarith [dist_triangle w (stabProj B.smZMod5 u) 0, dist_triangle u (stabProj (smSz B.I) v) 0]
  · rintro p ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩
    have h₁ := h₁ fun i => (𝒮 p).evalEqZero2 (B.g (toNNRealSubm i) • valueNonpos p)
    rw [← Lift.labelMonoGt B hq hq' (idealLeOne p) _ (fix p), DenseD.coneMatEq, DenseD.isoEqEq, DenseD.smId10,
      DenseD.appIncGt _ (injGtCl (idealLeOne p))] at h₂
    have lab : ∀ g : MixRen, dist (A.reduceFil p.1 (g • z)) ((𝒮 p).evalEqZero2 (g • valueNonpos p)) = dist (A.reduceFil p.1 z) ((𝒮 p).evalEqZero2 (valueNonpos p)) :=
      fun g => by rw [res7, DenseD.appTopEq, dist_smul]
    simp only [lab, Fin.sum_univ_three] at h₁
    have h₂ := h₂.trans (add_le_add_left h₁ _)
    rw [res7, smul_inv_smul]
    exact ⟨by linarith, by linarith [pos (c + 3)], by linarith⟩

end APF.ResGeo
end
end

/- P.M14570 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA

section FilterPrimesPrimes
variable {q q' m : ℕ} [NeZero q] [NeZero q'] [NeZero m]

omit [NeZero q] [NeZero q'] in
theorem zModEqE {s : Sc} (B : Box q q') {E₀ : MSS → ZMod m} (h₀ : FilterPrimesPrimes s E₀ (lieLeNorm B.Y)) :
    ∃ E : MSS → ZMod m, FilterPrimesPrimes s E (lieLeNorm B.Y) ∧ Indep B.X (pairV B.Y E) ∧ ∀ v, moveVar (B.g v) E = E := by
  classical
  have locA4 : Loc B.Y := ⟨_, dependsCoord _ _⟩
  have unit : Indep E₀ fun _ => () := ⟨h₀.1.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [eventProb]⟩
  obtain ⟨E, U, hd, hE, -, opTgt, evenFm⟩ := disjointBd (V := sm2 m (lieLeNorm B.Y))
    (locA4.rootConjecture fun _ _ e => by simp only [sm2, lieLeNorm, e]) h₀.1 unit B.I
  have hAdjoinEq : DetBy E (pairV B.Y (smSz U)) := fun _ _ e => evenFm _ _ <| by
    simp only [pairV, sm2, lieLeNorm, (Prod.mk.inj e).1, (Prod.mk.inj e).2]
  refine ⟨E, ⟨hE, opTgt.trans h₀.2⟩, ?_, fun v => locEqZ hAdjoinEq (funext fun ω => Prod.ext
    (congrFun (B.mvPolynomialInl_2 v) ω) (congrFun (Renaming.zId2 (B.suppAlg v) hd (dependsSz U)) ω))⟩
  refine (indepA (Z' := pairV B.Y (smSz U)) (I' := insert (coordIdx q' B.natural2) U) (dependsCoord _ _)
    (fun ω ω' h => Prod.ext (dependsCoord _ _ fun n hn => h n ?_) (dependsSz U fun n hn => h n ?_)) ?_).mono
    smInjSm (zAux smInj hAdjoinEq)
  · simp [show n = _ by simpa using hn]
  · simp [Finset.mem_coe.1 hn]
  · rw [Finset.disjoint_singleton_left, Finset.mem_insert, not_or]
    exact ⟨B.ne, Finset.disjoint_left.1 hd (by simp)⟩

theorem addBd5 {A B C : MSS → Prop} (h : ∀ ω, A ω → B ω ∨ C ω) : eventProb A ≤ eventProb B + eventProb C :=
  (measureReal_mono (s₂ := {ω | B ω} ∪ {ω | C ω}) h).trans (measureReal_union_le _ _)

omit [NeZero m] in
theorem zModLeSubmod_5 {X : MSS → ZMod q} {Y : MSS → ZMod q'} {E : MSS → ZMod m} (hX : LocU X) (hi : Indep X Y) (v : ℕ) :
    eventProb (fun ω => ((X ω).val : ZMod m) + ((v : ℤ) : ZMod m) * E ω ≠ ((mvPPoly2 X (fun ω => v * lieLeNorm Y ω) ω).val : ZMod m)) ≤
      eventProb (fun ω => E ω ≠ sm2 m (lieLeNorm Y) ω) + v * q' / q := by
  have wrap := smLePow (V := fun ω => v * lieLeNorm Y ω) (m := v * q') hX
    (hi.mono smInjSm fun _ _ e => by simp only [lieLeNorm, e]) fun ω => by
      have : ((Y ω).val : ℝ) ≤ q' := by exact_mod_cast (ZMod.val_lt _).le
      simp only [lieLeNorm, Int.cast_mul, Int.cast_natCast]
      rw [abs_of_nonneg (by positivity)]
      gcongr
  refine (addBd5 fun ω h => ?_).trans (add_le_add le_rfl wrap)
  by_contra! e
  have cast := congrArg (Int.cast : ℤ → ZMod m) e.2
  simp only [lieLeNorm, Int.cast_add, Int.cast_mul, Int.cast_natCast] at cast
  exact h (by simp only [e.1, sm2, lieLeNorm, Int.cast_natCast, cast])
end FilterPrimesPrimes

theorem zModLeFinrankBound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (k : ℕ), k ≠ 0 →
    ∀ B : Box (s.logLeRk2 n C₀ (k + 1)) (s.logLeRk2 n C₀ k), ∃ E : MSS → ZMod ((p.1 : ℕ) ^ n), FilterPrimesPrimes s E (lieLeNorm B.Y) ∧
      Indep B.X (pairV B.Y E) ∧ (∀ v, moveVar (B.g v) E = E) ∧ ∀ v ≤ s.boxSubmodZMod C₀ + 1,
      eventProb (fun ω => rkBd p.1 n (B.X ω) + ((v : ℤ) : ZMod _) * E ω ≠ rkBd p.1 n (mvPPoly2 B.X (fun ω => v * lieLeNorm B.Y ω) ω)) ≤
        s.J⁻¹ ^ 3 := by
  filter_upwards [arSubIff n (C₀ := C₀) (by omega), MatPosBits.hat, addLePow_8 n h₀, cBd 2] with s mulEqCard hat wrap hJA p k hk B
  obtain ⟨hX, hY, hi⟩ := indepIff.1 (B.valE2 (s.leLeftLamLe _ _ _) (s.leLeftLamLe _ _ _))
  obtain ⟨E₀, dist12⟩ := hat (mulEqCard _ B.Y ((Nat.le_self_pow hk _).trans (Nat.le_add_right _ _)) hY) p
  obtain ⟨E, hE, hBddDeg2, inlA2⟩ := zModEqE B dist12
  refine ⟨E, hE, hBddDeg2, inlA2, fun v hvAux => (zModLeSubmod_5 hX hi v).trans ?_⟩
  calc _ ≤ s.J⁻¹ ^ 4 + ((s.boxSubmodZMod C₀ + 1 : ℕ) * (s.logLeRk2 n C₀ k : ℝ)) / s.logLeRk2 n C₀ (k + 1) := by gcongr; exact hE.2
    _ ≤ s.J⁻¹ ^ 3 * (2 * s.J⁻¹) := by linarith [wrap k]
    _ ≤ s.J⁻¹ ^ 3 := mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one]        <;> linarith)

theorem distBound_63 (n C₀ : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem), ∀ j < n, ∀ L L', LocU L → LocU L' → eventProb (fun ω => L ω ≠ L' ω) ≤ s.J⁻¹ ^ 3 →
    dist (T.q j L) (T.q j L') ≤ 1 := by
  filter_upwards [nLeLam 2, logBound_50 n C₀, lamBound_16, cLeLam 8, cBd 2] with s binBd log ⟨_, hi⟩ hl hJA p W _
    T j hj L L' hL hL' h
  have mulReal : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
    calc s.J⁻¹ ^ 3 ≤ 2⁻¹ ^ 3 := by gcongr
      _ ≤ 1 / 2 := by norm_num
  have opTgt := distLeBinEnt (T.hLt2 j hj).eqv (valIffComap.1 (T.diagonalLePow j hj)) hL hL' h mulReal
  have dimA := binBd _ _ (by positivity) le_rfl (log p)
  have small : s.tiA 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  rw [ZMod.card, mul_zero, zero_add] at opTgt
  refine opTgt.trans (le_trans ?_ (dimA.trans small))
  gcongr
  nlinarith

/-- 以 s.tiA 17 为上界。 -/
theorem distBound_64 (n C₀ : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem), ∀ j < n, ∀ a : ℝ≥0, s.lam * s.t ≤ a → a ≤ s.lam ^ 17 → ∀ E₁ E₂ c, LocU (pairV E₁ E₂) →
    dist (poly2 T j E₁ E₂ c) ((poly2 T j E₁ E₂ c).truncate a) ≤ s.tiA 17 := by
  filter_upwards [distBd23 17, lamBound_16, lamBd2, evalEqDep (1600 * (n + 1))] with s clip ⟨hw, hi⟩ ⟨h2, hl, _⟩ ht p W _
    T j hj a ha ha' E₁ E₂ c hE
  have hL := shiftMod hE c
  obtain ⟨h₁, h₂, -⟩ := indepIff.1 hL
  have hG : radius (T.G j E₂) ≤ √(n + 1) := Real.le_sqrt_of_sq_le <| by
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(T.hPowEqMul j hj.le E₂ h₂).1]
    nlinarith [j.cast_nonneg (α := ℝ)]
  have hΦ : radius (poly2 T j E₁ E₂ c) ≤ 4 * s.lam * √(n + 1) := by
    have := mul_le_mul hi hG (valNN _) (by linarith)
    linarith [spanLeCard (T.q j (isHomMap E₁ E₂ c)) (hiN s.srMem s.lam • T.G j E₂), val3 (hiN s.srMem s.lam) (T.G j E₂),
      T.hLamBd j hj _ h₁]
  have root : 40 * √(n + 1) ≤ √s.t := Real.le_sqrt_of_sq_le (by rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith)
  refine clip _ a (T.lam12 j hj _ _ hL) ha' (le_trans ?_ ha)
  calc _ ≤ 10 * √s.t * (4 * s.lam * √(n + 1)) := by gcongr
    _ = s.lam * (√s.t * (40 * √(n + 1))) := by ring
    _ ≤ s.lam * (√s.t * √s.t) := by gcongr; linarith
    _ = s.lam * s.t := by rw [Real.mul_self_sqrt (by linarith)]

theorem lamBound_24 : ∀ᶠ s : Sc in subIff2, ∀ {L : Type} [CRL L] (x : L2F L) (a : ℝ≥0), IntgFac x → (a : ℝ) ≤ s.lam ^ 2 →
    100 * s.t * radius x ^ 2 ≤ a ^ 2 → hiN s.srMem s.lam * dist x (x.truncate a) ≤ s.tiA 17 := by
  filter_upwards [distBd23 19, lamBd4 2 1 17, lamBound_16, lamBd2] with s clip tiA ⟨_, hi⟩ ⟨h2, hl, _⟩ L _ x a hx ha h
  have opTgt := clip x a hx (ha.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) <|
    (abs_le_of_sq_le_sq' (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)]; linarith) a.coe_nonneg).2
  exact (mul_le_mul hi opTgt dist_nonneg (by linarith)).trans (by simpa using tiA)

/-- 利用单调性证明 ℝ, (∀ σ, 0 ≤ err σ) 等条件。 -/
theorem differentialEqEval {p : ℕ} [Fact p.Prime] [NeZero p] {sm29 : ResGG p} {n : ℕ} {lam η : ℝ} (S : DenseD sm29 n lam η)
    (L : SubHom S.W.M S.W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → AlgebraicClosure (ZMod p)} {ϑ : ℝ≥0}
    {r : ℕ} {π R : ℝ} (hValuePos_4 : 0 < ϑ) (hν : UnivFilterH ν π) (hπ₀ : 0 ≤ π) (hπ : 80 * r ^ 3 * π ≤ 1) (hR : 0 ≤ R)
    (hr : R + ϑ ≤ r * ϑ) (g : ι → MixRen) {w : S.W.M.F} (hw : StepH w R) {subringAux_19 : sm29.M.F} (hz : StepStep subringAux_19 ϑ (r * ϑ))
    {ξ : L2F L.S} (hξ : L.StepSubSubalgebraEndCond ν ϑ (fun i => g i • w) ξ) :
    ∃ err : (Fin (2 * r) → ι) → ℝ, (∀ σ, 0 ≤ err σ) ∧ (𝔼 σ, err σ) ≤ 5 * r * (ϑ : ℝ) ^ 2 ∧
      ∀ σ, Function.Injective (ν ∘ σ) → dist (injectiveData sm29.mass ν ϑ r (fun i => g i • subringAux_19) σ 0) (S.evalEqZero2 (L.evalEq_14 0 ξ)) ≤
        √(err σ) + dist subringAux_19 (S.evalEqZero2 w) + 9 * √r * ϑ := by
  obtain ⟨L'⟩ := submonoidEndAckMembership sm29.M sm29.mass
  have pos : (0 : ℝ) < ϑ := hValuePos_4
  have hr₁ : (1 : ℝ) ≤ r := le_of_mul_le_mul_right (by linarith) pos
  have width : 2 * (r * ϑ) * π ≤ ϑ := by
    have : r * π ≤ r ^ 3 * π := by gcongr; exact le_self_pow₀ hr₁ (by norm_num)
    nlinarith
  have cellA : ∀ i, StepStep (g i • subringAux_19) ϑ (r * ϑ) := fun i => (stepH3 (g i)).2 hz
  have range : ∀ i, StepH (g i • w) R := fun i => (stepH3 (δ := 0) (g i)).1 hw
  have range' : ∀ i, StepH (S.evalEqZero2 (g i • w)) (r * ϑ) := fun i => StepH.mono (R := R)
    ⟨(congrArg (S.φ.app Unit) (range i).1).trans (map_top _), fun a ha =>
      (congrArg (S.φ.app Unit) ((range i).2 a ha)).trans (map_bot _)⟩ (by linarith)
  obtain ⟨ξ₁, h₁, -⟩ := L'.exMatIsUnit hν pos (by positivity) width _ fun i => (cellA i).2
  obtain ⟨ξ₂, h₂, -⟩ := L'.exMatIsUnit hν pos (by positivity) width _ range'
  obtain ⟨err, e₀, e₁, e₂⟩ := distLeErr sm29.mass L' hValuePos_4 hν hπ cellA h₁
  refine ⟨err, e₀, e₁, fun σ hσ => ?_⟩
  have evalBd : dist ξ₁ ξ₂ ≤ dist subringAux_19 (S.evalEqZero2 w) := (h₁.evalBd h₂).trans <|
    Finset.expect_le Finset.univ_nonempty fun i _ => by rw [S.appTopEq, dist_smul]
  have compare : dist (S.evalEqZero2 (L.evalEq_14 0 ξ)) (L'.evalEq_14 0 ξ₂) ≤ 9 * √r * ϑ :=
    appStepCond S.W.mass sm29.mass S.φ S.logAbs L L' hValuePos_4 hν hπ hR hr range hξ h₂ 0
  linarith [dist_triangle4_right (injectiveData sm29.mass ν ϑ r (fun i => g i • subringAux_19) σ 0) (S.evalEqZero2 (L.evalEq_14 0 ξ)) (L'.evalEq_14 0 ξ₁)
    (L'.evalEq_14 0 ξ₂), Real.le_sqrt_of_sq_le (e₂ σ hσ 0), L'.distBound_40 0 ξ₁ ξ₂]

end APF.ResGeo.InjNat
end
end

/- P.M52607 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA InjNat

private theorem injectiveGt_9 (A : Type) [Ring A] (p : ℕ) [CharP A p] {k : ℕ} (hk : k ≤ p) :
    Function.Injective fun v : Fin k => (((v : ℕ) : ℤ) : A) := fun v w e => by
  simp only [Int.cast_natCast] at e
  exact Fin.ext (((CharP.natCast_eq_natCast A p).1 e).eq_of_lt_of_lt (v.2.trans_le hk) (w.2.trans_le hk))

/-- 选取 χ 使 StepH χ (s.lam ^ 2)。 -/
theorem stepCondNeToReal (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem) (L : SubHom W.M W.mass) (j : ℕ), j < n → ∀ E₁ E₂, LocU (pairV E₁ E₂) →
    ∃ χ : L2F L.S, StepH χ (s.lam ^ 2) ∧ L.stepSub_2 χ ≠ ∞ ∧ (L.stepSub_2 χ).toReal ≤ s.lam ^ 4 ∧ ∀ i : ℤ,
      dist (L.evalEq_14 (i : AlgebraicClosure (ZMod (p.1 : ℕ))) χ)
        (APF.RMA.box (T.q j (isHomMap E₁ E₂ i)) (hiN s.srMem s.lam • T.G j E₂)) ≤ 3 := by
  filter_upwards [distBound_64 n C₀, lamBound_16, powLeMul_2, lamBd2, evalE9 2 2, cLeLam 3] with s clip ⟨hw, _⟩
    ⟨_, _, _, hτ, _⟩ ⟨ht, hl, hJA⟩ hl₂ wrapAux p W _ T L j hj E₁ E₂ hE
  have k₁ : s.lam ≤ ⌈s.lam⌉₊ := Nat.le_ceil _
  have k₂ : (⌈s.lam⌉₊ : ℝ) ≤ 2 * s.lam := by linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam by linarith)]
  have k₃ : 3 ≤ ⌈s.lam⌉₊ := by exact_mod_cast wrapAux.trans k₁
  have mvPolynomialIff : ⌈s.lam⌉₊ ≤ (p.1 : ℕ) := Nat.ceil_le.2 (le_trans (by nlinarith) (powBoundAux_123 h₀ (by linarith) p))
  have R₂ : (⌈s.lam * s.t⌉₊ : ℝ) ≤ 2 * (s.lam * s.t) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ s.lam * s.t by positivity), show 1 ≤ s.lam * s.t by nlinarith]
  have R₃ : (⌈s.lam * s.t⌉₊ : ℝ) ≤ s.lam ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl₂ (show 0 ≤ s.lam by linarith)]
  have root : √(winMass s.srMem) ≤ 1 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  obtain ⟨χ, range, fin, dg, opTgt⟩ := existsRootLam L p.1 (by omega) (injectiveGt_9 _ p.1 mvPolynomialIff) (poly2 T j E₁ E₂) ⌈s.lam * s.t⌉₊
    (β := 7 / 10) (fun c => clip p W T j hj _ (Nat.le_ceil _)
      (R₃.trans (pow_le_pow_right₀ (by linarith) (by norm_num))) E₁ E₂ c hE) fun c =>
    (T.distLeMul6 j hj _ _ c E₁ E₂ k₃ (injectiveGt_9 _ p.1 mvPolynomialIff) hE).trans <|
      calc 7 * s.lam * √(winMass s.srMem) ≤ 7 * ⌈s.lam⌉₊ * (1 / 10) := by gcongr
        _ = _ := by ring
  refine ⟨χ, range.mono R₃, fin, dg.trans ?_, fun i => (opTgt i).trans (by linarith)⟩
  calc _ ≤ 2 * s.lam * (2 * (s.lam * s.t)) ^ 2 / 4 := by gcongr
    _ = s.lam ^ 3 * (2 * s.t ^ 2) := by ring
    _ ≤ s.lam ^ 3 * s.lam := by gcongr
    _ = s.lam ^ 4 := by ring

/-- 在给定条件下推出 let z。 -/
private theorem submodMatrixLeFinrankBound (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1)
    [W.IsDense] (T : TowerConstsAux W n s.lam s.srMem) (L : SubHom W.M W.mass) (j : ℕ), j < n →
    ∀ {q' : ℕ} (X : MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) (Y : MSS → ZMod q') (E : MSS → ZMod ((p.1 : ℕ) ^ n)) yo (δ : ℝ)
    (y : W.M.F) (ξ : L2F L.S), sm7 T j δ yo → LocU X → LocU E → Indep X (pairV Y E) → StabFix E y →
    dist y (hiN s.srMem s.lam • T.G j E) ≤ s.tiA 17 →
    (∀ v ≤ s.boxSubmodZMod C₀ + 1, eventProb (fun ω => rkBd p.1 n (X ω) + ((v : ℤ) : ZMod _) * E ω ≠
      rkBd p.1 n (mvPPoly2 X (fun ω => v * lieLeNorm Y ω) ω)) ≤ s.J⁻¹ ^ 3) →
    let z := fun i : Fin (s.boxSubmodZMod C₀ + 1) => (APF.RMA.box (yo (mvPPoly2 X fun ω => ((i : ℕ) + 1 : ℕ) * lieLeNorm Y ω)) y)
    (∀ i, StepH (z i) (s.lam ^ 5) ∧ radius (z i) ≤ 2 * s.t ^ 2 * s.lam) → L.StepSubSubalgebraEndCond (boxMod2 _) (s.tiA 16) z ξ →
    StepH ξ (s.lam ^ 5) → sm7 T j (δ + s.erA a * s.lam) (locA3 X (stabProj X (L.evalEq_14 0 ξ))) := by
  filter_upwards [arithmeticSubIff_11, subIffAlgClosure h₀, stepCondNeToReal n h₀, distBound_64 n C₀, distBound_63 n C₀, lamBound_24,
    logBound_57 n h₀ (ex n 0 + 1), lamBound_16, powLeMul_2, lamBound_23 a, lamPos_2, lamBd2, evalE9 2 2] with s splits cardBd evalEqMap
    modLog_2 mod modLog log ⟨_, hi⟩ ⟨_, torsionPoints, _, hτ, _⟩ subCard ⟨hValuePos_4, _, _⟩ ⟨ht, hl, _⟩ hl₂ p W _ T L j hj q' X Y E yo δ y ξ
    h hX hE iX xEqZero hy wrap z hz hξ range
  let f : Fin (s.boxSubmodZMod C₀ + 1) → ZMod q' × ZMod ((p.1 : ℕ) ^ n) → ℤ := fun i c => ((i : ℕ) + 1 : ℕ) * (c.1.val : ℤ)
  have closeA : StabFix (pairV Y E) y := xEqZero.mono smInj2
  have sr8 : ∀ i, StabFix (pairV X (pairV Y E)) (z i) := fun i =>
    smMatGt ((h.eqv.evalEqU (indepGt_7 hX iX (f i)).1).mono (injGt (f i))) (closeA.mono smInj2)
  have hs : LowAct L _ _ _ _ _ _ z _ := splits W L _ _ _ z ξ (cardBd p) (fun i => ⟨sr8 i, hz i⟩) hξ range
  have hu := submodMatrix_47 L hValuePos_4.le sr8 hξ 0
  have pow : ∀ {b c : ℕ}, b ≤ c → s.lam ^ b ≤ s.lam ^ c := pow_le_pow_right₀ (by linarith)
  have lt : s.lam * s.t ≤ s.lam ^ 2 := by nlinarith
  have hLamEq_26 : ((s.lam * s.t).toNNReal : ℝ) = s.lam * s.t := Real.coe_toNNReal _ (by nlinarith)
  have hToNNRealEqCoeToNNReal_8 : ((s.t ^ 2).toNNReal : ℝ) = s.t ^ 2 := Real.coe_toNNReal _ (sq_nonneg _)
  refine ⟨(eqvEqY hX (smMat11 X _)).1, fun X' hX' F hF fractionRingMvPolynomial_13 => ?_, fun F F' hF => ?_⟩
  · refine (finrankBoundLoc (ε := Prod.snd) hj h hX iX hE (fun i : Fin (s.boxSubmodZMod C₀ + 1) => ((i : ℕ) + 1 : ℕ)) f
      (fun i => (Int.cast_natCast _).symm) hu hs hy (a := (s.lam * s.t).toNNReal)
      (hLamEq_26.trans_le (lt.trans (pow (by norm_num))))
      (fun E₁ E₂ c => modLog_2 p W T j hj _ hLamEq_26.ge (hLamEq_26.trans_le (lt.trans (pow (by norm_num)))) E₁ E₂ c)
      (fun E₁ E₂ hE => ?_) (fun i => wrap _ i.2) (mod p W T j hj) X' hX' F hF fractionRingMvPolynomial_13).trans (by linarith)
    obtain ⟨χ, hFin, fin, dg, opTgt⟩ := evalEqMap p W T L j hj E₁ E₂ hE
    exact ⟨χ, hFin.mono (pow (by norm_num)), fin, (mul_le_mul_of_nonneg_left dg hValuePos_4.le).trans torsionPoints, opTgt⟩
  · refine (locGtLam h hX iX f closeA hu hs (a := (s.t ^ 2).toNNReal) ?_ (by linarith) (fun X' hX' => ?_) F F' hF).trans
      (by linarith)
    · rw [hToNNRealEqCoeToNNReal_8]
      nlinarith [mul_le_mul_of_nonneg_right hi (sq_nonneg s.t), pow (show 2 ≤ 5 by norm_num)]
    · refine modLog _ _ (submodSizeSubmodCond hX'.1) (by rw [hToNNRealEqCoeToNNReal_8]; nlinarith) ?_
      have := log (ex n j + 1) (by unfold ex; omega)
      rw [radiusentropy hX'.1, hX'.H, ZMod.card, hToNNRealEqCoeToNNReal_8]
      nlinarith

/-- 构造满足模整数环条件的 u。 -/
theorem arithmeticSubIff_12 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (sm29 : ResGG p.1)
    (S : DenseD sm29 n s.lam s.srMem) (j : ℕ), j < n → ∀ (B : Box (s.logLeRk2 n C₀ (ex n j + 1)) (s.logLeRk2 n C₀ (ex n j)))
    (yo : (MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) → S.W.M.F) (δ R e : ℝ) (r : ℕ) (subringAux_19 : sm29.M.F),
    sm7 S.T j δ yo → StepH (yo B.X) R → radius (yo B.X) ≤ s.t ^ 2 * s.lam → R + 3 * s.lam * s.t ≤ r * s.polyMvP 16 →
    (r : ℝ) * s.polyMvP 16 ≤ s.lam ^ 4 → StepStep subringAux_19 (s.polyMvP 16) (r * s.polyMvP 16) →
    (∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist subringAux_19 (S.evalEqZero2 (APF.RMA.box (yo B.X) (hiN s.srMem s.lam • S.T.G j E))) ≤ e) →
    ∃ (u : S.W.M.F) (err : (Fin (2 * r) → Fin (s.boxSubmodZMod C₀ + 1)) → ℝ), (∀ σ, 0 ≤ err σ) ∧
      (𝔼 σ, err σ) ≤ 5 * r * (s.polyMvP 16 : ℝ) ^ 2 ∧ StepH u (R + 2 * s.lam * s.t) ∧
      sm7 S.T j (δ + s.erA a * s.lam) (locA3 B.X (stabProj B.X u)) ∧
      ∀ σ, Function.Injective (boxMod2 (AlgebraicClosure (ZMod (p.1 : ℕ))) ∘ σ) →
        dist (injectiveData sm29.mass (boxMod2 _) (s.polyMvP 16) r (fun i => B.g (i + 1) • subringAux_19) σ 0) (S.evalEqZero2 u) ≤ √(err σ) + e + 1 := by
  filter_upwards [submodMatrixLeFinrankBound n h₀ a, zModLeFinrankBound n h₀, subIffAlgClosure h₀, lamBound_24, lamBound_16, powLeMul_2, lamPos_2, lamBd2, evalEqDep n]
    with s shadow hat cardBd clip ⟨hw, hi⟩ ⟨polyMvP, _, hLamEqBy_3, hτ, cellA⟩ ⟨hValuePos_4, _, hπ⟩ ⟨ht, hl, hJA⟩ hn p sm29 S j hj B yo δ R e r
    subringAux_19 h hR hm hr hr' hz he
  obtain ⟨E, hE, hBddDeg2, inlA2, wrap⟩ := hat p (ex n j) (by unfold ex; omega) B
  obtain ⟨L⟩ := submonoidEndAckMembership S.W.M S.W.mass
  have hX := (indepIff.1 (B.valE2 (s.leLeftLamLe _ _ _) (s.leLeftLamLe _ _ _))).1
  have hR₀ : 0 ≤ R := (valNN _).trans (hR.filterLeB S.W.mass).1
  have lt : 1 ≤ s.lam * s.t := by nlinarith
  rw [polyMvP] at hr hr'
  have coe : (s.t.toNNReal : ℝ) = s.t := Real.coe_toNNReal _ (by linarith)
  set y := hiN s.srMem s.lam • (S.T.G j E).truncate s.t.toNNReal
  have xEqZero : StabFix E y := smMat7 (fun g hg => by rw [actStepCondEq, (S.T.eqvReflMat j hj.le).eqv.evalEqU hE.1 g hg]) _
  have ry : StepH y (2 * s.lam * s.t) := ((stepH2 _ _).smul _).mono (by rw [coe]; gcongr)
  have hy : dist y (hiN s.srMem s.lam • S.T.G j E) ≤ s.tiA 17 := by
    rw [RMA.distE, dist_comm]
    refine clip _ _ (S.T.hPowEqMul j hj.le E hE.1).2 (by rw [coe]; nlinarith) ?_
    have : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    rw [(S.T.hPowEqMul j hj.le E hE.1).1, coe]
    nlinarith [mul_le_mul_of_nonneg_left hw (j.cast_nonneg (α := ℝ))]
  have subringAux_507 : StepH (APF.RMA.box (yo B.X) y) (R + 2 * s.lam * s.t) := hR.box ry
  have small : R + 2 * s.lam * s.t ≤ s.lam ^ 5 := by
    linarith [pow_le_pow_right₀ (show 1 ≤ s.lam by linarith) (show 4 ≤ 5 by norm_num)]
  have algebraMapEqSingle : ∀ i : Fin (s.boxSubmodZMod C₀ + 1), StepH (B.g (i + 1) • (APF.RMA.box (yo B.X) y)) (R + 2 * s.lam * s.t) := fun i =>
    (stepH3 (δ := 0) _).1 subringAux_507
  have oneInf : (fun i : Fin (s.boxSubmodZMod C₀ + 1) => B.g (i + 1) • (APF.RMA.box (yo B.X) y)) =
      fun i : Fin (s.boxSubmodZMod C₀ + 1) => (APF.RMA.box (yo (mvPPoly2 B.X fun ω => ((i : ℕ) + 1 : ℕ) * lieLeNorm B.Y ω)) y) :=
    funext fun i => by rw [isoWithEq, h.eqv _ _ hX, B.mvPolynomialInl, xEqZero _ (inlA2 _)]
  have hJ₀ : 0 ≤ s.J⁻¹ := inv_nonneg.2 (by linarith)
  obtain ⟨ξ, hξ, range⟩ := L.exMatIsUnit (cardBd p) hValuePos_4 (by positivity)
    (le_trans (by gcongr; linarith [show 0 ≤ s.lam ^ 5 by positivity]) hπ) _ algebraMapEqSingle
  obtain ⟨err, e₀, e₁, e₂⟩ := differentialEqEval S L (ϑ := s.polyMvP 16) (r := r) (by rw [← NNReal.coe_pos, polyMvP]; exact hValuePos_4) (cardBd p) hJ₀
    (cellA r hr').1 (by positivity) (by rw [polyMvP]; linarith) (fun i => B.g (i + 1)) subringAux_507 hz (polyMvP ▸ hξ)
  refine ⟨L.evalEq_14 0 ξ, err, e₀, e₁, (L.stepCondIff 0).2 range, ?_, fun σ hσ => (e₂ σ hσ).trans ?_⟩
  · refine shadow p S.W S.T L j hj B.X B.Y E yo δ y ξ h hX hE.1 hBddDeg2 xEqZero hy wrap (fun i => ?_) (oneInf ▸ hξ)
      (range.mono small)
    rw [← oneInf]
    refine ⟨(algebraMapEqSingle i).mono small, ?_⟩
    rw [radius, ← valEqZero4 (B.g (i + 1)), dist_smul, ← radius]
    nlinarith [spanLeCard (yo B.X) y, (ry.filterLeB S.W.mass).1]
  · have hDistBoundEq := distBd (yo B.X) (hiN s.srMem s.lam • S.T.G j E) (yo B.X) y
    rw [dist_self, dist_comm _ y, ← S.dist8] at hDistBoundEq
    rw [polyMvP]
    linarith [dist_triangle subringAux_19 (S.evalEqZero2 (APF.RMA.box (yo B.X) (hiN s.srMem s.lam • S.T.G j E))) (S.evalEqZero2 (APF.RMA.box (yo B.X) y)), he E hE,
      (cellA r hr').2]

end APF.ResGeo
end
end

/- P.M78171 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA

theorem spanLeCard {X : Type*} [MetricSpace X] [RMA X] [CAT0 X] (x y : X) : radius (APF.RMA.box x y) ≤ radius x + radius y := by
  simpa only [boxEqTop, radius] using distBd x y 0 0

theorem arSubIff2 : ∀ᶠ s : Sc in subIff2, AMAlg s.srMem s.lam := by
  filter_upwards [evalEqDep 3, cLeLam 0] with s ht hl
  have h : s.t⁻¹ ≤ 1 / 3 := by rw [one_div]; gcongr
  have h0 : 0 < s.t⁻¹ := by positivity
  refine subA (by change 0 < s.t⁻¹ ^ 2; positivity) ?_ hl
  change s.t⁻¹ ^ 2 < _
  nlinarith

theorem arithmeticSubIff_5 : ∀ᶠ s : Sc in subIff2, s.t⁻¹ / 2 ≤ √(winMass s.srMem) ∧ √(winMass s.srMem) ≤ s.t⁻¹ := by
  filter_upwards [arSubIff2, evalEqDep 1] with s h ht
  have h0 : 0 < s.t⁻¹ := by positivity
  have e : s.srMem = s.t⁻¹ ^ 2 := rfl
  refine ⟨Real.le_sqrt_of_sq_le ?_, Real.sqrt_le_iff.2 ⟨h0.le, e ▸ h.expBd2⟩⟩
  have := h.hLe_7
  rw [e] at this ⊢
  nlinarith

theorem lamNonneg : ∀ᶠ s : Sc in subIff2, 0 ≤ (1 + 3 / √s.t) * lo s.srMem s.lam * winMass s.srMem ∧
    (1 + 3 / √s.t) * lo s.srMem s.lam * winMass s.srMem ≤ s.lam := by
  filter_upwards [arSubIff2, evalEqDep 1, cLeLam 0] with s h ht hl
  have h₁ : 1 ≤ √s.t := Real.one_le_sqrt.2 ht
  have h₂ : 3 / √s.t ≤ 3 := div_le_self (by norm_num) h₁
  have h₃ : 0 ≤ lo s.srMem s.lam := by linarith [h.mulBd2]
  have h₄ : 0 ≤ winMass s.srMem := by linarith [h.hLe_7, h.pos]
  refine ⟨by positivity, ?_⟩
  calc (1 + 3 / √s.t) * lo s.srMem s.lam * winMass s.srMem ≤ (1 + 3) * s.lam * (1 / 4) := by
        gcongr
        · exact h.lo_le
        · linarith [h.expBd2, h.small]
    _ = s.lam := by ring

section ValMvPH
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} {n j : ℕ} {lam η α : ℝ} (T : TowerConstsAux W n lam η)

theorem lamBound_19 (hj : j ≤ n) (hw : 0 ≤ winMass η) {E} (hE : LocU E) : radius (T.G j E) ≤ √(n * winMass η) :=
  Real.le_sqrt_of_sq_le ((T.hPowEqMul j hj E hE).1.trans_le (by gcongr))

end ValMvPH

end APF.ResGeo.TranscendentalEval
end
end

/- P.M21861 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA

theorem mulLePow_44 {a b Z S β m : ℝ} (hS : 0 ≤ S) (hSLeZ : S ≤ Z) (ha : |a - Z| ≤ β) (hb : |b - S| ≤ β)
    (hm : Z ^ 2 - S ^ 2 ≤ 2 * m) : b * (a - b) ≤ m + 2 * β * Z + 2 * β ^ 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, b = S + u := ⟨b - S, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v, a = Z + v := ⟨a - Z, by ring⟩
  rw [add_sub_cancel_left, abs_le] at ha hb
  have hβ : 0 ≤ β := by linarith [ha.1, ha.2]
  have main : S * (Z - S) ≤ m := by nlinarith
  have h₁ : S * v ≤ S * β := mul_le_mul_of_nonneg_left ha.2 hS
  have h₂ : u * (Z - S) ≤ β * (Z - S) := mul_le_mul_of_nonneg_right hb.2 (sub_nonneg.2 hSLeZ)
  have h₃ : -u * S ≤ β * S := mul_le_mul_of_nonneg_right (by linarith [hb.1]) hS
  have h₄ : β * S ≤ β * Z := mul_le_mul_of_nonneg_left hSLeZ hβ
  have h₅ : u * v ≤ β ^ 2 := by nlinarith [sq_nonneg (u - v), sq_le_sq' ha.1 ha.2, sq_le_sq' hb.1 hb.2]
  nlinarith [sq_nonneg u, sq_nonneg β]

variable {p : ℕ} [Fact p.Prime] [NeZero p] {sm29 : ResGG p} {n j k : ℕ} {lam η α : ℝ} (S : DenseD sm29 n lam η)

theorem distBd21 (hk : k ≤ p) (D : BinFm.Data sm29.M k) (hg : ∀ v, D.g v = matZ _ !![1, ((v : ℕ) : ℤ); 0, 1]) {Q : ℤ}
    (hQ : D.saMvP (Q, (1 : ℤ))) (x : Fin k → S.W.M.F) :
    dist (D.rHBd (Q, (1 : ℤ))) (S.evalEqZero2 (hZImpl p (exMvIdeal k) x Q)) ≤ ∑ v, dist (D.z v) (S.evalEqZero2 (x v)) := by
  have hc := injGtOnePt (AlgebraicClosure (ZMod p)) p hk
  have e : D.rHBd (Q, (1 : ℤ)) = hZImpl p (exMvIdeal k) D.z Q := by
    rw [rangeBdOnePtEq p hc sm29.mass D (fun v => (hg v).trans (onePt8 _ v)), ← D.stepVarEq hQ, Int.cast_one]
  rw [e, DenseD.evalEqZero2, ← appA p hc]
  exact distBd19 p hc _ _ Q

theorem toNNRealLePow_3 {W : ResGG p} (T : TowerConstsAux W n lam η) (hj : j < n) (hα : α ∈ Set.Icc (0 : ℝ) 1) (hw : 0 ≤ winMass η)
    (hl : 0 ≤ lo η lam) {E E'} (hE : LocU E) (hEImpl : LocU E') :
    radius (lab T j α E E') ≤ 2 * lo η lam * √(n * winMass η) := by
  rw [lab, val3, toNNRealSubm2, Real.coe_toNNReal _ hl]
  have := (spanLeCard _ _).trans (add_le_add (mulBd12 T hj hα hw hE) (lamBound_19 T hj.le hw hEImpl))
  nlinarith

/-- 以 (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) 为上界。 -/
theorem hLeAdd {k l η β Z τ ν ω : ℝ} (hk : 1 ≤ k) (hl : 0 ≤ l) (hτ : 1 ≤ τ) (hν : 1 ≤ ν) (hω : 0 ≤ ω)
    (hη : η ≤ 1 / τ) (hβ₀ : 0 ≤ β) (hβ : β ≤ l * ω / (8 * ν * τ)) (dependsOnAux_13 : 0 ≤ Z) (hZImpl : Z ≤ k * (2 * l * (ν * ω))) :
    k * l * ((1 + η) * l * ω ^ 2) + 2 * β * Z + 2 * β ^ 2 ≤ (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) := by
  have inl57 : 0 < τ := by linarith
  have h₁ : k * l * ((1 + η) * l * ω ^ 2) ≤ (1 + 1 / τ) * (k * l ^ 2 * ω ^ 2) :=
    calc _ = (1 + η) * (k * l ^ 2 * ω ^ 2) := by ring
      _ ≤ _ := by gcongr
  have h₂ : 2 * β * Z ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) :=
    calc 2 * β * Z ≤ 2 * (l * ω / (8 * ν * τ)) * (k * (2 * l * (ν * ω))) := by gcongr
      _ = 1 / 2 * (1 / τ * (k * l ^ 2 * ω ^ 2)) := by field_simp; ring
      _ ≤ _ := by
        have : 0 ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) := by positivity
        linarith
  have h₃ : 2 * β ^ 2 ≤ 1 / τ * (k * l ^ 2 * ω ^ 2) :=
    calc 2 * β ^ 2 ≤ 2 * (l * ω / (8 * ν * τ)) ^ 2 := by gcongr
      _ = 1 / τ * (1 / (32 * ν ^ 2 * τ) * l ^ 2 * ω ^ 2) := by field_simp; ring
      _ ≤ _ := by
        gcongr
        refine le_trans ?_ hk
        rw [div_le_one (by positivity)]
        nlinarith [one_le_pow₀ (n := 2) hν]
  have : (1 + 3 / τ) * (k * l ^ 2 * ω ^ 2) = (1 + 1 / τ) * (k * l ^ 2 * ω ^ 2) + 2 * (1 / τ * (k * l ^ 2 * ω ^ 2)) := by
    ring
  linarith

variable (hw : AMAlg η lam) (hl : 2 ≤ lam) (hj : j < n) (hk : 5 ≤ k) (hkp : k ≤ p) (hα : 1 / 2 ≤ α) (hα' : α ≤ 1)
  {E₁ E₂ : MSS → ZMod (p ^ n)} (hE : LocU (pairV E₁ E₂)) (Q : ℤ)
include hw hj hk hkp hα hα' hE

theorem labLam {W : ResGG p} (T : TowerConstsAux W n lam η) :
    let x := fun v : Fin k => lab T j α (isHomMap E₁ E₂ (exMvIdeal k v)) E₂
    (∀ v, (k * radius (x v)) ^ 2 - radius (hZImpl p (exMvIdeal k) x Q) ^ 2 ≤ 2 * k * lo η lam * (hiEnd η lam - lo η lam)) ∧
    dist (((k : ℝ≥0) * toNNRealSubm2 η lam)⁻¹ • hZImpl p (exMvIdeal k) x Q)
      (APF.RMA.box (T.ValMvPH j (α - 1 / k) (isHomMap E₁ E₂ Q)) (T.ValMvPH j (1 / k) E₂)) ≤ η * √(2 * winMass η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  refine T.toNNRealDist j hj k (exMvIdeal k) Q α E₁ E₂ (by omega) (injGtOnePt _ p hkp) (le_trans ?_ hα) hα' hE
  rw [div_le_iff₀ (by linarith)]
  linarith [hw.expBd4, hw.small]

include hl
theorem distLeAdd_9 {h : sm29.M.F} {e : ℝ}
    (hh : dist h (S.evalEqZero2 (hZImpl p (exMvIdeal k) (fun v => lab S.T j α (isHomMap E₁ E₂ (exMvIdeal k v)) E₂) Q)) ≤ k * lo η lam * e) :
    dist (((k : ℝ≥0) * toNNRealSubm2 η lam)⁻¹ • h) (S.evalEqZero2 (APF.RMA.box (S.T.ValMvPH j (α - 1 / k) (isHomMap E₁ E₂ Q)) (S.T.ValMvPH j (1 / k) E₂))) ≤
      e + 2 * η * √(winMass η) / k := by
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 < lo η lam := by linarith [hw.mulBd2]
  have h₁ := (labLam hw hj hk hkp hα hα' hE Q S.T).2
  rw [← S.dist8, S.isoEqEq] at h₁
  refine (dist_triangle _ _ _).trans (add_le_add ?_ (h₁.trans ?_))
  · rw [RMA.distE, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, toNNRealSubm2, Real.coe_toNNReal _ hlo.le,
      inv_mul_le_iff₀ (by positivity)]
    exact hh
  · have : √(2 * winMass η) ≤ 2 * √(winMass η) := by
      rw [Real.sqrt_mul two_pos.le]
      gcongr
      exact Real.sqrt_le_iff.2 ⟨two_pos.le, by norm_num⟩
    have := hw.pos
    calc η * √(2 * winMass η) / k ≤ η * (2 * √(winMass η)) / k := by gcongr
      _ = _ := by ring

/-- 给出 b * (∑ v, a v - b) 的上界。 -/
theorem sumLeLam {W : ResGG p} (T : TowerConstsAux W n lam η) {t β b : ℝ} {a : Fin k → ℝ} (ht : 1 ≤ t) (hη : η ≤ 1 / √t)
    (hβ : β ≤ lo η lam * √(winMass η) / (8 * √n * √t))
    (ha : ∀ v, k * |a v - radius (lab T j α (isHomMap E₁ E₂ (exMvIdeal k v)) E₂)| ≤ β)
    (hb : |b - radius (hZImpl p (exMvIdeal k) (fun v => lab T j α (isHomMap E₁ E₂ (exMvIdeal k v)) E₂) Q)| ≤ β) :
    b * (∑ v, a v - b) ≤ (1 + 3 / √t) * (k * lo η lam ^ 2 * winMass η) := by
  set x := fun v : Fin k => lab T j α (isHomMap E₁ E₂ (exMvIdeal k v)) E₂ with hx
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hlo : 0 ≤ lo η lam := by linarith [hw.mulBd2]
  have hw0 : 0 ≤ winMass η := by linarith [hw.hLe_7, hw.pos]
  have dependsOnAux_13 : 0 ≤ ∑ v, radius (x v) := Finset.sum_nonneg fun v _ => valNN _
  obtain ⟨v₀, -, hv₀⟩ := Finset.exists_max_image Finset.univ (fun v => radius (x v)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hZImpl : ∑ v, radius (x v) ≤ k * radius (x v₀) := by simpa using Finset.sum_le_card_nsmul _ _ _ hv₀
  have hm := (labLam hw hj hk hkp hα hα' hE Q T).1 v₀
  have hsum : |∑ v, a v - ∑ v, radius (x v)| ≤ β := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_mul_le_mul_left ?_ (show (0 : ℝ) < k by linarith))
    rw [Finset.mul_sum]
    simpa using Finset.sum_le_card_nsmul Finset.univ _ _ fun v _ => ha v
  refine (mulLePow_44 (m := k * lo η lam * ((1 + η) * lo η lam * √(winMass η) ^ 2)) (valNN _)
    (sumBd9 p (injGtOnePt _ p hkp) x Q) hsum hb ?_).trans ?_
  · have := mul_le_mul_of_nonneg_left hw.len (show 0 ≤ 2 * k * lo η lam by positivity)
    rw [Real.sq_sqrt hw0]
    linarith [pow_le_pow_left₀ dependsOnAux_13 hZImpl 2]
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    have := hLeAdd (k := k)     (by linarith) hlo (Real.one_le_sqrt.2 ht) (Real.one_le_sqrt.2 hn)
      (Real.sqrt_nonneg (winMass η)) hη ((abs_nonneg _).trans hb) hβ dependsOnAux_13 (hZImpl.trans ?_)
    · rwa [Real.sq_sqrt hw0] at this ⊢
    · gcongr
      rw [← Real.sqrt_mul (Nat.cast_nonneg n)]
      exact toNNRealLePow_3 T hj ⟨by linarith, hα'⟩ hw0 hlo (shiftMod hE _) (indepIff.1 hE).2.1

end APF.ResGeo.TranscendentalEval
end
end

/- P.M74735 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA

variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}

/-- 构造满足对数条件的 C'。 -/
theorem logBd40 (hA : NumMap d C) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ {k : ℕ} (E : AGG.SuppDeg A k) (R Q : ℕ),
    1 ≤ Q → (∀ v, E.R v = R) → (∀ v, E.exIsFac v = !![1, ((v : ℕ) : ℤ); 0, 1]) → E.H = k → (k : ℝ) ≤ s.lam ^ c →
    (R : ℝ) ≤ s.lam ^ c → d.D (E.rHBd (atTopElim (Q, 1))) ≤ ∑ v, d.D (E.z v) +
      Real.log Q * (radius (E.rHBd (atTopElim (Q, 1))).negShift * (∑ v, radius (E.z v).negShift - radius (E.rHBd (atTopElim (Q, 1))).negShift)) +
      s.lam ^ C' := by
  refine ⟨7 * c + 1, ?_⟩
  filter_upwards [cLeLam (8 * C), cLeLam 1] with s hC h1 k E R Q hQ hR hg hH hk hR'
  refine (logBd79 hA E hQ hR hg).trans (add_le_add_right ?_ _)
  have hl : 1 ≤ s.lam ^ c := one_le_pow₀ h1
  have := hA.nonneg
  have h₀ : 0 ≤ log7 C k R k := by
    have h₃ : 0 ≤ Real.log (2 * k) := by exact_mod_cast Real.log_natCast_nonneg (2 * k)
    have h₄ : 0 ≤ Real.log (2 * k * R) := by exact_mod_cast Real.log_natCast_nonneg (2 * k * R)
    unfold log7
    positivity
  calc (k + 1) * log7 C k R E.H ≤ (s.lam ^ c + s.lam ^ c) * (4 * C * (s.lam ^ c) ^ 6) := by
        rw [hH]
        gcongr
        exact logLePow8 hA.nonneg hl hk hR'
    _ = 8 * C * s.lam ^ (7 * c) := by ring
    _ ≤ s.lam * s.lam ^ (7 * c) := by gcongr
    _ = s.lam ^ (7 * c + 1) := by ring

variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include h₀

/-- 清除分母后证明对数的比较关系。 -/
theorem logLeSubm2 (C₁ : ℝ) : ∀ᶠ s : Sc in subIff2, ∀ k Q : ℕ, 1 ≤ Q → (k : ℝ) ≤ s.lam → Real.log Q ≤ C₁ * s.J →
    EvalGtNcard (s.tiA 1) fun p : sm12 C₀ s.J => ∀ v : Fin k, ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := by
  filter_upwards [powBd30 h₀, cBd (2 * C₁ + 2), lamBd 1 2, lamBd2] with s hn hC h2 ⟨ht, htlAux, hLamEqDivEqMulInv⟩ k Q hQ hk diffExp
  have hl : 0 < s.lam := by linarith
  have hJA : 1 ≤ s.J := by linarith
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have one : ∀ v : Fin k, EvalGtNcard (s.tiA 2) fun p : sm12 C₀ s.J => ¬ ((p.1.1 : ℕ) : ℤ) ∣ (Q : ℤ) + (v : ℕ) := fun v => by
    refine EvalGtNcard.coeffBd (by omega) ?_
    have hvAux : ((v : ℕ) : ℝ) ≤ s.J := (Nat.cast_le.2 v.2.le).trans (hk.trans hLamEqDivEqMulInv)
    have hv0Aux : (0 : ℝ) ≤ (v : ℕ) := Nat.cast_nonneg _
    have h₁ : Real.log |(((Q : ℤ) + (v : ℕ) : ℤ) : ℝ)| ≤ Real.log Q + (v : ℕ) := by
      push_cast
      rw [abs_of_pos (by linarith)]
      calc Real.log (Q + (v : ℕ)) ≤ Real.log (Q * ((v : ℕ) + 1)) := Real.log_le_log (by linarith) (by nlinarith)
        _ = Real.log Q + Real.log ((v : ℕ) + 1) := Real.log_mul (by linarith) (by linarith)
        _ ≤ _ := by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (v : ℕ) + 1 by linarith)]
    have h₂ : s.J ^ 2 ≤ s.tiA 2 * s.J ^ 9 := by
      rw [Sc.tiA, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      calc s.J ^ 2 * s.lam ^ 2 ≤ s.J ^ 2 * s.J := by gcongr; linarith
        _ = s.J ^ 3 := by ring
        _ ≤ _ := pow_le_pow_right₀ hJA (by norm_num)
    have h₃ : 0 ≤ s.tiA 2 := by unfold Sc.tiA; positivity
    calc _ ≤ (2 * C₁ + 2) * s.J := by linarith
      _ ≤ s.J * s.J := by gcongr
      _ ≤ s.tiA 2 * s.J ^ 9 := by rwa [← sq]
      _ ≤ _ := by gcongr
  refine (EvalGtNcard.mulGt4 one).mono ?_ fun _ h => h
  calc k * s.tiA 2 ≤ s.lam * s.lam⁻¹ ^ 2 := by unfold Sc.tiA; gcongr
    _ = s.tiA 1 := by unfold Sc.tiA; field_simp

include hA
/-- 构造满足距离条件的 C'。 -/
theorem dLeLam : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (y₁ y₂ : A.M.F) (D₁ D₂ : ℝ), IsRat d y₁ (s.t + 1) D₁ →
    IsRat d y₂ (s.t + 1) D₂ → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 → ∃ (z : A.M.F) (R : ℕ), A.IsFinGenerated z ∧ BinFm.IntStep z R ∧
      (R : ℝ) ≤ s.lam ^ 2 ∧ |z.mom1| ≤ 2 ∧ d.D z ≤ lo s.srMem s.lam * (D₁ + D₂ + s.lam ^ C') ∧
      EvalGtNcard (s.tiA 1) fun p : sm12 C₀ s.J => ∀ a b, dist (A.reduceFil p.1 z) (toNNRealSubm2 s.srMem s.lam • (APF.RMA.box a b)) ≤
        lo s.srMem s.lam * (dist (A.reduceFil p.1 y₁) a + dist (A.reduceFil p.1 y₂) b) + 3 := by
  obtain ⟨C', prodMulDistribHprod⟩ := isRatBd hA h₀ 1
  refine ⟨C', ?_⟩
  filter_upwards [prodMulDistribHprod, arSubIff2, evalE9 8 1, lamBd2] with s prodMulDistribHprod hw h8Aux ⟨ht, htlAux, _⟩ y₁ y₂ D₁ D₂ h₁ h₂ hPowBd73 hPowBd75
  rw [pow_one] at prodMulDistribHprod h8Aux
  have hlo : 0 ≤ lo s.srMem s.lam := by linarith [hw.mulBd2]
  have e : (toNNRealSubm2 s.srMem s.lam : ℝ) = lo s.srMem s.lam := Real.coe_toNNReal _ hlo
  obtain ⟨w, hw₀, -, hred⟩ := prodMulDistribHprod y₁ y₂ _ _ _ _ h₁ h₂ (by linarith) (by linarith) hPowBd73 hPowBd75
  obtain ⟨z, fin, cellA, hD, opTgt, mean⟩ := (hw₀.smul hA (toNNRealSubm2 s.srMem s.lam)).inlBd hA one_pos
    (Nat.le_ceil (toNNRealSubm2 s.srMem s.lam * (s.t + 1 + (s.t + 1) + 1) + 2 * 1))
  refine ⟨z, _, fin, suppMonomialIff.1 cellA, ?_, by simpa using mean, e ▸ hD, hred.mono le_rfl fun p hp a b => ?_⟩
  · refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    rw [e]
    have := mul_le_mul_of_nonneg_right hw.lo_le (show 0 ≤ s.t + 1 + (s.t + 1) + 1 by linarith)
    nlinarith
  · have hti : lo s.srMem s.lam * s.tiA 1 ≤ 1 := by
      rw [Sc.tiA, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    have h₃ := (distBd3 p.1 _ _).trans opTgt
    rw [AGG.resE] at h₃
    have h₄ := (dist_triangle _ _ _).trans (add_le_add hp (distBd _ _ a b))
    have h₅ := dist_triangle (A.reduceFil p.1 z) (toNNRealSubm2 s.srMem s.lam • A.reduceFil p.1 w) (toNNRealSubm2 s.srMem s.lam • (APF.RMA.box a b))
    rw [RMA.distE, e] at h₅
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo]

/-- 利用单调性证明对数的比较关系。 -/
theorem sumLeDist (C₁ : ℝ) : ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) hf hz, 1 ≤ Q →
    (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ C₁ * s.J → ∑ v, d.D (z v) ≤ s.J ^ 4 →
    EvalGtNcard (2 * s.tiA 1) fun p => ∀ x, dist (A.reduceFil p.1 ((dExtIff z R hf hz).rHBd (atTopElim (Q, 1))))
      ((𝒮 p).evalEqZero2 (hZImpl p.1 (exMvIdeal k) x Q)) ≤ ∑ v, dist (A.reduceFil p.1 (z v)) ((𝒮 p).evalEqZero2 (x v)) + 1 := by
  filter_upwards [sumLeD hA h₀ 5, logLeSubm2 h₀ C₁, antitoneBd, lamBd2]
    with s hSLeUniv hdvd ⟨_, _, _, anti⟩ ⟨ht, htlAux, hLamEqDivEqMulInv⟩ 𝒮 k z R Q hf hz hQ hk hR diffExp hD
  have hl : 2 ≤ s.lam := ht.trans htlAux
  have dEqAdd : ((dExtIff z R hf hz).sumR : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (dExtIff z R hf hz).sumR = k * R := by simp [BinFm.Data.sumR, dExtIff, dAux]
    rw [this, Nat.cast_mul]
    gcongr
  have hSLeUniv := hSLeUniv (dExtIff z R hf hz) (dEqAdd.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (hSLeUniv.depGt (hdvd k Q hQ hk diffExp)).mono (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (hLamEqDivEqMulInv.trans (this.trans p.2.1))
    let D := dAux (M := (A.res p.1).M) (injGtOnePt _ p.1 hkp) (fun v => A.reduceFil p.1 (z v)) R
      fun v => AGG.suppRes _ (hz v)
    have off : D.saMvP ((Q : ℤ), (1 : ℤ)) := dAux3 D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have h₂ := distBd21 (𝒮 p) hkp D (fun _ => rfl) off x
    have h₃ : s.tiA 5 ≤ 1 := by simpa [Sc.tiA] using anti (Nat.zero_le 5)
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((dExtIff z R hf hz).H : ℝ) * (dExtIff z R hf hz).sumR ≤ s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring

end APF.ResGeo.TranscendentalEval
end
end

/- P.M25581 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA

variable {A : AGG} (d : ArakDeg A) (n C₀ : ℕ)

def SubIffFamCond_3 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (V : MSS → ℤ), MatPosBits s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.logLeRk2 n C₀ (ex n j)) →
  ∃ y, IsRat d y (s.t + 1) (s.lam ^ c) ∧ RedFun 𝒮 (s.erA a) (s.erA a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
abbrev boxInitCond (s : Sc) (n C₀ j : ℕ) := Box (s.logLeRk2 n C₀ (ex n j + 1)) (s.logLeRk2 n C₀ (ex n j))
structure InitH {s : Sc} (𝒮 : FamA A n C₀ s) {j : ℕ} (B : boxInitCond s n C₀ j) (G : A.M.F) (ε D : ℝ) : Prop where
  rat : IsRat d G (s.t + 1) D
  lift : RedFun 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (lieLeNorm B.Y)
  off : ∃ I, RenamingDisjoint I G ∧ coordIdx (s.logLeRk2 n C₀ (ex n j + 1)) B.natural3 ∉ I
structure MvPIsLeft {s : Sc} (𝒮 : FamA A n C₀ s) {j : ℕ} (B : boxInitCond s n C₀ j) (y : A.M.F) (R D ε : ℝ) : Prop where
  rat : IsRat d y R D
  hDistBound_3 : dist y (stabProj B.X y) ≤ s.tiA 2
  shadow : EvalGtNcard ε fun p => ∃ yo, sm7 (𝒮 p).T j (ε * s.lam) yo ∧ StepH (yo B.X) R ∧
    dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo B.X)) ≤ ε * s.lam
def MatAlg {s : Sc} {j : ℕ} (B : boxInitCond s n C₀ j) (y G : A.M.F) (ς e : ℝ) : Prop :=
  EvalGtNcard ς fun p : sm12 C₀ s.J => dist (B.g p.1 • (APF.RMA.box (A.reduceFil p.1 y) (hiN s.srMem s.lam • A.reduceFil p.1 G)))
    (APF.RMA.box (A.reduceFil p.1 y) (hiN s.srMem s.lam • A.reduceFil p.1 G)) ≤ e
variable (n C₀)
def KeepKeep (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff2, ∀ 𝒮 : FamA A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ EvalGtNcard (s.erA a) fun p => ∃ yo, sm7 (𝒮 p).T j (s.erA a * s.lam) yo ∧
    PderivGt (𝒮 p).T s j (s.erA a * s.lam) (s.logLeRk2 n C₀ (ex n j)) yo ∧
    dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yo (coordVar (s.logLeRk2 n C₀ (ex n j + 1)) l))) ≤ s.erA a * s.lam
def SubIffFamCond_2 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff2, ∀ 𝒮 : FamA A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ EvalGtNcard (s.erA a) fun p => ∃ yh, SubmodSubmodCondCond (𝒮 p).T j (s.erA a * s.lam) yh ∧
    ∀ E, FilterPrimesPrimes s E (lieLeNorm (coordVar (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.reduceFil p.1 y) ((𝒮 p).evalEqZero2 (yh E)) ≤ s.erA a * s.lam
def SubIffFam (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff2, ∀ 𝒮 : FamA A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    RedFun 𝒮 (s.erA a) (s.erA a * s.lam) y (fun p => (𝒮 p).T.q j) (lieLeNorm (coordVar (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
def IsRatVal {s : Sc} (𝒮 : FamA A n C₀ s) (x : ∀ p : sm12 C₀ s.J, (MSS → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, MesUnif s.J z L → ∃ y, IsRat d y (s.t + 1) D ∧ RedFun 𝒮 ε ε y x L
def Sc.val5 (s : Sc) : ℝ := (1 + 3 / √s.t) * lo s.srMem s.lam * winMass s.srMem
variable (n C₀)
def SubIffFam4 (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (z : ℝ), 10 * s.logSubIff n C₀ ≤ z →
  z ≤ C₁ * s.J → IsRatVal d 𝒮 (fun p => (𝒮 p).T.G j) z (s.erA a) (s.val5 * j * z + s.lam ^ c)

end APF.ResGeo
end
end

/- P.M13863 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.TranscendentalEval
open RMA

variable {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}

theorem resLam_2 {P : Nat.Primes} {lam η : ℝ} (S : DenseD (p := P) (A.res P) n lam η) (y : A.M.F)
    (x : S.W.M.F) : |radius y - radius x| ≤ dist (A.reduceFil P y) (S.evalEqZero2 x) := by
  rw [← (resE2 P y).2, ← (S.coneIdMatIdEq x).2]
  exact subLeDist9 _ _

theorem mulLeLam_3 (hn : 0 < n) (κ : ℕ) : ∀ᶠ s : Sc in subIff2, √(winMass s.srMem) / (16 * √n * √s.t) ≤ 1 / 16 ∧
    12 * s.t ^ κ ≤ lo s.srMem s.lam * (√(winMass s.srMem) / (16 * √n * √s.t)) ∧ s.srMem ≤ 1 / √s.t := by
  filter_upwards [arSubIff2, arithmeticSubIff_5, evalE9 (768 * √n) (κ + 2), lamBd2] with s hw ⟨w₁, w₂⟩ hl ⟨ht, htlAux, _⟩
  have hn' : 1 ≤ √n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have ht' : 1 ≤ √s.t := Real.one_le_sqrt.2 (by linarith)
  have ht₀ : 0 < s.t := by linarith
  have hst : √s.t ≤ s.t := Real.sqrt_le_iff.2 ⟨ht₀.le, by nlinarith⟩
  have hinv : s.t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    nlinarith
  · calc 12 * s.t ^ κ = 768 * √n * s.t ^ (κ + 2) / 2 * (s.t⁻¹ / 2 / (16 * √n * s.t)) := by field_simp; ring
      _ ≤ s.lam / 2 * (√(winMass s.srMem) / (16 * √n * √s.t)) := by
          have : 0 ≤ s.lam := by linarith
          gcongr
      _ ≤ _ := by gcongr; exact hw.mulBd2
  · calc s.srMem = s.t⁻¹ * s.t⁻¹ := sq _
      _ ≤ 1 * s.t⁻¹ := by gcongr
      _ ≤ 1 / √s.t := by rw [one_mul, one_div]; gcongr

structure IndepH (d : ArakDeg A) {s : Sc} (𝒮 : FamA A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ) where
  X : MSS → ℤ
  Y : MSS → ℤ
  locA12 : Loc X
  locA4 : Loc Y
  y₁ : A.M.F
  y₂ : A.M.F
  isRat4 : IsRat d y₁ (s.t + 1) D₁
  isRat5 : IsRat d y₂ (s.t + 1) D₂
  leRfl_3 : RedFun 𝒮 ε₁ ε₁ y₁ (fun p => (𝒮 p).T.ValMvPH j α) X
  lift₂ : RedFun 𝒮 ε₂ ε₂ y₂ (fun p => (𝒮 p).T.G j) Y
  g : Fin k → MixRen
  E₁ : ∀ p : sm12 C₀ s.J, MSS → ZMod ((p.1 : ℕ) ^ n)
  E₂ : ∀ p : sm12 C₀ s.J, MSS → ZMod ((p.1 : ℕ) ^ n)
  valE2 : ∀ p, LocU (pairV (E₁ p) (E₂ p))
  hat : ∀ p v, FilterPrimesPrimes s (isHomMap (E₁ p) (E₂ p) (exMvIdeal k v)) (moveVar (g v) X) ∧ FilterPrimesPrimes s (E₂ p) (moveVar (g v) Y)

abbrev IndepH.x {s : Sc} {𝒮 : FamA A n C₀ s} {j k α ε₁ ε₂ D₁ D₂} (U : IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂) (p : sm12 C₀ s.J)
    (v : Fin k) : (𝒮 p).W.M.F := lab (𝒮 p).T j α (isHomMap (U.E₁ p) (U.E₂ p) (exMvIdeal k v)) (U.E₂ p)

variable (hA : NumMap d C) (h₀ : 10 ≤ C₀)
include hA h₀

/-- 构造满足距离条件的 C'。 -/
theorem logPos3 : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j k : ℕ) (α ε₁ ε₂ D₁ D₂ : ℝ)
    (U : IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 3 → D₂ ≤ s.J ^ 3 →
    ∃ (z : Fin k → A.M.F) (R : ℕ), (∀ v, A.IsFinGenerated (z v)) ∧ (∀ v, BinFm.IntStep (z v) R) ∧ (R : ℝ) ≤ s.lam ^ 2 ∧
      (∀ v, |(z v).mom1| ≤ 2) ∧ ∑ v, d.D (z v) ≤ k * (lo s.srMem s.lam * (D₁ + D₂ + s.lam ^ C')) ∧
      EvalGtNcard (ε₁ + ε₂ + s.tiA 1) fun p => ∀ v,
        dist (A.reduceFil p.1 (z v)) ((𝒮 p).evalEqZero2 (U.x p v)) ≤ lo s.srMem s.lam * (ε₁ + ε₂) + 3 := by
  obtain ⟨C', hlab⟩ := dLeLam hA h₀
  refine ⟨C', ?_⟩
  filter_upwards [hlab, arSubIff2, cLeLam 0] with s hlab hw hl 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα hPowBd73 hPowBd75
  obtain ⟨z, R, fin, int, hR, mean, hD, opTgt⟩ := hlab _ _ _ _ U.isRat4 U.isRat5 hPowBd73 hPowBd75
  refine ⟨fun v => U.g v • z, R, fun v => fin.valStrictBd _, fun v => suppMonomialIff.1
    ((stepH3 (U.g v)).2 (suppMonomialIff.2 int)), hR, fun v => by rwa [(actIndEq _ _).2], ?_, ?_⟩
  · exact sumLeMul5 fun v => (d.actAbsEq (U.g v) fin).trans_le hD
  · refine ((U.leRfl_3.depGt U.lift₂).depGt opTgt).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [res7]
    refine distBd48 (𝒮 p) hj hα U.locA12 U.locA4 (fun E E' hE hEImpl => ?_) _ (U.hat p v).1 (U.hat p v).2
    rw [lab, DenseD.isoEqEq, DenseD.coneMatEq]
    refine (h₃ _ _).trans ?_
    have : 0 ≤ lo s.srMem s.lam := by linarith [hw.mulBd2]
    gcongr
    exacts [h₁ E hE, h₂ E' hEImpl]

/-- 构造满足对数条件的 C'。 -/
theorem admEqRange (C₁ : ℝ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 1 ≤ k → k ≤ s.lam → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → α ∈ Set.Icc (0 : ℝ) 1 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ (h : A.M.F) (a : Fin k → ℝ), IsRat d h (s.lam ^ 4)
        (k * lo s.srMem s.lam * (D₁ + D₂ + s.lam ^ C') + Real.log Q * (radius h * (∑ v, a v - radius h))) ∧
      EvalGtNcard (ε₁ + ε₂ + 3 * s.tiA 1) fun p => (∀ v, k * |a v - radius (U.x p v)| ≤ k * (lo s.srMem s.lam * (ε₁ + ε₂) + 6)) ∧
        dist (A.reduceFil p.1 h) ((𝒮 p).evalEqZero2 (hZImpl p.1 (exMvIdeal k) (U.x p) Q)) ≤ k * (lo s.srMem s.lam * (ε₁ + ε₂) + 6) := by
  obtain ⟨c₁, hlab⟩ := logPos3 (n := n) hA h₀
  obtain ⟨c₂, hRkE⟩ := logBd40 hA 2
  refine ⟨c₁ + c₂ + 1, ?_⟩
  filter_upwards [hlab, hRkE, sumLeDist (n := n) hA h₀ C₁, arSubIff2, lamBd 1 c₁, lamBd 2 2, lamBd2, cLeLam 4]
    with s hlab hRkE hred hw hc₁ hEqAux_41 ⟨_, _, hLamEqDivEqMulInv⟩ hl 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk existsDenCast hQ diffExp hα hPowBd73 hPowBd75
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hJA : 1 ≤ s.J := by linarith
  have hl₁ : 1 ≤ s.lam := by linarith
  have hlo : 1 ≤ lo s.srMem s.lam := by linarith [hw.mulBd2]
  have hJ₁ : s.J ≤ s.J ^ 2 := le_self_pow₀ hJA two_ne_zero
  have hPowEqHalfLeSelf : s.J ^ 2 / 2 ≤ s.J ^ 3 := (half_le_self (sq_nonneg _)).trans (pow_le_pow_right₀ hJA (by norm_num))
  obtain ⟨z, R, hf, hz, hR, mean, hD, opTgt⟩ := hlab 𝒮 j k α ε₁ ε₂ D₁ D₂ U hj hα (hPowBd73.trans hPowEqHalfLeSelf) (hPowBd75.trans hPowEqHalfLeSelf)
  obtain ⟨spanUniv_33, logHeightLeNum⟩ := isRatOff hA hf hz hQ mean
  have hRkE := hRkE (dExtIff z R hf hz) R Q hQ (fun _ => rfl) (fun _ => rfl) rfl
    (existsDenCast.trans (le_self_pow₀ hl₁ two_ne_zero)) hR
  have hred := hred 𝒮 z R Q hf hz hQ existsDenCast hR diffExp (hD.trans <|
    calc k * (lo s.srMem s.lam * (D₁ + D₂ + s.lam ^ c₁)) ≤ k * (lo s.srMem s.lam * (2 * s.J ^ 2)) := by
          gcongr; linarith
      _ ≤ s.lam * (s.lam * (2 * s.J ^ 2)) := by gcongr; exact hw.lo_le
      _ = 2 * s.lam ^ 2 * s.J ^ 2 := by ring
      _ ≤ s.J ^ 2 * s.J ^ 2 := by gcongr; linarith
      _ = s.J ^ 4 := by ring)
  refine ⟨_, fun v => radius (z v).negShift, logHeightLeNum.mono ?_ (hRkE.trans ?_),
    (opTgt.depGt hred).mono (by linarith) fun p ⟨h₁, h₂⟩ => ⟨fun v => ?_, ?_⟩⟩
  · calc (k : ℝ) * R + 2 * k ≤ s.lam * s.lam ^ 2 + 2 * s.lam ^ 3 := by
          gcongr; exact existsDenCast.trans (le_self_pow₀ hl₁ three_ne_zero)
      _ = 3 * s.lam ^ 3 := by ring
      _ ≤ s.lam * s.lam ^ 3 := by gcongr; linarith
      _ = s.lam ^ 4 := by ring
  · have one : 1 ≤ k * lo s.srMem s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
    have h₂ : s.lam ^ c₂ ≤ k * lo s.srMem s.lam * s.lam ^ c₂ := le_mul_of_one_le_left (by positivity) one
    have h₃ := mul_le_mul_of_nonneg_left (powBd35 (show 2 ≤ s.lam by linarith) c₁ c₂) (zero_le_one.trans one)
    change ∑ v, d.D (z v) + Real.log Q * (_ * (∑ v, radius (z v).negShift - _)) + _ ≤ _
    linarith
  · have := (resLam_2 (𝒮 p) _ _).trans ((distBd79 p.1 _ _).trans (add_le_add (mean v) (h₁ v)))
    gcongr
    linarith
  · linarith [(distBd79 p.1 _ _).trans (add_le_add spanUniv_33 (h₂ (U.x p))), sumLeMul5 h₁]

/-- 构造满足对数条件的 C'。 -/
theorem polynomialEqIdeal (C₁ : ℝ) (κ : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (𝒮 : FamA A n C₀ s) (j k Q : ℕ)
    (α ε₁ ε₂ D₁ D₂ : ℝ) (U : IndepH d 𝒮 j k α ε₁ ε₂ D₁ D₂), j < n → 5 ≤ k → k ≤ 2 * s.t ^ κ → 1 ≤ Q →
    Real.log Q ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 → k * (ε₁ + ε₂) ≤ √(winMass s.srMem) / (16 * √n * √s.t) →
    D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + s.val5 * Real.log Q + s.lam ^ C') ∧
      EvalGtNcard (ε₁ + ε₂ + 3 * s.tiA 1) fun p => dist (A.reduceFil p.1 w) ((𝒮 p).evalEqZero2
        (APF.RMA.box ((𝒮 p).T.ValMvPH j (α - 1 / k) (isHomMap (U.E₁ p) (U.E₂ p) Q)) ((𝒮 p).T.ValMvPH j (1 / k) (U.E₂ p)))) ≤
        ε₁ + ε₂ + 12 * s.tiA 1 + 2 * s.srMem * √(winMass s.srMem) / k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, .of_forall fun _ _ _ _ _ _ _ _ _ _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
  obtain ⟨C', hInjBound⟩ := admEqRange (n := n) hA h₀ C₁
  refine ⟨C', ?_⟩
  filter_upwards [hInjBound, mulLeLam_3 hn κ, arSubIff2, evalE9 2 κ, lamBd2, cLeLam 4, valPos13 h₀]
    with s hInjBound ⟨b₁, b₂, b₃⟩ hw hκ ⟨ht, _, hLamEqDivEqMulInv⟩ hl hnPAux 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj hk zeroLeCardDistinct hQ diffExp hα hα' hε hPowBd73 hPowBd75
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hlo : 1 ≤ lo s.srMem s.lam := by linarith [hw.mulBd2]
  have one : 1 ≤ k * lo s.srMem s.lam := one_le_mul_of_one_le_of_one_le hk' hlo
  have hkp : ∀ p : sm12 C₀ s.J, k ≤ p.1 := fun p => by
    have : s.J ≤ s.J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
    exact_mod_cast (zeroLeCardDistinct.trans hκ).trans (hLamEqDivEqMulInv.trans (this.trans p.2.1))
  obtain ⟨h, a, logHeightLeNum, good⟩ := hInjBound 𝒮 j k Q α ε₁ ε₂ D₁ D₂ U hj (by omega) (zeroLeCardDistinct.trans hκ) hQ diffExp
    ⟨by linarith, hα'⟩ hPowBd73 hPowBd75
  have hti : s.tiA 1 = s.lam⁻¹ := pow_one _
  have coe : ((((k : ℝ≥0) * toNNRealSubm2 s.srMem s.lam)⁻¹ : ℝ≥0) : ℝ) = (k * lo s.srMem s.lam)⁻¹ := by
    rw [NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast, toNNRealSubm2, Real.coe_toNNReal _ (by linarith)]
  refine ⟨_, (logHeightLeNum.smul hA ((k : ℝ≥0) * toNNRealSubm2 s.srMem s.lam)⁻¹).mono ?_ ?_, good.mono le_rfl fun p hp => ?_⟩
  · rw [coe, inv_mul_le_iff₀ (by linarith)]
    exact le_mul_of_one_le_left (by positivity) one
  ·
    have small : ε₁ + ε₂ + 3 * s.tiA 1 < 1 := by
      have h₁ : s.lam⁻¹ ≤ 4⁻¹ := by gcongr
      have h₂ := le_mul_of_one_le_left (add_nonneg (powNonneg U.leRfl_3 hnPAux) (powNonneg U.lift₂ hnPAux)) hk'
      linarith
    obtain ⟨p, ha, hb⟩ := good.jLeRk small hnPAux
    have hβ : k * (lo s.srMem s.lam * (ε₁ + ε₂) + 6) ≤ lo s.srMem s.lam * √(winMass s.srMem) / (8 * √n * √s.t) :=
      calc _ = lo s.srMem s.lam * (k * (ε₁ + ε₂)) + 6 * k := by ring
        _ ≤ lo s.srMem s.lam * (√(winMass s.srMem) / (16 * √n * √s.t)) +
            lo s.srMem s.lam * (√(winMass s.srMem) / (16 * √n * √s.t)) :=
            (add_le_add) (mul_le_mul_of_nonneg_left hε (by linarith)) (by linarith)
        _ = _ := by ring
    have count := sumLeLam hw (by linarith) hj hk (hkp p) hα hα' (U.valE2 p) Q (𝒮 p).T (by linarith) b₃ hβ ha
      ((resLam_2 (𝒮 p) _ _).trans hb)
    rw [coe, inv_mul_le_iff₀ (by linarith), Sc.val5]
    linarith [mul_le_mul_of_nonneg_left count (Real.log_natCast_nonneg Q)]
  · rw [AGG.resE]
    refine distLeAdd_9 (𝒮 p) hw (by linarith) hj hk (hkp p) hα hα' (U.valE2 p) Q (hp.2.trans ?_)
    have : 6 ≤ lo s.srMem s.lam * (12 * s.tiA 1) := by
      calc (6 : ℝ) = s.lam / 2 * (12 * s.lam⁻¹) := by field_simp; norm_num
        _ ≤ _ := by rw [hti]; gcongr; exact hw.mulBd2
    rw [mul_assoc, mul_add _ (ε₁ + ε₂)]
    gcongr

end APF.ResGeo.TranscendentalEval
end
end
