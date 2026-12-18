import Conjectures.Goldbach.AlreadFieldsDiscriminant.RingOfIntegersGenerators11
import Conjectures.Goldbach.AlreadFieldsDiscriminant.UltralimitSequences
import Conjectures.Goldbach.AlreadFieldsDiscriminant.ScaleRegimes
import Conjectures.Goldbach.AlreadFieldsDiscriminant.RandomIntegerVariables2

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

/- P.M62856 -/
/- 在轨道作用下分拆数据，控制距离和维数。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
variable {K : Type} [Field K] [Infinite K]
section Sums
variable {M : FMS.{0} K} {hM : M.mass = 1} {L : LatticeEvaluation M hM} {u : ℕ → L2F L.S} {R D : ℝ}
/-- 由L2F.constEqTop2推出StepH。 -/
theorem negNonposTransLt {S : Type*} [CRL S] : StepH (0 : L2F S) 0 :=
  ⟨L2F.constEqTop2 neg_zero.le, fun _ ha => L2F.constEqBot3 ha⟩
/-- 化简后证明L.evalEq_14为零。 -/
theorem evalEqEqZero (L : LatticeEvaluation M hM) (s : K) : L.evalEq_14 s 0 = 0 := by simpa using L.evalEqEq_8 s 0 0
/-- 化简后证明L.stepSub_2为零。 -/
theorem valueEqZero_279 (L : LatticeEvaluation M hM) : L.stepSub_2 0 = 0 := by simpa using L.mulEq_109 0 0
/-- 用归纳法证明StepH等条件同时成立。 -/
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
/-- 用归纳法证明距离的上界。 -/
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
    refine (dist_triangle _ ((APF.RMA.box (L.evalEq_14 (ν i) (succBoxMem u k)) (L.evalEq_14 (ν i) (u k)))) _).trans (add_le_add le_rfl ?_)
    simpa [succBoxMem] using distBd (L.evalEq_14 (ν i) (succBoxMem u k)) (L.evalEq_14 (ν i) (u k))
      (succBoxMem (fun l => L.evalEq_14 (ν i) (u l)) k) (L.evalEq_14 (ν i) (u k))
/-- 改写后证明L.stepSub_2不等。 -/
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
/-- 改写后证明所需的Ψ存在。 -/
theorem subEqApp (L : LatticeEvaluation W.M W.mass) (g : MixRen) : ∃ Ψ : L2F L.S → L2F L.S,
    (∀ ζ s, L.evalEq_14 s (Ψ ζ) = g • L.evalEq_14 s ζ) ∧ (∀ ζ, L.stepSub_2 (Ψ ζ) ≤ L.stepSub_2 ζ) ∧ (∀ ζ R, StepH ζ R → StepH (Ψ ζ) R) ∧
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → W.M.F) (ζ ζ' : L2F L.S), 0 ≤ ϑ →
      L.StepSubSubalgebraEndCond ν ϑ z ζ → L.StepSubSubalgebraEndCond ν ϑ (fun i => g • z i) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, -, h⟩ := L.appSub_2 (W.act.hom g) (W.act.hom g⁻¹) (W.rank_act g) (W.rank_act g⁻¹) fun A => by
    rw [← W.act.mul, inv_mul_cancel, W.act.one]
  exact ⟨Ψ, h⟩
variable [W.IsDense] {Γ Δ : Type} {E : MSS → Γ} {Z : MSS → Δ}
omit [Infinite K] in
/-- 由fix推出距离的上界。 -/
theorem distLePow_45 {arRoth : ℕ → MSS → Γ} {g : ℕ → MixRen} (h : SmRight Z arRoth g) (hi : Indep (arRoth 0) Z) {x z : W.M.F}
    (hN : IsPolar x) (hx : StabFix (arRoth 0) x) (hz : StabFix Z z) {N : ℕ} (hN₀ : 0 < N) :
    dist (spanList (fun l => g l • ((APF.RMA.box (x) (z)))) N) z ^ 2 ≤ radius ((APF.RMA.box (x) (z))) ^ 2 / N := by
  have fix : StabFix (pairV Z (arRoth 0)) ((APF.RMA.box (x) (z))) :=
    smMatGt (hx.mono fun _ _ e => congrArg Prod.snd e) (hz.mono fun _ _ e => congrArg Prod.fst e)
  have mean := (distLeTendsto h fix).1 N hN₀
  rwa [projMatEq hi (fun _ _ e => e) hN hx hz, vId5 hz] at mean
/-- 由线性关系推出所需的ζ存在。 -/
theorem finEqRk [Fintype Γ] (L : LatticeEvaluation W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ π R A τ κ ε : ℝ} {x ptSm z : ι → W.M.F} {ξ : L2F L.S} (hν : UnivFilterH ν π) (hπ : 0 ≤ π) (hValuePos_4 : 0 ≤ ϑ) (hR : 0 ≤ R)
    (hE : LocU E) (hi : Indep E Z) (hx : ∀ i, IsPolar (x i) ∧ StabFix E (x i) ∧ dist (ptSm i) (x i) ≤ τ) (hz : ∀ i, StabFix Z (z i))
    (hA : ∀ i, radius ((APF.RMA.box (ptSm i) (z i))) ≤ A) (h : L.StepSubSubalgebraEndCond ν ϑ (fun i => (APF.RMA.box (ptSm i) (z i))) ξ) (hξ : StepH ξ R) {N : ℕ}
    (hN : 0 < N) (hInfinitePlaceNonneg : 0 ≤ κ) (hκ : (A + τ) ^ 2 / N ≤ κ ^ 2) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * (L.stepSub_2 ξ).toReal ≤ ε ^ 2) : ∃ ζ, L.stepSub_2 ζ ≠ ∞ ∧
      L.subalgebraEnd_2 ν ϑ z ζ ≤ L.subalgebraEnd_2 ν ϑ (fun i => (APF.RMA.box (ptSm i) (z i))) ξ + A * (τ + κ + ε) + (τ + κ + ε) ^ 2 / 2 := by
  obtain ⟨arRoth, g, rfl, hArAddGt⟩ := addGt11 hE hi
  choose Ψ ev dg range _ using fun l => subEqApp L (g l)
  obtain ⟨fin, hFinFib, fib⟩ := stepSubDistinct_2 (u := fun l => Ψ l ξ) hν hπ hR (fun l => ⟨range l ξ R hξ,
    ne_top_of_le_ne_top h.1 (dg l ξ), ENNReal.toReal_mono h.1 (dg l ξ)⟩) hN hε₀ hε
  have hτ : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2
  have hDistBoundEq : ∀ i, dist ((APF.RMA.box (x i) (z i))) ((APF.RMA.box (ptSm i) (z i))) ≤ τ := fun i =>
    (distBd _ _ _ _).trans (by simpa [dist_comm] using (hx i).2.2)
  refine ⟨_, fin, ?_⟩
  have triA : completionE L ν z (spanList (fun l => Ψ l ξ) N) ≤ completionE L ν (fun i => (APF.RMA.box (ptSm i) (z i))) ξ + (τ + κ + ε) := by
    refine (addBound_106 (add_nonneg hτ hInfinitePlaceNonneg) (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add_right (add_le_add_right fib _) _)
    have long : radius ((APF.RMA.box (x i) (z i))) ≤ A + τ := by linarith [distBound_65 ((APF.RMA.box (x i) (z i))) ((APF.RMA.box (ptSm i) (z i))), hDistBoundEq i, hA i]
    have oneInf : dist (spanList (fun l => g l • ((APF.RMA.box (x i) (z i)))) N) (z i) ≤ κ := by
      refine (abs_le_of_sq_le_sq' ((distLePow_45 hArAddGt hi (hx i).1 (hx i).2.1 (hz i) hN).trans (le_trans ?_ hκ)) hInfinitePlaceNonneg).2
      gcongr
      exact valNN _
    have prodEqCard : dist (spanList (fun l => g l • ((APF.RMA.box (x i) (z i)))) N) (spanList (fun l => L.evalEq_14 (ν i) (Ψ l ξ)) N) ≤
        τ + dist ((APF.RMA.box (ptSm i) (z i))) (L.evalEq_14 (ν i) ξ) := distBound_113 _ _ _ (by positivity) fun l _ => by
      rw [ev, dist_smul]
      linarith [dist_triangle ((APF.RMA.box (x i) (z i))) ((APF.RMA.box (ptSm i) (z i))) (L.evalEq_14 (ν i) ξ), hDistBoundEq i]
    beta_reduce
    linarith [dist_triangle4_left (spanList (fun l => g l • ((APF.RMA.box (x i) (z i)))) N) (spanList (fun l => L.evalEq_14 (ν i) (Ψ l ξ)) N) (z i)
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
/- 在轨道作用下分拆数据，控制距离和维数。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
variable {K : Type} [Field K] [Infinite K] {W : GsGeo K} [W.IsDense] {L : LatticeEvaluation W.M W.mass}
  {ι Γ Δ : Type} [Fintype ι] [Nonempty ι] [Fintype Γ] {ν : ι → K} {E : MSS → Γ} {Z : MSS → Δ}
/-- 由多项式不等式推出乘积的上界。 -/
private theorem dLeMul {ϑ P d B : ℝ} (hP : 0 ≤ P) (hValuePos_4 : 1 ≤ ϑ * P) (hd : 0 ≤ d) (h : ϑ * d ≤ B) :
    d ≤ B * P := by nlinarith [mul_le_mul_of_nonneg_right h hP, mul_le_mul_of_nonneg_right hValuePos_4 hd]
/-- 由多项式不等式推出幂的上界。 -/
private theorem powLeAdd_21 {a b m : ℝ} (hm : 0 ≤ m) (ha : a ^ 2 ≤ 8 * m + 20) (hb : b ^ 2 ≤ 12 * m + 1) :
    (a + b + 3) ^ 2 ≤ 100 * (m + 1) := by nlinarith [sq_nonneg (a - b), sq_nonneg (a - 3), sq_nonneg (b - 3)]
/-- 由多项式不等式推出距离的上界。 -/
theorem distLeAdd_8 {π P τ ϑ R m : ℝ} {N : ℕ} {x ptSm z : ι → W.M.F} {x₀ : W.M.F} {c₀ : K} {χ mvPolyAux_1018 ξ : L2F L.S}
    (hν : UnivFilterH ν π) (hπ : 0 ≤ π) (hP : 1 ≤ P) (hValuePos_4 : 1 ≤ ϑ * P) (hRP : R ≤ P) (hτ : P * τ ≤ 1 / 20) (hN : 0 < N)
    (hκ : P ^ 2 ≤ N * τ ^ 2) (hε : 16 * π * N ^ 2 * P ^ 4 ≤ τ ^ 2) (hE : LocU E) (hi : Indep E Z)
    (hx : ∀ i, IsPolar (x i) ∧ StabFix E (x i) ∧ StepH (ptSm i) R ∧ dist (ptSm i) (x i) ≤ τ) (n₀ : IsPolar x₀) (f₀ : StabFix E x₀)
    (hz : ∀ i, StabFix Z (z i) ∧ StepH (z i) R ∧ radius (z i) ≤ m) (hχ : StepH χ R) (fin : L.stepSub_2 χ ≠ ∞)
    (stepSub_4 : ϑ * (L.stepSub_2 χ).toReal ≤ 1) (opTgt : ∀ i, dist (L.evalEq_14 (ν i) χ) (x i) ≤ 3) (distLeMul2 : dist (L.evalEq_14 c₀ χ) x₀ ≤ 3)
    (h₀ : L.StepSubSubalgebraEndCond ν ϑ z mvPolyAux_1018) (r₀ : StepH mvPolyAux_1018 R) (submoduleMatrixEvalIdentity : ∀ c, StabFix Z (L.evalEq_14 c mvPolyAux_1018))
    (h : L.StepSubSubalgebraEndCond ν ϑ (fun i => (APF.RMA.box (ptSm i) (z i))) ξ) (r : StepH ξ (2 * R)) :
    dist (L.evalEq_14 c₀ ξ) ((APF.RMA.box (x₀) (L.evalEq_14 c₀ mvPolyAux_1018))) ^ 2 ≤ 100 * (m + 1) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hP₀ : 0 ≤ P := by linarith
  have hLeTransEq_21 : 0 ≤ ϑ := by nlinarith
  have isSymmAux_32 : 0 ≤ τ := dist_nonneg.trans (hx i₀).2.2.2
  have hτ₁ : τ ≤ 1 / 20 := by nlinarith
  have hm : 0 ≤ m := (valNN _).trans (hz i₀).2.2
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have aevalEqAeval : ∀ i, radius (z i) ≤ P := fun i => ((hz i).2.1.filterLeB W.mass).1.trans hRP
  have hR : 0 ≤ R := (valNN _).trans ((hz i₀).2.1.filterLeB W.mass).1
  have hPointSubmEq_5 : ∀ i, radius ((APF.RMA.box (ptSm i) (z i))) ≤ 2 * P := fun i => by
    linarith [spanLeCard (ptSm i) (z i), ((hx i).2.2.1.filterLeB W.mass).1, aevalEqAeval i]
  have hENNRealEq_7 := dLeMul hP₀ hValuePos_4 ENNReal.toReal_nonneg stepSub_4
  have d₀ := dLeMul hP₀ hValuePos_4 ENNReal.toReal_nonneg (completionEqLeToReal h₀ hLeTransEq_21 aevalEqAeval).2
  have d := dLeMul hP₀ hValuePos_4 ENNReal.toReal_nonneg (completionEqLeToReal h hLeTransEq_21 hPointSubmEq_5).2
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
    (fun i => ⟨(hx i).1, (hx i).2.1, (hx i).2.2.2⟩) (fun i => (hz i).1) hPointSubmEq_5 h r hN (by positivity)
    (by rw [div_le_iff₀ (by positivity)]; nlinarith) isSymmAux_32 <|
    calc _ ≤ 4 * π * N ^ 2 * (2 * P) * ((2 * P) ^ 2 / 2 * P) := by gcongr
      _ = 16 * π * N ^ 2 * P ^ 4 := by ring
      _ ≤ τ ^ 2 := hε
  have close : dist ((APF.RMA.box (χ) (mvPolyAux_1018))) ξ ^ 2 ≤ 8 * m + 20 := by
    have h₁ := h.2 _ (toRealDistinct hχ r₀ fin h₀.1).1
    have h₂ := h₀.2 ζ hLow_2
    nlinarith [sq_nonneg (dist ζ mvPolyAux_1018)]
  have fib := distLePow_14 hν hR hχ fin r₀ h₀.1 (mBound_10 h₀ hLeTransEq_21 fun i => (hz i).2.2) opTgt distLeMul2
    (fun i => (matE _ _).trans (matEqZero3 hi (hx i).1 (hx i).2.1 (submoduleMatrixEvalIdentity _)))
    ((matE _ _).trans (matEqZero3 hi n₀ f₀ (submoduleMatrixEvalIdentity _))) drop
  refine le_trans (pow_le_pow_left₀ dist_nonneg ?_ 2) (powLeAdd_21 hm close (fib.trans (by linarith)))
  have last : dist ((APF.RMA.box (L.evalEq_14 c₀ χ) (L.evalEq_14 c₀ mvPolyAux_1018))) ((APF.RMA.box (x₀) (L.evalEq_14 c₀ mvPolyAux_1018))) ≤ 3 :=
    (distBd _ _ _ _).trans (by simpa using distLeMul2)
  linarith [dist_triangle4 (L.evalEq_14 c₀ ξ) (L.evalEq_14 c₀ ((APF.RMA.box (χ) (mvPolyAux_1018)))) ((APF.RMA.box (L.evalEq_14 c₀ χ) (L.evalEq_14 c₀ mvPolyAux_1018))) ((APF.RMA.box (x₀) (L.evalEq_14 c₀ mvPolyAux_1018))),
    L.distBound_40 c₀ ξ ((APF.RMA.box (χ) (mvPolyAux_1018))), dist_comm ξ ((APF.RMA.box (χ) (mvPolyAux_1018)))]
end APF.ResGeo.InjNat
end
end

/- P.M07549 -/
/- 在轨道作用下分拆数据，控制距离和维数。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
/-- 由多项式不等式推出winMass的上界。 -/
theorem expBd2 {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) : winMass η ≤ η := by
  have pos : 0 < 1 - η / 4 := by linarith
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ pos]
  nlinarith
/-- 由多项式不等式推出winMass的上界。 -/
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
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_123 {C₀ : ℕ} (h₀ : 10 ≤ C₀) {J : ℝ} (hJA : 1 ≤ J) (p : sm12 C₀ J) : J ^ 2 ≤ (p.1 : ℕ) :=
  (pow_le_pow_right₀ hJA (by omega)).trans p.2.1
open Classical in
/-- 用外延性验证基数的上界。 -/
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
/-- 清分母后证明UnivFilterH。 -/
theorem subIffAlgebraicClosure {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ p : sm12 C₀ s.J,
    UnivFilterH (boxMod2 (AlgebraicClosure (ZMod (p.1 : ℕ))) (m := s.boxSubmZMod C₀)) s.J⁻¹ := by
  filter_upwards [cBd 2] with s hJA p c
  have pos : 0 < s.J := by linarith
  have hp : 2 * s.J ≤ (p.1 : ℕ) := le_trans (by nlinarith) (powBoundAux_123 h₀ (by linarith) p)
  have hm : 2 * s.J ≤ (s.boxSubmZMod C₀ + 1 : ℕ) :=
    calc 2 * s.J ≤ s.J ^ 2 := by nlinarith
      _ ≤ s.J ^ (3 * C₀) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ _ := by exact_mod_cast (Nat.lt_floor_add_one _).le
  have card : ((((s.boxSubmZMod C₀ + 1) / (p.1 : ℕ) + 1 : ℕ)) : ℝ) ≤ s.J⁻¹ * (s.boxSubmZMod C₀ + 1 : ℕ) :=
    calc _ ≤ ((s.boxSubmZMod C₀ + 1 : ℕ) : ℝ) / (p.1 : ℕ) + 1 := by rw [Nat.cast_succ]; gcongr; exact Nat.cast_div_le
      _ ≤ (s.boxSubmZMod C₀ + 1 : ℕ) / (2 * s.J) + (s.boxSubmZMod C₀ + 1 : ℕ) / (2 * s.J) := by
          gcongr
          exact (one_le_div (by positivity)).2 hm
      _ = _ := by field_simp; ring
  rw [Fintype.card_fin]
  exact le_trans (by exact_mod_cast univLeAdd_3 _ _ _ c) card
/-- 由线性关系推出对数的上界。 -/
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
/-- 由线性关系推出对数的上界。 -/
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
/-- 由多项式不等式推出乘积的上界。 -/
theorem addLePow_8 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ k,
    ((s.boxSubmZMod C₀ + 1 : ℕ) * (s.logLeRk2 n C₀ k : ℝ)) / s.logLeRk2 n C₀ (k + 1) ≤ s.J⁻¹ ^ 4 := by
  filter_upwards [mulLePow2 n (C₀ := C₀) (by omega), cBd 1] with s ⟨_, _, hb⟩ hJA k
  have one : 1 ≤ s.J ^ C₀ := one_le_pow₀ hJA
  have base : (1 : ℝ) ≤ s.algMap n C₀ := (one_le_pow₀ hJA).trans (Nat.le_ceil _)
  have hpowA : (1 : ℝ) ≤ (s.algMap n C₀ : ℝ) ^ k := one_le_pow₀ base
  have nodes : ((s.boxSubmZMod C₀ + 1 : ℕ) : ℝ) ≤ 2 * (s.J ^ C₀) ^ 3 := by
    have : (s.boxSubmZMod C₀ : ℝ) ≤ s.J ^ (3 * C₀) := Nat.floor_le (by positivity)
    rw [pow_mul'] at this
    push_cast
    linarith [one_le_pow₀ (n := 3) one]
  have exists_ne_zero_ne_one : 6 * (s.J ^ C₀) ^ 3 * s.J ^ 4 ≤ s.algMap n C₀ :=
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
/-- 清分母后证明s.polyMvP恒等式。 -/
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
/-- 由多项式不等式推出幂的上界。 -/
theorem lamBound_23 (a : ℕ) : ∀ᶠ s : Sc in subIff2, 3 + 20 * √(2 * s.t ^ 2 * s.lam + 1) ≤ s.inverseLogPower a * s.lam := by
  filter_upwards [evalE9 (43 ^ 2) (2 * (a + 1)), lamBd2] with s h ⟨ht, hl, _⟩
  have root : 43 * s.t ^ (a + 1) ≤ √s.lam := Real.le_sqrt_of_sq_le (by rw [mul_pow, ← pow_mul']; exact h)
  have one : 1 ≤ s.t * √s.lam := one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_sqrt.2 (by linarith))
  have sq : (s.t * √s.lam) ^ 2 = s.t ^ 2 * s.lam := by rw [mul_pow, Real.sq_sqrt (by linarith)]
  have main : √(2 * s.t ^ 2 * s.lam + 1) ≤ 2 * (s.t * √s.lam) := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  rw [Sc.inverseLogPower, inv_pow, le_inv_mul_iff₀ (by positivity)]
  calc _ ≤ s.t ^ a * (43 * (s.t * √s.lam)) := by gcongr; linarith
    _ = 43 * s.t ^ (a + 1) * √s.lam := by ring
    _ ≤ √s.lam * √s.lam := by gcongr
    _ = s.lam := Real.mul_self_sqrt (by linarith)
end APF.ResGeo.InjNat
end
end

/- P.M03675 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.LimitDegree
open Function (update update_self update_of_ne update_idem update_comm)
variable {R : UFTopUnif} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {V : ρ → smVarieties} {z : ρ → ℕ → ℝ}
/-- 沿滤子验证R.LocMeasureCond_2。 -/
theorem updateGtAdd (h : R.LocMeasureCond_2 V z) (α : ρ) (f : ℕ → (ρ → ℤ) → ℤ) (hf : ∀ i, DependsOn (f i) {α}ᶜ)
    {s : ℕ → ℝ} (hs : R.MesUnif (fun i ω => f i fun β => V β i ω) s)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), s i + Real.log (R.J i) ≤ z α i) :
    R.LocMeasureCond_2 (update V α fun i ω => V α i ω + f i fun β => V β i ω) z := by
  refine (UFTopUnif.updateGt_3 h α f hf ⟨1, UFTopUnif.FilterRealCond.mono' hs.finEqRk (Eventually.of_forall fun _ => measureReal_nonneg) ?_⟩).1
  filter_upwards [hle, UFTopUnif.tendstoFilter.eventually_gt_atTop 0] with i hi hJA
  have small : Real.exp (s i) ≤ 1 * Real.exp (z α i) / R.J i := by
    rw [one_mul, le_div_iff₀ hJA, ← Real.exp_log hJA, ← Real.exp_add]
    exact Real.exp_le_exp.2 hi
  exact measureReal_mono fun ω hω => small.trans_lt hω
/-- 由updateGtAdd推出R.LocMeasureCond_2。 -/
theorem updateAux_4 (h : R.LocMeasureCond_2 V z) {α γ : ρ} (hNeA : α ≠ γ)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i) : R.LocMeasureCond_2 (update V α (V α + V γ)) z :=
  updateGtAdd h α (fun _ x => x γ) (fun _ _ _ e => e γ hNeA.symm) (h.addGtLog γ) hle
/-- 化简后证明和式恒等式。 -/
theorem updateEq_23 (W : LocalGeometry R) (h : LocalGeometry.GradedFam R V) {α γ : ρ} (hNeA : α ≠ γ)
    (hs : ∃ s, R.MesUnif (V α + V γ) s) {b : ρ × Fin R.n → ℝ≥0}
    (hb : ∀ l, subMemL (fun j => b (α, j)) l ≤ subMemL (fun j => b (γ, j)) l) :
    W.K (update V α (V α + V γ)) b = W.K V b := by
  have := W.updateEq_2 V α γ 1 1 b hNeA h.1 h.2 (UFTopUnif.cGt 1) (UFTopUnif.cGt 1)
    (Eventually.of_forall fun _ => one_ne_zero) (by simpa only [one_smul] using hs) hb
  simpa only [one_smul] using this
/-- 汇集hPDistinct、hQDistinct_2等数据。 -/
structure PairComm (R : UFTopUnif) (u : ℕ → ℕ) (z : ρ → ℕ → ℝ) (α p q γ : ρ) : Prop where
  hPDistinct : α ≠ p
  hQDistinct_2 : α ≠ q
  hNeAux_3 : α ≠ γ
  natDegreeEqEval : p ≠ q
  hQDistinct : q ≠ γ
  pair : ∀ᶠ i in (R.U : Filter ℕ), z p i = z q i + 2 * Real.log (R.J i) ∧ Real.log (u i) + Real.log (R.J i) ≤ z q i
  top : ∀ᶠ i in (R.U : Filter ℕ), z p i + Real.log (u i) + Real.log (R.J i) ≤ z α i
  low : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z q i
variable {u : ℕ → ℕ} {α p q γ : ρ}
/-- 由mono推出对数非负。 -/
theorem logNonneg_10 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ Real.log (R.J i) :=
  (UFTopUnif.tendstoFilter.eventually_ge_atTop 1).mono fun _ hJA => Real.log_nonneg hJA
/-- 沿滤子验证R.FilterLogCond。 -/
theorem filterUpwardsAux_2 {x y w : ℕ → ℝ} (hy : R.FilterLogCond y) (hw : R.FilterLogCond w)
    (h : ∀ᶠ i in (R.U : Filter ℕ), y i ≤ x i ∧ x i ≤ w i) : R.FilterLogCond x := by
  obtain ⟨c, hc, hw⟩ := hw.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [hy.1, h] with i h₁ h₂ using h₁.trans h₂.1
  · filter_upwards [hw, h] with i h₁ h₂ using h₂.2.trans h₁
omit [DecidableEq ρ] in
/-- 由线性关系推出R.FilterLogCond。 -/
theorem PairComm.logGt_3 (s : PairComm R u z α p q γ) (h : R.LocMeasureCond_2 V z) : R.FilterLogCond fun i => z p i + Real.log (u i) := by
  refine filterUpwardsAux_2 (h.2.1 p) (h.2.1 α) ?_
  filter_upwards [s.top, logNonneg_10] with i h₁ h₂
  exact ⟨le_add_of_nonneg_right (Real.log_natCast_nonneg _), by linarith⟩
omit [Fintype ρ] [DecidableEq ρ] in
/-- 由线性关系推出对数的上界。 -/
theorem PairComm.signE (s : PairComm R u z α p q γ) : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
  filter_upwards [s.pair, s.top, s.low, logNonneg_10] with i h₁ h₂ h₃ h₄
  linarith [h₁.1, Real.log_natCast_nonneg (u i)]
omit [DecidableEq ρ] in
/-- 逐点验证R.MesUnif。 -/
theorem PairComm.addGtLog (s : PairComm R u z α p q γ) (hu : (valSr.inf u).SrLam R) (h : R.LocMeasureCond_2 V z) :
    R.MesUnif (coeffEqSupp u • V p + V q) fun i => z p i + Real.log (u i) := by
  let e : Unit ⊕ Unit ⊕ Empty ↪ ρ := ⟨Sum.elim (fun _ => p) (Sum.elim (fun _ => q) Empty.elim), by
    rintro (_ | _ | ⟨⟨⟩⟩) (_ | _ | ⟨⟨⟩⟩) e
    exacts [rfl, absurd e s.natDegreeEqEval, absurd e.symm s.natDegreeEqEval, rfl]⟩
  have mvPLeCard : R.IsCMCond (fun _ : Unit => V p) (fun _ => V q) (Empty.elim : Empty → smVarieties) (z p) (z q) Empty.elim u :=
    { hElimGt := by
        convert h.comp e using 1 <;> funext k <;> rcases k with _ | _ | ⟨⟨⟩⟩ <;> rfl
      idealQuotient := s.pair.mono fun _ h => h.1
      hLogBound_4 := hu.1.and (s.pair.mono fun _ h => h.2)
      depth := hu.2.2 u rfl
      transLt := h.2.1 q
      size := s.logGt_3 h }
  exact mvPLeCard.addGtLog_2 ()
/-- 化简后证明R.LocMeasureCond_2。 -/
theorem PairComm.updateAux_12 (s : PairComm R u z α p q γ) (hu : (valSr.inf u).SrLam R) (h : R.LocMeasureCond_2 V z) :
    R.LocMeasureCond_2 (update V α (V α + (coeffEqSupp u • V p + V q))) z :=
  updateGtAdd h α (fun i x => u i * x p + x q) (fun _ _ _ e => by simp only [e p s.hPDistinct.symm, e q s.hQDistinct_2.symm])
    (s.addGtLog hu h) s.top
variable {a b c : ℕ → ℕ} (W : DistGtValRingFilterDepth R a b c) {w : ρ × Fin R.n → ℝ≥0}
/-- 改写后证明系数恒等式。 -/
theorem infEq_7 (hn : 0 < R.n) (hu : (valSr.inf u).SrLam R) (s : PairComm R u z α p q γ) (h : R.LocMeasureCond_2 V z)
    (hpq : SubMem (fun j => w (p, j)) fun j => w (q, j)) (updateComm : ∀ j, w (α, j) = w (p, j)) :
    W.ν (.inf u) (W.K (update V α (V α + (coeffEqSupp u • V p + V q))) w) = W.ν (.inf u) (W.K V w) := by
  have h' := s.updateAux_12 hu h
  have toFunInvFun := W.updateEq_12 hn hu (hu.2.2 u rfl) h s.natDegreeEqEval s.pair (s.logGt_3 h) w hpq
  have back := W.updateEq_12 hn hu (hu.2.2 u rfl) h' s.natDegreeEqEval s.pair (s.logGt_3 h) w hpq
  have evalEqZero_3 : LocalGeometry.GradedFam R (update V p (coeffEqSupp u • V p + V q)) := by
    have := (LocalGeometry.GradedFam.famAux_2 h).mvPDvdEval s.natDegreeEqEval (β := coeffEqSupp u) (χ := 1) hu.2.1
      (hu.1.mono fun i hi => Int.natCast_ne_zero.2 (two_pos.trans_le hi).ne')
      ⟨_, by simpa only [one_smul] using s.addGtLog hu h⟩
    simpa only [one_smul] using this
  have flat := updateEq_23 W.toLocalGeometry evalEqZero_3 s.hPDistinct (b := w)
    ⟨_, by simpa only [update_self, update_of_ne s.hPDistinct] using h'.addGtLog α⟩ fun l => by simp only [updateComm, le_refl]
  simp only [valSr.natDeg, update_of_ne s.hPDistinct.symm, update_of_ne s.hQDistinct_2.symm] at toFunInvFun back
  rw [update_self, update_of_ne s.hPDistinct, update_comm s.hPDistinct.symm] at flat
  rw [← back, flat, toFunInvFun]
/-- 改写后证明和式恒等式。 -/
theorem infEq_4 (hn : 0 < R.n) (hu : (valSr.inf u).SrLam R) (s : PairComm R u z α p q γ) (h : R.LocMeasureCond_2 V z)
    (hpq : SubMem (fun j => w (p, j)) fun j => w (q, j)) (updateComm : ∀ j, w (α, j) = w (p, j))
    (updateComm_2 : ∀ j, w (q, j) = w (γ, j)) :
    W.ν (.inf u) (W.K (update V α (V α + V γ)) w) = W.ν (.inf u) (W.K V w) := by
  have low : ∀ {V' : ρ → smVarieties}, R.LocMeasureCond_2 V' z → W.K (update V' q (V' q + V' γ)) w = W.K V' w := fun h' =>
    updateEq_23 W.toLocalGeometry (.famAux_2 h') s.hQDistinct
      ⟨_, by simpa only [update_self] using (updateAux_4 h' s.hQDistinct s.low).addGtLog q⟩ fun l => by simp only [updateComm_2, le_refl]
  have h' := updateAux_4 h s.hNeAux_3 s.signE
  rw [← infEq_7 W hn hu s h' hpq updateComm, ← low (s.updateAux_12 hu h'), ← low h,
    ← infEq_7 W hn hu s (updateAux_4 h s.hQDistinct s.low) hpq updateComm]
  congr 2
  simp only [update_self, update_idem, update_of_ne s.hPDistinct.symm, update_of_ne s.hQDistinct_2.symm, update_of_ne s.hNeAux_3.symm,
    update_of_ne s.hQDistinct_2, update_of_ne s.natDegreeEqEval, update_comm s.hQDistinct_2]
  congr 1
  abel
end APF.Ultralimits.LimitDegree
end

/- P.M66659 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.LimitDegree
open Function (update update_of_ne)
variable {R : UFTopUnif} {σ : Type} [Fintype σ] {m : ℕ}
/-- 逐点定义ext。 -/
def ext {n : ℕ} (m : ℕ) (a : σ × Fin n → ℝ≥0) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim (fun β => a (β, p.2)) 0 p.1
/-- 按条件分段定义mvPIffEval2。 -/
def mvPIffEval2 {n : ℕ} (σ : Type) (y : Fin 2 → Fin n → ℝ≥0) (l : Fin m) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim 0 (fun k => if k.1 = l then y k.2 p.2 else 0) p.1
variable (W : LocalGeometry R) {V : σ ⊕ Fin m × Fin 2 → smVarieties}
/-- 用外延性验证W.K恒等式。 -/
theorem inlEq_28 (h : LocalGeometry.GradedFam R V) (a : σ × Fin R.n → ℝ≥0) : W.K V (ext m a) = W.K (V ∘ Sum.inl) a :=
  W.locLamGt V Function.Embedding.inl _ h.1 h.2 (by rintro ⟨β | k, j⟩ hp <;> simp_all [ext])
/-- 分情形证明cPair恒等式。 -/
theorem matrixEqMin_10 (h : LocalGeometry.GradedFam R V) (y : Fin 2 → Fin R.n → ℝ≥0) (l l' : Fin m) :
    cPair (W.K V (mvPIffEval2 σ y l)) (W.K V (mvPIffEval2 σ y l')) = if l = l' then
      ∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.matrixEqMin h, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single l (fun k _ hk => by simp [mvPIffEval2, hk])
    (by simp)]
  by_cases e : l = l' <;> simp [mvPIffEval2, e]
/-- 由定义得W.K恒等式。 -/
theorem updateEq_11 [DecidableEq σ] {α : σ} {Z : smVarieties} (h : LocalGeometry.GradedFam R V) (h' : LocalGeometry.GradedFam R (update V (.inl α) Z))
    (y : Fin 2 → Fin R.n → ℝ≥0) (l : Fin m) : W.K (update V (.inl α) Z) (mvPIffEval2 σ y l) = W.K V (mvPIffEval2 σ y l) :=
  W.embeddingSubtypeEq h' h _ (by
    rintro (β | k) ⟨j, hj⟩
    exacts [absurd rfl hj, update_of_ne Sum.inr_ne_inl _ _])
/-- 取对数定义logAux_79。 -/
noncomputable def logAux_79 (R : UFTopUnif) (w' : ℕ → ℝ) : Fin 2 → ℕ → ℝ :=
  ![fun i => w' i + 3 * Real.log (R.J i), fun i => w' i + Real.log (R.J i)]
/-- 由线性关系推出R.FilterLogCond。 -/
theorem logAux_73 {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hw : R.FilterLogCond w) (hw' : R.FilterLogCond w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) (b : Fin 2) :
    R.FilterLogCond (logAux_79 R w' b) := by
  refine filterUpwardsAux_2 hw' hw ?_
  filter_upwards [h2, logNonneg_10] with i h₁ h₂
  have h₃ := Real.log_natCast_nonneg (u i)
  fin_cases b <;> simp only [logAux_79, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    constructor <;> linarith
omit [Fintype σ] in
/-- 由线性关系推出PairComm。 -/
theorem elimGtLog {u : ℕ → ℕ} {z : σ → ℕ → ℝ} {α γ : σ} (hNeA : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ z α i) (l : Fin m) :
    PairComm R u (Sum.elim z fun k : Fin m × Fin 2 => logAux_79 R (z γ) k.2) (.inl α) (.inr (l, 0)) (.inr (l, 1))
      (.inl γ) where
  hPDistinct := Sum.inl_ne_inr
  hQDistinct_2 := Sum.inl_ne_inr
  hNeAux_3 := Sum.inl_injective.ne hNeA
  natDegreeEqEval := by simp
  hQDistinct := Sum.inr_ne_inl
  pair := by
    filter_upwards [h1, logNonneg_10] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) = z γ i + Real.log (R.J i) + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i + Real.log (R.J i)
    constructor <;> linarith
  top := by
    filter_upwards [h2, logNonneg_10] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) + Real.log (u i) + Real.log (R.J i) ≤ z α i
    linarith
  low := Eventually.of_forall fun _ => le_rfl
end APF.Ultralimits.LimitDegree
end

/- P.M75410 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace DistGtValRingFilterDepth
variable {R : UFTopUnif} {a b c : ℕ → ℕ} (W : DistGtValRingFilterDepth R a b c)
/-- 用外延性验证MatIsSymmCases。 -/
theorem infUniv (hn : 0 < R.n) {u : ℕ → ℕ} (h : (valSr.inf u).SrLam R) {w w' : ℕ → ℝ}
    (hw : R.FilterLogCond w) (hw' : R.FilterLogCond w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toLocalGeometry.MatIsSymmCases (.inf u) Set.univ w w' := by
  intro σ _ _ Z z α γ x hNeA hZImpl hα hγ _ hx
  subst hα hγ
  let y : Fin 2 → Fin R.n → ℝ≥0 := ![fun j => x (α, j), fun j => x (γ, j)]
  rw [valSr.finInf, one_smul]
  refine dist_le_zero.1 (W.toLocalGeometry.distLeE_2 h _ _ 0
    √(∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨C, -, -, hC⟩ := UFTopUnif.elimGt_3 hZImpl.1 fun k : Fin m × Fin 2 => LimitDegree.logAux_73 hw hw' h2 k.2
  have hElimGt : R.LocMeasureCond_2 (Sum.elim Z C) _ := hC (fun β _ v => v β) z hZImpl
  have hUpdateEq_2 := LimitDegree.updateAux_4 hElimGt (Sum.inl_injective.ne hNeA) (by
    filter_upwards [h2, LimitDegree.logNonneg_10] with i h₁ h₂
    change z γ i + Real.log (R.J i) ≤ z α i
    linarith [Real.log_natCast_nonneg (u i)])
  have evalEqZero_3 := LocalGeometry.GradedFam.famAux_2 hElimGt
  have instFam := LocalGeometry.GradedFam.famAux_2 hUpdateEq_2
  have clean := @W.univAux_4 R a b c hn _ h (h.2.2 u rfl)
  refine ⟨_, inferInstance, _, _, LimitDegree.ext m x, LimitDegree.ext m x, LimitDegree.mvPIffEval2 σ y, LimitDegree.mvPIffEval2 σ y, instFam, evalEqZero_3,
    clean _ _ hUpdateEq_2 fun _ => trivial, clean _ _ hElimGt fun _ => trivial, ?_, LimitDegree.inlEq_28 _ evalEqZero_3 x,
    LimitDegree.updateEq_11 _ evalEqZero_3 instFam y, fun l => ?_, fun l l' e => ?_, fun l => dist_le_zero.2 ?_⟩
  · rw [LimitDegree.inlEq_28 _ instFam, Function.update_comp_eq_of_injective _ Sum.inl_injective]
    rfl
  · refine Real.le_sqrt_of_sq_le (le_of_eq ?_)
    rw [MetricCone.powEqRk, LimitDegree.matrixEqMin_10 _ instFam, ite_eq_left rfl]
  · exact (LimitDegree.matrixEqMin_10 _ instFam y l l').trans (ite_eq_right e)
  · refine LimitDegree.infEq_4 W hn h (LimitDegree.elimGtLog hNeA h1 h2 l) hElimGt ?_ (fun j => ?_) fun j => ?_
    · simpa [LimitDegree.ext, LimitDegree.mvPIffEval2, y] using hx
    · simp [LimitDegree.ext, LimitDegree.mvPIffEval2, y]
    · simp [LimitDegree.ext, LimitDegree.mvPIffEval2, y]
/-- 由fin推出MatIsSymmCases。 -/
theorem univAux_8 (hn : 0 < R.n) {𝔭 : valSr} (h : 𝔭.SrLam R) (hd : 0 < 𝔭.depth R) {w w' : ℕ → ℝ} (hw : R.FilterLogCond w)
    (hw' : R.FilterLogCond w') (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (𝔭.u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (𝔭.u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.toLocalGeometry.MatIsSymmCases 𝔭 Set.univ w w' := by
  cases 𝔭 with
  | fin u => exact W.finUniv hn h hd hw hw' h1 h2
  | inf u => exact W.infUniv hn h hw hw' h1 h2
end DistGtValRingFilterDepth
end APF.Ultralimits
end

/- P.M69931 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
/-- 取elimAux_19为elim7 (o p.1) (t p.1) p.2。 -/
def elimAux_19 {σ : Type} {n : ℕ} (o : σ → Fin n) (t : σ → ℝ≥0) (p : σ × Fin n) : ℝ≥0 := elim7 (o p.1) (t p.1) p.2
namespace UFTopUnif
variable (R : UFTopUnif)
/-- 要求R.BelowA。 -/
def MatDer (Y : smVarieties) : Prop := ∀ ε > 0, R.BelowA Y fun i => Real.exp (ε * R.J i)
end UFTopUnif
namespace LocalGeometry
variable {R : UFTopUnif} (W : LocalGeometry R)
/-- 逐点定义elimAux_26。 -/
def elimAux_26 (o : Fin R.n) (t : ℝ≥0) (Z : smVarieties) : W.X := W.K (fun _ : Unit => Z) fun p => elim7 o t p.2
/-- 要求乘积恒等式。 -/
def UFRep : Prop := ∀ (u u' : ℕ → ℕ) (ξ finIdx : ℝ≥0) (x z : W.X), (valSr.inf u).SrLam R → (valSr.inf u').SrLam R →
  ξ * (valSr.inf u).depth R = finIdx * (valSr.inf u').depth R →
  (valSr.inf u).depth R * W.limTop _ x (W.ν (.inf u) (ξ • z)) = (valSr.inf u').depth R * W.limTop _ x (W.ν (.inf u') (finIdx • z))
/-- 要求W.limTop的上界。 -/
def Top (𝔭 : valSr) (w : W.X) : Prop := ∀ x, W.limTop 𝔭 x (W.ν 𝔭 w) ≤ W.D x
/-- 要求和式的上界。 -/
def SmMat3 (𝔭 : valSr) (w Θ : W.X) : Prop := ∀ x, W.limTop 𝔭 x (W.ν 𝔭 w) + cPair x Θ ≤ W.limTop 𝔭 x (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (w) (Θ))))
end LocalGeometry
end APF.Ultralimits
end

/- P.M80738 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open scoped NNReal BigOperators
namespace APF.Ultralimits.OptionMap
variable {n : ℕ} (o : Fin n)
/-- 化简后证明和式恒等式。 -/
theorem elimEqMul (t : ℝ≥0) (f : Fin n → ℝ) : ∑ j, (elim7 o t j : ℝ) * f j = t * f o := by
  simp [elim7, apply_ite NNReal.toReal]
/-- 由整数约束推出差恒等式。 -/
theorem elimEq_72 (i : ℕ) (j : Fin n) : (infA o i j : ℝ) - elim7 o i j = if (j : ℕ) < o then 1 else 0 := by
  simp only [infA, elim7, Fin.ext_iff, Fin.lt_def]
  split_ifs <;> first | omega | simp
/-- 用外延性验证和式恒等式。 -/
private theorem sumEqRange_2 (f : ℕ → ℝ) :
    ∑ j : Fin n, (if (j : ℕ) < o then f j else 0) = ∑ j ∈ Finset.range o, f j := by
  rw [Fin.sum_univ_eq_sum_range fun j => if j < (o : ℕ) then f j else 0, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  omega
/-- 由线性关系推出和式的上界。 -/
theorem elimLePow (i : ℕ) : ∑ j : Fin n, ∑ j' : Fin n,
    ((infA o i j : ℝ) - elim7 o i j) * (infA o i j' - elim7 o i j') * (min (j : ℕ) j' + 1) ≤ (o : ℕ) ^ 2 * n / 2 := by
  have inner : ∀ j : Fin n, ∑ j' : Fin n,
      ((infA o i j : ℝ) - elim7 o i j) * (infA o i j' - elim7 o i j') * (min (j : ℕ) j' + 1) =
      if (j : ℕ) < o then ∑ j' ∈ Finset.range o, ((min (j : ℕ) j' : ℕ) + 1 : ℝ) else 0 := fun j => by
    rw [← sumEqRange_2]
    simp only [elimEq_72]
    split_ifs <;> simp
  simp only [inner]
  rw [sumEqRange_2 o fun j => ∑ j' ∈ Finset.range o, ((min j j' : ℕ) + 1 : ℝ), rangeEqAdd_8]
  have hn : ((o : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast o.2
  rcases (o : ℕ).eq_zero_or_pos with h | h
  · simp [h]
  · have h1 : (1 : ℝ) ≤ (o : ℕ) := by exact_mod_cast h
    have h₂ : ((o : ℕ) : ℝ) ^ 2 * ((o : ℕ) + 1) ≤ (o : ℕ) ^ 2 * n := by gcongr
    have h₃ : 0 ≤ ((o : ℕ) : ℝ) * ((o : ℕ) + 1) * ((o : ℕ) - 1) := by
      have := sub_nonneg.2 h1
      positivity
    linarith
end APF.Ultralimits.OptionMap
end

/- P.M04441 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.OptionMap
open UFTopUnif LocalGeometry MeasureRealNonnegMeasureRealMono L2
variable {R : UFTopUnif} {W : LocalGeometry R} {w : ℕ → Fin R.n → ℝ≥0}
/-- 用归纳法证明stepCan等条件同时成立。 -/
theorem finInf_2 (hw : ∀ i, SubMem (w (i + 1)) (w i)) {σ : Type} [Fintype σ] [DecidableEq σ] {𝔭 : valSr}
    {s : σ → ℕ → ℝ} {a : σ × Fin R.n → ℝ≥0} {𝔖 r z} (hl : W.DepLamCond 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = w (r - k)) (k : ℕ) (hk : k < r) :
    stepCan W 𝔭 s a (e 0) (e (k + 1)) (𝔭.finInf ^ (k + 1)) ∧ stepCan W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.finInf ^ (k + 1)) := by
  have step : ∀ k < r, stepCan W 𝔭 s a (e k) (e (k + 1)) 𝔭.finInf ∧ stepCan W 𝔭 s a (e k) (e (k + 1)) (-𝔭.finInf) := by
    intro k hk
    refine finInf_3 hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact hw _
  induction k with
  | zero => simpa only [zero_add, pow_one] using step 0 hk
  | succ k ih =>
    obtain ⟨p, p'⟩ := ih (by omega)
    obtain ⟨q, q'⟩ := step (k + 1) hk
    have h₁ := he 0 (k + 1) (by omega) (by omega)
    have h₂ := he (k + 1) (k + 1 + 1) (by omega) (by omega)
    have h₃ := he 0 (k + 1 + 1) (by omega) (by omega)
    rw [pow_succ _ (k + 1), ← neg_mul]
    exact ⟨p.dualAux_20 h₁ h₂ h₃ p' q q', p'.dualAux_20 h₁ h₂ h₃ (by rwa [neg_neg]) q q'⟩
/-- 取ofDiscreteAux为w (![r, 0] p.1) p.2。 -/
def ofDiscreteAux {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := w (![r, 0] p.1) p.2
/-- 按条件分段定义zModGtSub。 -/
private def zModGtSub {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1
/-- 按条件分段定义elimAux_66。 -/
private def elimAux_66 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) {m : ℕ} (l : Fin m)
    (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then w (r - q.2) p.2 else 0
/-- 逐点定义elimAux_56。 -/
private def elimAux_56 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => ofDiscreteAux w r (α, p.2)) 0
/-- 逐点定义sqrtBd。 -/
private def sqrtBd (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2
/-- 由fin_cases推出属于给定集合。 -/
private theorem sqrtBoundMembership {𝔭 : valSr} {𝔖 r z} (hl : W.DepLamCond 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, sqrtBd z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1
/-- 逐点验证stepCan。 -/
private theorem sqrtBoundElim (hw : ∀ i, SubMem (w (i + 1)) (w i)) {𝔭 : valSr} {𝔖 r z} (hr : 0 < r)
    (hl : W.DepLamCond 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    stepCan W 𝔭 (sqrtBd z r m) (elimAux_56 w r m + elimAux_66 w r l) (.inl 0) (.inl 1) (𝔭.finInf ^ r) := by
  have h := finInf_2 hw (a := elimAux_56 w r m + elimAux_66 w r l) hl (sqrtBoundMembership hl m) (zModGtSub r l) ?_ ?_ ?_
    (r - 1) (by omega)
  · rw [Nat.sub_add_cancel hr] at h
    simpa only [zModGtSub, ite_true, hr.ne', ite_false, lt_irrefl, dite_false] using h.1
  · intro k k' hk hk'
    unfold zModGtSub
    split_ifs <;> first | omega | simp [hk.ne]
  · intro k hk
    unfold zModGtSub
    split_ifs with h₀ h₁
    · rw [h₀]
      rfl
    · rfl
    · rw [show k = r by omega]
      rfl
  · intro k hk
    funext j
    unfold zModGtSub
    split_ifs with h₀ h₁
    · simp [elimAux_56, elimAux_66, ofDiscreteAux, h₀]
    · simp [elimAux_56, elimAux_66]
    · simp [elimAux_56, elimAux_66, ofDiscreteAux, show k = r by omega]
/-- 改写后证明cPair恒等式。 -/
private theorem elimEqMin_2 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → smVarieties} (h : GradedFam R Z) (l l' : Fin m) :
    cPair (W.K Z (elimAux_66 w r l)) (W.K Z (elimAux_66 w r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.matrixEqMin h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ hNeA => by simp [elimAux_66, hNeA]) (by simp)]
  split_ifs with hl <;> simp [elimAux_66, hl]
/-- 由W.locLamGt推出W.K恒等式。 -/
private theorem elimEqInl_2 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → smVarieties} (h : GradedFam R Z) :
    W.K Z (elimAux_56 w r m) = W.K (Z ∘ .inl) (ofDiscreteAux w r) :=
  W.locLamGt Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [elimAux_56])
/-- 逐点验证R.LocMeasureCond_2等条件同时成立。 -/
theorem finInfEq (hw : ∀ i, SubMem (w (i + 1)) (w i)) {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValRingCond 𝔭 𝔖) {r z}
    (hr : 0 < r) (hl : W.DepLamCond 𝔭 𝔖 r z) {Z Y : smVarieties} (h : R.LocMeasureCond_2 ![Z, Y] ![z 0, z r]) :
    R.LocMeasureCond_2 ![Z + (𝔭.finInf ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (ofDiscreteAux w r)) = W.ν 𝔭 (W.K ![Z + (𝔭.finInf ^ r) • Y, Y] (ofDiscreteAux w r)) := by
  have exMatDiagonal : ∀ m : ℕ, ∃ V : Fin m × Fin r → smVarieties, R.LocMeasureCond_2 (Sum.elim ![Z, Y] V) (sqrtBd z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := elimGt_3 h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have dualNum2 : ∀ {m : ℕ} (V : Fin m × Fin r → smVarieties),
      mvPDvdEval (.inl 0) (.inl 1) (𝔭.finInf ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.finInf ^ r) • Y, Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := exMatDiagonal 1
    exact dualNum2 V ▸ (sqrtBoundElim hw hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.distLeE_2 hWeightedHomogeneousComponent _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := exMatDiagonal (m + 1)
  have hV' := (sqrtBoundElim hw hr hl 0 _ hV).1
  have hF := GradedFam.famAux_2 hV
  have hF' := GradedFam.famAux_2 hV'
  refine ⟨_, inferInstance, _, _, elimAux_56 w r (m + 1), elimAux_56 w r (m + 1), fun l => elimAux_66 w r l.succ,
    fun l => elimAux_66 w r l.succ, hF, hF', hc _ _ hV (sqrtBoundMembership hl _), hc _ _ hV' (sqrtBoundMembership hl _),
    elimEqInl_2 hF, by rw [elimEqInl_2 hF', dualNum2], fun l => W.embeddingSubtypeEq hF hF' _ ?_, fun l => ?_, fun l l' hNeA => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [mvPDvdEval]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [MetricCone.powEqRk, elimEqMin_2 hF, ite_eq_left rfl]
  · exact (elimEqMin_2 hF _ _).trans (ite_eq_right fun e => hNeA (Fin.succ_injective _ e))
  · rw [(sqrtBoundElim hw hr hl l.succ _ hV).2, dist_self]
/-- 由hi.mono推出R.ProdRealCond。 -/
theorem yGt {Z Y : smVarieties} (hZImpl : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i)))) :
    R.ProdRealCond Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => valNonneg27 _ _) fun i => ?_
  have := ciSupLeApplyLe (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((msA (hZImpl i)).prodMk (msA (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (msA (hY i))] at this
/-- 逐点验证R.LocMeasureCond_2。 -/
theorem optionFinCases {X Y : smVarieties} {x y} (hX : R.MesUnif X x) (hY : R.MesUnif Y y)
    (h : R.ProdRealCond Y fun _ : Unit => X) : R.LocMeasureCond_2 ![X, Y] ![x, y] := by
  have := (LocMeasureCond_2.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl
end APF.Ultralimits.OptionMap
end

/- P.M01207 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
open OptionMap
/-- 改写后证明subMemL的上界。 -/
theorem exactsLeRflLe_2 {n : ℕ} (o : Fin n) {t t' : ℝ≥0} (h : t ≤ t') (l : ℕ) : subMemL (elim7 o t) l ≤ subMemL (elim7 o t') l := by
  rw [subMem16, subMem16]
  split_ifs
  exacts [h, le_rfl]
namespace LocalGeometry
open UFTopUnif
variable {R : UFTopUnif} (W : LocalGeometry R) {σ : Type} [Fintype σ] {o : Fin R.n}
/-- 逐点验证乘积恒等式。 -/
theorem mulEq_332 {X z} (h : R.MesUnif X z) (s t : ℝ≥0) : W.elimAux_26 o (s * t) X = s • W.elimAux_26 o t X := by
  rw [elimAux_26, elimAux_26, ← W.combEqFamEq (GradedFam.famAux_2 h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [elim7]
/-- 整理多项式得幂恒等式。 -/
theorem powEq_73 {X z} (h : R.MesUnif X z) (t : ℝ≥0) : radius (W.elimAux_26 o t X) ^ 2 = t ^ 2 * ((o + 1) * W.κ) := by
  rw [MetricCone.powEqRk, elimAux_26, W.matrixEqMin (GradedFam.famAux_2 h), Fintype.sum_unique]
  simp only [mul_assoc, ← Finset.mul_sum, elimEqMul, min_self]
  ring
/-- 借助单调性证明radius的上界。 -/
theorem mulBoundAux_40 {X z} (h : R.MesUnif X z) (t : ℝ≥0) : radius (W.elimAux_26 o t X) ≤ t * √W.z2A := by
  have hκ := W.hValuePos_7.le
  have ho : ((o : ℕ) : ℝ) + 1 ≤ R.n := by exact_mod_cast o.2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [W.powEq_73 h, mul_pow, Real.sq_sqrt (by unfold z2A; positivity), z2A]
  gcongr
/-- 由elim7推出属于Set.range。 -/
theorem rangeMembership_4 {Z : σ → smVarieties} (h : GradedFam R Z) (t : ℝ≥0) (α : σ) : W.elimAux_26 o t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, W.iteEqRightIteEqLeftGt h α (elim7 o t)⟩
/-- 分情形证明W.K恒等式。 -/
theorem sumEqZeroGt [DecidableEq σ] {Z : σ → smVarieties} (h : GradedFam R Z) (a : σ × Fin R.n → ℝ≥0) (α : σ) {t : ℝ≥0}
    (ha : ∀ j, a (α, j) = elim7 o t j) :
    W.K Z a = (APF.Ultralimits.MetricCone.box (W.elimAux_26 o t (Z α)) (W.K Z (fun p => if p.1 = α then 0 else a p))) ∧
      cPair (W.elimAux_26 o t (Z α)) (W.K Z fun p => if p.1 = α then 0 else a p) = 0 := by
  have split : a = (fun p => if p.1 = α then elim7 o t p.2 else 0) + fun p => if p.1 = α then 0 else a p := by
    funext ⟨β, j⟩
    by_cases hβ : β = α <;> simp [hβ, ha]
  rw [elimAux_26, ← W.iteEqRightIteEqLeftGt h α (elim7 o t), ← W.addEq_24 h, ← split, W.matrixEqMin h]
  refine ⟨rfl, Finset.sum_eq_zero fun β _ => ?_⟩
  by_cases hβ : β = α <;> simp [hβ]
/-- 逐点验证距离的上界。 -/
private theorem distLeMul_34 {X Y : smVarieties} {x y} (h : R.LocMeasureCond_2 ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (ofDiscreteAux (infA o) r)) (W.elimAux_26 o r X) ≤ (o : ℕ) * √W.z2A := by
  have hF := GradedFam.famAux_2 h
  have hζ : W.elimAux_26 o r X = W.K ![X, Y] fun p => elim7 o (![r, 0] p.1 : ℕ) p.2 := by
    refine (W.iteEqRightIteEqLeftGt hF 0 (elim7 o r)).symm.trans (congrArg _ (funext fun ⟨α, j⟩ => ?_))
    fin_cases α <;> simp [elim7]
  have hκ := W.hValuePos_7.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hζ, W.distEqMin hF, mul_pow, Real.sq_sqrt (by unfold z2A; positivity)]
  simp only [ofDiscreteAux, ← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => elimLePow o _) hκ).trans_eq ?_
  rw [Fin.sum_univ_two, z2A]
  ring
/-- 由线性关系推出距离的上界。 -/
theorem distLeMul_68 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValRingCond 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.DepLamCond 𝔭 𝔖 r z)
    {Z Y : smVarieties} (h : R.LocMeasureCond_2 ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.elimAux_26 o r Z)) (W.ν 𝔭 (W.elimAux_26 o r (Z + (𝔭.finInf ^ r) • Y))) ≤ 2 * (o : ℕ) * √W.z2A := by
  obtain ⟨h', e⟩ := finInfEq (leLtOrGe o) hWeightedHomogeneousComponent hc hr hl h
  have d := (W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans (W.distLeMul_34 (o := o) h r)
  have d' := (W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans (W.distLeMul_34 (o := o) h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.elimAux_26 o r Z)) (W.ν 𝔭 (W.elimAux_26 o r (Z + (𝔭.finInf ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (ofDiscreteAux (infA o) r)))]
/-- 由线性关系推出距离的上界。 -/
theorem distLeMul_23 {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValRingCond 𝔭 𝔖) {r z} (hl : W.DepLamCond 𝔭 𝔖 r z) {Z Y : smVarieties}
    (hZImpl : R.MesUnif Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCond fun i => fderivEqAdd (prodMes.map fun ω => (Z i ω, Y i ω)) ((prodMes.map (Z i)).prod (prodMes.map (Y i))))
    (hb : R.BelowA Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.elimAux_26 o r Z)) (W.ν 𝔭 (W.elimAux_26 o r (Z + (𝔭.finInf ^ r) • Y))) ≤ 4 * (o : ℕ) * √W.z2A := by
  have small : R.BelowA ((𝔭.finInf ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine MeasureRealNonnegMeasureRealMono.belowAux_2 hb _ ?_
    filter_upwards [MeasureRealNonnegMeasureRealMono.finInfLeExp hl r le_rfl, IdxDiscrete.valuePos_18] with i h hJA
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (MeasureRealNonnegMeasureRealMono.finInfNonneg 𝔭 i) r), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) hJA.le
  have hZ' : R.MesUnif (Z + (𝔭.finInf ^ r) • Y) (z 0) :=
    (addGt_9 hZImpl (fun _ => hY) (yGt (hZImpl.1 ()) hY hi) (fun i y => (𝔭.finInf ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [Nat.cast_zero, ← zero_mul 0, W.mulEq_332 hZImpl, W.mulEq_332 hZ', MetricCone.zero_smul', MetricCone.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [hZImpl.1 (), hY]
  obtain ⟨T, hT, hind⟩ := indepFunGt l (hl.1 r le_rfl).2
  have hTi := zeroGtCongr (R := R) (hT.1 ()) l hind
  obtain ⟨hT', ncardAux_7⟩ := addGt_9 hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.LocMeasureCond_2 ![Z, T + Y] ![z 0, z r] :=
    optionFinCases hZImpl hT' (ncardAux_7.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.LocMeasureCond_2 ![Z + (𝔭.finInf ^ r) • Y, T] ![z 0, z r] :=
    optionFinCases hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.finInf ^ r) i * x 1)
  have d₁ := W.distLeMul_68 (o := o) hWeightedHomogeneousComponent hc hr hl c₁
  have d₂ := W.distLeMul_68 (o := o) hWeightedHomogeneousComponent hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.elimAux_26 o r Z)) (W.ν 𝔭 (W.elimAux_26 o r (Z + (𝔭.finInf ^ r) • Y)))
    (W.ν 𝔭 (W.elimAux_26 o r (Z + (𝔭.finInf ^ r) • Y + (𝔭.finInf ^ r) • T)))]
/-- 由线性关系推出距离的上界。 -/
theorem distLePow_8 [DecidableEq σ] {𝔭 : valSr} (hWeightedHomogeneousComponent : 𝔭.SrLam R) {𝔖} (hc : W.RangeValRingCond 𝔭 𝔖) {Z : σ → smVarieties} {z}
    (hz : ∀ α, z α ∈ 𝔖) (α : σ) {Z' : smVarieties} (h : R.LocMeasureCond_2 Z z) (h' : R.LocMeasureCond_2 (Function.update Z α Z') z)
    (a : σ × Fin R.n → ℝ≥0) {t : ℝ≥0} (ha : ∀ j, a (α, j) = elim7 o t j) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 (W.elimAux_26 o t (Z α))) (W.ν 𝔭 (W.elimAux_26 o t Z')) ≤ δ) :
    dist (W.ν 𝔭 (W.K Z a)) (W.ν 𝔭 (W.K (Function.update Z α Z') a)) ^ 2 ≤ 8 * δ * radius (W.K Z a) + 4 * δ ^ 2 := by
  have hF := GradedFam.famAux_2 h
  have hF' := GradedFam.famAux_2 h'
  set sumSm2 : σ × Fin R.n → ℝ≥0 := fun p => if p.1 = α then 0 else a p with hrestA
  have statement_eq_proof_type : W.K (Function.update Z α Z') sumSm2 = W.K Z sumSm2 := W.embeddingSubtypeEq hF' hF _ fun β ⟨j, hj⟩ =>
    Function.update_of_ne (fun e => hj (ite_eq_left e)) _ _
  obtain ⟨e, p⟩ := W.sumEqZeroGt hF a α ha
  obtain ⟨e', p'⟩ := W.sumEqZeroGt hF' a α ha
  rw [← hrestA] at e p
  rw [← hrestA, statement_eq_proof_type, Function.update_self] at e' p'
  have hcd : W.contEqFderiv 𝔭 (W.K Z sumSm2) (W.elimAux_26 o t (Z α)) = 0 := hc Z z h hz _ (W.rangeMembership_4 hF t α) _ ⟨sumSm2, rfl⟩
  have h4 := ProbabilityMeasurableId.distLePow_3 W hWeightedHomogeneousComponent (p.trans p'.symm).le hδ
  rw [hcd, mul_zero, add_zero, ← e, ← e'] at h4
  have hω : radius (W.K Z sumSm2) ≤ radius (W.K Z a) := by
    refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
    rw [MetricCone.powEqRk (W.K Z a), e, MetricCone.hMatrixEq, p, ← MetricCone.powEqRk, ← MetricCone.powEqRk]
    linarith [sq_nonneg (radius (W.elimAux_26 o t (Z α)))]
  have h0 : 0 ≤ δ := dist_nonneg.trans hδ
  refine h4.trans ?_
  gcongr
end LocalGeometry
end APF.Ultralimits
end

/- P.M94884 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.ILeSqLe
open UFTopUnif LocalGeometry ProbabilityMeasurableId
variable {R : UFTopUnif} (W : LocalGeometry R) {σ : Type} [Fintype σ] (o : Fin R.n)
/-- 按条件分段定义elimAux_117。 -/
def elimAux_117 [DecidableEq σ] {n : ℕ} (o : Fin n) (t : ℝ≥0) (α : σ) (p : σ × Fin n) : ℝ≥0 :=
  if p.1 = α then elim7 o t p.2 else 0
/-- 由elim7推出W.K恒等式。 -/
theorem elimEq_58 [DecidableEq σ] {Z : σ → smVarieties} (h : GradedFam R Z) (t : ℝ≥0) (α : σ) :
    W.K Z (elimAux_117 o t α) = W.elimAux_26 o t (Z α) := W.iteEqRightIteEqLeftGt h α (elim7 o t)
/-- 分情形证明cPair为零。 -/
theorem matrixEqZero_108 {Z : σ → smVarieties} (h : GradedFam R Z) {α γ : σ} (hNeA : α ≠ γ) (s t : ℝ≥0) :
    cPair (W.elimAux_26 o s (Z α)) (W.elimAux_26 o t (Z γ)) = 0 := by
  classical
  rw [← elimEq_58 W o h, ← elimEq_58 W o h, W.matrixEqMin h]
  refine Finset.sum_eq_zero fun δ _ => ?_
  by_cases hδ : δ = α
  · simp [elimAux_117, hδ, hNeA]
  · simp [elimAux_117, hδ]
/-- 验证W.K恒等式。 -/
theorem elimEq_75 {X Y : smVarieties} (h : GradedFam R ![X, Y]) (t : ℝ≥0) :
    W.K ![X, Y] (fun p => elim7 o t p.2) = (APF.Ultralimits.MetricCone.box (W.elimAux_26 o t X) (W.elimAux_26 o t Y)) := W.finCasesConvLhsGt h _
/-- 改写后证明和式恒等式。 -/
theorem elimEq_60 {X V : smVarieties} (h : GradedFam R ![X, V]) {z} (hs : R.MesUnif (V + (1 : unifOnA) • X) z) (t : ℝ≥0) :
    ((APF.Ultralimits.MetricCone.box (W.elimAux_26 o t (V + (1 : unifOnA) • X)) (W.elimAux_26 o t V)) : W.X) = (APF.Ultralimits.MetricCone.box (W.elimAux_26 o t X) (W.elimAux_26 o t V)) := by
  have h1 : ∀ᶠ i in (R.U : Filter ℕ), (1 : unifOnA) i ≠ 0 := Eventually.of_forall fun _ => one_ne_zero
  rw [← elimEq_75 W o h, ← elimEq_75 W o (famAux_17 h (β := 1) (cGt 1) h1 hs), ← updateEqAdd]
  exact W.updateEq_2 _ 0 1 1 1 _ zero_ne_one h.1 h.2 (cGt 1) (cGt 1) h1
    ⟨z, by simpa [add_comm] using hs⟩ fun _ => le_rfl
/-- 由mul_nonneg推出W.z2A非负。 -/
theorem valueNonneg_79 : 0 ≤ W.z2A := mul_nonneg R.n.cast_nonneg W.hValuePos_7.le
variable {𝔭 : valSr} {𝔖 : Set (ℕ → ℝ)} {r : ℕ} {z : ℕ → ℕ → ℝ} {X L Y V : smVarieties} {realAux_2 lowOnePt : ℕ → ℝ}
/-- 借助单调性证明距离的上界。 -/
theorem distLePow_54 (d : ValRingLocLocXData R 𝔭 r z X L Y realAux_2 lowOnePt 1) (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hc : W.RangeValRingCond 𝔭 𝔖)
    (hl : W.DepLamCond 𝔭 𝔖 r z) (hV : R.MesUnif V (z 0)) (hi : R.ProdRealCond V ![X, L, Y])
    (hcd : W.contEqFderiv 𝔭 (W.elimAux_26 o r V) (W.elimAux_26 o r (V + (1 : unifOnA) • X)) = 0) :
    dist (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (W.elimAux_26 o r X) (W.elimAux_26 o r V)))) (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (W.elimAux_26 o r L) (W.elimAux_26 o r V)))) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.z2A := by
  obtain ⟨hW, hi'⟩ := d.detLogBelow hV hi
  have hsum := d.sizeBound_5 W hl hV hi
  have hLocEqAdd : ∀ i, Loc ((V + L) i) := fun i => ((hV.1 () i).evalEqZero (d.xAux_7.1 () i)).comp fun c => c.1 + c.2
  have hVMemL : R.MesUnif (V + (1 : unifOnA) • L) (z 0) := by
    rw [one_smul]
    exact measureRealNonneg_2 hsum hLocEqAdd (d.realCondFinInf V).symm
  have xMembership_2 : GradedFam R ![X, V] := .famAux_2 (finCasesAux (measureRealNonneg hV d.detLog hi 0 d.realAux_15))
  have fL : GradedFam R ![L, V] := .famAux_2 (finCasesAux (measureRealNonneg hV d.detLog hi 1 d.xAux_7))
  have h5 := W.distLeMul_23 (o := o) hWeightedHomogeneousComponent hc hl hW d.locA4 (expGt_4 (hW.1 ()) d.detLog hi' 2) d.below
  have e : W.elimAux_26 o r (V + (1 : unifOnA) • X + (𝔭.finInf ^ r) • Y) = W.elimAux_26 o r (V + (1 : unifOnA) • L) := by
    rw [one_smul unifOnA L]
    exact W.impLocEq _ _ _ (fun _ => ⟨_, hsum⟩) (fun _ => hLocEqAdd) fun _ => (d.realCondFinInf V).symm
  rw [e] at h5
  have h5' := h5.trans (show 4 * ((o : ℕ) : ℝ) * √W.z2A ≤ 4 * R.n * √W.z2A by gcongr; exact o.2.le)
  have p₁ : cPair (W.elimAux_26 o r (V + (1 : unifOnA) • X)) (W.elimAux_26 o r V) = 0 :=
    matrixEqZero_108 W o (famAux_17 xMembership_2 d.exp d.ne hW) zero_ne_one r r
  have p₂ : cPair (W.elimAux_26 o r (V + (1 : unifOnA) • L)) (W.elimAux_26 o r V) = 0 :=
    matrixEqZero_108 W o (famAux_17 fL d.exp d.ne hVMemL) zero_ne_one r r
  have h4 := distLePow_3 W hWeightedHomogeneousComponent (p₁.trans p₂.symm).le h5'
  rw [elimEq_60 W o xMembership_2 hW, elimEq_60 W o fL hVMemL, hcd] at h4
  have hn : radius (W.elimAux_26 o r V) ≤ r * √W.z2A := W.mulBoundAux_40 hV r
  have hz : √W.z2A ^ 2 = W.z2A := Real.sq_sqrt (valueNonneg_79 W)
  refine h4.trans (le_trans (b := 8 * (4 * R.n * √W.z2A) * (r * √W.z2A) + 4 * (4 * R.n * √W.z2A) ^ 2 + 8 * 0)
    (by gcongr) (le_of_eq ?_))
  linear_combination (32 * R.n * r + 64 * R.n ^ 2) * hz
/-- 改写后证明距离的上界。 -/
theorem distLeE_6 (hWeightedHomogeneousComponent : 𝔭.SrLam R) (hc : W.RangeValRingCond 𝔭 𝔖) (hX : R.MesUnif X realAux_2) (hL : R.MesUnif L lowOnePt)
    (hX' : realAux_2 ∈ 𝔖) (hL' : lowOnePt ∈ 𝔖) (hY : ∀ i, Loc (Y i)) {v} (hvAux : R.FilterLogCond v) (hv' : v ∈ 𝔖) (t : ℝ≥0) {e : ℝ}
    (h : ∀ V, R.MesUnif V v → R.ProdRealCond V ![X, L, Y] →
      dist (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (W.elimAux_26 o t X) (W.elimAux_26 o t V)))) (W.ν 𝔭 ((APF.Ultralimits.MetricCone.box (W.elimAux_26 o t L) (W.elimAux_26 o t V)))) ≤ e) :
    dist (W.ν 𝔭 (W.elimAux_26 o t X)) (W.ν 𝔭 (W.elimAux_26 o t L)) ≤ e := by
  have l : ∀ α i, Loc (![X, L, Y] α i) := fun α i => by
    fin_cases α
    exacts [hX.1 () i, hL.1 () i, hY i]
  refine W.distLeE_2 hWeightedHomogeneousComponent _ _ e (t * √W.z2A) fun m => ?_
  obtain ⟨V, hV, hi, elimAux_171⟩ := elimGt_3 l (w := fun _ : Fin m => v) fun _ => hvAux
  have mvPBd4 : R.LocMeasureCond_2 (Sum.elim (fun _ : Unit => X) V) _ := elimAux_171 (fun _ _ x => x 0) _ hX
  have algMapA : R.LocMeasureCond_2 (Sum.elim (fun _ : Unit => L) V) _ := elimAux_171 (fun _ _ x => x 1) _ hL
  have xMembership_2 := GradedFam.famAux_2 mvPBd4
  have fL := GradedFam.famAux_2 algMapA
  refine ⟨Unit ⊕ Fin m, inferInstance, _, _, elimAux_117 o t (.inl ()), elimAux_117 o t (.inl ()),
    fun l => elimAux_117 o t (.inr l), fun l => elimAux_117 o t (.inr l), xMembership_2, fL,
    hc _ _ mvPBd4 (by rintro (_ | _) <;> assumption), hc _ _ algMapA (by rintro (_ | _) <;> assumption),
    elimEq_58 W o xMembership_2 t _, elimEq_58 W o fL t _, fun k => ?_, fun k => ?_, fun k k' hk => ?_, fun k => ?_⟩
  · rw [elimEq_58 W o xMembership_2, elimEq_58 W o fL]
    rfl
  · rw [elimEq_58 W o xMembership_2]
    exact W.mulBoundAux_40 (hV.addGtLog k) t
  · simp only [elimEq_58 W o xMembership_2]
    exact matrixEqZero_108 W o xMembership_2 (Sum.inr_injective.ne hk) t t
  · rw [W.addEq_24 xMembership_2, W.addEq_24 fL, elimEq_58 W o xMembership_2, elimEq_58 W o xMembership_2, elimEq_58 W o fL, elimEq_58 W o fL]
    exact h (V k) (hV.addGtLog k) (zeroGtCongr (hV.1 k) l fun i =>
      (hi i).comp (measurable_pi_apply k) measurable_id)
/-- 化简后证明属于给定集合。 -/
theorem zMembership_3 {z : ℕ → ℝ} (h : TowerConstsAux R 𝔖 z) : z ∈ 𝔖 := by simpa using h 0
/-- 由整数约束推出W.DepLamCond。 -/
theorem finGtAdd {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P)
    {z} (hz : TowerConstsAux R 𝔖 z) (hs : R.FilterLogCond z) (r : ℕ) :
    W.DepLamCond (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * zModGtSub R i := by
  refine ⟨fun α _ => ⟨hz _, addGt_19 hs _⟩, fun α hα => ?_⟩
  have up : ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i ^ 2 * R.P₀ i * Real.exp (z i + (r + 1 - (α + 1) : ℕ) * zModGtSub R i) =
      Real.exp (z i + (r + 1 - α : ℕ) * zModGtSub R i) := by
    filter_upwards [tendstoFilter.eventually_ge_atTop 1] with i hJA
    rw [← expEqPow_3 hJA, ← Real.exp_add, show r + 1 - α = r + 1 - (α + 1) + 1 by omega]
    push_cast
    ring_nf
  refine ⟨hg.2.2 _ (hz _) _ (hz _) (up.mono fun i hi => hi.le), ?_⟩
  filter_upwards [up, hP, tendstoFilter.eventually_ge_atTop 1] with i hi hPi hJA
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) hi.le
  have hle : (P i : ℝ) ≤ 2 * R.P₀ i := by exact_mod_cast (R.prLePow hPi hJA).2.2.2
  calc R.J i * ((valSr.fin P).finInf i : ℝ) = R.J i * P i := by simp [valSr.finInf]
    _ ≤ R.J i ^ 2 * (2 * R.P₀ i) := by
      gcongr
      exact le_self_pow₀ hJA two_ne_zero
    _ = 2 * R.J i ^ 2 * R.P₀ i := by ring
/-- 由整数约束推出指数的上界。 -/
theorem expBound_49 (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * zModGtSub R i) := by
  filter_upwards [tendstoFilter.eventually_ge_atTop 1] with i hJA
  rw [Real.exp_add, Real.exp_nat_mul, expEqPow_3 hJA, mul_comm]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_self_pow₀ (oneLePow_5 hJA) (by omega))) (Real.exp_pos _).le
  calc 2 * R.J i = 2 * R.J i * 1 := (mul_one _).symm
    _ ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      gcongr
      exacts [le_self_pow₀ hJA two_ne_zero, oneLePowLeCeilLe hJA]
/-- 逐点验证ValRingLocLocXData。 -/
theorem finGtPow {P : ℕ → ℕ} {x} {X₂ : smVarieties} (h : R.MesUnif X x) (h₂ : R.MesUnif X₂ x)
    (hc : R.RealZMODCond (fun i => P i ^ r) X X₂) :
    ValRingLocLocXData R (.fin P) r (fun α i => x i + (r + 1 - α : ℕ) * zModGtSub R i) X X₂ (adjIdeal (fun i => P i ^ r) X X₂) x x 1 := by
  refine ⟨h, h₂, locAux_20 _ (h.1 ()) (h₂.1 ()), cGt 1, Eventually.of_forall fun _ => one_ne_zero, ?_,
    belowAux_6 _ h h₂ ?_, ?_⟩
  · have e : (valSr.fin P).finInf ^ r = coeffEqSupp fun i => P i ^ r := funext fun i => by simp [valSr.finInf]
    rw [one_smul, e]
    exact realCond hc
  · filter_upwards [expBound_49 (R := R) x (k := r + 1 - r) (by omega), IdxDiscrete.valuePos_18] with i hi hJA
    rw [le_div_iff₀ hJA]
    linarith
  · filter_upwards [expBound_49 (R := R) x (k := r + 1 - 0) (by omega), IdxDiscrete.valuePos_18] with i hi hJA
    simp only [Pi.one_apply, abs_one, Int.cast_one, mul_one]
    linarith [mul_pos hJA (Real.exp_pos (x i))]
/-- 改写后证明距离的上界。 -/
theorem distLePow_19 {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P) {x}
    (hx : TowerConstsAux R 𝔖 x) {X₂ : smVarieties} (h : R.MesUnif X x) (h₂ : R.MesUnif X₂ x) (r : ℕ)
    (hc : R.RealZMODCond (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.elimAux_26 o r X)) (W.ν (.fin P) (W.elimAux_26 o r X₂)) ^ 2 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.z2A := by
  have hl := finGtAdd W hP hg hx (h.2.1 ()) r
  have d := finGtPow h h₂ hc
  have top := hl.1 0 r.zero_le
  have h0 : 0 ≤ (32 * R.n * r + 64 * R.n ^ 2) * W.z2A := by
    have := valueNonneg_79 W
    positivity
  refine (Real.le_sqrt dist_nonneg h0).1 (distLeE_6 W o (ProbabilityMeasurableId.finAux_4 hP) hg.1 h h₂ (zMembership_3 hx) (zMembership_3 hx)
    d.locA4 top.2 top.1 r fun V hV hi => Real.le_sqrt_of_sq_le ?_)
  refine distLePow_54 W o d (ProbabilityMeasurableId.finAux_4 hP) hg.1 hl hV hi ?_
  have cVCore : R.LocMeasureCond_2 ![V, X] _ := measureRealNonneg hV d.detLog hi 0 h
  have evalEqZero_3 : GradedFam R ![V + (1 : unifOnA) • X, V] :=
    famAux_17 (.famAux_2 (finCasesAux cVCore)) d.exp d.ne (d.detLogBelow hV hi).1
  rw [one_smul] at evalEqZero_3 ⊢
  have clean : W.ScalarColumnImageDepCond (.fin P) (Set.range (W.K ![V + X, V])) :=
    hg.2.1 _ _ cVCore (Fin.forall_fin_two.2 ⟨top.1, zMembership_3 hx⟩) (by simpa using d.facBd)
  exact clean _ (W.rangeMembership_4 evalEqZero_3 r 0) _ (W.rangeMembership_4 evalEqZero_3 r 1)
end APF.Ultralimits.ILeSqLe
end

/- P.M59742 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.ILeSqLe
open UFTopUnif LocalGeometry ProbabilityMeasurableId
variable {R : UFTopUnif} (W : LocalGeometry R) {σ : Type} [Fintype σ]
/-- 借助单调性证明幂的上界。 -/
theorem powLeCard_7 {Z : σ → smVarieties} (h : GradedFam R Z) (o : σ → Fin R.n) {t : σ → ℝ≥0} {b : ℝ}
    (ht : ∀ α, (t α : ℝ) ≤ b) : radius (W.K Z (elimAux_19 o t)) ^ 2 ≤ Fintype.card σ * (b ^ 2 * W.z2A) := by
  rw [MetricCone.powEqRk, W.matrixEqMin h, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α _ => ?_
  have block : ∑ j : Fin R.n, ∑ j' : Fin R.n, (elimAux_19 o t (α, j) : ℝ) * elimAux_19 o t (α, j') *
      ((min (j : ℕ) j' + 1) * W.κ) = t α ^ 2 * ((((o α : ℕ) + 1 : ℕ) : ℝ) * W.κ) := by
    simp [elimAux_19, elim7, apply_ite NNReal.toReal, sq]
  have hκ := W.hValuePos_7.le
  have hb : 0 ≤ b := (t α).coe_nonneg.trans (ht α)
  rw [block, z2A]
  gcongr
  exacts [ht α, (o α).2]
variable [DecidableEq σ] {𝔖 : Set (ℕ → ℝ)} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {A C : σ → smVarieties}
/-- 借助单调性证明距离的上界。 -/
theorem distLePow_34 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P) (hz : ∀ α, TowerConstsAux R 𝔖 (z α))
    (o : σ → Fin R.n) (k : σ → ℕ) (h : R.LocMeasureCond_2 A z) {α : σ} {X : smVarieties} (h' : R.LocMeasureCond_2 (Function.update A α X) z)
    (hc : R.RealZMODCond (fun i => P i ^ k α) (A α) X) {δ N : ℝ} (hValueNonneg : 0 ≤ δ)
    (hδ : (32 * R.n * k α + 64 * R.n ^ 2) * W.z2A ≤ δ ^ 2) (hN : radius (W.K A (elimAux_19 o fun α => k α)) ≤ N) :
    dist (W.ν (.fin P) (W.K A (elimAux_19 o fun α => k α)))
      (W.ν (.fin P) (W.K (Function.update A α X) (elimAux_19 o fun α => k α))) ^ 2 ≤ 8 * δ * N + 4 * δ ^ 2 := by
  have hX : R.MesUnif X (z α) := by simpa only [Function.update_self] using h'.addGtLog α
  have h8Aux := (distLePow_19 W (o α) hP hg (hz α) (h.addGtLog α) hX (k α) hc).trans hδ
  refine (W.distLePow_8 (o := o α) (ProbabilityMeasurableId.finAux_4 hP) hg.1 (fun β => zMembership_3 (hz β)) α h h' _ (fun _ => rfl)
    (le_of_sq_le_sq h8Aux hValueNonneg)).trans ?_
  gcongr
/-- 用归纳法证明距离的上界。 -/
theorem distLeCard_30 {𝔭 : valSr} (a : σ × Fin R.n → ℝ≥0) {e : ℝ}
    (step : ∀ (s : Finset σ) (α : σ), α ∉ s →
      dist (W.ν 𝔭 (W.K (s.piecewise C A) a)) (W.ν 𝔭 (W.K ((insert α s).piecewise C A) a)) ≤ e) :
    dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K C a)) ≤ Fintype.card σ * e := by
  have chain : ∀ s : Finset σ, dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K (s.piecewise C A) a)) ≤ s.card * e := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert α s hα ih =>
      rw [Finset.card_insert_of_notMem hα, Nat.cast_succ, add_one_mul]
      exact (dist_triangle _ _ _).trans (add_le_add ih (step s α hα))
  simpa only [Finset.piecewise_univ, Finset.card_univ] using chain Finset.univ
/-- 借助单调性证明距离的上界。 -/
theorem distLeCard_21 (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) (hg : W.ValH 𝔖 P)
    (hz : ∀ α, TowerConstsAux R 𝔖 (z α)) (o : σ → Fin R.n) (k : σ → ℕ) (h : ∀ s : Finset σ, R.LocMeasureCond_2 (s.piecewise C A) z)
    (hc : ∀ α, R.RealZMODCond (fun i => P i ^ k α) (A α) (C α)) {b δ e : ℝ} (hk : ∀ α, (k α : ℝ) ≤ b) (hValueNonneg : 0 ≤ δ)
    (hδ : (32 * R.n * b + 64 * R.n ^ 2) * W.z2A ≤ δ ^ 2) (he0 : 0 ≤ e)
    (he : 8 * δ * √(Fintype.card σ * (b ^ 2 * W.z2A)) + 4 * δ ^ 2 ≤ e ^ 2) :
    dist (W.ν (.fin P) (W.K A (elimAux_19 o fun α => k α))) (W.ν (.fin P) (W.K C (elimAux_19 o fun α => k α))) ≤
      Fintype.card σ * e := by
  refine distLeCard_30 W _ fun s α hα => le_of_sq_le_sq (le_trans ?_ he) he0
  have h' := h (insert α s)
  rw [Finset.piecewise_insert] at h' ⊢
  refine distLePow_34 W hP hg hz o k (h s) h' ?_ hValueNonneg (le_trans ?_ hδ)
    (Real.le_sqrt_of_sq_le (powLeCard_7 W (.famAux_2 (h s)) o hk))
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hα]
    exact hc α
  · have := valueNonneg_79 W
    gcongr
    exact hk α
/-- 借助单调性证明所需的δ存在。 -/
theorem powBoundAux_263 (c c' : ℝ) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop, ∃ δ, 0 ≤ δ ∧ c * r + c' ≤ δ ^ 2 ∧ 8 * δ * (M * r) + 4 * δ ^ 2 ≤ (η * r) ^ 2 := by
  set θ := min 1 (η ^ 2 / (8 * M + 4)) with hθ
  have valueNeZero_6 : 0 < θ := by positivity
  have hEMembership_2 : θ ≤ 1 := min_le_left _ _
  have hPowEqLeDivIff_2 : θ * (8 * M + 4) ≤ η ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((|c| + |c'|) / θ ^ 2)] with r h1 hr
  rw [div_le_iff₀ (by positivity)] at hr
  refine ⟨θ * r, by positivity, ?_, ?_⟩
  · have hc' : c' ≤ |c'| * r := (le_abs_self c').trans (le_mul_of_one_le_right (abs_nonneg _) h1)
    calc c * r + c' ≤ |c| * r + |c'| * r := add_le_add (by gcongr; exact le_abs_self c) hc'
      _ = (|c| + |c'|) * r := by ring
      _ ≤ r * θ ^ 2 * r := by gcongr
      _ = (θ * r) ^ 2 := by ring
  · calc 8 * (θ * r) * (M * r) + 4 * (θ * r) ^ 2 = θ * (8 * M + 4 * θ) * r ^ 2 := by ring
      _ ≤ θ * (8 * M + 4 * 1) * r ^ 2 := by gcongr
      _ ≤ η ^ 2 * r ^ 2 := by rw [mul_one]; gcongr
      _ = (η * r) ^ 2 := by ring
end APF.Ultralimits.ILeSqLe
end

/- P.M26283 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits
namespace UFTopUnif
variable {R : UFTopUnif} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 由mvPolyBound推出所需的Z₃存在。 -/
theorem existsRealZMODCondPiecewise {Z Z₂ : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (h₂ : R.LocMeasureCond_2 Z₂ z) (Q : σ → ℕ → ℕ)
    (hQ : ∀ α, ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Q α i ∧ R.J i * Q α i ≤ Real.exp (z α i))
    (hc : ∀ α, R.RealZMODCond (Q α) (Z α) (Z₂ α)) :
    ∃ Z₃ : σ → smVarieties, (∀ α, R.RealZMODCond (Q α) (Z α) (Z₃ α) ∧ R.RealZMODCond (Q α) (Z₂ α) (Z₃ α)) ∧
      ∀ s : Finset σ, R.LocMeasureCond_2 (s.piecewise Z₃ Z) z ∧ R.LocMeasureCond_2 (s.piecewise Z₃ Z₂) z := by
  obtain ⟨C, -, mvPolyBound, hZImpl, hZNotMemLattice⟩ := ILeSqLe.locSubsetPiecewise h h₂ Q hQ hc Finset.univ
  exact ⟨C, fun α => ⟨mvPolyBound α, ILeSqLe.realZMODCondV (ILeSqLe.realZMODCond (hc α)) (mvPolyBound α)⟩,
    fun s => ⟨hZImpl s s.subset_univ, hZNotMemLattice s s.subset_univ⟩⟩
end UFTopUnif
namespace LocalGeometry
variable {R : UFTopUnif} (W : LocalGeometry R)
/-- 清分母后证明距离的上界。 -/
theorem realZMODCondLeMul {σ : Type} [Fintype σ] (T : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r : ℕ in atTop,
    ∀ (o : σ → Fin R.n) (k : σ → ℕ) {𝔖} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {Z Z₂ : σ → smVarieties}, (∀ α, (k α : ℝ) ≤ r * T) →
      (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) → W.ValH 𝔖 P → (∀ α, TowerConstsAux R 𝔖 (z α)) → R.LocMeasureCond_2 Z z →
      R.LocMeasureCond_2 Z₂ z → (∀ α, R.RealZMODCond (fun i => P i ^ k α) (Z α) (Z₂ α)) →
      dist (W.ν (.fin P) (W.K Z (elimAux_19 o fun α => k α))) (W.ν (.fin P) (W.K Z₂ (elimAux_19 o fun α => k α))) ≤
        ε * r := by
  classical
  have hη : 0 < ε / (2 * Fintype.card σ + 1) := by positivity
  filter_upwards [ILeSqLe.powBoundAux_263 (32 * R.n * T * W.z2A) (64 * R.n ^ 2 * W.z2A)
    (Real.sqrt_nonneg (Fintype.card σ * (T ^ 2 * W.z2A))) hη] with r ⟨δ, hValueNonneg, hδ, he⟩ o k 𝔖 P z Z Z₂ hk hP hg hz h h₂ hc
  obtain ⟨C, mvPolyBound, hC⟩ := UFTopUnif.existsRealZMODCondPiecewise h h₂ _ (fun α => ProbabilityMeasurableId.oneLeExp hP (h.2.1 α) (k α)) hc
  have hLe_2 : (32 * R.n * (r * T) + 64 * R.n ^ 2) * W.z2A ≤ δ ^ 2 := hδ.trans_eq' (by ring)
  have scale : √(Fintype.card σ * ((r * T) ^ 2 * W.z2A)) = √(Fintype.card σ * (T ^ 2 * W.z2A)) * r := by
    rw [← Real.sqrt_sq (r.cast_nonneg (α := ℝ)), ← Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq r.cast_nonneg]
    congr 1
    ring
  rw [← scale] at he
  have left := ILeSqLe.distLeCard_21 W hP hg hz o k (fun s => (hC s).1) (fun α => (mvPolyBound α).1) hk hValueNonneg hLe_2 (by positivity) he
  have right := ILeSqLe.distLeCard_21 W hP hg hz o k (fun s => (hC s).2) (fun α => (mvPolyBound α).2) hk hValueNonneg hLe_2 (by positivity) he
  refine (dist_triangle_right _ _ _).trans ((add_le_add left right).trans ?_)
  calc _ = 2 * Fintype.card σ * (ε / (2 * Fintype.card σ + 1)) * r := by ring
    _ ≤ (2 * Fintype.card σ + 1) * (ε / (2 * Fintype.card σ + 1)) * r := by gcongr; linarith
    _ = ε * r := by field_simp
end LocalGeometry
end APF.Ultralimits
end

/- P.M81763 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.DepthAsymptotics
open AsymptoticsMeasureRealNonneg
variable {R : UFTopUnif} {σ : Type} [Fintype σ]
/-- 取对数定义sqrtBd。 -/
noncomputable def sqrtBd (R : UFTopUnif) (z : σ → ℕ → ℝ) : Set (ℕ → ℝ) :=
  Set.range fun p : σ × ℕ => fun i => z p.1 i + p.2 * Real.log (2 * R.J i ^ 2 * R.P₀ i)
omit [Fintype σ] in
/-- 由定义得TowerConstsAux。 -/
theorem towerConstantsSqrtBound (z : σ → ℕ → ℝ) (α : σ) : LocalGeometry.TowerConstsAux R (sqrtBd R z) (z α) := fun k => ⟨(α, k), rfl⟩
/-- 要求距离的上界。 -/
def DerMid (W : LocalGeometry R) (Z : σ → smVarieties) (z : σ → ℕ → ℝ) (k : σ → ℕ) (a : σ × Fin R.n → ℝ≥0) (e : ℝ) : Prop :=
  ∀ (P : ℕ → ℕ) (Z₂ : σ → smVarieties), (∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.subA i) → W.ValH (sqrtBd R z) P →
    R.LocMeasureCond_2 Z₂ z → (∀ α, R.RealZMODCond (fun i => P i ^ k α) (Z α) (Z₂ α)) →
    dist (W.ν (.fin P) (W.K Z a)) (W.ν (.fin P) (W.K Z₂ a)) ≤ e
/-- 沿滤子验证所需的H存在。 -/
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
/-- 改写后证明所需的p存在。 -/
theorem mvPId10 (W : LocalGeometry R) {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) {k : σ → ℕ} {a : σ × Fin R.n → ℝ≥0}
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
/-- 由hIcoInclusion推出所需的u存在。 -/
theorem unionEqNumberField {a' b c : ℕ → ℕ} (W : DistGtValRingFilterDepth R a' b c) {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) {k : σ → ℕ}
    {a : σ × Fin R.n → ℝ≥0} {e : ℝ} (st : DerMid W.toLocalGeometry Z z k a e) (hk : ∀ α, 0 < k α) (m : ℕ) {w : ℝ}
    (hw : 0 < w) (ht : ∀ α, m * (k α * w) < R.logLeRk2 (z α)) :
    ∃ (u : Fin m → ℕ → ℕ) (pt : ∀ β, W.B (.fin (u β))), (∀ β, (valSr.fin (u β)).SrLam R ∧ (valSr.fin (u β)).depth R = w) ∧
      (∀ i, Pairwise fun β β' => Nat.Coprime (u β i) (u β' i)) ∧ (∀ β i, Squarefree (u β i)) ∧
      (∃ H : Fin m → Set ProjVarsAux, UFTopUnif.ProjectiveVarietiesPairwiseCond H ∧ ∀ β, ∀ g ∈ H β, g • pt β = pt β) ∧
      ∀ β, dist (pt β) (W.ν _ (W.K Z a)) ≤ e := by
  obtain ⟨𝒢, hIcoInclusion, hDepGtEq, hgood⟩ := W.good (sqrtBd R z) (Set.countable_range _)
  obtain ⟨Ps, hPs, hdisj, -, hTendstoGtLog⟩ :=
    R.pairwiseGtDisjoint_2 𝒢 hIcoInclusion hDepGtEq 1 (UFTopUnif.cGt 1) (fun _ => one_pos) m hw
  have prime : ∀ β i, ∀ P ∈ Ps β i, P.Prime := fun β i P hP => (Finset.mem_filter.1 (hIcoInclusion i (hPs β i hP))).2
  have hcop : ∀ i, Pairwise fun β β' => Nat.Coprime (∏ P ∈ Ps β i, P) (∏ P ∈ Ps β' i, P) := fun i β β' h =>
    Nat.Coprime.prod_left fun P hP => Nat.Coprime.prod_right fun P' hP' =>
      (Nat.coprime_primes (prime β i P hP) (prime β' i P' hP')).2 ((hdisj i h).forall_ne_finset hP hP')
  obtain ⟨H, hH, hcongrA⟩ := mulLeCard2 h (u := fun β i => ∏ P ∈ Ps β i, P)
    (fun β i => Finset.prod_pos fun P hP => (prime β i P hP).pos) hw hTendstoGtLog hcop hk ht
  have point := fun β => (hH.projectiveVarietiesEq β).elim fun G hG => (mvPId10 W.toLocalGeometry h st
    (fun i => (hPs β i).trans (hIcoInclusion i)) (fun P hP => hgood P (hP.mono fun i hi => hPs β i hi))
    (finAux_6 hw (hTendstoGtLog β)) G fun g hg α => hcongrA β g (hG ▸ hg) α).imp fun p hp =>
      And.intro (fun g (hg : g ∈ H β) => hp.1 g (by rwa [← hG] at hg)) hp.2
  choose pt fix opTgt using point
  refine ⟨fun β i => ∏ P ∈ Ps β i, P, pt, fun β => ⟨finAux_6 hw (hTendstoGtLog β), UFTopUnif.limsupReal (hTendstoGtLog β)⟩, hcop,
    fun β i => ?_, ⟨H, hH, fix⟩, opTgt⟩
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun P hP P' hP' h => ?_)
    fun P hP => (prime β i P hP).squarefree
  exact Nat.coprime_iff_isRelPrime.1 ((Nat.coprime_primes (prime β i P hP) (prime β i P' hP')).2 h)
end APF.Ultralimits.DepthAsymptotics
end

/- P.M96906 -/
/- 沿超滤取极限，比较归一化量及相关条件。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
namespace APF.Ultralimits.DepthAsymptotics
open AsymptoticsMeasureRealNonneg
variable {R : UFTopUnif} {σ : Type} [Fintype σ]
/-- 改写后证明所需的C存在。 -/
theorem distBd82 (W : LocalGeometry R) {Z : σ → smVarieties} (h : LocalGeometry.GradedFam R Z) :
    ∃ C : ℝ, ∀ a a' : σ × Fin R.n → ℝ≥0, (∀ p, |(a p : ℝ) - a' p| ≤ 1) → dist (W.K Z a) (W.K Z a') ≤ C := by
  refine ⟨√(∑ _α : σ, ∑ j : Fin R.n, ∑ j' : Fin R.n, (min (j : ℕ) j' + 1) * W.κ), fun a a' ha => ?_⟩
  refine Real.le_sqrt_of_sq_le ?_
  rw [W.distEqMin h]
  refine Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => ?_
  refine mul_le_of_le_one_left (mul_nonneg (by positivity) W.hValuePos_7.le) ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha _)).trans (ha _)
omit [Fintype σ] in
/-- 由线性关系推出乘积至多为一。 -/
theorem elimSmulApply (o : σ → Fin R.n) (t : σ → ℝ≥0) (r : ℕ) (p : σ × Fin R.n) :
    |(elimAux_19 o (fun α => (⌊(r : ℝ) * t α⌋₊ : ℝ≥0)) p : ℝ) - ((r : ℝ≥0) • elimAux_19 o t) p| ≤ 1 := by
  simp only [elimAux_19, elim7, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · push_cast
    have h₁ := Nat.floor_le (show (0 : ℝ) ≤ r * t p.1 by positivity)
    have h₂ := Nat.lt_floor_add_one ((r : ℝ) * t p.1)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · simp
/-- 改写后证明所需的r存在。 -/
theorem distStrictBd (W : LocalGeometry R) {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0}
    (ht : ∀ α, 0 < t α) {e : ℝ} (he : 0 < e) :
    ∃ (r : ℕ) (k : σ → ℕ), 0 < r ∧ (∀ α, 0 < k α ∧ (k α : ℝ) ≤ r * t α) ∧
      DerMid W Z z k (elimAux_19 o fun α => k α) (e * r) ∧
      dist (W.K Z (elimAux_19 o fun α => k α)) ((r : ℝ≥0) • W.K Z (elimAux_19 o t)) ≤ e * r := by
  have evalEqZero_3 := LocalGeometry.GradedFam.famAux_2 h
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
/-- 清分母后证明所需的τ存在。 -/
theorem tNeZMod {a b c : ℕ → ℕ} (W : DistGtValRingFilterDepth R a b c) {Z : σ → smVarieties} {z} (h : R.LocMeasureCond_2 Z z)
    (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.logLeRk2 (z α)) {e v : ℝ} (he : 0 < e) (hvAux : 0 < v) :
    ∃ τ : W.toLocalGeometry.CharZeroInj, τ.m * v ≤ 1 ∧ τ.𝔞 = v * (radius (W.K Z (elimAux_19 o t)) + 2 * e) ∧
      ∀ x, cPair x (W.K Z (elimAux_19 o t)) - (v * radius (W.K Z (elimAux_19 o t)) + 2 * e) * radius x ≤ τ.mvP4 x := by
  set ω := W.K Z (elimAux_19 o t)
  obtain ⟨r, k, hr, hk, st, close⟩ := distStrictBd W.toLocalGeometry h o (fun α => (ht α).1) he
  obtain ⟨m, hm, hm'⟩ := expBound_23 one_pos hvAux
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have hkjA : ∀ α, m * (k α * (v / r)) < R.logLeRk2 (z α) := fun α => by
    have hα : (0 : ℝ) < t α := (ht α).1
    calc m * (k α * (v / r)) ≤ m * (r * t α * (v / r)) := by gcongr; exact (hk α).2
      _ = m * v * t α := by field_simp
      _ < 1 * t α := by gcongr
      _ ≤ R.logLeRk2 (z α) := (one_mul _).trans_le (ht α).2
  obtain ⟨u, pt, ok, isRelBind, squarefreePull, fixed, opTgt⟩ := unionEqNumberField W h st (fun α => (hk α).1) m (div_pos hvAux hr') hkjA
  have valuationIff_2 : ∀ β, dist (pt β) (W.ν _ ((r : ℝ≥0) • ω)) ≤ r * (2 * e) := fun β => by
    have := (dist_triangle _ _ _).trans (add_le_add (opTgt β) ((W.hDistBound _ _ _ (ok β).1).trans close))
    linarith
  have hValBd : ∀ β, (valSr.fin (u β)).depth R * dist (pt β) (W.ν _ 0) ≤ v * (radius ω + 2 * e) := fun β => by
    have h₁ := distLeAdd_21 W.toLocalGeometry (ok β).1 _ _ (valuationIff_2 β)
    rw [(ok β).2, div_mul_eq_mul_div, div_le_iff₀ hr', mul_assoc]
    refine mul_le_mul_of_nonneg_left (h₁.trans_eq ?_) hvAux.le
    rw [NNReal.coe_natCast, ← mul_add, mul_comm]
  refine ⟨⟨m, u, pt, fun β => (ok β).1, fun β β' h => Eventually.of_forall fun i => isRelBind i h, squarefreePull, fixed, _, hValBd⟩,
    hm.le, rfl, fun x => ?_⟩
  have one : ∀ β, v * (cPair x ω - 2 * e * radius x) ≤ (valSr.fin (u β)).depth R * W.limTop _ x (pt β) := fun β => by
    rw [(ok β).2]
    refine le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_left (matrixBound_96 W.toLocalGeometry (ok β).1 x _ _ (valuationIff_2 β)) (div_pos hvAux hr').le)
    rw [NNReal.coe_natCast]
    field_simp
  have total := Finset.sum_le_sum fun β (_ : β ∈ Finset.univ) => one β
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc, mul_sub] at total
  refine le_trans ?_ total
  have round : (1 - m * v) * cPair x ω ≤ v * (radius x * radius ω) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul (abs_le.2 ⟨by linarith, by linarith⟩) (MetricCone.matLeMul x ω) (abs_nonneg _) hvAux.le
  have tail : m * v * (2 * e * radius x) ≤ 2 * e * radius x :=
    mul_le_of_le_one_left (mul_nonneg (by positivity) dist_nonneg) hm.le
  linarith
/-- 化简后证明所需的v存在。 -/
theorem powPos_3 (M A : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ v : ℝ, 0 < v ∧ v * M ≤ ε ∧ A * v ^ (1 / 4 : ℝ) ≤ ε := by
  have h₁ : Tendsto (fun v : ℝ => v * M) (𝓝 0) (𝓝 0) :=
    (by fun_prop : Continuous fun v : ℝ => v * M).tendsto' 0 0 (by simp)
  have h₂ : Tendsto (fun v : ℝ => A * v ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 0) :=
    (by fun_prop (disch := norm_num) : Continuous fun v : ℝ => A * v ^ (1 / 4 : ℝ)).tendsto' 0 0 (by simp)
  have h := ((h₁.eventually_le_const hε).and (h₂.eventually_le_const hε)).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact (eventually_mem_nhdsWithin.and h).exists
/-- 改写后证明幂的上界。 -/
theorem powBoundAux_174 {m v : ℝ} (hm : 0 ≤ m) (hvAux : 0 < v) (h : m * v ≤ 1) : m ^ (3 / 4 : ℝ) * v ≤ v ^ (1 / 4 : ℝ) := by
  have split : v = v ^ (3 / 4 : ℝ) * v ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hvAux]
    norm_num
  conv_lhs => rw [split, ← mul_assoc, ← Real.mul_rpow hm hvAux.le]
  exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one (by positivity) h (by norm_num))
end APF.Ultralimits.DepthAsymptotics
end
