import Conjectures.Goldbach.AlreadSlopeTwo.ImageDefectEstimates4

/-
原证明由 Levent Alpöge、匿名合作者及 Claude 完成。Andrew V. Sutherland 整理可读版。
原始证明 Copyright 2026 Levent Alpöge
可读版 Copyright 2026 Andrew V. Sutherland
SPDX-License-Identifier: Apache-2.0
本移植版重新组织第二项目的依赖，适配 4.36.0 并增补中文说明。
来源 https://github.com/AndrewVSutherland/alpoge-anon-claude
许可全文 https://www.apache.org/licenses/LICENSE-2.0
署名声明 https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/main/NOTICE
原件与可读版按原样提供，不附任何明示或暗示的担保。Mathlib 另按 Apache 2.0 授权。
-/

/-! 跟踪坐标变化时的高度和相依关系，验证从剩余域向数域转移估计所需的条件。 逐层提升数域上的相依关系，以坐标和系数的大小控制高度转移的误差。 从相依矩阵的一层提升到下一层，核对移位和坐标扩张所需的界。 -/

section -- P.M32780
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
namespace DepOrderReductionHypothesesCond
/-- 用线性估计证明 a / c ≤ ε。 -/ theorem divLeIffLe_2 {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : a ≤ b)
    (hε : 3 * b ≤ ε * c) : a / c ≤ ε := (div_le_iff₀ hc).2 (by linarith)
/-- 用线性估计证明 -ε ≤ a / c。 -/ theorem leDivIffLe {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : -b ≤ a)
    (hε : 3 * b ≤ ε * c) : -ε ≤ a / c := (le_div_iff₀ hc).2 (by linarith)
/-- 用线性估计证明 a / c ≤ ε。 -/ theorem divLeIffLe {a b J c ε : ℝ} (hc : 0 < c) (h : a ≤ 3 * b * J)
    (hε : 3 * (b * J) ≤ ε * c) : a / c ≤ ε := (div_le_iff₀ hc).2 (by linarith)
/-- 改写后证明 a / c ≤ b / c + b' / c。 -/ theorem addBound_441 {a b b' c : ℝ} (hc : 0 < c) (h : a ≤ b + b') :
    a / c ≤ b / c + b' / c := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hc.le
/-- 改写后证明 a / c ≤ b / c + b' / c + i / c。 -/ theorem addBound_320 {a b b' i c : ℝ} (hc : 0 < c) (h : a ≤ b + b' + i) :
    a / c ≤ b / c + b' / c + i / c := by
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hc.le
/-- 给出 p₁ / c + p₂ / c + i / c 的上界。 -/ theorem addBound_421 {p₁ p₂ i p₃ p₄ c ε : ℝ} (hc : 0 < c) (h : p₁ + p₂ + i ≤ p₃ + p₄ + 4)
    (hε : 4 ≤ ε * c) : p₁ / c + p₂ / c + i / c ≤ p₃ / c + p₄ / c + ε := by
  have h4 : 4 / c ≤ ε := (div_le_iff₀ hc).2 hε
  have h2 := div_le_div_of_nonneg_right h hc.le
  rw [add_div, add_div, add_div, add_div] at h2
  linarith
/-- 清除分母后证明 l / (σ * J) ≤ lm / J * g * r。 -/ theorem mulBoundAux_381 {l lm g r σ J : ℝ} (hσ : 0 < σ) (hJA : 0 < J) (h : l ≤ lm * (g * σ) * r) :
    l / (σ * J) ≤ lm / J * g * r := by
  rw [div_le_iff₀ (mul_pos hσ hJA)]
  refine h.trans (le_of_eq ?_)
  field_simp
/-- 给出 (0 - Γ) * X 的上界。 -/ theorem mulLeAdd_78 {Γ X io Ψ₁ matrixMvPoly_41 e σ J ε : ℝ} (hσ : 0 < σ) (hJA : 0 < J) (inl59 : 0 ≤ io)
    (hL : io ≤ Γ * σ * J * X - Ψ₁ - matrixMvPoly_41 + e) (he : e ≤ ε * (σ * J)) : (0 - Γ) * X ≤ 0 - Ψ₁ / (σ * J) - matrixMvPoly_41 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ hJA
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((0 - Γ) * X) = -(Γ * σ * J * X) := by ring
  have eRImpl : σ * J * (0 - Ψ₁ / (σ * J) - matrixMvPoly_41 / (σ * J) + ε) = -Ψ₁ - matrixMvPoly_41 + ε * (σ * J) := by
    field_simp
    ring
  rw [eL, eRImpl]
  linarith
/-- 给出 (submodCompletionLen / J * g - Γ) * X 的上界。 -/
theorem mulLeLen {submodCompletionLen g σ J smCompletion real18 hMem_40 len io X Γ Ψ₁ matrixMvPoly_41 e e' ε : ℝ} (hσ : 0 < σ) (hJA : 0 < J)
    (hClBallMem : 0 ≤ X) (hX1 : X ≤ 1) (hValueNonneg_33 : 0 ≤ submodCompletionLen) (hG : 0 ≤ smCompletion) (hValueNonneg_30 : 0 ≤ real18) (hx : g * σ ≤ smCompletion + 1)
    (hsh : smCompletion * (submodCompletionLen - real18) ≤ hMem_40) (hix : hMem_40 * X - len ≤ io) (hL : io ≤ Γ * σ * J * X - Ψ₁ - matrixMvPoly_41 + e)
    (hPowLeJ_5 : smCompletion * real18 + submodCompletionLen ≤ e') (hErrBd : e + e' ≤ ε * (σ * J)) :
    (submodCompletionLen / J * g - Γ) * X ≤ len / (σ * J) - Ψ₁ / (σ * J) - matrixMvPoly_41 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ hJA
  have h1 : submodCompletionLen * (g * σ) * X ≤ submodCompletionLen * (smCompletion + 1) * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hValueNonneg_33) hClBallMem
  have h2 : smCompletion * (submodCompletionLen - real18) * X ≤ hMem_40 * X := mul_le_mul_of_nonneg_right hsh hClBallMem
  have h3 : (smCompletion * real18 + submodCompletionLen) * X ≤ smCompletion * real18 + submodCompletionLen :=
    mul_le_of_le_one_right (add_nonneg (mul_nonneg hG hValueNonneg_30) hValueNonneg_33) hX1
  have e1 : submodCompletionLen * (smCompletion + 1) * X = smCompletion * (submodCompletionLen - real18) * X + (smCompletion * real18 + submodCompletionLen) * X := by ring
  have key : submodCompletionLen * (g * σ) * X - Γ * σ * J * X ≤ len - Ψ₁ - matrixMvPoly_41 + ε * (σ * J) := by linarith
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((submodCompletionLen / J * g - Γ) * X) = submodCompletionLen * (g * σ) * X - Γ * σ * J * X := by field_simp
  have eRImpl : σ * J * (len / (σ * J) - Ψ₁ / (σ * J) - matrixMvPoly_41 / (σ * J) + ε) = len - Ψ₁ - matrixMvPoly_41 + ε * (σ * J) := by field_simp
  rw [eL, eRImpl]
  exact key
section NumHt
variable {A : SmMask} {n : ℕ} {K : RealDep A n}
/-- 用线性估计证明 K.erA 2 / K.sig ≤ 2 / (K.Q : ℝ) ^ 2。 -/ theorem sigLePow (h : K.LamLowDepData) : K.erA 2 / K.sig ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.lamLeSig.1
  have hl := h.lamStrictBd
  have hQ := h.powBd2 2
  have e : K.erA 2 * (K.Q : ℝ) ^ 2 = K.lam := by
    rw [RealDep.LamLowDepData.lamEq_4]
    exact div_mul_cancel₀ _ hQ.ne'
  rw [div_le_div_iff₀ h.sigPosAux hQ, e]
  linarith
/-- 逐步推得 4 / (K.sig * K.J) ≤ 2 / (K.Q : ℝ) ^ 2。 -/ theorem sigLePow_2 (h : K.LamLowDepData) : 4 / (K.sig * K.J) ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.lamLeSig.1
  have hl := h.lamBound_3
  have hQ := h.powBd2 2
  have hJA : 100 * (K.Q : ℝ) ^ 2 ≤ K.J := (h.powLeF (by norm_num : 2 < 60)).trans h.hJBound
  have hσ : (1 / 2 : ℝ) ≤ K.sig := by linarith
  have hSigEqMulLeMulOfNonnegRight : 1 / 2 * K.J ≤ K.sig * K.J := mul_le_mul_of_nonneg_right hσ h.valuePos_3.le
  rw [div_le_div_iff₀ (mul_pos h.sigPosAux h.valuePos_3) hQ]
  linarith
/-- 给出 3 * (2 / (K.Q : ℝ) ^ 2) 的上界。 -/ theorem powBoundAux_719 {m : ℕ} (h : K.LamLowDepData) (hQ : K.Q = 100 * m ^ 3) :
    3 * (2 / (K.Q : ℝ) ^ 2) ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := h.hLe_4
      rw [hQ, h0] at this
      norm_num at this
    · exact h0
  have negYAux : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
  have h6Aux : (0 : ℝ) < (m : ℝ) ^ 6 := by positivity
  have e : (100 * (m : ℝ) ^ 3) ^ 2 = 10000 * (m : ℝ) ^ 6 := by ring
  rw [negYAux, e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  linarith
/-- 用线性估计证明乘方的比较关系。 -/ theorem mulLeSig {m : ℕ} (h : K.LamLowDepData) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.erA 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) ∧ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
  have a1 := sigLePow h
  have a2 := sigLePow_2 h
  have a3 := powBoundAux_719 h hQ
  have hσ := h.sigPosAux
  have hJA := h.valuePos_3
  have hc : 0 < K.sig * K.J := mul_pos hσ hJA
  have h2 : (0 : ℝ) ≤ 2 / (K.Q : ℝ) ^ 2 := by positivity
  constructor
  · have b1A : K.erA 2 ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig := (div_le_iff₀ hσ).1 a1
    have b2A : K.erA 2 * K.J ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig * K.J := mul_le_mul_of_nonneg_right b1A hJA.le
    have b3A : 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := mul_le_mul_of_nonneg_right a3 hc.le
    have e : 3 * (2 / (K.Q : ℝ) ^ 2 * K.sig * K.J) = 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) := by
      ring
    linarith
  · have b1A : 4 ≤ 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) := (div_le_iff₀ hc).1 a2
    have b2A : 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := mul_le_mul_of_nonneg_right (by linarith) hc.le
    linarith
/-- 给出 K.Q * K.sig * K.S.real18 + K.J / 2 的上界。 -/ theorem sigLeMul (h : K.LamLowDepData) : K.Q * K.sig * K.S.real18 + K.J / 2 ≤ 2 * (K.erA 2 * K.J) := by
  have hσ : K.sig ≤ K.lam := by linarith [h.lamLeSig.2, h.lamStrictBd]
  have hValueNonneg_30 := h.logDetEqMax.2.1
  have hPowEq_727 : K.S.real18 ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [h.logDetEqMax.1, h.logDetEqMax.2.2.1]
  have hQ := h.starPos
  have a1 : K.Q * K.sig * K.S.real18 ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hσ hQ.le) hPowEq_727 hValueNonneg_30 (mul_nonneg hQ.le h.lamStrictBd.le)
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.Q * K.erA 60 * K.J := by
    rw [RealDep.LamLowDepData.lamEq_4]
    ring
  have a2 : K.Q * K.erA 60 = K.erA 59 := h.addEq_58 59
  have a3 : K.erA 59 ≤ K.erA 2 := h.powLeLeOneInvPosLe (by norm_num)
  have a4A : 1 ≤ K.erA 2 := h.oneBound_7 (by norm_num)
  have hJA := h.valuePos_3
  have ackBd2 : K.erA 59 * K.J ≤ K.erA 2 * K.J := mul_le_mul_of_nonneg_right a3 hJA.le
  have ackBd3 : K.J ≤ K.erA 2 * K.J := le_mul_of_one_le_left hJA.le a4A
  rw [e, a2] at a1
  linarith
end NumHt
section CMProps
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}
/-- 证明 A.SubBotBotCases (V.val x)。 -/ theorem finAux_14 (V : a.DepSubMembershipFinDepData) (x : G.DepTight dep (ι → K.C → ℤ)) : A.SubBotBotCases (V.val x) :=
  SmMask.actApp _ ((V.fin _ _).2 _)
/-- 用归纳法证明 A.SubBotBotCases (x.eval f)。 -/ theorem evalLeLevel {α : Type} {f : α → A.M.Sub Unit} (hf : ∀ i, A.SubBotBotCases (f i)) (x : sm6 α) :
    A.SubBotBotCases (x.eval f) := by
  induction x with
  | atom i => exact hf i
  | sup x y ih ih' => exact SmMask.smsSup ih ih'
  | inf x y ih ih' => exact SmMask.smsInf ih ih'
/-- 用线性估计证明 0 ≤ RLat.rel S S' 等条件。 -/ theorem relNonneg_2 (S S' : A.M.Sub Unit) : 0 ≤ RLat.rel S S' ∧ RLat.rel S S' ≤ 1 := by
  have h1 : RLat.val (S ⊓ S') ≤ RLat.val S := RLat.strict.monotone inf_le_left
  have h2 : RLat.val S ≤ RLat.val (⊤ : A.M.Sub Unit) := RLat.strict.monotone le_top
  have h3 : RLat.val (⊥ : A.M.Sub Unit) ≤ RLat.val (S ⊓ S') := RLat.strict.monotone bot_le
  have h4 : RLat.val (⊥ : A.M.Sub Unit) = 0 := CRL.val_bot
  have h5 : RLat.val (⊤ : A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  unfold RLat.rel
  constructor <;> linarith
end CMProps
section FinRules
variable {A : SmMask} {T : FinRules} {K : RealDep A T.n} {a : DepPrimesMatrixDepData K T.dep T.τ} (c : T.V → T.ι → K.C → ℤ)
/-- 给出 depAux_129 的逐点定义。 -/ def depAux_129 (x : E.AtomRulesTh.RelativeAt T) : G.DepTight T.dep (T.ι → K.C → ℤ) :=
  G.DepTight.map (fun v : E.AtomRulesTh.Pt T => c v.1) x
/-- 以 o.elim 0 c 定义此量。 -/ def elimAux_102 (o : Option T.V) : T.ι → K.C → ℤ := o.elim 0 c
variable {c}
/-- 证明A.SubBotBotCases的等式。 -/ theorem evalGtDep (V : a.DepSubMembershipFinDepData) (x : sm6 (E.AtomRulesTh.RelativeAt T)) :
    A.SubBotBotCases (x.eval fun b => V.val (depAux_129 c b)) := evalLeLevel (fun _ => finAux_14 V _) x
/-- 求出 depAux_129 c ⟨0, s, t, β⟩ 的等价表达式。 -/ theorem depEq_99 (hz : c T.o = 0) (s t : InrD T.dep → ℝ≥0) (β : ℝ) :
    depAux_129 c ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ := congrArg (fun z => (⟨z, s, t, β⟩ : G.DepTight T.dep (T.ι → K.C → ℤ))) hz
/-- 改写后证明和的归属条件。 -/ theorem depEqSubmatrixEq (hz : c T.o = 0) (s : PPM.UFRep) (ϖ : T.ι) (g θ : ℝ) :
    depAux_129 c (G.UFRep.opTgt T.dep s (0 : E.AtomRulesTh.Pt T) {ϖ} (g + θ)) = ⟨0, fun β => if G.InrD.submatId β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
        G.sgEval T.dep {ϖ} * s.A - θ * s.N - g * s.N⟩ := by
  change (⟨c T.o, fun β => if G.InrD.submatId β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
      G.sgEval T.dep {ϖ} * s.A - (g + θ) * s.N⟩ : G.DepTight T.dep (T.ι → K.C → ℤ)) = _
  rw [hz]
  congr 1
  ring
/-- 证明o的比较关系。 -/ theorem elimAux_101 (hadm : ∀ v, a.IntLog (c v)) : ∀ o, a.IntLog (elimAux_102 c o)
  | none => fun l I => by
    change |(((0 : T.ι → K.C → ℤ) l I : ℤ) : ℝ)| ≤ _
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  | some v => hadm v
/-- 证明 a.SrLam (depAux_129 c b)。 -/ theorem depAux_100 {m : ℕ} (hadm : ∀ v, a.IntLog (c v)) {b : E.AtomRulesTh.RelativeAt T}
    (hb : E.AtomRulesTh.RelativeAt.SrLam T m b) : a.SrLam (depAux_129 c b) := And.intro (hadm _) (And.intro hb.1 hb.2.1)
/-- 证明 (x.map (depAux_129 c)).ForAllA a.SrLam。 -/ theorem depForAllData_2 {m : ℕ} (hadm : ∀ v, a.IntLog (c v)) {x : sm6 (E.AtomRulesTh.RelativeAt T)}
    (hx : x.ForAllA (E.AtomRulesTh.RelativeAt.SrLam T m)) : (x.map (depAux_129 c)).ForAllA a.SrLam :=
  sm6.ForAllA.accCard (q' := a.SrLam) (g := fun b => sm6.atom (depAux_129 c b))
    (fun _ hb => depAux_100 hadm hb) hx
/-- 证明o的比较关系。 -/ theorem relativeInequalityAtEqElim {m : ℕ} (hz : c T.o = 0) (finsuppSingle_53 : ∀ v ∈ T.small, ExpLogCond_2 K a.q a.PrimrecConstCond (c v)) :
    ∀ (o : Option T.V) (b : E.AtomRulesTh.RelativeAt T), E.AtomRulesTh.RelativeAt.SrLam T m b → E.AtomRulesTh.RelativeAt.relativeAt2 T o b →
      (depAux_129 c b).y = elimAux_102 c o ∨ ((depAux_129 c b).y = 0 ∧ (depAux_129 c b).s ≤ (depAux_129 c b).t) ∨
        (elimAux_102 c o = 0 ∧ ExpLogCond_2 K a.q a.PrimrecConstCond (depAux_129 c b).y)
  | none, _, hb, hf => Or.inr (Or.inr ⟨rfl, finsuppSingle_53 _ (hb.2.2.2 hf)⟩)
  | some v, b, _, hf => by
    rcases (hf : b.y = (v, true) ∨ E.AtomRulesTh.RelativeAt.DistH T b) with h | ⟨h0, hst⟩
    · left
      change c b.y.1 = c v
      rw [h]
    · right
      left
      refine ⟨?_, hst⟩
      change c b.y.1 = 0
      rw [h0]
      exact hz
/-- 逐步推得 saMvP2 (x.map (depAux_129 c)) ≤ K.Q。 -/ theorem depBound_20 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x : sm6 (E.AtomRulesTh.RelativeAt T)}
    (hw : saMvP2 x ≤ 35 * m ^ 3) : saMvP2 (x.map (depAux_129 c)) ≤ K.Q := by
  rw [PPM.WittGeo.atomSupEq, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))
/-- 以 K.Q 为上界。 -/ theorem depBound_21 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x x' : sm6 (E.AtomRulesTh.RelativeAt T)}
    (hw : saMvP2 x + saMvP2 x' ≤ 35 * m ^ 3) : saMvP2 (x.map (depAux_129 c)) + saMvP2 (x'.map (depAux_129 c)) ≤ K.Q := by
  rw [PPM.WittGeo.atomSupEq, PPM.WittGeo.atomSupEq, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))
end FinRules
section primeAlgNumbers
variable {A : SmMask} {T : FinRules} {K : RealDep A T.n} {a : DepPrimesMatrixDepData K T.dep T.τ} {Q' : ℕ} {M : A.psIdl}
  {y : T.V → T.ι → A.psIdl} {e : T.V → T.ι → ℕ}
/-- 以 ⌊f.g * s.N * K.sig⌋₊ 定义此量。 -/ def sigAux_7 (s : PPM.UFRep) (K : RealDep A T.n) (f : Arithmetic.MatAct T.ι T.V) : ℕ := ⌊f.g * s.N * K.sig⌋₊
/-- 以 y r.z f.ϖ ^ sigAux_7 s K f 定义此量。 -/ def sigAux_6 (y : T.V → T.ι → A.psIdl) (s : PPM.UFRep) (K : RealDep A T.n) (r : Arithmetic.SmRules T.ι T.V)
    (f : Arithmetic.MatAct T.ι T.V) : A.psIdl := y r.z f.ϖ ^ sigAux_7 s K f
/-- 证明 y r.z f.ϖ ∣ M。 -/ theorem mDivisibility_7 (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules)
    {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ∣ M := ((hvAux.mvPIffVal r hr) f hf).1
/-- 证明 y r.z f.ϖ 非零。 -/ theorem valueNeZero_570 (hM : M ≠ 0) (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) {r : Arithmetic.SmRules T.ι T.V}
    (hr : r ∈ T.rules) {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ≠ 0 := fun h =>
  hM (zero_dvd_iff.1 (h ▸ mDivisibility_7 hvAux hr hf))
/-- 证明 sigAux_6 y s K r f 非零。 -/ theorem sigNeZero {s : PPM.UFRep} (hM : M ≠ 0) (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e)
    {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules) {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) : sigAux_6 y s K r f ≠ 0 :=
  pow_ne_zero _ (valueNeZero_570 hM hvAux hr hf)
/-- 用线性估计证明 logNorm (y r.z f.ϖ) ≤ K.J / 2。 -/
theorem tauMulLeOfLeOneLeftLe {s : PPM.UFRep} {m : ℕ} (hK : K.LamLowDepData) (hT : E.AtomRulesTh.OrderHypotheses T s m)
    (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules)
    {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) : logNorm (y r.z f.ϖ) ≤ K.J / 2 := by
  have h := ((hvAux.mvPIffVal r hr) f hf).2
  have hτ : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hT.tau f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have hJA := hK.valuePos_3
  have h1 : ((T.τ f.ϖ : ℝ) - 1 / T.k) * K.J ≤ K.J := mul_le_of_le_one_left hJA.le (by linarith)
  linarith
/-- 证明 (sigAux_7 s K f : ℝ) ≤ f.g * s.N * K.sig 等条件。 -/ theorem sigBound_2 (s : PPM.UFRep) (K : RealDep A T.n) (f : Arithmetic.MatAct T.ι T.V)
    (h : 0 ≤ f.g * s.N * K.sig) : (sigAux_7 s K f : ℝ) ≤ f.g * s.N * K.sig ∧ f.g * s.N * K.sig ≤ sigAux_7 s K f + 1 :=
  ⟨Nat.floor_le h, (Nat.lt_floor_add_one _).le⟩
variable {m₀ : A.psIdl} {equivFin2 : List T.V} {c : T.V → T.ι → K.C → ℤ}
/-- 逐点验证 c T.o = 0。 -/ theorem valueEqZero_111 (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) (hc : DepAdmDepData a equivFin2 y e m₀ c) : c T.o = 0 :=
  funext fun l => hc.zero T.o l (congrFun hvAux.zero l)
/-- 证明 c r.z l = 0。 -/ theorem valueEqZero_661 (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) (hc : DepAdmDepData a equivFin2 y e m₀ c)
    {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules) : ∀ l, r.ω l ≠ T.τ l → c r.z l = 0 := by
  intro l hl
  rcases hvAux.wt r hr l with h | ⟨-, h0⟩
  · exact absurd h hl
  · exact hc.zero r.z l h0
/-- 改写后证明 K.val (c r.z f.ϖ) ≠ 0 等条件。 -/
theorem mulNeZeroPowNeZeroNe (hM : M ≠ 0) (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) (hc : DepAdmDepData a equivFin2 y e m₀ c)
    {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules) (hz : r.z ∈ equivFin2) {f : Arithmetic.MatAct T.ι T.V}
    (hf : f ∈ r.pl) : K.val (c r.z f.ϖ) ≠ 0 ∧ y r.z f.ϖ ∣ K.val (c r.z f.ϖ) := by
  rw [hc.val r.z hz f.ϖ]
  refine ⟨mul_ne_zero (mul_ne_zero hc.ne.1 (pow_ne_zero _ ?_)) (valueNeZero_570 hM hvAux hr hf), Dvd.intro_left _ rfl⟩
  exact Nat.cast_ne_zero.2 a.q.2.ne_zero
end primeAlgNumbers
section Laws
variable {A : SmMask} {T : FinRules} {K : RealDep A T.n} {a : DepPrimesMatrixDepData K T.dep T.τ} {Q' : ℕ} {M m₀ : A.psIdl}
  {equivFin2 : List T.V} {y : T.V → T.ι → A.psIdl} {e : T.V → T.ι → ℕ} {c : T.V → T.ι → K.C → ℤ}
/-- 逐步推得乘方的比较关系。 -/ theorem sumLeSig (V : a.DepSubMembershipFinDepData) (s : PPM.UFRep) (m : ℕ) (hK : K.LamLowDepData)
    (hT : E.AtomRulesTh.OrderHypotheses T s m) (honeA : RulesCond T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (hsh : NormFinrankDepCond K a.q M)
    (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ equivFin2 ∧ a.IntegralEqLogCond_2 r.ω)
    (hc : DepAdmDepData a equivFin2 y e m₀ c) (sigAux_8 : DepForAllDataCond_3 V) (diffExp : ∀ x : A.psIdl, 0 ≤ logNorm x)
    (hOneBound_44 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q)
    {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules) (x x' : sm6 (E.AtomRulesTh.RelativeAt T))
    (hx : x.ForAllA (E.AtomRulesTh.RelativeAt.SrLam T m)) (hx' : x'.ForAllA (E.AtomRulesTh.RelativeAt.SrLam T m))
    (hw : saMvP2 x + saMvP2 x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (depAux_129 c b)) ≤ V.val (depAux_129 c ⟨0, 0, Pi.single β 1, 0⟩))
    (hCutEqMin : ((x.eval fun b => V.val (depAux_129 c b)) ⊔ (x'.eval fun b => V.val (depAux_129 c b))) ⊓
      V.val (depAux_129 c (G.UFRep.evRange T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (depAux_129 c b))) :
    ((r.pl.map fun f => logNorm (y r.z f.ϖ) / K.J * (f.g * s.N)).sum - r.γ * s.N) *
        RLat.rel (x.eval fun b => V.val (depAux_129 c b)) (x'.eval fun b => V.val (depAux_129 c b)) ≤
      (r.pl.map fun f => A.B.indepCondNorm a.q (sigAux_6 y s K r f) (x.eval fun b => V.val (depAux_129 c b))
          (x'.eval fun b => V.val (depAux_129 c b)) / (K.sig * K.J)).sum - a.matDep2 (c r.z) (x.eval fun b => V.val (depAux_129 c b)) / (K.sig * K.J) -
        a.matDep2 0 (x'.eval fun b => V.val (depAux_129 c b)) / (K.sig * K.J) + 1 / (1200 * (m : ℝ) ^ 6) := by
  have hz := valueEqZero_111 hvAux hc
  have hβ' : ∀ β, (x.map (depAux_129 c)).eval V.val ≤ V.val ⟨0, 0, Pi.single β 1, 0⟩ := by
    intro β
    rw [sm6.eval17, ← depEq_99 hz]
    exact hβ β
  have hEval_5 : ((x.map (depAux_129 c)).eval V.val ⊔ (x'.map (depAux_129 c)).eval V.val) ⊓
      V.val ⟨0, 0, fun β => r.ω (G.InrD.submatId β), r.γ * s.N⟩ ≤ (x'.map (depAux_129 c)).eval V.val := by
    rw [sm6.eval17, sm6.eval17, ← depEq_99 hz]
    exact hCutEqMin
  have hL := sigAux_8 (c r.z) r.ω (r.γ * s.N) (x.map (depAux_129 c)) (x'.map (depAux_129 c)) (hc.adm r.z)
    (hS r hr).2 (hOneBound_44 r hr).1 (valueEqZero_661 hvAux hc hr) (depForAllData_2 hc.adm hx)
    (depForAllData_2 hc.adm hx') (depBound_21 hQ hw) hβ' hEval_5
  rw [sm6.eval17, sm6.eval17] at hL
  have hW := evalGtDep (c := c) V x
  have hW' := evalGtDep (c := c) V x'
  have inl59 := (K.S.bGt.twist.fromColsBound a.q a.Λ _ _ hW hW').1
  have hErrBd := (mulLeSig hK hQ).1
  have torsionPoints_2 := mul_nonneg (hK.valPos4 2).le hK.valuePos_3.le
  have hlen := honeA r hr
  rcases hplAux : r.pl with _ | ⟨f, _ | ⟨f', l⟩⟩
  · simp only [List.map_nil, List.sum_nil]
    exact mulLeAdd_78 hK.sigPosAux hK.valuePos_3 inl59 hL (by linarith)
  · have hf : f ∈ r.pl := by
      rw [hplAux]
      exact List.mem_singleton_self f
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    obtain ⟨-, hg0, hgQImpl⟩ := (hOneBound_44 r hr).2 f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.sigPosAux.le
    obtain ⟨hG1Aux, hG2Aux⟩ := sigBound_2 s K f hx0
    have hG0Aux : (0 : ℝ) ≤ sigAux_7 s K f := Nat.cast_nonneg _
    have hValueNonneg_30 := hK.logDetEqMax.2.1
    have hEDistinct := (hsh _ (sigAux_7 s K f) (mDivisibility_7 hvAux hr hf)).2
    have hix := (K.S.bGt.len.index a.q (sigAux_6 y s K r f) _ _ ⊥
      (sigNeZero hM hvAux hr hf) hW hW').2.2
    have hValueNonneg_33 := tauMulLeOfLeOneLeftLe hK hT hvAux hr hf
    have hGLeLam : (sigAux_7 s K f : ℝ) * K.S.real18 ≤ K.Q * K.sig * K.S.real18 :=
      mul_le_mul_of_nonneg_right (hG1Aux.trans (mul_le_mul_of_nonneg_right hgQImpl hK.sigPosAux.le)) hValueNonneg_30
    have hPowLeJ_5 := sigLeMul hK
    obtain ⟨hClBallMem, hX1⟩ := relNonneg_2 (x.eval fun b => V.val (depAux_129 c b))
      (x'.eval fun b => V.val (depAux_129 c b))
    exact mulLeLen hK.sigPosAux hK.valuePos_3 hClBallMem hX1 (diffExp _) hG0Aux hValueNonneg_30 hG2Aux hEDistinct hix hL
      (e' := 2 * (K.erA 2 * K.J)) (by linarith) (by linarith)
  · rw [hplAux] at hlen
    simp at hlen
/-- 根据条件分段定义 subDep_5。 -/ def subDep_5 (V : a.DepSubMembershipFinDepData) (s : PPM.UFRep) (m : ℕ) (hK : K.LamLowDepData)
    (hT : E.AtomRulesTh.OrderHypotheses T s m) (honeA : RulesCond T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (hsh : NormFinrankDepCond K a.q M)
    (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ equivFin2 ∧ a.IntegralEqLogCond_2 r.ω)
    (hc : DepAdmDepData a equivFin2 y e m₀ c) (htop : DepForAllDataCond_4 V) (depCond_7 : DepCond_12 V) (hcon : DepSigCond V)
    (sigAux_8 : DepForAllDataCond_3 V) (diffExp : ∀ x : A.psIdl, 0 ≤ logNorm x)
    (hOneBound_44 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧ ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) :
    E.AtomRulesTh.RelativeAr T s m (fun v l => logNorm (y v l) / K.J) (35 * m ^ 3)
      (1 / (1200 * (m : ℝ) ^ 6)) where
  𝔏 := A.M.Sub Unit
  val b := V.val (depAux_129 c b)
  Ψ o S := a.matDep2 (elimAux_102 c o) S / (K.sig * K.J)
  io S S' := A.B.boundCondPrimesLog a.q S S' / (K.sig * K.J)
  ixA r f S S' := A.B.indepCondNorm a.q (sigAux_6 y s K r f) S S' / (K.sig * K.J)
  hEvalNonneg x x' := div_nonneg (K.S.bGt.twist.fromColsBound a.q a.Λ _ _ (evalGtDep V x)
      (evalGtDep V x')).1 (mul_pos hK.sigPosAux hK.valuePos_3).le
  finBd2 r hr f hf S S' := by
    have hle := (K.S.bGt.len.le a.q (sigAux_6 y s K r f) S S' (sigNeZero hM hvAux hr hf)).2
    rw [sigAux_6, (hsh _ _ (mDivisibility_7 hvAux hr hf)).1] at hle
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg ((hOneBound_44 r hr).2 f hf).2.1 hK.sigPosAux.le
    refine mulBoundAux_381 hK.sigPosAux hK.valuePos_3
      (hle.trans (mul_le_mul_of_nonneg_right ?_ (relNonneg_2 S S').1))
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (sigBound_2 s K f hx0).1 (diffExp _)
  addBd25 r hr f hf S S' S'' := addBound_441 (mul_pos hK.sigPosAux hK.valuePos_3)
      (K.S.bGt.len.triA a.q _ S S' S'' (sigNeZero hM hvAux hr hf))
  valLeAdd2 r hr f hf x x' S := addBound_320 (mul_pos hK.sigPosAux hK.valuePos_3)
      (K.S.bGt.len.index a.q _ _ _ S (sigNeZero hM hvAux hr hf) (evalGtDep V x)
        (evalGtDep V x')).1
  valLeAdd r hr f hf x x' S := addBound_320 (mul_pos hK.sigPosAux hK.valuePos_3)
      (K.S.bGt.len.index a.q _ _ _ S (sigNeZero hM hvAux hr hf) (evalGtDep V x)
        (evalGtDep V x')).2.1
  top o x hx hw := by
    have h := htop (elimAux_102 c o) (x.map (depAux_129 c)) (elimAux_101 hc.adm o)
      (depForAllData_2 hc.adm hx) (depBound_20 hQ hw)
    rw [sm6.eval17] at h
    exact divLeIffLe_2 (mul_pos hK.sigPosAux hK.valuePos_3)
      (mul_nonneg (hK.valPos4 2).le hK.valuePos_3.le) h (mulLeSig hK hQ).1
  fromColsBound o x x' := addBound_421 (mul_pos hK.sigPosAux hK.valuePos_3)
      (K.S.bGt.twist.fromColsBound a.q (a.mv (elimAux_102 c o) • a.Λ) _ _ (evalGtDep V x)
        (evalGtDep V x')).2 (mulLeSig hK hQ).2
  valuationPrimesMulVecLin o b hb hf := leDivIffLe (mul_pos hK.sigPosAux hK.valuePos_3)
      (mul_nonneg (hK.valPos4 2).le hK.valuePos_3.le)
      (depCond_7 (elimAux_102 c o) (depAux_129 c b) (elimAux_101 hc.adm o) (depAux_100 hc.adm hb)
        (relativeInequalityAtEqElim (valueEqZero_111 hvAux hc) hc.small o b hb hf)) (mulLeSig hK hQ).1
  con r hr f hf := by
    obtain ⟨-, hplAux⟩ := hOneBound_44 r hr
    obtain ⟨hDepPos_3, hg0, hgQImpl⟩ := hplAux f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.sigPosAux.le
    obtain ⟨hNeA, hdvd⟩ := mulNeZeroPowNeZeroNe hM hvAux hc hr (hS r hr).1 hf
    have h := hcon (c r.z) f.ϖ (y r.z f.ϖ) (sigAux_7 s K f) (f.g * s.N)
      (G.sgEval T.dep {f.ϖ} * s.A - r.θ * s.N)
      (fun β => if G.InrD.submatId β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0)
      (hc.adm r.z) hDepPos_3 hNeA hdvd (hsh _ _ (mDivisibility_7 hvAux hr hf)).1 hgQImpl (sigBound_2 s K f hx0).1
      (sigBound_2 s K f hx0).2 (fun β => by simp only [Finset.mem_singleton])
    rw [← depEqSubmatrixEq (valueEqZero_111 hvAux hc) s f.ϖ f.g r.θ] at h
    exact divLeIffLe (mul_pos hK.sigPosAux hK.valuePos_3) h (mulLeSig hK hQ).1
  bLeFinrank r hr x x' hx hx' _ _ hw hβ hCutEqMin := sumLeSig V s m hK hT honeA hQ hM hsh hvAux hS hc sigAux_8 diffExp hOneBound_44 hr x x' hx hx' hw hβ hCutEqMin
end Laws
end DepOrderReductionHypothesesCond
open DepOrderReductionHypothesesCond in
/-- 由 logMax_18 推出 DepCondLiouvilleCond_8。 -/ theorem hshapeEquivFin : DepCondLiouvilleCond_8 := by
  intro logMax_18 hshapeImpl A T K a V s m Q' M m₀ equivFin2 y e c hK hT honeA hQ hM hsh hvAux hS hc htop depCond_7 hcon
    sigAux_8
  obtain ⟨-, -, -, hOneBound_44, -⟩ := hshapeImpl T K s m hT hQ
  exact ⟨subDep_5 V s m hK hT honeA hQ hM hsh hvAux hS hc htop depCond_7 hcon sigAux_8
      (fun x => (logMax_18 x x).1) hOneBound_44, fun x => congrArg RLat.val (sm6.eval17 V.val (depAux_129 c) x).symm⟩
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M57641
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2 atomSupEq)
namespace StdOrderReductionHypothesesCond
/-- 用归纳法证明 x.eval f = x.eval f'。 -/ theorem evalEq_133 {α L : Type} [Lattice L] {f f' : α → L} {q : α → Prop} {x : sm6 α} (hx : x.ForAllA q)
    (h : ∀ i, q i → f i = f' i) : x.eval f = x.eval f' := by
  induction x with
  | atom i => exact h i hx
  | sup x y ih ih' => exact congrArg₂ (· ⊔ ·) (ih hx.1) (ih' hx.2)
  | inf x y ih ih' => exact congrArg₂ (· ⊓ ·) (ih hx.1) (ih' hx.2)
/-- 改写后证明 ((q : ℕ) : WittVectorSubfieldCarrier p) 的可逆性。 -/ theorem isUnitAux_11 {p q : ℕ} [Fact p.Prime] (hq : q.Prime) (hNeA : q ≠ p) :
    IsUnit ((q : ℕ) : WittVectorSubfieldCarrier p) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  rw [← WittVector.constantCoeff_apply, map_natCast]
  intro h
  have h' := (CharP.cast_eq_zero_iff (ResGeo.PFC p) p q).1 h
  exact hNeA ((Nat.prime_dvd_prime_iff_eq Fact.out hq).1 h').symm
end StdOrderReductionHypothesesCond
open StdOrderReductionHypothesesCond in
/-- 逐点验证条件 DepCondLiouvilleCond_7。 -/ theorem congruenceLiouville : DepCondLiouvilleCond_7 := by
  intro liouvilleAux_28 othersAux liouvilleAux_25 hPointRepEq liouvilleAux_22 liouvilleAux_23 liouvilleAux_27 congruence
    liouville reduction liouvilleAux_24 A T K s m Q' hK hT hOne hQ hQ' M hM hlpAux
  have hN : K.LamLowDepData := hK.num
  obtain ⟨hsh, hlen, hcard, -, equivFin2, hEquivFinIff, hHcardEquivFin_2, hHcardEquivFin⟩ := liouvilleAux_28 T K s m hT hQ
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have h := hT.subsetAdjoinInlMem
      rw [h0] at h
      norm_num at h
    · exact h0
  have hMLeIntermediateField : m ≤ K.Q := by
    rw [hQ]
    calc m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
      _ ≤ 100 * m ^ 3 := Nat.le_mul_of_pos_left _ (by norm_num)
  have logAux_165 : logNorm M ≤ K.Q * K.J := hlpAux.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hMLeIntermediateField) hN.valuePos_3.le)
  obtain ⟨a, haM, rulesAux_11⟩ := hPointRepEq K T.dep T.τ hK hsh (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM logAux_165
  refine ⟨a.q, a.q.2, a.le, ?_⟩
  intro y e hy
  obtain ⟨m₀, c, hc⟩ := othersAux T a Q' M equivFin2 y e hK hQ' hEquivFinIff hcard hy
  obtain ⟨V⟩ := liouvilleAux_22 a hK hsh
  have hslAux : ∀ r ∈ T.rules, r.z ∈ equivFin2 ∧ a.IntegralEqLogCond_2 r.ω := fun r hr =>
    ⟨hHcardEquivFin_2 r hr, rulesAux_11 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left⟩
  obtain ⟨L, hL⟩ := liouvilleAux_24 T a V s m Q' M m₀ equivFin2 y e c hN hT hOne hQ hM haM hy hslAux hc
    (liouvilleAux_23 a hN hsh V) (liouvilleAux_27 a hN hsh V) (congruence a hN hsh V) (liouville a hN hsh V)
  refine ⟨L, ?_⟩
  obtain ⟨hw, hsum, -⟩ := Arithmetic.E.UFRep.varArith.unifEqRoot T s m hT
  let g : E.AtomRulesTh.RelativeAt T → G.DepTight T.dep (T.ι → K.C → ℤ) := G.DepTight.map fun v : E.AtomRulesTh.Pt T => c v.1
  have hok : ∀ x ∈ (E.AtomRulesTh.unifEqRoot T s).map (fun x => x.map g), x.ForAllA a.SrLam := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact sm6.ForAllA.accCard (q := fun i => a.SrLam (g i)) (fun i hi => (sm6.atomIff _ _).2 hi)
      ((hw x₀ hx₀).1.mono fun i hi => ⟨hc.adm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have htLeRk : (((E.AtomRulesTh.unifEqRoot T s).map fun x => x.map g).map saMvP2).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (saMvP2 ∘ fun x : sm6 (E.AtomRulesTh.RelativeAt T) => x.map g) = saMvP2 := funext fun x => atomSupEq g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, hPW, realAux_31, hPowBound_76, hSubringGtMvPoly, E', hEImpl, hred⟩ :=
    reduction a hN hsh V ((E.AtomRulesTh.unifEqRoot T s).map fun x => x.map g) M hok htLeRk hM logAux_165 m₀ hc.ne.1
      hc.ne.2
  have hLogBound_46 : IsUnit (((a.q : ℕ) : ℕ) : WittVectorSubfieldCarrier P.1) := isUnitAux_11 a.q.2 fun h => realAux_31 (Subtype.ext h.symm)
  obtain ⟨w, withZeroA, hvalAux⟩ :=
    liouvilleAux_25 K T.dep P E' (fun l => P.2 m₀ * ((a.q : ℕ) : WittVectorSubfieldCarrier P.1) ^ a.PrimrecConstCond l) hPW hEImpl fun l =>
      hSubringGtMvPoly.mul (hLogBound_46.pow _)
  have hσ := hN.lamLeSig
  refine ⟨(P.1 : ℕ), inferInstance, ⟨P.1.2.ne_zero⟩, A.rkBd P, K.S.ζ P.1, K.S.ξ P.1, K.sig, K.S.lam,
    P.2, mat2 T.dep × K.C, inferInstance, inferInstance, E', w, fun h => realAux_31 (Subtype.ext h), hPowBound_76, ?_, hEImpl, withZeroA, ?_, ?_, ?_⟩
  · rw [RealDep.LamLowDepData.sigEq_2]
    exact K.S.cont P hPW
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast hMLeIntermediateField
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.powLeF (i :=   1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.powBd15
    linarith [hσ.1, hN.starPos]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 := pow_le_pow_left₀ hN.sigPosAux.le (by linarith [hσ.2, hN.lamStrictBd]) 3
      _ ≤ _ := (hN.subA P hPW).1
  · intro y' hy' x hx
    have hyz : ∀ v ∈ equivFin2, ∀ l, P.2 m₀ * ((a.q : ℕ) : WittVectorSubfieldCarrier P.1) ^ a.PrimrecConstCond l * y' v l = P.2 (K.val (c v l)) := by
      intro v hvAux l
      rw [hc.val v hvAux l, map_mul, map_mul, map_pow, map_natCast, ← hy' v l, ← pow_sub_mul_pow _ (hc.le v l)]
      ring
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have negYAux : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have realAux_44 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.powBd2 4) (by positivity), negYAux]
      have e4 : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [e4]
      nlinarith [mul_le_mul_of_nonneg_left realAux_44 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    have h1 := hred _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [atomSupEq] at h1
    have h2 : (x.map g).eval (fun i => specialisesElim K i.y i.s i.t (i.β * K.sig) P E') = (x.map (G.DepTight.map fun v : E.AtomRulesTh.Pt T => y' v.1)).eval
          (subAux_29 (K.S.ξ P.1) E' w K.sig) := by
      rw [sm6.eval17, sm6.eval17]
      exact evalEq_133 (hHcardEquivFin x hx) fun i hi => (hvalAux (c i.y.1) (y' i.y.1) i.s i.t i.β
        (hyz i.y.1 hi)).symm
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M18964
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (ZMod2)
open Arithmetic.G (mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2 oneBd17)
namespace DepSubCond
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}
/-- 证明 a.submodAux_47 T U real38 c'。 -/ theorem succPowLePowRightLe (ops : DepSubCond_2) (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) {T : A.M.Sub Unit}
    {U : matrixDep_5 K dep} {ϱ real38 : ℝ} {c c' : ℕ} (h : a.submodAux_47 T U ϱ c) (hLamBd3 : ϱ ≤ real38) (hc : c ≤ c') : a.submodAux_47 T U real38 c' :=
  (ops a hN hS T T U U ϱ real38 c c' h).1 hLamBd3 hc
/-- 用归纳法证明乘方的等式。 -/ theorem evalGt_27 (ops : DepSubCond_2) (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) {α : Type}
    (f : α → A.M.Sub Unit) (U : α → matrixDep_5 K dep) (ϱ : ℝ) (c : ℕ) (x : sm6 α)
    (hx : x.ForAllA fun i => a.submodAux_47 (f i) (U i) ϱ c) (hc : saMvP2 x * (c + 1) ≤ K.Q ^ 9) : a.submodAux_47 (x.eval f) (fun P E => x.eval fun i => U i P E)
      (saMvP2 x * ϱ + ((saMvP2 x : ℝ) - 1) * (1 / (K.Q : ℝ) ^ 60)) (saMvP2 x * (c + 1) - 1) := by
  induction x with
  | atom i => exact succPowLePowRightLe ops hN hS hx (by simp [saMvP2]) (by simp [saMvP2])
  | sup x y ihx ihy =>
    have hw : saMvP2 (sm6.sup x y) = saMvP2 x + saMvP2 y := rfl
    have hpx : 0 < saMvP2 x * (c + 1) := Nat.mul_pos (oneBd17 x) c.succ_pos
    have hpy : 0 < saMvP2 y * (c + 1) := Nat.mul_pos (oneBd17 y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine succPowLePowRightLe ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).1
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
  | inf x y ihx ihy =>
    have hw : saMvP2 (sm6.inf x y) = saMvP2 x + saMvP2 y := rfl
    have hpx : 0 < saMvP2 x * (c + 1) := Nat.mul_pos (oneBd17 x) c.succ_pos
    have hpy : 0 < saMvP2 y * (c + 1) := Nat.mul_pos (oneBd17 y) c.succ_pos
    rw [hw, add_mul] at hc
    have hX := ihx hx.1 (by omega)
    have hY := ihy hx.2 (by omega)
    refine succPowLePowRightLe ops hN hS ((ops a hN hS _ _ _ _ _ _ _ _ hX).2 hY (by omega)).2
      (le_of_eq ?_) (le_of_eq ?_)
    · rw [hw]; push_cast; ring
    · rw [hw, add_mul]; omega
/-- 给出 RLat.rkDist T T' 的上界。 -/ theorem powBoundAux_857 (algMapGt : NumFieldCond_3) (hR : DepCond_3) (box : SubmodCardCond_5) (ops : DepSubCond_2)
    (hN : K.LamLowDepData) (hS : DepTauDep K dep τ) {T T' : A.M.Sub Unit} {U : matrixDep_5 K dep} {ϱ real38 : ℝ}
    {c c' : ℕ} (hT : a.submodAux_47 T U ϱ c) (hT' : a.submodAux_47 T' U real38 c') (hcc : c + c' ≤ K.Q ^ 9) :
    RLat.rkDist T T' ≤ 2 * (ϱ + real38 + 1 / (K.Q : ℝ) ^ 60) := by
  obtain ⟨hsup, hinf⟩ := (ops a hN hS T T' U U ϱ real38 c c' hT).2 hT' hcc
  obtain ⟨-, -, h₁⟩ := hsup
  obtain ⟨-, -, h₂⟩ := hinf
  have hfam : K.S.FamA a.F ((90 : ℕ) * K.π) := ((box K hN).2 a.F a.wittVec4 a.hElimGt (hR K dep τ hN hS).card.2.2).1 (fun α => (a.size α).2) 90
      (by norm_num)
  have hμ : 0 ≤ K.μ := (mul_nonneg (by positivity) hN.lamBinEntropy_2.1).trans hN.lamBinEntropy_2.2.1
  have hPowEqBy_176 : ((c + c' + 1 : ℕ) : ℝ) * 2 ≤ (K.Q : ℝ) ^ 60 := by
    have h9Aux : K.Q ^ 9 * 4 ≤ K.Q ^ 60 := by
      calc K.Q ^ 9 * 4 ≤ K.Q ^ 9 * K.Q ^ 51 := Nat.mul_le_mul_left _ (le_trans (by have := hN.hLe_4; omega)
              (Nat.le_self_pow (by norm_num) _))
        _ = K.Q ^ 60 := by rw [← pow_add]
    have h1 : 1 ≤ K.Q ^ 9 := Nat.one_le_pow _ _ (by have := hN.hLe_4; omega)
    exact_mod_cast (by omega : (c + c' + 1) * 2 ≤ K.Q ^ 60)
  obtain ⟨P, hPW, hP₁, hP₂⟩ := (algMapGt K.S).cardAux_4 ((algMapGt K.S).and h₁ h₂) (by
    have hm := mul_le_mul_of_nonneg_right hPowEqBy_176 hμ
    push_cast at hm ⊢
    linarith [hN.logBd])
  obtain ⟨E, hE⟩ := hfam P hPW
  have hEImpl : ZMod2 ((P.1 : ℕ) ^ n) a.F E (90 * K.π) := by exact_mod_cast hE
  have hd₁ := hP₁ E hEImpl
  have hd₂ := hP₂ E hEImpl
  simp only [sup_idem] at hd₁
  simp only [inf_idem] at hd₂
  have v₁ := RLat.subBd (A.polyE P (T ⊔ T')) (U P E)
  have v₂ := RLat.subBd (A.polyE P (T ⊓ T')) (U P E)
  have r₁ : RLat.val (A.polyE P (T ⊔ T')) = RLat.val (T ⊔ T') := A.finrankBoundPolynomialIdentity P _
  have r₂ : RLat.val (A.polyE P (T ⊓ T')) = RLat.val (T ⊓ T') := A.finrankBoundPolynomialIdentity P _
  rw [r₁, abs_le] at v₁
  rw [r₂, abs_le] at v₂
  change RLat.val (T ⊔ T') - RLat.val (T ⊓ T') ≤ _
  linarith [v₁.1, v₁.2, v₂.1, v₂.2]
end DepSubCond
set_option maxRecDepth 5000 in
/-- 用多项式估计证明条件 DepCondCond_26。 -/ theorem boxOps : DepCondCond_26 := by
  intro algMapGt hR box ops A n ι _ _ K dep τ a hN hS
  refine ⟨fun f U ϱ c x hx hc => ?_, fun T T' U ϱ real38 c c' hT hT' hcc =>
    DepSubCond.powBoundAux_857 algMapGt hR box ops hN hS hT hT' hcc⟩
  have he : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 60 := by positivity
  refine DepSubCond.succPowLePowRightLe ops hN hS (DepSubCond.evalGt_27 ops hN hS f U ϱ c x hx hc) ?_
    (Nat.sub_le _ _)
  have hw : (1 : ℝ) ≤ saMvP2 x := by exact_mod_cast oneBd17 x
  nlinarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M98711
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2 oneBd17)
namespace OrderReductionHypothesesDepCond
/-- 借助整数运算证明l的比较关系。 -/ private theorem sumBound_81 {β : Type*} (f : β → ℕ) :
    ∀ l : List β, (∀ b ∈ l, 1 ≤ f b) → l.length ≤ (l.map f).sum
  | [], _ => by simp
  | b :: l, hf => by
    have h1 : 1 ≤ f b := hf b (by simp)
    have h2 := sumBound_81 f l fun c hc => hf c (by simp [hc])
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega
/-- 用sm6定义 encodeBd。 -/ private def encodeBd {α : Type} : sm6 α → List α
  | .atom a => [a]
  | .sup x y => encodeBd x ++ encodeBd y
  | .inf x y => encodeBd x ++ encodeBd y
/-- 用归纳法证明 (encodeBd x).length = saMvP2 x。 -/ private theorem encodeBoundEq_3 {α : Type} (x : sm6 α) : (encodeBd x).length = saMvP2 x := by
  induction x with
  | atom a => rfl
  | sup x y ih ih' => simp [encodeBd, saMvP2, ih, ih']
  | inf x y ih ih' => simp [encodeBd, saMvP2, ih, ih']
/-- 在给定条件下推出 x.ForAllA q。 -/ private theorem encodeBoundForAllData {α : Type} (q : α → Prop) (x : sm6 α) :
    (∀ a ∈ encodeBd x, q a) → x.ForAllA q := by
  induction x with
  | atom a => intro h; exact h a (by simp [encodeBd])
  | sup x y ih ih' =>
    intro h
    exact ⟨ih fun a ha => h a (by simp [encodeBd, ha]), ih' fun a ha => h a (by simp [encodeBd, ha])⟩
  | inf x y ih ih' =>
    intro h
    exact ⟨ih fun a ha => h a (by simp [encodeBd, ha]), ih' fun a ha => h a (by simp [encodeBd, ha])⟩
end OrderReductionHypothesesDepCond
open OrderReductionHypothesesDepCond in
/-- 逐步推得条件 DepCondLiouvilleCond_9。 -/ theorem cardLtOfLtOfLe : DepCondLiouvilleCond_9 := by
  intro A T K s m h hQ
  have hk := h.wf.card
  have hm : 0 < m := lt_of_lt_of_le hk.2.2 h.k
  have hmm : m * m ≤ K.Q := by
    rw [hQ]
    calc m * m ≤ m * m * m := Nat.le_mul_of_pos_right _ hm
      _ ≤ 100 * (m * m * m) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 100 * m ^ 3 := by ring
  have hMLeIntermediateField : m ≤ K.Q := (Nat.le_mul_of_pos_right m hm).trans hmm
  have hLog18 : T.k ≤ K.Q := h.k.trans hMLeIntermediateField
  have hOneBound_44 : T.rules.length ≤ m :=
    calc T.rules.length ≤ (T.rules.map fun r => saMvP2 (r.K T.o)).sum := sumBound_81 _ _ fun r _ => oneBd17 _
      _ ≤ T.k := h.wf.size
      _ ≤ m := h.k
  have hWordsEq := (E.UFRep.varArith.unifEqRoot T s m h).2.1
  set equivFin2 : List T.V := ((E.AtomRulesTh.unifEqRoot T s).flatMap fun x => (encodeBd x).map fun i => i.y.1) ++
    T.rules.map fun r => r.z with hEquivFinIff
  have hlen : equivFin2.length ≤ K.Q := by
    have h1 : ((E.AtomRulesTh.unifEqRoot T s).flatMap fun x => (encodeBd x).map fun i => i.y.1).length ≤ 35 * m ^ 3 := by
      rw [List.length_flatMap]
      calc ((E.AtomRulesTh.unifEqRoot T s).map fun x => ((encodeBd x).map fun i => i.y.1).length).sum
          = ((E.AtomRulesTh.unifEqRoot T s).map saMvP2).sum := by
            congr 1
            exact List.map_congr_left fun x _ => by rw [List.length_map, encodeBoundEq_3]
        _ ≤ 35 * m ^ 3 := hWordsEq
    have h2 : m ≤ 65 * m ^ 3 := by
      calc m ≤ m * (m * m) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hm hm)
        _ ≤ 65 * (m * (m * m)) := Nat.le_mul_of_pos_left _ (by norm_num)
        _ = 65 * m ^ 3 := by ring
    rw [hEquivFinIff, List.length_append, List.length_map, hQ]
    omega
  refine ⟨⟨h.wf.dep, h.tau, ?_⟩, ?_, (hk.1.trans h.k).trans hMLeIntermediateField, fun r hr => ?_, equivFin2, hlen, fun r hr => ?_, fun x hx => ?_⟩
  ·
    calc Fintype.card (Arithmetic.G.InrD T.dep) ≤ Fintype.card T.ι * T.n := E.AtomRulesTh.cardBound_46 T.dep T.n fun l => (h.wf.dep l).2
      _ ≤ m * m := Nat.mul_le_mul (hk.1.trans h.k) (hk.2.1.trans h.k)
      _ ≤ K.Q := hmm
  · exact hOneBound_44.trans hMLeIntermediateField
  · have hrule := h.wf.rule r hr
    have hK := hrule.2.1
    unfold Arithmetic.SmRules.K at hK
    rw [sm6.forAllD] at hK
    have hc : (Arithmetic.IhCases.c r.ω r.γ : Arithmetic.IhCases T.ι T.V).SrLam T.k := ((sm6.atomIff _ _).1 hK.1).1
    have hS : (Arithmetic.IhCases.t r.z r.T r.θ : Arithmetic.IhCases T.ι T.V).SrLam T.k := by
      have h1 := hrule.1
      unfold Arithmetic.SmRules.S at h1
      exact (sm6.atomIff _ _).1 h1
    simp only [Arithmetic.IhCases.SrLam] at hc hS
    refine ⟨hc.1, fun f hf => ?_⟩
    have hOverBd := hrule.2.2 f hf
    have ht : (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ) : Arithmetic.IhCases T.ι T.V).SrLam T.k := (E.AtomRulesTh.ruleUnfold T h.wf r hr).2 f hf |>.2
    simp only [Arithmetic.IhCases.SrLam] at ht
    have hN : 0 < s.N := s.valPos7
    have hg : f.g ≤ (K.Q : ℝ) := by
      have : (T.k : ℝ) ≤ K.Q := by exact_mod_cast hLog18
      linarith [hS.2.1, ht.2.2]
    refine ⟨hOverBd.1, mul_nonneg hOverBd.2 hN.le, ?_⟩
    calc f.g * s.N ≤ f.g * 1 := mul_le_mul_of_nonneg_left h.N hOverBd.2
      _ ≤ K.Q := by rw [mul_one]; exact hg
  · exact List.mem_append_right _ (List.mem_map_of_mem hr)
  · refine encodeBoundForAllData _ x fun i hi => List.mem_append_left _ ?_
    exact List.mem_flatMap.2 ⟨x, hx, List.mem_map_of_mem hi⟩
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M82505
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
namespace DepForAllDataCond
/-- 分情况证明 B.actFil g (L2F.ofLatEl S) = L2F.ofLatEl S。 -/ theorem arithmeticEq_10 {F' : Type} [Field F'] (B : GsGeo F') (g : sgEquiv)
    {S : B.M.Sub Unit} (hS : (B.act.hom g).app Unit S = S) : B.actFil g (L2F.ofLatEl S) = L2F.ofLatEl S := by
  refine L2F.ext (funext fun c => ?_)
  rw [GsGeo.stepEqAct, L2F.stepEqBot2]
  split_ifs
  · simp
  · exact hS
  · simp
/-- 以 (1 / (K.Q : ℝ) ^ 15) ^ 2 为上界。 -/ theorem powBoundAux_764 {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) {α : Type} (x : sm6 α)
    (htLeRk : saMvP2 x ≤ K.Q) : (saMvP2 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
  have hsz' : (saMvP2 x : ℝ) ≤ K.Q := by exact_mod_cast htLeRk
  have e₁ : (1 : ℝ) / (K.Q : ℝ) ^ 60 ≤ 1 / (K.Q : ℝ) ^ 32 := one_div_le_one_div_of_le (hK.powBd2 32) (hK.relLe (by norm_num))
  have e₂ : (saMvP2 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60) ≤ (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
    calc (saMvP2 x : ℝ) * (1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 60)
        ≤ (saMvP2 x : ℝ) * (2 / (K.Q : ℝ) ^ 32) := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          rw [show (2 : ℝ) / (K.Q : ℝ) ^ 32 = 1 / (K.Q : ℝ) ^ 32 + 1 / (K.Q : ℝ) ^ 32 by ring]
          linarith
      _ ≤ (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) := by
          rw [pow_one]
          exact mul_le_mul_of_nonneg_right hsz' (by positivity)
  have e₃ : (K.Q : ℝ) ^ 1 * (2 / (K.Q : ℝ) ^ 32) = 2 / (K.Q : ℝ) ^ 31 := hK.powEq_15 2 rfl
  have e₄ : 100 * (1 / (K.Q : ℝ) ^ 31) ≤ 1 / (K.Q : ℝ) ^ 30 := hK.powBoundAux_20 zero_le_one (by norm_num)
  have e₅ : (1 / (K.Q : ℝ) ^ 15) ^ 2 = 1 / (K.Q : ℝ) ^ 30 := by
    rw [div_pow, one_pow, ← pow_mul]
  have e₆ : (2 : ℝ) / (K.Q : ℝ) ^ 31 = 2 * (1 / (K.Q : ℝ) ^ 31) := by ring
  have hPowEqOneDivPos : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 31 := one_div_pos.2 (hK.powBd2 31)
  rw [e₅]
  linarith
end DepForAllDataCond
open DepForAllDataCond in
/-- 逐步推得条件 DepCondCond_22。 -/ theorem fixDep : DepCondCond_22 := by
  intro _ fix liouvilleAux_8 liouvilleAux_7 A n ι _ _ K dep τ a hK hS V x hx htLeRk
  have hat : x.ForAllA fun i => a.submodAux_47 (V.val i) (V.valBd2 i) (1 / (K.Q : ℝ) ^ 32) 3 :=
    sm6.ForAllA.mono (fun i hi => ((liouvilleAux_7 a hK hS V).2 i hi).1) hx
  have hc : saMvP2 x * (3 + 1) ≤ K.Q ^ 9 := by
    have h₁ := hK.powBoundAux_13 (i := 1) (j := 9) (by norm_num)
    rw [pow_one] at h₁
    generalize K.Q ^ 9 = M at h₁ ⊢
    omega
  have hc' : ((saMvP2 x * (3 + 1) : ℕ) : ℝ) ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hc
  obtain ⟨injectiveWord, hdegAux, B, hB, hDepGtE⟩ := (liouvilleAux_8 a hK hS).1 V.val V.valBd2 _ _ x hat hc
  have hfix : SubgroupEquivLocCond (K := K) (dep := dep) fun P E => x.eval fun i => V.valBd2 i P E := (fix K dep).2 V.valBd2 x fun i => (fix K dep).1 _ _ _ _
  have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.one_le_dim
  refine ⟨injectiveWord, ?_, fun N => ⟨B, hB.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc' hK.valueNonneg_10) hdim), fun P hP logHt8 E hE => ?_⟩⟩
  · have := mul_le_mul_of_nonneg_right hc' hK.valuePos_12.le
    linarith
  have hd := hDepGtE P hP logHt8
  refine ⟨(N : ℝ≥0) • L2F.ofLatEl (x.eval fun i => V.valBd2 i P E), fun h hh => ?_, ?_⟩
  · change (A.rkBd P).actFil h _ = _
    rw [GsGeo.sgAbsEq, arithmeticEq_10 _ h (hfix P hP E hE.1 h hh)]
  · rw [SmMask.resE, APF.RMA.distE, SmMask.resEqRed2, NNReal.coe_natCast, div_eq_mul_one_div]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N)
    have key : dist (L2F.ofLatEl (A.polyE P (x.eval V.val))) (L2F.ofLatEl (x.eval fun i => V.valBd2 i P E)) ^ 2
        ≤ (1 / (K.Q : ℝ) ^ 15) ^ 2 := by
      rw [APF.L2F.InfEqLeftStep.dist19]
      exact (hd E hE).trans (powBoundAux_764 hK x htLeRk)
    have h₀ : (0 : ℝ) ≤ 1 / (K.Q : ℝ) ^ 15 := (one_div_pos.2 (hK.powBd2 15)).le
    have h₁ := dist_nonneg (x := L2F.ofLatEl (A.polyE P (x.eval V.val)))
      (y := L2F.ofLatEl (x.eval fun i => V.valBd2 i P E))
    generalize (1 : ℝ) / (K.Q : ℝ) ^ 15 = r at key h₀ ⊢
    generalize dist (L2F.ofLatEl (A.polyE P (x.eval V.val)))
      (L2F.ofLatEl (x.eval fun i => V.valBd2 i P E)) = δ at key h₁ ⊢
    nlinarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M94937
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open NumberField Module
open Arithmetic.E (max18)
/-- 逐步推得 2 ^ s * X ^ e < 2 ^ N。 -/ private theorem powStrictBound_13 {X e s N : ℕ} (h : e * X + s < N) : 2 ^ s * X ^ e < 2 ^ N := by
  have h₁ : X ^ e ≤ 2 ^ (X * e) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left X.lt_two_pow_self.le e
  calc 2 ^ s * X ^ e ≤ 2 ^ s * 2 ^ (X * e) := Nat.mul_le_mul_left _ h₁
    _ = 2 ^ (s + X * e) := (pow_add 2 s (X * e)).symm
    _ < 2 ^ N := Nat.pow_lt_pow_right (by norm_num) (by rw [mul_comm X e]; omega)
/-- 改写后证明 2 ^ Nat.log 2 y ≤ y 等条件。 -/ private theorem logBound_213 {y : ℕ} (hy : y ≠ 0) :
    2 ^ Nat.log 2 y ≤ y ∧ y < 2 * 2 ^ Nat.log 2 y := by
  refine ⟨Nat.pow_log_le_self 2 hy, ?_⟩
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) y
  rwa [pow_succ, mul_comm] at h
/-- 用多项式估计证明 j ≤ Q ^ 2。 -/ private theorem jLePow {Q j : ℕ} (hQ : 100 ≤ Q) (h : 2 ^ j ≤ 2 * Q ^ 42) :
    j ≤ Q ^ 2 := by
  have h₀ : 42 * Q + 1 < Q ^ 2 := by nlinarith
  have h₁ : 2 ^ 1 * Q ^ 42 < 2 ^ (Q ^ 2) := powStrictBound_13 h₀
  rw [pow_one] at h₁
  exact ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (by omega : 2 ^ j < 2 ^ (Q ^ 2))).le
/-- 用多项式估计证明 p + 1 ≤ X ^ 4。 -/ private theorem addLePow_27 {X n p : ℕ} (hX : 100 ≤ X) (hn : 1 ≤ n) (hNLeX : n ≤ X)
    (hp : 2 ^ p ≤ 8 * (X ^ (200 * n)) ^ 4) : p + 1 ≤ X ^ 4 := by
  have hPowEq_210 : n * X ≤ X ^ 2 := by nlinarith
  have hX₂ : 10000 ≤ X ^ 2 := by nlinarith
  have hMulEqMulPos_3 : 1 ≤ n * X := Nat.mul_pos hn (by omega)
  have h₀ : 200 * n * 4 * X + 4 < X ^ 4 := by nlinarith [Nat.mul_le_mul hX₂ hPowEq_210]
  have h₁ : 2 ^ 4 * X ^ (200 * n * 4) < 2 ^ (X ^ 4) := powStrictBound_13 h₀
  rw [← pow_mul] at hp
  rw [show (2 : ℕ) ^ 4 = 16 by norm_num] at h₁
  have h₂ : 2 ^ (p + 1) < 2 ^ (X ^ 4) := by
    rw [pow_succ]
    omega
  have h₃ := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h₂
  omega
/-- 给出 (indicator2 F : ℝ) 的上界。 -/ private theorem indicatorEqLeLog (F : Type) [Field F] [NumberField F] :
    (indicator2 F : ℝ) ≤ 3 * (1 + Real.log (finrank ℚ F)) := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hL : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  obtain ⟨k, hk⟩ : ∃ k, Nat.clog 2 (finrank ℚ F) = k := ⟨_, rfl⟩
  have hcongAux_3 : (indicator2 F : ℝ) = k + 2 := by
    unfold indicator2
    rw [hk]
    push_cast
    ring
  rw [hcongAux_3]
  rcases Nat.lt_or_ge 1 (finrank ℚ F) with h | h
  · have h₁ : 2 ^ (k - 1) < finrank ℚ F := by
      have := Nat.pow_pred_clog_lt_self 2 h
      rwa [hk, Nat.pred_eq_sub_one] at this
    have h₂ : (2 : ℝ) ^ (k - 1) < (finrank ℚ F : ℝ) := by exact_mod_cast h₁
    have h₃ := Real.log_lt_log (by positivity) h₂
    rw [Real.log_pow] at h₃
    have h₄ := Real.log_two_gt_d9
    have h₅ : (k : ℝ) ≤ ((k - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast (by omega : k ≤ k - 1 + 1)
    have h₆ : (0 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h₄.le h₆]
  · have hk₀ : k = 0 := by
      rw [← hk]
      exact Nat.clog_of_right_le_one h 2
    rw [hk₀]
    push_cast
    linarith
/-- 给出 Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) 的上界。 -/ private theorem finsuppLeCard {n p r Q V X : ℕ} (hn : 1 ≤ n) (hX : 1 ≤ X) (hQLeX : Q ≤ X)
    (hV : V ≤ X ^ 13) (hp : p + 1 ≤ X ^ 4) (hr : r + 1 ≤ X ^ 2) : Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ X ^ (200 * n) :=
  calc Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n)
      ≤ X ^ 100 * X ^ 13 * ((X ^ 4) ^ n * (X ^ 2) ^ n) := by gcongr
    _ = X ^ (113 + 6 * n) := by ring
    _ ≤ X ^ (200 * n) := Nat.pow_le_pow_right hX (by omega)
/-- 逐步推得 10 ^ 6 * (max18 2000 n + 1) ^ 3 ≤ U ^ 60。 -/ private theorem facBd2 {n X U : ℕ} (hX : 100 ≤ X) (hNLeX : n ≤ X) (hn : 1 ≤ n)
    (hU : X ^ (200 * n) = U) : 10 ^ 6 * (max18 2000 n + 1) ^ 3 ≤ U ^ 60 := by
  have hMinEqMinLeRight : max18 2000 n ≤ n + 2000 := by
    unfold max18
    omega
  have hX₂ : 10000 ≤ X ^ 2 := by nlinarith
  have hX₃ : 1000000 ≤ X ^ 3 := by nlinarith
  have hMaxEq_17 : max18 2000 n + 1 ≤ X ^ 3 := by nlinarith
  have h₁₀ : 10 ^ 6 ≤ X ^ 3 := by
    norm_num
    exact hX₃
  calc 10 ^ 6 * (max18 2000 n + 1) ^ 3 ≤ X ^ 3 * (X ^ 3) ^ 3 := Nat.mul_le_mul h₁₀ (Nat.pow_le_pow_left hMaxEq_17 3)
    _ = X ^ 12 := by ring
    _ ≤ X ^ (200 * n * 60) := Nat.pow_le_pow_right (by omega) (by nlinarith)
    _ = U ^ 60 := by rw [← hU, pow_mul]
/-- 利用单调性证明 (U : ℝ) ^ (60 * K) ≤ B * a ^ E。 -/ private theorem powBoundAux_380 {Q c n K E B U : ℕ} {a : ℝ} (ha : 1 ≤ a) (hca : (c : ℝ) ≤ 2 * a)
    (hQ : 1 ≤ Q) (hE : 12000 * n * K ≤ E) (hB : B = (2 * Q) ^ E)
    (hU : (Q * c) ^ (200 * n) = U) : (U : ℝ) ^ (60 * K) ≤ B * a ^ E := by
  have e₁ : (U : ℝ) ^ (60 * K) = (Q : ℝ) ^ (12000 * n * K) * (c : ℝ) ^ (12000 * n * K) := by
    rw [← hU, Nat.cast_pow, Nat.cast_mul, ← pow_mul, mul_pow]
    have e : 200 * n * (60 * K) = 12000 * n * K := by ring
    rw [e]
  have e₂ : (B : ℝ) = (2 * (Q : ℝ)) ^ E := by
    rw [hB]
    push_cast
    ring
  have hQ₁ : (1 : ℝ) ≤ 2 * Q := by
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    linarith
  rw [e₁, e₂]
  calc (Q : ℝ) ^ (12000 * n * K) * (c : ℝ) ^ (12000 * n * K)
      ≤ (Q : ℝ) ^ (12000 * n * K) * (2 * a) ^ (12000 * n * K) := by gcongr
    _ = (2 * (Q : ℝ)) ^ (12000 * n * K) * a ^ (12000 * n * K) := by ring
    _ ≤ (2 * (Q : ℝ)) ^ E * a ^ E := by gcongr
/-- 给出 ((U : ℝ) ^ 60 * 3 ^ (100 * n ^ 2)) ^ K 的上界。 -/
private theorem powBoundAux_431 {Q c n K E B U : ℕ} {a : ℝ} (ha : 1 ≤ a) (hca : (c : ℝ) ≤ 2 * a) (hQ : 2 ≤ Q)
    (hK : n + 1 ≤ K) (hBddUniv : E = 12000 * n * K ^ 2) (hB : B = (2 * Q) ^ E) (hU : (Q * c) ^ (200 * n) = U) :
    ((U : ℝ) ^ 60 * 3 ^ (100 * n ^ 2)) ^ K ≤ B * a ^ E := by
  have hsum : 12000 * n * K + 100 * n ^ 2 * K ≤ E := by
    rw [hBddUniv]
    calc _ ≤ 12000 * n * K * (n + 1) := by nlinarith [Nat.zero_le (n ^ 2 * K)]
      _ ≤ 12000 * n * K * K := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have h₃ : (2 * Q) ^ (12000 * n * K) * 3 ^ (100 * n ^ 2 * K) ≤ B := by
    rw [hB]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans
      ((pow_add _ _ _).symm.trans_le (Nat.pow_le_pow_right (by omega) hsum))
  rw [mul_pow, ← pow_mul, ← pow_mul]
  calc _ ≤ ((2 * Q) ^ (12000 * n * K) : ℕ) * a ^ (12000 * n * K) * 3 ^ (100 * n ^ 2 * K) :=
        mul_le_mul_of_nonneg_right (powBoundAux_380 ha hca (by omega) le_rfl rfl hU) (by positivity)
    _ = ((2 * Q) ^ (12000 * n * K) * 3 ^ (100 * n ^ 2 * K) : ℕ) * a ^ (12000 * n * K) := by push_cast; ring
    _ ≤ B * a ^ E := mul_le_mul (Nat.cast_le.2 h₃) (pow_le_pow_right₀ ha ((Nat.le_add_right _ _).trans hsum)) (by positivity) (by positivity)
/-- 改写后证明 logRootDiscr F 非负。 -/ private theorem valueNonneg_11 (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscr F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)
/-- 用线性估计证明 1 ≤ 1 + Real.log (finrank ℚ F)。 -/ private theorem oneLeLog_9 (F : Type) [Field F] [NumberField F] :
    1 ≤ 1 + Real.log (finrank ℚ F) := by
  have h : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  linarith [Real.log_nonneg h]
/-- 用线性估计证明 0 ≤ logAux_4 F 等条件。 -/ private theorem logNonneg_32 (F : Type) [Field F] [NumberField F] :
    0 ≤ logAux_4 F ∧ logAux_4 F ≤ 5 * (1 + Real.log (finrank ℚ F)) + 2 * logRootDiscr F := by
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hd₀ : (0 : ℝ) < finrank ℚ F := by linarith
  have hL := Real.log_nonneg hd
  have hD := valueNonneg_11 F
  have e : Real.log (3 * finrankExp F) = Real.log 6 + 2 * Real.log (finrank ℚ F) + logRootDiscr F := by
    unfold finrankExp
    rw [show (3 : ℝ) * (2 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F)) = 6 * (finrank ℚ F : ℝ) ^ 2 * Real.exp (logRootDiscr F) by ring]
    rw [Real.log_mul (mul_pos (by norm_num) (pow_pos hd₀ 2)).ne' (Real.exp_pos _).ne', Real.log_mul (by norm_num) (pow_pos hd₀ 2).ne', Real.log_pow, Real.log_exp]
    push_cast
    ring
  have h₆ : Real.log 6 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith
  have hPowDivisibility_2 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  unfold logAux_4
  rw [e]
  constructor <;> linarith
/-- 逐步推得 r + 1 ≤ X ^ 2。 -/ private theorem addLePow_35 {r n c d X : ℕ} (hr : r ≤ 40 * n * d) (hd : d ≤ 3 * c)
    (hnc : 100 * (n * c) ≤ X) (hX : 100 ≤ X) : r + 1 ≤ X ^ 2 := by
  have h₁ : 40 * n * d ≤ 120 * (n * c) :=
    calc 40 * n * d ≤ 40 * n * (3 * c) := Nat.mul_le_mul_left _ hd
      _ = 120 * (n * c) := by ring
  have h₂ : 100 * X ≤ X ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right X hX
  omega
/-- 逐步推得 4 * (w * (s + ℓ)) ≤ 10 * w * J。 -/ private theorem liftIff {w s ℓ a D u e J : ℝ} (hw : 0 ≤ w) (hs : s ≤ 5 * a + 2 * D)
    (hℓ : ℓ ≤ u ^ 13) (hau : a ≤ u) (hIdealGtElim : u ≤ u ^ 13) (hu : 24 * u ^ 13 ≤ u ^ 14)
    (maxAux_112 : u ^ 14 ≤ e) (he : 0 ≤ e) (hD : D ≤ J) (hJA : e ≤ J) : 4 * (w * (s + ℓ)) ≤ 10 * w * J := by
  have h₂ : 4 * (s + ℓ) ≤ 10 * J := by linarith
  calc 4 * (w * (s + ℓ)) = w * (4 * (s + ℓ)) := by ring
    _ ≤ w * (10 * J) := mul_le_mul_of_nonneg_left h₂ hw
    _ = 10 * w * J := by ring
/-- 利用单调性证明条件 SubmodCondCond_14。 -/ theorem transLeArith : SubmodCondCond_14 := by
  intro F _ _ n m J hn hnm ⟨hJA, hflatA⟩
  have hm : 1 ≤ m := hn.trans_le hnm
  obtain ⟨Q, hQ⟩ : ∃ Q, 100 * m ^ 3 = Q := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, Arithmetic.E.WidthExpThry.max5 n * 530 = K := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, maxConstantFamily n = E := ⟨_, rfl⟩
  obtain ⟨B, hMatrixBound_2⟩ : ∃ B, constantFamilyComparisonConstant n m = B := ⟨_, rfl⟩
  have hBddUniv : E = 12000 * n * K ^ 2 := by
    rw [← hE, ← hK]
    rfl
  have hB : B = (2 * Q) ^ E := by
    rw [← hMatrixBound_2, constantFamilyComparisonConstant, hE, ← hQ]
    congr 1
    ring
  rw [hE, hMatrixBound_2] at hJA
  rw [hQ, hMatrixBound_2]
  have hParEq_2 : 100 ≤ Q := by
    have := Nat.one_le_pow 3 m hm
    omega
  have hMulEqBy_54 : 100 * n ≤ Q := by
    rw [← hQ]
    exact Nat.mul_le_mul_left 100 (hnm.trans (Nat.le_self_pow (by norm_num) m))
  have hNLeQ : n ≤ Q := by omega
  have extAux_14 : n + 4 ≤ K := by
    rw [← hK, Arithmetic.E.WidthExpThry.max5]
    omega
  have hK₂ : K ≤ K ^ 2 := Nat.le_self_pow two_ne_zero K
  have hMulEqAdm : 100 ≤ E := by
    rw [hBddUniv]
    nlinarith
  have hMulEqBy_38 : 12000 * n * K ≤ E := by
    rw [hBddUniv]
    exact Nat.mul_le_mul_left _ hK₂
  refine ⟨?_, ?_⟩
  · rw [hB]
    calc Q ^ 13 ≤ (2 * Q) ^ 13 := Nat.pow_le_pow_left (by omega) 13
      _ ≤ (2 * Q) ^ E := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨a, mvPowerSeriesSlice⟩ : ∃ a, 1 + Real.log (finrank ℚ F) = a := ⟨_, rfl⟩
  obtain ⟨D, discrAux_5⟩ : ∃ D, logRootDiscr F = D := ⟨_, rfl⟩
  rw [mvPowerSeriesSlice] at hJA
  have ha : 1 ≤ a := mvPowerSeriesSlice ▸ oneLeLog_9 F
  have hD : 0 ≤ D := discrAux_5 ▸ valueNonneg_11 F
  obtain ⟨c, hc⟩ : ∃ c, ⌈a⌉₊ = c := ⟨_, rfl⟩
  have hac : a ≤ c := hc ▸ Nat.le_ceil a
  have hc₁ : 1 ≤ c := by exact_mod_cast ha.trans hac
  have hca : (c : ℝ) ≤ 2 * a := by
    have := hc ▸ Nat.ceil_lt_add_one (zero_le_one.trans ha)
    linarith
  have hcongAux_3 : indicator2 F ≤ 3 * c := by
    have h := indicatorEqLeLog F
    rw [mvPowerSeriesSlice] at h
    have h' : (indicator2 F : ℝ) ≤ 3 * c := h.trans (by linarith)
    exact_mod_cast h'
  obtain ⟨X, hX⟩ : ∃ X, Q * c = X := ⟨_, rfl⟩
  have hQLeX : Q ≤ X := hX ▸ Nat.le_mul_of_pos_right Q hc₁
  have hcXImpl : 100 * c ≤ X := hX ▸ Nat.mul_le_mul_right c hParEq_2
  have hnc : 100 * n * c ≤ X := hX ▸ Nat.mul_le_mul_right c hMulEqBy_54
  have hPowLtPowIffRight : 100 ≤ X := hParEq_2.trans hQLeX
  have hNLeX : n ≤ X := hNLeQ.trans hQLeX
  have ec2 : 100 * X ≤ X ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right X hPowLtPowIffRight
  obtain ⟨U, hU⟩ : ∃ U, X ^ (200 * n) = U := ⟨_, rfl⟩
  have hPowEqPowLePowRight_71 : X ^ 2 ≤ U := hU ▸ Nat.pow_le_pow_right (by omega) (by omega)
  have evalAux_31 : X ≤ U := (Nat.le_self_pow two_ne_zero X).trans hPowEqPowLePowRight_71
  have hPowLtPowIffRight_3 : 400 ≤ U := by omega
  have hU₁ : (1 : ℝ) ≤ U := by exact_mod_cast (by omega : 1 ≤ U)
  have hPowLtPowIffRight_2 : (400 : ℝ) ≤ U := by exact_mod_cast hPowLtPowIffRight_3
  obtain ⟨V, hV⟩ : ∃ V, 10 ^ 13 * n ^ 6 * indicator2 F ^ 2 = V := ⟨_, rfl⟩
  have hIndicatorEqEqBy : 2 ≤ indicator2 F := by
    unfold indicator2
    omega
  have hEqAux_39 : V ≤ X ^ 13 := by
    have h₁ : n ^ 6 ≤ n ^ 13 := Nat.pow_le_pow_right hn (by norm_num)
    have h₂ : c ^ 2 ≤ c ^ 13 := Nat.pow_le_pow_right hc₁ (by norm_num)
    rw [← hV, ← hX]
    calc 10 ^ 13 * n ^ 6 * indicator2 F ^ 2 ≤ 10 ^ 13 * n ^ 6 * (3 * c) ^ 2 := by gcongr
      _ = 9 * 10 ^ 13 * (n ^ 6 * c ^ 2) := by ring
      _ ≤ 100 ^ 13 * (n ^ 13 * c ^ 13) := by
        gcongr
        norm_num
      _ = (100 * n) ^ 13 * c ^ 13 := by ring
      _ ≤ (Q * c) ^ 13 := by
        rw [mul_pow Q]
        gcongr
  have hParEq : 8 ≤ V := by
    have hx : 1 ≤ n ^ 6 * indicator2 F ^ 2 := Nat.mul_pos (pow_pos hn 6) (pow_pos (by omega) 2)
    rw [← hV, mul_assoc]
    calc 8 ≤ 10 ^ 13 * 1 := by norm_num
      _ ≤ _ := Nat.mul_le_mul_left _ hx
  obtain ⟨p, hp⟩ : ∃ p, Nat.log 2 (8 * U ^ 4) = p := ⟨_, rfl⟩
  obtain ⟨j₀, hj⟩ : ∃ j₀, Nat.log 2 (2 * Q ^ 42) = j₀ := ⟨_, rfl⟩
  obtain ⟨hp₁, hp₂⟩ :=
    hp ▸ logBound_213 (y := 8 * U ^ 4) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 4)).ne'
  obtain ⟨hj₁, hj₂⟩ :=
    hj ▸ logBound_213 (y := 2 * Q ^ 42) (Nat.mul_pos (by norm_num) (pow_pos (by omega) 42)).ne'
  have hpX : p + 1 ≤ X ^ 4 := addLePow_27 hPowLtPowIffRight hn hNLeX (hU ▸ hp₁)
  have hcountA : ∀ r : ℕ, r ≤ 40 * n * indicator2 F → Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) ≤ U := by
    intro r hr
    have hr₂ : r + 1 ≤ X ^ 2 := addLePow_35 hr hcongAux_3 (by rw [← mul_assoc]; exact hnc) hPowLtPowIffRight
    exact hU ▸ finsuppLeCard hn (by omega) hQLeX hEqAux_39 hpX hr₂
  have hkeyAux : (U : ℝ) ^ (60 * K) ≤ B * a ^ E := powBoundAux_380 ha hca (by omega) hMulEqBy_38 hB (hX ▸ hU)
  obtain ⟨t, hUt, htKImpl, algebraMapAux_156⟩ := AbcPoly.maxUnfold n ((U : ℝ) ^ 60) J hn (one_le_pow₀ hU₁) (by
    rw [hK]
    exact (powBoundAux_431 ha hca (by omega) (by omega) hBddUniv hB (hX ▸ hU)).trans hJA)
  have hcU : (c : ℝ) ≤ U := by exact_mod_cast (by omega : c ≤ U)
  have haU : a ≤ U := hac.trans hcU
  have hU2Impl : (U : ℝ) ^ 2 ≤ (U : ℝ) ^ (60 * K) := pow_le_pow_right₀ hU₁ (by omega)
  have hPowEqPowLePowRight_20 : (U : ℝ) ^ 14 ≤ (U : ℝ) ^ (60 * K) := pow_le_pow_right₀ hU₁ (by omega)
  have hPowEqBy_103 : 24 * (U : ℝ) ^ 13 ≤ (U : ℝ) ^ 14 := by
    rw [show (U : ℝ) ^ 14 = U * U ^ 13 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hPowEqLeSelfPow_29 : (U : ℝ) ≤ (U : ℝ) ^ 13 := le_self_pow₀ hU₁ (by norm_num)
  obtain ⟨-, hS₁⟩ := logNonneg_32 F
  rw [mvPowerSeriesSlice, discrAux_5] at hS₁
  have hSmLeM : logFinrank_2 F = 9 * a ^ 2 + D := by
    rw [← mvPowerSeriesSlice, ← discrAux_5]
    rfl
  have hToBlocksEqSym : indicatorEq_3 F n ≤ (U : ℝ) := by
    have h₁ : 100 * n * indicator2 F ≤ X ^ 2 :=
      calc 100 * n * indicator2 F ≤ 100 * n * (3 * c) := Nat.mul_le_mul_left _ hcongAux_3
        _ = 3 * (100 * n * c) := by ring
        _ ≤ 100 * X := by omega
        _ ≤ X ^ 2 := ec2
    have h₂ : (100 * n * indicator2 F) ^ (n + 3) ≤ U :=
      calc (100 * n * indicator2 F) ^ (n + 3) ≤ (X ^ 2) ^ (n + 3) := Nat.pow_le_pow_left h₁ _
        _ = X ^ (2 * n + 6) := by ring
        _ ≤ X ^ (200 * n) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = U := hU
    unfold indicatorEq_3
    exact_mod_cast h₂
  have hIndicatorEqEqBy_2 : 0 ≤ indicatorEq_3 F n := by
    unfold indicatorEq_3
    positivity
  have mvPowerSeriesPderiv_2 : (Q : ℝ) ^ 100 ≤ U := by
    have : Q ^ 100 ≤ U := hU ▸ (Nat.pow_le_pow_left hQLeX 100).trans (Nat.pow_le_pow_right (by omega) (by omega))
    exact_mod_cast this
  have hsize : (Q : ℝ) ^ 100 * indicatorEq_3 F n ≤ J :=
    ((mul_le_mul mvPowerSeriesPderiv_2 hToBlocksEqSym hIndicatorEqEqBy_2 (by linarith)).trans_eq (sq _).symm).trans ((hU2Impl.trans hkeyAux).trans hJA)
  have hfieldImpl : 20 * (a ^ 2 + D) ≤ J := by
    refine le_trans ?_ hflatA
    have : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.2 hn)
    rw [logFinrank_4, mvPowerSeriesSlice, discrAux_5]
    exact mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (sq_nonneg a) hD)
  have ha₂ := sq_nonneg a
  have hLogEqBy_82 : Real.log (((U ^ 13 : ℕ) : ℝ) + 1) ≤ (U : ℝ) ^ 13 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((U ^ 13 : ℕ) : ℝ) + 1 by positivity)
    push_cast at this ⊢
    linarith
  have hlift : 4 * indicatorEqLog F n (U ^ 13) ≤ V * J := by
    have hw : (0 : ℝ) ≤ 10 ^ 12 * (n : ℝ) ^ 6 * (indicator2 F : ℝ) ^ 2 := by positivity
    have hVr : (V : ℝ) = 10 * (10 ^ 12 * (n : ℝ) ^ 6 * (indicator2 F : ℝ) ^ 2) := by
      rw [← hV]
      push_cast
      ring
    unfold indicatorEqLog
    rw [hVr]
    exact liftIff hw hS₁ hLogEqBy_82 haU hPowEqLeSelfPow_29 hPowEqBy_103 (hPowEqPowLePowRight_20.trans hkeyAux) (by positivity) (by linarith) hJA
  have hIndicatorEqEq : indicator2 F ≤ U := by omega
  have hdegAux : logFinrank_5 F ≤ t := by
    have h₁ : 10 * a ≤ (X : ℝ) := by
      have : ((100 * c : ℕ) : ℝ) ≤ X := by exact_mod_cast hcXImpl
      push_cast at this
      linarith
    have h₂ : (X : ℝ) ^ 2 ≤ U := by exact_mod_cast hPowEqPowLePowRight_71
    have h₃ : logFinrank_5 F = 100 * a ^ 2 := by
      rw [← mvPowerSeriesSlice]
      rfl
    rw [h₃]
    calc 100 * a ^ 2 = (10 * a) ^ 2 := by ring
      _ ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h₁ 2
      _ ≤ U := h₂
      _ ≤ (U : ℝ) ^ 60 := le_self_pow₀ hU₁ (by norm_num)
      _ ≤ _ := hUt
  have hlevel : 10 ^ 6 * ((max18 2000 n : ℝ) + 1) ^ 3 ≤ t := by
    have h₁ : ((10 ^ 6 * (max18 2000 n + 1) ^ 3 : ℕ) : ℝ) ≤ ((U ^ 60 : ℕ) : ℝ) := by
      exact_mod_cast facBd2 hPowLtPowIffRight hNLeX hn hU
    push_cast at h₁
    have e : (10 : ℝ) ^ 6 = 1000000 := by norm_num
    rw [e]
    exact h₁.trans hUt
  exact ⟨V, U, p, j₀, t, ⟨hParEq_2, hn, hNLeQ, hParEq, hUt⟩, ⟨by omega, hp₁, by omega, hj₁, jLePow hParEq_2 hj₁⟩, hcountA, ⟨hIndicatorEqEq, hdegAux⟩,
    ⟨hlift, by linarith, by linarith, hflatA, hsize⟩, ⟨hlevel, htKImpl, algebraMapAux_156⟩⟩
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M33439
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits NumberField modularCard
namespace LogFinrankSubmodCond
/-- 求出 (J ^ (1 / 20 : ℝ)) ^ k 的等价表达式。 -/ private theorem powEq_50 {J : ℝ} (hJA : 0 ≤ J) (k : ℕ) :
    (J ^ (1 / 20 : ℝ)) ^ k = J ^ ((k : ℝ) / 20) := by
  rw [← Real.rpow_mul_natCast hJA]
  congr 1
  ring
/-- 选取 v 使 0 ≤ v。 -/ private theorem powEq_279 {J : ℝ} (hJA : 0 ≤ J) :
    ∃ v : ℝ, 0 ≤ v ∧ J = v ^ 20 ∧ J ^ (1 / 10 : ℝ) = v ^ 2 ∧ J ^ (1 / 5 : ℝ) = v ^ 4 ∧ J ^ (3 / 5 : ℝ) = v ^ 12 ∧ J ^ (5 / 4 : ℝ) = v ^ 25 := by
  refine ⟨J ^ (1 / 20 : ℝ), Real.rpow_nonneg hJA _, ?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [powEq_50 hJA] <;> norm_num
end LogFinrankSubmodCond
set_option maxRecDepth 8192 in
set_option maxHeartbeats 400000 in
/-- 分情况证明条件 ArithAllDegreesFormCond_36。 -/ theorem hcardPar_2 : ArithAllDegreesFormCond_36 := by
  intro hf pb A n S₀ S b C Q V U p j₀ J t G Ω hP
  obtain ⟨htlAux, hlt, -, ⟨hLogNonneg_6, -, hHcard_5⟩, hmgAux, hHcard, hByEq_2, htrAux, hcard, isLtAux_6, -, hnt⟩ := pb hP
  obtain ⟨hParEq_2, hn0Aux, hNLeQ, hParEq, hUt⟩ := hP.par.hLe_4
  obtain ⟨hc₀, hPowEq_31, hValueNonneg_30, hlam, hκ, -, hMaxBound_2, hη⟩ := hP.above.eq
  have hByEq_5 : (20 : ℝ) ≤ J := hP.facBd.hJBound
  have hJ0Aux : 0 ≤ J := by linarith
  have hJ1 : 1 ≤ J := by linarith
  obtain ⟨v, hv0Aux, hJvAux, h10Aux, h5, dualCond_5, hLogEqLogLeSubOneOfPos⟩ := LogFinrankSubmodCond.powEq_279 hJ0Aux
  have hq : (100 : ℝ) ≤ Q := by exact_mod_cast hParEq_2
  have hq1Aux : (1 : ℝ) ≤ Q := by linarith
  have hq0Aux : (0 : ℝ) < Q := by linarith
  have hLogBound_46 : (Q : ℝ) ^ 100 ≤ U := by
    have mvPowerSeriesPderiv_2 : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans hLogNonneg_6
    exact_mod_cast mvPowerSeriesPderiv_2
  have hu : (100 : ℝ) ≤ U := hq.trans ((le_self_pow₀ hq1Aux (by norm_num)).trans hLogBound_46)
  have hu1 : (1 : ℝ) ≤ U := by linarith
  have hut : ∀ k ≤ 60, (U : ℝ) ^ k ≤ t := fun k hk => (pow_le_pow_right₀ hu1 hk).trans hUt
  have ht1Aux : 1 ≤ t := (one_le_pow₀ hu1).trans hUt
  have ht0Aux : 0 ≤ t := by linarith
  have hqt : ∀ k ≤ 300, (Q : ℝ) ^ k ≤ t := fun k hk =>
    calc (Q : ℝ) ^ k ≤ (Q : ℝ) ^ 300 := pow_le_pow_right₀ hq1Aux hk
      _ = ((Q : ℝ) ^ 100) ^ 3 := by ring
      _ ≤ (U : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) hLogBound_46 3
      _ ≤ t := hut 3 (by norm_num)
  rw [h10Aux] at hlt
  have hLamNonneg_2 : (0 : ℝ) ≤ S.lam := S.lam.2
  have hLamLeOne : (1 : ℝ) ≤ S.lam := (one_le_pow₀ ht1Aux).trans htlAux
  have hPowEq_272 : ∀ k ≤ 49, t ^ k ≤ v ^ 2 := fun k hk =>
    calc t ^ k ≤ t ^ 49 := pow_le_pow_right₀ ht1Aux hk
      _ = t ^ 20 * t ^ 29 := by ring
      _ ≤ S.lam * t ^ 29 := by gcongr
      _ ≤ v ^ 2 := hlt
  have hLamEqLeMulOfOneLeRight : (S.lam : ℝ) ≤ v ^ 2 := (le_mul_of_one_le_right hLamNonneg_2 (one_le_pow₀ ht1Aux)).trans hlt
  have htv : t ≤ v := by
    have h2 : t ^ 2 ≤ v ^ 2 := hPowEq_272 2 (by norm_num)
    exact (pow_le_pow_iff_left₀ ht0Aux hv0Aux (by norm_num)).1 h2
  have hv1 : 1 ≤ v := ht1Aux.trans htv
  have hvv : ∀ {a c : ℕ}, a ≤ c → v ^ a ≤ v ^ c := fun h => pow_le_pow_right₀ hv1 h
  have hqv : ∀ k ≤ 300, ∀ m ≠ 0, (Q : ℝ) ^ k ≤ v ^ m := fun k hk m hm =>
    ((hqt k hk).trans htv).trans (le_self_pow₀ hv1 hm)
  have hPowEq_313 : t ≤ v ^ 2 := by simpa using hPowEq_272 1 (by norm_num)
  have hPowEq_314 : v ^ 2 ≤ J := hJvAux ▸ hvv (by norm_num)
  have htJ : t ≤ J := hPowEq_313.trans hPowEq_314
  have hLamEqFieldSimp : (S.lam : ℝ) ≤ J := hLamEqLeMulOfOneLeRight.trans hPowEq_314
  have real60 : ∀ k ≤ 300, (Q : ℝ) ^ k ≤ J := fun k hk => (hqt k hk).trans htJ
  have hρ : (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 2 := Nat.floor_le (by positivity)
  have kAux : (0 : ℝ) ≤ ⌊v ^ 2⌋₊ := Nat.cast_nonneg _
  have hLamEqOneLeMulOfOneLeOfOneLe : 1 ≤ (U : ℝ) ^ 9 * S.lam := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hu1) hLamLeOne
  have isIntegralIntermediateField_3 : ((expLogFinrank S V U J t).ρ : ℝ) ≤ 2 * (U : ℝ) ^ 9 * S.lam := by
    have := Nat.ceil_lt_add_one (R := ℝ) (a := (U : ℝ) ^ 9 * S.lam) (by linarith)
    change ((⌈(U : ℝ) ^ 9 * S.lam⌉₊ : ℕ) : ℝ) ≤ _
    linarith
  have hCeilPosEq_3 : 1 ≤ (expLogFinrank S V U J t).ρ := Nat.ceil_pos.2 (lt_of_lt_of_le one_pos hLamEqOneLeMulOfOneLeOfOneLe)
  have sqrt22 : (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((expLogFinrank S V U J t).ρ : ℝ)) ≤ v ^ 2 :=
    calc (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((expLogFinrank S V U J t).ρ : ℝ))
          ≤ (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * (2 * (U : ℝ) ^ 9 * S.lam)) := by gcongr
      _ = S.lam * ((Q : ℝ) ^ 167 * (2 * (U : ℝ) ^ 9)) := by ring
      _ ≤ S.lam * (t * t) := by
          gcongr
          · exact hqt 167 (by norm_num)
          · calc 2 * (U : ℝ) ^ 9 ≤ U * (U : ℝ) ^ 9 := by gcongr; linarith
              _ = (U : ℝ) ^ 10 := by ring
              _ ≤ t := hut 10 (by norm_num)
      _ ≤ S.lam * t ^ 29 := by
          rw [← sq]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht1Aux (by norm_num)) hLamNonneg_2
      _ ≤ v ^ 2 := hlt
  have mvPowerSeriesPderiv : (Ω.r : ℝ) ≤ U := by exact_mod_cast hHcard_5
  have honeA : varLocalHeight (1 : 𝓞 A.F) ≤ 0 := by
    simpa using (hf (0 : 𝓞 A.F) 0).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
  refine
    { hLe_4 := hParEq_2
      nStrictBound := hn0Aux
      addBd6 := hNLeQ
      flat := ⟨Ω.le.2, Ω.le.2.trans hP.par.size.2.2.2.1⟩
      hJBound := real60 60 (by norm_num)
      powBd15 := ?_
      zilberHeights := ?_
      tr := ?_
      lamBinEnt := ?_
      low := ?_
      lamBinEntropy_2 := ?_
      logBd := ?_
      arithmeticOrder := ?_
      logDetEqMax := ?_
      subA := ?_
      nodes := ?_
      cardGt2 := ?_
      field := ?_
      depth := hP.par.depth.2.2 }
  ·
    change (Q : ℝ) ^ 60 ≤ (S.lam : ℝ)
    exact (hqt 60 (by norm_num)).trans ((le_self_pow₀ ht1Aux (by norm_num)).trans htlAux)
  ·
    change (S.lam : ℝ) ^ 2 / 3 ≤ S.κ ∧ S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2
    rw [hκ, hlam]
    obtain ⟨k1A, k2A, -, k4⟩ := hP.num.zilberHeights
    exact ⟨k1A.trans k2A, k4⟩
  ·
    change S.algIndepEqZero ≤ 1 / (Q : ℝ) ^ 60 ∧ S.η ≤ 1 / (Q : ℝ) ^ 60
    refine ⟨htrAux.trans (one_div_le_one_div_of_le (by positivity) (hqt 60 (by norm_num))), ?_⟩
    rw [hη, hP.num.η, inv_pow, one_div]
    exact inv_anti₀ (by positivity) ((real60 60 (by norm_num)).trans (le_self_pow₀ hJ1 (by norm_num)))
  ·
    change S.lamBinEnt ≤ J / (Q : ℝ) ^ 60
    rw [dualCond_5] at hmgAux
    rw [le_div_iff₀ (by positivity)]
    have h8Aux : (Q : ℝ) ^ 60 ≤ v ^ 8 := hqv 60 (by norm_num) 8 (by norm_num)
    calc S.lamBinEnt * (Q : ℝ) ^ 60 ≤ v ^ 12 * v ^ 8 := mul_le_mul hmgAux h8Aux (by positivity) (by positivity)
      _ = J := by rw [hJvAux]; ring
  ·
    change Q ^ 200 * ⌊J ^ (1 / 10 : ℝ)⌋₊ ≤ S.ratFuncSubmodule ∧ (Q : ℝ) ^ 200 * ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) * J ^ 2 ≤ S.TrdegOverCondition ∧ J ≤ J ^ 2 ∧
        (S.lam : ℝ) ≤ ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ)
    rw [h10Aux]
    have hPowEq_326 : (Q : ℝ) ^ 200 ≤ v ^ 2 := (hqt 200 (by norm_num)).trans hPowEq_313
    have h4 : (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 4 :=
      calc (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ v ^ 2 * v ^ 2 := mul_le_mul hPowEq_326 hρ kAux (by positivity)
        _ = v ^ 4 := by ring
    refine ⟨?_, ?_, le_self_pow₀ hJ1 (by norm_num), ?_⟩
    · have : (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) ≤ S.ratFuncSubmodule := h4.trans (h5 ▸ isLtAux_6)
      exact_mod_cast this
    · rw [hMaxBound_2, hP.num.TrdegOverCondition]
      calc (Q : ℝ) ^ 200 * (⌊v ^ 2⌋₊ : ℝ) * J ^ 2 ≤ v ^ 4 * J ^ 2 := by gcongr
        _ ≤ J * J ^ 2 := by gcongr; exact hJvAux ▸ hvv (by norm_num)
        _ = J ^ 3 := by ring
    · have hN : (S.lam : ℝ) = ((⌈t ^ b⌉₊ : ℕ) : ℝ) := by rw [hlam]; exact hP.num.lam
      rw [hN]
      exact_mod_cast Nat.le_floor (hN ▸ hLamEqLeMulOfOneLeRight)
  ·
    change 0 ≤ S.lamBinEntropy_2 ∧ (Q : ℝ) ^ 20 * S.lamBinEntropy_2 ≤ J ^ 6 ∧ (Q : ℝ) ^ 20 * (((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) * J ^ 2) ≤ S.η * J ^ 6
    rw [h10Aux, hη, hP.num.η]
    have h21 : 24 * (Q : ℝ) ^ 20 ≤ J :=
      calc 24 * (Q : ℝ) ^ 20 ≤ Q * (Q : ℝ) ^ 20 := by gcongr; linarith
        _ = (Q : ℝ) ^ 21 := by ring
        _ ≤ J := real60 21 (by norm_num)
    have memComplSingletonIff : (Q : ℝ) ^ 20 ≤ v ^ 2 := (hqt 20 (by norm_num)).trans hPowEq_313
    refine ⟨hHcard, ?_, ?_⟩
    · calc (Q : ℝ) ^ 20 * S.lamBinEntropy_2 ≤ (Q : ℝ) ^ 20 * (24 * J ^ 5) := by gcongr
        _ = (24 * (Q : ℝ) ^ 20) * J ^ 5 := by ring
        _ ≤ J * J ^ 5 := by gcongr
        _ = J ^ 6 := by ring
    · have extAux_18 : J⁻¹ ^ 2 * J ^ 6 = J ^ 4 := by
        have : J ≠ 0 := by linarith
        field_simp
      rw [extAux_18]
      calc (Q : ℝ) ^ 20 * ((⌊v ^ 2⌋₊ : ℝ) * J ^ 2) ≤ v ^ 2 * (v ^ 2 * J ^ 2) := by gcongr
        _ = v ^ 4 * J ^ 2 := by ring
        _ ≤ J ^ 2 * J ^ 2 := by
            gcongr; rw [hJvAux, ← pow_mul]; exact hvv (by norm_num)
        _ = J ^ 4 := by ring
  ·
    change (Q : ℝ) ^ 60 * J ^ 6 < S.card
    calc (Q : ℝ) ^ 60 * J ^ 6 ≤ J * J ^ 6 := by gcongr; exact real60 60 (by norm_num)
      _ = J ^ 7 := by ring
      _ < J ^ 8 := pow_lt_pow_right₀ (by linarith) (by norm_num)
      _ ≤ S.card := hcard
  ·
    change 0 < Real.exp (-10 * t) ∧ (Q : ℝ) ^ 80 * 2 ^ Ω.r * Real.exp (n * S.real18 - t ^ 2) ≤ Real.exp (-10 * t)
    rw [hValueNonneg_30, hP.num.real18]
    refine ⟨Real.exp_pos _, ?_⟩
    have hrtImpl : (Ω.r : ℝ) ≤ t := by linarith [hut 1 (by norm_num), pow_one (U : ℝ)]
    have hAddNeZero : (2 : ℝ) ^ Ω.r ≤ Real.exp t :=
      calc (2 : ℝ) ^ Ω.r ≤ Real.exp 1 ^ Ω.r := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
        _ = Real.exp (Ω.r * 1) := (Real.exp_nat_mul 1 Ω.r).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 (by linarith)
    have hExpEq_33 : (Q : ℝ) ^ 80 ≤ Real.exp t := (hqt 80 (by norm_num)).trans (by linarith [Real.add_one_le_exp t])
    have hlinAux : (n : ℝ) * (11 * t) - t ^ 2 ≤ -20 * t :=
      calc (n : ℝ) * (11 * t) - t ^ 2 = t * (11 * n - t) := by ring
        _ ≤ t * (-20) := mul_le_mul_of_nonneg_left (by linarith) ht0Aux
        _ = -20 * t := by ring
    calc (Q : ℝ) ^ 80 * 2 ^ Ω.r * Real.exp (n * (11 * t) - t ^ 2)
          ≤ Real.exp t * Real.exp t * Real.exp (-20 * t) := by
          gcongr
      _ = Real.exp (-18 * t) := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-10 * t) := Real.exp_le_exp.2 (by linarith)
  ·
    change 1 ≤ t ^ 2 ∧ 0 ≤ S.real18 ∧ t ^ 2 + S.real18 ≤ J / (Q : ℝ) ^ 60 ∧ J / (Q : ℝ) ^ 12 + 3 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 + 3 * t ^ 2 ∧
        J / (Q : ℝ) ^ 12 + 3 * t ^ 2 ≤ 2 * (J / (Q : ℝ) ^ 12) ∧ 0 ≤ Ω.x
    rw [hValueNonneg_30, hP.num.real18]
    refine ⟨one_le_pow₀ ht1Aux, by linarith, ?_, le_rfl, ?_, (Real.log_nonneg (le_max_left _ _)).trans (Ω.le.1 ∅)⟩
    · rw [le_div_iff₀ (by positivity)]
      calc (t ^ 2 + 11 * t) * (Q : ℝ) ^ 60 ≤ (12 * t ^ 2) * (Q : ℝ) ^ 60 := by
            gcongr; linarith [le_self_pow₀ ht1Aux two_ne_zero]
        _ = t ^ 2 * (12 * (Q : ℝ) ^ 60) := by ring
        _ ≤ t ^ 2 * t := by
            gcongr
            calc 12 * (Q : ℝ) ^ 60 ≤ Q * (Q : ℝ) ^ 60 := by gcongr; linarith
              _ = (Q : ℝ) ^ 61 := by ring
              _ ≤ t := hqt 61 (by norm_num)
        _ = t ^ 3 := by ring
        _ ≤ J := (hPowEq_272 3 (by norm_num)).trans hPowEq_314
    · have hkeyAux : 3 * t ^ 2 ≤ J / (Q : ℝ) ^ 12 := by
        rw [le_div_iff₀ (by positivity)]
        calc 3 * t ^ 2 * (Q : ℝ) ^ 12 = t ^ 2 * (3 * (Q : ℝ) ^ 12) := by ring
          _ ≤ t ^ 2 * (Q * (Q : ℝ) ^ 12) := by gcongr; linarith
          _ = t ^ 2 * (Q : ℝ) ^ 13 := by ring
          _ ≤ t ^ 2 * t := by gcongr; exact hqt 13 (by norm_num)
          _ = t ^ 3 := by ring
          _ ≤ J := (hPowEq_272 3 (by norm_num)).trans hPowEq_314
      linarith
  ·
    intro P hPW
    obtain ⟨p1, p2⟩ := hP.num.subA P.1 (hP.above.mem P hPW)
    refine ⟨?_, p2⟩
    change (S.lam : ℝ) ^ 3 ≤ ((P.1 : ℕ) : ℝ)
    calc (S.lam : ℝ) ^ 3 ≤ J ^ 3 := pow_le_pow_left₀ hLamNonneg_2 hLamEqFieldSimp 3
      _ ≤ J ^ 10 := pow_le_pow_right₀ hJ1 (by norm_num)
      _ ≤ _ := p1
  ·
    change Q ^ 122 ≤ Q ^ 122 ∧ Q ^ 122 * (Q ^ 45 * (expLogFinrank S V U J t).ρ) ≤ ⌊J ^ (1 / 10 : ℝ)⌋₊ ∧
      ((Q ^ 122 : ℕ) : ℝ) * J ^ (5 / 4 : ℝ) ≤ J ^ 2 ∧ 2 * Q ^ 122 < S.pmin ∧ ((Q ^ 122 : ℕ) : ℝ) ≤ Real.exp (t ^ 2) ∧
      logAux_6 S.c₀ (Q ^ 122) (Q ^ 45 * (expLogFinrank S V U J t).ρ) (Q ^ 122) ≤ J ∧
      20 * (((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ)) ^ 2 * J ≤ J ^ 2 ∧ ((⌊J ^ (1 / 10 : ℝ)⌋₊ : ℕ) : ℝ) ≤ J
    rw [h10Aux, hLogEqLogLeSubOneOfPos]
    have hAckBoundEqMulLeOfLeOneLeft : (⌊v ^ 2⌋₊ : ℝ) ≤ J := hρ.trans hPowEq_314
    refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, hAckBoundEqMulLeOfLeOneLeft⟩
    · apply Nat.le_floor
      push_cast
      exact sqrt22
    · push_cast
      have dep131 : (Q : ℝ) ^ 122 ≤ v ^ 15 := hqv 122 (by norm_num) 15 (by norm_num)
      calc (Q : ℝ) ^ 122 * v ^ 25 ≤ v ^ 15 * v ^ 25 := by gcongr
        _ = J ^ 2 := by rw [hJvAux]; ring
    · rw [hPowEq_31]
      have hp : (2 * (Q : ℝ) ^ 122) < S₀.pmin :=
        calc 2 * (Q : ℝ) ^ 122 < Q * (Q : ℝ) ^ 122 := by gcongr; linarith
          _ = (Q : ℝ) ^ 123 := by ring
          _ ≤ J := real60 123 (by norm_num)
          _ ≤ J ^ 10 := le_self_pow₀ hJ1 (by norm_num)
          _ ≤ S₀.pmin := hP.num.pmin
      exact_mod_cast hp
    · push_cast
      calc (Q : ℝ) ^ 122 ≤ t := hqt 122 (by norm_num)
        _ ≤ t ^ 2 := le_self_pow₀ ht1Aux (by norm_num)
        _ ≤ Real.exp (t ^ 2) := by linarith [Real.add_one_le_exp (t ^ 2)]
    · rw [hc₀]
      unfold logAux_6
      push_cast
      have hClBallMem : (0 : ℝ) ≤ (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((expLogFinrank S V U J t).ρ : ℝ)) := by
        positivity
      generalize (Q : ℝ) ^ 122 * ((Q : ℝ) ^ 45 * ((expLogFinrank S V U J t).ρ : ℝ)) = X at hClBallMem sqrt22 ⊢
      have hc : 4000 * (Q : ℝ) ^ 122 ≤ v ^ 14 :=
        calc 4000 * (Q : ℝ) ^ 122 ≤ Q * Q * (Q : ℝ) ^ 122 := by gcongr; nlinarith
          _ = (Q : ℝ) ^ 124 := by ring
          _ ≤ v ^ 14 := hqv 124 (by norm_num) 14 (by norm_num)
      calc (2000 : ℝ) * X ^ 2 * Real.log (2 * (Q : ℝ) ^ 122 * X)
            ≤ 2000 * X ^ 2 * (2 * (Q : ℝ) ^ 122 * X) := mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity)) (by positivity)
        _ = (4000 * (Q : ℝ) ^ 122) * X ^ 3 := by ring
        _ ≤ v ^ 14 * (v ^ 2) ^ 3 := by gcongr
        _ = J := by rw [hJvAux]; ring
    · calc 20 * (⌊v ^ 2⌋₊ : ℝ) ^ 2 * J ≤ 20 * (v ^ 2) ^ 2 * J := by gcongr
        _ ≤ v ^ 20 * J := by
            gcongr
            calc 20 * (v ^ 2) ^ 2 ≤ v * v ^ 4 := by rw [← pow_mul]; gcongr; linarith
              _ = v ^ 5 := by ring
              _ ≤ v ^ 20 := hvv (by norm_num)
        _ = J ^ 2 := by rw [← hJvAux]; ring
  ·
    change Q ^ 45 * (expLogFinrank S V U J t).ρ ≤ Q ^ 45 * (expLogFinrank S V U J t).ρ ∧
      1 ≤ (expLogFinrank S V U J t).ρ ∧ (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 * J ≤ J ^ (5 / 4 : ℝ) ∧
      6 * √(((Q ^ 45 * (expLogFinrank S V U J t).ρ : ℕ) : ℝ)) ≤ (S.lam : ℝ) / (Q : ℝ) ^ 60
    refine ⟨le_rfl, hCeilPosEq_3, ?_, ?_⟩
    · rw [hLogEqLogLeSubOneOfPos]
      have h4 : (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 ≤ v ^ 4 :=
        calc (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 ≤ t ^ 58 * (S.lam : ℝ) ^ 2 := by
              gcongr; exact (hqt 30 (by norm_num)).trans (le_self_pow₀ ht1Aux (by norm_num))
          _ = ((S.lam : ℝ) * t ^ 29) ^ 2 := by ring
          _ ≤ (v ^ 2) ^ 2 := by gcongr
          _ = v ^ 4 := by ring
      calc (Q : ℝ) ^ 30 * (S.lam : ℝ) ^ 2 * J ≤ v ^ 4 * v ^ 20 := by rw [hJvAux]; gcongr
        _ = v ^ 24 := by ring
        _ ≤ v ^ 25 := hvv (by norm_num)
    · push_cast
      have hPowEq_29 : (0 : ℝ) < 6 * (Q : ℝ) ^ 60 := by positivity
      have hs : √((Q : ℝ) ^ 45 * ((expLogFinrank S V U J t).ρ : ℝ)) ≤ (S.lam : ℝ) / (6 * (Q : ℝ) ^ 60) := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [div_pow, le_div_iff₀ (by positivity)]
        have hLamEq_7 : 72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 ≤ S.lam :=
          calc 72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 ≤ Q * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9 := by
                gcongr; linarith
            _ = (Q : ℝ) ^ 166 * (U : ℝ) ^ 9 := by ring
            _ ≤ t * t := by gcongr; exacts [hqt 166 (by norm_num), hut 9 (by norm_num)]
            _ = t ^ 2 := by ring
            _ ≤ t ^ 20 := pow_le_pow_right₀ ht1Aux (by norm_num)
            _ ≤ S.lam := htlAux
        calc (Q : ℝ) ^ 45 * ((expLogFinrank S V U J t).ρ : ℝ) * (6 * (Q : ℝ) ^ 60) ^ 2
              ≤ (Q : ℝ) ^ 45 * (2 * (U : ℝ) ^ 9 * S.lam) * (6 * (Q : ℝ) ^ 60) ^ 2 := by gcongr
          _ = S.lam * (72 * (Q : ℝ) ^ 165 * (U : ℝ) ^ 9) := by ring
          _ ≤ S.lam * S.lam := by gcongr
          _ = (S.lam : ℝ) ^ 2 := by ring
      calc 6 * √((Q : ℝ) ^ 45 * ((expLogFinrank S V U J t).ρ : ℝ))
            ≤ 6 * ((S.lam : ℝ) / (6 * (Q : ℝ) ^ 60)) := by gcongr
        _ = (S.lam : ℝ) / (Q : ℝ) ^ 60 := by field_simp
  ·
    change logFinrank_2 A.F ≤ J ∧ (Ω.r : ℝ) ≤ J / (Q : ℝ) ∧ ∀ I, varLocalHeight (Ω.mon I) ≤ if I = ∅ then 0 else Ω.x
    refine ⟨hP.par.size.2.2.1, ?_, fun I => by
      split_ifs with hI
      exacts [by rw [hI, Ω.one]; exact honeA, Ω.le.1 I]⟩
    rw [le_div_iff₀ hq0Aux]
    calc (Ω.r : ℝ) * Q ≤ U * U := by
          gcongr; exact_mod_cast (le_self_pow₀ hq1Aux (by norm_num)).trans hLogBound_46
      _ = (U : ℝ) ^ 2 := by ring
      _ ≤ J := (hut 2 (by norm_num)).trans htJ
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M45679
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16)
/-- 逐步推得 univFilter_9 top o ≤ ∑ α, o α。 -/ private theorem topLeSum_3 {σ B : Type} [Fintype σ] [Fintype B]
    {top : B → σ} (htop : Function.Injective top) (o : σ → ℕ) : univFilter_9 top o ≤ ∑ α, o α := by
  classical
  unfold univFilter_9
  calc (Finset.univ.filter fun β => o (top β) ≠ 0).card
      ≤ ∑ β ∈ Finset.univ.filter (fun β => o (top β) ≠ 0), o (top β) := by
        rw [Finset.card_eq_sum_ones]
        exact Finset.sum_le_sum fun β hβ =>
          Nat.one_le_iff_ne_zero.2 (Finset.mem_filter.1 hβ).2
    _ ≤ ∑ β, o (top β) := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = ∑ α ∈ Finset.univ.image top, o α := (Finset.sum_image fun _ _ _ _ h => htop h).symm
    _ ≤ ∑ α, o α := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
section Units
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 证明 (100 : ℝ) ≤ L.U。 -/
private theorem arithmeticAllDegreesFormLe (hN : L.FieldEqSubmatrixCond) : (100 : ℝ) ≤ L.U := by exact_mod_cast hN.arithmeticAllDegreesFormLe.1
/-- 逐步推得 (1 : ℝ) ≤ L.S.lam。 -/ private theorem lamBound_3 (hN : L.FieldEqSubmatrixCond) : (1 : ℝ) ≤ L.S.lam :=
  (one_le_pow₀ (by linarith [arithmeticAllDegreesFormLe hN])).trans hN.lam.1
/-- 给出 (L.ρ : ℝ) 的上界。 -/ private theorem valuationLeOne_9 (hN : L.FieldEqSubmatrixCond) : (L.ρ : ℝ) ≤ 2 * (L.U : ℝ) ^ 9 * L.S.lam := by
  have hu := arithmeticAllDegreesFormLe hN
  have h₁ : 1 ≤ (L.U : ℝ) ^ 9 * L.S.lam := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (lamBound_3 hN)
  have h₂ : (L.ρ : ℝ) < (L.U : ℝ) ^ 9 * L.S.lam + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith
/-- 给出 (L.U : ℝ) ^ 15 * L.ρ 的上界。 -/ private theorem powBoundAux_1593 (hN : L.FieldEqSubmatrixCond) : (L.U : ℝ) ^ 15 * L.ρ ≤ L.S.ratFuncSubmodule := by
  exact_mod_cast hN.low.1
/-- 给出 8 * (L.S.ratFuncSubmodule : ℝ) * L.S.η 的上界。 -/ private theorem mulLeOne_17 (hN : L.FieldEqSubmatrixCond) : 8 * (L.S.ratFuncSubmodule : ℝ) * L.S.η ≤ 1 := by
  have h := hN.low.2.2.1
  have hη := L.S.hValuePos_2
  have h₀ : 0 ≤ 8 * (L.S.ratFuncSubmodule : ℝ) * L.S.η := by positivity
  have h₁ := Real.sq_sqrt h₀
  unfold SubRead.algIndepEqZero at h
  nlinarith [Real.sqrt_nonneg (8 * (L.S.ratFuncSubmodule : ℝ) * L.S.η)]
/-- 用线性估计证明 (L.U : ℝ) ^ 36 * (1 + L.U) ≤ L.J。 -/ private theorem hJBound (hN : L.FieldEqSubmatrixCond) : (L.U : ℝ) ^ 36 * (1 + L.U) ≤ L.J :=
  le_trans (mul_le_mul_of_nonneg_left (by linarith [hN.size.2.2.1, hN.size.2.2.2])
    (pow_nonneg (by linarith [arithmeticAllDegreesFormLe hN]) 36)) hN.size.1
/-- 用多项式估计证明 1 ≤ L.J。 -/ private theorem oneBound_6 (hN : L.FieldEqSubmatrixCond) : 1 ≤ L.J := by
  have hu := arithmeticAllDegreesFormLe hN
  have h₁ : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  nlinarith [hJBound hN]
/-- 证明 L.top 非负。 -/ private theorem topNonneg_2 (hN : L.FieldEqSubmatrixCond) : 0 ≤ L.top := by
  have := oneBound_6 hN
  unfold LiftData.top
  positivity
end Units
section Bounds
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 以 (L.U : ℝ) ^ 13 * (L.ε / 2) 为上界。 -/ private theorem powBoundAux_1370 (hN : L.FieldEqSubmatrixCond) {μ : ℝ}
    (hμ : μ ≤ L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2)) : √(4 * ((L.U : ℝ) ^ 13 * L.ρ) * L.S.η) + √(2 * (L.U : ℝ) ^ 13 * μ) ≤ (L.U : ℝ) ^ 13 * (L.ε / 2) := by
  have hu := arithmeticAllDegreesFormLe hN
  have hl := lamBound_3 hN
  have hη := L.S.hValuePos_2
  have hrm := mulLeOne_17 hN
  have hρ := powBoundAux_1593 hN
  have e₁ : √(4 * ((L.U : ℝ) ^ 13 * L.ρ) * L.S.η) ≤ 1 := by
    have h₁ : (L.U : ℝ) ^ 13 * L.ρ ≤ L.S.ratFuncSubmodule := le_trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith) (by norm_num : 13 ≤ 15)) (Nat.cast_nonneg _)) hρ
    have h₂ : 4 * ((L.U : ℝ) ^ 13 * L.ρ) * L.S.η ≤ 1 := by
      nlinarith [mul_le_mul_of_nonneg_right h₁ hη.le]
    exact (Real.sqrt_le_sqrt h₂).trans_eq Real.sqrt_one
  have e₂ : √(2 * (L.U : ℝ) ^ 13 * μ) ≤ (L.U : ℝ) ^ 8 * L.S.lam / 4 := by
    have h₂ : 2 * (L.U : ℝ) ^ 13 * μ ≤ ((L.U : ℝ) ^ 8 * L.S.lam / 4) ^ 2 := by
      calc 2 * (L.U : ℝ) ^ 13 * μ ≤ 2 * (L.U : ℝ) ^ 13 * (L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2)) := by
            gcongr
        _ = 4 / 5 * (L.U : ℝ) ^ 14 * (L.S.lam : ℝ) ^ 2 := by ring
        _ ≤ (L.U : ℝ) ^ 2 / 16 * (L.U : ℝ) ^ 14 * (L.S.lam : ℝ) ^ 2 := by
          have h : (4 / 5 : ℝ) ≤ (L.U : ℝ) ^ 2 / 16 := by nlinarith
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity))
            (by positivity)
        _ = ((L.U : ℝ) ^ 8 * L.S.lam / 4) ^ 2 := by ring
    exact (Real.sqrt_le_sqrt h₂).trans_eq (Real.sqrt_sq (by positivity))
  have e₃ : 1 ≤ (L.U : ℝ) ^ 8 * L.S.lam / 4 := by
    have : (100 : ℝ) ≤ (L.U : ℝ) ^ 8 := hu.trans (le_self_pow₀ (by linarith) (by norm_num))
    nlinarith
  have e₄ : (L.U : ℝ) ^ 13 * (L.ε / 2) = (L.U : ℝ) ^ 8 * L.S.lam / 2 := by
    have : (L.U : ℝ) ≠ 0 := by positivity
    unfold LiftData.ε
    field_simp
  rw [e₄]
  linarith
/-- 给出 logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) 的上界。 -/ private theorem logBd9 (hN : L.FieldEqSubmatrixCond) :
    logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ (L.U : ℝ) ^ 13 * L.h / 3 := by
  have hu := arithmeticAllDegreesFormLe hN
  have hl := lamBound_3 hN
  have hρ := powBoundAux_1593 hN
  have hc := L.S.bGt.nonneg
  have hmgAux := hN.powLeAdd
  unfold logAux_6 LiftData.h
  push_cast
  set u : ℝ := (L.U : ℝ) with starProjectionAux
  set ρ : ℝ := (L.ρ : ℝ) with faAux_2
  set lam : ℝ := (L.S.lam : ℝ) with lamAux_115
  set R : ℝ := (L.S.ratFuncSubmodule : ℝ) with maxAux_118
  have minimalPeriodA : 0 < u := by linarith
  have diffExp : Real.log (2 * u ^ 13 * (u ^ 13 * ρ)) ≤ 2 * u ^ 13 * (u ^ 13 * ρ) := Real.log_le_self (by positivity)
  have h₁ : L.S.c₀ * (u ^ 13 * ρ) ^ 2 * Real.log (2 * u ^ 13 * (u ^ 13 * ρ)) ≤ 2 * (L.S.c₀ * u ^ 52 * ρ ^ 3) := by
    calc _ ≤ L.S.c₀ * (u ^ 13 * ρ) ^ 2 * (2 * u ^ 13 * (u ^ 13 * ρ)) := by gcongr
      _ = _ := by ring
  have h₂ : u ^ 45 * ρ ^ 3 ≤ R ^ 3 := by
    calc u ^ 45 * ρ ^ 3 = (u ^ 15 * ρ) ^ 3 := by ring
      _ ≤ R ^ 3 := pow_le_pow_left₀ (by positivity) hρ 3
  have h₃ : L.S.c₀ * u ^ 105 * ρ ^ 3 ≤ L.J := by
    calc L.S.c₀ * u ^ 105 * ρ ^ 3 = u ^ 60 * (L.S.c₀ * (u ^ 45 * ρ ^ 3)) := by ring
      _ ≤ u ^ 60 * (L.S.c₀ * R ^ 3) := by gcongr
      _ ≤ L.J := hmgAux
  have h₄ : 2 * (L.S.c₀ * u ^ 52 * ρ ^ 3) ≤ L.S.c₀ * u ^ 105 * ρ ^ 3 := by
    have : (2 : ℝ) ≤ u ^ 53 := le_trans (by norm_num) (hu.trans (le_self_pow₀ (by linarith) (by norm_num)))
    calc 2 * (L.S.c₀ * u ^ 52 * ρ ^ 3) ≤ u ^ 53 * (L.S.c₀ * u ^ 52 * ρ ^ 3) := by gcongr
      _ = _ := by ring
  have hJ₁ := oneBound_6 hN
  have h₅ : L.J ≤ u ^ 13 * (lam ^ 2 * L.J / u ^ 3) / 3 := by
    have e : u ^ 13 * (lam ^ 2 * L.J / u ^ 3) / 3 = u ^ 10 * lam ^ 2 / 3 * L.J := by
      field_simp
    have : 1 ≤ u ^ 10 * lam ^ 2 / 3 := by
      have h₆ : (100 : ℝ) ≤ u ^ 10 := hu.trans (le_self_pow₀ (by linarith) (by norm_num))
      have h₇ : 1 ≤ lam ^ 2 := one_le_pow₀ hl
      nlinarith
    rw [e]
    nlinarith
  linarith
/-- 以 (L.U : ℝ) ^ 14 * L.top 为上界。 -/ private theorem topBound_6 (hN : L.FieldEqSubmatrixCond) :
    (L.U : ℝ) ^ 13 * L.top + logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ (L.U : ℝ) ^ 14 * L.top := by
  have hu := arithmeticAllDegreesFormLe hN
  have hl := lamBound_3 hN
  have hJA := oneBound_6 hN
  have hm := logBd9 hN
  unfold LiftData.h at hm
  unfold LiftData.top
  set u : ℝ := (L.U : ℝ) with starProjectionAux
  set lam : ℝ := (L.S.lam : ℝ) with lamAux_115
  have minimalPeriodA : 0 < u := by linarith
  have e : u ^ 13 * (lam ^ 2 * L.J / u ^ 3) / 3 = u ^ 10 * (lam ^ 2 * L.J) / 3 := by
    field_simp
  rw [e] at hm
  have hp : 0 ≤ lam ^ 2 * L.J := by positivity
  have h₁ : u ^ 10 * (lam ^ 2 * L.J) / 3 ≤ u ^ 14 * (lam ^ 2 * L.J) := by
    have h₃ : u ^ 10 ≤ u ^ 14 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h₄ := mul_le_mul_of_nonneg_right h₃ hp
    have h₅ : 0 ≤ u ^ 10 * (lam ^ 2 * L.J) := by positivity
    linarith
  have h₂ : u ^ 13 * (u * lam ^ 2 * L.J) + u ^ 14 * (lam ^ 2 * L.J) ≤ u ^ 14 * (u * lam ^ 2 * L.J) := by
    have e₁ : u ^ 13 * (u * lam ^ 2 * L.J) = u ^ 14 * (lam ^ 2 * L.J) := by ring
    have e₂ : u ^ 14 * (u * lam ^ 2 * L.J) = u * (u ^ 14 * (lam ^ 2 * L.J)) := by ring
    rw [e₁, e₂]
    nlinarith [mul_nonneg (pow_nonneg minimalPeriodA.le 14) hp]
  linarith
/-- 以 (L.U : ℝ) ^ 45 * L.top 为上界。 -/ private theorem topBd4 (hN : L.FieldEqSubmatrixCond) {s : A.psIdl} (hs : varLocalHeight s ≤ 2 * L.J) :
    (L.U : ℝ) ^ 13 * L.top + 4 * ((L.U : ℝ) ^ 13 * L.ρ) ^ 2 * varLocalHeight s + 2 * ((L.U : ℝ) ^ 13 * L.ρ) * logFinrank_2 A.F +
        logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ (L.U : ℝ) ^ 45 * L.top := by
  have hu := arithmeticAllDegreesFormLe hN
  have hl := lamBound_3 hN
  have hJA := oneBound_6 hN
  have hρ := valuationLeOne_9 hN
  have hfl := hN.size.2.1
  have hm := topBound_6 hN
  unfold LiftData.top at hm ⊢
  set u : ℝ := (L.U : ℝ) with starProjectionAux
  set ρ : ℝ := (L.ρ : ℝ) with faAux_2
  set lam : ℝ := (L.S.lam : ℝ) with lamAux_115
  have minimalPeriodA : 0 < u := by linarith
  have hOneBound_25 : 0 ≤ ρ := Nat.cast_nonneg _
  have hq : 0 ≤ lam ^ 2 * L.J := by positivity
  have h₁ : (u ^ 13 * ρ) ^ 2 ≤ 4 * u ^ 44 * lam ^ 2 := by
    calc (u ^ 13 * ρ) ^ 2 ≤ (u ^ 13 * (2 * u ^ 9 * lam)) ^ 2 := by gcongr
      _ = 4 * u ^ 44 * lam ^ 2 := by ring
  have h₂ : 4 * (u ^ 13 * ρ) ^ 2 * varLocalHeight s ≤ 32 * u ^ 44 * (lam ^ 2 * L.J) := by
    calc 4 * (u ^ 13 * ρ) ^ 2 * varLocalHeight s ≤ 4 * (u ^ 13 * ρ) ^ 2 * (2 * L.J) := by gcongr
      _ ≤ 4 * (4 * u ^ 44 * lam ^ 2) * (2 * L.J) := by gcongr
      _ = 32 * u ^ 44 * (lam ^ 2 * L.J) := by ring
  have h₃ : 2 * (u ^ 13 * ρ) * logFinrank_2 A.F ≤ 4 * u ^ 44 * (lam ^ 2 * L.J) := by
    have h₄ : u ^ 22 ≤ u ^ 44 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h₅ : lam ≤ lam ^ 2 := by nlinarith
    calc 2 * (u ^ 13 * ρ) * logFinrank_2 A.F ≤ 2 * (u ^ 13 * ρ) * L.J := by gcongr
      _ ≤ 2 * (u ^ 13 * (2 * u ^ 9 * lam)) * L.J := by gcongr
      _ = 4 * u ^ 22 * (lam * L.J) := by ring
      _ ≤ 4 * u ^ 44 * (lam ^ 2 * L.J) := by gcongr
  have h₆ : u ^ 14 * (u * lam ^ 2 * L.J) ≤ u ^ 44 * (lam ^ 2 * L.J) := by
    have : u ^ 15 ≤ u ^ 44 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc u ^ 14 * (u * lam ^ 2 * L.J) = u ^ 15 * (lam ^ 2 * L.J) := by ring
      _ ≤ u ^ 44 * (lam ^ 2 * L.J) := by gcongr
  have h₇ : 37 * (u ^ 44 * (lam ^ 2 * L.J)) ≤ u ^ 45 * (u * lam ^ 2 * L.J) := by
    have : (37 : ℝ) ≤ u ^ 2 := by nlinarith
    calc 37 * (u ^ 44 * (lam ^ 2 * L.J)) ≤ u ^ 2 * (u ^ 44 * (lam ^ 2 * L.J)) := by gcongr
      _ = u ^ 45 * (u * lam ^ 2 * L.J) := by ring
  have h₈ : 0 ≤ u ^ 13 * (u * lam ^ 2 * L.J) := by positivity
  linarith
/-- 给出 varLocalHeight s + (L.U : ℝ) ^ 13 + 1 的上界。 -/ private theorem zModBd2 (hN : L.FieldEqSubmatrixCond) {s : A.psIdl} (hs : varLocalHeight s ≤ 2 * L.J) :
    varLocalHeight s + (L.U : ℝ) ^ 13 + 1 ≤ 3 * L.J := by
  have hu := arithmeticAllDegreesFormLe hN
  have hJA := hJBound hN
  have h₁ : (L.U : ℝ) ^ 13 ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h₂ : (1 : ℝ) ≤ (L.U : ℝ) ^ 36 := one_le_pow₀ (by linarith)
  have h₃ : 0 ≤ (L.U : ℝ) ^ 36 * L.U := by positivity
  nlinarith
/-- 以 L.μ₁ / 2 为上界。 -/ private theorem topBound_17 (hN : L.FieldEqSubmatrixCond) :
    4 * ((L.U : ℝ) ^ 13 * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η + 2 * (L.U : ℝ) ^ 13 * (3 * L.J) ≤ L.μ₁ / 2 := by
  have hu := arithmeticAllDegreesFormLe hN
  have hρ := powBoundAux_1593 hN
  have hJA := oneBound_6 hN
  have hη := L.S.hValuePos_2
  have htop := topNonneg_2 hN
  obtain ⟨-, hμ, hμ', -⟩ := hN.lamBinEntropy_2
  set u : ℝ := (L.U : ℝ) with starProjectionAux
  set ρ : ℝ := (L.ρ : ℝ) with faAux_2
  have minimalPeriodA : 0 < u := by linarith
  have h₁ : 4 * (u ^ 13 * ρ) * (u ^ 14 * L.top) / L.S.η ≤ L.μ₁ / 4 := by
    have h₂ : 4 * (u ^ 27 * ρ) ≤ 10 * (u ^ 14 * L.S.ratFuncSubmodule) := by
      have h₃ : u ^ 27 * ρ ≤ u ^ 12 * L.S.ratFuncSubmodule := by
        calc u ^ 27 * ρ = u ^ 12 * (u ^ 15 * ρ) := by ring
          _ ≤ u ^ 12 * L.S.ratFuncSubmodule := by gcongr
      have h₄ : u ^ 12 * (L.S.ratFuncSubmodule : ℝ) ≤ u ^ 14 * L.S.ratFuncSubmodule := by
        gcongr
        · linarith
        · norm_num
      have h₅ : 0 ≤ u ^ 14 * (L.S.ratFuncSubmodule : ℝ) := by positivity
      linarith
    calc 4 * (u ^ 13 * ρ) * (u ^ 14 * L.top) / L.S.η = 4 * (u ^ 27 * ρ) * (L.top / L.S.η) := by
          ring
      _ ≤ 10 * (u ^ 14 * L.S.ratFuncSubmodule) * (L.top / L.S.η) := by gcongr
      _ = 40 * L.S.ratFuncSubmodule * (u ^ 14 * L.top) / L.S.η / 4 := by ring
      _ ≤ L.μ₁ / 4 := by gcongr
  have h₅ : 2 * u ^ 13 * (3 * L.J) ≤ L.μ₁ / 4 := by
    have h₆ : (24 : ℝ) ≤ u ^ 2 := by nlinarith
    have h₇ : 0 ≤ u ^ 13 * L.J := by positivity
    calc 2 * u ^ 13 * (3 * L.J) = 6 * (u ^ 13 * L.J) := by ring
      _ ≤ u ^ 2 / 4 * (u ^ 13 * L.J) := by gcongr; linarith
      _ = u ^ 15 * L.J / 4 := by ring
      _ ≤ u ^ 15 * L.J ^ 2 / 4 := by gcongr; nlinarith
      _ ≤ L.μ₁ / 4 := by gcongr
  linarith
end Bounds
/-- 利用外延性证明条件 TypCondCond_10。 -/ theorem topBot_11 : TypCondCond_10 := by
  intro finishAux finishAux_11 codeEquivFin A n L hN 𝒜 σ _ _ _ _ B _ Z w o top bot y g c m hle hsum hplAux hy
    parAux_21
  have hM := finishAux L.S
  have hU₀ : 0 < L.U := by have := hN.arithmeticAllDegreesFormLe.1; omega
  obtain ⟨-, -, -, -, hLogEqPosLogEqZeroIff⟩ := codeEquivFin L.S o hle
  obtain ⟨hint, hENNRealGt⟩ := hLogEqPosLogEqZeroIff top bot hplAux
  have elimNode : ∀ v : Fin (L.U ^ 13), |(-(((v : ℕ) : ℤ) + 1))| ≤ ((L.U ^ 13 : ℕ) : ℤ) := fun v => by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact_mod_cast Nat.succ_le_of_lt v.2
  have hex : Nonempty (A.MvPBall (L.U ^ 13) L.ρ (L.U ^ 13) (fun v => -((v : ℕ) + 1))
      fun v => g v • y) := L.S.bGt.evalEqMap.cardAux_4 (L.U ^ 13) L.ρ (L.U ^ 13) _ _ (fun v v' h => Fin.ext (by simpa using h))
      elimNode (Nat.one_le_pow _ _ hU₀) fun v => ⟨hy.1.valStrictBd (g v), TransIsLtOne.mapTopBot hy.2.1 (g v)⟩
  obtain ⟨C⟩ := hex
  refine ⟨C, fun s hs hsN => ?_⟩
  have hSNeAdd : ∀ v : Fin (L.U ^ 13), s ≠ ((-(((v : ℕ) : ℤ) + 1) : ℤ) : A.psIdl) := fun v => hsN v v.2
  have hSLeMul_2 : ∑ v : Fin (L.U ^ 13), A.D (g v • y) ≤ (L.U : ℝ) ^ 13 * L.top := by
    have hDv : ∀ v, A.D (g v • y) = A.D y := fun v => A.actAbsEq (g v) hy.1
    rw [Finset.sum_congr rfl fun v _ => hDv v, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left hy.2.2 (by positivity)
  have hX : ∑ v : Fin (L.U ^ 13), A.D (g v • y) + logAux_6 L.S.c₀ (L.U ^ 13) L.ρ (L.U ^ 13) ≤ (L.U : ℝ) ^ 14 * L.top := by
    have := topBound_6 hN
    linarith
  have hT : varLocalHeight s + ((L.U ^ 13 : ℕ) : ℝ) + 1 ≤ 3 * L.J := by
    push_cast
    exact zModBd2 hN hs
  have hμ : (univFilter_9 top o : ℝ) * L.S.κ ≤ L.U * (2 / 5 * (L.S.lam : ℝ) ^ 2) := by
    have h₁ : (univFilter_9 top o : ℝ) ≤ L.U := by
      exact_mod_cast (topLeSum_3 (hplAux.1.comp Sum.inl_injective) o).trans hsum
    exact mul_le_mul h₁ hN.lam.2.2 L.S.hValueNonneg_3 (Nat.cast_nonneg _)
  have hSLeUniv := finishAux_11 L.S Z w (cardIffValEq o) top bot C s (c * L.ε) (95 * L.π) m
    ((L.U : ℝ) ^ 14 * L.top) (3 * L.J) (univFilter_9 top o * L.S.κ) hplAux.1 hint hENNRealGt.le hSNeAdd
    hN.low.2.2.2 hX hT parAux_21
  have hH := L.S.bGt.evalEqMap.height C s hSNeAdd
  refine ⟨⟨hH.1, hH.2.1, hH.2.2.trans ?_⟩, ?_⟩
  · have := topBd4 hN hs
    push_cast at this ⊢
    linarith
  · have hErrBd : ((L.U ^ 13 : ℕ) : ℝ) * (c * L.ε) + √(4 * (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) * L.S.η) + √(2 * ((L.U ^ 13 : ℕ) : ℝ) * (univFilter_9 top o * L.S.κ)) ≤
        (L.U : ℝ) ^ 13 * (c * L.ε + L.ε / 2) := by
      have := powBoundAux_1370 hN hμ
      push_cast
      linarith
    have hwt : m + (4 * (((L.U ^ 13 : ℕ) : ℝ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η + 2 * ((L.U ^ 13 : ℕ) : ℝ) * (3 * L.J)) ≤ m + L.μ₁ / 2 := by
      have := topBound_17 hN
      push_cast
      linarith
    exact hM.mono hSLeUniv hwt fun P _ hP => ⟨hP.1, fun E hE => (hP.2 E hE).trans hErrBd⟩
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M30462
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits
open Arithmetic.G (InrD mat2)
namespace DepMatrixCond_2
variable {ι : Type} {dep : ι → ℕ}
/-- 用mat2定义 matrixDep_11。 -/ def matrixDep_11 {R : Type} [One R] (u : ι → R) : mat2 dep → R
  | (_, false) => 1
  | (β, true) => u (G.InrD.submatId β)
/-- 证明 (matrixDep_11 u α) 的可逆性。 -/ theorem isUnitMatrixDep {R : Type} [Monoid R] {u : ι → R} (hu : ∀ l, IsUnit (u l)) (α : mat2 dep) :
    IsUnit (matrixDep_11 u α) := by
  rcases α with ⟨β, _ | _⟩
  · exact isUnit_one
  · exact hu _
/-- 逐点验证矩阵的等式。 -/ theorem matrixGtMul {p : ℕ} [Fact p.Prime] [NeZero p] {B σ : Type} (w : Matrix σ B (WittVectorSubfieldCarrier p))
    (c : σ → WittVectorSubfieldCarrier p) (hc : ∀ α, IsUnit (c α)) (hw : IsFrame w) : IsFrame (Matrix.of fun α l => c α * w α l) := by
  let v : σ → (ResGeo.PFC p)ˣ := fun α => ((hc α).map WittVector.constantCoeff).unit
  have h := hw.units_smul v
  unfold IsFrame
  convert h using 1
  funext α l
  simp [v, WittVector.mul_coeff_zero, Units.smul_def]
end DepMatrixCond_2
open DepMatrixCond_2 in
/-- 逐点验证条件 DepCondLiouvilleCond_5。 -/ theorem depZMod : DepCondLiouvilleCond_5 := by
  intro hR A n ι _ _ K dep P E u hP hE hu
  refine ⟨fun α l => matrixDep_11 u α * P.2 (K.mvPIffEval (mat2 dep) α l),
    matrixGtMul _ _ (isUnitMatrixDep hu) (((hR K).1 (mat2 dep)).frame P), fun z y s t b hy => ?_⟩
  have hfr : Matrix.of (G.rkE dep y fun α l => matrixDep_11 u α * P.2 (K.mvPIffEval (mat2 dep) α l)) =
      Matrix.of fun α l => matrixDep_11 u α * P.2 (matrixDep_4 K dep z α l) := by
    funext α l
    rcases α with ⟨β, _ | _⟩
    · simp [G.rkE, matrixDep_4, matrixDep_11, ← hy]
      ring
    · rfl
  simp only [subAux_29, specialisesElim, SubRead.mvPEqEval, hfr]
  exact congrArg (fun x => x.step (b * K.sig))
    ((K.S.cont P hP).matNeZero.unit _ _ _ _ hE (((hR K).2 dep z z).2.2.2.2.1 P) (isUnitMatrixDep hu))
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end
