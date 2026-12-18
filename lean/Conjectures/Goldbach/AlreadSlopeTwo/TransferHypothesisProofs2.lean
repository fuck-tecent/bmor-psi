import Conjectures.Goldbach.AlreadSlopeTwo.ImageDefectEstimates4
import Conjectures.Goldbach.AlreadSlopeTwo.TransferHypothesisProofs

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

/-! 跟踪坐标变化时的高度和相依关系，验证从剩余域向数域转移估计所需的条件。 从相依矩阵的一层提升到下一层，核对移位和坐标扩张所需的界。 移动坐标使支撑不交，借此验证随机变量的独立性与剩余条件。 -/

section -- P.M59375
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.SlopeReduction
open APF APF.Ultralimits APF.PPM APF.PPM.WittGeo CMProps CMProps.DepFrobeniusTheory
open E.ConstantFamily in
/-- 由 cardBd2 推出 DepConstantFamilyCond。 -/ theorem cardBoundCount : DepConstantFamilyCond :=
  have cardBd2 : DepElimInrCond := evalBoundDep_3 unfoldAddMul
  have count : DepGeneralPositionCond := cardBoundDep cardBd2
  have total : DepDepCondCond_4 := depCount_2 (evalBoundDep unfoldAddMul)
  have existsAlgIndepOnInjective : DepMaxCond_2 := totDep total (depCount (evalBoundDep_2 unfoldAddMul))
  let ⟨h₁, h₂, h₃, h₄, h₅, h₆, _⟩ := depMax_2
  depHmarked h₃ (hzeroDep (depHcont_2 h₁ h₂ h₃ h₄ depRep depHcont depValEq depElimInr)
    depKey depWeight depMemFilter
    (h₆ depGeneralPosition (h₅ existsAlgIndepOnInjective cardBd2 count) (depWide existsAlgIndepOnInjective cardBd2 count) (depSubmod_3 existsAlgIndepOnInjective total count) existsAlgIndepOnInjective total))
/-- 构造满足维特向量条件的 s。 -/ theorem addBound_198 {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n a k : ℕ) (hNeA : Nonempty ι)
    (hDepPos_3 : ∀ l, 0 < dep l ∧ dep l ≤ n) (hι : Fintype.card ι ≤ a) (hn : n ≤ a) (hk : 1 ≤ k) :
    ∃ s : UFRep, s.A ≤ E.ConstantFamily.comparisonConstant (a ^ 2) a k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ E.ConstantFamily.comparisonConstant (a ^ 2) a k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : ResGeo.ResGG p) (ζ : BotCases W n) (ξ : SubmodZModCarrier W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → MSS → ZMod (p ^ n)) (w : G.mat2 dep → A → WittVectorSubfieldCarrier p) {V : Type}
      (y : V → ι → WittVectorSubfieldCarrier p), ModuleRealization ζ ξ (σ ^ 2) l → LocU (fun ω α => Z α ω) → IsFrame (Matrix.of w) → E.ConstantFamily.comparisonConstant (a ^ 2) a k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ E.ConstantFamily.comparisonConstant (a ^ 2) a k * relDep_2 ξ Z w σ s ∧ ∀ x x' : sm6 (IhCases ι V), x.ForAllA (IhCases.SrLam k) → x'.ForAllA (IhCases.SrLam k) →
        saMvP2 x + saMvP2 x' ≤ k →
        |RLat.rel (subAux_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (subAux_57 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          relDep_2 ξ Z w σ s * evalSubmodSubfield p dep (s.N * σ) y x x'| ≤ 1 / k * relDep_2 ξ Z w σ s := by
  have hnum : E.ConstantFamily.ComparisonConstantMaxCond := E.ConstantFamily.oneLeMulOfOneLeOfOneLe_4 E.ConstantFamily.maxNonneg
  have hn1 : 1 ≤ n := by
    obtain ⟨l⟩ := hNeA
    exact le_trans (hDepPos_3 l).1 (hDepPos_3 l).2
  have : Nonempty (WCP.inrE dep) := by
    obtain ⟨l⟩ := hNeA
    exact ⟨⟨(l, 0), (hDepPos_3 l).1⟩⟩
  have hb1 : 1 ≤ E.ConstantFamily.sgEval dep := Fintype.card_pos
  have hbkAux : E.ConstantFamily.sgEval dep ≤ a ^ 2 := by
    have h := Fintype.card_le_of_injective
      (fun β : WCP.inrE dep => (β.1.1, (⟨β.1.2, lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2⟩ : Fin n)))
      (by
        rintro ⟨⟨a, i⟩, ha⟩ ⟨⟨c, j⟩, hc⟩ h
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl)
    rw [Fintype.card_prod, Fintype.card_fin] at h
    calc E.ConstantFamily.sgEval dep ≤ Fintype.card ι * n := h
      _ ≤ a * a := Nat.mul_le_mul hι hn
      _ = a ^ 2 := (sq a).symm
  have hordAux : ∀ β : WCP.inrE dep, fIff dep β + 1 ≤ n := fun β => lt_of_lt_of_le β.2 (hDepPos_3 β.1.1).2
  obtain ⟨hε0, hSubMemPow, hDep_5, poly120⟩ := E.ConstantFamily.maxNonneg.2 (E.ConstantFamily.sgEval dep) k hk
  obtain ⟨hA1, hN, hAF, hFAux_2, hIntermediateFieldEq_2⟩ := hnum (E.ConstantFamily.sgEval dep) n k hb1 hn1 hk
  obtain ⟨hA, hvAux, par⟩ := E.ConstantFamily.cardMulNonneg (WCP.inrE dep) (fIff dep) n
    (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k) hε0 hDep_5 hn1 hordAux
  have core := cardBoundCount dep n k hNeA hDepPos_3 hk (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k) hε0 hSubMemPow hDep_5 poly120
    (E.ConstantFamily.maxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k))
    (E.ConstantFamily.maxSqrt_2 (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k))
    (E.ConstantFamily.maxMaxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k))
    (E.ConstantFamily.maxMaxSqrt_2 (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k)) hA hvAux par
  have hmono : (E.ConstantFamily.comparisonConstant (E.ConstantFamily.sgEval dep) n k : ℝ) ≤ E.ConstantFamily.comparisonConstant (a ^ 2) a k := by
    exact_mod_cast E.ConstantFamily.leAddLeftPosOfNeZero _ _ _ _ _ _ hbkAux hn le_rfl
  refine ⟨⟨E.ConstantFamily.maxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k), E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k, hA, hε0⟩,
    hAF.trans hmono, hSubMemPow, ?_, ?_, ?_⟩
  · show E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k / E.ConstantFamily.maxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k) ≤ 1
    rw [div_le_one hA]
    linarith
  · show 1 ≤ (E.ConstantFamily.comparisonConstant (a ^ 2) a k : ℝ) *
      (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k / E.ConstantFamily.maxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k))
    exact hN.trans (mul_le_mul_of_nonneg_right hmono (div_pos hε0 hA).le)
  · intro p _ _ W ζ ξ σ l A _ _ Z w V y hC hU hw hσ hp
    obtain ⟨hl, hZModEq_6⟩ := core p W ζ ξ σ l Z w y hC hU hw ((hIntermediateFieldEq_2.trans hmono).trans hσ) hp
    refine ⟨?_, hZModEq_6⟩
    calc (1 : ℝ) ≤ E.ConstantFamily.comparisonConstant (E.ConstantFamily.sgEval dep) n k *
          (E.ConstantFamily.maxMaxSqrt (E.ConstantFamily.sgEval dep) n (E.ConstantFamily.minMax_2 (E.ConstantFamily.sgEval dep) k) / 2) := hFAux_2
      _ ≤ E.ConstantFamily.comparisonConstant (a ^ 2) a k * _ := mul_le_mul hmono hl (by positivity) (Nat.cast_nonneg _)
end Arithmetic.AllDegreesForm.SlopeReduction
end
end

section -- P.M71893
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.SlopeReduction
open Arithmetic.AllDegreesForm.SlopeReduction
open APF APF.Ultralimits NumberField Arithmetic.E Arithmetic.E.AtomRulesTh
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 用反证法证明关于Card10的断言。 -/ theorem cardCond_16 (depAux_145 : SlopeEstimate) {n a : ℕ} (hna : n ≤ a) :
    Card10 (maxConstantFamily n) n a (constantFamilyComparisonConstant_3 n a) := by
  rintro F _ _ T J hOverEqAr h1 hτ rfl hι hJA
  have hk : 1 ≤ T.k := hOverEqAr.card.2.2
  have hPowLeT_2 : T.k + 1 ≤ 20 * T.k ^ 4 := (eqZeroOrPosLeSelfPow T.k 1 (2 * T.k * 1) 1 1 hk rfl (by norm_num) le_rfl (by norm_num)).1
  obtain ⟨s, hsA, hPolyEq_3, hsN, hSqrtEqSqrtLeSqrt, hs⟩ := addBound_198 T.dep T.n a (20 * T.k ^ 4) hOverEqAr.ne hOverEqAr.dep hι hna (by omega)
  obtain ⟨-, injRingHom, isCoprimeAlgebraMap_2, hmN⟩ :=
    eqZeroOrPosLeSelfPow T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) s.A s.N hk rfl hsA hsN hSqrtEqSqrtLeSqrt
  have hH : OrderHypotheses T s (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) := ⟨hOverEqAr, hτ, injRingHom, isCoprimeAlgebraMap_2, hPolyEq_3, hsN, hmN⟩
  intro M hM hMJ
  have hJ0Aux : 0 ≤ J := by
    by_contra h
    have h := not_le.mp h
    have hk0Aux : (0 : ℝ) < T.k := by exact_mod_cast hk
    have := mul_neg_of_pos_of_neg hk0Aux h
    linarith [logNonneg_3 M]
  have monicAux_38 : logNorm M ≤ ((2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ) * J :=
    hMJ.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast injRingHom) hJ0Aux)
  obtain ⟨q, hq, hq2Aux, hy⟩ := depAux_145 F T s (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) J hH h1 hJA M hM monicAux_38
  have hIdealEqBy : 0 < J := primeCond q J hq hJ0Aux hq2Aux
  refine ⟨q, hq, hq2Aux, fun y e hV => ?_⟩
  obtain ⟨L, p, hp, hp0, W, ζ, ξ, σ, l, τ, A, hA, hA', Z, w, hpq, inrInl_55, symplecticGroupAux_19, hU, hLinearIndependentGt, hMinpolyEq_5, hCardEqLeAddRight, hR⟩ :=
    hy y e hV
  obtain ⟨hkN, hPowBd4, hkp, hDifferentiableOnEqPullIff⟩ :=
    eqZeroOrPos_2 T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) p s.N σ hk rfl hSqrtEqSqrtLeSqrt hsN hMinpolyEq_5 hCardEqLeAddRight
  refine ⟨p, hp, wittVectorFrobeniusEquiv p T.n τ, s.N * σ, hpq, isUnitAux_37 inrInl_55, hkp, hkN, hPowBd4, fun y' hy' => ?_⟩
  have hYDvdQ : ∀ v l', (q : WittVectorSubfieldCarrier p) ^ e v l' * (WittVector.frobenius)^[T.dep l' - 1] (y' v l') = τ (y v l') :=
    fun v l' => wittVectorEq_57 (hOverEqAr.dep l').1 (hOverEqAr.dep l').2 τ q (e v l') (y v l') (y' v l')
      (hy' v l')
  have hY0Aux : (fun v l' => (WittVector.frobenius)^[T.dep l' - 1] (y' v l')) T.o = 0 := by
    funext l'
    have h := hYDvdQ T.o l'
    rw [hV.zero, hV.small T.o hOverEqAr.zero] at h
    simpa using h
  have hRelGtEq := relGt_4 L hH (iccMembership_7 hτ hIdealEqBy hV) ξ Z w σ _ hY0Aux (hR _ hYDvdQ)
  obtain ⟨hAlgNeZero, hDepHalfPos⟩ := hs p W ζ ξ σ l Z w y' symplecticGroupAux_19 hU hLinearIndependentGt hDifferentiableOnEqPullIff hCardEqLeAddRight
  intro r hr
  obtain ⟨hS, hK, hPowEqBy_9, hValueNonneg_24, hKBound_4, hlen, hplAux⟩ := WinWt.ruleForAllData T hOverEqAr (20 * T.k ^ 4) (by omega) r hr
  have hdpImpl := iccMembership_7 hτ hIdealEqBy hV r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ logNorm (y r.z f.ϖ) / J * f.g ∧ logNorm (y r.z f.ϖ) / J * f.g ≤ 3 * T.k := by
    intro f hf
    have h1Impl := hdpImpl f hf
    have h2' := hplAux f hf
    refine ⟨mul_nonneg h1Impl.1 h2'.1, ?_⟩
    have := mul_le_mul h1Impl.2 h2'.2.1 h2'.1 (by norm_num)
    have : (0 : ℝ) ≤ T.k := Nat.cast_nonneg _
    linarith
  obtain ⟨hC0Aux, hC⟩ := sumCond r.pl (fun f => logNorm (y r.z f.ϖ) / J * f.g) T.k (3 * T.k) hlen (by positivity) hc
  have hErrBd := eqZeroOrPos T.k (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) (2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4)) _ r.γ _ hk rfl hAlgNeZero hC0Aux hC hValueNonneg_24 hKBound_4
  have hRelDepEq : 0 < relDep_2 ξ Z w σ s := by
    by_contra h
    have h := not_lt.mp h
    have : (ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℝ) * relDep_2 ξ Z w σ s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h
    linarith
  have hPowEqBy_10 : saMvP2 r.S = 1 := rfl
  have ht := WinWt.sumCond_2 r.pl (fun f => logNorm (y r.z f.ϖ) / J * f.g)
    (fun f => RLat.rel (subAux_57 ξ Z w σ s _ r.S) (subAux_57 ξ Z w σ s _ f.P))
    (fun f => RLat.rel (subAux_57 ξ Z w σ s _ r.S) (subAux_57 ξ Z w σ s _ (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => evalSubmodSubfield p T.dep (s.N * σ) y' r.S f.P)
    (fun f => evalSubmodSubfield p T.dep (s.N * σ) y' r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (RLat.rel (subAux_57 ξ Z w σ s _ r.S) (subAux_57 ξ Z w σ s _ (r.K T.o)))
    (evalSubmodSubfield p T.dep (s.N * σ) y' r.S (r.K T.o)) (relDep_2 ξ Z w σ s) (1 / ((20 * T.k ^ 4 : ℕ) : ℝ))
    (1 / ((2 * T.k * ConstantFamily.comparisonConstant (a ^ 2) a (20 * T.k ^ 4) : ℕ) : ℝ)) hRelDepEq (by positivity) (fun f hf => (hc f hf).1)
    (hDepHalfPos _ _ hS hK (by rw [hPowEqBy_10]; omega))
    (fun f hf => ⟨hDepHalfPos _ _ hS (hplAux f hf).2.2.1 (by have := (hplAux f hf).2.2.2.1; rw [hPowEqBy_10]; omega),
      hDepHalfPos _ _ hS (hplAux f hf).2.2.2.2 (by rw [hPowEqBy_10]; show 1 + 1 ≤ _; omega)⟩)
    (hRelGtEq r hr)
  exact ht.trans (add_le_add le_rfl hErrBd)
end Arithmetic.AllDegreesForm.SlopeReduction
end
end

section -- P.M33428
namespace Arithmetic.Flat
open Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.SlopeReduction
/-- 由维特深度 n 和规模 a 决定消失估计的阈值函数。 -/ def transferThreshold (n a : ℕ) : ℕ → ℕ := towerConstantsMax n (constantFamilyComparisonConstant_3 n) a
/-- 对所有正深度 n 与不小于 n 的规模 a，要求使用同一公式给出的阈值。 -/ def UniformVanishingBound : Prop := ∀ n a : ℕ, 0 < n → n ≤ a → NumFieldCardCond_8 (maxConstantFamily n) n a (transferThreshold n a)
/-- 从数域高度转移的斜率估计推出各个规模的消失条件，并核对规模下界。 -/ theorem constantTupleOver (flat : ArithAllDegreesFormCond_7) (slope : SlopeEstimate) : UniformVanishingBound := fun _ _ hn hna =>
  ConstTuple.RuleSystem.Over.flatAux_9 flat hn hna (cardCond_16 slope
    (hna.trans ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (by norm_num)))))
end Arithmetic.Flat
end

section -- P.M26741
namespace Arithmetic.Flat
open E E.LamStmt Arithmetic.AllDegreesForm.SlopeReduction
open SubIffFamCond_2 (belowAux_4)
open TowerConstsAux (belowAux_3)
/-- 用 n ≤ 2^x 估计一个一次因子和一个平方因子，得到次数指数的上界 2^(3x+56)。 -/ theorem powBoundAux_146 {x n : ℕ} (h₀ : 0 < n) (hn : n ≤ 2 ^ x) : maxConstantFamily n ≤ 2 ^ (3 * x + 56) :=
  calc maxConstantFamily n ≤ 2 ^ 14 * 2 ^ x * (2 ^ 21 * 2 ^ x) ^ 2 := Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn)
          (Nat.pow_le_pow_left ((AbcPoly.maxLePow2 h₀).trans (Nat.mul_le_mul_left _ hn)) 2)
    _ = _ := by ring
/-- 逐项估计规模变换、复合与乘方带来的增量，将复合阈值控制在以 36x+430 为初值的界内。 -/ theorem belowAux_15 {x n b k : ℕ} (hx : 20 ≤ x) (h₀ : 0 < n) (hn : n ≤ 2 ^ x) (a₁ : b ≤ 2 ^ (2 * x + 6))
    (hk : BelowA 0 (2 * x + 100) 16 k) : BelowA 0 (36 * x + 430) 0 (transferThreshold n b k) := by
  have c := @belowBelow 0 (2 * x + 100) (by omega)
  have one : ∀ i, 1 ≤ 2 ^ i := fun _ => Nat.one_le_two_pow
  unfold transferThreshold towerConstantsMax constantFamilyComparisonConstant_3 constantFamilyComparisonConstant
  have a₂ : (5 * b ^ 2) ^ 2 ≤ 2 ^ (8 * x + 30) :=
    calc _ = 25 * b ^ 4 := by ring
      _ ≤ 2 ^ 6 * (2 ^ (2 * x + 6)) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
      _ = _ := by ring
  have e : (4 * b + 14) * ((2 * b + 3) * b * n) + 10 * (b + 2) ≤ 2 ^ (7 * x + 25) := by
    have h₁ := one (2 * x + 6)
    have h₂ : 2 ^ (2 * x + 6) ≤ 2 ^ (7 * x + 18) := Nat.pow_le_pow_right two_pos (by omega)
    have h₃ : (4 * b + 14) * ((2 * b + 3) * b * n) ≤ 90 * 2 ^ (7 * x + 18) :=
      calc _ ≤ 18 * 2 ^ (2 * x + 6) * (5 * 2 ^ (2 * x + 6) * 2 ^ (2 * x + 6) * 2 ^ x) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) a₁) hn)
        _ = _ := by ring
    rw [show 2 ^ (7 * x + 25) = 128 * 2 ^ (7 * x + 18) by ring]
    omega
  have T : BelowA 0 (9 * x + 145) 0 (RationalAbc.towerSz2 b b n k) := belowAux_4 (belowAux_3 ((((c 2).mul hk).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  -- 用 R 代表上式，随后只需处理这个新变量。
  generalize RationalAbc.towerSz2 b b n k = R at T
  have c₁ := @belowBelow 0 (9 * x + 145) (by omega)
  have h2 : BelowA 0 (x + 4) 0 (2 * (5 * b ^ 2) ^ 2) := by
    refine le_trans (show _ ≤ 2 ^ (8 * x + 30 + 1) by rw [pow_succ 2]; omega) (Nat.pow_le_pow_right two_pos ?_)
    have : x < 2 ^ x := Nat.lt_two_pow_self
    change _ ≤ 2 ^ (x + 4)
    rw [pow_add]
    omega
  have D := SubIffFamCond_2.belowConstantFamily (y := 9 * x + 145 + 6) (by omega) a₂ (by omega)
    (belowAux_4 (belowAux_3 h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).isTranscendenceBasisA
  have m := ((belowAux_4 (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono (c' := 2) (by decide)
  have Q := ((belowAux_4 (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := belowAux_4 (belowAux_3 Q (powBoundAux_146 h₀ hn)) (show _ ≤ 36 * x + 420 by omega)
  have u := @belowBelow 0 (36 * x + 420) (by omega) 1
  exact belowAux_4 (((M.add u).mul (belowAux_4 T (by omega))).mono (c' := 10) (by decide)) (by omega)
end Arithmetic.Flat
end

section -- P.M59490
namespace Arithmetic.Flat.SlopeTwoReduction
open E.LamStmt Arithmetic.AllDegreesForm.SlopeReduction
open SubIffFamCond_2 (belowAux_4)
/-- 将深度取二，把辅助变量的规模 a 放大到 5a²，再代入消失估计所需的常数函数。 -/ def slopeTwoCoefficient : ℕ → ℕ := cellAux_3 fun a => arithmeticFlat (transferThreshold 2 (5 * a ^ 2))
/-- 取 y 为 t+1 的二进对数下取整。辅助规模不超过 2^(24y+264)，因而可用 36(24y+264)+450 ≤ 864(12+y) 估计最终指数。 -/
theorem slopeTwoCoefficient_le_explicit (t : ℕ) : slopeTwoCoefficient t ≤ 2 ^ (4096 * (t + 1)) ^ 864 := by
  obtain ⟨y, hy⟩ : ∃ y, y = Nat.log 2 (t + 1) := ⟨_, rfl⟩
  have t₁ : t + 1 ≤ 2 ^ (y + 1) := hy ▸ (Nat.lt_pow_succ_log_self one_lt_two _).le
  have t₂ : 2 ^ y ≤ t + 1 := hy ▸ Nat.pow_log_le_self 2 t.succ_ne_zero
  have hr : cellA t + 1 ≤ 2 ^ (y + 6) := by
    rw [cellA, pow_add] at *
    omega
  have ha : numberFieldAbcStatement (cellA t) ≤ 2 ^ (24 * y + 264) :=
    calc _ ≤ (2 ^ 20 * (cellA t + 1) ^ 4) ^ 6 := Nat.pow_le_pow_left (by
            have : 0 < (cellA t + 1) ^ 3 := by positivity
            rw [exSubalgAlgIndep, symbolAux, pow_succ _ 3]
            nlinarith [Nat.zero_le (cellA t * (cellA t + 1) ^ 3)]) 6
      _ ≤ (2 ^ 20 * (2 ^ (y + 6)) ^ 4) ^ 6 := by gcongr
      _ = _ := by rw [← pow_mul, ← pow_add, ← pow_mul, show (20 + (y + 6) * 4) * 6 = 24 * y + 264 by ring]
  unfold slopeTwoCoefficient cellAux_3 arithmeticFlat
  -- 用 a 代表上式，随后只需处理这个新变量。
  generalize numberFieldAbcStatement (cellA t) = a at ha
  generalize hx : 24 * y + 264 = x at ha
  have c := @belowBelow 0 (2 * x + 100) (by omega)
  have up : ∀ {v i : ℕ}, v ≤ 2 ^ i → i ≤ 2 * x + 100 → BelowA 0 (2 * x + 100) 0 v := fun h hi =>
    belowAux (h.trans (Nat.pow_le_pow_right two_pos hi))
  have hk : BelowA 0 (2 * x + 100) 16 (arithmeticFlat_2 a) := ((c 1000).mul ((up ha (by omega)).pow 4)).mono (by decide)
  have hb : 5 * a ^ 2 ≤ 2 ^ (2 * x + 6) := by
    rw [pow_add, mul_comm, mul_comm 2 x, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left ha 2) (by norm_num)
  have F := belowAux_15 (by omega) two_pos (Nat.le_self_pow (by omega) 2) hb hk
  have c' := @belowBelow 0 (36 * x + 430) (by omega)
  have m := belowAux_4 (up ((Nat.le_succ _).trans hr) (by omega)) (show _ ≤ 36 * x + 430 by omega)
  refine le_trans (BelowA.mono (c' := 20) ((((((c' 100).mul (belowAux_4 hk (by omega))).mul (F.add (c' 1))).pow 2).add
    ((c' 40).mul (m.pow 2)))) (by decide)) (Nat.pow_le_pow_right two_pos ?_)
  calc 2 ^ (36 * x + 430 + 20) ≤ 2 ^ ((12 + y) * 864) := Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ _ := by
      rw [pow_mul, pow_add]
      exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ t₂) _
/-- 因 1+log d 至少为一，可以放宽指数和非负系数，同时保持根基与对数根判别式两项不变。 -/
theorem slopeTwoExplicit (h : SlopeTwoWith slopeTwoCoefficient (maxConstantFamily 2)) : SlopeTwoExplicit := fun t F _ _ x h₀ h₁ =>
  have one : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
  (h t F x h₀ h₁).trans (add_le_add le_rfl (mul_le_mul (Nat.cast_le.2 (slopeTwoCoefficient_le_explicit t))
    (pow_le_pow_right₀ one (by decide)) (by positivity) (Nat.cast_nonneg _)))
end Arithmetic.Flat.SlopeTwoReduction
end

section -- P.M14569
namespace Arithmetic.AllDegreesForm
open APF Arithmetic.E
/-- 逐步推得条件 MaxLogCond_3。 -/ theorem arithmeticCastNonneg (hECImpl : PrimeNeZeroCond_61) :
    MaxLogCond_3 := by
  intro A d n J t 𝔖 hn hT hK diffExp h𝔖 hliftsAux
  have hc := Arithmetic.E.DoubleFactorialPiLeFourTheory.degLog_2 d
  have hB := AbcPoly.containsMax hT hK (AbcPoly.logLeT2 hn hT hK diffExp)
  have ht : (20 : ℝ) ≤ t := by linarith [hB.hPowBd14.2.1, Nat.cast_nonneg (α := ℝ) n]
  have hpowA : ∀ k ≤ WidthExpThry.max5 n * 530, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hK
  have hlifts := WidthExpThry.resPrimes @WidthExpThry.uniformResidueEstimates d hc n J t (Q := fun p _ _ _ 𝒥 => LamCond_5 (p := p) 𝒥)
    (fun p η Λ => hECImpl p (A.res p) n η Λ hn) hn hT hK diffExp
  have hη : 3 * LeIffPrimes.srMem t < 1 - 1 / 2 := by
    have : LeIffPrimes.srMem t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) ht) 2
    linarith
  obtain ⟨ζ, ζ', ξ, log11, hζ⟩ := primesRes_2 (θ := 1 / 2) le_rfl (by norm_num)
    (by have := hB.hBBd2; omega) (by linarith) hη (hpowA _ (by unfold WidthExpThry.max5; omega))
    (by linarith [hB.hJBound]) hlifts
  let W : LeIffPrimes.PairUpper d n := ⟨_, _, 2000, J, t, hc, hB, ζ, ζ', log11, fun P h h' => (hζ P h h').1⟩
  obtain ⟨S, hnum, hHsizeEq, hc₀, -, hζ', -, hκ', hlam⟩ :=
    sizesEqSubringMembership (Arithmetic.E.PairUpper.ExpBd.leTransLtOfLtOfLe Arithmetic.E.PairUpper.ExpBd.oneLeLeTrans2)
      (LeIffPrimes.PairUpper.hzErr LeIffPrimes.PairUpper.hzNonneg)
      (LeIffPrimes.PairUpper.logPowBd Arithmetic.E.PairUpper.partsDep)
      LeIffPrimes.PairUpper.powLog LeIffPrimes.PairUpper.ZetaCarrier.logTpos W 𝔖 h𝔖 hliftsAux
  refine ⟨S, hnum, by rw [hc₀]; exact ⟨hB.logBd7, hB.hJBound, hB.hBBd2, hB.hPowBd14, hB.hPowLeJ_4, hB.hPowLeJ_3⟩, hHsizeEq, hc₀, ξ, fun P hP => ?_⟩
  obtain ⟨hlo, hhi⟩ := hnum.subA P hP
  rw [hζ', hκ', hlam]
  exact (hζ P hlo hhi).2
/-- 由 arithmeticCastNonneg 推出 ArithAllDegreesFormCond_78。 -/ theorem arithmeticAllDegreesForm_16 : ArithAllDegreesFormCond_78 := arithmeticCastNonneg
end Arithmetic.AllDegreesForm
end

section -- P.M64463
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits modularCard
open Arithmetic.E (sm16 saMvP submodAux_21)
namespace SubmodCond_15
variable {R 𝒜 𝒜' σ σ' : Type} [CommRing R]
/-- 化简后得到 saMvP Z Z 0。 -/ theorem arithmeticAllDegreesForm_14 {τ : Type} (Z : τ → sm16) : saMvP Z Z 0 := by
  simp [saMvP, ResGeo.eventProb]
/-- 化简后得到TopBotCond的等式。 -/ theorem elimGt_14 [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    TopBotCond (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inl) w (inlInr_4 w w' ∘ Sum.inl) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim v 0, rfl⟩⟩, fun α v => ?_⟩
  simp [natDeg, Fintype.sum_sum_type, inlInr_4]
/-- 化简后得到TopBotCond的等式。 -/ theorem elimGt_28 [Fintype 𝒜] [Fintype 𝒜'] (w : σ → 𝒜 → R) (w' : σ' → 𝒜' → R) :
    TopBotCond (fun v : 𝒜 ⊕ 𝒜' → ℤ => v ∘ Sum.inr) w' (inlInr_4 w w' ∘ Sum.inr) := by
  refine ⟨⟨fun _ _ => rfl, fun v => ⟨Sum.elim 0 v, rfl⟩⟩, fun α v => ?_⟩
  simp [natDeg, Fintype.sum_sum_type, inlInr_4]
/-- 逐点验证 MatrixCond_2 P (inlInr_4 w w')。 -/ theorem matrixCond_42 {A : SmMask} (P : A.PrA) (w : σ → 𝒜 → A.psIdl) (w' : σ' → 𝒜' → A.psIdl)
    (hw : MatrixCond_2 P w) (hw' : MatrixCond_2 P w') : MatrixCond_2 P (inlInr_4 w w') := by
  unfold MatrixCond_2 IsFrame at *
  let f := (LinearEquiv.sumArrowLequivProdArrow 𝒜 𝒜' (ResGeo.PFC (P.1 : ℕ))
    (ResGeo.PFC (P.1 : ℕ))).symm.toLinearMap
  have key := (linearIndependent_inl_union_inr' hw hw').map' f (LinearEquiv.ker _)
  convert key using 1
  funext α l
  rcases α with α | α <;> rcases l with l | l <;> simp [f, inlInr_4]
end SubmodCond_15
/-- 逐点验证条件 HeightTransferCond_17。 -/ theorem hZMatrixCond : HeightTransferCond_17 := by
  intro finishAux_4 finishAux_3 A n S P 𝒜 σ 𝒜' σ' _ _ _ _ _ _ _ _ Z Z' w w' a a' y y' e e' p t hP hZImpl hZ' h
    h' ht
  have hF := SubmodCond_15.matrixCond_42 P w w' h.1 h'.1
  have existsMatrixPts : ∀ {τ : Type} [Fintype τ] (X : τ → sm16), submodAux_21 1 X = X := fun X => funext fun _ => ResGeo.ILeSqLe.locEqZ2 _
  have hl : S.MatrixCondZModCond P (Sum.elim Z Z') (inlInr_4 w w' ∘ Sum.inl) a y e p := by
    have := (finishAux_3 S P Z w a y e p hP h).carry (Sum.elim Z Z') (fun v => v ∘ Sum.inl) _ 1 0 hZImpl
      (by rw [existsMatrixPts]; exact SubmodCond_15.arithmeticAllDegreesForm_14 Z) (SubmodCond_15.elimGt_14 w w')
    simpa only [one_smul, sub_zero] using this
  have hr : S.MatrixCondZModCond P (Sum.elim Z Z') (inlInr_4 w w' ∘ Sum.inr) a' y' e' p := by
    have := (finishAux_3 S P Z' w' a' y' e' p hP h').carry (Sum.elim Z Z') (fun v => v ∘ Sum.inr) _ 1 0
      hZ' (by rw [existsMatrixPts]; exact SubmodCond_15.arithmeticAllDegreesForm_14 Z') (SubmodCond_15.elimGt_28 w w')
    simpa only [one_smul, sub_zero] using this
  have hL : S.MatrixCondZModCond P (Sum.elim Z Z') (inlInr_4 w w') (inlInr_5 a (0 : σ' × Fin n → ℝ≥0)) y e
      p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((finishAux_4 S P (inlInr_4 w w') E hP hF hE.1).sub Sum.inl _ a Sum.inl_injective
      (fun _ _ => rfl) ?_).2]
    · exact hl.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · exact absurd ⟨α, rfl⟩ hx
      · rfl
  have hR : S.MatrixCondZModCond P (Sum.elim Z Z') (inlInr_4 w w') (inlInr_5 (0 : σ × Fin n → ℝ≥0) a') y'
      e' p := by
    refine ⟨hF, fun E hE => ?_⟩
    rw [((finishAux_4 S P (inlInr_4 w w') E hP hF hE.1).sub Sum.inr _ a' Sum.inr_injective
      (fun _ _ => rfl) ?_).2]
    · exact hr.2 E hE
    · rintro ⟨α | α, j⟩ hx
      · rfl
      · exact absurd ⟨α, rfl⟩ hx
  have hsum := (finishAux_3 S P _ _ _ y e p hP hL).box _ y' e' t hR ht
  have hw : inlInr_5 a (0 : σ' × Fin n → ℝ≥0) + inlInr_5 0 a' = inlInr_5 a a' := by
    funext x
    rcases x with ⟨α | α, j⟩ <;> simp [inlInr_5]
  rwa [hw] at hsum
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M24330
open scoped NNReal BigOperators
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA
/-- 逐步推得积的等式。 -/ private theorem mulGt_38 {g : Nat.Primes → ℝ} {X : ℝ} (h : PrimePadicValNatCond g X) {k : ℝ}
    (hk : 0 ≤ k) : PrimePadicValNatCond (fun ℓ => k * g ℓ) (k * X) := by
  refine ⟨fun P => mul_nonneg hk (h.1 P), fun s => ?_⟩
  calc ∑ P ∈ s, k * g P * Real.log (P : ℕ) = k * ∑ P ∈ s, g P * Real.log (P : ℕ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ k * X := mul_le_mul_of_nonneg_left (h.2 s) hk
/-- 逐步推得 PrimePadicValNatCond g X'。 -/ private theorem arithmeticAllDegreesForm_51 {g : Nat.Primes → ℝ} {X X' : ℝ} (h : PrimePadicValNatCond g X) (hX : X ≤ X') :
    PrimePadicValNatCond g X' := ⟨h.1, fun s => (h.2 s).trans hX⟩
/-- 清除分母后证明条件 HeightTransferCond。 -/ theorem oneBoundBddDegree : HeightTransferCond := by
  intro mk A n S y y' hy hy'
  obtain ⟨xEqZero, ly, algMap8⟩ := hy
  obtain ⟨closeA, hHy_3, hHy_2⟩ := hy'
  have hc := S.bGt.nonneg
  have hR : (1 : ℝ) ≤ S.ratFuncSubmodule := by exact_mod_cast S.one_le
  have hη := S.hValuePos_2
  obtain ⟨hcol, hdist, hip⟩ := S.bGt.box.box y y' S.ratFuncSubmodule S.one_le xEqZero closeA ly hHy_3
  have D0Aux := A.valNonneg4 xEqZero
  have hSubtypeDistinct_4 := A.valNonneg4 closeA
  have hBoxEq_7 := A.valNonneg4 (xEqZero.box closeA)
  have diffExp : Real.log (2 * S.ratFuncSubmodule) ≤ 2 * S.ratFuncSubmodule := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hmgAux : S.c₀ * S.ratFuncSubmodule * Real.log (2 * S.ratFuncSubmodule) ≤ S.lamBinEnt := by
    calc S.c₀ * S.ratFuncSubmodule * Real.log (2 * S.ratFuncSubmodule) ≤ S.c₀ * S.ratFuncSubmodule * (2 * S.ratFuncSubmodule) := by gcongr
      _ = S.lamBinEnt := by rw [SubRead.lamBinEnt]; ring
  have hLeTransEq_16 : 0 ≤ S.lamBinEnt := by rw [SubRead.lamBinEnt]; positivity
  have hX : PrimePadicValNatCond (fun ℓ => A.B.scalarIm ℓ y y') (2 * S.TrdegOverCondition + S.lamBinEnt) := arithmeticAllDegreesForm_51 hcol (by linarith)
  have hempty := hcol.2 ∅
  rw [Finset.sum_empty] at hempty
  refine ⟨by linarith, div_nonneg (by linarith) hη.le, ?_⟩
  have h8Aux : 0 < 8 * (S.ratFuncSubmodule : ℝ) * S.η := by positivity
  have h4 : 0 < 4 * (S.ratFuncSubmodule : ℝ) * S.η := by positivity
  have m₁ := (mk S).of_prime hX hη
  have m₂ := (mk S).hMulGt hdist (mulGt_38 hX (k := 8 * S.ratFuncSubmodule) (by positivity)) h8Aux
  have m₃ := (mk S).hMulGt hip (mulGt_38 hX (k := 4 * S.ratFuncSubmodule) (by positivity)) h4
  refine (mk S).mono ((mk S).and m₁ ((mk S).and m₂ m₃)) ?_ fun P _ ⟨c₁, c₂, c₃⟩ => ?_
  · have e₈ : 2 * (8 * S.ratFuncSubmodule * (2 * S.TrdegOverCondition + S.lamBinEnt)) / (8 * S.ratFuncSubmodule * S.η) = 2 * (2 * S.TrdegOverCondition + S.lamBinEnt) / S.η := by
      field_simp
    have e₄ : 2 * (4 * S.ratFuncSubmodule * (2 * S.TrdegOverCondition + S.lamBinEnt)) / (4 * S.ratFuncSubmodule * S.η) = 2 * (2 * S.TrdegOverCondition + S.lamBinEnt) / S.η := by
      field_simp
    rw [e₈, e₄, SubRead.lamBinEntropy_2, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hη.le
  · have htrAux : S.algIndepEqZero ^ 2 = 8 * (S.ratFuncSubmodule : ℝ) * S.η := Real.sq_sqrt h8Aux.le
    have hTraceIntermediateField : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
    have d₀ := dist_nonneg (x := A.reduceFil P y) (y := A.reduceFil P y')
    have d₁ := dist_nonneg (x := y) (y := y')
    have c₃' := c₃
    simp only [RMA.cPair, SmMask.res3] at c₃'
    refine ⟨c₁, ?_, ?_, by linarith⟩
    · exact (le_abs_self _).trans (Real.abs_le_sqrt c₂)
    · have hsq : dist y y' ^ 2 ≤ dist (A.reduceFil P y) (A.reduceFil P y') ^ 2 + S.algIndepEqZero ^ 2 := by linarith
      nlinarith [mul_nonneg d₀ hTraceIntermediateField]
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end

section -- P.M56063
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF RMA
/-- 逐步推得条件 HeightTransferCond_26。 -/ theorem hyHR : HeightTransferCond_26 := by
  intro parAux_21 hTr hEvalGtElim A n S 𝒜 σ _ _ _ _ Z w a b y y' e e' p m m' hF hy hy' hR hR' hlt
  have L := parAux_21 S
  obtain ⟨P, hP, ⟨h1, h2⟩, -, -, hd, hip⟩ :=
    L.cardAux_4 (L.and (L.and hR hR') (hTr S y y' hy hy').2.2) hlt
  obtain ⟨E, hE⟩ := hF P hP
  have d1 : dist (A.reduceFil P y) (S.mvPEqEval w a P E) ≤ e := h1.2 E hE
  have d2 : dist (A.reduceFil P y') (S.mvPEqEval w b P E) ≤ e' := h2.2 E hE
  have heAux : 0 ≤ e' := dist_nonneg.trans d2
  have hL := hEvalGtElim S P w E hP h1.1 hE.1
  obtain ⟨hdist, hna, charZeroSubEqZero, hgam⟩ := hL.metric a b
  obtain ⟨-, hnb, hmb, -⟩ := hL.metric b a
  have key : ∀ x z : (A.rkBd P).M.F, |radius x - radius z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  have hENNRealGt : APF.totalRank ((A.rkBd P).M.Sub Unit) = 1 := (A.rkBd P).mass
  have sqrtLog_7 : |radius y - valLtOne S a 0| ≤ e := by
    rw [← A.res3 P y, ← hna]
    exact (key _ _).trans d1
  have spanUniv_33 : ∀ (x : A.M.F) (c : ℝ) (u : σ × Fin n → ℝ≥0), (S.mvPEqEval w u P E).mom1 = 0 →
      dist (A.reduceFil P x) (S.mvPEqEval w u P E) ≤ c → |x.mom1| ≤ c := fun x c u hu hx => by
    have t := L2F.subLeDist2 hENNRealGt (A.reduceFil P x) (S.mvPEqEval w u P E)
    rw [A.resE2, hu, sub_zero] at t
    exact t.trans hx
  have hymImpl := spanUniv_33 y e a charZeroSubEqZero d1
  have hMEq_2 := spanUniv_33 y' e' b hmb d2
  have evalBd : dist (A.reduceFil P y) (A.reduceFil P y') ≤ dist y y' := by
    simpa using (A.distBd3 P).dist_le_mul y y'
  refine ⟨?_, ?_, ?_, sqrtLog_7, hymImpl⟩
  · rw [← hdist]
    have q := dist_dist_dist_le (A.reduceFil P y) (A.reduceFil P y') (S.mvPEqEval w a P E) (S.mvPEqEval w b P E)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · have hMatrixBoundEq_2 := A.matBd4 P y y'
    rw [L2F.matE23 (show APF.totalRank (A.M.Sub Unit) = 1 from A.eNNRealLeMetric), ← hgam]
    have i1A := matLeDist2 (A.reduceFil P y) (A.reduceFil P y') (S.mvPEqEval w b P E)
    have i2A := matLeDist2 (S.mvPEqEval w b P E) (A.reduceFil P y) (S.mvPEqEval w a P E)
    rw [matE (S.mvPEqEval w b P E) (A.reduceFil P y), matE (S.mvPEqEval w b P E) (S.mvPEqEval w a P E), hnb] at i2A
    rw [A.res3] at i1A
    have hg : 0 ≤ valLtOne S b 0 := Real.sqrt_nonneg _
    have m1 : radius y * dist (A.reduceFil P y') (S.mvPEqEval w b P E) ≤ e' * radius y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (valNN _)
    have prodEqMul : valLtOne S b 0 * dist (A.reduceFil P y) (S.mvPEqEval w a P E) ≤ e * valLtOne S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have maxLeMaxRightMap : e' * radius y ≤ e' * (valLtOne S a 0 + e) := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 sqrtLog_7).2]) heAux
    have hprodA : |y.mom1 * y'.mom1| ≤ e * e' := by
      rw [abs_mul]
      exact mul_le_mul hymImpl hMEq_2 (abs_nonneg _) ((abs_nonneg _).trans hymImpl)
    have j1A := abs_le.1 i1A
    have j2A := abs_le.1 i2A
    have hValGtPS := abs_le.1 hprodA
    rw [abs_le]
    constructor <;> nlinarith [j1A.1, j1A.2, j2A.1, j2A.2, hValGtPS.1, hValGtPS.2]
  · have hc : A.reduceFil P y.negShift = (A.reduceFil P y).negShift := by
      rw [show y.negShift = y.shift (-y.mom1) from rfl, A.res9, ← A.resE2 P y]
      rfl
    have hz : (S.mvPEqEval w a P E).negShift = S.mvPEqEval w a P E := by
      rw [show (S.mvPEqEval w a P E).negShift = (S.mvPEqEval w a P E).shift (-(S.mvPEqEval w a P E).mom1) from rfl, charZeroSubEqZero, neg_zero]
      simp
    rw [← A.res3 P y.negShift, hc, ← hna, ← hz]
    exact (key _ _).trans ((L2F.distBd2 hENNRealGt _ _).trans d1)
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M81589
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits
variable {A : SmMask} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 改写后证明左端表达式等于 n * S.κ * |c x| * ∑ k, |c (x.1, k)|。 -/ private lemma sumEq_358 (S : SubRead A n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) = n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [↓reduceIte]
    ring
  · intro β hβ
    simp [Ne.symm hβ]
/-- 给出 singleLe S c c 的上界。 -/ private lemma sumBound_26 (S : SubRead A n) (c : σ × Fin n → ℝ) :
    singleLe S c c ≤ n * S.κ * ∑ α, (∑ j, |c (α, j)|) ^ 2 := by
  have hκ := S.hValueNonneg_3
  have step : singleLe S c c ≤ ∑ x, ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) := by
    unfold singleLe
    refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
    unfold cardEqT
    split_ifs with h
    · have hm : ((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast Nat.lt_of_le_of_lt (min_le_left _ _) x.2.isLt
      have hg0 : 0 ≤ (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ := by positivity
      have hgleImpl : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ := mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 hgleImpl ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right hgleImpl hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => sumEq_358 S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring
/-- 给出 valLtOne S a b ^ 2 的上界。 -/ private lemma powLeSum_4 (S : SubRead A n) (a b : σ × Fin n → ℝ≥0) :
    valLtOne S a b ^ 2 ≤ n * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
  have key := sumBound_26 S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.hValueNonneg_3; positivity
  unfold valLtOne
  by_cases h0 : 0 ≤ singleLe S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR
/-- 给出 valLtOne S a 0 的上界。 -/ private lemma sumBound_107 (S : SubRead A n) (a : σ × Fin n → ℝ≥0) :
    valLtOne S a 0 ≤ √(n * S.κ) * ∑ x, (a x : ℝ) := by
  have hκ := S.hValueNonneg_3
  have hsum : ∑ α, (∑ j, |(a (α, j) : ℝ) - ((0 : σ × Fin n → ℝ≥0) (α, j) : ℝ)|) ^ 2 ≤ (∑ x, (a x : ℝ)) ^ 2 := by
    simp only [Pi.zero_apply, NNReal.coe_zero, sub_zero, NNReal.abs_eq]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_sq_le_sq_sum_of_nonneg fun α _ => by positivity
  have hsq : valLtOne S a 0 ^ 2 ≤ (√(n * S.κ) * ∑ x, (a x : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact (powLeSum_4 S a 0).trans (mul_le_mul_of_nonneg_left hsum (by positivity))
  exact (pow_le_pow_iff_left₀ (Real.sqrt_nonneg _) (by positivity) two_ne_zero).1 hsq
/-- 化简后得到 valLtOne S a a = 0。 -/ private lemma valueEqZero_808 (S : SubRead A n) (a : σ × Fin n → ℝ≥0) : valLtOne S a a = 0 := by
  simp [valLtOne, singleLe]
/-- 由 S 推出 HeightTransferCond_23。 -/ theorem sumBound_35 : HeightTransferCond_23 := fun S _ _ _ a b =>
  ⟨powLeSum_4 S a b, sumBound_107 S a, valueEqZero_808 S a⟩
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M18981
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 ZMod2)
namespace SubmodCardCond_7
variable {A : SmMask} {n : ℕ} (S : SubRead A n)
/-- 证明 S.lamBinEnt 非负。 -/ theorem valNonneg22 : 0 ≤ S.lamBinEnt := by
  have := S.bGt.nonneg
  unfold SubRead.lamBinEnt
  positivity
/-- 改写后证明 S.MatrixCondZModCond P Z w 0 0 0 p。 -/ theorem contSmul {𝒜 σ : Type} [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ] {P : A.PrA}
    (hP : P ∈ S.W) (Z : 𝒜 → sm16) {w : σ → 𝒜 → A.psIdl} (hw : MatrixCond_2 P w) (p : ℝ) : S.MatrixCondZModCond P Z w 0 0 0 p := by
  refine ⟨hw, fun E hE => ?_⟩
  have hptAux : S.mvPEqEval w 0 P E = 0 := by
    have h := (S.cont P hP).matNeZero.smul E (Matrix.of fun α l => P.2 (w α l)) 0 0 hE.1 hw
    rw [zero_smul, zero_smul'] at h
    exact h
  have hred : A.reduceFil P 0 = 0 := by
    have h := A.resE P 0 0
    rwa [zero_smul', zero_smul'] at h
  rw [hptAux, hred, dist_self]
end SubmodCardCond_7
open SubmodCardCond_7 in
/-- 用归纳法证明条件 HeightTransferCond_9。 -/ theorem hgoodHterm : HeightTransferCond_9 := by
  intro parAux_21 hTr _ lamAux_85 A n S 𝒜 σ _ _ _ _ ι _ Z w a y R D e p m hy hR hD hgood
  classical
  have hK := parAux_21 S
  have htermA : ∀ i, 0 ≤ D i + S.lamBinEnt := fun i =>
    (add_nonneg) ((A.valNonneg4 (hy i).1).trans (hy i).2.2) (valNonneg22 S)
  have hsub : ∀ s : Finset ι, ∑ i ∈ s, (D i + S.lamBinEnt) ≤ S.TrdegOverCondition := fun s =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun i _ _ => htermA i).trans hD
  have key : ∀ s : Finset ι, ∃ x, A.FamInter (s.card * R) (∑ i ∈ s, (D i + S.lamBinEnt)) x ∧
      S.EvalGtNcard (m + s.card * S.lamBinEntropy_2) fun P => (MatrixCond_2 P w ∧ ∀ i, S.MatrixCondZModCond P Z w (a i) (y i) (e i) p) ∧
        S.MatrixCondZModCond P Z w (∑ i ∈ s, a i) x (∑ i ∈ s, (e i + S.algIndepEqZero)) p := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨0, ⟨SmMask.IsFinGenerated.aevalIff, by simpa using BinFm.IntStep.aevalIff, by simp [A.depEqOne]⟩, ?_⟩
      refine hK.mono hgood (by simp) fun P hP hq => ⟨hq, ?_⟩
      simpa using contSmul S hP Z hq.1 p
    | @insert j s hj ih =>
      obtain ⟨x, ⟨fx, lx, derivationRatFunc_2⟩, hx⟩ := ih
      have hcard : s.card * R ≤ S.ratFuncSubmodule := (Nat.mul_le_mul_right R (Finset.card_le_univ s)).trans hR
      have hMonoEq_32 : S.SmH x := ⟨fx, lx.mono hcard, derivationRatFunc_2.trans (hsub s)⟩
      have honeA : R ≤ S.ratFuncSubmodule := (Nat.le_mul_of_pos_left R (Fintype.card_pos_iff.2 ⟨j⟩)).trans hR
      have hMonoEq_27 : S.SmH (y j) := ⟨(hy j).1, (hy j).2.1.mono honeA, (hy j).2.2.trans ((le_add_of_nonneg_right (valNonneg22 S)).trans
          ((Finset.single_le_sum (fun i _ => htermA i) (Finset.mem_univ j)).trans (hsub _)))⟩
      obtain ⟨hZeroSmul, -, htrAux⟩ := hTr S x (y j) hMonoEq_32 hMonoEq_27
      refine ⟨(APF.RMA.box x (y j)), ⟨fx.box (hy j).1, ?_, ?_⟩, ?_⟩
      · rw [Finset.card_insert_of_notMem hj, Nat.succ_mul]
        exact lx.box (hy j).2.1
      · rw [Finset.sum_insert hj]
        linarith [(hy j).2.2]
      · refine hK.mono (hK.and hx htrAux) ?_ fun P hP hq => ⟨hq.1.1, ?_⟩
        · rw [Finset.card_insert_of_notMem hj]
          push_cast
          linarith
        have h := (lamAux_85 S P Z w _ x _ p hP hq.1.2).box (a j) (y j) (e j) S.algIndepEqZero (hq.1.1.2 j) hq.2.2.1
        rw [Finset.sum_insert hj, Finset.sum_insert hj, add_comm (a j)]
        convert h using 1
        ring
  obtain ⟨x, hx, hrep⟩ := key Finset.univ
  rw [Finset.card_univ] at hx hrep
  exact ⟨x, hx, hK.mono hrep le_rfl fun _ _ hq => hq.2⟩
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M96049
open NumberField Module
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 以 Real.log |(D : ℝ)| 为上界。 -/ private theorem padicValIntLeLog_2 (s : Finset Nat.Primes) {D : ℤ} (hD : D ≠ 0) :
    ((∑ P ∈ s, padicValInt P D : ℕ) : ℝ) * Real.log 2 ≤ Real.log |(D : ℝ)| := by
  have hdvd : (∏ P ∈ s, ((P : ℕ) : ℤ) ^ padicValInt P D) ∣ D := by
    refine Finset.prod_dvd_of_coprime (fun P _ Q _ hPQ => ?_) fun P _ => ?_
    · refine IsCoprime.pow (Int.isCoprime_iff_gcd_eq_one.2 ?_)
      rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_primes P.2 Q.2).2 fun h => hPQ (Subtype.ext h)
    · have := Fact.mk P.2
      exact padicValInt_dvd D
  have hle : (2 : ℤ) ^ (∑ P ∈ s, padicValInt P D) ≤ |D| := by
    rw [← Finset.prod_pow_eq_pow_sum]
    refine (Finset.prod_le_prod₀ (fun _ _ => by positivity) fun P _ => ?_).trans
      (Int.le_of_dvd (abs_pos.2 hD) ((dvd_abs _ _).2 hdvd))
    exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast P.2.two_le) _
  have hle' : (2 : ℝ) ^ (∑ P ∈ s, padicValInt P D) ≤ |(D : ℝ)| := by exact_mod_cast hle
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) hle'
/-- 逐步推得条件 ArithAllDegreesFormCond_35。 -/ theorem bGtCont : ArithAllDegreesFormCond_35 := by
  intro finishAux_18 A n S₀ ξ bGt hκ cont
  obtain ⟨-, hcountA, -⟩ := finishAux_18 A.F
  choose s hs using hcountA
  have mem : ∀ P ∈ S₀.W.sigma s, P.1 ∈ S₀.W := fun P hP => (Finset.mem_sigma.1 hP).1
  refine ⟨
    { c₀ := 2000
      bGt := bGt
      W := S₀.W.sigma s
      pmin := S₀.pmin
      real18 := S₀.real18
      hP := fun P hP => S₀.hP P.1 (mem P hP)
      lam := S₀.lam
      κ := S₀.κ'
      hValueNonneg_3 := hκ
      ζ := S₀.ζ'
      ξ := ξ
      cont := fun P hP => cont P.1 (mem P hP)
      ratFuncSubmodule := S₀.ratFuncSubmodule
      TrdegOverCondition := S₀.TrdegOverCondition
      η := S₀.η
      one_le := S₀.one_le
      hValuePos_2 := S₀.hValuePos_2 },
    { mem := mem
      card := ?_
      eq := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      zeta := rfl }⟩
  have hD := discr_ne_zero A.F
  have hsum : S₀.W.card * finrank ℚ A.F ≤ (S₀.W.sigma s).card + 2 * ∑ P ∈ S₀.W, padicValInt P (discr A.F) :=
    calc S₀.W.card * finrank ℚ A.F = ∑ _P ∈ S₀.W, finrank ℚ A.F := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ P ∈ S₀.W, ((s P).card + 2 * padicValInt P (discr A.F)) := Finset.sum_le_sum fun P _ => hs P
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.card_sigma]
  have hsum' : (S₀.W.card : ℝ) * finrank ℚ A.F ≤ (S₀.W.sigma s).card + 2 * ((∑ P ∈ S₀.W, padicValInt P (discr A.F) : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have hvAux := padicValIntLeLog_2 S₀.W hD
  have hL : 0 ≤ Real.log |(discr A.F : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs hD)
  have hl2Aux := Real.log_two_gt_d9
  have hd : (0 : ℝ) < finrank ℚ A.F := Nat.cast_pos.2 finrank_pos
  have hv0Aux : (0 : ℝ) ≤ ((∑ P ∈ S₀.W, padicValInt P (discr A.F) : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [SubRead.card, SmMask.dim, logRootDiscr]
  rw [mul_div_assoc', sub_le_iff_le_add, ← add_div, le_div_iff₀ hd]
  nlinarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end
end

section -- P.M73736
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
/-- 用线性估计证明 z / 2 ≤ z - Real.log (LiftData.finInf z) 等条件。 -/ private theorem logBound_436 {z : ℝ} (hz : 0 ≤ z) :
    z / 2 ≤ z - Real.log (LiftData.finInf z) ∧ z - Real.log (LiftData.finInf z) ≤ z / 2 + Real.log 2 := by
  have hm : LiftData.finInf z = ⌊Real.exp (z / 2)⌋₊ := rfl
  have hy0 : 0 < Real.exp (z / 2) := Real.exp_pos _
  have hy1 : 1 ≤ Real.exp (z / 2) := Real.one_le_exp (by positivity)
  have hm1 : (1 : ℝ) ≤ LiftData.finInf z := by
    rw [hm]
    exact_mod_cast Nat.le_floor (by simpa using hy1)
  have subringEq_57 : (LiftData.finInf z : ℝ) ≤ Real.exp (z / 2) := by
    rw [hm]
    exact Nat.floor_le hy0.le
  have hymImpl : Real.exp (z / 2) < LiftData.finInf z + 1 := by
    rw [hm]
    exact Nat.lt_floor_add_one _
  have diffExp : Real.log (Real.exp (z / 2)) = z / 2 := Real.log_exp _
  constructor
  · have := Real.log_le_log (by linarith) subringEq_57
    linarith
  · have h2 : Real.exp (z / 2) / 2 ≤ LiftData.finInf z := by linarith
    have := Real.log_le_log (by positivity) h2
    rw [Real.log_div hy0.ne' two_ne_zero] at this
    linarith
/-- 证明基数的比较关系。 -/ private theorem cardMembershipLePow (x : ℝ) :
    ∀ (p : ℕ) (z : ℝ), (LiftData.cardMembership x p z).card ≤ 2 ^ p
  | 0, z => by simp [LiftData.cardMembership]
  | p + 1, z => by
    simp only [LiftData.cardMembership]
    rw [pow_succ, mul_two]
    exact (Finset.card_union_le _ _).trans
      (add_le_add (cardMembershipLePow x p _) (cardMembershipLePow x p _))
/-- 用归纳法证明 z ≤ 2 ^ p * z' 等条件。 -/ private theorem zLePow {x : ℝ} (hx : 1 ≤ x) (p : ℕ) :
    ∀ z : ℝ, 0 ≤ z → ∀ z' ∈ LiftData.cardMembership x p z, z ≤ 2 ^ p * z' ∧ 2 ^ p * z' ≤ z + 6 * x * (2 ^ p - 1) := by
  induction p with
  | zero =>
    intro z _ z' hz'
    simp only [LiftData.cardMembership, Finset.mem_singleton] at hz'
    subst hz'
    simp
  | succ p ih =>
    intro z hz z' hz'
    have step : ∀ w : ℝ, z / 2 ≤ w → w ≤ z / 2 + 3 * x → z' ∈ LiftData.cardMembership x p w → z ≤ 2 ^ (p + 1) * z' ∧ 2 ^ (p + 1) * z' ≤ z + 6 * x * (2 ^ (p + 1) - 1) := by
      intro w hw₁ hw₂ hw
      obtain ⟨h₁, h₂⟩ := ih w (by linarith) z' hw
      rw [pow_succ', mul_assoc]
      constructor <;> linarith
    simp only [LiftData.cardMembership, Finset.mem_union] at hz'
    obtain ⟨h₁, h₂⟩ := logBound_436 hz
    rcases hz' with hz' | hz'
    · exact step _ (by linarith) le_rfl hz'
    · exact step _ h₁ (by linarith [Real.log_two_lt_d9]) hz'
/-- 清除分母后证明条件 HeightTransferDepCondCond_5。 -/ theorem hzDivLeIff : HeightTransferDepCondCond_5 := by
  intro x p z hx hz
  refine ⟨cardMembershipLePow x p z, fun z' hz' => ?_⟩
  obtain ⟨h₁, h₂⟩ := zLePow hx p z hz z' hz'
  have hp : (0 : ℝ) < 2 ^ p := by positivity
  constructor
  · rw [div_le_iff₀ hp]
    linarith
  · calc z' = 2 ^ p * z' / 2 ^ p := by field_simp
      _ ≤ (z + 6 * x * 2 ^ p) / 2 ^ p := by gcongr; linarith
      _ = z / 2 ^ p + 6 * x := by field_simp
end Arithmetic.AllDegreesForm.GaussianGeometryMethod
end

section -- P.M50463
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open NumberField Module
/-- 求出 J ^ ((k : ℝ) / 20) 的等价表达式。 -/ private theorem powEq_110 {J : ℝ} (hJA : 0 ≤ J) (k : ℕ) :
    J ^ ((k : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hJA]
  congr 1
  ring
/-- 逐步推得 Ω.r ≤ indicator2 F + 1。 -/ private theorem indicatorEqBound_3 (F : Type) [Field F] [NumberField F] {n : ℕ} (Ω : ValEqElimCond F n) :
    Ω.r ≤ indicator2 F + 1 := by
  have h1 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Ω.r ≤ 2 ^ (Nat.clog 2 (finrank ℚ F) + 2 + 1) := by
    calc 2 ^ Ω.r ≤ 8 * finrank ℚ F := Ω.card
      _ ≤ 8 * 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.mul_le_mul_left 8 h1
      _ = 2 ^ (Nat.clog 2 (finrank ℚ F) + 2 + 1) := by ring
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2
set_option maxRecDepth 5000 in
/-- 清除分母后证明条件 ArithAllDegreesFormCond_21。 -/ theorem hQPowLePowLeft : ArithAllDegreesFormCond_21 := by
  intro A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨hc₀, -, -, hlam, -, isLtAux_6, hMaxBound_2, hη⟩ := h.above.eq
  have hb : 20 ≤ b := h.facBd.hBBd2
  have subIff_4 : 11 * (n : ℝ) + 20 ≤ t := h.facBd.hPowBd14.2.1
  have hLog12 : (20 : ℝ) ≤ t := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have ht1Aux : (1 : ℝ) ≤ t := by linarith
  have hByEq_5 : (20 : ℝ) ≤ J := h.facBd.hJBound
  have hJ0Aux : (0 : ℝ) < J := by linarith
  have hp : t ^ (10 * (b + 30)) ≤ J := h.facBd.hPowLeJ_3
  have hLamEq_12 : (S.lam : ℝ) = (S₀.lam : ℝ) := by rw [hlam]
  have hl1Aux : t ^ b ≤ (S.lam : ℝ) := by rw [hLamEq_12, h.num.lam]; exact Nat.le_ceil _
  have hl2Aux : (S.lam : ℝ) ≤ t ^ (b + 1) := by
    have hc : (S.lam : ℝ) < t ^ b + 1 := by
      rw [hLamEq_12, h.num.lam]; exact Nat.ceil_lt_add_one (by positivity)
    have hm : t ^ b * 2 ≤ t ^ b * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e : t ^ (b + 1) = t ^ b * t := pow_succ t b
    nlinarith [one_le_pow₀ (n := b) ht1Aux]
  set c : ℝ := J ^ (1 / 20 : ℝ)
  have hc0 : 0 ≤ c := by positivity
  have hpowA (k : ℕ) (e : ℝ) (he : e = (k : ℝ) / 20) : J ^ e = c ^ k := by
    rw [he, powEq_110 hJ0Aux.le]
  have hJcAux : J = c ^ 20 := by
    rw [← hpowA 20 1 (by norm_num), Real.rpow_one]
  have hx : t ^ (b + 30) ≤ c ^ 2 := by
    have h1 : (t ^ (b + 30)) ^ 10 ≤ (c ^ 2) ^ 10 :=
      calc (t ^ (b + 30)) ^ 10 = t ^ (10 * (b + 30)) := by ring
        _ ≤ J := hp
        _ = (c ^ 2) ^ 10 := by rw [hJcAux]; ring
    exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1
  have hc2Aux : 4000 ≤ c ^ 2 := by
    have h3 : (20 : ℝ) ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) hLog12 3
    have h4 : t ^ 3 ≤ t ^ (b + 30) := pow_le_pow_right₀ ht1Aux (by omega)
    linarith
  have hc1 : 2 ≤ c := by nlinarith
  have hPowEqBy_106 : (S.ratFuncSubmodule : ℝ) ≤ c ^ 5 := by
    rw [isLtAux_6, h.num.ratFuncSubmodule, ← hpowA 5 (1 / 4) (by norm_num)]
    exact Nat.floor_le (by positivity)
  have hPowEqBy_128 : c ^ 4 ≤ (S.ratFuncSubmodule : ℝ) := by
    have hf := Nat.lt_floor_add_one (c ^ 5)
    rw [← hpowA 5 (1 / 4) (by norm_num), ← h.num.ratFuncSubmodule, ← isLtAux_6, hpowA 5 (1 / 4) (by norm_num)] at hf
    have h4 : 1 ≤ c ^ 4 := one_le_pow₀ (by linarith)
    have e : c ^ 5 = c ^ 4 * c := pow_succ c 4
    nlinarith
  have hmgAux : S.lamBinEnt ≤ c ^ 12 := by
    have hsq : (S.ratFuncSubmodule : ℝ) ^ 2 ≤ (c ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) hPowEqBy_106 2
    have e : c ^ 12 = (c ^ 5) ^ 2 * c ^ 2 := by ring
    rw [SubRead.lamBinEnt, hc₀, e]
    nlinarith [mul_le_mul_of_nonneg_left hc2Aux (by positivity : (0 : ℝ) ≤ (c ^ 5) ^ 2)]
  have hLeTransEq_16 : 0 ≤ S.lamBinEnt := by rw [SubRead.lamBinEnt, hc₀]; positivity
  have hPowEqBy_140 : S.lamBinEnt ≤ J ^ 3 := by
    rw [hJcAux, ← pow_mul]
    exact hmgAux.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hByEq_26 : (S.ratFuncSubmodule : ℝ) ≤ J := by
    rw [hJcAux]; exact hPowEqBy_106.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hn : 0 < n := h.par.hLe_4.2.1
  have hcountA (r : ℕ) (hr : r ≤ 40 * n * indicator2 A.F) : Q ^ 100 * V * (r + 1) ≤ U := by
    have h1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow n (p + 1) (Nat.succ_pos p)
    have h2 : r + 1 ≤ (r + 1) ^ n := Nat.le_self_pow hn.ne' _
    calc Q ^ 100 * V * (r + 1) = Q ^ 100 * V * (1 * (r + 1)) := by ring
      _ ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ ≤ U := h.par.count r hr
  have hQV : 1 ≤ Q ^ 100 * V := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (by have := h.par.hLe_4.1; omega))
      (by have := h.par.hLe_4.2.2.2.1; omega))
  refine ⟨(pow_le_pow_right₀ ht1Aux hb).trans hl1Aux, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, subIff_4⟩
  ·
    rw [hpowA 2 (1 / 10) (by norm_num)]
    have hm : (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 := mul_le_mul_of_nonneg_right hl2Aux (by positivity)
    have e : t ^ (b + 1) * t ^ 29 = t ^ (b + 30) := by ring
    linarith
  ·
    have hle : J ≤ Real.exp t :=
      calc J = Real.exp (Real.log J) := (Real.exp_log hJ0Aux).symm
        _ ≤ Real.exp t := Real.exp_le_exp.2 h.facBd.logBd7
    rw [Real.exp_neg]
    exact inv_anti₀ hJ0Aux hle
  ·
    simpa using hcountA 0 (Nat.zero_le _)
  ·
    calc G.r + 1 ≤ Q ^ 100 * V * (G.r + 1) := Nat.le_mul_of_pos_left _ hQV
      _ ≤ U := hcountA G.r G.r_le
  ·
    exact (indicatorEqBound_3 A.F Ω).trans ((Nat.le_mul_of_pos_left _ hQV).trans
      (hcountA _ (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) h.par.hLe_4.2.1))))
  ·
    rw [hpowA 12 (3 / 5) (by norm_num)]
    exact hmgAux
  ·
    rw [SubRead.lamBinEntropy_2, hMaxBound_2, hη, h.num.TrdegOverCondition, h.num.η]
    positivity
  ·
    rw [SubRead.lamBinEntropy_2, hMaxBound_2, hη, h.num.TrdegOverCondition, h.num.η, inv_pow, div_inv_eq_mul]
    have e : 24 * J ^ 5 = 12 * (J ^ 3 + J ^ 3) * J ^ 2 := by ring
    rw [e]
    gcongr
  ·
    rw [SubRead.algIndepEqZero, hη, h.num.η]
    have addBd7 : 8 * t ^ 2 ≤ J := by
      have h3 : t ^ 3 ≤ J := (pow_le_pow_right₀ ht1Aux (by omega)).trans hp
      have e : t ^ 3 = t ^ 2 * t := pow_succ t 2
      nlinarith [mul_le_mul_of_nonneg_left hLog12 (by positivity : (0 : ℝ) ≤ t ^ 2)]
    have h' : 8 * (S.ratFuncSubmodule : ℝ) * J⁻¹ ^ 2 ≤ (1 / t) ^ 2 :=
      calc 8 * (S.ratFuncSubmodule : ℝ) * J⁻¹ ^ 2 ≤ 8 * J * J⁻¹ ^ 2 := by gcongr
        _ = 8 / J := by field_simp
        _ ≤ (1 / t) ^ 2 := by
          rw [div_pow, one_pow, div_le_div_iff₀ hJ0Aux (by positivity)]
          linarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / t)]
    exact Real.sqrt_le_sqrt h'
  ·
    have h1 := h.above.card
    have h2 := h.num.card
    have h3 : logRootDiscr A.F ≤ J := h.par.size.2.1
    have hPowEqLeSelfPow_3 : J ≤ J ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
    have e : J ^ 9 = J ^ 8 * J := pow_succ J 8
    nlinarith [mul_le_mul_of_nonneg_left hByEq_5 (by positivity : (0 : ℝ) ≤ J ^ 8)]
  ·
    rw [hpowA 4 (1 / 5) (by norm_num)]
    exact hPowEqBy_128
  ·
    rw [hpowA 5 (1 / 4) (by norm_num)]
    exact hPowEqBy_106
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M19467
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits
variable {n : ℕ} {σ : Type}
/-- 分情况证明和式的比较关系。 -/ private theorem sumEqSub_4 {M : Type} [AddCommMonoid M] {k : ℕ} (hk : k ≤ n) (f : ℕ → M) :
    ∑ i : Fin n, (if (i : ℕ) + 1 = k then f i else 0) = if 0 < k then f (k - 1) else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single (⟨k - 1, by omega⟩ : Fin n)
      (fun i _ hi => ite_eq_right fun e => hi (Fin.ext (by simp; omega))) (by simp), ite_eq_left (by simp; omega)]
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)
/-- 分情况证明和式的比较关系。 -/ private theorem sumEqSub_3 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (f : ℕ → ℝ) :
    ∑ i : Fin n, (cardIffValEq o (α, i) : ℝ) * f i = if 0 < o α then f (o α - 1) else 0 := by
  rw [← sumEqSub_4 ho]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cardIffValEq]
  split_ifs <;> simp
/-- 分情况证明subMemL的比较关系。 -/ private theorem subMembershipEq_32 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (l : ℕ) :
    subMemL (fun j : Fin n => cardIffValEq o (α, j)) l = if l < o α then 1 else 0 := by
  rw [subMemL, Finset.sum_congr rfl (g := fun i : Fin n =>
      if (i : ℕ) + 1 = o α then (if l ≤ (i : ℕ) then (1 : ℝ≥0) else 0) else 0)
    fun i _ => by simp only [cardIffValEq]; split_ifs <;> rfl, sumEqSub_4 ho fun i => if l ≤ i then (1 : ℝ≥0) else 0]
  split_ifs <;> first | rfl | omega
/-- 分情况证明左端表达式等于 o α * κ。 -/ private theorem mulEq_698 (o : σ → ℕ) {α : σ} (ho : o α ≤ n) (κ : ℝ) :
    Ultralimits.eNNRealLeMetric n κ (fun j : Fin n => cardIffValEq o (α, j)) = o α * κ := by
  rw [Ultralimits.eNNRealLeMetric, Finset.sum_congr rfl fun i _ => mul_assoc _ _ _, sumEqSub_3 o ho fun i => ((i : ℝ) + 1) * κ]
  split_ifs with h
  · rw [Nat.cast_sub h]
    ring
  · simp [Nat.eq_zero_of_not_pos h]
/-- 分情况证明左端表达式等于 (∑ α, min (o α) (o' α) : ℕ) * S.κ。 -/ private theorem minEq_9 [Fintype σ] [DecidableEq σ] {A : SmMask} (S : SubRead A n) {o o' : σ → ℕ}
    (ho : ∀ α, o α ≤ n) (ho' : ∀ α, o' α ≤ n) : singleLe S (fun q => (cardIffValEq o q : ℝ)) (fun q => (cardIffValEq o' q : ℝ)) = (∑ α, min (o α) (o' α) : ℕ) * S.κ := by
  simp only [singleLe, Fintype.sum_prod_type]
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α _ => ?_
  have inner : ∀ i : Fin n, ∑ β, ∑ j : Fin n, (cardIffValEq o (α, i) : ℝ) * cardEqT σ n S.κ (α, i) (β, j) * cardIffValEq o' (β, j) = (cardIffValEq o (α, i) : ℝ) *
          if 0 < o' α then ((min (i : ℕ) (o' α - 1) : ℕ) + 1) * S.κ else 0 := by
    intro i
    rw [Finset.sum_eq_single α
      (fun β _ hβ => Finset.sum_eq_zero fun j _ => by simp [cardEqT, Ne.symm hβ]) (by simp), ← sumEqSub_3 o' (ho' α) fun j => ((min (i : ℕ) j : ℕ) + 1 : ℝ) * S.κ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [cardEqT, ite_true]
    ring
  rw [Finset.sum_congr rfl fun i _ => inner i, sumEqSub_3 o (ho α) fun i => if 0 < o' α then ((min i (o' α - 1) : ℕ) + 1 : ℝ) * S.κ else 0]
  split_ifs with h h'
  · rw [show min (o α) (o' α) = min (o α - 1) (o' α - 1) + 1 by omega]
    push_cast
    ring
  · simp [Nat.eq_zero_of_not_pos h']
  · simp [Nat.eq_zero_of_not_pos h]
/-- 分情况证明条件 TypCondCond_7。 -/ theorem mvPolyHo : TypCondCond_7 := by
  intro A n S σ _ _ o ho
  have mvPA := S.hValueNonneg_3
  refine ⟨?_, ?_, fun α l => subMembershipEq_32 o (ho α) l, fun o' ho' => minEq_9 S ho ho', ?_⟩
  · simp only [valLtOne, Pi.zero_apply, NNReal.coe_zero, sub_zero]
    rw [minEq_9 S ho ho, Real.sq_sqrt (by positivity)]
    simp
  · rw [Fintype.sum_prod_type]
    push_cast
    refine Finset.sum_le_sum fun α _ => ?_
    rw [Finset.sum_congr rfl fun i _ => (mul_one (cardIffValEq o (α, i) : ℝ)).symm, sumEqSub_3 o (ho α) fun _ => 1]
    split_ifs with h
    · exact_mod_cast h
    · positivity
  · intro B _ top bot hP
    have hb : ∀ β, o (bot β) ≤ n := fun β => ho _
    refine ⟨fun β l => ?_, ?_⟩
    · simp only [subMembershipEq_32 o (ho _), hP.2 β]
      refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> first | omega | simp
    · simp only [mulEq_698 o (ho _), univFilter_9, Finset.card_filter]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hP.2 β]
      split_ifs with h
      · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr h)]
        ring
      · simp [not_not.mp h]
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M48957
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.G (InrD mat2)
set_option maxRecDepth 4096 in
/-- 用反证法证明条件 DepCondCond_12。 -/ theorem varArithDep_7 : DepCondCond_12 := by
  intro levelAux submodCondFilter residueEqZero A n ι _ _ K dep τ a hK _ w x b hx sqrtLog_7 hD
  have ExpSpanBoundCond := submodCondFilter K hK
  have matrixAux_72 := residueEqZero K hK a.F (K.mvPIffEval (mat2 dep))
  have SL := levelAux K.S a.F
  obtain ⟨hLe, hL2, hAbsPosEq, hLinearCombinationEq_3⟩ := hK.mulBoundAux_13
  set L : ℕ := ⌈K.erA 4⌉₊
  have hx1 : K.SubmodCond_8 1 x := hx.1
  obtain ⟨hfin, hlab, hDx⟩ := hx1
  obtain ⟨⟨hrf, hrlImpl, hRangeEq_4⟩, hrn, -, c, hc1, hc2Aux, hCutEqMin⟩ :=
    K.S.bGt.twist.logPos a.q a.Λ x (1 * K.ρ) L ⌊b⌋ a.intE hfin hlab hAbsPosEq
  set r := Ultralimits.AMAlg.sumSm2 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0) x
  have hr2Aux : K.SubmodCond_8 2 r := by
    unfold RealDep.SubmodCond_8
    refine ⟨hrf, hrlImpl.mono (by omega), ?_⟩
    have h0 := hK.valuePos_12
    push_cast at hDx ⊢
    linarith
  have hMulLeQ_2 : 2 ≤ K.Q ^ 10 := le_trans (by norm_num) (hK.hLe_4.trans (Nat.le_self_pow (by norm_num) _))
  have separableAux_20 : K.SubmodSubmodCondCond r := ExpSpanBoundCond.mid 2 r hr2Aux hMulLeQ_2
  have hMatrixEq_47 := matrixAux_72.levelAux w x (K.erA 60) 100 1 hx
  have computableAux_145 := SL.comp x (K.erA 60) ((100 : ℕ) * K.π) ((1 : ℕ) * K.μ)
    (AMAlg.maxMin9 ((⌊b⌋ : ℤ) : ℝ) (L : ℝ≥0)) (AMAlg.maxMin8 _ _) (AMAlg.lipschitzMaxMin _ _) hMatrixEq_47
  have hπ := hK.arithmeticOrder.1
  have hμ := hK.valueNonneg_10
  have hAevalNeZero_4 := hK.oneLeLam 10
  have hPowEq_198 : K.S.NatDegreeBddDegreeCond_2 a.F r (K.erA 60) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    SL.mono r _ _ _ _ _ _ computableAux_145 le_rfl (by push_cast; linarith) (by push_cast; nlinarith)
  have htop := a.top r (K.erA 60) separableAux_20 (hK.valPos4 60).le hPowEq_198
  have hJA := hK.valuePos_3
  have hlam := hK.lamBound_3
  have hLamEqDivEqMulInv : 0 ≤ K.lam * K.J := by positivity
  have intermediateFieldIndepConditionMap : (K.Q : ℝ) * K.erA 10 = K.erA 9 := hK.addEq_58 9
  have hPowEqPowEq_3 : (K.Q : ℝ) ^ 11 * K.erA 60 = K.erA 49 := hK.powEq_4 (a := 11) (i := 49) (j := 60) rfl
  have e8 : K.erA 4 * K.erA 4 = K.erA 8 * K.lam := RealDep.LamLowDepData.mulEqLam (K := K) 4 4
  have addLePow_15 := hK.mulBoundAux_6 (i := 9) (j := 40) (by norm_num)
  have hMulBoundEq_5 := hK.mulBoundAux_6 (i := 9) (j := 49) (by norm_num)
  have modelAux_5 := hK.mulBoundAux_6 (i := 8) (j := 9) (by norm_num)
  have primrecGtPair := hK.valPos4 4
  have hLowerE := hK.valPos4 10
  have hValuePosEq_3 := hK.valPos4 40
  have t1 : K.erA 10 * K.J * radius r.negShift ≤ K.erA 9 * (K.lam * K.J) := by
    calc K.erA 10 * K.J * radius r.negShift ≤ K.erA 10 * K.J * (K.Q * K.lam) := mul_le_mul_of_nonneg_left (hrn.trans sqrtLog_7) (by positivity)
      _ = (K.Q * K.erA 10) * (K.lam * K.J) := by ring
      _ = K.erA 9 * (K.lam * K.J) := by rw [intermediateFieldIndepConditionMap]
  have t2 : (K.Q : ℝ) ^ 11 * K.lam * K.J * K.erA 60 = K.erA 49 * (K.lam * K.J) := by
    rw [← hPowEqPowEq_3]; ring
  have t3A : K.erA 40 * K.J ≤ K.erA 40 * (K.lam * K.J) := by
    have := mul_le_mul_of_nonneg_left hlam (mul_nonneg hValuePosEq_3.le hJA.le)
    nlinarith
  have univPiFinset : K.erA 49 * (K.lam * K.J) + K.erA 40 * (K.lam * K.J) ≤ K.erA 9 * (K.lam * K.J) := by
    nlinarith
  have ltOfLeOfNeSubAddCancel : 4 * (K.erA 9 * (K.lam * K.J)) ≤ K.erA 8 * (K.lam * K.J) := by nlinarith
  have hAddLePow : -A.logAux_2 a.q a.Λ r + A.logAux_2 a.q a.Λ x ≤ K.erA 8 * (K.lam * K.J) := by
    have hD' : A.logAux_2 a.q a.Λ x ≤ 2 * (K.erA 9 * (K.lam * K.J)) := by linarith
    linarith
  refine ⟨c, ?_, ?_, ?_⟩
  · have h1 : (⌊b⌋ : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hc1
    linarith [Int.lt_floor_add_one b]
  · have h1 : (c : ℝ) ≤ (⌊b⌋ : ℝ) + (L : ℝ) := by exact_mod_cast hc2Aux
    linarith [Int.floor_le b]
  · by_contra! hlt
    have hHComp : (0 : ℝ) < L := by exact_mod_cast hAbsPosEq
    have h1 : (L : ℝ) * A.poly2 a.q a.Λ (x.step c) < (L : ℝ) * (-(K.erA 4 * K.J)) := mul_lt_mul_of_pos_left hlt hHComp
    have h2 : (L : ℝ) * (-(K.erA 4 * K.J)) ≤ K.erA 4 * (-(K.erA 4 * K.J)) := mul_le_mul_of_nonpos_right hLe (by nlinarith)
    have h3 : K.erA 4 * (-(K.erA 4 * K.J)) = -(K.erA 8 * (K.lam * K.J)) := by
      rw [show K.erA 4 * (-(K.erA 4 * K.J)) = -((K.erA 4 * K.erA 4) * K.J) by ring, e8]; ring
    linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M16044
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21 ZMod2)
open Arithmetic.E.UFRep (eNNRealId DepCond_2)
open Arithmetic.G (InrD mat2)
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0}
/-- 改写后证明积的比较关系。 -/ private theorem depGe (hR : ArithCond_7) (hF : DepMatrixDepCond) {a : DepPrimesMatrixDepData K dep τ} (hK : K.LamLowDepData)
    (V : a.DepSubMembershipFinDepData) {g : sgEquiv} {z : ι → K.C → ℤ} {s t : InrD dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : saMvP (submodAux_21 g a.F) (eNNRealId (matrixDep_3 K dep z) a.F) K.π) :
    K.ssrMvP a.F (matrixDep_4 K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.erA 52)
      90 1 := by
  obtain ⟨h₀, -, -, hpullImpl, -⟩ := (hF K).2 dep z 0
  rw [h₀, zero_add] at hpullImpl
  have hoff' : saMvP (submodAux_21 g a.F) (eNNRealId (matrixDep_3 K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have h₁ := (hR K hK a.F (K.mvPIffEval (mat2 dep))).carry a.F (matrixDep_3 K dep z) (matrixDep_4 K dep z) g
    (G.wt dep s t) (V.x s t) (K.erA 60) 99 1 1 a.hElimGt.1 hoff' hpullImpl (V.rep s t hst).2.1
  have h₂ := (hR K hK a.F (matrixDep_4 K dep z)).mono _ _ _ _ _ 90 _ 1 h₁
    (hK.powLeLeOneInvPosLe (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₂
/-- 改写后证明关于乘方的断言。 -/ private theorem stepSpecialisesElim (hS : DepCond_7) {a : DepPrimesMatrixDepData K dep τ} (hK : K.LamLowDepData)
    (depAux_133 : DepTauDep K dep τ) (V : a.DepSubMembershipFinDepData) {g : sgEquiv} {z : ι → K.C → ℤ} {s t : InrD dep → ℝ≥0} (l : ℤ)
    (hw : DepCond_2 s t)
    (h : K.ssrMvP a.F (matrixDep_4 K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t)
      ((1 : ℕ) * K.erA 52) 90 1) : a.submodAux_47 (A.cardPos2 g ((V.x s t).step l)) (specialisesElim K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK depAux_133 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁
/-- 清除分母后证明条件 DepCondCond_21。 -/ theorem depSubgroupEquiv : DepCondCond_21 := by
  intro hR hF hP hS hO A n ι _ _ K dep τ a hK depAux_133 V
  have exMatFull : ∀ (g : sgEquiv) z s t (l : ℤ), DepCond_2 s t → saMvP (submodAux_21 g a.F) (eNNRealId (matrixDep_3 K dep z) a.F) K.π →
      a.submodAux_47 (A.cardPos2 g ((V.x s t).step l)) (specialisesElim K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.submodAux_47 (A.cardPos2 g ((V.x s t).step l)) (specialisesElim K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := depGe hR hF hK V hw.1 hoff
    refine ⟨stepSpecialisesElim hS hK depAux_133 V l hw hrp, fun hle => stepSpecialisesElim hS hK depAux_133 V l hw ?_⟩
    exact hP K hK a.F z 0 s t _ _ _ _ _ (fun β => Or.inl (hle β)) hrp
  have hadm : ∀ x, a.SrLam x → ExpLogCond K a.q a.PrimrecConstCond 2 x.y := fun x hx l I =>
    (hx.1 l I).trans (by gcongr; norm_num)
  refine ⟨exMatFull, fun x hx => ⟨(exMatFull (a.mv x.y) x.y x.s x.t _ hx.2 (a.submodMatrixDep x.y (hadm x hx))).1, ?_⟩⟩
  have hrp := depGe hR hF hK V hx.2.1 (a.submodMatrixDep x.y (hadm x hx))
  have hIcoInclusion := V.subA x.s x.t x.β
  have hb : |((V.subMemL x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.sig| ≤ 2 * K.erA 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [hIcoInclusion.1, hIcoInclusion.2]
  have h₁ := hS a hK depAux_133 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2 hrp hb
  have e : 2 * (2 * K.erA 4) / K.lam = 4 / (K.Q : ℝ) ^ 4 := by
    rw [RealDep.LamLowDepData.lamEq_4]
    field_simp [hK.lamStrictBd.ne', (hK.powBd2 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 := one_div_le_one_div_of_le (hK.powBd2 4) (hK.relLe (by norm_num))
  have hle : 1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.erA 4) / K.lam ≤ 5 / (K.Q : ℝ) ^ 4 := by
    rw [e]
    have : 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 := by ring
    linarith
  exact (hO a hK depAux_133 _ (V.val x) _ (V.valBd2 x) _ _ _ _ h₁).1 hle le_rfl
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M91855
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)
/-- 逐步推得条件 DepCondCond_13。 -/ theorem depMvPoly : DepCondCond_13 := by
  intro finishAux_2 liouvilleAux liouvilleAux_4 arithmeticCond _ liouvilleAux_5 liouvilleAux_3 A n ι _ _ K dep τ a hK hS N s t y
    hN hst hrp
  have hSphereMem := a.mvP4 N s t y hN hst hrp
  have hmid : K.SubmodSubmodCondCond y := (arithmeticCond K hK).mid (K.Q ^ 10) y hrp.1 le_rfl
  have hLevelFrame := (finishAux_2 K.S a.F).rep _ _ y _ _ _ hrp.2
  have hPowEqBy_143 : K.S.NatDegreeBddDegreeCond_2 a.F y (N * K.erA 50) (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) := by
    push_cast at hLevelFrame
    exact hLevelFrame
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hJA := hK.valuePos_3
  have hlam := hK.lamBound_3
  have subNeZero := hK.valPos4 10
  have hSubmodZModEq_2 := hK.valPos4 40
  have hZeroLeEq_3 := hK.valPos4 50
  have he0 : 0 ≤ (N : ℝ) * K.erA 50 := mul_nonneg (Nat.cast_nonneg N) hZeroLeEq_3.le
  have htop := a.top y (N * K.erA 50) hmid he0 hPowEqBy_143
  unfold SmMask.logAux_2 at htop
  have hfam := ((liouvilleAux_5 K hK).2 a.F a.wittVec4 a.hElimGt (liouvilleAux K dep τ hK hS).card.2.2).1
    (fun α => (a.size α).2) 10 (by norm_num)
  have hc : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.powBoundAux_13 (show 10 <        59 by norm_num)
  have sqrtLog_7 := (liouvilleAux_3 K hK a.F _ _ _ y y _ _ 10 10 (K.Q ^ 10) (K.Q ^ 10) hfam hrp hrp le_rfl le_rfl
    hc).2.2.1
  have hX : radius y.negShift ≤ N * (9 / 10 * K.Q * K.lam) + N * K.erA 50 := by
    have hw := ((liouvilleAux_4 K dep τ hK hS).depAux_13 N s t hst).1
    have := (abs_le.1 sqrtLog_7).2
    linarith
  have hQe : (K.Q : ℝ) * K.erA 10 = K.erA 9 := hK.addEq_58 9
  have pointsAux_15 : (K.Q : ℝ) ^ 11 * K.erA 50 = K.erA 39 := hK.powEq_4 (by norm_num)
  have hLamEqZeroLe : K.erA 50 ≤ K.lam := by
    have := hK.powLeLeOneInvPosLe (show 0 ≤ 50 by norm_num)
    rwa [RealDep.LamLowDepData.lamEq_3] at this
  have valuePosOneNeZero := hK.mulBoundAux_6 (show 9 < 10 by norm_num)
  have hMulBoundEq_4 := hK.mulBoundAux_6 (show 9 < 39 by norm_num)
  have hMulBoundEq_3 := hK.mulBoundAux_6 (show 9 < 40 by norm_num)
  have hP0 : 0 ≤ (N : ℝ) * K.J * K.lam := mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hJA.le) (zero_le_one.trans hlam)
  have hP1 : K.J ≤ (N : ℝ) * K.J * K.lam := by
    have h1 : 1 ≤ (N : ℝ) * K.lam := one_le_mul_of_one_le_of_one_le hN1 hlam
    calc K.J = K.J * 1 := (mul_one _).symm
      _ ≤ K.J * ((N : ℝ) * K.lam) := mul_le_mul_of_nonneg_left h1 hJA.le
      _ = (N : ℝ) * K.J * K.lam := by ring
  have a1 : K.erA 10 * K.J * radius y.negShift ≤ K.erA 10 * K.J * (N * (9 / 10 * K.Q * K.lam) + N * K.erA 50) := mul_le_mul_of_nonneg_left hX (mul_nonneg subNeZero.le hJA.le)
  have a2 : K.erA 10 * K.J * (N * K.erA 50) ≤ K.erA 10 * ((N : ℝ) * K.J * K.lam) :=
    calc K.erA 10 * K.J * (N * K.erA 50) = (K.erA 10 * K.J * N) * K.erA 50 := by ring
      _ ≤ (K.erA 10 * K.J * N) * K.lam := mul_le_mul_of_nonneg_left hLamEqZeroLe (mul_nonneg (mul_nonneg subNeZero.le hJA.le) (Nat.cast_nonneg N))
      _ = K.erA 10 * ((N : ℝ) * K.J * K.lam) := by ring
  have a3 : K.erA 10 * K.J * (N * (9 / 10 * K.Q * K.lam)) = 9 / 10 * K.erA 9 * ((N : ℝ) * K.J * K.lam) := by
    rw [← hQe]; ring
  have a4A : (K.Q : ℝ) ^ 11 * K.lam * K.J * (N * K.erA 50) = K.erA 39 * ((N : ℝ) * K.J * K.lam) := by
    rw [← pointsAux_15]; ring
  have ackBd2 : K.erA 40 * K.J ≤ K.erA 40 * ((N : ℝ) * K.J * K.lam) := mul_le_mul_of_nonneg_left hP1 hSubmodZModEq_2.le
  have hMulEqMulLeMul_2 := mul_le_mul_of_nonneg_right valuePosOneNeZero hP0
  have hMulLeMulOfNonnegRightEq_23 := mul_le_mul_of_nonneg_right hMulBoundEq_4 hP0
  have hMulLeMulOfNonnegRightEq_25 := mul_le_mul_of_nonneg_right hMulBoundEq_3 hP0
  have reindexFromBlocks := mul_nonneg (hK.valPos4 9).le hP0
  linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M22104
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA CAT0
/-- 逐步推得条件 TypCondCond_6。 -/ theorem lawClose : TypCondCond_6 := by
  intro A q ι _ y y' h u g c m G r δ a b law hr hu opTgt close algebraMapPrimrecSucc
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have tendstoGtAtTop : 0 ≤ r := hr ▸ valNN _
  have smul : ∀ (t : ℝ≥0) (x : A.M.F) n, (A.natNeEval2 q).b (t • x) n = t * (A.natNeEval2 q).b x n := fun t x n => by
    rw [← (A.natNeEval2 q).natAbsEqMul t 0, L2F.natAbsEqX]
  have evalBd : ∀ (x x' : A.M.F) (e : ℝ), dist x x' ≤ e →
      |(A.natNeEval2 q).b x ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) - (A.natNeEval2 q).b x' ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y))| ≤ e * (m * r) := fun x x' e he => by
    have := ((A.natNeEval2 q).intgIdL x x').2.2.2.2 _ L2Pt.o ((A.natNeEval2 q).intgIdL ((m : ℝ≥0) • y) x).2.1 (A.natNeEval2 q).intEqZero
    rw [(A.natNeEval2 q).valEqZero16, (A.natNeEval2 q).valEqZero16, sub_zero, sub_zero, (A.natNeEval2 q).dist5, L2F.eqNeSimpEq, val3, hr] at this
    exact this.trans (mul_le_mul_of_nonneg_right ((L2F.distBd2 hm _ _).trans he) (by positivity))
  have label : ∀ i, c i * (m * (r ^ 2 - δ * r)) - a * (m * r) ≤ (A.natNeEval2 q).b (u i) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) := fun i => by
    have norm : radius (g i • y).negShift = r := by
      rw [← hr, ← (A.natNeEval2 q).dist5, ← (A.natNeEval2 q).dist5, show (A.natNeEval2 q).isUnitIffEval (g i • y) = g i • (A.natNeEval2 q).isUnitIffEval y from
        (A.placeEq q (g i) y y L2Pt.o).1, ← dist_smul (g i) ((A.natNeEval2 q).isUnitIffEval y), (A.intE3 q (g i) L2Pt.o).2]
    have own := ((A.natNeEval2 q).matEqDist (g i • y) ((m : ℝ≥0) • g i • y)).1
    have exMatFull := (abs_le.1 (E.ValMvP.subLeDist_10 (A.natNeEval2 q) (g i • y) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y))
      ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • g i • y)))).1
    rw [L2F.eqNeSimpEq, matE2, matEqPow, norm, NNReal.coe_natCast] at own
    rw [norm] at exMatFull
    have low : m * (r ^ 2 - δ * r) ≤ (A.natNeEval2 q).b (g i • y) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) := by
      linarith [mul_le_mul_of_nonneg_left (opTgt i) tendstoGtAtTop]
    have := (abs_le.1 (evalBd _ _ _ (hu i))).1
    rw [smul] at this
    linarith [mul_le_mul_of_nonneg_left low (c i).coe_nonneg]
  have oneInf := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => label i
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← NNReal.coe_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at oneInf
  have fibre := (abs_le.1 (evalBd _ _ _ close)).2
  rw [smul] at fibre
  have diff : (A.natNeEval2 q).b h ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) - ∑ i, (A.natNeEval2 q).b (u i) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤
      m * ((∑ i, c i : ℝ≥0) * (b - r ^ 2 + 2 * δ * r) + Fintype.card ι * a * r) := by
    linarith [mul_le_mul_of_nonneg_left algebraMapPrimrecSucc (∑ i, c i).coe_nonneg]
  simp only [SmMask.logAux_2, Finset.sum_sub_distrib, ← Finset.mul_sum] at law
  linarith [mul_le_mul_of_nonneg_left diff (Real.log_natCast_nonneg q)]
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M59518
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submodAux_21)
open APF APF.Ultralimits
/-- 化简后得到 saMvP Z Z 0。 -/ private theorem arithmeticAllDegreesForm_14 {σ : Type} [Fintype σ] (Z : σ → sm16) : saMvP Z Z 0 := by
  simp [saMvP, ResGeo.eventProb]
/-- 证明 ResGeo.Loc (eNNRealId φ Z β)。 -/ private theorem locAux_34 {σ τ : Type} [Fintype σ] (φ : (σ → ℤ) → τ → ℤ) (Z : σ → sm16)
    (hZImpl : ∀ α, ResGeo.Loc (Z α)) (β : τ) : ResGeo.Loc (eNNRealId φ Z β) := (ResGeo.Loc.prodSubms hZImpl).comp fun v => φ v β
/-- 利用单调性证明条件 HeightTransferCond_6。 -/ theorem varArithHComp : HeightTransferCond_6 := by
  intro X _ _ _ σ _ Z pt hZImpl
  obtain ⟨-, -, -, -, hzAux_2, -, -, -, -, hHComp_2, hComp, -, -, -, -, -, -, -, -, -, -, -, -, liftCond_216, dvdTrans_2,
    -, -, -, -, -⟩ := E.UFRep.varArith.var
  refine ⟨⟨1, ?_, by simp⟩, ?_, ?_, ?_⟩
  · exact arithmeticAllDegreesForm_14 Z
  · rintro φ p δ p' δ' ⟨g, hg, hd⟩ hp hδ
    exact ⟨g, le_trans hg hp, hd.trans hδ⟩
  · rintro φ φ' p δ p' δ' ⟨g, hg, hd⟩ ⟨g', hg', hd'⟩
    refine ⟨g * g', ?_, ?_⟩
    · have h1 : saMvP (submodAux_21 g (submodAux_21 g' Z)) (submodAux_21 g (eNNRealId φ' Z)) p' := hHComp_2 _ _ _ g (fun α => (hZImpl α).locA g') (locAux_34 φ' Z hZImpl) hg'
      have h2 : saMvP (eNNRealId φ' (submodAux_21 g Z)) (eNNRealId φ' (eNNRealId φ Z)) p := hzAux_2 (submodAux_21 g Z) (eNNRealId φ Z) p hg fun β v => φ' v β
      rw [hComp, add_comm]
      exact dvdTrans_2 _ _ _ _ _ h1 h2
    · calc dist ((g * g') • pt) pt ≤ dist (g • g' • pt) (g • pt) + dist (g • pt) pt := by
            rw [mul_smul]; exact dist_triangle _ _ _
        _ = dist (g' • pt) pt + dist (g • pt) pt := by rw [dist_smul]
        _ ≤ δ + δ' := by linarith
  · rintro φ p δ pt' ⟨g, hg, hd⟩
    refine ⟨g, hg, ?_⟩
    calc dist (g • pt') pt' ≤ dist (g • pt') (g • pt) + (dist (g • pt) pt + dist pt pt') := (dist_triangle _ _ _).trans (by gcongr; exact dist_triangle _ _ _)
      _ = dist pt' pt + (dist (g • pt) pt + dist pt pt') := by rw [dist_smul]
      _ ≤ δ + 2 * dist pt pt' := by rw [dist_comm pt' pt]; linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M29452
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits
open Arithmetic.E (sm16 saMvP submodAux_21)
open Arithmetic.E.UFRep (eNNRealId)
namespace SubmodLocCond
/-- 化简后得到积的等式。 -/ private theorem submodGtMul {σ τ C : Type} (f : τ → σ)
    (Z : σ × C → sm16) (p : ℝ) : saMvP (submodAux_21 1 (Z ∘ Prod.map f id)) (eNNRealId (fun v => v ∘ Prod.map f id) Z) ((0 : ℕ) * p) := by
  have h : ∀ ω, ¬∃ x, submodAux_21 1 (Z ∘ Prod.map f id) x ω ≠ eNNRealId (fun v => v ∘ Prod.map f id) Z x ω := by
    rintro ω ⟨x, hx⟩
    refine hx ?_
    simp only [submodAux_21, eNNRealId, ResGeo.setoidIff2.mpr (one_mem _)]
    rfl
  simp only [saMvP, Nat.cast_zero, zero_mul]
  exact (ResGeo.ExpDep.valEqZero26 h).le
end SubmodLocCond
/-- 改写后证明条件 DepCondCond_27。 -/ theorem hzeroHrows : DepCondCond_27 := by
  intro finishAux finishAux_4 liouvilleAux_2 liouvilleAux_6 A n K hK σ _ _ _ τ _ _ _ f Z a b y e i c hZImpl hf hint hab
    hzeroA hrep
  have hrows := (liouvilleAux_6 K).1 σ
  have hsub : K.ssrMvP Z (K.mvPIffEval σ ∘ f) b y e i c := by
    have h := (liouvilleAux_2 K hK (Z ∘ Prod.map f id) (K.mvPIffEval τ)).carry Z (fun v => v ∘ Prod.map f id)
      (K.mvPIffEval σ ∘ f) 1 b y e i 0 c (fun _ => hZImpl _) (SubmodLocCond.submodGtMul f Z _)
      (hrows.comp f hf hint) hrep
    rwa [one_smul] at h
  refine ⟨hsub.1, (finishAux K.S).mono hsub.2 le_rfl fun P hP hunitAux_4 => ⟨hrows.frame P, fun E hE => ?_⟩⟩
  rw [((finishAux_4 K.S P (K.mvPIffEval σ) E hP (hrows.frame P) hE.1).sub f a b hf hab hzeroA).2]
  exact hunitAux_4.2 E hE
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M27666
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 求出 (APF.RMA.box u.negShift v.negShift) 的等价表达式。 -/ private theorem negAddRevEq_4 {L : Type*} [CRL L] (u v : L2F L) :
    (APF.RMA.box u.negShift v.negShift) = (APF.RMA.box u v).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 以 radius y.negShift + k 为上界。 -/ private theorem addBound_382 {A : SmMask} (y : A.M.F) (T : A.M.Sub Unit) (k : ℕ) :
    radius (APF.RMA.box y ((k : ℝ≥0) • L2F.ofLatEl T)).negShift ≤ radius y.negShift + k := by
  have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
  have h₁ : radius (L2F.ofLatEl T) ≤ 1 := by
    have h₂ := (L2F.leTopNonnegLe T).trans_eq hm
    rw [← L2F.pow5] at h₂
    nlinarith [valNN (L2F.ofLatEl T)]
  have h₃ := (L2F.rBd2 hm (L2F.ofLatEl T)).trans h₁
  rw [← negAddRevEq_4, L2F.eqNeSimpEq]
  have h₄ : radius (APF.RMA.box y.negShift ((k : ℝ≥0) • (L2F.ofLatEl T).negShift)) ≤ radius y.negShift + radius ((k : ℝ≥0) • (L2F.ofLatEl T).negShift) := by
    simpa [RMA.radius] using RMA.distBd y.negShift ((k : ℝ≥0) • (L2F.ofLatEl T).negShift) 0 0
  rw [val3, NNReal.coe_natCast] at h₄
  have h₅ := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) k)
  linarith
/-- 以 k * K.erA 3 为上界。 -/ private theorem lamLeMul {A : SmMask} {n : ℕ} {K : RealDep A n} (hK : K.LamLowDepData) (k casesZero ny : ℝ)
    (hk₁ : K.erA 4 ≤ k) (hk₂ : k ≤ 2 * K.erA 4) (hnx : casesZero ≤ K.Q * K.lam) (hny : ny ≤ casesZero + k) :
    K.erA 10 * ny + (K.Q : ℝ) ^ 11 * K.lam * (K.erA 60 + k / (K.Q : ℝ) ^ 15 + K.S.algIndepEqZero) + K.erA 40 +
      2 * K.erA 9 * K.lam + k ^ 2 / 2 + K.erA 10 * (2 * casesZero + k) + 1 / (K.Q : ℝ) ^ 60 ≤ k * K.erA 3 := by
  have hlam := hK.lamStrictBd
  have hk0Aux : 0 ≤ k := (hK.valPos4 4).le.trans hk₁
  have e1 : (K.Q : ℝ) ^ 11 * K.erA 60 = K.erA 49 := hK.powEq_4 rfl
  have e2 : (K.Q : ℝ) ^ 11 * K.erA 19 = K.erA 8 := hK.powEq_4 rfl
  have e3A : k / (K.Q : ℝ) ^ 15 ≤ 2 * K.erA 19 := by
    rw [div_le_iff₀ (hK.powBd2 15)]
    have : (K.Q : ℝ) ^ 15 * K.erA 19 = K.erA 4 := hK.powEq_4 rfl
    linarith
  have e4 : K.lam * K.S.algIndepEqZero ≤ K.erA 60 :=
    calc K.lam * K.S.algIndepEqZero ≤ K.lam * (1 / (K.Q : ℝ) ^ 60) := mul_le_mul_of_nonneg_left hK.tr.1 hlam.le
      _ = K.erA 60 := by rw [RealDep.LamLowDepData.lamEq_4]; ring
  have f1 := mul_le_mul_of_nonneg_left e3A (by positivity : (0 : ℝ) ≤ (K.Q : ℝ) ^ 11 * K.lam)
  have f2 := mul_le_mul_of_nonneg_left e4 (hK.powBd2 11).le
  have f3A : (K.Q : ℝ) ^ 11 * K.lam * (2 * K.erA 19) = 2 * K.lam * K.erA 8 := by rw [← e2]; ring
  have f4 : (K.Q : ℝ) ^ 11 * K.lam * (K.erA 60 + k / (K.Q : ℝ) ^ 15 + K.S.algIndepEqZero) = K.lam * ((K.Q : ℝ) ^ 11 * K.erA 60) + (K.Q : ℝ) ^ 11 * K.lam * (k / (K.Q : ℝ) ^ 15) +
        (K.Q : ℝ) ^ 11 * (K.lam * K.S.algIndepEqZero) := by ring
  have subNeZero := (hK.valPos4 10).le
  have a1 := mul_le_mul_of_nonneg_left hny subNeZero
  have a2 := mul_le_mul_of_nonneg_left hnx subNeZero
  have hMulEqZeroE : (K.Q : ℝ) * K.erA 10 = K.erA 9 := hK.addEq_58 9
  have a3 : K.erA 10 * (K.Q * K.lam) = K.erA 9 * K.lam := by rw [← hMulEqZeroE]; ring
  have a4A := mul_le_mul_of_nonneg_left hk₂ hk0Aux
  have b1A : 1 / (K.Q : ℝ) ^ 60 ≤ K.erA 60 := by
    rw [RealDep.LamLowDepData.lamEq_4]; gcongr; exact hK.lamBound_3
  have c1 := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 3 < 4 by norm_num)) hk0Aux
  have c2 := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 3 < 10 by norm_num)) hk0Aux
  have c3A := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 8 < 9 by norm_num)) hlam.le
  have ofNatH := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 7 < 8 by norm_num)) hlam.le
  have ofNat2 := mul_le_mul_of_nonneg_left (hK.mulBoundAux_6 (show 7 < 49 by norm_num)) hlam.le
  have dvdRflAlg := hK.mulBoundAux_6 (show 7 < 40 by norm_num)
  have dvdRflMk := hK.mulBoundAux_6 (show 7 < 49 by norm_num)
  have htRkBd := hK.mulBoundAux_6 (show 7 < 60 by norm_num)
  have mkHu : K.erA 7 ≤ K.lam * K.erA 7 := le_mul_of_one_le_left (hK.valPos4 7).le hK.lamBound_3
  have p1 : K.erA 4 * K.erA 3 = K.erA 7 * K.lam := RealDep.LamLowDepData.mulEqLam 4 3
  have p2 := mul_le_mul_of_nonneg_right hk₁ (hK.valPos4 3).le
  have valuePosOneNeZero : 0 ≤ K.lam * K.erA 7 := mul_nonneg hlam.le (hK.valPos4 7).le
  rw [f4, e1]
  linarith
set_option maxRecDepth 5000 in
/-- 逐步推得条件 DepCondCond_23。 -/ theorem depMatrix_3 : DepCondCond_23 := by
  intro hCardEqCardLeUniv hMk aevalCoeff_5 hBallMembership_2 hPolyEq_2 A n ι _ _ K dep τ a hK hS V ω p x hω hp rulesAux_11 hx htLeRk
  have hM := hMk K hK
  have hR := aevalCoeff_5 K hK a.F (K.mvPIffEval (mat2 dep))
  have hSLImpl := hCardEqCardLeUniv K.S a.F
  obtain ⟨-, hrp, -, hnx, hDx⟩ := V.rep 0 (fun β => ω (G.InrD.submatId β)) fun β => ⟨by simp, hω _⟩
  have hfin := V.fin 0 (fun β => ω (G.InrD.submatId β))
  -- 用 y 代表上式，随后只需处理这个新变量。
  generalize V.x 0 (fun β => ω (G.InrD.submatId β)) = y at hrp hnx hDx hfin ⊢
  obtain ⟨hPtSmBd, hNatDegreeEq_2, hLam_21⟩ := hBallMembership_2 a hK hS V x hx htLeRk
  generalize x.eval V.val = T at hPtSmBd hNatDegreeEq_2 hLam_21 ⊢
  obtain ⟨hk₁, hk₂, hk₀, sqrt22⟩ := hK.mulBoundAux_13
  generalize ⌈K.erA 4⌉₊ = k at hk₁ hk₂ hk₀ sqrt22
  have hAevalNeZero_4 : 1 ≤ K.Q ^ 10 := hK.oneLePow 10
  have hSubmodCondEq : K.SubmodCond_8 1 y := hrp.1
  have hlowAux : K.S.SmH y := hM.submodCond_6 _ (hM.mid 1 y hSubmodCondEq hAevalNeZero_4)
  have hind := hM.ind k T y hPtSmBd hNatDegreeEq_2 sqrt22 hSubmodCondEq
  have hLevelEqLow : K.S.SmH ((k : ℝ≥0) • L2F.ofLatEl T) := hM.submodCond_6 _ hind.1
  have hrpImpl : K.ssrMvP a.F (K.mvPIffEval (mat2 dep)) (G.wt dep 0 fun β => ω (G.InrD.submatId β)) y (K.erA 50) 10
      (K.Q ^ 10) := hR.mono _ y _ _ _ _ _ _ hrp (hK.powLeLeOneInvPosLe (by norm_num : 50 ≤ 60)) (by norm_num) hAevalNeZero_4
  obtain ⟨hdist, hb⟩ := rulesAux_11 y hrpImpl
  have hπ : 0 ≤ K.π := hK.arithmeticOrder.1.le
  have hμ := hK.valueNonneg_10
  have hLevelEq_2 := hSLImpl.mono y _ _ _ (K.erA 60) (10 * K.π) K.μ (hR.levelAux _ y _ _ _ hrp) le_rfl
    (by push_cast; linarith) (by simp)
  have hLevelEq_3 := hSLImpl.mono _ _ _ _ ((k : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π) ((K.Q : ℝ) ^ 9 * K.μ)
    (hLam_21 k) le_rfl (by linarith) le_rfl
  have hm : K.μ + (K.Q : ℝ) ^ 9 * K.μ + K.S.lamBinEntropy_2 ≤ (K.Q : ℝ) ^ 10 * K.μ := by
    have h₁ := mul_le_mul_of_nonneg_right (hK.powLeF (show 9 < 10 by norm_num)) hμ
    have h₂ := mul_le_mul_of_nonneg_right (hK.oneLeLam 9) hμ
    have h₃ := mul_le_mul_of_nonneg_right (hK.oneLeLam 20) hK.lamBinEntropy_2.1
    linarith [hK.lamBinEntropy_2.2.1]
  have hsh := hSLImpl.mono _ _ _ _ _ (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ)
    (hSLImpl.box y _ _ _ _ _ _ hLevelEq_2 hLevelEq_3 hlowAux hLevelEqLow) le_rfl le_rfl hm
  have he0 : 0 ≤ K.erA 60 + (k : ℝ) / (K.Q : ℝ) ^ 15 + K.S.algIndepEqZero := (add_nonneg) (add_nonneg (hK.valPos4 60).le (by positivity)) (Real.sqrt_nonneg _)
  have htop := a.top _ _ hind.2 he0 hsh
  have hValueEqZero_15 : k ≤ K.S.ratFuncSubmodule := sqrt22.trans ((Nat.le_mul_of_pos_left _ (hK.oneLePow 200)).trans hK.low.1)
  have hubAux := hPolyEq_2 K.S.c₀ K.J (K.erA 10) _ _ a.q a.Λ p y T K.S.ratFuncSubmodule k K.S.bGt.twist K.S.one_le hValueEqZero_15 hfin
    hlowAux.2.1 hPtSmBd a.intE hp hK.valuePos_3.le (hK.valPos4 10).le hdist (hb y) htop hDx
  have hC : K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) * Real.log (2 * K.S.ratFuncSubmodule) ≤ K.J * (1 / (K.Q : ℝ) ^ 60) := by
    have hR1 : (1 : ℝ) ≤ K.S.ratFuncSubmodule := by exact_mod_cast K.S.one_le
    have diffExp : Real.log (2 * K.S.ratFuncSubmodule) ≤ 2 * K.S.ratFuncSubmodule := (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    calc K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) * Real.log (2 * K.S.ratFuncSubmodule) ≤ K.S.c₀ * K.S.ratFuncSubmodule * (2 * K.S.ratFuncSubmodule) :=
          mul_le_mul_of_nonneg_left diffExp (mul_nonneg K.S.bGt.nonneg (by linarith))
      _ = 2 * K.S.c₀ * (K.S.ratFuncSubmodule : ℝ) ^ 2 := by ring
      _ ≤ K.J / (K.Q : ℝ) ^ 60 := hK.lamBinEnt
      _ = _ := by ring
  have hs := mul_le_mul_of_nonneg_left (lamLeMul hK k _ _ hk₁ hk₂ hnx
    (addBound_382 y T k)) hK.valuePos_3.le
  have hkAux : (0 : ℝ) < k := Nat.cast_pos.2 hk₀
  refine le_of_mul_le_mul_left ?_ hkAux
  linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M04409
open scoped NNReal
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submodAux_21)
open APF RMA
/-- 求出 (APF.RMA.box u.negShift v.negShift) 的等价表达式。 -/
private theorem negAddRevEq_2 {L : Type*} [CRL L] (u v : L2F L) : (APF.RMA.box u.negShift v.negShift) = (APF.RMA.box u v).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 给出 -a ^ 2 + δ * a + v * a + δ * v 的上界。 -/ private theorem powBoundAux_301 {a v e s k δ : ℝ} (a0 : 0 ≤ a) (v0 : 0 ≤ v) (e0 : 0 ≤ e) (e1 : e ≤ 1) (mvPA : 0 ≤ k)
    (δ0 : 0 ≤ δ) (hv2Aux : v ^ 2 = a ^ 2 + k ^ 2 * e ^ 2 + 2 * (k * s)) (hcs : s ≤ e * a) : -a ^ 2 + δ * a + v * a + δ * v ≤ k * s + k ^ 2 / 2 + δ * (2 * a + k) := by
  have mul8 : k * s ≤ k * (e * a) := mul_le_mul_of_nonneg_left hcs mvPA
  have h1 : v ^ 2 ≤ (a + k * e) ^ 2 := by nlinarith
  have finsuppStrictBd : 0 ≤ a + k * e := add_nonneg a0 (mul_nonneg mvPA e0)
  have h2 : v ≤ a + k * e := by nlinarith
  have castHomEq : k * e ≤ k := mul_le_of_le_one_right mvPA e1
  have he2Impl : k ^ 2 * e ^ 2 ≤ k ^ 2 := mul_le_of_le_one_right (sq_nonneg k) (pow_le_one₀ e0 e1)
  have hOneLeMul_7 : δ * v ≤ δ * (a + k) := mul_le_mul_of_nonneg_left (by linarith) δ0
  nlinarith [sq_nonneg (v - a)]
/-- 逐步推得条件 DepCondHeightTransferCond。 -/ theorem hdistLog : DepCondHeightTransferCond := by
  intro A C J δ X Y q Λ p x T R k hB hR hk hx hxR hT hΛ hp hJA hδ hdist hb hX hY
  show (k : ℝ) * A.poly2 q p T ≤ X + Y + C * R * Real.log (2 * R) + J * (k * cPair (L2F.ofLatEl T).negShift x.negShift + (k : ℝ) ^ 2 / 2 + δ * (2 * radius x.negShift + k))
  have hX' : -A.logAux_2 q Λ (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T)) ≤ X := hX
  have hY' : A.logAux_2 q Λ x ≤ Y := hY
  have hLogEqHdist : Real.log q * dist p Λ ≤ J * (radius x.negShift + δ) := hdist
  have hb' : Real.log q * (A.natNeEval2 q).b x Λ + J * radius x.negShift ^ 2 - δ * J * radius x.negShift ≤ Real.log q * (A.natNeEval2 q).b x p := by
    rw [← matEqPow]; exact hb
  have hI : A.IsFinGenerated ((k : ℝ≥0) • L2F.ofLatEl T) := (SmMask.IsFinGenerated.adjTop hT).smul _
  have hIR : BinFm.IntStep ((k : ℝ≥0) • L2F.ofLatEl T) R := ((Ultralimits.InfLeSupIsLat.ceilNonposOne T).smul k).mono (by simpa using hk)
  have hind : A.logAux_2 q p ((k : ℝ≥0) • L2F.ofLatEl T) = -((k : ℝ) * A.poly2 q p T) := by
    rw [hB.ind q p T (k : ℝ≥0) hp, NNReal.coe_natCast]
  have prodMulDistribHprod : A.logAux_2 q p (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T)) ≤
      A.logAux_2 q p x + A.logAux_2 q p ((k : ℝ≥0) • L2F.ofLatEl T) + C * R * Real.log (2 * R) := hB.box q p x ((k : ℝ≥0) • L2F.ofLatEl T) R hp hR hx hI hxR hIR
  have hlip : |A.logAux_2 q p (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T)) - A.logAux_2 q Λ (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T))| ≤
      Real.log q * (radius (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T)).negShift * dist p Λ) := (hB.evalBd q p Λ hp hΛ).2.1 _
  have hAbsLeEq := (abs_le.1 hlip).1
  have hxp : A.logAux_2 q p x = A.logAux_2 q Λ x + Real.log q * ((A.natNeEval2 q).b x Λ - (A.natNeEval2 q).b x p) := by
    unfold SmMask.logAux_2; ring
  have e1 : radius (L2F.ofLatEl T).negShift ≤ 1 := by
    have hm : APF.totalRank (A.M.Sub Unit) = 1 := A.eNNRealLeMetric
    have exComputableCase := (Ultralimits.InfLeSupIsLat.ceilNonposOne (M := A.M) T).exComputableCase.filterLeB (Nat.cast_nonneg _) hm.le
    exact (L2F.rBd2 hm _).trans (by simpa using exComputableCase)
  have hV : (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T)).negShift = (APF.RMA.box x.negShift ((k : ℝ≥0) • (L2F.ofLatEl T).negShift)) := by
    rw [← negAddRevEq_2, L2F.eqNeSimpEq]
  have hv2Aux : radius (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T)).negShift ^ 2 =
      radius x.negShift ^ 2 + (k : ℝ) ^ 2 * radius (L2F.ofLatEl T).negShift ^ 2 + 2 * ((k : ℝ) * cPair (L2F.ofLatEl T).negShift x.negShift) := by
    rw [hV, powEqMat, val3, matE2, matE x.negShift, NNReal.coe_natCast, mul_pow]
  have hcs : cPair (L2F.ofLatEl T).negShift x.negShift ≤ radius x.negShift * radius (L2F.ofLatEl T).negShift := (le_abs_self _).trans ((matLeMul _ _).trans_eq (mul_comm _ _))
  set a := radius x.negShift
  set v := radius (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T)).negShift
  set e := radius (L2F.ofLatEl T).negShift
  set s := cPair (L2F.ofLatEl T).negShift x.negShift
  have a0 : 0 ≤ a := valNN _
  have v0 : 0 ≤ v := valNN _
  have e0 : 0 ≤ e := valNN _
  have mvPA : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have key := powBoundAux_301 a0 v0 e0 e1 mvPA hδ hv2Aux (by rw [mul_comm]; exact hcs)
  have hMulLeMulOfNonnegLeftEq_17 := mul_le_mul_of_nonneg_left key hJA
  have hRangeNotMem := mul_le_mul_of_nonneg_left hLogEqHdist v0
  have hLamEq_2 : A.logAux_2 q p x ≤ Y - J * a ^ 2 + δ * J * a := by linarith
  have hVleImpl : -A.logAux_2 q p (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T)) ≤ X + v * (J * (a + δ)) := by linarith
  have argumentAux_22 : (k : ℝ) * A.poly2 q p T ≤ A.logAux_2 q p x - A.logAux_2 q p (APF.RMA.box x ((k : ℝ≥0) • L2F.ofLatEl T)) + C * R * Real.log (2 * R) := by linarith
  linarith
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M24508
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
namespace DepStdCond_2
/-- 给出 |(c : ℝ)| 的上界。 -/ theorem expUnfold {F : Type} [Field F] [NumberField F] (c : ℤ) :
    |(c : ℝ)| ≤ Real.exp (varLocalHeight (c : 𝓞 F)) := by
  unfold varLocalHeight
  have h : ((c : 𝓞 F) : F) = ((c : ℤ) : F) := rfl
  rw [h, house_intCast, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  push_cast
  exact le_max_right _ _
/-- 求出 K.val (fun I => if I = ∅ then k else 0) 的等价表达式。 -/ theorem singleEq_48 {A : SmMask} {n : ℕ} (K : RealDep A n) (k : ℤ) :
    K.val (fun I => if I = ∅ then k else 0) = (k : A.psIdl) := by
  unfold RealDep.val
  rw [Finset.sum_eq_single ∅ (fun I _ hI => by simp [hI]) (fun h => absurd (Finset.mem_univ _) h)]
  simp [K.hMonEqOne]
end DepStdCond_2
/-- 分情况证明条件 DepCondLiouvilleCond_2。 -/ theorem oneLtOnePos : DepCondLiouvilleCond_2 := by
  classical
  intro hSubMemIdeal hH A T K a Q' M equivFin2 y e hK hQ equivFinAux_9 _hι hV
  have hN := hK.num
  have hF := hSubMemIdeal A.psIdl T.n
  have hq0Aux : (0 : ℝ) < ((a.q : ℕ) : ℝ) := by exact_mod_cast a.q.2.pos
  have diffExp : 0 < Real.log ((a.q : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast a.q.2.one_lt)
  have hQR : (K.Q : ℝ) ^ 13 ≤ (Q' : ℝ) := by exact_mod_cast hQ
  have hPolyEq_5 : (0 : ℝ) < (Q' : ℝ) := (hN.powBd2 13).trans_le hQR
  have hPowEq_390 : K.J / (Q' : ℝ) ≤ K.J / (K.Q : ℝ) ^ 13 := div_le_div_of_nonneg_left hN.valuePos_3.le (hN.powBd2 13) hQR
  have hDivNonnegEq_5 : 0 ≤ K.J / (Q' : ℝ) := div_nonneg hN.valuePos_3.le hPolyEq_5.le
  have h12 : 100 * (K.J / (K.Q : ℝ) ^ 13) ≤ K.J / (K.Q : ℝ) ^ 12 := hN.powBoundAux_20 hN.valuePos_3.le (by norm_num)
  have h13 : 0 ≤ K.J / (K.Q : ℝ) ^ 13 := (div_pos hN.valuePos_3 (hN.powBd2 13)).le
  have hx0 : 0 ≤ K.x := hN.logDetEqMax.2.2.2.2.2
  have hoff : ∀ I, K.exMvPEval I ≤ K.x := fun I => by unfold RealDep.exMvPEval; split_ifs <;> linarith
  have hUnivEqBy_3 : K.exMvPEval ∅ = 0 := by simp [RealDep.exMvPEval]
  have hLogEq_43 : ∀ l, 3 * K.x ≤ a.PrimrecConstCond l * Real.log ((a.q : ℕ) : ℝ) := fun l =>
    hN.flat.1.trans ((hV.flat.2.1 l).trans (a.valuationBound l).1)
  have hAddLeFoldl : ∀ l I, K.logBd (a.PrimrecConstCond l * Real.log ((a.q : ℕ) : ℝ)) I = K.J / (K.Q : ℝ) ^ 12 - K.exMvPEval I := fun l I => by
    unfold RealDep.logBd; simp only [hLogEq_43 l, ↓reduceIte]
  have he : ∀ v l, e v l ≤ a.PrimrecConstCond l := by
    intro v l
    have h1 := (hV.adm v l).1
    have h2 := (a.valuationBound l).1
    have hk : 0 ≤ 1 / (T.k : ℝ) * K.J := mul_nonneg (by positivity) hN.valuePos_3.le
    have h3 : (e v l : ℝ) * Real.log ((a.q : ℕ) : ℝ) ≤ (a.PrimrecConstCond l : ℝ) * Real.log ((a.q : ℕ) : ℝ) := by
      nlinarith
    exact_mod_cast le_of_mul_le_mul_right h3 diffExp
  have hLogBound_51 : ∀ v l, varLocalHeight (y v l) ≤ e v l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' := by
    intro v l
    have h := (le_div_iff₀' hPolyEq_5).2 (hV.adm v l).2
    linarith
  have hlq : ∀ k : ℕ, varLocalHeight (((a.q : ℕ) : A.psIdl) ^ k) ≤ k * Real.log ((a.q : ℕ) : ℝ) := by
    intro k
    have h := (hH (F := A.F) 0 0).2.2.2.2.2.2.1 (((a.q : ℕ) : ℤ) ^ k) (k * Real.log ((a.q : ℕ) : ℝ))
      (mul_nonneg (Nat.cast_nonneg _) diffExp.le) (by
        rw [Real.exp_nat_mul, Real.exp_log hq0Aux]; push_cast
        exact (abs_of_nonneg (by positivity)).le)
    push_cast at h
    exact h
  have hw : ∀ v l, ∃ c : K.C → ℤ, K.val c = 1 * ((a.q : ℕ) : A.psIdl) ^ (a.PrimrecConstCond l - e v l) * y v l ∧
      (y v l = 0 → c = 0) ∧ ∀ I, |(c I : ℝ)| ≤ ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l * Real.exp (K.logBd (a.PrimrecConstCond l * Real.log ((a.q : ℕ) : ℝ)) I) := by
    intro v l
    have hfl : RedBaseCond T.n (((a.q : ℕ) : A.psIdl) ^ (a.PrimrecConstCond l - e v l) * y v l) := by
      have h1 : RedBaseCond T.n (((((a.q : ℕ) : ℤ) ^ (a.PrimrecConstCond l - e v l) : ℤ) : A.psIdl)) := hF.1 _
      push_cast at h1
      exact ((hF.2.1 _ _ h1 (hV.flat.2.2.1 v l)).2.2)
    have hz : varLocalHeight (((a.q : ℕ) : A.psIdl) ^ (a.PrimrecConstCond l - e v l) * y v l) ≤ a.PrimrecConstCond l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' := by
      have h1 := (hH (F := A.F) (((a.q : ℕ) : A.psIdl) ^ (a.PrimrecConstCond l - e v l)) (y v l)).2.2.1
      have h2 := hlq (a.PrimrecConstCond l - e v l)
      have h3 := hLogBound_51 v l
      have h4 : ((a.PrimrecConstCond l - e v l : ℕ) : ℝ) = a.PrimrecConstCond l - e v l := Nat.cast_sub (he v l)
      rw [h4] at h2
      have h5 : ((a.PrimrecConstCond l : ℝ) - e v l) * Real.log ((a.q : ℕ) : ℝ) + e v l * Real.log ((a.q : ℕ) : ℝ) = a.PrimrecConstCond l * Real.log ((a.q : ℕ) : ℝ) := by ring
      linarith
    obtain ⟨c, hc, hc0, hcb⟩ := hK.hCEq _ _ hfl hz (by linarith [hLogEq_43 l])
    refine ⟨c, by rw [one_mul, ← hc], fun hy => hc0 (by rw [hy, mul_zero]), fun I => ?_⟩
    rw [hAddLeFoldl l I]
    calc |(c I : ℝ)|
        ≤ Real.exp (a.PrimrecConstCond l * Real.log ((a.q : ℕ) : ℝ) + K.J / Q' + K.J / (K.Q : ℝ) ^ 13 - K.x) := hcb I
      _ ≤ Real.exp (a.PrimrecConstCond l * Real.log ((a.q : ℕ) : ℝ) + (K.J / (K.Q : ℝ) ^ 12 - K.exMvPEval I)) := Real.exp_le_exp.2 (by linarith [hoff I])
      _ = ((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l * Real.exp (K.J / (K.Q : ℝ) ^ 12 - K.exMvPEval I) := by
          rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log hq0Aux]
  choose subalgebraMatrixOfReal hMulLeJ using hw
  choose c0 hc0 using hV.flat.2.2.2
  have hExpEqBy_31 : ∀ v (h : v ∈ T.small) l, |(c0 v h l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) := by
    intro v h l
    have h1 := DepStdCond_2.expUnfold (F := A.F) (c0 v h l)
    have h2 := hLogBound_51 v l
    have he0 : e v l = 0 := by simp [hV.small v h]
    rw [he0, hc0 v h l, Nat.cast_zero, zero_mul, zero_add] at h2
    exact h1.trans (Real.exp_le_exp.2 (h2.trans (hPowEq_390.trans (by linarith))))
  let c : T.V → T.ι → K.C → ℤ := fun v l =>
    if h : v ∈ T.small then fun I => if I = ∅ then c0 v h l * ((a.q : ℕ) : ℤ) ^ a.PrimrecConstCond l else 0
    else subalgebraMatrixOfReal v l
  refine ⟨1, c, ⟨one_ne_zero, ?_⟩, he, fun v l I => ?_, fun v l hy => ?_, fun v hvAux => ?_, fun v _ l => ?_⟩
  ·
    have h := (hH (F := A.F) 0 0).2.2.2.2.2.2.1 1 0 le_rfl (by simp)
    push_cast at h
    exact h.trans hN.valuePos_3.le
  ·
    show |(((c v l I : ℤ)) : ℝ)| ≤ ((1 : ℕ) : ℝ) * (((a.q : ℕ) : ℝ) ^ a.PrimrecConstCond l * Real.exp (K.logBd (a.PrimrecConstCond l * Real.log ((a.q : ℕ) : ℝ)) I))
    rw [Nat.cast_one, one_mul]
    by_cases hvAux : v ∈ T.small
    · simp only [c, hvAux, ↓reduceDIte]
      rw [hAddLeFoldl l I]
      split_ifs with hI
      · subst hI
        push_cast
        rw [abs_mul, abs_of_nonneg (pow_nonneg hq0Aux.le _), mul_comm, hUnivEqBy_3, sub_zero]
        exact mul_le_mul_of_nonneg_left (hExpEqBy_31 v hvAux l) (pow_nonneg hq0Aux.le _)
      · simp only [Int.cast_zero, abs_zero]
        positivity
    · simp only [c, hvAux, ↓reduceDIte]
      exact (hMulLeJ v l).2.2 I
  ·
    by_cases hvAux : v ∈ T.small
    · have h0 : c0 v hvAux l = 0 := by
        have h := hc0 v hvAux l
        rw [hy] at h
        exact_mod_cast h.symm
      funext I
      simp [c, hvAux, h0]
    · simp only [c, hvAux, ↓reduceDIte]
      exact (hMulLeJ v l).2.1 hy
  ·
    refine ⟨fun l I => if I = ∅ then c0 v hvAux l else 0, fun l I => ?_, ?_⟩
    · dsimp only
      rw [hAddLeFoldl l ∅, hUnivEqBy_3, sub_zero]
      split_ifs with hI
      · exact hExpEqBy_31 v hvAux l
      · simp
    · funext l I
      simp only [c, hvAux, ↓reduceDIte]
      split_ifs <;> simp
  ·
    by_cases hvAux : v ∈ T.small
    · simp only [c, hvAux, ↓reduceDIte]
      have he0 : e v l = 0 := by simp [hV.small v hvAux]
      rw [DepStdCond_2.singleEq_48, hc0 v hvAux l, he0, Nat.sub_zero]
      push_cast
      ring
    · simp only [c, hvAux, ↓reduceDIte]
      exact (hMulLeJ v l).1
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M05189
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submodAux_21)
open Arithmetic.E.UFRep (eNNRealId)
open Arithmetic.G (InrD mat2)
namespace DepPrimesCond_4
variable {A : SmMask} {q : Nat.Primes}
/-- 以 m * dist y y' 为上界。 -/ theorem distBound_95 (m : ℕ) (y y' : A.M.F) :
    dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y')) ≤ m * dist y y' := by
  refine ((A.natNeEval2 q).intgIdL _ _).1.trans ?_
  rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, RMA.distE, NNReal.coe_natCast]
  exact mul_le_mul_of_nonneg_left (L2F.distBd2 (A.natNeEval2 q).totalRank_eq_one y y') (Nat.cast_nonneg m)
/-- 以 m * dist (g • y) y 为上界。 -/ theorem distBound_99 (g : sgEquiv) (m : ℕ) (y : A.M.F) :
    dist (g • (A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y)) ≤ m * dist (g • y) y := by
  have h : g • (A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • y) = (A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • (g • y)) :=
    (A.placeEq q g ((m : ℝ≥0) • y) y ((A.natNeEval2 q).isUnitIffEval y)).1.symm.trans
      (congrArg (A.natNeEval2 q).isUnitIffEval (A.toGsGeo.sgAbsEq g (m : ℝ≥0) y))
  rw [h]
  exact distBound_95 m (g • y) y
end DepPrimesCond_4
open DepPrimesCond_4 in
set_option maxRecDepth 8192 in
/-- 逐步推得条件 DepCondCond_9。 -/ theorem depLoc : DepCondCond_9 := by
  intro liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_5 liouvilleAux_3 liouvilleAux_13 liouvilleAux_14 A n ι _ _ K dep τ hK hS R q m hG
  have hDepEq_6 := liouvilleAux K dep τ hK hS
  have fderivAux_19 := liouvilleAux_4 K dep τ hK hS
  have hloc : ∀ α, Loc (R.Z α) := R.hElimGt.1
  have hbig : ∀ α, K.realAux_2 ≤ logLeRk2 K dep τ α := fun α => (hDepEq_6.size α).2
  have hfam : K.S.FamA R.Z ((10 : ℕ) * K.π) := ((liouvilleAux_5 K hK).2 R.Z (logLeRk2 K dep τ) R.hElimGt hDepEq_6.card.1).1 hbig 10 (by norm_num)
  have hc : (1 : ℕ) + 1 ≤ K.Q ^ 59 := by
    have h := hK.powBoundAux_13 (i := 0) (j := 59) (by norm_num)
    rw [pow_zero, mul_one] at h
    linarith
  have hLeRflEq_3 : 1 ≤ K.erA 60 := hK.oneBound_7 le_rfl
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨?_, ?_, ?_⟩
  ·
    have hL := liouvilleAux_14 K dep τ hK hS q R.Z ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • R.yp)) (((q : ℕ) : ℤ) ^ m)
      (K.π / (K.Q : ℝ) ^ 20) (m * K.erA 59) hloc (div_nonneg hK.arithmeticOrder.1.le (hK.powBd2 20).le)
      (mul_nonneg hm (hK.valPos4 59).le) hG.step
    have hB := (liouvilleAux_13 R.Z ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • R.yp)) hloc).2.2.2 _ _ _ (R.mvPEqEval q m) hL
    have h5 := liouvilleAux_3 K hK R.Z (K.mvPIffEval _) (aevalEqCoeff K dep τ) (depAux_5 K dep τ) R.y₀ R.yp (K.erA 60) (K.erA 60)
      100 100 1 1 hfam R.depAux_9 R.toPDet.2 (by norm_num) (by norm_num) hc
    have hdist : dist R.yp R.y₀ ≤ 7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.erA 60 + K.erA 60 + 1) := by
      rw [dist_comm]
      linarith [(abs_le.1 h5.1).2, fderivAux_19.topE]
    have hd : dist ((A.natNeEval2 q).isUnitIffEval ((m : ℝ≥0) • R.yp)) (R.mvPEqEval q m) ≤ m * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.erA 60 + K.erA 60 + 1)) :=
      (distBound_95 m R.yp R.y₀).trans (mul_le_mul_of_nonneg_left hdist hm)
    have e1 : (K.Q : ℝ) ^ 15 * (m * K.erA 59) = m * K.erA 44 := by
      rw [mul_left_comm, hK.powEq_4 (a := 15) (i := 44) (j := 59) (by norm_num)]
    have hQ2Aux : 100 ≤ (K.Q : ℝ) ^ 2 := by
      have h := hK.powLeF (i := 0) (j := 2) (by norm_num)
      rwa [pow_zero, mul_one] at h
    have hunit : K.erA 44 + 2 * (7 / 10 * (K.Q : ℝ) ^ 2 * K.lam + (K.erA 60 + K.erA 60 + 1)) ≤ 2 * (K.Q : ℝ) ^ 2 * K.lam := by
      have hLogEq_13 : K.erA 44 ≤ K.lam := (hK.powLeLeOneInvPosLe (i := 0) (j := 44) (by norm_num)).trans_eq RealDep.LamLowDepData.lamEq_3
      have relIndexAux_2 : K.erA 60 ≤ K.lam := (hK.powLeLeOneInvPosLe (i := 0) (j := 60) (by norm_num)).trans_eq RealDep.LamLowDepData.lamEq_3
      have hQl : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := mul_le_mul_of_nonneg_right hQ2Aux hK.lamStrictBd.le
      linarith [hK.lamBound_3]
    have hp : (K.Q : ℝ) ^ 15 * (K.π / (K.Q : ℝ) ^ 20) ≤ K.π / 4 := by
      rw [hK.powEq_15 K.π (a := 15) (i := 5) (j := 20) (by norm_num)]
      have h := hK.powLeF (i := 0) (j := 5) (by norm_num)
      rw [pow_zero, mul_one] at h
      exact div_le_div_of_nonneg_left hK.arithmeticOrder.1.le (by norm_num) (by linarith)
    refine (liouvilleAux_13 R.Z (R.mvPEqEval q m) hloc).2.1 _ _ _ _ _ hB hp ?_
    rw [e1]
    have hmuImpl := mul_le_mul_of_nonneg_left hunit hm
    nlinarith [hd, hmuImpl]
  ·
    intro g hoff
    have hElimEq_7 : LocMes (R.Z ∘ Prod.map Sum.inl id) (K.filterAux_4 (logLeRk2 K dep τ ∘ Sum.inl)) 0 := Arithmetic.E.arithmeticElimInr.1 R.Z _ 0 R.hElimGt
        ⟨Prod.map Sum.inl id, Sum.inl_injective.prodMap Function.injective_id⟩
    have hFamEq_2 : K.S.FamA (R.Z ∘ Prod.map Sum.inl id) ((10 : ℕ) * K.π) :=
      ((liouvilleAux_5 K hK).2 _ (logLeRk2 K dep τ ∘ Sum.inl) hElimEq_7 hDepEq_6.card.2.1).1 (fun α => hbig _) 10
        (by norm_num)
    have hpullImpl : TopBotCond id (K.mvPIffEval (DepMatrixCarrier K dep)) (K.mvPIffEval (DepMatrixCarrier K dep)) := ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩
    have hoff' : saMvP (submodAux_21 g (R.Z ∘ Prod.map Sum.inl id)) (eNNRealId id (R.Z ∘ Prod.map Sum.inl id))
        ((1 : ℕ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact hoff
    have h2 := (liouvilleAux_2 K hK (R.Z ∘ Prod.map Sum.inl id) (K.mvPIffEval (DepMatrixCarrier K dep))).carry
      (R.Z ∘ Prod.map Sum.inl id) id (K.mvPIffEval (DepMatrixCarrier K dep)) g (rangeInclusionDep K dep τ) R.y₀ (K.erA 60) 99 1 1
      (fun α => hloc _) hoff' hpullImpl R.inlDep
    have h3 := liouvilleAux_3 K hK (R.Z ∘ Prod.map Sum.inl id) (K.mvPIffEval (DepMatrixCarrier K dep)) (rangeInclusionDep K dep τ) (rangeInclusionDep K dep τ)
      (g • R.y₀) R.y₀ (K.erA 60) (K.erA 60) 99 100 1 1 hFamEq_2 h2 R.inlDep (by norm_num) (by norm_num) hc
    have hy : dist (g • R.y₀) R.y₀ ≤ 3 * K.erA 60 := by
      linarith [(abs_le.1 h3.1).2, h3.2.2.2.2]
    exact (distBound_99 g m R.y₀).trans (mul_le_mul_of_nonneg_left hy hm)
  ·
    have h4 := liouvilleAux_3 K hK R.Z (K.mvPIffEval _) (aevalEqCoeff K dep τ) (aevalEqCoeff K dep τ) R.y₀ R.y₀ (K.erA 60) (K.erA 60)
      100 100 1 1 hfam R.depAux_9 R.depAux_9 (by norm_num) (by norm_num) hc
    have hN : 0 ≤ radius R.y₀.negShift := by
      have h := dist_nonneg (x := (A.natNeEval2 q).isUnitIffEval R.y₀) (y := L2Pt.o)
      rwa [GeoPlace.dist5] at h
    have hlu : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hK.logDetEqMax.1]
    unfold LogDistCond DepSmDep.mvPEqEval
    rw [GeoPlace.dist5, L2F.eqNeSimpEq, val3, NNReal.coe_natCast]
    calc Real.log (q : ℕ) * (m * radius R.y₀.negShift) = (m * Real.log (q : ℕ)) * radius R.y₀.negShift := by ring
      _ ≤ K.L * radius R.y₀.negShift := mul_le_mul_of_nonneg_right hlu hN
      _ ≤ K.L * (valLtOne K.S (aevalEqCoeff K dep τ) 0 + K.erA 60) := mul_le_mul_of_nonneg_left (by linarith [(abs_le.1 h4.2.2.1).2]) hK.valuePos_8.le
      _ = K.L * valLtOne K.S (aevalEqCoeff K dep τ) 0 + K.erA 73 * K.J := by rw [mul_add, RealDep.LamLowDepData.mulEqAdd_2]
      _ ≤ (K.Q : ℝ) ^ 8 * K.lam * K.J := by
          have hLamEq_6 : K.erA 73 ≤ K.lam := (hK.powLeLeOneInvPosLe (i := 0) (j := 73) (by norm_num)).trans_eq RealDep.LamLowDepData.lamEq_3
          have h8Aux := hK.powLeF (i := 0) (j := 8) (by norm_num)
          rw [pow_zero, mul_one] at h8Aux
          have hLamEqDivEqMulInv : K.erA 73 * K.J ≤ (K.Q : ℝ) ^ 8 * K.lam / 2 * K.J := mul_le_mul_of_nonneg_right (by nlinarith [hK.lamStrictBd]) hK.valuePos_3.le
          linarith [fderivAux_19.all]
end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

section -- P.M29496
noncomputable section
namespace Arithmetic.AllDegreesForm.ModuleRealization
open Arithmetic.AllDegreesForm
/-- 合并矩阵、极限与维特线性延拓的条件，得到各层上相容的直线模型。 -/ theorem hcongMatrixLamHZ : PrimeNeZeroCond_72 :=
  lamOdd_2 hyPos hcongMatrix matrixWittVector_3 huToFinset nilEventually limEpsilon limOutWord
    fixLineLamHa lamHZ lamCond_2 gramNormalLimRule limRule_3 lamCond_4 lamHZ_3 lamFull_2 topBotLimRule
    hunitDistKeyMatrix torAux_2
/-- 应用统一的指数界，得到高度转移所需的剩余模实现条件。 -/ theorem arithmeticAllDegreesForm_15 : PrimeNeZeroCond_61 := coreExpBound hcongMatrixLamHZ
end Arithmetic.AllDegreesForm.ModuleRealization
end
end
