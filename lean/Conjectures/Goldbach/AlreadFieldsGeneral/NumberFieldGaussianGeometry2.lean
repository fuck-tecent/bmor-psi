import Conjectures.Goldbach.AlreadFieldsGeneral.BinaryFormAbc2
import Conjectures.Goldbach.AlreadFieldsGeneral.LipschitzStepBounds
import Conjectures.Goldbach.AlreadFieldsGeneral.NumberFieldAtomBounds2
import Conjectures.Goldbach.AlreadFieldsGeneral.RankDimensionComparison3
import Conjectures.Goldbach.AlreadFieldsGeneral.RankDimensionComparison3Part2
import Conjectures.Goldbach.AlreadFieldsGeneral.Ultralimits6
import Conjectures.Goldbach.AlreadFieldsGeneral.UnipotentAveraging2
import Conjectures.Goldbach.AlreadFieldsGeneral.WittAuxiliaryPolynomials2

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

/- P.M60367 -/
/- 在超滤极限中比较距离、作用与归一化尺度。 -/
section
open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.Ultralimits
open RMA RLat
namespace IndepH
variable {R : UFTopUnif} {S : IndepH R} {x x' z : S.X} {y y' : ℕ → S.A.M.F} {T T' T'' : S.sa3}
variable {w w' Θ : S.X}
/-- 由线性关系推出S.matrixPowerSeries非正。 -/
theorem mat24.valueNonpos_14 (h : S.mat24 T) (hz : S.valLePow3.Top (P₀ R) z) : S.matrixPowerSeries z T ≤ 0 := by
  have h₁ : S.indepCond (S.isAlgIsRing T) z ≤ S.D (S.isAlgIsRing T) := hz _
  have h₂ := h.inlCondTransEqLe
  rw [matrixPowerSeries]
  linarith
/-- 由线性关系推出S.valPrimes等条件同时成立。 -/
theorem valPrimes.valuationPrimesEqZero (hz : S.valLePow3.Top (P₀ R) z) (h : S.valPrimes z T) (h' : S.valPrimes z T') :
    S.valPrimes z (T ⊔ T') ∧ S.valPrimes z (T ⊓ T') ∧ S.withZeroMultiplicative T T' = 0 := by
  have h₁ := h.1.addBound_204 h'.1 z
  have h₂ := (h.1.smEqTop h'.1).valueNonpos_14 hz
  have h₃ := (h.1.degLeN h'.1).valueNonpos_14 hz
  have h₄ := h.1.valueNonneg_75 h'.1
  rw [h.2, h'.2] at h₁
  exact ⟨⟨h.1.smEqTop h'.1, by linarith⟩, ⟨h.1.degLeN h'.1, by linarith⟩, by linarith⟩
/-- 改写后证明S.valPrimes的等价刻画。 -/
theorem valuationPrimesIff (e : S.valLePow3.ν (P₀ R) w = S.valLePow3.ν (P₀ R) w') : S.valPrimes w T ↔ S.valPrimes w' T := by
  unfold valPrimes matrixPowerSeries indepCond
  rw [e]
/-- 由线性关系推出T'的上界。 -/
theorem relBound_45 (hw : S.valLePow3.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ MetricCone.cPair w Θ)
    (r : S.valLePow3.SmMat3 (P₀ R) w Θ) (r' : S.valLePow3.SmMat3 (P₀ R) w' Θ) (e : ((APF.Ultralimits.MetricCone.box (w') (Θ)) : S.X) = (APF.Ultralimits.MetricCone.box (w) (Θ))) (h : S.valPrimes w' T)
    (h' : S.valPrimes w T') {c₀ c₁ : ℝ} (lo : S.idlInc T ≤ (S.supId Θ).step c₀)
    (hi' : (S.idlInc T ⊔ S.idlInc T') ⊓ (S.supId Θ).step c₁ ≤ S.idlInc T') :
    S.withZeroMultiplicative T T' ≤ (c₁ - c₀) * rel (S.idlInc T) (S.idlInc T') := by
  have up : ∀ {V : S.sa3}, S.mat24 V → S.matrixPowerSeries ((APF.Ultralimits.MetricCone.box (w) (Θ))) V ≤ RMA.cPair (L2F.ofLatEl (S.idlInc V)) (S.supId Θ) := fun {V} hV => by
    have h₁ : S.indepCond (S.isAlgIsRing V) ((APF.Ultralimits.MetricCone.box (w) (Θ))) ≤ S.D (S.isAlgIsRing V) + MetricCone.cPair (S.isAlgIsRing V) Θ :=
      hw.logLeRk3 valRingEqOne.1 valRingEqOne.2 hD hi (S.isAlgIsRing V)
    have h₂ := hV.inlCondTransEqLe
    rw [matrixPowerSeries, ← hV.matrixEq_370]
    linarith
  have low : ∀ {v : S.X} {V : S.sa3}, S.valLePow3.SmMat3 (P₀ R) v Θ → S.valPrimes v V →
      RMA.cPair (L2F.ofLatEl (S.idlInc V)) (S.supId Θ) ≤ S.matrixPowerSeries ((APF.Ultralimits.MetricCone.box (v) (Θ))) V := fun {v V} hr hV => by
    have h₁ : S.indepCond (S.isAlgIsRing V) v + MetricCone.cPair (S.isAlgIsRing V) Θ ≤ S.indepCond (S.isAlgIsRing V) ((APF.Ultralimits.MetricCone.box (v) (Θ))) := hr _
    have h₂ := hV.2
    rw [matrixPowerSeries] at h₂ ⊢
    rw [← hV.1.matrixEq_370]
    linarith
  have h₁ := h.1.addBound_204 h'.1 ((APF.Ultralimits.MetricCone.box (w) (Θ)))
  have h₂ := up (h.1.smEqTop h'.1)
  have h₃ := up (h.1.degLeN h'.1)
  have h₄ := low r' h
  have h₅ := low r h'
  have h₆ := L2F.matLeMul2 le_sup_right hi'
  have h₇ := L2F.mulLeMat2 (inf_le_left (b := S.idlInc T')) lo
  rw [e] at h₄
  rw [idealInc] at h₂
  rw [idealInc2] at h₃
  rw [← relEqSub2] at h₆
  rw [← rel] at h₇
  linarith
/-- 由线性关系推出和式的上界。 -/
theorem finLeSum (hw : S.valLePow3.Top (P₀ R) w) (hD : S.D Θ = 0) (hi : 0 ≤ MetricCone.cPair w Θ)
    (r : S.valLePow3.SmMat3 (P₀ R) w Θ) (r' : S.valLePow3.SmMat3 (P₀ R) w' Θ) (e : ((APF.Ultralimits.MetricCone.box (w') (Θ)) : S.X) = (APF.Ultralimits.MetricCone.box (w) (Θ))) (h : S.valPrimes w' T)
    (h' : S.valPrimes w T') {c₀ c₁ : ℝ} (lo : S.idlInc T ≤ (S.supId Θ).step c₀)
    (hi' : (S.idlInc T ⊔ S.idlInc T') ⊓ (S.supId Θ).step c₁ ≤ S.idlInc T') {ι : Type} [Fintype ι] {u : ι → ℕ → ℕ} {g : ι → ℝ}
    (hu : ∀ f, (valSr.fin (u f)).SrLam R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (valSr.fin (u f)).LinearIndependentCond_2 R (.fin (u f'))) :
    (∑ f, (valSr.fin (u f)).depth R * g f - (c₁ - c₀)) * rel (S.idlInc T) (S.idlInc T') ≤ ∑ f, S.lengthA (u f) (g f) T T' := by
  have h₁ := relBound_45 hw hD hi r r' e h h' lo hi'
  have h₂ := h.1.finBound_3 h'.1 hu hd
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₂
  linarith
end IndepH
end APF.Ultralimits
end
end

/- P.M17004 -/
/- 用二元齐次式的赋值与消失阶估计高度。 -/
section
section
namespace Arithmetic.HomogSquarefreeCond
namespace CardMaxCandidateOrderCond
/-- 由多项式不等式推出和式的上界。 -/
theorem addBound_404 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  nlinarith
/-- 由整数约束推出submMaxBeta_3的上界。 -/
theorem addBound_261 {d q s l m κ j : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (hj : j ≤ d + 1) :
    submMaxBeta_3 d q s l m κ j ≤ submMaxBeta q s l m + submMaxBeta_3 d q s l m κ (d + 1) := by
  cases j with
  | zero =>
    have h : submAux_77 s l m ≤ submMaxBeta_2 q m * submAux_77 s l m :=
      Nat.le_mul_of_pos_left _ (by unfold submMaxBeta_2; positivity)
    simp only [submMaxBeta_3, submMaxBeta]
    omega
  | succ i =>
    have h : (8 * d) ^ (i + 1) ≤ (8 * d) ^ (d + 1) := Nat.pow_le_pow_right (by omega) hj
    simp only [submMaxBeta_3]
    exact le_add_left (Nat.mul_le_mul_right _ h)
/-- 由整数约束推出乘积的上界。 -/
theorem mulLeAdd_42 {d q s l m κ : ℕ} (hd : 1 ≤ d) : 8 * d ≤ submMaxBeta_3 d q s l m κ (d + 1) := by
  have h₁ : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have h₂ : 1 ≤ submMaxBeta_5 q s l m κ := by unfold submMaxBeta_5; omega
  simp only [submMaxBeta_3]
  calc 8 * d ≤ (8 * d) ^ (d + 1) := h₁
    _ ≤ (8 * d) ^ (d + 1) * submMaxBeta_5 q s l m κ := Nat.le_mul_of_pos_right _ h₂
end CardMaxCandidateOrderCond
open CardMaxCandidateOrderCond in
/-- 由多项式不等式推出该结论。 -/
theorem maxCandidateOrderUnfold : CardMaxCandidateOrderCond := by
  intro s m κ d q t hd hq
  have hr : 18 ≤ maxCandidateOrder q t := by unfold maxCandidateOrder; nlinarith
  have hl : 5 * s + 2 ≤ cardMaxCandidateOrder s q t := by
    have h : 5 ≤ 6 * (t + 1) * (q + 1) := by nlinarith
    have h' := Nat.mul_le_mul_right (s + 1) h
    unfold cardMaxCandidateOrder
    omega
  have hK : 12 ≤ submMaxBeta_2 q m := by unfold submMaxBeta_2; nlinarith
  have hlast := mulLeAdd_42 (q := q) (s := s) (l := cardMaxCandidateOrder s q t) (m := m) (κ := κ) hd
  have hC : arithAbelianHeights_8 s m κ d q t = 100 * d * q * maxCandidateOrder q t ^ 4 *
      (submMaxBeta_2 q m + submMaxBeta_4 s (cardMaxCandidateOrder s q t) m + submMaxBeta q s (cardMaxCandidateOrder s q t) m +
        submMaxBeta_3 d q s (cardMaxCandidateOrder s q t) m κ (d + 1)) := rfl
  generalize maxCandidateOrder q t = r at hr hC ⊢
  generalize cardMaxCandidateOrder s q t = l at hl hC hlast ⊢
  generalize hS : submMaxBeta_2 q m + submMaxBeta_4 s l m + submMaxBeta q s l m + submMaxBeta_3 d q s l m κ
      (d + 1) = S at hC
  have hSK : submMaxBeta_2 q m + submMaxBeta_3 d q s l m κ (d + 1) ≤ S := by omega
  have hMvPolyEq_18 : ∀ j ≤ d, submMaxBeta_3 d q s l m κ j ≤ S := fun j hj => by
    have := addBound_261 (s := s) (l := l) (m := m) (κ := κ) (by omega : 1 ≤ q) hd
        (by omega : j ≤ d + 1)
    omega
  have hr4 : r ^ 2 + 10 ≤ r ^ 4 := by nlinarith [pow_le_pow_left₀ (by omega : 0 ≤ 18) hr 2]
  generalize hR : r ^ 4 = R at hC hr4 ⊢
  have hS1 : 1 ≤ S := by omega
  have hR1 : 1 ≤ R := by omega
  have hDLtQ : 1 ≤ d * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hMulLeM : 1 ≤ q * R := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hP : 100 * R ≤ 100 * d * q * R := by
    rw [show 100 * d * q * R = 100 * R * (d * q) by ring]; exact Nat.le_mul_of_pos_right _ hDLtQ
  have hNatDegreeLeN : 100 * d ≤ 100 * d * q * R := by
    rw [show 100 * d * q * R = 100 * d * (q * R) by ring]; exact Nat.le_mul_of_pos_right _ hMulLeM
  have realAux_31 : 100 * d * q ≤ 100 * d * q * R := Nat.le_mul_of_pos_right _ hR1
  have err14 : 100 * d * q * R ≤ arithAbelianHeights_8 s m κ d q t := by
    rw [hC]; exact Nat.le_mul_of_pos_right _ hS1
  have hSC : S ≤ arithAbelianHeights_8 s m κ d q t := by rw [hC]; exact Nat.le_mul_of_pos_left _ (by nlinarith)
  refine ⟨fun j hj => (hMvPolyEq_18 j hj).trans hSC, ?_, by omega, by omega, ?_, ?_, by omega, hl, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · have : m + 1 ≤ submMaxBeta_2 q m := by unfold submMaxBeta_2; nlinarith
    omega
  · have h := addBound_404 (a := 100 * d * q * R) (b := S) (by nlinarith) hS1
    rw [← hC] at h
    nlinarith
  · have h : 100 * d * q * R * (submMaxBeta_2 q m + 8 * d) ≤ arithAbelianHeights_8 s m κ d q t := by
      rw [hC]; exact Nat.mul_le_mul_left _ (by omega)
    nlinarith
end Arithmetic.HomogSquarefreeCond
end
end

/- P.M26213 -/
/- 比较迭代常数与显式幂塔。 -/
section
namespace Arithmetic.E
open modularCard AbcStatement
namespace LamStmt
/-- 用归纳法证明和式的上界。 -/
theorem towerBoundAux_2 (h y c : ℕ) : tower h y + c ≤ tower h (y + c) := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    refine le_trans ?_ (Nat.pow_le_pow_right two_pos ih)
    have h1 : c < 2 ^ c := Nat.lt_two_pow_self
    have h2 : 0 < 2 ^ tower h y := Nat.two_pow_pos _
    rw [tower, pow_add]
    nlinarith
/-- 由定义得tower的上界。 -/
theorem monotoneTower (h : ℕ) {y y' : ℕ} (hy : y ≤ y') : tower h y ≤ tower h y' := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hy
  exact (Nat.le_add_right _ c).trans (towerBoundAux_2 h y c)
/-- 化简后证明tower的上界。 -/
theorem yLeTower (h y : ℕ) : y ≤ tower h y := by
  simpa using (Nat.le_add_left y _).trans (towerBoundAux_2 h 0 y)
/-- 要求幂的上界。 -/
def BelowA (h y c a : ℕ) : Prop := a ≤ 2 ^ 2 ^ tower h (y + c)
variable {h y c c' a b : ℕ}
/-- 由ha.trans推出BelowA。 -/
theorem BelowA.mono (ha : BelowA h y c a) (hc : c ≤ c') : BelowA h y c' a :=
  ha.trans (monotoneTower (h + 2) (Nat.add_le_add_left hc y))
/-- 由hb.trans推出BelowA。 -/
theorem BelowA.lam2 (ha : BelowA h y c a) (hb : b ≤ a) : BelowA h y c b := hb.trans ha
/-- 由ha.trans推出BelowA。 -/
theorem belowAux (ha : a ≤ 2 ^ (y + c)) : BelowA h y c a :=
  ha.trans (Nat.pow_le_pow_right two_pos (yLeTower (h + 1) _))
/-- 由belowAux推出BelowA。 -/
theorem belowBelow (hy : 20 ≤ y) (a : ℕ) (ha : a ≤ 2 ^ 20 := by norm_num) : BelowA h y 0 a :=
  belowAux (ha.trans (Nat.pow_le_pow_right two_pos hy))
/-- 改写后证明BelowA。 -/
theorem BelowA.pow (ha : BelowA h y c a) (e : ℕ) : BelowA h y (c + e) (a ^ e) := by
  refine (Nat.pow_le_pow_left ha e).trans ?_
  rw [← pow_mul, ← add_assoc]
  refine Nat.pow_le_pow_right two_pos (le_trans ?_
      (Nat.pow_le_pow_right two_pos (towerBoundAux_2 h _ e)))
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le
/-- 由BelowA.pow推出BelowA。 -/
theorem BelowA.mul (ha : BelowA h y c a) (hb : BelowA h y c' b) : BelowA h y (max c c' + 2) (a * b) :=
  (BelowA.pow (a := 2 ^ 2 ^ tower h (y + max c c')) le_rfl 2).lam2
    ((Nat.mul_le_mul (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans (sq _).ge)
/-- 改写后证明BelowA。 -/
theorem BelowA.add (ha : BelowA h y c a) (hb : BelowA h y c' b) :
    BelowA h y (max c c' + 2) (a + b) := by
  refine (BelowA.pow (a := 2 ^ 2 ^ tower h (y + max c c')) le_rfl 2).lam2
    ((Nat.add_le_add (ha.mono (le_max_left c c')) (hb.mono (le_max_right c c'))).trans ?_)
  rw [sq, ← two_mul]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (Nat.two_pow_pos _).ne' 2)
/-- 由ha推出BelowA。 -/
theorem BelowA.isTranscendenceBasisA (ha : BelowA h y c a) : BelowA h (y + c) 0 a := ha
variable (hy : 20 ≤ y) {k : ℕ} (hk : BelowA h y 0 k)
include hy hk
omit hy hk
end LamStmt
open LamStmt
end Arithmetic.E
end

/- P.M14952 -/
/- 研究高度估计所需的辅助条件。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
/-- 逐点验证PrNeZero13。 -/
theorem zModLoc_2 : PrNeZero13 := by
  intro p _ _ W _ n j Q _ Δ l θ R t J m d Z x a Y r hN hj hS hY hr hle hlo
  obtain ⟨P, hUNotMemP, hEvalDistinctEqPull⟩ := isRatLeSqrt (ZMod (p ^ j) × ZMod (p ^ j)) hS.loc
  set A : MSS → ZMod (p ^ j) := fun ω => (P ω).1
  set E : MSS → ZMod (p ^ j) := fun ω => (P ω).2
  have hP : pairV A E = P := rfl
  rw [← hP] at hUNotMemP hEvalDistinctEqPull
  refine sumA3 hr.eqv hY.1 hUNotMemP ?_
  obtain ⟨powMemMem, sub14, hIndepIff_32⟩ := indepIff.1 hUNotMemP
  have iA : Indep A (pairV E Z) := indepGt2 hIndepIff_32 hEvalDistinctEqPull
  have evenFm : DetBy E (pairV E Z) := ENNIsDns.smInj _ _
  have hValRingEqRangeStep : DetBy Z (pairV E Z) := ENNIsDns.smInj2 _ _
  set X : MSS → ZMod Q := x ∘ Z with hX
  set arRoth : MSS → ZMod Q := mvPPoly2 X (lieLeNorm E) with hAlgebraMapCoeff
  set F : W.M.F := l • entF W arRoth with hF
  have hArithRothEq_3 : DetBy arRoth (pairV E Z) := fun ω ω' h => by
    simp only [pairV, Prod.mk.injEq] at h
    simp [hAlgebraMapCoeff, hX, mvPPoly2, lieLeNorm, h.1, h.2]
  have fa : StabFix (pairV E Z) a := hS.fix.mono hValRingEqRangeStep
  have submoduleZMod_2 : StabFix (pairV E Z) F := smMat7 ((smMat3 ((sub14.1.evalEqZero hS.loc).rootConjecture hArithRothEq_3)).mono hArithRothEq_3) l
  have prA : StabFix (pairV E Z) ((APF.RMA.box (a) (F))) := smMatGt fa submoduleZMod_2
  have hYE : Y E = stabProj E ((APF.RMA.box (a) (F))) := by
    rw [hY.2 E sub14 (ENNIsDns.indep3 hEvalDistinctEqPull (ENNIsDns.smInj2 A E)), eqvIndep]
    refine projMonoEq (fun ω ω' h => by simp [lieLeNorm, h]) (fun ω ω' h => ?_) _
    have := congrArg (Int.cast : ℤ → ZMod (p ^ j)) h
    rwa [ENNIsDns.zMod13, ENNIsDns.zMod13] at this
  have proj : ∀ S : MSS → ZMod (p ^ j), LocU S → Indep S (pairV E Z) →
      stabProj (pairV S E) ((APF.RMA.box (r S) (((APF.RMA.box (a) (F)))))) = (APF.RMA.box (r S) (Y E)) := fun S uS algebraMapIdeal => by
    rw [hYE]
    exact distUEq algebraMapIdeal evenFm (hr.isCentered S uS) (hr.eqv.evalEqU uS) prA
  obtain ⟨-, -, -, ⟨diffExp, ht, htJ⟩, hCardEqBy⟩ := hN
  have hJA : 16 ≤ J := by nlinarith
  have hJ0Aux : 0 < J := by linarith
  have hQ : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have hinv : J⁻¹ ≤ 1 / 16 := by rw [one_div]; exact inv_anti₀ (by norm_num) hJA
  have hDivPosEq : 0 ≤ J⁻¹ := inv_nonneg.2 hJ0Aux.le
  have h3 : J⁻¹ ^ 3 ≤ J⁻¹ := pow_le_of_le_one hDivPosEq (by linarith) (by norm_num)
  have hPowEqPowLePowOfLeOne_3 : J⁻¹ ^ 5 ≤ J⁻¹ ^ 3 := pow_le_pow_of_le_one hDivPosEq (by linarith) (by norm_num)
  have hpj : (0 : ℝ) ≤ (p : ℝ) ^ j := by positivity
  obtain ⟨hZModEq_28, hShiftSubmZMod⟩ := ENNIsDns.shift powMemMem iA evenFm
  set Rx : MSS → ZMod (p ^ j) := fun ω => ((x (Z ω)).val : ZMod (p ^ j)) with castAddAux_7
  obtain ⟨uD, frameFrame⟩ := ENNIsDns.shift (f := fun ω => -Rx ω) powMemMem iA fun ω ω' h => by
    simp only [pairV, Prod.mk.injEq] at h
    simp [castAddAux_7, h.2]
  set D : MSS → ZMod (p ^ j) := fun ω => A ω + -Rx ω with hD
  set κ : ZMod Q → ZMod (p ^ j) := fun w => (w.val : ZMod (p ^ j)) with hκ
  obtain ⟨hShiftArithRoth_2, hShiftArithRoth⟩ := ENNIsDns.shift (f := fun ω => κ (arRoth ω)) uD frameFrame fun ω ω' h =>
      congrArg κ (hArithRothEq_3 ω ω' h)
  have wrap : eventProb (fun ω => A ω + E ω ≠ D ω + κ (arRoth ω)) ≤ 2 * J⁻¹ ^ 3 := by
    have sub : ∀ ω, lieLeNorm (mvPPoly2 X (lieLeNorm E)) ω = lieLeNorm X ω + lieLeNorm E ω → A ω + E ω = D ω + κ (arRoth ω) :=
        fun ω hw => by
      have h2 := congrArg (Int.cast : ℤ → ZMod (p ^ j)) hw
      simp only [lieLeNorm, Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val] at h2
      simp only [hD, hκ, castAddAux_7, hAlgebraMapCoeff, hX]
      rw [show ((mvPPoly2 (x ∘ Z) (lieLeNorm E) ω).val : ZMod (p ^ j)) =
          ((x (Z ω)).val : ZMod (p ^ j)) + E ω from h2]
      ring
    refine (ENNIsDns.mesSmLe (B := fun ω => lieLeNorm (mvPPoly2 X (lieLeNorm E)) ω ≠ lieLeNorm X ω + lieLeNorm E ω)
      fun ω hNeA hw => hNeA (sub ω hw)).trans ?_
    have iX : Indep X (lieLeNorm E) := ENNIsDns.indep2
        (ENNIsDns.indep3 hEvalDistinctEqPull.symm fun ω ω' h => by simp [hX, h])
      fun ω ω' h => by simp [pairV, lieLeNorm] at h ⊢; rw [h.2]
    refine (smLePow hS.valE2 iX (m := m) fun ω => (ENNIsDns.qBd E ω).trans ?_).trans ?_
    · push_cast; linarith [hS.size.1]
    · rw [div_le_iff₀ hQ]
      have e : J⁻¹ ^ 5 * J ^ 5 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hJ0Aux.ne', one_pow]
      have m0 : 0 ≤ m := by linarith [hS.size.1]
      nlinarith [hS.size.2.1, pow_nonneg hDivPosEq 5, pow_nonneg hDivPosEq 3]
  have c1 : dist (r (fun ω => A ω + E ω)) (r fun ω => D ω + κ (arRoth ω)) ≤ 1 := by
    refine (distLeBinEnt2 hr.eqv (valIffComap.1 hle) hZModEq_28 hShiftArithRoth_2 wrap (by linarith)).trans ?_
    have card : Real.log (Fintype.card (ZMod (p ^ j))) ≤ J := by
      rw [ZMod.card, Nat.cast_pow, Real.log_pow]
      have := Real.log_nonneg (Nat.one_le_cast.2 (Fact.out : p.Prime).one_lt.le)
      calc (j : ℝ) * Real.log p ≤ n * Real.log p := by gcongr
        _ ≤ J := diffExp.trans htJ
    have le : √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * Real.log
        (Fintype.card (ZMod (p ^ j)))) ≤
        √(Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J) := by
      gcongr
    have analyticAtA : (0 : ℝ) ≤ l := l.coe_nonneg
    nlinarith [Real.sqrt_nonneg (Real.binEntropy (2 * J⁻¹ ^ 3) + 2 * J⁻¹ ^ 3 * J)]
  have boundRange := hr.isCentered D uD
  have c2 : (APF.RMA.box (r (fun ω => D ω + κ (arRoth ω))) (((APF.RMA.box (a) (F))))) = (APF.RMA.box (((APF.RMA.box (r D) (a)))) (F)) := by
    calc (APF.RMA.box (r (fun ω => D ω + κ (arRoth ω))) (((APF.RMA.box (a) (F))))) = (APF.RMA.box (r (fun ω => D ω + κ (arRoth ω))) (((APF.RMA.box (F) (a))))) := by
          rw [boxMidEqL a F]
      _ = (APF.RMA.box (((APF.RMA.box (r (fun ω => D ω + κ (arRoth ω))) (F)))) (a)) :=
          (dist3 hShiftArithRoth (hr.isCentered _ hShiftArithRoth_2) (hr.eqv.evalEqU hShiftArithRoth_2) submoduleZMod_2 fa).2
      _ = (APF.RMA.box (((APF.RMA.box (r D) (F)))) (a)) := by rw [hF, add10 hr.eqv hle uD
                                  (ENNIsDns.indep2 frameFrame hArithRothEq_3) κ]
      _ = (APF.RMA.box (r D) (((APF.RMA.box (a) (F))))) := by rw [← (dist3 frameFrame boundRange (hr.eqv.evalEqU uD) submoduleZMod_2 fa).2, boxMidEqL F a]
      _ = (APF.RMA.box (((APF.RMA.box (r D) (a)))) (F)) := (dist3 frameFrame boundRange (hr.eqv.evalEqU uD) fa submoduleZMod_2).2
  have c3A : dist ((APF.RMA.box (((APF.RMA.box (r D) (a)))) (F))) ((APF.RMA.box (r A) (((APF.RMA.box (a) (F)))))) ≤ d := by
    rw [(dist3 iA (hr.isCentered A powMemMem) (hr.eqv.evalEqU powMemMem) fa submoduleZMod_2).2]
    refine (distBd17 _ _ _).trans ?_
    have back : (fun ω => D ω + ((x (Z ω)).val : ZMod (p ^ j))) = A := funext fun ω => by
      simp [hD, castAddAux_7]
    have := hlo D uD (ENNIsDns.indep2 frameFrame hValRingEqRangeStep)
    beta_reduce at this
    rw [back] at this
    rwa [dist_comm]
  rw [← proj _ hZModEq_28 hShiftSubmZMod, ← proj _ powMemMem iA, projMonoEq (Z' := pairV A E) (fun ω ω' h => by
      simp only [pairV, Prod.mk.injEq] at h ⊢; exact ⟨by rw [h.1, h.2], h.2⟩) (fun ω ω' h => by
      simp only [pairV, Prod.mk.injEq] at h ⊢; exact ⟨by simpa [h.2] using h.1, h.2⟩)]
  refine (distBd12 _ _ _).trans ((dist_triangle _
      ((APF.RMA.box (r (fun ω => D ω + κ (arRoth ω))) (((APF.RMA.box (a) (F)))))) _).trans ?_)
  have hCardEqGcongr := (distBd17 _ _ ((APF.RMA.box (a) (F)))).trans c1
  rw [c2] at hCardEqGcongr ⊢
  linarith
end Arithmetic.E.DnsEstimates
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense]
end Arithmetic.E.DnsEstimates
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DnsEstimates
open APF APF.ResGeo APF.ResGeo.ShareSmul RMA
namespace PrNeZero9
/-- 用外延性验证所需的E'存在。 -/
theorem zModEq_161 {N n : ℕ} [NeZero N] {Δ : Type} {E : MSS → Fin n → ZMod N} {Z : MSS → Δ}
    (hE : LocU E)
    (hi : Indep E Z) : ∃ E' : MSS → Fin (n + 1) → ZMod N, LocU E' ∧ Indep E' Z ∧
      ∀ ω (a : Fin n), E' ω a.castSucc = E ω a := by
  obtain ⟨F, hF, hFi⟩ := isRatLeSqrt (ZMod N) (hE.1.evalEqZero hi.2.1)
  have hFE : Indep F E := hFi.mono (ExpDep.smInjSm F) (ExpDep.smInj E Z)
  have hu : LocU (pairV E F) := indepIff.2 ⟨hE, hF, hFE.symm⟩
  have hEF : Indep (pairV E F) Z := (hFi.elimA hi).1.mono
    (fun ω ω' h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (ExpDep.smInjSm Z)
  let e : (Fin n → ZMod N) × ZMod N ≃ (Fin (n + 1) → ZMod N) :=
    { toFun := fun x => Fin.snoc (α := fun _ => ZMod N) x.1 x.2
      invFun := fun f => (Fin.init f, f (Fin.last n))
      left_inv := fun x => by simp
      right_inv := fun f => by simp }
  refine ⟨fun ω => e (pairV E F ω), ExpDep.smIndep hu e,
    hEF.mono (fun ω ω' h => congrArg e h) (ExpDep.smInjSm Z), fun ω a => ?_⟩
  simp [e, pairV]
end PrNeZero9
end Arithmetic.E.DnsEstimates
end
end
end

/- P.M96079 -/
/- 为消元与特化选取一致的次数界。 -/
section
section
noncomputable section
namespace Arithmetic.V.EffectiveForm.CardAbs
open MvPolynomial
namespace MatrixMvPolyCond_2
/-- 逐点验证所需的r存在。 -/
theorem linearIndependentEqSubm {K V α : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (u : α → V) :
    ∃ (r : ℕ) (f : Fin r → α), LinearIndependent K (u ∘ f) ∧
      Submodule.span K (Set.range (u ∘ f)) = Submodule.span K (Set.range u) := by
  obtain ⟨s, hs, hspanA, hli⟩ := exists_linearIndependent K (Set.range u)
  have hfin : s.Finite := hli.setFinite
  have := hfin.fintype
  let eqv := (Fintype.equivFin s).symm
  have hpre : ∀ k : Fin (Fintype.card s), ∃ a, u a = (eqv k : V) := fun k => hs (eqv k).2
  choose f hf using hpre
  have hcomp : u ∘ f = Subtype.val ∘ eqv := funext hf
  refine ⟨Fintype.card s, f, ?_, ?_⟩
  · rw [hcomp]
    exact hli.comp eqv eqv.injective
  · have hrange : Set.range (u ∘ f) = s := by
      rw [hcomp, Set.range_comp, eqv.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hrange, hspanA]
/-- 改写后证明所需的r存在。 -/
theorem matrixNeSubm {K μ ι : Type*} [Field K] [Fintype ι] (A : μ → ι → K) :
    ∃ (r : ℕ) (f : Fin r → μ) (e : Fin r → ι), (Matrix.of fun k k' => A (f k) (e k')).det ≠ 0 ∧
      ∀ m, A m ∈ Submodule.span K (Set.range (A ∘ f)) := by
  obtain ⟨r, f, hli, hspanA⟩ := linearIndependentEqSubm (K := K) A
  let B : Matrix (Fin r) ι K := Matrix.of (A ∘ f)
  obtain ⟨r', e, linearIndependentAux_54, hspan'⟩ := linearIndependentEqSubm (K := K) B.col
  have hr : r' = r := by
    have h1 := finrank_span_eq_card linearIndependentAux_54
    rw [hspan', ← Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_row] at h1
    have h2 := finrank_span_eq_card hli
    simp only [Fintype.card_fin] at h1 h2
    rw [← h1]
    exact h2
  subst hr
  refine ⟨r', f, e, ?_, fun m => ?_⟩
  · have hcols : LinearIndependent K (Matrix.of fun k k' => A (f k) (e k')).col := linearIndependentAux_54
    exact ((Matrix.isUnit_iff_isUnit_det _).mp
        (Matrix.linearIndependent_cols_iff_isUnit.mp hcols)).ne_zero
  · rw [hspanA]
    exact Submodule.subset_span ⟨m, rfl⟩
end MatrixMvPolyCond_2
end Arithmetic.V.EffectiveForm.CardAbs
end
end
section
noncomputable section
namespace Arithmetic.VariantsCore.ComputableNumberFieldCond.CardAbs
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.CardAbs
variable {ι : Type} [DecidableEq ι]
end Arithmetic.VariantsCore.ComputableNumberFieldCond.CardAbs
namespace Arithmetic.VariantsCore.ComputableNumberFieldCond.CardAbs
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.V.EffectiveForm.CardAbs
/-- 要求系数为零。 -/
def CharZeroDerivationCond_6 : Prop := ∀ (S F N : Type) [CommRing S] [Field F] [CharZero F] [Fintype N]
    [DecidableEq N]
  (φ : S →+* F) (z : N → S) (d : S) (D : N → Derivation ℤ S S) (P : MvPolynomial N S) (β : N →₀ ℕ),
  (∀ j, φ (z j) = 0) → φ d ≠ 0 → (∀ k j, D k (z j) = if k = j then d else 0) → eval z P = 0 →
    (∀ β' ∈ P.support, β.degree ≤ β'.degree) → φ (P.coeff β) = 0
end Arithmetic.VariantsCore.ComputableNumberFieldCond.CardAbs
end
end
end

/- P.M40024 -/
/- 为消元与特化选取一致的次数界。 -/
section
section
noncomputable section
namespace Arithmetic.VariantsCore.ComputableNumberFieldCond.CardAbs
open MvPolynomial
namespace CharZeroDerivationCond_6
variable {S N : Type} [CommRing S] [DecidableEq N]
/-- 由ofCoeff构造mvPolyAux_192。 -/
def mvPolyAux_192 (f : S →+ S) (P : MvPolynomial N S) : MvPolynomial N S :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange f f.map_zero P.coeff)
omit [DecidableEq N] in
/-- 由定义得系数恒等式。 -/
theorem mvPolyEqCoeff_6 (f : S →+ S) (P : MvPolynomial N S) (m : N →₀ ℕ) :
    (mvPolyAux_192 f P).coeff m = f (P.coeff m) := rfl
/-- 用归纳法证明求值恒等式。 -/
theorem evalEqDerivative_3 (D : Derivation ℤ S S) (z : N → S) (d : S) (k : N)
    (hD : ∀ j, D (z j) = if k = j then d else 0) (P : MvPolynomial N S) :
    D (eval z P) = eval z (mvPolyAux_192 D.toLinearMap.toAddMonoidHom P + C d * pderiv k P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have h : mvPolyAux_192 D.toLinearMap.toAddMonoidHom (C c : MvPolynomial N S) = C (D c) := by
      ext m
      simp only [mvPolyEqCoeff_6, coeff_C]
      split_ifs <;> simp
    simp [h]
  | add p q hp hq =>
    have h : mvPolyAux_192 D.toLinearMap.toAddMonoidHom (p + q) =
        mvPolyAux_192 D.toLinearMap.toAddMonoidHom p + mvPolyAux_192 D.toLinearMap.toAddMonoidHom q := by
      ext m
      simp [mvPolyEqCoeff_6]
    rw [h]
    simp only [map_add, eval_mul, mul_add] at hp hq ⊢
    rw [hp, hq]
    ring
  | mul_X p j hp =>
    have h : mvPolyAux_192 D.toLinearMap.toAddMonoidHom (p * X j) =
        mvPolyAux_192 D.toLinearMap.toAddMonoidHom p * X j := by
      ext m
      simp only [mvPolyEqCoeff_6, coeff_mul_X']
      split_ifs <;> simp
    rw [eval_mul, eval_X, Derivation.leibniz, hp, hD, h, Derivation.leibniz, pderiv_X]
    by_cases hkj : k = j
    · subst hkj
      simp only [eval_add, eval_mul, eval_C, eval_X, smul_eq_mul, Pi.single_eq_same, ite_true,
          map_one]
      ring
    · simp only [eval_add, eval_mul, eval_C, eval_X, smul_eq_mul, Pi.single_apply, hkj, Ne.symm hkj,
          ite_false,
        map_zero]
      ring
/-- 用归纳法证明求值恒等式。 -/
theorem evalEqCoeff_9 {F : Type} [CommRing F] (φ : S →+* F) (z : N → S) (hz : ∀ j, φ (z j) = 0)
    (P : MvPolynomial N S) : φ (eval z P) = φ (P.coeff 0) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j _ => simp [coeff_mul_X', hz]
/-- 用反证法证明系数恒等式。 -/
theorem coeffEqZero_20 {F : Type} [Field F] [CharZero F] (φ : S →+* F) (z : N → S) (d : S)
    (D : N → Derivation ℤ S S) (hz : ∀ j, φ (z j) = 0) (hd : φ d ≠ 0)
    (hD : ∀ k j, D k (z j) = if k = j then d else 0) :
    ∀ (n : ℕ) (P : MvPolynomial N S) (β : N →₀ ℕ), β.degree = n → eval z P = 0 →
      (∀ α : N →₀ ℕ, α.degree < n → P.coeff α = 0) → φ (P.coeff β) = 0
  | 0, P, β, hβ, hP, _ => by
    rw [(Finsupp.degree_eq_zero_iff β).1 hβ, ← evalEqCoeff_9 φ z hz P, hP, map_zero]
  | n + 1, P, β, hβ, hP, hlowAux => by
    obtain ⟨k, hk⟩ : ∃ k, β k ≠ 0 := by
      by_contra h
      have : β = 0 := Finsupp.ext fun i => not_not.1 fun hi => h ⟨i, hi⟩
      simp [this] at hβ
    have hle : Finsupp.single k 1 ≤ β := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hk)
    have hβ' : β - Finsupp.single k 1 + Finsupp.single k 1 = β := tsub_add_cancel_of_le hle
    have hdegAux : (β - Finsupp.single k 1).degree = n := by
      have := congrArg Finsupp.degree hβ'
      rw [map_add, Finsupp.degree_single, hβ] at this
      omega
    set Q := mvPolyAux_192 (D k).toLinearMap.toAddMonoidHom P + C d * pderiv k P with hQ
    have hQz : eval z Q = 0 := by rw [← evalEqDerivative_3 (D k) z d k (hD k), hP, map_zero]
    have hCoeffEq : ∀ α : N →₀ ℕ, α.degree < n → Q.coeff α = 0 := by
      intro α hα
      have h₁ : P.coeff α = 0 := hlowAux α (by omega)
      have h₂ : P.coeff (α + Finsupp.single k 1) = 0 :=
        hlowAux _ (by rw [map_add, Finsupp.degree_single]; omega)
      simp [hQ, mvPolyEqCoeff_6, coeff_C_mul, coeff_pderiv, h₁, h₂]
    have key := coeffEqZero_20 φ z d D hz hd hD n Q (β - Finsupp.single k 1) hdegAux hQz hCoeffEq
    have h₀ : P.coeff (β - Finsupp.single k 1) = 0 := hlowAux _ (by omega)
    rw [hQ] at key
    simp [mvPolyEqCoeff_6, coeff_C_mul, coeff_pderiv, hβ', h₀, hd] at key
    exact key.resolve_right (Nat.cast_add_one_ne_zero _)
end CharZeroDerivationCond_6
/-- 用反证法证明该结论。 -/
theorem absurdMemSupportIff : CharZeroDerivationCond_6 := by
  intro S F N _ _ _ _ _ φ z d D P β hz hd hD hP hminAux
  refine CharZeroDerivationCond_6.coeffEqZero_20 φ z d D hz hd hD _ P β rfl hP fun α hα => ?_
  by_contra h
  exact absurd (hminAux α (mem_support_iff.2 h)) (not_le.2 hα)
end Arithmetic.VariantsCore.ComputableNumberFieldCond.CardAbs
end
end
end

/- P.M52590 -/
/- 控制代入多项式后的分母和系数大小。 -/
section
section
noncomputable section
namespace Arithmetic.submoduleMatrix.CoreNatAbs
open Arithmetic Arithmetic.submoduleMatrix.Core MvPolynomial NumberField IsDedekindDomain
namespace OneLePowIffForallCongrRight
/-- 改写后证明两项恒等式。 -/
theorem aEq_51 {L : Type} [Field L] {a b : L} (h : (a * b) ^ 2 = 1) : a = b⁻¹ ∨ a = -b⁻¹ := by
  rcases mul_self_eq_one_iff.1 ((sq (a * b)).symm.trans h) with h | h
  · exact .inl (eq_inv_of_mul_eq_one_left h)
  · exact .inr (neg_eq_iff_eq_neg.1 (eq_inv_of_mul_eq_one_left (by rw [neg_mul, h, neg_neg])))
/-- 改写后证明pMemIdeal恒等式。 -/
theorem valuationAEqEq {L : Type} [Field L] [NumberField L] (w : PrA L) (q : ℕ) {a b : L}
    (h : (a * b) ^ 2 = 1) :
    pMemIdeal w q a = -pMemIdeal w q b := by
  have : w.valuation L a = (w.valuation L b)⁻¹ := by
    rcases aEq_51 h with rfl | rfl <;> simp
  rw [pMemIdeal, pMemIdeal, valIdL, this, WithZero.log_inv, ← neg_div, valIdL, valIdL]
  push_cast
  rfl
/-- 化简后证明对数恒等式。 -/
theorem logEq_58 {L : Type} [Field L] (τ : L →+* ℂ) {a b : L} (h : (a * b) ^ 2 = 1) :
    Real.log ‖τ a‖ = -Real.log ‖τ b‖ := by
  rcases aEq_51 h with rfl | rfl <;> simp
/-- 改写后证明赋值恒等式。 -/
theorem valuationIff_22 {L : Type} [Field L] [NumberField L] (w : PrA L) (y : L) {N : ℕ}
    (hN : N ≠ 0) :
    w.valuation L (y ^ N) = 1 ↔ w.valuation L y = 1 := by
  rw [map_pow]
  exact ⟨fun h => le_antisymm ((pow_le_one_iff hN).1 h.le) ((one_le_pow_iff hN).1 h.ge),
      fun h => by rw [h, one_pow]⟩
/-- 由多项式不等式推出商的上界。 -/
theorem powLeAdd {s b n c : ℕ} {J Y : ℝ} (hs : 0 < s) (hsbAux : s ≤ b) (hc : c ≤ b)
    (hn : 2 * (n + 2) ≤ b)
    (hY : J / (n + 2) ≤ Y) (hJA : 100 * ((b : ℝ) + 1) ^ 5 ≤ J) : J / b ≤
        s * Y - 4 * (s + 1) * (c + 1) ^ 2 := by
  have b0A : (0 : ℝ) < b := Nat.cast_pos.2 (by omega)
  have J0A : 0 ≤ J := le_trans (by positivity) hJA
  have h1 : 2 * (J / b) ≤ J / (n + 2) := by
    rw [← mul_div_assoc, div_le_div_iff₀ b0A (by positivity)]
    have : (2 * (n + 2) : ℝ) ≤ b := by exact_mod_cast hn
    nlinarith
  have ContainsSpecialLinearPtsCond : 0 ≤ Y := le_trans (by positivity) hY
  have h2 : Y ≤ s * Y := le_mul_of_one_le_left ContainsSpecialLinearPtsCond (Nat.one_le_cast.2 hs)
  have h3 : 4 * ((s : ℝ) + 1) * (c + 1) ^ 2 ≤ 4 * (b + 1) * (b + 1) ^ 2 := by gcongr
  have h4 : 4 * ((b : ℝ) + 1) * (b + 1) ^ 2 ≤ J / b := by
    rw [le_div_iff₀ b0A]
    refine le_trans ?_ hJA
    have : (0 : ℝ) ≤ (b + 1) ^ 3 := by positivity
    nlinarith [mul_nonneg this (sq_nonneg (b : ℝ)), mul_nonneg this b0A.le]
  linarith
variable {d : ℕ} {G : ℕ → ℕ} {rkBd3 : ℕ → ℕ → ℕ} {F : Type} [Field F] [NumberField F] {x₀ : F}
/-- 由整数约束推出MvPolyAevalCond_2等条件至少一项成立。 -/
theorem hNeBoundedDegree (hH : NumberFieldLmulCharpolyCond_2 G) (hS : NumberFieldLmulCharpolyCond_3 G) (hW : MvPolyCardCond_4 d G rkBd3) (hP : NumberFieldIsGaloisCond_2)
    (hF : NumberFieldIsPrimitiveRootCond)
    (hd : Module.finrank ℚ F = d) (h0 : x₀ ≠ 0) (h1 : x₀ ≠ 1) {X b s r m n : ℕ}
    (S₀ : RationalChart X b s r (lmulCharpoly d x₀))
    (hsr : s + r = d) (hs : 0 < s) (hX : 2 ≤ X) (hb : d ≤ b) (hG : b ≤ G b) (hn : 2 * (n + 2) ≤ b)
    (hY : AbcStatement.ht x₀ / (n + 2) ≤ AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d)
    (hJA : 100 * ((G b : ℝ) + 1) ^ 5 ≤ AbcStatement.ht x₀) (hLogLeAbcStatement : Real.log X ≤ AbcStatement.ht x₀)
    (ht : rkBd3 (G b) m * Real.log X ≤ AbcStatement.ht x₀) :
    MvPolyAevalCond_2 X (G b) S₀.imEqLm ∨ ValSMon (G (G b)) m (AbcStatement.ht x₀) S₀.imEqLm := by
  refine (hS X b s r d F x₀ S₀ hd hsr h0 h1 hX hb hs).imp_right ?_
  rintro ⟨L, _, _, _, σ, ζ, ϑ, g, A, S, 𝓜, hsmCore, hat, hgen, hdetAux, hfr⟩
  obtain ⟨w, H, τ, SmIndepH, hq, hi, -, hsum⟩ := hP L F σ x₀ ζ g A hd hgen hdetAux
  choose β π hβ hph using fun q => hfr (H q) (hq q).2.1
  obtain ⟨βi, -, -, hGenEq⟩ := hfr SmIndepH hi
  refine hW s S 𝓜 X (G b) m _ _ L ϑ w β τ βi hs (by omega) (hb.trans hG) hX hsmCore ht hat
    (hH X b s r d F x₀ S₀ hd hX hb hLogLeAbcStatement) (fun q => ⟨(hq q).1, fun hlt i h hh => ?_⟩) ?_
  · obtain ⟨γ, ρ, hγ, hact, permAux_11⟩ := (hq q).2.2.2.2 (hat.card.trans_lt hlt)
    rw [hβ]
    have fix : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) ((H q (π q i)).val ζ fun i => σ i x₀) :=
      hF L ζ _ γ _ hgen.prim ((hq q).2.2.1 _) (by rwa [permAux_11])
    exact (Subgroup.zpowers_le.2 fix (hγ.2 h hh) :)
  · have eps : ∀ q, 𝓜.inlEqOne Empty.elim S₀.imEqLm ϑ (w q) (β q) =
        valuationAux_6 ζ (fun i => σ i x₀) (w q) (H q) := fun q => by
      rw [BinGauss.inlEqOne, valuationAux_6]
      refine if_congr ?_ rfl rfl
      simp only [hβ, PermEquivPermData.val, valuationIff_22 _ _ d.factorial_ne_zero]
      exact (π q).forall_congr_right (q :=
          fun a => (w q).valuation L ((H q a).algMap ζ fun i => σ i x₀) = 1)
    simp only [fun q => valuationAEqEq (w q) (q : Nat.Primes) (hph q), eps, logEq_58 τ hGenEq,
        sub_neg_eq_add]
    exact (powLeAdd hs (by omega) hat.card (hn.trans hG) hY hJA).trans hsum
end OneLePowIffForallCongrRight
open OneLePowIffForallCongrRight
end Arithmetic.submoduleMatrix.CoreNatAbs
end
end
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.NumberFieldFinrankCond_6
open APF APF.PPM.WCP MvPolynomial
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}
/-- 由hQ推出smDep的上界。 -/
theorem depBound_5 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : smDep p dep K ω γ ≤ smDep p dep K ω γ' :=
  fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h
/-- 化简后证明属于smDep。 -/
theorem depMembership_2 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : psIdl K dep) ∈ smDep p dep K ω γ := by
  have h0 : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
    simpa using powDep (p := p) (ω := ω) (γ := 0) (Q := (0 : psIdl K dep)) (zero_mem _) 0
  exact depBound_5 h h0
/-- 由mul_le_mul'推出属于M'。 -/
theorem xMemMul {M M' N N' : Submodule K (psIdl K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : psIdl K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx
/-- 由2推出乘积的上界。 -/
theorem depBound_8 {ω : ι → ℝ} (γ γ' : ℝ) :
    smDep p dep K ω γ * smDep p dep K ω γ' ≤ smDep p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => mulDep hQ hR
/-- 改写后证明属于smDep。 -/
theorem mulMemDep_2 {ω : ι → ℝ} {M : Submodule K (psIdl K dep)} {s t : ℝ} {x y : psIdl K dep}
    (hx : x ∈ M * smDep p dep K ω s) (hy : y ∈ smDep p dep K ω t) :
        x * y ∈ M * smDep p dep K ω (s + t) := by
  have := Submodule.mul_mem_mul hx hy
  rw [mul_assoc M] at this
  exact xMemMul le_rfl (depBound_8 s t) this
/-- 由xMemMul推出属于M'。 -/
theorem xMemDep {ω : ι → ℝ} {M M' : Submodule K (psIdl K dep)} {s s' : ℝ} {x : psIdl K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * smDep p dep K ω s) : x ∈ M' * smDep p dep K ω s' :=
  xMemMul hM (depBound_5 hs) hx
/-- 由mul_mem_mul推出属于smDep。 -/
theorem xMemDep_2 {ω : ι → ℝ} {M : Submodule K (psIdl K dep)} {s : ℝ} (hs : 0 ≤ s)
    {x : psIdl K dep}
    (hx : x ∈ M) : x ∈ M * smDep p dep K ω s := by
  have h := Submodule.mul_mem_mul hx (depMembership_2 (p := p) (dep := dep) (K := K) (ω := ω) hs)
  rwa [mul_one] at h
/-- 整理多项式得属于Submodule.span。 -/
theorem yMemSubm_3 {N M : Submodule K (psIdl K dep)} (hNM : N ≤ M) {v a g Y : psIdl K dep}
    {k q s b : ℝ} (hvAux : v - (1 + a * g) ∈ N * smDep p dep K 1 k) (ha : a ∈ smDep p dep K 1 1)
    (hY : Y ∈ smDep p dep K 1 q) (hMulMemDep : g * Y ∈ M * smDep p dep K 1 s) (hq : q ≤ b) (hs : s + 1 ≤ b)
    (hAddLeB : k + q ≤ b) : Y ∈ (Submodule.span K {v} ⊔ M) * smDep p dep K 1 b := by
  have e : Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y := by ring
  rw [e]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact xMemMul le_sup_left (depBound_5 hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact xMemDep le_sup_right hs (mulMemDep_2 hMulMemDep ha)
  · exact xMemDep (hNM.trans le_sup_right) hAddLeB (mulMemDep_2 hvAux hY)
end
section maximalEqLog
variable {φ R : Type} [One R] (v : R) (u : φ → R) (f : φ)
end maximalEqLog
/-- 改写后证明属于null。 -/
theorem xMemArith {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : Pt p κ (psIdl K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ}
    {U : ℕ → φ → psIdl K fun _ : ι => n} {j : ℕ}
    {x : psIdl K fun _ : ι => n} (h1 : x ∈ smDep p _ K 1 k) (h2 : x ∈ smDep p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ sm15 p K n k r ⊔ null p K n k r τ γ U j) * smDep p _
        K 1 k) :
    x ∈ null p K n k r τ γ U (j + 1) := by
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2
      ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)
/-- 由map_mono推出sm15的上界。 -/
theorem unfoldSubmLe {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ}
    (hk : k ≤ k')
    (r : Pt p κ (psIdl K fun _ : ι => n)) : sm15 p K n k r ≤ sm15 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (depBound_5 (Nat.cast_le.2 hk)))
end Arithmetic.submoduleMatrix.NumberFieldFinrankCond_6
end
end
end

/- P.M40786 -/
/- 对射影直线标号的幺幂平移取平均。 -/
section
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.Reg
open APF APF.ResGeo APF.PPM RMA
section GoodTower
variable [K : srA] {A : AGG} {d : ArakDeg A} {C : ℝ} {n C₀ : ℕ}
/-- 由线性关系推出Arithmetic.Reg.erA的上界。 -/
theorem monotoneLift {a a' c c' : ℕ} (ha : a' ≤ a) (hc : c ≤ c') : ∀ᶠ s : Sc in subIff2,
    (Arithmetic.Reg.erA s) a ≤ (Arithmetic.Reg.erA s) a' ∧ s.lam ^ c ≤ s.lam ^ c' := by
  filter_upwards [antitoneBd, lamBd2] with s h₁ h₂
  exact ⟨h₁.2.1 ha, pow_le_pow_right₀ (by linarith [h₂.1, h₂.2.1]) hc⟩
/-- 沿滤子验证SubIffFamCond_3。 -/
theorem SubIffFamCond_3.mono {j a a' c c' : ℕ} (h : SubIffFamCond_3 d n C₀ j a c) (ha : a' ≤ a)
    (hc : c ≤ c') :
    SubIffFamCond_3 d n C₀ j a' c' := by
  filter_upwards [h, monotoneLift ha hc] with s H m 𝒮 V hV hb
  obtain ⟨y, hy, hl⟩ := H 𝒮 V hV hb
  exact ⟨y, hy.mono le_rfl m.2, hl.mono m.1 m.1⟩
/-- 由线性关系推出SubIffFam4。 -/
theorem SubIffFam4.mono {C₁ : ℝ} {j a c c' : ℕ} (h : SubIffFam4 d n C₀ C₁ j a c) (hc : c ≤ c') :
    SubIffFam4 d n C₀ C₁ j a c' := by
  filter_upwards [h, monotoneLift (le_refl a) hc] with s H m 𝒮 z h₁ h₂ L hL
  obtain ⟨y, hy, hl⟩ := H 𝒮 z h₁ h₂ L hL
  exact ⟨y, hy.mono le_rfl (by linarith [m.2]), hl⟩
variable [Bd (n : ℝ)] [Bd (C₀ : ℝ)] [Bd C]
end GoodTower
end Arithmetic.Reg
end
end
end

/- P.M93672 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG APF.BinFm RMA APF.SMS.Sub APF.CSys
/-- 由多项式不等式推出ArithCond_191。 -/
theorem hsSub_2 : ArithCond_191 := by
  intro c2 A k E ℓ s u j G hk hs hus h₀ hs'
  have := Fact.mk ℓ.2
  set T := (A.pl ℓ).T
  set V : Fin (j + 1) → A.M.Sub Unit := fun i =>
      (E.rHBd ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - (i : ℕ) * k)
  set Z := T.subA ((G : ℝ) * padicValInt ℓ u)
      (A.realize ℓ ((E.rHBd ((s : ℚ), 1)).step ((E.sumR : ℝ) - j - G * k)))
  have e0 : ratIm (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) = (E.rHBd (0, 1)).step ((E.sumR : ℝ) - j) := by
    have q : atTopElim ((0 : ℤ), (1 : ℤ)) = ((0 : ℚ), 1) := by simp [atTopElim]
    have := IsCoprimeInt.evalNeEqStep E (p := ((0 : ℤ), (1 : ℤ))) (q ▸ h₀) j
    rw [q] at this
    simpa using this
  have hPadicValIntEqBy_2 : (padicValInt ℓ u : ℝ) ≤ padicValInt ℓ s := by
    have h := (padicValInt_dvd_iff (p := ℓ) (padicValInt ℓ u) s).1 ((padicValInt_dvd u).trans hus)
    exact_mod_cast h.resolve_left hs
  have term : ∀ i : Fin (j + 1), T.scale ((i : ℕ) * padicValInt ℓ s) (A.realize ℓ (V i)) ≤ Z := by
    intro i
    have hC := (A.isPurerank ℓ (V i)).1
    rcases lt_or_ge (i : ℕ) G with hi | hi
    · refine le_trans ?_ le_sup_left
      have h1 : T.scale ((i : ℕ) * padicValInt ℓ s) (A.realize ℓ (V i)) ≤ A.realize ℓ (V i) := by
        have := subNonnegLe (T := T) (mul_nonneg (Nat.cast_nonneg (i : ℕ))
            (Nat.cast_nonneg (padicValInt ℓ s))) hC.1
        rwa [sId hC.1] at this
      refine h1.trans ((A.realize ℓ).mono (L2F.anti _ ?_))
      have : ((i : ℕ) : ℝ) ≤ G := by exact_mod_cast hi.le
      have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      nlinarith
    · refine le_trans ?_ le_sup_right
      refine ((monotoneA _ hC.1 hSSIdMem).2 hC.2.1).trans (subNonnegLe ?_ hSSIdMem)
      have : (G : ℝ) ≤ (i : ℕ) := by exact_mod_cast hi
      have h0 : (0 : ℝ) ≤ padicValInt ℓ u := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
      nlinarith
  have key : (A.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1)) ≤ Z := by
    have split := IsCoprimeInt.adjugateEqOne (g := !![1, -s; 0, 1])
        (by simp [Matrix.det_fin_two]) (j + 1)
    refine (monoE _ ((A.realize ℓ).mono (c2 A k E s j hk hs'))).trans ?_
    rw [grpOver3 ℓ split, SMS.Sub.hIdL, PadicPure.ev, mat38]
    have ev : (((!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * 0 +
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * 1,
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * 0 +
        (!![1, -s; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * 1)) =
        (-s, 1) := by simp
    rw [ev, ← PadicPure.ev, grpEqUniv]
    refine PadicPure.univLeZ _ _ fun i => ?_
    rw [PadicPure.dep2, A.map_smul_eq_scale_padicValInt ℓ _ (A.isPurerank ℓ _).1.1 _ (pow_ne_zero _ (neg_ne_zero.2 hs)),
      PadicPure.padicInt2 ℓ, show padicValInt ℓ (-s) = padicValInt ℓ s by simp [padicValInt]]
    exact term i
  calc T.rel (A.realize ℓ ((E.rHBd (0, 1)).step ((E.sumR : ℝ) - j))) Z
      ≤ T.rel (A.realize ℓ (ratIm (PadicPure.ev 0 (j + 1)) (E.sections (j + 1))))
          ((A.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1))) +
        T.rel ((A.realize ℓ (E.sections (j + 1))).map (PadicPure.ev 0 (j + 1))) Z := by
        rw [e0]
        exact MSys.relBd2 _ _ _ _
    _ = A.localReal ℓ (PadicPure.ev 0 (j + 1)) (E.sections (j + 1)) := by
        rw [T.rel_eq_zero_of_le key, add_zero]
        rfl
end Arithmetic.E.ValMvP
end
end

/- P.M56371 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open scoped NNReal
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
/-- 改写后证明APF.RMA.box恒等式。 -/
theorem negAddRevEq {L : Type*} [CRL L] (u v : L2F L) : (APF.RMA.box (u.negShift) (v.negShift)) = ((APF.RMA.box (u) (v))).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2, RMA.boxMidEqL,
    L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 清分母后证明乘积的上界。 -/
theorem mulLePow_26 {W B I T N : ℝ} (hN : 0 < N)
    (h : B ^ 2 = (N * W) ^ 2 + T ^ 2 + 2 * (N * I)) :
    W * B ≤ N * W ^ 2 + I + T ^ 2 / (2 * N) := by
  have key : N * (W * B) ≤ N * (N * W ^ 2 + I + T ^ 2 / (2 * N)) := by
    have e : N * (T ^ 2 / (2 * N)) = T ^ 2 / 2 := by field_simp
    rw [mul_add, mul_add, e]
    nlinarith [sq_nonneg (N * W - B)]
  exact le_of_mul_le_mul_left key hN
/-- 由多项式不等式推出idealMvPowerSeries_3。 -/
theorem submHN_3 : idealMvPowerSeries_3 := by
  intro A d q w Θ R N m sm37 hMvPolyEq_24 hw hΘ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol : (A.pl q).intE ((A.pl q).isUnitIffEval (m • w)) = 0 := ((A.pl q).intgIdL (m • w) (m • w)).2.1
  have toSm3 : StepLog ((N : ℝ≥0) • w) 1 ((N * R : ℕ) : ℝ) := suppMonomialIff.2 (by simpa using hw.smul N)
  have mΘ : StepLog Θ 1 ((N * R : ℕ) : ℝ) :=
    (suppMonomialIff.2 hΘ).lowNegLeNeg (by exact_mod_cast Nat.le_mul_of_pos_left R hN)
  have hcol := d.scalarBd3 one_pos (sm37.smul _) hMvPolyEq_24 toSm3 mΘ q _ hvol
  have h1 := ((A.pl q).matEqDist ((N : ℝ≥0) • w) (m • w)).1
  rw [L2F.eqNeSimpEq, L2F.eqNeSimpEq, mat9, matEqPow] at h1
  have h2 := (abs_le.1 ((A.pl q).distBd13 ((APF.RMA.box ((N : ℝ≥0) • w) (Θ))) ((A.pl q).isUnitIffEval (m • w)))).2
  rw [(A.pl q).dist5, L2F.eqNeSimpEq, val3] at h2
  have h3 := (A.pl q).natAbsEqMul m 0 Θ ((A.pl q).isUnitIffEval (m • w))
  rw [L2F.natAbsEqX] at h3
  have hsq := powEqMat ((N : ℝ≥0) • w.negShift) Θ.negShift
  rw [← L2F.eqNeSimpEq, negAddRevEq, L2F.eqNeSimpEq, val3, mat4] at hsq
  simp only [NNReal.coe_natCast] at h1 hsq
  have hMatrixEq_28 := mulLePow_26 (W := radius w.negShift) (B := radius ((APF.RMA.box ((N : ℝ≥0) • w) (Θ))).negShift)
      (I := cPair w.negShift Θ.negShift)
    (T := radius Θ.negShift) hN' hsq
  unfold contEqFderiv
  rw [h3, L2F.eqNeSimpEq, L2F.eqNeSimpEq, mat9]
  have hm : (0 : ℝ) ≤ m := m.2
  have hb : (A.pl q).b Θ ((A.pl q).isUnitIffEval (m • w)) ≤ A.scalarIm q ((N : ℝ≥0) • w) Θ
      + m * radius w.negShift * radius ((APF.RMA.box ((N : ℝ≥0) • w) (Θ))).negShift - N * m * radius w.negShift ^ 2 := by
    nlinarith
  have hm2Aux := mul_le_mul_of_nonneg_left hMatrixEq_28 (mul_nonneg hm hm)
  have := mul_le_mul_of_nonneg_left hb hm
  have e : (m : ℝ) * (m * radius Θ.negShift ^ 2 / (2 * N)) = m * m * (radius Θ.negShift ^ 2 / (2 * N)) := by ring
  rw [mul_add, e]
  linarith
end Arithmetic.E.ValMvP
end
end

/- P.M08191 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
section appAux_7
variable {T : CSys} {Γ : Type} [Group Γ] (a : T.Action Γ) (g : Γ)
/-- 逐点验证T.limTop2恒等式。 -/
theorem appEq_56 {S n : T.Sub Unit} (hS : S ∈ T.C Unit) (hn : n ∈ T.C Unit) :
    T.limTop2 (a.app g S) (a.app g n) = T.limTop2 S n := by
  unfold CSys.limTop2
  congr 1
  funext φ
  simp only [SMS.Sub.nId]
  have hp : T.scale (-φ) S ∈ T.C Unit := T.scaleC _ _ hS
  have hi : n ⊓ T.scale (-φ) S ∈ T.C Unit := (T.C Unit).inf_mem hn hp
  rw [← a.scale g (-φ) S hS, ← a.degLeN g hn hp]
  unfold CSys.comapNe
  rw [a.rel g _ hi _ hS, a.rel g _ hS _ hi]
/-- 用归纳法证明s.sup恒等式。 -/
theorem supEqApp {α : Type} (s : Finset α) (f : α → T.Sub Unit) (hf : ∀ i, f i ∈ T.C Unit) :
    s.sup (fun i => a.app g (f i)) = a.app g (s.sup f) ∧ s.sup f ∈ T.C Unit := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sup_empty]
    exact ⟨(a.numEqOne g).symm, T.bot_mem' Unit⟩
  | insert i s _ ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih.1, a.sup g _ (hf i) _ ih.2]
    exact ⟨rfl, (T.C Unit).sup_mem (hf i) ih.2⟩
end appAux_7
/-- 由A.isPurerank推出属于A.pl。 -/
theorem grpOverMembership_4 (A : AGG) (q : Nat.Primes) (S : A.M.Sub Unit) : A.realize q S ∈ (A.pl q).T.C Unit :=
  (A.isPurerank q S).1.1
/-- 改写后证明A.grpPrimes恒等式。 -/
theorem unfoldAppEqEq_2 (A : AGG) (q : Nat.Primes) (g : renamingGroup MAI) (n : A.X q) (S : A.M.Sub Unit) :
    A.grpPrimes q (cardPos2 A g S) (g • n) = A.grpPrimes q S n := by
  unfold AGG.grpPrimes cardPos2
  rw [← A.localAct_realize q g Unit S]
  exact appEq_56 (A.localAct q) g (grpOverMembership_4 A q S) ((A.pl q).T.L_le_C Unit n.pt.2)
/-- 逐点验证A.scalarIm恒等式。 -/
theorem scalarColumnImageEq_13 (A : AGG) (q : Nat.Primes) (g : renamingGroup MAI) (y z : A.M.F) :
    A.scalarIm q (A.toGsGeo.actFil g y) (A.toGsGeo.actFil g z) = A.scalarIm q y z := by
  unfold AGG.scalarIm
  refine congrArg (fun f : ℝ → ℝ => ∫ x, f x) ?_
  funext c
  refine congrArg ENNReal.toReal (iInf_congr fun s => ?_)
  rw [← A.toGsGeo.sgAbsEq2]
  simp only [GsGeo.stepEqAct, ← map_inf, ← A.localAct_realize q g Unit]
  have h := supEqApp (A.localAct q) g s (fun a => A.realize q (y.step a ⊓ z.step (c - a))) fun a =>
      grpOverMembership_4 A q _
  rw [h.1, (A.localAct q).rel g _ (grpOverMembership_4 A q _) _ h.2]
/-- 改写后证明LieCastCond。 -/
theorem unfoldAct : LieCastCond := by
  intro A d q g n
  refine ⟨fun S => unfoldAppEqEq_2 A q g n S, fun S hS => ?_, fun y hy => ?_, fun y z =>
      scalarColumnImageEq_13 A q g y z⟩
  · unfold poly2
    rw [unfoldAppEqEq_2, cardPos2, d.act g S hS]
  · unfold logAux_2
    rw [d.actAbsEq g hy, (A.placeEq q g y y n).2]
end Arithmetic.E.ValMvP
end
end

/- P.M94761 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace Arithmetic.E.BoundCond
open APF
/-- 用外延性验证乘积恒等式。 -/
private theorem stepEq_35 {L : Type*} [CRL L] {y : L2F L} {d t : ℝ} (pos : 0 < t)
    (law : y.rankMes = ProbabilityTheory.gaussianReal 0 (d ^ 2).toNNReal) (c : ℝ) :
    val (y.step (c * t)) = gsReal (d / t) c := by
  have scale := ProbabilityTheory.gaussianReal_map_const_mul (μ := 0) (v := 1) d
  rw [mul_zero, mul_one, ← Real.toNNReal_of_nonneg (sq_nonneg d)] at scale
  rw [← L2F.rankstep, law, ← scale, map_measureReal_apply (by fun_prop) measurableSet_Ici,
      gsReal]
  congr 1
  ext a
  simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_mul_eq_mul_div, le_div_iff₀ pos]
open APF.RLat
/-- 改写后证明cardOnePt。 -/
theorem lawSqrt : cardOnePt := by
  intro L _ y v _ law c
  have hsq : ((Real.sqrt (v : ℝ)) ^ 2).toNNReal = v := by
    rw [Real.sq_sqrt (NNReal.coe_nonneg v), Real.toNNReal_coe]
  have h := stepEq_35 (y := y) (d := Real.sqrt v) (t := 1) one_pos
    (by rw [hsq]; exact law) c
  rwa [mul_one, div_one] at h
/-- 由线性关系推出该结论。 -/
theorem lawSqrt_2 : SubringSublatticeSubCond := by
  intro hT hV L _ x w v e r b hvAux hr law hd
  have hsvCore : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hvAux)
  have hvalAux := hV L w v hvAux law
  have e1 : Real.sqrt (2 * Real.pi * v) = Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul (NNReal.coe_nonneg v)]
  have completionE : ∀ a : ℝ, rel (w.step (a - r)) (w.step a) ≤ r / Real.sqrt (2 * Real.pi * v) := by
    intro a
    have le : w.step a ≤ w.step (a - r) := w.anti (by linarith)
    rw [rel, inf_eq_right.2 le, hvalAux, hvalAux, e1]
    have h := hT (Real.sqrt v) (a - r) a hsvCore
    rw [show a - r - a = -r by ring, abs_neg, abs_of_pos hr] at h
    exact (le_abs_self _).trans h
  have traceBound_2 : ∀ (p q : L2F L) (a : ℝ), dist p q ≤ e → rel (p.step a) (q.step (a - r)) ≤
      (e / r) ^ 2 := by
    intro p q a h
    have c := L2F.relLeDist p q a hr
    have h0 : 0 ≤ dist p q := dist_nonneg
    have h2 : dist p q ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ h0 h 2
    rw [div_pow, le_div_iff₀ (by positivity)]
    linarith
  have h1 : rel (x.step b) (w.step b) ≤ (e / r) ^ 2 + r / Real.sqrt (2 * Real.pi * v) :=
    (relBd2 _ (w.step (b - r)) _).trans (add_le_add (traceBound_2 x w b hd) (completionE b))
  have h2 : rel (w.step b) (x.step b) ≤ (e / r) ^ 2 + r / Real.sqrt (2 * Real.pi * v) := by
    have t := relBd2 (w.step b) (w.step (b + r)) (x.step b)
    have c2 := traceBound_2 w x (b + r) (by rwa [dist_comm])
    have g2 := completionE (b + r)
    rw [add_sub_cancel_right] at c2 g2
    linarith
  rw [rel2, mul_div_assoc]
  linarith
end Arithmetic.E.BoundCond
end
end

/- P.M19531 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Arithmetic.E.BoundCond
/-- 逐步推得gaussianReal的上界。 -/
private theorem gaussianRealLeENNReal (a a' : ℝ) :
    gaussianReal 0 1 (Ico a a') ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
  rw [gaussianReal_apply 0 one_ne_zero]
  calc ∫⁻ x in Ico a a', gaussianPDF 0 1 x
      ≤ ∫⁻ _ in Ico a a', ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ := by
        refine lintegral_mono fun x => ?_
        simp only [gaussianPDF]
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
        refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
        rw [neg_div]
        exact neg_nonpos.2 (by positivity)
    _ = ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * (a' - a)) := by
        rw [setLIntegral_const, Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity)]
/-- 用外延性验证差的上界。 -/
private theorem sqrtIci (d b b' : ℝ) (hd : 0 < d) (h : b ≤ b') :
    |APF.gsReal d b - APF.gsReal d b'| ≤ (b' - b) / (d * Real.sqrt (2 * Real.pi)) := by
  have hsetAux : ∀ c : ℝ, {z : ℝ | c ≤ d * z} = Ici (c / d) := fun c => by
    ext z
    simp only [Set.mem_setOf_eq, Set.mem_Ici, div_le_iff₀ hd, mul_comm z d]
  have hbdAux : b / d ≤ b' / d := div_le_div_of_nonneg_right h hd.le
  have split : gaussianReal 0 1 (Ici (b / d)) =
      gaussianReal 0 1 (Ico (b / d) (b' / d)) + gaussianReal 0 1 (Ici (b' / d)) := by
    rw [← Set.Ico_union_Ici_eq_Ici hbdAux]
    exact measure_union (Set.disjoint_left.2 fun z h1 h2 => (not_le.2 h1.2) h2) measurableSet_Ici
  have e : APF.gsReal d b - APF.gsReal d b' =
      (gaussianReal 0 1 (Ico (b / d) (b' / d))).toReal := by
    simp only [APF.gsReal, hsetAux, measureReal_def, split]
    rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    ring
  have hs : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hnn : 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (b' / d - b / d) :=
    mul_nonneg (inv_nonneg.2 hs.le) (sub_nonneg.2 hbdAux)
  rw [e, abs_of_nonneg ENNReal.toReal_nonneg]
  refine (ENNReal.toReal_le_of_le_ofReal hnn (gaussianRealLeENNReal _ _)).trans (le_of_eq ?_)
  field_simp
/-- 改写后证明该结论。 -/
theorem leTotalAbsSubComm : NumberFieldMvPolyCond_2 := by
  intro d b b' hd
  rcases le_total b b' with h | h
  · rw [abs_sub_comm b b', abs_of_nonneg (sub_nonneg.2 h)]
    exact sqrtIci d b b' hd h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
    exact sqrtIci d b' b hd h
end Arithmetic.E.BoundCond
end
end

/- P.M99827 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BoundCond
open APF APF.Ultralimits APF.PPM RMA RLat
/-- 要求所需的B存在。 -/
def sr28 : Prop := ∀ (A : AGG) (d : ArakDeg A) (α : Type) (f : α → A.M.Sub Unit) (D η : ℝ)
    (x : sm6 α),
  x.ForAllA (fun a => A.StepGen (f a) ∧ -D ≤ d.deg (f a)) → 0 < η →
  ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤ submAux_177 x * (4 + submAux_177 x * (D + 4)) / (η * Real.log 2) ∧
    ∀ P, P ∉ B → ∀ V : α → (A.res P).M.Sub Unit,
      rkDist (A.red P (x.eval f)) (x.eval V) ≤ submAux_183 (fun a => rkDist (A.red P (f a)) (V a)) x + submAux_177 x * η
/-- 由hx推出sr28。 -/
theorem expPeriod (r2 : R2Core) (prodEqMul : AlgebraicNumbersIsCMCond) : sr28 := by
  intro A d α f D η x hx hη
  obtain ⟨B, hB, hP⟩ := prodEqMul A d α f D η x hx hη
  exact ⟨B, hB, fun P logHt8 V => (r2 A d P α f V x (sm6.ForAllA.mono (fun _ h => h.1) hx)).trans
    (add_le_add le_rfl (hP P logHt8))⟩
end Arithmetic.E.BoundCond
end
end
end

/- P.M39876 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.BoundCond
open APF APF.Ultralimits APF.PPM RMA RLat
open APF.Ultralimits.IndepH (valEqZero7)
/-- 整理多项式得对数恒等式。 -/
private theorem logEq_13 (m : ℕ) (φ r : ℝ) :
    Real.log m * φ * r = ∑ ℓ ∈ valEqZero7 m, Real.log ℓ * (φ * m.factorization ℓ * r) := by
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors)
      (fun p : ℕ => Real.log p * (φ * m.factorization p * r))
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine Eq.trans ?_ e.symm
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun p _ => by ring
/-- 由sum_le_sum推出属于Real.log。 -/
private theorem infLeC {s : Finset Nat.Primes} {f f' : Nat.Primes → ℝ} (h : ∀ ℓ, f ℓ ≤ f' ℓ) :
    ∑ ℓ ∈ s, Real.log ℓ * f ℓ ≤ ∑ ℓ ∈ s, Real.log ℓ * f' ℓ :=
  Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h ℓ) (Real.log_natCast_nonneg _)
/-- 由mul_nonneg推出乘积非负。 -/
private theorem factorizationNonneg {m : ℕ} {φ : ℝ} (hφ : 0 ≤ φ) (ℓ : Nat.Primes) : 0 ≤
    φ * m.factorization ℓ :=
  mul_nonneg hφ (Nat.cast_nonneg _)
/-- 改写后证明E1Core。 -/
theorem unfoldLogRel : E1Core := by
  intro A m φ U U' hφ
  refine ⟨?_, ?_⟩
  · unfold logRel
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  · rw [logEq_13]
    unfold logRel
    exact infLeC fun ℓ => AddNeTopLeAdd.relBd20 ℓ (factorizationNonneg hφ ℓ) U U'
/-- 化简后证明EuPl。 -/
theorem logRelSumAddDistrib : EuPl := by
  intro A m φ U U' hGt_10 hφ
  simp only [logRel, ← Finset.sum_add_distrib, ← mul_add]
  exact infLeC fun ℓ => AddNeTopLeAdd.addBd55 ℓ (factorizationNonneg hφ ℓ) U U' hGt_10
end Arithmetic.E.BoundCond
end
end
end

/- P.M63555 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG APF.BinFm RMA APF.SMS.Sub
/-- 用外延性验证C2Core。 -/
theorem matrixDet_16 : C2Core := by
  intro A k E s j hk hs
  set g : Matrix (Fin 2) (Fin 2) ℚ := matZ ℚ !![1, -s; 0, 1] with hg
  have det : g.det ≠ 0 := by simp [hg, matZ, Matrix.det_fin_two]
  have pt : oneMat g = ((s : ℚ), 1) := by simp [hg, matZ, oneMat]
  have idx : E.sectionAt ((E.sumR : ℝ) - j) = j + 1 := by
    rw [Data.sectionAt, show ((E.sumR : ℝ) - j : ℝ) =
        ((E.sumR - j : ℤ) : ℝ) by push_cast; rfl, Int.ceil_intCast]
    omega
  have suppIdeal := sm28.stepBd8 E.toData hk det (pt ▸ hs) ((E.sumR : ℝ) - j) (j + 1)
  rw [pt, E.stepVarEq hs, show E.saturatedFil.step ((E.sumR : ℝ) - j) =
      E.saturatedHull (j + 1) from congrArg E.saturatedHull idx] at suppIdeal
  have one : trunc ℚ (j + 1) (j + 1) = 1 := by
    ext a b
    simp [trunc, Matrix.one_apply, Fin.ext_iff]
  have low : (E.sections (j + 1)).comap (symMat g (j + 1)) ≤ (E.saturatedHull (j + 1)).suppIdeal g (j + 1) :=
    le_iSup_of_le (j + 1) (by rw [one, SMS.Sub.matEqS]; exact monotoneSetoid _ (E.leMonotoneLe le_rfl))
  have unit := (matNeZero2 det (j + 1)).isUnit
  rw [ratIm, IsCoprimeInt.castRHEq2, ← hg]
  have back : E.sections (j + 1) = ((E.sections (j + 1)).comap (symMat g (j + 1))).map
      (symMat g (j + 1)) := by
    rw [comapSmE (Matrix.mul_nonsing_inv _ unit) (Matrix.nonsing_inv_mul _ unit), comapEqV,
      Matrix.mul_nonsing_inv _ unit, comapIffVal4]
  refine back.le.trans (monoE _ ((low.trans suppIdeal).trans (subTopUniqueLe fun i => L2F.anti _ ?_)))
  have : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith
end Arithmetic.E.ValMvP
end
end

/- P.M71543 -/
/- 估计群作用下局部次数与相对秩的变化。 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.E.ValMvP
open APF APF.AGG RMA
/-- 改写后证明T.subA恒等式。 -/
theorem appEq_62 {T : CSys} {Γ : Type} [Group Γ] (a : T.Action Γ) (g : Γ) (φ : ℝ) {S : T.Sub Unit}
    (hS : S ∈ T.C Unit) : T.subA φ (a.app g S) = a.app g (T.subA φ S) := by
  unfold CSys.subA
  rw [a.sup g _ hS _ (T.scaleC _ _ CSys.hSSIdMem), a.app8]
/-- 改写后证明relOver5恒等式。 -/
theorem cardPosEq_3 (A : AGG) (ℓ : Nat.Primes) (g : renamingGroup MAI) (φ : ℝ) (U U' : A.M.Sub Unit) :
    AddNeTopLeAdd.relOver5 ℓ φ (cardPos2 A g U) (cardPos2 A g U') = AddNeTopLeAdd.relOver5 ℓ φ U U' := by
  have hU : A.realize ℓ U ∈ (A.pl ℓ).T.C Unit := (A.isPurerank ℓ U).1.1
  have hU' : A.realize ℓ U' ∈ (A.pl ℓ).T.C Unit := (A.isPurerank ℓ U').1.1
  have hW : (A.pl ℓ).T.subA φ (A.realize ℓ U') ∈ (A.pl ℓ).T.C Unit := by
    unfold CSys.subA
    exact ((A.pl ℓ).T.C Unit).sup_mem hU' ((A.pl ℓ).T.scaleC _ _ CSys.hSSIdMem)
  unfold AddNeTopLeAdd.relOver5 cardPos2
  rw [← A.localAct_realize ℓ g Unit U, ← A.localAct_realize ℓ g Unit U', appEq_62 (A.localAct ℓ) g φ hU',
    (A.localAct ℓ).rel g _ hU _ hW]
/-- 改写后证明SubgroupEquivSubCond。 -/
theorem unfoldBoundCond : SubgroupEquivSubCond := by
  intro A g m φ U U'
  unfold BoundCond.logRel
  exact Finset.sum_congr rfl fun ℓ _ => by rw [cardPosEq_3]
end Arithmetic.E.ValMvP
end
end

/- P.M81235 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
variable {T : Arithmetic.FinRules} {s : UFRep} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ}
/-- 化简后证明L.ixA非正。 -/
private theorem RelativeAr.valueNonpos_33 (L : RelativeAr T s m dp w ε) {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules)
    {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) {S S' : L.𝔏} (h : S ≤ S') : L.ixA r f S S' ≤ 0 := by
  have h0 : RLat.rel S S' = 0 := by simp [RLat.rel, inf_eq_left.mpr h]
  simpa [h0] using L.finBd2 r hr f hf S S'
/-- 由多项式不等式推出该结论。 -/
theorem eqZeroOrPosAbsurd_2 : ArithOrderReductionHypotheses_8 := by
  intro hIntegrableOnEqBy _ boundedDegreeGBound argumentAux_2 atomAux_2 atomAux_3 ihxAux_4 T s m dp w ε L hH hε hw r hr f hf
  have hm : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · have h' := hH.subsetAdjoinInlMem
      simp [h] at h'
      exact absurd h' (by norm_num)
    · exact h
  have hOneEq_26 : 7 * m ^ 2 ≤ w := by nlinarith
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by nlinarith)
  set M : sm6 (RelativeAt T) := G.UFRep.M T.dep s (V := Pt T)
  set O : sm6 (RelativeAt T) := G.UFRep.psIdl T.dep s (V := Pt T)
  set Y : sm6 (RelativeAt T) := .atom (G.UFRep.opTgt T.dep s ((r.z, true) : Pt T) {f.ϖ} r.θ)
  set Y' : sm6 (RelativeAt T) := .atom (G.UFRep.opTgt T.dep s (0 : Pt T) {f.ϖ} (f.g + r.θ))
  have hAZ : ((M ⊓ Y) ⊔ O).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T (some r.z) a) :=
    boundedDegreeGBound T s m hH r.z {f.ϖ} r.θ ((ihxAux_4 T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.2
  have hAO : ((M ⊓ Y') ⊔ O).ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T none a) :=
    argumentAux_2 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨((atomAux_3 T hH.wf r hr).2 f hf).2, hH.wf.zero⟩
  have sZ : saMvP2 (M ⊓ Y) + saMvP2 O ≤ w := by
    have h : saMvP2 (M ⊓ Y) + saMvP2 O ≤ 7 * m ^ 2 * 1 := atomAux_2 T s m hH true (.atom (.t r.z {f.ϖ} r.θ))
    linarith
  have overSpec_2 : saMvP2 M + saMvP2 Y' ≤ w := by
    have h : saMvP2 M + saMvP2 Y' + saMvP2 O ≤ 7 * m ^ 2 * 1 :=
      atomAux_2 T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    linarith
  have cardBound_14 := hIntegrableOnEqBy T s m dp w ε L hε (some r.z) (M ⊓ Y) O hAZ.1 hAZ.2 sZ
  have cardBound_43 := hIntegrableOnEqBy T s m dp w ε L hε none M Y' hAO.1.1 hAO.1.2 overSpec_2
  have con : L.ixA r f (Y.eval L.val) (Y'.eval L.val) ≤ ε := L.con r hr f hf
  have split := L.valLeAdd2 r hr f hf (M ⊓ Y) O (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have meet := L.valLeAdd r hr f hf M Y' (M.eval L.val ⊓ Y.eval L.val)
  have submMemSupRightMem := L.addBd25 r hr f hf (M.eval L.val ⊓ Y.eval L.val) (M.eval L.val ⊓ Y'.eval L.val)
    (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have mulEqZero_8 := L.addBd25 r hr f hf (M.eval L.val ⊓ Y.eval L.val) (Y.eval L.val) (Y'.eval L.val)
  have h1 := L.valueNonpos_33 hr hf
    (le_sup_right : O.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h2 := L.valueNonpos_33 hr hf
    (le_sup_left : M.eval L.val ⊓ Y'.eval L.val ≤ M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val)
  have h3 := L.valueNonpos_33 hr hf (inf_le_left : M.eval L.val ⊓ Y.eval L.val ≤ M.eval L.val)
  have h4 := L.valueNonpos_33 hr hf (inf_le_right : M.eval L.val ⊓ Y.eval L.val ≤ Y.eval L.val)
  simp only [sm6.eval20, sm6.eval23] at cardBound_14 cardBound_43 split meet
  have hLeTransEq_51 : ε ≤ w * ε := by nlinarith
  show L.ixA r f (M.eval L.val ⊓ Y.eval L.val ⊔ O.eval L.val) (M.eval L.val ⊓ Y'.eval L.val ⊔ O.eval L.val) ≤ 7 * w * ε
  linarith
end Arithmetic.E.AtomRulesTh
end
end

/- P.M85996 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
section DyadSample
variable {α β : Type}
/-- 由定义得交恒等式。 -/
theorem arithEq_9 (g : α → β) (x y : sm6 α) : (x ⊓ y).map g = x.map g ⊓ y.map g := rfl
/-- 由定义得并恒等式。 -/
theorem arithEq_6 (g : α → β) (x y : sm6 α) : (x ⊔ y).map g = x.map g ⊔ y.map g := rfl
/-- 由定义得sm6.atom恒等式。 -/
theorem submEq_99 (g : α → β) (a : α) : (sm6.atom a).map g = sm6.atom (g a) := rfl
/-- 用归纳法证明sm6.sm118恒等式。 -/
theorem submEq_71 (g : α → β) (x₀ : sm6 α) (l : List (sm6 α)) :
    (sm6.sm118 x₀ l).map g = sm6.sm118 (x₀.map g) (l.map (sm6.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sm6.inf (y.map g)) ih
/-- 用归纳法证明sm6.sm45恒等式。 -/
theorem submEq_66 (g : α → β) (x₀ : sm6 α) (l : List (sm6 α)) :
    (sm6.sm45 x₀ l).map g = sm6.sm45 (x₀.map g) (l.map (sm6.map g)) := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (sm6.sup (y.map g)) ih
/-- 由sm6.accCardE推出x.accCard恒等式。 -/
theorem accCardEq_4 {γ : Type} (g : α → sm6 β) (h : β → γ) (x : sm6 α) :
    (x.accCard g).map h = x.accCard fun a => (g a).map h :=
  sm6.accCardE _ _ _
end DyadSample
section UFRep
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (s : UFRep) {V V' : Type} [Zero V] [Zero V']
  (f : V → V') (hf : f 0 = 0)
include hf
/-- 改写后证明a.map恒等式。 -/
theorem depEq_52 (a : G.DepTight dep V) (ha : a.y = 0) :
    a.map f = (⟨0, a.s, a.t, a.β⟩ : G.DepTight dep V') := by
  unfold G.DepTight.map
  rw [ha, hf]
/-- 逐点验证G.UFRep.M恒等式。 -/
theorem depAux_65 : (G.UFRep.M dep s (V := V)).map (G.DepTight.map f) = G.UFRep.M dep s (V := V') := by
  have hDepEq_5 : ∀ b, (G.UFRep.dep7 dep s b : sm6 (G.DepTight dep V)).map (G.DepTight.map f) = G.UFRep.dep7 dep s b := fun b =>
    congrArg₂ sm6.inf (congrArg sm6.atom (depEq_52 f hf _ rfl))
      (congrArg sm6.atom (depEq_52 f hf _ rfl))
  unfold G.UFRep.M
  generalize (Finset.univ : Finset (G.InrD dep)).toList = L
  cases L with
  | nil => exact congrArg sm6.atom (depEq_52 f hf _ rfl)
  | cons b l =>
    rw [submEq_71, hDepEq_5, List.map_map, show (sm6.map (G.DepTight.map f) ∘ G.UFRep.dep7 dep s) = G.UFRep.dep7 dep s from
      funext hDepEq_5]
/-- 改写后证明G.UFRep.psIdl恒等式。 -/
theorem depAux_73 : (G.UFRep.psIdl dep s (V := V)).map (G.DepTight.map f) = G.UFRep.psIdl dep s (V := V') := by
  unfold G.UFRep.psIdl
  rw [arithEq_9, depAux_65 s f hf, submEq_66, List.map_map, submEq_99, depEq_52 f hf _ rfl]
  congr 2
  refine List.map_congr_left fun b _ => ?_
  exact congrArg sm6.atom (depEq_52 f hf _ rfl)
/-- 改写后证明G.UFRep.S恒等式。 -/
theorem depEq_43 {W : Type} (g : W → V) (a : Arithmetic.IhCases ι W) :
    (G.UFRep.S dep s (G.ptA g a)).map (G.DepTight.map f) = G.UFRep.S dep s (G.ptA (f ∘ g) a) := by
  cases a with
  | t z U θ =>
    simp only [G.ptA, G.UFRep.S]
    rw [arithEq_6, arithEq_9, depAux_65 s f hf, depAux_73 s f hf, submEq_99]
    rfl
  | c ω γ =>
    simp only [G.ptA, G.UFRep.S]
    rw [arithEq_6, arithEq_9, depAux_65 s f hf, depAux_73 s f hf, submEq_99, depEq_52 f hf _ rfl]
    rfl
end UFRep
end Arithmetic.E.AtomRulesTh
end
end

/- P.M75054 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
/-- 用归纳法证明该结论。 -/
theorem atomSup : ArithRelativeInequalityAt := by
  intro T s m dp w ε L v x hx hw
  induction x with
  | atom a =>
    have h := L.valuationPrimesMulVecLin v a hx.1 hx.2
    show -((3 * ((1 : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (L.val a)
    push_cast
    linarith
  | sup x y ih ih' =>
    have hxy : x.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) ∧ y.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) := hx
    have hw' : saMvP2 x + saMvP2 y ≤ w := hw
    have hok : (sm6.inf x y).ForAllA (RelativeAt.SrLam T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.ForAllA (RelativeAt.SrLam T m) ∧ y.ForAllA (RelativeAt.SrLam T m))
    have ht : L.Ψ v (x.eval L.val ⊓ y.eval L.val) ≤ ε := L.top v (sm6.inf x y) hok hw'
    have hs := L.fromColsBound v x y
    have inl59 := L.hEvalNonneg x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((saMvP2 x + saMvP2 y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊔ y.eval L.val)
    push_cast
    linarith
  | inf x y ih ih' =>
    have hxy : x.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) ∧ y.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) := hx
    have hw' : saMvP2 x + saMvP2 y ≤ w := hw
    have hok : (sm6.sup x y).ForAllA (RelativeAt.SrLam T m) :=
      (⟨hxy.1.mono fun _ h => h.1, hxy.2.mono fun _ h => h.1⟩ :
        x.ForAllA (RelativeAt.SrLam T m) ∧ y.ForAllA (RelativeAt.SrLam T m))
    have ht : L.Ψ v (x.eval L.val ⊔ y.eval L.val) ≤ ε := L.top v (sm6.sup x y) hok hw'
    have hs := L.fromColsBound v x y
    have inl59 := L.hEvalNonneg x y
    have hx' := ih hxy.1 (by omega)
    have hy' := ih' hxy.2 (by omega)
    show -((3 * ((saMvP2 x + saMvP2 y : ℕ) : ℝ) - 2) * ε) ≤ L.Ψ v (x.eval L.val ⊓ y.eval L.val)
    push_cast
    linarith
/-- 由多项式不等式推出ArithCond_169。 -/
theorem hxSubm : ArithCond_169 := by
  intro hT T s m dp w ε L hε v x x' hx hx' hw
  have hok : ∀ y : sm6 (RelativeAt T), y.ForAllA (fun a => RelativeAt.SrLam T m a ∧ RelativeAt.relativeAt2 T v a) → y.ForAllA (RelativeAt.SrLam T m) :=
    fun y hy => hy.mono fun _ h => h.1
  have hsup : L.Ψ v (x.eval L.val ⊔ x'.eval L.val) ≤ ε :=
    L.top v (sm6.sup x x') (⟨hok x hx, hok x' hx'⟩ : x.ForAllA (RelativeAt.SrLam T m) ∧ x'.ForAllA (RelativeAt.SrLam T m)) hw
  have hinf : L.Ψ v (x.eval L.val ⊓ x'.eval L.val) ≤ ε :=
    L.top v (sm6.inf x x') (⟨hok x hx, hok x' hx'⟩ : x.ForAllA (RelativeAt.SrLam T m) ∧ x'.ForAllA (RelativeAt.SrLam T m)) hw
  have hs := L.fromColsBound v x x'
  have h1 := hT T s m dp w ε L v x hx (by omega)
  have h2 := hT T s m dp w ε L v x' hx' (by omega)
  have hcast : ((saMvP2 x : ℝ) + (saMvP2 x' : ℝ)) * ε ≤ (w : ℝ) * ε :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hε
  nlinarith
end Arithmetic.E.AtomRulesTh.WinWt
end

/- P.M92978 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6 UFRep)
/-- 改写后证明求值的上界。 -/
theorem depAux_119 (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏) :
    (G.UFRep.psIdl T.dep s (V := Pt T)).eval val ≤ (G.UFRep.M T.dep s (V := Pt T)).eval val := by
  rw [G.UFRep.psIdl, sm6.eval20]
  exact inf_le_left
/-- 改写后证明求值的上界。 -/
theorem depBound_26 (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏)
    (a : Arithmetic.IhCases T.ι (Pt T)) :
    (G.UFRep.S T.dep s a).eval val ≤ (G.UFRep.M T.dep s (V := Pt T)).eval val := by
  cases a <;>
  · rw [G.UFRep.S, sm6.eval23, sm6.eval20]
    exact sup_le inf_le_left (depAux_119 T s val)
/-- 用归纳法证明ArithLatticeCond_3。 -/
theorem submEvalEq : ArithLatticeCond_3 := by
  intro T s 𝔏 _ val b x
  rw [up, sm6.evalId8]
  induction x with
  | atom a => exact depBound_26 T s val _
  | sup x y ih ih' => exact sup_le ih ih'
  | inf x y ih _ => exact inf_le_left.trans ih
/-- 改写后证明求值的上界。 -/
theorem depAux_97 (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏)
    (β : G.InrD T.dep) :
    (G.UFRep.dep7 T.dep s β (V := Pt T)).eval val ≤ val ⟨(0 : Pt T), 0, Pi.single β 1, 0⟩ := by
  rw [G.UFRep.dep7, sm6.eval20, sm6.atomE, sm6.atomE]
  exact inf_le_right
/-- 改写后证明ArithLatticeCond。 -/
theorem univDep : ArithLatticeCond := by
  intro T s 𝔏 _ val β
  have hβ : β ∈ (Finset.univ : Finset (G.InrD T.dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  unfold G.UFRep.M
  split
  · next h =>
    rw [h] at hβ
    exact absurd hβ List.not_mem_nil
  · next β₀ l h =>
    rw [h] at hβ
    have hle := (sm6.smIffEval2 val).1
      (le_refl ((sm6.sm118 (G.UFRep.dep7 T.dep s β₀ (V := Pt T)) (l.map (G.UFRep.dep7 T.dep s))).eval val))
    rcases List.mem_cons.1 hβ with rfl | hm
    · exact hle.1.trans (depAux_97 T s val _)
    · exact (hle.2 _ (List.mem_map_of_mem hm)).trans (depAux_97 T s val _)
end Arithmetic.E.AtomRulesTh.WinWt
end
end

/- P.M85664 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
namespace Arithmetic.E.AtomRulesTh
open APF
/-- 用反证法证明PrimeCond_15。 -/
theorem primeCond : PrimeCond_15 := by
  intro q J hq hJA hle
  by_contra hNeA
  have h0 : J = 0 := le_antisymm (not_lt.mp hNeA) hJA
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  rw [h0] at hle
  have h3 : (2:ℝ) * (0:ℝ) ^ 10 = 0 := by norm_num
  linarith
/-- 用归纳法证明SumCond。 -/
theorem sumCond : SumCond := by
  intro α pl c k b hlen hb hc
  induction pl generalizing k with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact ⟨le_refl 0, mul_nonneg (Nat.cast_nonneg _) hb⟩
  | cons a t ih =>
    cases k with
    | zero => simp at hlen
    | succ k' =>
      have hlen' : t.length ≤ k' := by simp at hlen; omega
      have ih' := ih k' hlen' (fun f hf => hc f (List.mem_cons_of_mem _ hf))
      have ha := hc a (by simp)
      simp only [List.map_cons, List.sum_cons]
      push_cast
      constructor <;> nlinarith [ih'.1, ih'.2, ha.1, ha.2]
end Arithmetic.E.AtomRulesTh
end

/- P.M63969 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh.WinWt
open APF
open APF.PPM (sm6 UFRep)
/-- 化简后证明求值的上界。 -/
theorem evalLeSubm (T : Arithmetic.FinRules) (s : UFRep) {𝔏 : Type} [Lattice 𝔏] (val : RelativeAt T → 𝔏)
    (b : Bool) (x₀ : sm6 (Arithmetic.IhCases T.ι T.V)) (l : List (sm6 (Arithmetic.IhCases T.ι T.V))) :
    (up T s b x₀).eval val ≤ (up T s b (sm6.sm45 x₀ l)).eval val ∧
      ∀ x ∈ l, (up T s b x).eval val ≤ (up T s b (sm6.sm45 x₀ l)).eval val := by
  simp only [up, sm6.evalId8]
  exact (sm6.smIffEval _).1 (le_refl _)
/-- 由定义得ArithLatticeCond_2。 -/
theorem atomMemMap : ArithLatticeCond_2 := by
  intro T s 𝔏 _ val r
  obtain ⟨h₀, hl⟩ := evalLeSubm T s val false (.atom (.c r.ω r.γ))
    (r.pl.map fun f => f.P ⊓ .atom (.t T.o {f.ϖ} (f.g + r.θ)))
  refine ⟨h₀, fun f hf => ?_⟩
  exact hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)
end Arithmetic.E.AtomRulesTh.WinWt
end
end

/- P.M43995 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
noncomputable section
namespace Arithmetic.E.AtomRulesTh
open APF
open APF.PPM (sm6 UFRep)
open APF.PPM.WittGeo (saMvP2)
/-- 化简后证明RLat.rel为零。 -/
private theorem relEqZero_4 {𝔏 : Type} [Lattice 𝔏] [RLat 𝔏] {a b : 𝔏} (hab : a ≤ b) : RLat.rel a b = 0 := by
  simp [RLat.rel, inf_eq_left.mpr hab]
/-- 由线性关系推出该结论。 -/
theorem unfoldAtom : ArithOrderReductionHypotheses_9 := by
  unfold ArithOrderReductionHypotheses_9 ArithOrderReductionHypotheses_10
  intro hIntegrableOnEqBy hOneEq_19 epAux_3 _ atomAux_2 hRS hW ruleAux_2 T s m dp w ε L hH hε hw r hr f hf
  set S := L.ev T true r.S
  set K := L.ev T false (r.K T.o)
  set P := L.ev T false f.P
  set O := L.ev T false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
  set aevalMemSubm_2 := L.ev T true (.atom (.t r.z {f.ϖ} r.θ))
  set c := dp r.z f.ϖ * (f.g * s.N)
  obtain ⟨-, hRuleUnfold⟩ := hRS T hH.wf r hr
  obtain ⟨hMatrixEq_10, hRules_4⟩ := hRuleUnfold f hf
  have hLeRflEq_9 : saMvP2 f.P ≤ T.k := ((hW T hH.wf T.k le_rfl r hr).2.2.2.2.2.2 f hf).2.2.2.1
  have hRules := epAux_3 T s m hH f.P hMatrixEq_10
  have hAtomEq := epAux_3 T s m hH (.atom (.t T.o {f.ϖ} (f.g + r.θ))) ⟨hRules_4, hH.wf.zero⟩
  have hm : 1 ≤ m := le_trans hH.wf.card.2.2 hH.k
  have htLeRk : saMvP2 (up T s false f.P) + saMvP2 (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) ≤ w := by
    have h1 := atomAux_2 T s m hH false f.P
    have h2 := atomAux_2 T s m hH false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))
    have h3 : saMvP2 (sm6.atom (Arithmetic.IhCases.t T.o {f.ϖ} (f.g + r.θ)) : sm6 (Arithmetic.IhCases T.ι T.V)) = 1 := rfl
    have h4 : 7 * m ^ 2 * saMvP2 f.P ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ (hLeRflEq_9.trans hH.k)
    have h5 : 7 * m ^ 2 * 1 ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ hm
    rw [h3] at h2
    calc _ ≤ 7 * m ^ 2 * saMvP2 f.P + 7 * m ^ 2 * 1 := Nat.add_le_add h1 h2
      _ ≤ 7 * m ^ 2 * m + 7 * m ^ 2 * m := Nat.add_le_add h4 h5
      _ = 14 * m ^ 3 := by ring
      _ ≤ w := hw
  have e1 := L.addBd25 r hr f hf S (P ⊓ O) K
  have e2 := L.finBd2 r hr f hf (P ⊓ O) K
  have hValueEq_4 : P ⊓ O ≤ K := (ruleAux_2 T s L.val r).2 f hf
  rw [relEqZero_4 hValueEq_4, mul_zero] at e2
  have e3A := L.valLeAdd r hr f hf (up T s false f.P) (up T s false (.atom (.t T.o {f.ϖ} (f.g + r.θ)))) S
  have e4 := L.addBd25 r hr f hf S aevalMemSubm_2 O
  have e5 := L.finBd2 r hr f hf S P
  have e6 := L.finBd2 r hr f hf S aevalMemSubm_2
  have e7Core := hOneEq_19 T s m dp w ε L hH hε hw r hr f hf
  have e8 := hIntegrableOnEqBy T s m dp w ε L hε none _ _ hRules hAtomEq htLeRk
  change L.ixA r f S (P ⊓ O) ≤ L.ixA r f S P + L.ixA r f S O + L.io P O at e3A
  change L.io P O ≤ 3 * w * ε at e8
  change L.ixA r f S K ≤ c * (RLat.rel S P + RLat.rel S aevalMemSubm_2) + 10 * w * ε
  rw [mul_add]
  linarith
end Arithmetic.E.AtomRulesTh
end
end

/- P.M24715 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
namespace Arithmetic.E.AtomRulesTh
open APF
/-- 用反证法证明ArithCond_181。 -/
theorem eqZeroOrPos : ArithCond_181 := by
  intro k F m C γ l₀ hk hm depAux_134 hC0Aux hC hValueNonneg_24 hγ
  subst hm
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hKpAux : (0:ℝ) < k := by linarith
  have hK0 : (k:ℝ) ≠ 0 := ne_of_gt hKpAux
  have hFactorialEqFactorialPos : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at depAux_134
    · exact h0
  have hF : (1:ℝ) ≤ F := by exact_mod_cast hFactorialEqFactorialPos
  have hl : 0 < l₀ := by
    by_contra hl; push_neg at hl
    nlinarith
  push_cast
  have habs : |C - γ| ≤ 3 * (k:ℝ) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith
  have hX : |C - γ| + 2 * C ≤ 9 * (k:ℝ) ^ 2 := by nlinarith
  have subgroupAux_124 : (k:ℝ) ^ 3 ≤ (k:ℝ) ^ 4 := by nlinarith [pow_nonneg hKpAux.le 3]
  have h1 : (|C - γ| + 2 * C) * (1 / (20 * (k:ℝ) ^ 4)) ≤ 1 / (2 * k) := by
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right hX (show (0:ℝ) ≤ 2 * k by linarith)]
  have h2 : 1 / (2 * (k:ℝ) * F) / l₀ ≤ 1 / (2 * k) := by
    rw [div_div]
    apply one_div_le_one_div_of_le (by linarith)
    nlinarith
  have h3 : 1 / (2 * (k:ℝ)) + 1 / (2 * k) = 1 / k := by
    rw [← add_div]; rw [div_eq_div_iff (by linarith) hK0]; ring
  linarith
/-- 由多项式不等式推出ArithCond_141。 -/
theorem eqZeroOrPosLeSelfPow : ArithCond_141 := by
  intro k F m A spanList hk hm hA hs hFs
  have hFactorialEqFactorialPos : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at hFs
    · exact h0
  subst hm
  have hF : (1:ℝ) ≤ F := by exact_mod_cast hFactorialEqFactorialPos
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · nlinarith [Nat.le_self_pow (by norm_num : (4:ℕ) ≠ 0) k, Nat.one_le_pow 4 k hk]
  · nlinarith
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2 * k by linarith) (show (0:ℝ) ≤ F by linarith)]
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2 * k by linarith) (show (0:ℝ) ≤ F * spanList by linarith)]
/-- 用反证法证明ArithCond_182。 -/
theorem eqZeroOrPos_2 : ArithCond_182 := by
  intro k F m p spanList σ hk hm hFs hs hσ hp
  have hFactorialEqFactorialPos : 0 < F := by
    rcases Nat.eq_zero_or_pos F with h0 | h0
    · subst h0; norm_num at hFs
    · exact h0
  subst hm
  push_cast at hσ
  have hF : (1:ℝ) ≤ F := by exact_mod_cast hFactorialEqFactorialPos
  have hK : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hsN : 0 < spanList := by
    by_contra h; push_neg at h; nlinarith
  have hKLeF : (2:ℝ) * k ≤ 2 * k * F := by nlinarith
  have hσ2 : (2:ℝ) ≤ σ := by linarith
  have hSBound_9 : spanList * (2 * k * F) ≤ spanList * σ := mul_le_mul_of_nonneg_left hσ hsN.le
  have hk1Aux : (k:ℝ) ≤ spanList * σ := by
    nlinarith [mul_le_mul_of_nonneg_left hFs (show (0:ℝ) ≤ 2 * k by linarith)]
  have hle : spanList * σ ≤ σ := by nlinarith
  refine ⟨hk1Aux, ?_, ?_, ?_⟩
  · have := pow_le_pow_left₀ (by linarith) hle 3
    linarith
  · have h3 : σ ≤ σ ^ 3 := by nlinarith [mul_nonneg (show (0:ℝ) ≤ σ by linarith) (show (0:ℝ) ≤ σ - 1 by linarith)]
    have : (k:ℝ) < p := by linarith
    exact_mod_cast this
  · nlinarith
end Arithmetic.E.AtomRulesTh
end

/- P.M54510 -/
/- 把消失条件及次数条件写成格中的秩约束。 -/
section
namespace Arithmetic.E.AtomRulesTh.WinWt
/-- 用归纳法证明乘积的上界。 -/
theorem sumBound_247 {α : Type} (c a b a' b' : α → ℝ) (l₀ η : ℝ) :
    ∀ pl : List α, (∀ f ∈ pl, 0 ≤ c f) →
    (∀ f ∈ pl, |a f - l₀ * a' f| ≤ η * l₀ ∧ |b f - l₀ * b' f| ≤ η * l₀) →
    (pl.map fun f => c f * (a f + b f)).sum ≤
      l₀ * (pl.map fun f => c f * (a' f + b' f)).sum + 2 * η * l₀ * (pl.map c).sum := by
  intro pl
  induction pl with
  | nil => intro _ _; simp
  | cons x t ih =>
    intro hc hab
    have hcx : 0 ≤ c x := hc x (List.mem_cons_self ..)
    have hx := hab x (List.mem_cons_self ..)
    have ht := ih (fun f hf => hc f (List.mem_cons_of_mem _ hf))
      (fun f hf => hab f (List.mem_cons_of_mem _ hf))
    have ha := (abs_le.mp hx.1).2
    have hb := (abs_le.mp hx.2).2
    have hm : c x * (a x + b x) ≤ c x * (l₀ * (a' x + b' x) + 2 * η * l₀) :=
      mul_le_mul_of_nonneg_left (by linarith) hcx
    simp only [List.map_cons, List.sum_cons]
    nlinarith
/-- 由线性关系推出SumCond_2。 -/
theorem sumCond_2 : SumCond_2 := by
  intro α pl c a b a' b' γ R D l₀ η e hl hη hc hR hab h1
  have hX := sumBound_247 c a b a' b' l₀ η pl hc hab
  set S := (pl.map c).sum with hS
  set X := (pl.map fun f => c f * (a f + b f)).sum with hDerivativeEq_3
  set Y := (pl.map fun f => c f * (a' f + b' f)).sum with differentiableOnBall_3
  have key : (S - γ) * (l₀ * D - R) ≤ |S - γ| * (η * l₀) := by
    calc (S - γ) * (l₀ * D - R) ≤ |(S - γ) * (l₀ * D - R)| := le_abs_self _
      _ = |S - γ| * |l₀ * D - R| := abs_mul _ _
      _ ≤ |S - γ| * (η * l₀) :=
        mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact hR) (abs_nonneg _)
  have he : l₀ * (e / l₀) = e := mul_div_cancel₀ e (ne_of_gt hl)
  have hmainA : l₀ * ((S - γ) * D) ≤ l₀ * (Y + ((|S - γ| + 2 * S) * η + e / l₀)) := by
    rw [mul_add, mul_add, he]
    linarith
  exact le_of_mul_le_mul_left hmainA hl
end Arithmetic.E.AtomRulesTh.WinWt
end
