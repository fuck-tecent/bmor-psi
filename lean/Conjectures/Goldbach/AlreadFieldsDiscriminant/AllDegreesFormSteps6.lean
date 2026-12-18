import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesFormSteps
import Conjectures.Goldbach.AlreadFieldsDiscriminant.AllDegreesAbcConstants3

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

/- P.M30693 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open Arithmetic.E.UFRep (dep3 eNNRealId)
open Arithmetic.E (sm16 saMvP submAux_21)
open APF APF.Ultralimits RMA
open Arithmetic.G (InrD mat2)
open Function
namespace MapFstMapSnd
section Extend
variable {A : SmMask} {n : ℕ} {σ σ' : Type} [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ']
/-- 改写后证明和式恒等式。 -/
theorem extendEqSum {f : σ → σ'} (hf : Injective f) (g : σ → ℝ≥0) (F : σ' → ℝ) :
    ∑ x, ((Function.extend f g 0 x : ℝ≥0) : ℝ) * F x = ∑ p, (g p : ℝ) * F (f p) := by
  refine (Fintype.sum_of_injective f hf _ _ (fun x hx => ?_) fun p => ?_).symm
  · rw [Function.extend_apply' _ _ _ hx]
    simp
  · rw [hf.extend_apply]
/-- 化简后证明cardEqT恒等式。 -/
theorem mapFstMapSndEq {f : σ → σ'} (hf : Injective f) (κ : ℝ) (p q : σ × Fin n) :
    cardEqT σ' n κ (Prod.map f id p) (Prod.map f id q) = cardEqT σ n κ p q := by
  simp only [cardEqT, Prod.map_fst, Prod.map_snd, id_eq, hf.eq_iff]
/-- 由hF推出sections恒等式。 -/
theorem extendEqSum_2 (S : SubRead A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0)
    (b : σ' × Fin n → ℝ) :
    sections S (fun x => ((Function.extend (Prod.map f id) w 0 x : ℝ≥0) : ℝ)) b =
      ∑ p, (w p : ℝ) * ∑ y, cardEqT σ' n S.κ (Prod.map f id p) y * b y := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  unfold sections
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact extendEqSum hF w _
/-- 整理多项式得valLtOne恒等式。 -/
theorem extendEq_2 (S : SubRead A n) {f : σ → σ'} (hf : Injective f) (w : σ × Fin n → ℝ≥0) :
    valLtOne S (Function.extend (Prod.map f id) w 0) 0 = valLtOne S w 0 := by
  have hF : Injective (Prod.map f (id : Fin n → Fin n)) := hf.prodMap injective_id
  simp only [valLtOne, Pi.zero_apply, NNReal.coe_zero, sub_zero]
  congr 1
  rw [extendEqSum_2 S hf]
  unfold sections
  refine Finset.sum_congr rfl fun p _ => ?_
  have h := extendEqSum hF w fun y => cardEqT σ' n S.κ (Prod.map f id p) y
  simp_rw [mul_comm (cardEqT σ' n S.κ (Prod.map f id p) _)]
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mapFstMapSndEq hf]
  ring
end Extend
section ComputableFactorialCond
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
/-- 整理多项式得K.affHt恒等式。 -/
theorem affineHeightEqSum (K : RealDep A n) {σ : Type} [Fintype σ] (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    K.affHt z a = ∑ p, (a p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * z p.1) := by
  rw [Fintype.sum_prod_type]
  unfold RealDep.affHt Ultralimits.eNNRealLeMetric
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  push_cast
  ring
/-- 由hκ推出乘积的上界。 -/
theorem mulLeLam_5 {K : RealDep A n} (hK : K.LamLowDepData) {m z : ℝ} (hm0 : 0 ≤ m) (hm : m ≤ K.Q)
    (hz0Aux : 0 ≤ z)
    (hz : z ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :
    m * K.S.κ * z ≤ K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) := by
  have hκ := K.S.hValueNonneg_3
  have hκ' : K.S.κ ≤ 2 / 5 * K.lam ^ 2 := hK.zilberHeights.2
  have h1 : m * K.S.κ ≤ K.Q * (2 / 5 * K.lam ^ 2) := mul_le_mul hm hκ' hκ hK.starPos.le
  exact mul_le_mul h1 hz hz0Aux (mul_nonneg hK.starPos.le (by positivity))
set_option maxRecDepth 4096 in
/-- 用反证法证明乘积的上界。 -/
theorem depBd2 {K : RealDep A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (hK : K.LamLowDepData)
    (R : RangeInclusionDepDepData K dep τ) {ℓ : ℝ}
    (hℓ : K.L - K.J / (K.Q : ℝ) ^ 60 ≤ ℓ) (s t : InrD dep → ℝ≥0) (p : mat2 dep × Fin n) :
    (G.wt dep s t p : ℝ) * ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * logLeRk2 K dep (algMap K dep τ p.1)) ≤
      ℓ * ((G.wt dep s t p : ℝ) *
        ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id p) y * (aevalEqCoeff K dep τ y : ℝ)) +
      (G.wt dep s t p : ℝ) * (K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) := by
  have hκ := K.S.hValueNonneg_3
  have hJA := hK.valuePos_3.le
  have h12 : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := div_nonneg hJA (hK.powBd2 12).le
  have relIndexAux_2 : K.J / (K.Q : ℝ) ^ 60 ≤ K.J / (K.Q : ℝ) ^ 12 :=
    div_le_div_of_nonneg_left hJA (hK.powBd2 12) (hK.relLe (by norm_num))
  have hL : K.J / (K.Q : ℝ) ^ 60 ≤ K.L :=
    div_le_div_of_nonneg_left hJA (hK.powBd2 13) (hK.relLe (by norm_num))
  have hValueNonneg_25 : 0 ≤ ℓ := by linarith
  have hDepEqBy : 0 ≤ ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id p) y *
      (aevalEqCoeff K dep τ y : ℝ) := by
    refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (aevalEqCoeff K dep τ y).2
    unfold cardEqT
    split_ifs
    · positivity
    · exact le_rfl
  obtain ⟨⟨β, b⟩, j⟩ := p
  by_cases hW : (G.wt dep s t ((β, b), j) : ℝ) = 0
  · rw [hW]
    simp
  have hj : (j : ℕ) = G.InrD.matDep β := by
    by_contra hj
    apply hW
    simp [G.wt, hj]
  have hPolyGtAlgebraMap : 0 ≤ (G.wt dep s t ((β, b), j) : ℝ) := (G.wt dep s t ((β, b), j)).2
  have hm : ((j : ℕ) : ℝ) + 1 ≤ K.Q := by
    have : (j : ℕ) + 1 ≤ n := j.isLt
    exact le_trans (by exact_mod_cast this) hK.addBoundPowPosLe
  have hm0 : 0 ≤ ((j : ℕ) : ℝ) + 1 := by positivity
  suffices hc : (((j : ℕ) : ℝ) + 1) * K.S.κ * logLeRk2 K dep (algMap K dep τ (β, b)) ≤
      ℓ * ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id ((β, b), j)) y *
          (aevalEqCoeff K dep τ y : ℝ) +
        K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) by
    calc _ ≤ (G.wt dep s t ((β, b), j) : ℝ) * (ℓ * ∑ y, cardEqT (toLexA K dep) n K.S.κ
            (Prod.map (algMap K dep τ) id ((β, b), j)) y * (aevalEqCoeff K dep τ y : ℝ) +
          K.Q * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) :=
              mul_le_mul_of_nonneg_left hc hPolyGtAlgebraMap
      _ = _ := by ring
  cases b with
  | true =>
    have maxNonnegative_9 : logLeRk2 K dep (algMap K dep τ (β, true)) = K.realAux_2 := rfl
    rw [maxNonnegative_9]
    have hz : K.realAux_2 ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have := hK.logDetEqMax.2.2.1
      have := hK.logDetEqMax.2.1
      linarith
    have := mulLeLam_5 hK hm0 hm (zero_le_one.trans hK.logDetEqMax.1) hz
    have := mul_nonneg hValueNonneg_25 hDepEqBy
    linarith
  | false =>
    have hrrCore := R.ringHomMembership_2 (G.InrD.submatId β)
    have htLeRk : logLeRk2 K dep (algMap K dep τ (β, false)) = K.realAux_5 + (rangeInc K τ (G.InrD.submatId β) : ℝ) * K.L :=
      R.hDepEqAdd β _ hrrCore.2.1
    rw [htLeRk]
    set r : ℝ := (rangeInc K τ (G.InrD.submatId β) : ℝ) with hr
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have htermA : (((j : ℕ) : ℝ) + 1) * K.S.κ * r ≤
        ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id ((β, false), j)) y *
            (aevalEqCoeff K dep τ y : ℝ) := by
      have hy := Finset.single_le_sum (f := fun y => cardEqT (toLexA K dep) n K.S.κ
        (Prod.map (algMap K dep τ) id ((β, false), j)) y * (aevalEqCoeff K dep τ y : ℝ))
        (fun y _ => by
          refine mul_nonneg ?_ (aevalEqCoeff K dep τ y).2
          unfold cardEqT
          split_ifs
          · positivity
          · exact le_rfl) (Finset.mem_univ (algMap K dep τ (β, false), j))
      refine le_trans (le_of_eq ?_) hy
      simp only [R.hDepEqTop, cardEqT, Prod.map_fst, Prod.map_snd, id_eq, if_true, min_self, dep3, hj, hr]
      push_cast
      ring
    have hMulEqMulLeMulOfNonnegLeft_2 : (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) ≤
        ℓ * ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id ((β, false), j)) y *
            (aevalEqCoeff K dep τ y : ℝ) :=
      mul_le_mul hℓ htermA (mul_nonneg (mul_nonneg hm0 hκ) hr0) hValueNonneg_25
    have hz0Aux : 0 ≤ K.realAux_5 + r * (K.J / (K.Q : ℝ) ^ 60) := by
      have := hK.logDetEqMax.2.2.2.1
      have hxr : 0 ≤ 2 * K.x * K.r := mul_nonneg (mul_nonneg zero_le_two hK.logDetEqMax.2.2.2.2.2)
          (Nat.cast_nonneg _)
      have := hK.logDetEqMax.1
      have := mul_nonneg hr0 (div_nonneg hJA (hK.powBd2 60).le)
      linarith
    have hz : K.realAux_5 + r * (K.J / (K.Q : ℝ) ^ 60) ≤ 5 / 2 * (K.J / (K.Q : ℝ) ^ 12) := by
      have hW := hK.logDetEqMax.2.2.2.2.1
      have hr2Aux : r ≤ 2 * (K.Q : ℝ) ^ 13 := by
        have : (rangeInc K τ (G.InrD.submatId β) : ℝ) ≤ (K.Q : ℝ) ^ 13 + 1 := by exact_mod_cast hrrCore.2.1
        have := hK.oneLeLam 13
        rw [hr]
        linarith
      have h1 : r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.J / (K.Q : ℝ) ^ 47) := by
        calc r * (K.J / (K.Q : ℝ) ^ 60) ≤ 2 * (K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60) :=
              mul_le_mul_of_nonneg_right hr2Aux (div_nonneg hJA (hK.powBd2 60).le)
          _ = 2 * ((K.Q : ℝ) ^ 13 * (K.J / (K.Q : ℝ) ^ 60)) := by ring
          _ = 2 * (K.J / (K.Q : ℝ) ^ 47) := by
            rw [hK.powEq_15 K.J (a := 13) (i := 47) (j := 60) rfl]
      have h2 : 100 * (K.J / (K.Q : ℝ) ^ 47) ≤ K.J / (K.Q : ℝ) ^ 12 :=
          hK.powBoundAux_20 hJA (by norm_num)
      linarith
    have hc := mulLeLam_5 hK hm0 hm hz0Aux hz
    have hsplit : (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.realAux_5 + r * K.L) =
        (K.L - K.J / (K.Q : ℝ) ^ 60) * ((((j : ℕ) : ℝ) + 1) * K.S.κ * r) +
          (((j : ℕ) : ℝ) + 1) * K.S.κ * (K.realAux_5 + r * (K.J / (K.Q : ℝ) ^ 60)) := by ring
    rw [hsplit]
    linarith
end ComputableFactorialCond
end MapFstMapSnd
open MapFstMapSnd in
/-- 由多项式不等式推出该结论。 -/
theorem depInjective : DepCondHeightTransferCond_4 := by
  intro _ injectiveAlgebraMap_26 err15 A n ι _ _ K dep τ hK hS N s t ℓ hst hℓ
  have R := injectiveAlgebraMap_26 K dep τ hK hS
  have hG := (err15 K dep τ hK hS).depAux_13 N s t hst
  have hF : Injective (Prod.map (algMap K dep τ) (id : Fin n → Fin n)) :=
      R.injectiveAux_2.prodMap injective_id
  refine ⟨Function.extend (Prod.map (algMap K dep τ) id) ((N : ℝ≥0) • G.wt dep s t) 0, fun α j => ?_,
      fun x hx => ?_, ?_, ?_⟩
  · exact hF.extend_apply _ 0 (α, j)
  · rw [Function.extend_apply' _ _ _ ?_]
    · rfl
    · rintro ⟨p, rfl⟩
      exact hx ⟨p.1, rfl⟩
  · rw [extendEq_2 K.S R.injectiveAux_2]
    refine hG.1.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg N))
    have := mul_pos hK.starPos hK.lamStrictBd
    nlinarith
  · rw [extendEqSum_2 K.S R.injectiveAux_2]
    have hκ := K.S.hValueNonneg_3
    have hc0 : 0 ≤ (K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)) :=
      mul_nonneg (mul_nonneg hK.starPos.le (by positivity)) (mul_nonneg (by norm_num)
        (div_nonneg hK.valuePos_3.le (hK.powBd2 12).le))
    have inlInr : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have h1 : (N : ℝ) * K.affHt (logLeRk2 K dep ∘ algMap K dep τ) (G.wt dep s t) =
        ∑ p : mat2 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
            ((((p.2 : ℕ) : ℝ) + 1) * K.S.κ * logLeRk2 K dep (algMap K dep τ p.1))) := by
      rw [affineHeightEqSum, Finset.mul_sum]
      rfl
    have h2 : ℓ * ∑ p : mat2 dep × Fin n, ((((N : ℝ≥0) • G.wt dep s t) p : ℝ≥0) : ℝ) *
          ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id p) y * (aevalEqCoeff K dep τ y : ℝ) =
        ∑ p : mat2 dep × Fin n, (N : ℝ) * (ℓ * ((G.wt dep s t p : ℝ) *
          ∑ y, cardEqT (toLexA K dep) n K.S.κ (Prod.map (algMap K dep τ) id p) y * (aevalEqCoeff K dep τ y : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast]
      ring
    have h3 := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (depBd2 hK R hℓ s t p) inlInr
    simp_rw [mul_add] at h3
    rw [Finset.sum_add_distrib] at h3
    have h4 : ∑ p : mat2 dep × Fin n, (N : ℝ) * ((G.wt dep s t p : ℝ) *
          ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12)))) ≤
        N * (2 * K.tiA 10 * K.lam * K.J) := by
      calc _ = (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            ∑ p : mat2 dep × Fin n, (G.wt dep s t p : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            ring
        _ ≤ (N : ℝ) * ((K.Q : ℝ) * (2 / 5 * K.lam ^ 2) * (5 / 2 * (K.J / (K.Q : ℝ) ^ 12))) *
            (2 * K.Q) :=
            mul_le_mul_of_nonneg_left hG.2 (mul_nonneg inlInr hc0)
        _ = N * (2 * K.lam ^ 2 * ((K.Q : ℝ) ^ 2 * (K.J / (K.Q : ℝ) ^ 12))) := by ring
        _ = N * (2 * K.tiA 10 * K.lam * K.J) := by
            rw [hK.powEq_15 K.J (a := 2) (i := 10) (j := 12) rfl, RealDep.LamLowDepData.lamEq_4]
            ring
    rw [mul_sub, h1, h2]
    linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.G (InrD mat2)
/-- 改写后证明APF.RMA.box恒等式。 -/
private theorem negAddRevEq_2 {L : Type*} [CRL L] (u w : L2F L) : (APF.RMA.box (u.negShift) (w.negShift)) = ((APF.RMA.box (u) (w))).negShift := by
  rw [L2F.negShift, L2F.negShift, L2F.negShift, L2F.natAbsE2, RMA.boxMidEqL, L2F.natAbsE2,
    RMA.boxMidEqL, L2F.natAbsE, L2F.addE, neg_add_rev]
/-- 由多项式不等式推出乘积的上界。 -/
private theorem mulLePow_29 {Q m t c : ℝ} (hQ : 0 < Q) (hm : 1 ≤ m) (ht : 0 ≤ t)
    (hc : 2 * c ≤ 2 * m / Q ^ 60 + m ^ 2 * t ^ 2 / Q ^ 24) :
    √(2 * c) ≤ m * (2 / Q ^ 30 + t / Q ^ 12) := by
  set a : ℝ := 1 / Q ^ 30 with ha
  set b : ℝ := 1 / Q ^ 12 with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0Aux : 0 ≤ b := by positivity
  have e₁ : 2 * m / Q ^ 60 = 2 * m * a ^ 2 := by
    rw [ha, div_pow, one_pow, ← pow_mul]; ring
  have e₂ : m ^ 2 * t ^ 2 / Q ^ 24 = m ^ 2 * t ^ 2 * b ^ 2 := by
    rw [hb, div_pow, one_pow, ← pow_mul]; ring
  have e₃ : m * (2 / Q ^ 30 + t / Q ^ 12) = m * (2 * a + t * b) := by rw [ha, hb]; ring
  rw [e₃]
  have hm0 : 0 ≤ m := by linarith
  have hnn : 0 ≤ m * (2 * a + t * b) := by positivity
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq hnn)
  rw [e₁, e₂] at hc
  have p₁ : 2 * m * a ^ 2 ≤ 4 * m ^ 2 * a ^ 2 := by
    have : m ≤ 2 * m ^ 2 := by nlinarith
    nlinarith [sq_nonneg a]
  have p₂ : 0 ≤ 4 * m ^ 2 * a * b * t := by positivity
  nlinarith [p₁, p₂]
/-- 清分母后证明DepCondCond_5。 -/
theorem varArithDep_3 : DepCondCond_5 := by
  intro liouvilleAux liouvilleAux_4 liouvilleAux_2 liouvilleAux_5 liouvilleAux_3 A n ι _ _ K dep τ hK hS R q m hg ω hω hclAux x hx
  have hR := liouvilleAux K dep τ hK hS
  have hG := liouvilleAux_4 K dep τ hK hS
  have L := liouvilleAux_2 K hK R.F (K.mvPIffEval (mat2 dep))
  have evalEqZero_3 : K.S.GradedFam R.F ((10 : ℕ) * K.π) :=
    ((liouvilleAux_5 K hK).2 R.F (logLeRk2 K dep ∘ algMap K dep τ) R.depFilter hR.card.2.2).1
      (fun α => (hR.size (algMap K dep τ α)).2) 10 (by norm_num)
  have hΘ : K.ssrMvP R.F (K.mvPIffEval (mat2 dep)) (polyMvP K dep τ ω) (R.Θ ω) (K.tiA 60) 100 1 := R.depMatrix ω
  have hxNAux := L.smul _ _ _ _ _ (K.Q ^ 13) hx
  have hLtOfLeOfLtEq_3 : 1 + (K.Q ^ 13 + 1) * K.Q ^ 10 ≤ K.Q ^ 59 := by
    have h₁ := hK.powBoundAux_13 (i := 23) (j := 59) (by norm_num)
    have h₂ := hK.oneLePow 23
    have h₃ : K.Q ^ 10 ≤ K.Q ^ 23 := Nat.pow_le_pow_right (by linarith [hK.hLe_4]) (by norm_num)
    have h₄ : (K.Q ^ 13 + 1) * K.Q ^ 10 = K.Q ^ 23 + K.Q ^ 10 := by ring
    rw [h₄]; linarith
  have hMulEqZeroEq : K.Q ^ 10 + K.Q ^ 10 ≤ K.Q ^ 59 := by
    calc K.Q ^ 10 + K.Q ^ 10 = 2 * K.Q ^ 10 := by ring
      _ ≤ 100 * K.Q ^ 10 := Nat.mul_le_mul_right _ (by norm_num)
      _ ≤ K.Q ^ 59 := hK.powBoundAux_13 (by norm_num)
  have q0 : 1 + 1 ≤ K.Q ^ 59 :=
    le_trans (by norm_num) (le_trans hK.hLe_4 (Nat.le_self_pow (by norm_num) _))
  have hLiouvilleEq := liouvilleAux_3 K hK R.F _ _ _ _ _ _ _ 100 10 _ _ evalEqZero_3 hΘ hxNAux (by norm_num) (by norm_num) hLtOfLeOfLtEq_3
  have derivationRatFunc_2 := liouvilleAux_3 K hK R.F _ _ _ _ _ _ _ 10 10 _ _ evalEqZero_3 hx hx (by norm_num) (by norm_num) hMulEqZeroEq
  have hTotalDegreeEqBy_2 := liouvilleAux_3 K hK R.F _ _ _ _ _ _ _ 100 100 _ _ evalEqZero_3 hΘ hΘ (by norm_num) (by norm_num) q0
  have hOneDistinct_2 : ∀ β : InrD dep, (0 : ℝ≥0) ≤ 1 ∧ ω (G.InrD.submatId β) ≤ 1 := fun β => by
    refine ⟨zero_le_one, ?_⟩
    rcases hω (G.InrD.submatId β) with h | h <;> rw [h]
    exacts [hS.tau _, zero_le_one]
  have subA6 := (hG.depAux_13 1 0 (fun β => ω (G.InrD.submatId β)) hOneDistinct_2).1
  simp only [Nat.cast_one, one_smul, one_mul] at subA6
  have hRealEq_3 := hG.realAux_19 ω hω
  have hLam_6 := hG.hDepLeLam ω
  have hQ := hK.leTransOnePosLe
  have hlam := hK.lamBound_3
  have hJA := hK.valuePos_3
  have hL0Aux := hK.valuePos_8
  have hZeroLeEq := (hK.powLeLeOneInvPosLe (Nat.zero_le 60)).trans_eq RealDep.LamLowDepData.lamEq_3
  have hZeroLeEq_3 := (hK.powLeLeOneInvPosLe (Nat.zero_le 50)).trans_eq RealDep.LamLowDepData.lamEq_3
  have hZeroLeEq_4 := (hK.powLeLeOneInvPosLe (Nat.zero_le 37)).trans_eq RealDep.LamLowDepData.lamEq_3
  have hLamNonneg_2 : 0 ≤ K.lam := hK.lamStrictBd.le
  have hLamEqBy_10 : 100 * K.lam ≤ (K.Q : ℝ) ^ 2 * K.lam := by
    have := hK.powLeF (i := 0) (j := 2) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this hLamNonneg_2
  have hLamEqBy_8 : 100 * K.lam ≤ (K.Q : ℝ) ^ 14 * K.lam := by
    have := hK.powLeF (i := 0) (j := 14) (by norm_num)
    rw [pow_zero, mul_one] at this
    exact mul_le_mul_of_nonneg_right this hLamNonneg_2
  have ctbleAlgNums : 100 * K.lam ≤ (K.Q : ℝ) * K.lam := mul_le_mul_of_nonneg_right hQ hLamNonneg_2
  have mat52 : ((K.Q ^ 13 : ℕ) : ℝ) * K.tiA 50 = K.tiA 37 := by
    rw [Nat.cast_pow]; exact hK.powEq_4 rfl
  have hnx : radius x.negShift ≤ K.Q * K.lam := by
    have := (abs_le.1 derivationRatFunc_2.2.2.1).2
    linarith
  have hnt : radius (R.Θ ω).negShift ≤ 8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) := by
    have := (abs_le.1 hTotalDegreeEqBy_2.2.2.1).2
    linarith
  have hD : dist (R.Θ ω) (((K.Q ^ 13 : ℕ) : ℝ≥0) • x) ≤ 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have := (abs_le.1 hLiouvilleEq.1).2
    linarith
  have hdc : dist (R.Θ ω).negShift (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).negShift ≤
      8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) :=
    (L2F.distBd2 (show APF.totalRank (A.M.Sub Unit) = 1 from A.mass) _ _).trans hD
  have isIntegralAux_183 : (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).negShift = ((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift := L2F.eqNeSimpEq _ _
  rw [isIntegralAux_183] at hdc
  have cN : (((K.Q ^ 13 : ℕ) : ℝ≥0) : ℝ) = (K.Q : ℝ) ^ 13 := by
    rw [NNReal.coe_natCast, Nat.cast_pow]
  have diffExp : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hg.pos
  have hu0 : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := by positivity
  have hIntegrableEq : (m : ℝ) * Real.log (q : ℕ) ≤ K.L :=
    hg.hi.trans (sub_le_self _ (zero_le_one.trans hK.logDetEqMax.1))
  have hValueNonneg_33 := hg.lo
  have real67 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.tiA 11 * K.J := by
    simp only [RealDep.L, RealDep.LamLowDepData.lamEq_4]; field_simp
  have hAddEqFromBlocks : K.L * (K.Q : ℝ) ^ 13 = K.J := by rw [mul_comm]; exact hK.powEq_14
  have hLam_3 : K.tiA 11 ≤ K.tiA 10 := hK.powLeLeOneInvPosLe (by norm_num)
  have hValuePosEq_2 := hK.valPos4 10
  have hValuePosEq := hK.valPos4 11
  have triA : radius (R.Θ ω).negShift ≤ (K.Q : ℝ) ^ 13 * radius x.negShift + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
    have h₁ : radius (R.Θ ω).negShift ≤ dist (R.Θ ω).negShift (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift) +
        radius (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift) := dist_triangle _ _ _
    rw [RMA.val3, cN] at h₁
    linarith
  refine ⟨?_, fun v => ?_⟩
  ·
    have hd : dist (R.sub19 q m ω) (R.mvPEqEval q m) ≤ m * radius (R.Θ ω).negShift := by
      unfold DepSmDep.sub19 DepSmDep.mvPEqEval
      rw [RMA.boxE]
      refine ((A.natNeEval2 q).intgIdL _ _).1.trans_eq ?_
      rw [← negAddRevEq_2, dist_comm, RMA.dist4, L2F.eqNeSimpEq, RMA.val3,
        NNReal.coe_natCast]
    have h₁ := mul_le_mul_of_nonneg_left hd diffExp.le
    have h₂ : (m : ℝ) * Real.log (q : ℕ) * radius (R.Θ ω).negShift ≤ K.L * radius (R.Θ ω).negShift :=
      mul_le_mul_of_nonneg_right hIntegrableEq (valNN _)
    have h₃ := mul_le_mul_of_nonneg_left triA hL0Aux.le
    have h₄ : K.L * ((K.Q : ℝ) ^ 13 * radius x.negShift + 8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam)) =
        K.J * radius x.negShift + 8 / 10 * (K.tiA 11 * K.J) := by
      rw [← real67, ← hAddEqFromBlocks]; ring
    have h₅ : K.tiA 11 * K.J ≤ K.tiA 10 * K.J := mul_le_mul_of_nonneg_right hLam_3 hJA.le
    have h₆ : 0 ≤ K.tiA 11 * K.J := by positivity
    linarith
  ·
    unfold DepSmDep.sub19 DepSmDep.mvPEqEval
    rw [RMA.boxE]
    have g1 := K.S.bGt.twist.mvPEqLam q ((m : ℝ≥0) • R.y₀) ((m : ℝ≥0) • R.Θ ω) v
    rw [L2F.eqNeSimpEq, RMA.matE2, NNReal.coe_natCast] at g1
    have my : K.SubmCond_8 1 R.y₀ := R.inlDep.1
    have mΘ : K.SubmCond_8 1 (R.Θ ω) := (R.depMatrix ω).1
    have g2 := K.S.bGt.twist.cross q R.y₀ (R.Θ ω) (1 * K.ρ) (K.Q ^ 24) (m : ℝ≥0) my.1 mΘ.1
      my.2.1 mΘ.2.1 (pow_pos (by linarith [hK.hLe_4]) _)
    rw [NNReal.coe_natCast] at g2
    have hLogEqBy_32 : ((K.Q ^ 24 : ℕ) : ℝ) = (K.Q : ℝ) ^ 24 := Nat.cast_pow _ _
    have hcol : A.B.scalarIm q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ 1 / (K.Q : ℝ) ^ 60 :=
      hclAux.trans hK.tr.2
    have hm0 : (0 : ℝ) ≤ m := by linarith
    have hcd : 2 * A.B.matrixSupportMonomial q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) ≤
        2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * radius (R.Θ ω).negShift ^ 2 / (K.Q : ℝ) ^ 24 := by
      have h₁ := g2.trans (mul_le_mul_of_nonneg_left (add_le_add hcol le_rfl) hm0)
      rw [hLogEqBy_32] at h₁
      have h₂ : (m : ℝ) * (1 / (K.Q : ℝ) ^ 60 + m * radius (R.Θ ω).negShift ^ 2 / (2 * (K.Q : ℝ) ^ 24)) *
          2 = 2 * m / (K.Q : ℝ) ^ 60 + (m : ℝ) ^ 2 * radius (R.Θ ω).negShift ^ 2 / (K.Q : ℝ) ^ 24 := by
        field_simp
      linarith
    have hsq := mulLePow_29 hK.starPos hm1 (valNN _) hcd
    have powEqMul : K.L * (2 / (K.Q : ℝ) ^ 30) = 2 * (K.J / (K.Q : ℝ) ^ 43) := by
      simp only [RealDep.L]; field_simp
    have powEqMul_2 : K.L * (8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12) =
        8 / 10 * (K.tiA 11 * K.J) := by
      simp only [RealDep.L, RealDep.LamLowDepData.lamEq_4]; field_simp
    have hPowEqBy_48 : K.J / (K.Q : ℝ) ^ 43 ≤ K.tiA 11 * K.J := by
      have h₁ : K.tiA 43 * K.J = K.lam * (K.J / (K.Q : ℝ) ^ 43) := by rw [RealDep.LamLowDepData.lamEq_4]; ring
      have h₂ : 1 * (K.J / (K.Q : ℝ) ^ 43) ≤ K.lam * (K.J / (K.Q : ℝ) ^ 43) :=
        mul_le_mul_of_nonneg_right hlam (by positivity)
      have h₃ : K.tiA 43 * K.J ≤ K.tiA 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.powLeLeOneInvPosLe (by norm_num)) hJA.le
      linarith
    have hS1 : 0 ≤ 2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12 := by
      have := valNN (R.Θ ω).negShift
      positivity
    have hS2 : (m : ℝ) * Real.log (q : ℕ) *
        (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12) ≤ 28 / 10 * (K.tiA 11 * K.J) := by
      have h₁ := mul_le_mul_of_nonneg_right hIntegrableEq hS1
      have h₂ : radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12 ≤
          8 / 10 * ((K.Q : ℝ) ^ 14 * K.lam) / (K.Q : ℝ) ^ 12 := by gcongr
      have h₃ := mul_le_mul_of_nonneg_left h₂ hL0Aux.le
      have h₄ : K.L * (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12) =
          K.L * (2 / (K.Q : ℝ) ^ 30) + K.L * (radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12) := mul_add _ _ _
      linarith
    have hValuationLeOne := valNN v.negShift
    set cd := A.B.matrixSupportMonomial q ((m : ℝ≥0) • R.Θ ω) ((m : ℝ≥0) • R.y₀) with hCEqAdd
    have hSquarefreeEq_2 : Real.log (q : ℕ) * (radius v.negShift * √(2 * cd)) ≤
        radius v.negShift * (28 / 10 * (K.tiA 11 * K.J)) := by
      have h₁ := mul_le_mul_of_nonneg_left hsq (mul_nonneg diffExp.le hValuationLeOne)
      have h₂ := mul_le_mul_of_nonneg_left hS2 hValuationLeOne
      calc Real.log (q : ℕ) * (radius v.negShift * √(2 * cd))
          = Real.log (q : ℕ) * radius v.negShift * √(2 * cd) := by ring
        _ ≤ Real.log (q : ℕ) * radius v.negShift *
            (m * (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12)) := h₁
        _ = radius v.negShift * ((m : ℝ) * Real.log (q : ℕ) *
            (2 / (K.Q : ℝ) ^ 30 + radius (R.Θ ω).negShift / (K.Q : ℝ) ^ 12)) := by ring
        _ ≤ _ := h₂
    have hip := RMA.matLeDist v.negShift (((K.Q ^ 13 : ℕ) : ℝ≥0) • x).negShift (R.Θ ω).negShift
    rw [isIntegralAux_183, RMA.matE2, cN] at hip
    have hDistEqBy_5 : dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift) (R.Θ ω).negShift ≤
        8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam) := by
      rw [dist_comm]; exact hdc
    have hI1 : (m : ℝ) * Real.log (q : ℕ) *
        (radius v.negShift * dist (((K.Q ^ 13 : ℕ) : ℝ≥0) • x.negShift) (R.Θ ω).negShift) ≤
        radius v.negShift * (8 / 10 * (K.tiA 11 * K.J)) := by
      have h₁ := mul_le_mul hIntegrableEq (mul_le_mul_of_nonneg_left hDistEqBy_5 hValuationLeOne) (mul_nonneg hValuationLeOne dist_nonneg)
        hL0Aux.le
      calc _ ≤ K.L * (radius v.negShift * (8 / 10 * ((K.Q : ℝ) ^ 2 * K.lam))) := h₁
        _ = radius v.negShift * (8 / 10 * (K.L * ((K.Q : ℝ) ^ 2 * K.lam))) := by ring
        _ = _ := by rw [real67]
    have hN1 : (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 ≤ K.J := by
      rw [← hAddEqFromBlocks]; exact mul_le_mul_of_nonneg_right hIntegrableEq (by positivity)
    have hN2 : K.J - K.J / (K.Q : ℝ) ^ 47 ≤ (m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 := by
      have h₁ := mul_le_mul_of_nonneg_right hValueNonneg_33 (pow_pos hK.starPos 13).le
      have h₂ : (K.L - K.J / (K.Q : ℝ) ^ 60) * (K.Q : ℝ) ^ 13 = K.J - K.J / (K.Q : ℝ) ^ 47 := by
        simp only [RealDep.L]; field_simp
      linarith
    have hPowEqDivPos : 0 < K.J / (K.Q : ℝ) ^ 47 := div_pos hJA (pow_pos hK.starPos 47)
    have hab : |(m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J| ≤ K.J / (K.Q : ℝ) ^ 47 :=
      abs_le.2 ⟨by linarith, by linarith⟩
    have hMatrixEq_19 := RMA.matLeMul v.negShift x.negShift
    have powEq_9 : -(radius v.negShift * (K.tiA 46 * K.J)) ≤
        ((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * cPair v.negShift x.negShift := by
      have h₁ : |((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * cPair v.negShift x.negShift| ≤
          K.J / (K.Q : ℝ) ^ 47 * (radius v.negShift * (K.Q * K.lam)) := by
        rw [abs_mul]
        exact mul_le_mul hab (hMatrixEq_19.trans (mul_le_mul_of_nonneg_left hnx hValuationLeOne)) (abs_nonneg _)
          hPowEqDivPos.le
      have h₂ : K.J / (K.Q : ℝ) ^ 47 * (radius v.negShift * (K.Q * K.lam)) =
          radius v.negShift * (K.tiA 46 * K.J) := by
        rw [RealDep.LamLowDepData.lamEq_4]; field_simp
      have := neg_abs_le (((m : ℝ) * Real.log (q : ℕ) * (K.Q : ℝ) ^ 13 - K.J) * cPair v.negShift x.negShift)
      linarith
    have hE : K.tiA 46 * K.J + 36 / 10 * (K.tiA 11 * K.J) ≤ K.tiA 10 * K.J := by
      have h₁ : K.tiA 46 * K.J ≤ K.tiA 11 * K.J :=
        mul_le_mul_of_nonneg_right (hK.powLeLeOneInvPosLe (by norm_num)) hJA.le
      have h₂ : 100 * K.tiA 11 * K.J ≤ K.tiA 10 * K.J :=
        mul_le_mul_of_nonneg_right (hK.mulBoundAux_6 (by norm_num)) hJA.le
      have h₃ : 0 ≤ K.tiA 11 * K.J := by positivity
      linarith
    have hEImpl := mul_le_mul_of_nonneg_left hE hValuationLeOne
    have subalgebraCoreCondition := mul_le_mul_of_nonneg_left g1 diffExp.le
    have hIsIntegralEqBy_4 := mul_le_mul_of_nonneg_left hip hu0
    linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M60544 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open NumberField Module
/-- 整理多项式得幂恒等式。 -/
private theorem powEq_110 {J : ℝ} (hJA : 0 ≤ J) (k : ℕ) :
    J ^ ((k : ℝ) / 20) = (J ^ (1 / 20 : ℝ)) ^ k := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hJA]
  congr 1
  ring
/-- 整理多项式得Ω.r的上界。 -/
private theorem indicatorEqBound_3 (F : Type) [Field F] [NumberField F] (Ω : ValuationEqElimCond F) :
    Ω.r ≤ indicator2 F := by
  have h1 : finrank ℚ F ≤ 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.le_pow_clog (by norm_num) _
  have h2 : 2 ^ Ω.r ≤ 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by
    calc 2 ^ Ω.r ≤ 4 * finrank ℚ F := Ω.card
      _ ≤ 4 * 2 ^ Nat.clog 2 (finrank ℚ F) := Nat.mul_le_mul_left 4 h1
      _ = 2 ^ (Nat.clog 2 (finrank ℚ F) + 2) := by ring
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 h2
set_option maxRecDepth 4096 in
/-- 分情形证明该结论。 -/
theorem hQPowLePowLeft : ArithAllDegreesFormCond_21 := by
  intro A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨hc₀, -, -, hlam, -, isLtAux_6, hMaxBound_2, hη⟩ := h.above.eq
  have hb : 20 ≤ b := h.facBd.hBBd2
  have subIff_4 : 11 * (n : ℝ) + 20 ≤ t := h.facBd.hLe_6.2.1
  have hLog12 : (20 : ℝ) ≤ t := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have ht1Aux : (1 : ℝ) ≤ t := by linarith
  have hByEq_5 : (20 : ℝ) ≤ J := h.facBd.powBd9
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
  have hc2Core : 4000 ≤ c ^ 2 := by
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
  have hmgCore : S.lamBinEnt ≤ c ^ 12 := by
    have hsq : (S.ratFuncSubmodule : ℝ) ^ 2 ≤ (c ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) hPowEqBy_106 2
    have e : c ^ 12 = (c ^ 5) ^ 2 * c ^ 2 := by ring
    rw [SubRead.lamBinEnt, hc₀, e]
    nlinarith [mul_le_mul_of_nonneg_left hc2Core (by positivity : (0 : ℝ) ≤ (c ^ 5) ^ 2)]
  have hLeTransEq_16 : 0 ≤ S.lamBinEnt := by rw [SubRead.lamBinEnt, hc₀]; positivity
  have hPowEqBy_140 : S.lamBinEnt ≤ J ^ 3 := by
    rw [hJcAux, ← pow_mul]
    exact hmgCore.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hByEq_26 : (S.ratFuncSubmodule : ℝ) ≤ J := by
    rw [hJcAux]; exact hPowEqBy_106.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
  have hn : 0 < n := h.par.hLe_4.2.1
  have hcountA (r : ℕ) (hr : r ≤ 40 * n * indicator2 A.F) : Q ^ 100 * V * (r + 1) ≤ U := by
    have h1 : 1 ≤ (p + 1) ^ n := Nat.one_le_pow n (p + 1) (Nat.succ_pos p)
    have h2 : r + 1 ≤ (r + 1) ^ n := Nat.le_self_pow hn.ne' _
    calc Q ^ 100 * V * (r + 1) = Q ^ 100 * V * (1 * (r + 1)) := by ring
      _ ≤ Q ^ 100 * V * ((p + 1) ^ n * (r + 1) ^ n) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
      _ ≤ U := h.par.count r hr
  have hQV : 1 ≤ Q ^ 100 * V :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_ne_zero _ (by have := h.par.hLe_4.1; omega))
      (by have := h.par.hLe_4.2.2.2.1; omega))
  refine ⟨(pow_le_pow_right₀ ht1Aux hb).trans hl1Aux, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    subIff_4⟩
  ·
    rw [hpowA 2 (1 / 10) (by norm_num)]
    have hm : (S.lam : ℝ) * t ^ 29 ≤ t ^ (b + 1) * t ^ 29 :=
      mul_le_mul_of_nonneg_right hl2Aux (by positivity)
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
    exact (indicatorEqBound_3 A.F Ω).trans h.par.degree.1
  ·
    rw [hpowA 12 (3 / 5) (by norm_num)]
    exact hmgCore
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
    have addBound_7 : 8 * t ^ 2 ≤ J := by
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
    have h3 : logRootDiscriminant A.F ≤ J := by
      obtain ⟨hdiff, hfl, hsum⟩ := h.par.size.2
      have hToBlocksEqSym : 0 ≤ indicatorEq_3 A.F n := by unfold indicatorEq_3; positivity
      have hQ : (1 : ℝ) ≤ (Q : ℝ) ^ 100 :=
        one_le_pow₀ (by exact_mod_cast (by have := h.par.hLe_4.1; omega : 1 ≤ Q))
      by_cases hs : 0 ≤ logAux_4 A.F + logFinrank_2 A.F + indicatorEq_3 A.F n
      · nlinarith
      · linarith
    have hPowEqLeSelfPow_3 : J ≤ J ^ 8 := le_self_pow₀ (by linarith) (by norm_num)
    have e : J ^ 9 = J ^ 8 * J := pow_succ J 8
    nlinarith [mul_le_mul_of_nonneg_left hByEq_5 (by positivity : (0 : ℝ) ≤ J ^ 8)]
  ·
    rw [hpowA 4 (1 / 5) (by norm_num)]
    exact hPowEqBy_128
  ·
    rw [hpowA 5 (1 / 4) (by norm_num)]
    exact hPowEqBy_106
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
section
open NumberField
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
/-- 改写后证明logRootDiscriminant非负。 -/
private theorem valueNonneg_153 (F : Type) [Field F] [NumberField F] : 0 ≤ logRootDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)
/-- 由多项式不等式推出幂的上界。 -/
private theorem finsuppLeCard {n Q V a b : ℕ} (hn : 0 < n) (hNLeQ : n ≤ Q) (hQ : 100 ≤ Q) (hV : 1 ≤ V)
    (ha : 1 ≤ a) : 100 * n ^ 2 * (6 * n * a + 1) * b ≤ Q ^ 100 * V * (a * b) := by
  have h1 : n ^ 2 ≤ n ^ 3 * a := by
    calc n ^ 2 = n ^ 2 * 1 * 1 := by ring
      _ ≤ n ^ 2 * n * a := Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) ha
      _ = n ^ 3 * a := by ring
  have h2 : 700 * n ^ 3 ≤ Q ^ 100 * V := by
    calc 700 * n ^ 3 ≤ Q ^ 2 * Q ^ 3 := Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left hNLeQ 3)
      _ = Q ^ 5 := by ring
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ hV
  calc 100 * n ^ 2 * (6 * n * a + 1) * b ≤ 700 * n ^ 3 * a * b := by
        apply Nat.mul_le_mul_right
        nlinarith
    _ ≤ Q ^ 100 * V * a * b := by
        apply Nat.mul_le_mul_right
        exact Nat.mul_le_mul_right _ h2
    _ = Q ^ 100 * V * (a * b) := by ring
set_option maxRecDepth 4096 in
/-- 由多项式不等式推出CardCondCond_8。 -/
theorem hcountPar : CardCondCond_8 := by
  intro logNonneg_4 finrankAux_26 baseAux_25 hInt A n S₀ S b C Q V U p j₀ J t G Ω h
  obtain ⟨-, -, -, ⟨hLogNonneg_6, hrUCore, -⟩, -⟩ := logNonneg_4 h
  obtain ⟨⟨hQ, hn, hNLeQ, hV, htU⟩, ⟨-, hpU, -⟩, hcountA, -, ⟨hH, hds, hFLNePoly, hJX⟩, ⟨-, htJ, -⟩⟩ := h.par
  have hc := hcountA G.r G.r_le
  have hcnt : 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n ≤ U :=
    (finsuppLeCard hn hNLeQ hQ (by omega) (Nat.one_le_pow _ _ (Nat.succ_pos p))).trans hc
  have hc₀ : 6 * n * (p + 1) ^ n ≤ U := by
    refine le_trans ?_ hcnt
    calc 6 * n * (p + 1) ^ n ≤ 6 * n * (p + 1) ^ n + 1 := Nat.le_succ _
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 100 * n ^ 2 * (6 * n * (p + 1) ^ n + 1) * (G.r + 1) ^ n :=
        Nat.le_mul_of_pos_right _ (by positivity)
  have extAux : (1 : ℝ) ≤ U := by
    have : 1 ≤ Q ^ 100 * V := Nat.one_le_iff_ne_zero.2 (by positivity)
    exact_mod_cast this.trans hLogNonneg_6
  have hSigma : (100 : ℝ) ≤ U := by
    have : 100 ≤ Q ^ 100 * V :=
      calc 100 ≤ Q := hQ
        _ ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) _
        _ ≤ Q ^ 100 * V := Nat.le_mul_of_pos_right _ (by omega)
    exact_mod_cast this.trans hLogNonneg_6
  have hPowEqPowLePowRight_76 : (U : ℝ) ^ 4 ≤ t := (pow_le_pow_right₀ extAux (by norm_num)).trans htU
  have hUt : (U : ℝ) ≤ t := (le_self_pow₀ extAux (by norm_num)).trans hPowEqPowLePowRight_76
  have ht : (100 : ℝ) ≤ t := hSigma.trans hUt
  have hK : 4 ≤ E.WidthExpThry.max5 n * 530 := by
    unfold E.WidthExpThry.max5
    omega
  have hPowEqPowLePowRight_64 : t ^ 4 ≤ J := (pow_le_pow_right₀ (by linarith) hK).trans htJ
  have hFLNeMonic : 0 ≤ logFinrank_2 A.F := (valueNonneg_153 A.F).trans hFLNePoly
  have hT0Aux : 0 ≤ indicatorEq_3 A.F n := by unfold indicatorEq_3; positivity
  have hQ1Aux : (1 : ℝ) ≤ Q := by exact_mod_cast (show 1 ≤ Q by omega)
  have hParEq : (8 : ℝ) ≤ V := by exact_mod_cast hV
  have hJ0Aux : 0 ≤ J := (by positivity : (0 : ℝ) ≤ t ^ 4).trans hPowEqPowLePowRight_64
  have hMulEq_104 : 0 ≤ (V : ℝ) * J := by positivity
  refine ⟨⟨hH, hT0Aux, ?_, hds⟩, ⟨?_, hcnt⟩, baseAux_25 h _ ?_, fun i hi => ?_⟩
  ·
    have hPowEqLeTrans_12 : (n : ℝ) ^ 5 ≤ (Q : ℝ) ^ 5 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hNLeQ) 5
    have hPowEqOneLePow_5 : 2 * (Q : ℝ) ^ 5 ≤ (Q : ℝ) ^ 100 := by
      have h1 : (Q : ℝ) ^ 5 * 2 ≤ (Q : ℝ) ^ 5 * (Q : ℝ) ^ 95 := by
        gcongr
        calc (2 : ℝ) ≤ 100 := by norm_num
          _ ≤ (Q : ℝ) := by exact_mod_cast hQ
          _ ≤ (Q : ℝ) ^ 95 := le_self_pow₀ hQ1Aux (by norm_num)
      calc 2 * (Q : ℝ) ^ 5 = (Q : ℝ) ^ 5 * 2 := by ring
        _ ≤ (Q : ℝ) ^ 5 * (Q : ℝ) ^ 95 := h1
        _ = (Q : ℝ) ^ 100 := by ring
    have hPowEqOneLePow_53 : (1 : ℝ) ≤ (Q : ℝ) ^ 5 := one_le_pow₀ hQ1Aux
    have hX : 0 ≤ logAux_4 A.F + logFinrank_2 A.F + indicatorEq_3 A.F n := by positivity
    have h1 : (n : ℝ) ^ 5 * logAux_4 A.F + logFinrank_2 A.F + 2 * indicatorEq_3 A.F n ≤
        2 * (Q : ℝ) ^ 5 * (logAux_4 A.F + logFinrank_2 A.F + indicatorEq_3 A.F n) := by
      nlinarith [mul_le_mul_of_nonneg_right hPowEqLeTrans_12 hds]
    have h2 : 2 * (Q : ℝ) ^ 5 * (logAux_4 A.F + logFinrank_2 A.F + indicatorEq_3 A.F n) ≤ J :=
      (mul_le_mul_of_nonneg_right hPowEqOneLePow_5 hX).trans hJX
    change 4 * ((n : ℝ) ^ 5 * logAux_4 A.F + logFinrank_2 A.F + 2 * indicatorEq_3 A.F n) ≤ (V : ℝ) * J
    nlinarith
  ·
    change 2 * 2 ^ G.r + 2 ≤ 2 ^ (U + 2)
    have h1 : 2 ^ (G.r + 1) ≤ 2 ^ U := Nat.pow_le_pow_right (by norm_num) hrUCore
    have h2 : 1 ≤ 2 ^ U := Nat.one_le_two_pow
    rw [pow_succ] at h1
    rw [pow_add]
    omega
  ·
    unfold insertRange
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  ·
    have hℓ := G.weight
    have hir : (i : ℝ) ≤ G.r := by exact_mod_cast hi
    have hrUCore_2 : (G.r : ℝ) + 1 ≤ U := by exact_mod_cast hrUCore
    have hp : (2 : ℝ) ^ p ≤ 8 * (U : ℝ) ^ 4 := by exact_mod_cast hpU
    have hi0Aux : (0 : ℝ) ≤ i := Nat.cast_nonneg _
    have hMulEqMulLeMulOfNonnegLeft_2 : G.ℓ * i ≤ G.ℓ * G.r := mul_le_mul_of_nonneg_left hir hℓ.1
    have ht2Aux : 0 ≤ t ^ 2 := by positivity
    have hti : t ^ 2 * i ≤ t ^ 2 * t := mul_le_mul_of_nonneg_left (by linarith) ht2Aux
    have hptAux : (2 : ℝ) ^ p * (10 * t ^ 2) ≤ 80 * t ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right (hp.trans (by linarith : 8 * (U : ℝ) ^ 4 ≤ 8 * t)) ht2Aux]
    have addBound_7 : 100 * t ^ 3 ≤ t ^ 4 := by nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ t) 3]
    have hVJ : 8 * J ≤ (V : ℝ) * J := mul_le_mul_of_nonneg_right hParEq hJ0Aux
    have hprodA : 0 ≤ (G.ℓ + 4 * t ^ 2) * i :=
      mul_nonneg (by linarith [hℓ.1]) hi0Aux
    refine hInt (expLogFinrank S V U J t) (finrankAux_26 h) p _ ?_ hc₀ ?_ ?_ fun z' hz' => baseAux_25 h z' ?_
    · change 2 ≤ 2 ^ (U + 2)
      have : 1 ≤ 2 ^ U := Nat.one_le_two_pow
      rw [pow_add]
      omega
    · change (2 : ℝ) ^ p * (10 * t ^ 2) ≤ (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i
      nlinarith
    · change (V : ℝ) * J - (G.ℓ + 4 * t ^ 2) * i ≤ 2 * ((V : ℝ) * J)
      linarith
    · unfold insertRange
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), hz'⟩))
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField
/-- 由多项式不等式推出eNNRealLeMetric的上界。 -/
private theorem sumBound_57 {n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (a : Fin n → ℝ≥0) :
    Ultralimits.eNNRealLeMetric n κ a ≤ n * κ * ∑ j, (a j : ℝ) := by
  unfold Ultralimits.eNNRealLeMetric
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
  have ha : (0 : ℝ) ≤ a j := (a j).2
  nlinarith [mul_nonneg (mul_nonneg ha hκ) (sub_nonneg.2 hj)]
/-- 逐步推得基数的上界。 -/
private theorem filterLeCard_3 (sigmaAux_5 : NumberFieldPrimesCond) {A : SmMask} (W : Finset A.prodMes)
    (B : Finset Nat.Primes) : ((W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim := by
  classical
  have key : (W.filter fun P => P.1 ∈ B).card ≤ B.card * Module.finrank ℚ A.F := by
    have hmaps : ((W.filter fun P => P.1 ∈ B : Finset A.prodMes) : Set A.prodMes).MapsTo Sigma.fst B :=
      fun P hP => (Finset.mem_filter.1 (Finset.mem_coe.1 hP)).2
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    calc ∑ q ∈ B, ((W.filter fun P => P.1 ∈ B).filter fun P => P.1 = q).card
        ≤ ∑ _q ∈ B, Module.finrank ℚ A.F := Finset.sum_le_sum fun q _ => ?_
      _ = B.card * Module.finrank ℚ A.F := by rw [Finset.sum_const, smul_eq_mul]
    have hinj : Function.Injective (Sigma.mk q : _ → A.prodMes) := sigma_mk_injective
    refine le_trans (Finset.card_le_card (t := (W.preimage (Sigma.mk q)
      (hinj.injOn)).map ⟨Sigma.mk q, hinj⟩) ?_) ?_
    · rintro ⟨q', τ⟩ hx
      simp only [Finset.mem_filter] at hx
      obtain ⟨⟨hW, -⟩, rfl⟩ := hx
      exact Finset.mem_map_of_mem _ (Finset.mem_preimage.2 hW)
    · rw [Finset.card_map]
      exact (sigmaAux_5 A.F).1 q _
  unfold SmMask.dim
  exact_mod_cast key
/-- 由线性关系推出指数的上界。 -/
private theorem expLePow_11 {t J : ℝ} (hJA : 100 ≤ J) (hexpAux : Real.exp (-t) ≤ J⁻¹) :
    100 * Real.exp (-10 * t) ≤ J ^ (-1 / 3 : ℝ) := by
  have hIdealEqBy : 0 < J := by linarith
  have hInvNonnegEq_5 : 0 ≤ J⁻¹ := inv_nonneg.2 hIdealEqBy.le
  have hJi : J⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hJA
  have e1 : Real.exp (-10 * t) = Real.exp (-t) ^ 10 := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have e2 : Real.exp (-t) ^ 10 ≤ J⁻¹ ^ 10 := pow_le_pow_left₀ (Real.exp_pos _).le hexpAux 10
  have e3A : 100 * J⁻¹ ^ 10 ≤ J⁻¹ :=
    calc 100 * J⁻¹ ^ 10 = 100 * (J⁻¹ * J⁻¹ ^ 9) := by ring
      _ ≤ 100 * (J⁻¹ * (1 / 100) ^ 9) := by gcongr
      _ ≤ J⁻¹ := by linarith
  have e4 : J⁻¹ ≤ J ^ (-1 / 3 : ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [e1]
  linarith
/-- 由多项式不等式推出幂的上界。 -/
private theorem powBoundAux_120 {J : ℝ} (hJA : 4 ≤ J) : J ^ 5 ≤ J ^ (11 / 2 : ℝ) / 2 := by
  have hIdealEqBy : 0 < J := by linarith
  have hsJCore : 2 ≤ √J := (Real.le_sqrt (by norm_num) hIdealEqBy.le).2 (by linarith)
  have e : J ^ (11 / 2 : ℝ) = J ^ 5 * √J := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hIdealEqBy]
    congr 1
    norm_num
  rw [e]
  nlinarith [pow_pos hIdealEqBy 5]
/-- 由多项式不等式推出幂的上界。 -/
private theorem numNonneg {t U n : ℝ} (hU : 100 ≤ U) (hMulLeU_2 : 10 * n ≤ U) (hUt : U ^ 60 ≤ t) :
    4 / t ^ 3 + 2 / t ^ 4 + √(2 * n) / t ^ 2 ≤ 1 / (2 * U ^ 5) := by
  have hInfinitePlaceEq_2 : 0 < U := by linarith
  have extAux : 1 ≤ U := by linarith
  have ht1Aux : 1 ≤ t := (one_le_pow₀ extAux).trans hUt
  have htposA : 0 < t := by linarith
  have hsq : √(2 * n) ≤ U :=
    Real.sqrt_le_iff.2
      ⟨hInfinitePlaceEq_2.le, (show 2 * n ≤ U by linarith).trans (le_self_pow₀ extAux (by norm_num))⟩
  have e1 : 4 / t ^ 3 ≤ 4 / t :=
    div_le_div_of_nonneg_left (by norm_num) htposA (le_self_pow₀ ht1Aux (by norm_num))
  have e2 : 2 / t ^ 4 ≤ 2 / t :=
    div_le_div_of_nonneg_left (by norm_num) htposA (le_self_pow₀ ht1Aux (by norm_num))
  have e3A : √(2 * n) / t ^ 2 ≤ U / t :=
    div_le_div₀ hInfinitePlaceEq_2.le hsq htposA (le_self_pow₀ ht1Aux (by norm_num))
  have hPowEqLeSelfPow_43 : (4 : ℝ) ≤ U ^ 54 := by linarith [le_self_pow₀ extAux (by norm_num : 54 ≠ 0)]
  have h5 : 0 < U ^ 5 := pow_pos hInfinitePlaceEq_2 5
  have f1 : (6 + U) * (2 * U ^ 5) ≤ 4 * U ^ 6 := by
    have e : U ^ 6 = U * U ^ 5 := by ring
    rw [e]
    nlinarith
  have f2 : 4 * U ^ 6 ≤ U ^ 60 :=
    calc 4 * U ^ 6 ≤ U ^ 54 * U ^ 6 := mul_le_mul_of_nonneg_right hPowEqLeSelfPow_43 (by positivity)
      _ = U ^ 60 := by ring
  have e4 : (6 + U) / t ≤ 1 / (2 * U ^ 5) := by
    rw [div_le_div_iff₀ htposA (by positivity)]
    linarith
  have e5 : 4 / t + 2 / t + U / t = (6 + U) / t := by ring
  linarith
/-- 清分母后证明幂的上界。 -/
private theorem exceptionalLeHt {t U n κ l J V z M : ℝ} (hU : 100 ≤ U) (hMulLeU_2 : 10 * n ≤ U) (hUt : U ≤ t)
    (hValueNonneg_22 : 0 ≤ κ) (hκ : κ ≤ 2 / 5 * l ^ 2) (hJA : 0 ≤ J) (hV : 1 ≤ V) (hz0Aux : 0 ≤ z)
    (hzUCore : z ≤ V * J / U ^ 4) (hM : M ≤ n * κ * z) :
    (1 + 3 / √t) * M + l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 := by
  have hInfinitePlaceEq_2 : 0 < U := by linarith
  have ht1Aux : 1 ≤ t := by linarith
  have htposA : 0 < t := by linarith
  have hVJ : l ^ 2 * J / t ^ 13 ≤ l ^ 2 * (V * J) / t ^ 13 := by
    gcongr
    nlinarith
  suffices h : (1 + 3 / √t) * M + l ^ 2 * (V * J) / t ^ 13 ≤ l ^ 2 * (V * J) / U ^ 3 / 2 by linarith
  have hJA : 0 ≤ V * J := by positivity
  set X : ℝ := l ^ 2 * (V * J) with hX
  have hClosedBallMembership : 0 ≤ X := by positivity
  have hY0Aux : 0 ≤ X / U ^ 3 := by positivity
  have hNNRealEqBy : 3 ≤ √t := (Real.le_sqrt (by norm_num) htposA.le).2 (by linarith)
  have hLogEq_29 : 0 ≤ 1 + 3 / √t := by positivity
  have hfac : 1 + 3 / √t ≤ 2 := by
    have : 3 / √t ≤ 1 := (div_le_one (by linarith)).2 hNNRealEqBy
    linarith
  have hCoefBound : n * κ * z ≤ 1 / 25 * (X / U ^ 3) :=
    calc n * κ * z ≤ (U / 10 * (2 / 5 * l ^ 2)) * (V * J / U ^ 4) :=
          mul_le_mul (mul_le_mul (by linarith) hκ hValueNonneg_22 (by positivity)) hzUCore hz0Aux (by positivity)
      _ = 1 / 25 * (X / U ^ 3) := by rw [hX]; field_simp; ring
  have hLamEqZeroLe : 50 * U ^ 3 ≤ t ^ 13 :=
    calc 50 * U ^ 3 ≤ U * U ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = U ^ 4 := by ring
      _ ≤ t ^ 4 := pow_le_pow_left₀ hInfinitePlaceEq_2.le hUt 4
      _ ≤ t ^ 13 := pow_le_pow_right₀ ht1Aux (by norm_num)
  have hMonomialEq_2 : X / t ^ 13 ≤ 1 / 50 * (X / U ^ 3) :=
    calc X / t ^ 13 ≤ X / (50 * U ^ 3) := div_le_div_of_nonneg_left hClosedBallMembership (by positivity) hLamEqZeroLe
      _ = 1 / 50 * (X / U ^ 3) := by ring
  have h1 : (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_left (hM.trans hCoefBound) hLogEq_29
  have h2 : (1 + 3 / √t) * (1 / 25 * (X / U ^ 3)) ≤ 2 * (1 / 25 * (X / U ^ 3)) :=
    mul_le_mul_of_nonneg_right hfac (by positivity)
  linarith
/-- 用外延性验证该结论。 -/
theorem dsimpPar : ArithAllDegreesFormCond_51 := by
  classical
  intro sigmaAux_5 realAux_89 logNonneg_4 A n S₀ S b C Q V U p j₀ J t G Ω hpre z hz j Z hZImpl
  dsimp only [expLogFinrank, LiftData.h, LiftData.ε]
  obtain ⟨-, -, hexpAux, ⟨hLogNonneg_6, -, -⟩, -, -, -, -, -, -, -, -⟩ := logNonneg_4 hpre
  obtain ⟨hzt, -, hzUCore⟩ := (realAux_89 A.F n Q V U p j₀ J t G hpre.par).1 z hz
  obtain ⟨hParEq_2, -, hNLeQ, hParEq, hUt⟩ := hpre.par.hLe_4
  have mvPowerSeriesPderiv_2 : Q ^ 100 ≤ U := (Nat.le_mul_of_pos_right _ (by omega)).trans hLogNonneg_6
  have hMulLeU_2 : 10 * n ≤ U :=
    calc 10 * n ≤ Q * Q := Nat.mul_le_mul (by omega) hNLeQ
      _ = Q ^ 2 := (sq Q).symm
      _ ≤ Q ^ 100 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ U := mvPowerSeriesPderiv_2
  have hleAux : Q ≤ Q ^ 100 := Nat.le_self_pow (by norm_num) Q
  have hSigma : (100 : ℝ) ≤ U := by exact_mod_cast (show 100 ≤ U by omega)
  have extAux : (1 : ℝ) ≤ U := by linarith
  have hMulEq_199 : 10 * (n : ℝ) ≤ U := by exact_mod_cast hMulLeU_2
  have hLeSelfPowEq_12 : (U : ℝ) ≤ t := (le_self_pow₀ extAux (by norm_num)).trans hUt
  have ht1Aux : (1 : ℝ) ≤ t := by linarith
  have hKW : E.WidthExpThry.max5 n * 530 ≠ 0 := by unfold E.WidthExpThry.max5; omega
  have htJ : t ≤ J := (le_self_pow₀ ht1Aux hKW).trans hpre.par.level.2.1
  have hSigma_2 : (100 : ℝ) ≤ J := by linarith
  have hIdealEqBy : (0 : ℝ) < J := by linarith
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1 with ha
  have hsum : ∑ x, (a x : ℝ) = 1 := by
    rw [← NNReal.coe_sum, ha, Finset.sum_pi_single']
    simp
  have hcnAux : (Fintype.card Unit : ℝ) * n ≤ t ^ 7 := by
    rw [Fintype.card_unit, Nat.cast_one, one_mul]
    exact (show (n : ℝ) ≤ t by linarith).trans (le_self_pow₀ ht1Aux (by norm_num))
  have hst : ∑ x, (a x : ℝ) ≤ t ^ 3 := by rw [hsum]; exact one_le_pow₀ ht1Aux
  have hSizesEq : z ∈ S₀.sizes := by rw [hpre.sizes]; exact hz
  obtain ⟨y₀, onePtD, cAux_3, -, hD, hunitAux_4⟩ := E.InlH.arithArithFilter.2 S₀ b C J t Z (fun _ => z) 0 a hpre.num
    hpre.facBd (fun _ => ⟨hSizesEq, E.arithElimInr.2.1 Z _ 0 hZImpl ()⟩) (Real.rpow_nonneg hIdealEqBy.le _) hcnAux hst
  obtain ⟨hHDBGt_2, hHDBGt, hD'⟩ := S.bGt.box.ext y₀ _ onePtD cAux_3
  have hlam : S.lam = S₀.lam := hpre.above.eq.2.2.2.1
  refine ⟨A.B.derivationAux_8 y₀, _, ⟨hHDBGt_2, hHDBGt, hD'.trans ?_⟩, ?_⟩
  · rw [hlam]
    have hz0Aux : 0 ≤ z := (sq_nonneg t).trans hzt
    have hENNRealGt : ∑ α : Unit, Ultralimits.eNNRealLeMetric n S₀.κ (fun j' => a (α, j')) * z ≤ n * S₀.κ * z := by
      rw [Fintype.sum_unique]
      have h1 : ∑ j', (a ((default : Unit), j') : ℝ) = 1 := by
        rw [← hsum, Fintype.sum_prod_type, Fintype.sum_unique fun x : Unit => ∑ y, (a (x, y) : ℝ)]
      have h2 := sumBound_57 S₀.hValueNonneg_3 (fun j' => a ((default : Unit), j'))
      rw [h1, mul_one] at h2
      exact mul_le_mul_of_nonneg_right h2 hz0Aux
    have hV1 : (1 : ℝ) ≤ V := by exact_mod_cast (show 1 ≤ V by omega)
    exact hD.trans (exceptionalLeHt hSigma hMulEq_199 hLeSelfPowEq_12 S₀.hValueNonneg_3
      (hpre.num.zilberHeights.2.1.trans hpre.num.zilberHeights.2.2.2) hIdealEqBy.le hV1 hz0Aux hzUCore hENNRealGt)
  · obtain ⟨B, hBcard, hB⟩ := hunitAux_4
    refine ⟨S.W.filter fun P => P.1 ∈ B, ?_, fun P hP logHt8 => ⟨?_, fun H hH => ?_⟩⟩
    · have hdim : (0 : ℝ) ≤ A.dim := zero_le_one.trans A.one_le_dim
      calc ((S.W.filter fun P => P.1 ∈ B).card : ℝ) ≤ B.card * A.dim :=
            filterLeCard_3 sigmaAux_5 S.W B
        _ ≤ J ^ 5 * A.dim := mul_le_mul_of_nonneg_right hBcard hdim
        _ ≤ J ^ (11 / 2 : ℝ) / 2 * A.dim :=
            mul_le_mul_of_nonneg_right (powBoundAux_120 (by linarith)) hdim
    · unfold MatrixCond_2 OrthonormalCond
      rw [linearIndependent_unique_iff]
      intro h
      have h1 := congrFun h ()
      simp at h1
    · have hP₀ : P.1 ∈ S₀.W := hpre.above.mem P hP
      have hMemInsertOfMemEq : P.1 ∉ B := fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)
      have hZModCondEq : E.ZModCond ((P.1 : ℕ) ^ n) Z H (J ^ (-1 / 3 : ℝ)) :=
        ⟨hH.1, hH.2.trans (expLePow_11 hSigma_2 hexpAux)⟩
      have h1 : dist (A.A₀.reduceFil P.1 y₀) (S₀.ζ P.1 H a) ≤
          S₀.lam * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + ∑ x, (a x : ℝ)) / t ^ 4) :=
        hB P.1 hP₀ hMemInsertOfMemEq H hZModCondEq
      have h2 : dist (S₀.ζ' P.1 H a) (S₀.ζ P.1 H a) ≤ S₀.eXA * ∑ x, (a x : ℝ) :=
        S₀.opTgt P.1 hP₀ H a hH.1
      have hptAux : S.mvPEqEval (fun _ _ => (1 : A.psIdl)) a P H = S₀.ζ' P.1 H a := by
        have hmat : (Matrix.of fun (_ : Unit) (_ : Unit) => P.2 (1 : A.psIdl)) = 1 := by
          ext
          simp
        rw [SubRead.mvPEqEval, hmat, (S.cont P hP).matNeZero.base H a hH.1, hpre.above.zeta]
      rw [SmMask.resEq_27, hptAux, hlam]
      have h1Core : dist (A.A₀.reduceFil P.1 y₀) (S₀.ζ P.1 H a) ≤ S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) :=
        h1.trans_eq (by rw [← Finset.sum_div, hsum]; ring)
      rw [hsum, mul_one] at h2
      have hX : S₀.eXA ≤ √(2 * n) * S₀.lam / t ^ 2 := hpre.num.eXA.2
      have hL0Aux : (0 : ℝ) ≤ S₀.lam := S₀.lam.2
      have key := mul_le_mul_of_nonneg_left (numNonneg hSigma hMulEq_199 hUt) hL0Aux
      have e : (S₀.lam : ℝ) * (4 / t ^ 3 + 2 / t ^ 4 + √(2 * (n : ℝ)) / t ^ 2) =
          S₀.lam * (4 / t ^ 3 + 2 / t ^ 4) + √(2 * n) * S₀.lam / t ^ 2 := by ring
      have e' : (S₀.lam : ℝ) * (1 / (2 * (U : ℝ) ^ 5)) = S₀.lam / (U : ℝ) ^ 5 / 2 := by ring
      have h3 := dist_triangle (A.A₀.reduceFil P.1 y₀) (S₀.ζ P.1 H a) (S₀.ζ' P.1 H a)
      rw [dist_comm (S₀.ζ P.1 H a)] at h3
      linarith only [h1Core, h2, hX, key, e, e', h3]
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
end

/- P.M32780 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.G (InrD mat2)
open APF.PPM (sm6)
open APF.PPM.WittGeo (saMvP2)
namespace DepOrderReductionHypothesesCond
/-- 由线性关系推出商的上界。 -/
theorem divLeIffLe_2 {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : a ≤ b)
    (hε : 3 * b ≤ ε * c) : a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)
/-- 由线性关系推出商的上界。 -/
theorem leDivIffLe {a b c ε : ℝ} (hc : 0 < c) (hb : 0 ≤ b) (h : -b ≤ a)
    (hε : 3 * b ≤ ε * c) : -ε ≤ a / c :=
  (le_div_iff₀ hc).2 (by linarith)
/-- 由线性关系推出商的上界。 -/
theorem divLeIffLe {a b J c ε : ℝ} (hc : 0 < c) (h : a ≤ 3 * b * J)
    (hε : 3 * (b * J) ≤ ε * c) : a / c ≤ ε :=
  (div_le_iff₀ hc).2 (by linarith)
/-- 改写后证明商的上界。 -/
theorem addBound_441 {a b b' c : ℝ} (hc : 0 < c) (h : a ≤ b + b') :
    a / c ≤ b / c + b' / c := by
  rw [← add_div]
  exact div_le_div_of_nonneg_right h hc.le
/-- 改写后证明商的上界。 -/
theorem addBound_320 {a b b' i c : ℝ} (hc : 0 < c) (h : a ≤ b + b' + i) :
    a / c ≤ b / c + b' / c + i / c := by
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right h hc.le
/-- 由线性关系推出和式的上界。 -/
theorem addBound_421 {p₁ p₂ i p₃ p₄ c ε : ℝ} (hc : 0 < c) (h : p₁ + p₂ + i ≤ p₃ + p₄ + 4)
    (hε : 4 ≤ ε * c) : p₁ / c + p₂ / c + i / c ≤ p₃ / c + p₄ / c + ε := by
  have h4 : 4 / c ≤ ε := (div_le_iff₀ hc).2 hε
  have h2 := div_le_div_of_nonneg_right h hc.le
  rw [add_div, add_div, add_div, add_div] at h2
  linarith
/-- 清分母后证明乘积的上界。 -/
theorem mulBoundAux_381 {l lm g r σ J : ℝ} (hσ : 0 < σ) (hJA : 0 < J) (h : l ≤ lm * (g * σ) * r) :
    l / (σ * J) ≤ lm / J * g * r := by
  rw [div_le_iff₀ (mul_pos hσ hJA)]
  refine h.trans (le_of_eq ?_)
  field_simp
/-- 清分母后证明乘积的上界。 -/
theorem mulLeAdd_78 {Γ X io Ψ₁ matrixMvPoly_41 e σ J ε : ℝ} (hσ : 0 < σ) (hJA : 0 < J) (inl59 : 0 ≤ io)
    (hL : io ≤ Γ * σ * J * X - Ψ₁ - matrixMvPoly_41 + e) (he : e ≤ ε * (σ * J)) :
    (0 - Γ) * X ≤ 0 - Ψ₁ / (σ * J) - matrixMvPoly_41 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ hJA
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((0 - Γ) * X) = -(Γ * σ * J * X) := by ring
  have eRCore : σ * J * (0 - Ψ₁ / (σ * J) - matrixMvPoly_41 / (σ * J) + ε) = -Ψ₁ - matrixMvPoly_41 + ε * (σ * J) := by
    field_simp
    ring
  rw [eL, eRCore]
  linarith
/-- 清分母后证明乘积的上界。 -/
theorem mulLeLen {submCompletionLen g σ J smCompletion memOfValuationLeOne hMem_40 len io X Γ Ψ₁ matrixMvPoly_41 e e' ε : ℝ} (hσ : 0 < σ) (hJA : 0 < J)
    (hClosedBallMembership : 0 ≤ X) (hX1 : X ≤ 1) (hValueNonneg_33 : 0 ≤ submCompletionLen) (hG : 0 ≤ smCompletion) (hValueNonneg_30 : 0 ≤ memOfValuationLeOne) (hx : g * σ ≤ smCompletion + 1)
    (hsh : smCompletion * (submCompletionLen - memOfValuationLeOne) ≤ hMem_40) (hix : hMem_40 * X - len ≤ io) (hL : io ≤ Γ * σ * J * X - Ψ₁ - matrixMvPoly_41 + e)
    (hPowLeJ_5 : smCompletion * memOfValuationLeOne + submCompletionLen ≤ e') (hErrBd : e + e' ≤ ε * (σ * J)) :
    (submCompletionLen / J * g - Γ) * X ≤ len / (σ * J) - Ψ₁ / (σ * J) - matrixMvPoly_41 / (σ * J) + ε := by
  have hc : 0 < σ * J := mul_pos hσ hJA
  have h1 : submCompletionLen * (g * σ) * X ≤ submCompletionLen * (smCompletion + 1) * X :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hValueNonneg_33) hClosedBallMembership
  have h2 : smCompletion * (submCompletionLen - memOfValuationLeOne) * X ≤ hMem_40 * X := mul_le_mul_of_nonneg_right hsh hClosedBallMembership
  have h3 : (smCompletion * memOfValuationLeOne + submCompletionLen) * X ≤ smCompletion * memOfValuationLeOne + submCompletionLen :=
    mul_le_of_le_one_right (add_nonneg (mul_nonneg hG hValueNonneg_30) hValueNonneg_33) hX1
  have e1 : submCompletionLen * (smCompletion + 1) * X = smCompletion * (submCompletionLen - memOfValuationLeOne) * X + (smCompletion * memOfValuationLeOne + submCompletionLen) * X := by ring
  have key : submCompletionLen * (g * σ) * X - Γ * σ * J * X ≤ len - Ψ₁ - matrixMvPoly_41 + ε * (σ * J) := by linarith
  refine le_of_mul_le_mul_left ?_ hc
  have eL : σ * J * ((submCompletionLen / J * g - Γ) * X) = submCompletionLen * (g * σ) * X - Γ * σ * J * X := by field_simp
  have eRCore : σ * J * (len / (σ * J) - Ψ₁ / (σ * J) - matrixMvPoly_41 / (σ * J) + ε) =
      len - Ψ₁ - matrixMvPoly_41 + ε * (σ * J) := by field_simp
  rw [eL, eRCore]
  exact key
section NumHt
variable {A : SmMask} {n : ℕ} {K : RealDep A n}
/-- 由线性关系推出商的上界。 -/
theorem sigLePow (h : K.LamLowDepData) : K.tiA 2 / K.sig ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.lamLeSig.1
  have hl := h.lamStrictBd
  have hQ := h.powBd2 2
  have e : K.tiA 2 * (K.Q : ℝ) ^ 2 = K.lam := by
    rw [RealDep.LamLowDepData.lamEq_4]
    exact div_mul_cancel₀ _ hQ.ne'
  rw [div_le_div_iff₀ h.sigPosAux hQ, e]
  linarith
/-- 由线性关系推出乘积的上界。 -/
theorem sigLePow_2 (h : K.LamLowDepData) : 4 / (K.sig * K.J) ≤ 2 / (K.Q : ℝ) ^ 2 := by
  have hs := h.lamLeSig.1
  have hl := h.lamBound_3
  have hQ := h.powBd2 2
  have hJA : 100 * (K.Q : ℝ) ^ 2 ≤ K.J := (h.powLeF (by norm_num : 2 < 60)).trans h.powBd9
  have hσ : (1 / 2 : ℝ) ≤ K.sig := by linarith
  have hSigEqMulLeMulOfNonnegRight : 1 / 2 * K.J ≤ K.sig * K.J := mul_le_mul_of_nonneg_right hσ h.valuePos_3.le
  rw [div_le_div_iff₀ (mul_pos h.sigPosAux h.valuePos_3) hQ]
  linarith
/-- 由线性关系推出幂的上界。 -/
theorem powBoundAux_719 {m : ℕ} (h : K.LamLowDepData) (hQ : K.Q = 100 * m ^ 3) :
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
/-- 由线性关系推出乘积的上界。 -/
theorem mulLeSig {m : ℕ} (h : K.LamLowDepData) (hQ : K.Q = 100 * m ^ 3) :
    3 * (K.tiA 2 * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) ∧
      4 ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) := by
  have a1 := sigLePow h
  have a2 := sigLePow_2 h
  have a3 := powBoundAux_719 h hQ
  have hσ := h.sigPosAux
  have hJA := h.valuePos_3
  have hc : 0 < K.sig * K.J := mul_pos hσ hJA
  have h2 : (0 : ℝ) ≤ 2 / (K.Q : ℝ) ^ 2 := by positivity
  constructor
  · have b1A : K.tiA 2 ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig := (div_le_iff₀ hσ).1 a1
    have b2A : K.tiA 2 * K.J ≤ 2 / (K.Q : ℝ) ^ 2 * K.sig * K.J := mul_le_mul_of_nonneg_right b1A hJA.le
    have b3A : 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right a3 hc.le
    have e : 3 * (2 / (K.Q : ℝ) ^ 2 * K.sig * K.J) = 3 * (2 / (K.Q : ℝ) ^ 2) * (K.sig * K.J) := by
      ring
    linarith
  · have b1A : 4 ≤ 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) := (div_le_iff₀ hc).1 a2
    have b2A : 2 / (K.Q : ℝ) ^ 2 * (K.sig * K.J) ≤ 1 / (1200 * (m : ℝ) ^ 6) * (K.sig * K.J) :=
      mul_le_mul_of_nonneg_right (by linarith) hc.le
    linarith
/-- 由线性关系推出乘积的上界。 -/
theorem sigLeMul (h : K.LamLowDepData) : K.Q * K.sig * K.S.memOfValuationLeOne + K.J / 2 ≤ 2 * (K.tiA 2 * K.J) := by
  have hσ : K.sig ≤ K.lam := by linarith [h.lamLeSig.2, h.lamStrictBd]
  have hValueNonneg_30 := h.logDetEqMax.2.1
  have hPowEq_727 : K.S.memOfValuationLeOne ≤ K.J / (K.Q : ℝ) ^ 60 := by linarith [h.logDetEqMax.1, h.logDetEqMax.2.2.1]
  have hQ := h.starPos
  have a1 : K.Q * K.sig * K.S.memOfValuationLeOne ≤ K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hσ hQ.le) hPowEq_727 hValueNonneg_30 (mul_nonneg hQ.le h.lamStrictBd.le)
  have e : K.Q * K.lam * (K.J / (K.Q : ℝ) ^ 60) = K.Q * K.tiA 60 * K.J := by
    rw [RealDep.LamLowDepData.lamEq_4]
    ring
  have a2 : K.Q * K.tiA 60 = K.tiA 59 := h.addEq_58 59
  have a3 : K.tiA 59 ≤ K.tiA 2 := h.powLeLeOneInvPosLe (by norm_num)
  have a4A : 1 ≤ K.tiA 2 := h.oneBound_7 (by norm_num)
  have hJA := h.valuePos_3
  have ackBd2 : K.tiA 59 * K.J ≤ K.tiA 2 * K.J := mul_le_mul_of_nonneg_right a3 hJA.le
  have ackBd3 : K.J ≤ K.tiA 2 * K.J := le_mul_of_one_le_left hJA.le a4A
  rw [e, a2] at a1
  linarith
end NumHt
section DyadSample
variable {A : SmMask} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : RealDep A n} {dep : ι → ℕ}
  {τ : ι → ℝ≥0} {a : DepPrimesMatrixDepData K dep τ}
/-- 由SmMask.actApp推出A.StepGen。 -/
theorem finAux_14 (V : a.DepSubMembershipFinDepData) (x : G.DepTight dep (ι → K.C → ℤ)) : A.StepGen (V.val x) :=
  SmMask.actApp _ ((V.fin _ _).2 _)
/-- 用归纳法证明A.StepGen。 -/
theorem evalLeLevel {α : Type} {f : α → A.M.Sub Unit} (hf : ∀ i, A.StepGen (f i)) (x : sm6 α) :
    A.StepGen (x.eval f) := by
  induction x with
  | atom i => exact hf i
  | sup x y ih ih' => exact SmMask.smsSup ih ih'
  | inf x y ih ih' => exact SmMask.smsInf ih ih'
/-- 由线性关系推出RLat.rel非负。 -/
theorem relNonneg_2 (S S' : A.M.Sub Unit) : 0 ≤ RLat.rel S S' ∧ RLat.rel S S' ≤ 1 := by
  have h1 : RLat.val (S ⊓ S') ≤ RLat.val S := RLat.strict.monotone inf_le_left
  have h2 : RLat.val S ≤ RLat.val (⊤ : A.M.Sub Unit) := RLat.strict.monotone le_top
  have h3 : RLat.val (⊥ : A.M.Sub Unit) ≤ RLat.val (S ⊓ S') := RLat.strict.monotone bot_le
  have h4 : RLat.val (⊥ : A.M.Sub Unit) = 0 := CRL.val_bot
  have h5 : RLat.val (⊤ : A.M.Sub Unit) = 1 := A.mass
  unfold RLat.rel
  constructor <;> linarith
end DyadSample
section FinRules
variable {A : SmMask} {T : FinRules} {K : RealDep A T.n} {a : DepPrimesMatrixDepData K T.dep T.τ}
  (c : T.V → T.ι → K.C → ℤ)
/-- 逐点定义depAux_129。 -/
def depAux_129 (x : E.AtomRulesTh.RelativeAt T) : G.DepTight T.dep (T.ι → K.C → ℤ) :=
  G.DepTight.map (fun v : E.AtomRulesTh.Pt T => c v.1) x
/-- 取elimAux_102为o.elim 0 c。 -/
def elimAux_102 (o : Option T.V) : T.ι → K.C → ℤ := o.elim 0 c
variable {c}
/-- 由evalLeLevel推出A.StepGen。 -/
theorem evalGtDep (V : a.DepSubMembershipFinDepData) (x : sm6 (E.AtomRulesTh.RelativeAt T)) :
    A.StepGen (x.eval fun b => V.val (depAux_129 c b)) :=
  evalLeLevel (fun _ => finAux_14 V _) x
/-- 由congrArg推出depAux_129恒等式。 -/
theorem depEq_99 (hz : c T.o = 0) (s t : InrD T.dep → ℝ≥0) (β : ℝ) :
    depAux_129 c ⟨0, s, t, β⟩ = ⟨0, s, t, β⟩ :=
  congrArg (fun z => (⟨z, s, t, β⟩ : G.DepTight T.dep (T.ι → K.C → ℤ))) hz
/-- 整理多项式得和式恒等式。 -/
theorem depEqSubmatrixEq (hz : c T.o = 0) (s : PPM.UFRep) (ϖ : T.ι) (g θ : ℝ) :
    depAux_129 c (G.UFRep.opTgt T.dep s (0 : E.AtomRulesTh.Pt T) {ϖ} (g + θ)) =
      ⟨0, fun β => if G.InrD.submatId β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
        G.sgEval T.dep {ϖ} * s.A - θ * s.N - g * s.N⟩ := by
  change (⟨c T.o, fun β => if G.InrD.submatId β ∈ ({ϖ} : Finset T.ι) then 1 else 0, 0,
      G.sgEval T.dep {ϖ} * s.A - (g + θ) * s.N⟩ : G.DepTight T.dep (T.ι → K.C → ℤ)) = _
  rw [hz]
  congr 1
  ring
/-- 验证a.UnifDiff的上界。 -/
theorem elimAux_101 (hadm : ∀ v, a.UnifDiff (c v)) : ∀ o, a.UnifDiff (elimAux_102 c o)
  | none => fun l I => by
    change |(((0 : T.ι → K.C → ℤ) l I : ℤ) : ℝ)| ≤ _
    rw [Pi.zero_apply, Pi.zero_apply, Int.cast_zero, abs_zero]
    positivity
  | some v => hadm v
/-- 由And.intro推出a.SrLam。 -/
theorem depAux_100 {m : ℕ} (hadm : ∀ v, a.UnifDiff (c v)) {b : E.AtomRulesTh.RelativeAt T}
    (hb : E.AtomRulesTh.RelativeAt.SrLam T m b) : a.SrLam (depAux_129 c b) :=
  And.intro (hadm _) (And.intro hb.1 hb.2.1)
/-- 由accCard推出x.map。 -/
theorem depForAllData_2 {m : ℕ} (hadm : ∀ v, a.UnifDiff (c v)) {x : sm6 (E.AtomRulesTh.RelativeAt T)}
    (hx : x.ForAllA (E.AtomRulesTh.RelativeAt.SrLam T m)) : (x.map (depAux_129 c)).ForAllA a.SrLam :=
  sm6.ForAllA.accCard (q' := a.SrLam) (g := fun b => sm6.atom (depAux_129 c b))
    (fun _ hb => depAux_100 hadm hb) hx
/-- 验证depAux_129恒等式。 -/
theorem relativeInequalityAtEqElim {m : ℕ} (hz : c T.o = 0) (finsuppSingle_53 : ∀ v ∈ T.small, ExpLogCond_2 K a.q a.PrimrecConstCond (c v)) :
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
/-- 改写后证明saMvP2的上界。 -/
theorem depBound_20 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x : sm6 (E.AtomRulesTh.RelativeAt T)}
    (hw : saMvP2 x ≤ 35 * m ^ 3) :
    saMvP2 (x.map (depAux_129 c)) ≤ K.Q := by
  rw [PPM.WittGeo.atomSupEq, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))
/-- 改写后证明和式的上界。 -/
theorem depBound_21 {m : ℕ} (hQ : K.Q = 100 * m ^ 3) {x x' : sm6 (E.AtomRulesTh.RelativeAt T)}
    (hw : saMvP2 x + saMvP2 x' ≤ 35 * m ^ 3) :
    saMvP2 (x.map (depAux_129 c)) + saMvP2 (x'.map (depAux_129 c)) ≤ K.Q := by
  rw [PPM.WittGeo.atomSupEq, PPM.WittGeo.atomSupEq, hQ]
  exact hw.trans (Nat.mul_le_mul_right _ (by norm_num))
end FinRules
section primeAlgebraicNumbers
variable {A : SmMask} {T : FinRules} {K : RealDep A T.n} {a : DepPrimesMatrixDepData K T.dep T.τ} {Q' : ℕ} {M : A.psIdl}
  {y : T.V → T.ι → A.psIdl} {e : T.V → T.ι → ℕ}
/-- 取sigAux_7为⌊f.g * s.N * K.sig⌋₊。 -/
def sigAux_7 (s : PPM.UFRep) (K : RealDep A T.n) (f : Arithmetic.MatAct T.ι T.V) : ℕ := ⌊f.g * s.N * K.sig⌋₊
/-- 取sigAux_6为y r.z f.ϖ ^ sigAux_7 s K f。 -/
def sigAux_6 (y : T.V → T.ι → A.psIdl) (s : PPM.UFRep) (K : RealDep A T.n) (r : Arithmetic.SmRules T.ι T.V)
    (f : Arithmetic.MatAct T.ι T.V) : A.psIdl :=
  y r.z f.ϖ ^ sigAux_7 s K f
/-- 由hvAux.mvPIffVal推出r.z。 -/
theorem mDivisibility_7 (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules)
    {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ∣ M :=
  ((hvAux.mvPIffVal r hr) f hf).1
/-- 由hM推出r.z非零。 -/
theorem valueNeZero_570 (hM : M ≠ 0) (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) {r : Arithmetic.SmRules T.ι T.V}
    (hr : r ∈ T.rules) {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) : y r.z f.ϖ ≠ 0 := fun h =>
  hM (zero_dvd_iff.1 (h ▸ mDivisibility_7 hvAux hr hf))
/-- 由pow_ne_zero推出sigAux_6非零。 -/
theorem sigNeZero {s : PPM.UFRep} (hM : M ≠ 0) (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e)
    {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules) {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) :
    sigAux_6 y s K r f ≠ 0 :=
  pow_ne_zero _ (valueNeZero_570 hM hvAux hr hf)
/-- 由线性关系推出秩的上界。 -/
theorem tauMulLeOfLeOneLeftLe {s : PPM.UFRep} {m : ℕ} (hK : K.LamLowDepData) (hT : E.AtomRulesTh.OrderHypotheses T s m)
    (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules)
    {f : Arithmetic.MatAct T.ι T.V} (hf : f ∈ r.pl) : normFinrank (y r.z f.ϖ) ≤ K.J / 2 := by
  have h := ((hvAux.mvPIffVal r hr) f hf).2
  have hτ : (T.τ f.ϖ : ℝ) ≤ 1 := by exact_mod_cast hT.tau f.ϖ
  have hk : (0 : ℝ) ≤ 1 / (T.k : ℝ) := by positivity
  have hJA := hK.valuePos_3
  have h1 : ((T.τ f.ϖ : ℝ) - 1 / T.k) * K.J ≤ K.J :=
    mul_le_of_le_one_left hJA.le (by linarith)
  linarith
/-- 由Nat.floor_le推出sigAux_7的上界。 -/
theorem sigBound_2 (s : PPM.UFRep) (K : RealDep A T.n) (f : Arithmetic.MatAct T.ι T.V)
    (h : 0 ≤ f.g * s.N * K.sig) :
    (sigAux_7 s K f : ℝ) ≤ f.g * s.N * K.sig ∧ f.g * s.N * K.sig ≤ sigAux_7 s K f + 1 :=
  ⟨Nat.floor_le h, (Nat.lt_floor_add_one _).le⟩
variable {m₀ : A.psIdl} {equivFin2 : List T.V} {c : T.V → T.ι → K.C → ℤ}
/-- 逐点验证T.o为零。 -/
theorem valueEqZero_111 (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) (hc : DepAdmDepData a equivFin2 y e m₀ c) : c T.o = 0 :=
  funext fun l => hc.zero T.o l (congrFun hvAux.zero l)
/-- 由hl推出r.z为零。 -/
theorem valueEqZero_661 (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) (hc : DepAdmDepData a equivFin2 y e m₀ c)
    {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules) : ∀ l, r.ω l ≠ T.τ l → c r.z l = 0 := by
  intro l hl
  rcases hvAux.wt r hr l with h | ⟨-, h0⟩
  · exact absurd h hl
  · exact hc.zero r.z l h0
/-- 改写后证明K.val不等。 -/
theorem mulNeZeroPowNeZeroNe (hM : M ≠ 0) (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) (hc : DepAdmDepData a equivFin2 y e m₀ c)
    {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules) (hz : r.z ∈ equivFin2) {f : Arithmetic.MatAct T.ι T.V}
    (hf : f ∈ r.pl) : K.val (c r.z f.ϖ) ≠ 0 ∧ y r.z f.ϖ ∣ K.val (c r.z f.ϖ) := by
  rw [hc.val r.z hz f.ϖ]
  refine ⟨mul_ne_zero (mul_ne_zero hc.ne.1 (pow_ne_zero _ ?_)) (valueNeZero_570 hM hvAux hr hf),
    Dvd.intro_left _ rfl⟩
  exact Nat.cast_ne_zero.2 a.q.2.ne_zero
end primeAlgebraicNumbers
section Laws
variable {A : SmMask} {T : FinRules} {K : RealDep A T.n} {a : DepPrimesMatrixDepData K T.dep T.τ} {Q' : ℕ} {M m₀ : A.psIdl}
  {equivFin2 : List T.V} {y : T.V → T.ι → A.psIdl} {e : T.V → T.ι → ℕ} {c : T.V → T.ι → K.C → ℤ}
/-- 由线性关系推出秩的上界。 -/
theorem sumLeSig (V : a.DepSubMembershipFinDepData) (s : PPM.UFRep) (m : ℕ) (hK : K.LamLowDepData)
    (hT : E.AtomRulesTh.OrderHypotheses T s m) (honeA : RulesCond T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (hsh : NormFinrankDepCond K a.q M)
    (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ equivFin2 ∧ a.IntegralEqLogCond_2 r.ω)
    (hc : DepAdmDepData a equivFin2 y e m₀ c) (sigAux_8 : DepForAllDataCond_3 V) (diffExp : ∀ x : A.psIdl, 0 ≤ normFinrank x)
    (hOneBound_44 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q)
    {r : Arithmetic.SmRules T.ι T.V} (hr : r ∈ T.rules) (x x' : sm6 (E.AtomRulesTh.RelativeAt T))
    (hx : x.ForAllA (E.AtomRulesTh.RelativeAt.SrLam T m)) (hx' : x'.ForAllA (E.AtomRulesTh.RelativeAt.SrLam T m))
    (hw : saMvP2 x + saMvP2 x' ≤ 35 * m ^ 3)
    (hβ : ∀ β, (x.eval fun b => V.val (depAux_129 c b)) ≤
      V.val (depAux_129 c ⟨0, 0, Pi.single β 1, 0⟩))
    (hCutEqMin : ((x.eval fun b => V.val (depAux_129 c b)) ⊔ (x'.eval fun b => V.val (depAux_129 c b))) ⊓
      V.val (depAux_129 c (G.UFRep.evRange T.dep s r.ω r.γ)) ≤ (x'.eval fun b => V.val (depAux_129 c b))) :
    ((r.pl.map fun f => normFinrank (y r.z f.ϖ) / K.J * (f.g * s.N)).sum - r.γ * s.N) *
        RLat.rel (x.eval fun b => V.val (depAux_129 c b)) (x'.eval fun b => V.val (depAux_129 c b)) ≤
      (r.pl.map fun f => A.B.indepCondNorm a.q (sigAux_6 y s K r f) (x.eval fun b => V.val (depAux_129 c b))
          (x'.eval fun b => V.val (depAux_129 c b)) / (K.sig * K.J)).sum -
        a.matDep2 (c r.z) (x.eval fun b => V.val (depAux_129 c b)) / (K.sig * K.J) -
        a.matDep2 0 (x'.eval fun b => V.val (depAux_129 c b)) / (K.sig * K.J) +
          1 / (1200 * (m : ℝ) ^ 6) := by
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
    obtain ⟨-, hg0, hgQCore⟩ := (hOneBound_44 r hr).2 f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.sigPosAux.le
    obtain ⟨hG1Core, hG2Core⟩ := sigBound_2 s K f hx0
    have hG0Aux : (0 : ℝ) ≤ sigAux_7 s K f := Nat.cast_nonneg _
    have hValueNonneg_30 := hK.logDetEqMax.2.1
    have hEDistinct := (hsh _ (sigAux_7 s K f) (mDivisibility_7 hvAux hr hf)).2
    have hix := (K.S.bGt.len.index a.q (sigAux_6 y s K r f) _ _ ⊥
      (sigNeZero hM hvAux hr hf) hW hW').2.2
    have hValueNonneg_33 := tauMulLeOfLeOneLeftLe hK hT hvAux hr hf
    have hGLeLam : (sigAux_7 s K f : ℝ) * K.S.memOfValuationLeOne ≤ K.Q * K.sig * K.S.memOfValuationLeOne :=
      mul_le_mul_of_nonneg_right (hG1Core.trans (mul_le_mul_of_nonneg_right hgQCore hK.sigPosAux.le)) hValueNonneg_30
    have hPowLeJ_5 := sigLeMul hK
    obtain ⟨hClosedBallMembership, hX1⟩ := relNonneg_2 (x.eval fun b => V.val (depAux_129 c b))
      (x'.eval fun b => V.val (depAux_129 c b))
    exact mulLeLen hK.sigPosAux hK.valuePos_3 hClosedBallMembership hX1 (diffExp _) hG0Aux hValueNonneg_30 hG2Core hEDistinct hix hL
      (e' := 2 * (K.tiA 2 * K.J)) (by linarith) (by linarith)
  · rw [hplAux] at hlen
    simp at hlen
/-- 按条件分段定义subDep_5。 -/
def subDep_5 (V : a.DepSubMembershipFinDepData) (s : PPM.UFRep) (m : ℕ) (hK : K.LamLowDepData)
    (hT : E.AtomRulesTh.OrderHypotheses T s m) (honeA : RulesCond T) (hQ : K.Q = 100 * m ^ 3) (hM : M ≠ 0)
    (hsh : NormFinrankDepCond K a.q M)
    (hvAux : AdmLogSmallMachineData T Q' K.J a.q M y e) (hS : ∀ r ∈ T.rules, r.z ∈ equivFin2 ∧ a.IntegralEqLogCond_2 r.ω)
    (hc : DepAdmDepData a equivFin2 y e m₀ c) (htop : DepForAllDataCond_4 V) (depCond_7 : DepCond_12 V) (hcon : DepSigCond V)
    (sigAux_8 : DepForAllDataCond_3 V) (diffExp : ∀ x : A.psIdl, 0 ≤ normFinrank x)
    (hOneBound_44 : ∀ r ∈ T.rules, (∀ l, r.ω l ≤ 1) ∧
      ∀ f ∈ r.pl, T.dep f.ϖ = 1 ∧ 0 ≤ f.g * s.N ∧ f.g * s.N ≤ K.Q) :
    E.AtomRulesTh.RelativeAr T s m (fun v l => normFinrank (y v l) / K.J) (35 * m ^ 3)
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
    obtain ⟨hDepPos_3, hg0, hgQCore⟩ := hplAux f hf
    have hx0 : 0 ≤ f.g * s.N * K.sig := mul_nonneg hg0 hK.sigPosAux.le
    obtain ⟨hNeA, hdvd⟩ := mulNeZeroPowNeZeroNe hM hvAux hc hr (hS r hr).1 hf
    have h := hcon (c r.z) f.ϖ (y r.z f.ϖ) (sigAux_7 s K f) (f.g * s.N)
      (G.sgEval T.dep {f.ϖ} * s.A - r.θ * s.N)
      (fun β => if G.InrD.submatId β ∈ ({f.ϖ} : Finset T.ι) then 1 else 0)
      (hc.adm r.z) hDepPos_3 hNeA hdvd (hsh _ _ (mDivisibility_7 hvAux hr hf)).1 hgQCore (sigBound_2 s K f hx0).1
      (sigBound_2 s K f hx0).2 (fun β => by simp only [Finset.mem_singleton])
    rw [← depEqSubmatrixEq (valueEqZero_111 hvAux hc) s f.ϖ f.g r.θ] at h
    exact divLeIffLe (mul_pos hK.sigPosAux hK.valuePos_3) h (mulLeSig hK hQ).1
  bLeFinrank r hr x x' hx hx' _ _ hw hβ hCutEqMin :=
    sumLeSig V s m hK hT honeA hQ hM hsh hvAux hS hc sigAux_8 diffExp hOneBound_44 hr x x' hx hx' hw hβ hCutEqMin
end Laws
end DepOrderReductionHypothesesCond
open DepOrderReductionHypothesesCond in
/-- 由logMax_18推出该结论。 -/
theorem hshapeEquivFin : DepCondLiouvilleCond_8 := by
  intro logMax_18 hshapeCore A T K a V s m Q' M m₀ equivFin2 y e c hK hT honeA hQ hM hsh hvAux hS hc htop depCond_7 hcon
    sigAux_8
  obtain ⟨-, -, -, hOneBound_44, -⟩ := hshapeCore T K s m hT hQ
  exact ⟨subDep_5 V s m hK hT honeA hQ hM hsh hvAux hS hc htop depCond_7 hcon sigAux_8
      (fun x => (logMax_18 x x).1) hOneBound_44,
    fun x => congrArg RLat.val (sm6.eval17 V.val (depAux_129 c) x).symm⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end

/- P.M86673 -/
/- 传递数域的高度估计，控制提升时的误差。 -/
section
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 ZModCond)
open Arithmetic.E.UFRep (eNNRealId)
variable {A : SmMask} {n : ℕ} {L : LiftData A n}
/-- 由线性关系推出L.U的上界。 -/
private theorem hmarkedLe (h : L.FieldEqSubmatrixCond) : (2 : ℝ) ≤ L.U := by
  have hmarkedCore : (100 : ℝ) ≤ L.U := by exact_mod_cast h.arithAllDegreesFormLe.1
  linarith
/-- 由hmarkedLe推出幂的上界。 -/
private theorem powBoundAux_917 (h : L.FieldEqSubmatrixCond) {k : ℕ} (hk : 0 < k) : (2 : ℝ) ≤ (L.U : ℝ) ^ k :=
  (hmarkedLe h).trans (le_self_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (hmarkedLe h)) hk.ne')
/-- 由one_le_pow₀推出幂的上界。 -/
private theorem oneLeLam (h : L.FieldEqSubmatrixCond) (k : ℕ) : (1 : ℝ) ≤ (L.U : ℝ) ^ k :=
  one_le_pow₀ ((by norm_num : (1 : ℝ) ≤ 2).trans (hmarkedLe h))
/-- 由oneLeLam推出L.S.lam的上界。 -/
private theorem lamBound_3 (h : L.FieldEqSubmatrixCond) : (1 : ℝ) ≤ L.S.lam := (oneLeLam h 30).trans h.lam.1
/-- 由线性关系推出L.J非负。 -/
private theorem valueNonneg_113 (h : L.FieldEqSubmatrixCond) : 0 ≤ L.J := by
  have hx : (0 : ℝ) ≤ L.x := (Nat.cast_nonneg _).trans h.size.2.2.2
  exact (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (by linarith [h.size.2.2.1])).trans h.size.1
/-- 由div_nonneg推出L.h非负。 -/
private theorem valueNonneg_58 (h : L.FieldEqSubmatrixCond) : 0 ≤ L.h :=
  div_nonneg (mul_nonneg (sq_nonneg _) (valueNonneg_113 h)) (pow_nonneg (Nat.cast_nonneg _) _)
/-- 由mul_nonneg推出L.top非负。 -/
private theorem topNonneg_2 (h : L.FieldEqSubmatrixCond) : 0 ≤ L.top :=
  mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) (valueNonneg_113 h)
/-- 整理多项式得乘积的上界。 -/
private theorem mulLeTop_7 (h : L.FieldEqSubmatrixCond) {c : ℕ} (hc : c ≤ L.U) :
    (c : ℝ) * L.h ≤ L.top := by
  have hh : L.h ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    div_le_self (mul_nonneg (sq_nonneg _) (valueNonneg_113 h)) (oneLeLam h 3)
  calc (c : ℝ) * L.h ≤ L.U * ((L.S.lam : ℝ) ^ 2 * L.J) :=
        mul_le_mul (by exact_mod_cast hc) hh (valueNonneg_58 h) (Nat.cast_nonneg _)
    _ = L.top := by rw [LiftData.top]; ring
/-- 由线性关系推出L.S.SmH。 -/
private theorem finLab_2 (h : L.FieldEqSubmatrixCond) {y : A.M.F} {E : ℝ} (hy : A.FamInter L.ρ E y)
    (hE : E ≤ 2 * L.top) : L.S.SmH y := by
  obtain ⟨fin, lab, hD⟩ := hy
  have hρ : L.ρ ≤ L.S.ratFuncSubmodule :=
    (Nat.le_mul_of_pos_left _ (pow_pos (by linarith [h.arithAllDegreesFormLe.1]) 15)).trans h.low.1
  have hMaxBound_2 : 2 * L.top ≤ L.S.TrdegOverCondition :=
    (mul_le_mul_of_nonneg_right (powBoundAux_917 h (by norm_num : 0 < 16)) (topNonneg_2 h)).trans
      h.low.2.1
  exact ⟨fin, BinFm.IntStep.mono lab hρ, hD.trans (hE.trans hMaxBound_2)⟩
/-- 由多项式不等式推出L.S.lamBinEnt的上界。 -/
private theorem leOrGtMulNonposOfNonposOfNonnegLe (h : L.FieldEqSubmatrixCond) : L.S.lamBinEnt ≤ L.h := by
  rcases le_or_gt L.S.c₀ 0 with hc | hc
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)).trans (valueNonneg_58 h)
  have hR : (1 : ℝ) ≤ L.S.ratFuncSubmodule := by exact_mod_cast L.S.one_le
  have hNormLeExp : (0 : ℝ) < (L.U : ℝ) ^ 3 := pow_pos (by linarith [hmarkedLe h]) 3
  have hsq : (L.S.ratFuncSubmodule : ℝ) ^ 2 ≤ (L.S.ratFuncSubmodule : ℝ) ^ 3 := pow_le_pow_right₀ hR (by norm_num)
  have hAlgebraMapEqMulLeMul : 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 60 := by
    have := powBoundAux_917 h (by norm_num : 0 < 57)
    calc 2 * (L.U : ℝ) ^ 3 ≤ (L.U : ℝ) ^ 57 * (L.U : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right this hNormLeExp.le
      _ = (L.U : ℝ) ^ 60 := by ring
  have hc₀ : 0 ≤ L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3 := by positivity
  have hJA : L.J ≤ (L.S.lam : ℝ) ^ 2 * L.J :=
    le_mul_of_one_le_left (valueNonneg_113 h) (one_le_pow₀ (lamBound_3 h))
  rw [LiftData.h, le_div_iff₀ hNormLeExp, SubRead.lamBinEnt]
  calc 2 * L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 2 * (L.U : ℝ) ^ 3
      ≤ 2 * (L.U : ℝ) ^ 3 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) := by
        have k : 0 ≤ 2 * L.S.c₀ * (L.U : ℝ) ^ 3 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsq k]
    _ ≤ (L.U : ℝ) ^ 60 * (L.S.c₀ * (L.S.ratFuncSubmodule : ℝ) ^ 3) := mul_le_mul_of_nonneg_right hAlgebraMapEqMulLeMul hc₀
    _ ≤ L.J := h.powLeAdd
    _ ≤ _ := hJA
/-- 由线性关系推出L.S.algIndepEqZero的上界。 -/
private theorem submatrixLeTrace (h : L.FieldEqSubmatrixCond) : L.S.algIndepEqZero ≤ L.ε / 2 := by
  have hMinGt_2 : (0 : ℝ) < (L.U : ℝ) ^ 5 := pow_pos (by linarith [hmarkedLe h]) 5
  have h2 : 2 ≤ L.ε := by
    rw [LiftData.ε, le_div_iff₀ hMinGt_2]
    calc 2 * (L.U : ℝ) ^ 5 ≤ (L.U : ℝ) ^ 25 * (L.U : ℝ) ^ 5 :=
          mul_le_mul_of_nonneg_right (powBoundAux_917 h (by norm_num)) hMinGt_2.le
      _ = (L.U : ℝ) ^ 30 := by ring
      _ ≤ L.S.lam := h.lam.1
  linarith [h.low.2.2.1]
/-- 由h0推出L.S.lamBinEntropy_2的上界。 -/
private theorem addBound_132 (h : L.FieldEqSubmatrixCond) (h0 : 0 ≤ L.S.lamBinEntropy_2) : L.S.lamBinEntropy_2 ≤ L.μ₁ :=
  (le_mul_of_one_le_left h0 (oneLeLam h 15)).trans h.lamBinEntropy_2.1
/-- 逐步推得指数的上界。 -/
private theorem spanLeW (h : L.FieldEqSubmatrixCond) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π := by
  have hk' : (k : ℝ) ≤ L.N := by exact_mod_cast hk
  have he := (Real.exp_pos (n * L.S.memOfValuationLeOne - L.x)).le
  calc 2 * (k : ℝ) * Real.exp (n * L.S.memOfValuationLeOne - L.x)
      ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.memOfValuationLeOne - L.x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (powBoundAux_917 h (by norm_num)) hk' (Nat.cast_nonneg _)
          (pow_nonneg (Nat.cast_nonneg _) _)) he
    _ ≤ L.π := h.arithmeticOrder.2.2.1
/-- 由线性关系推出指数的上界。 -/
private theorem maxBound_18 (h : L.FieldEqSubmatrixCond) {k : ℕ} (hk : k ≤ L.N) :
    2 * (k : ℝ) * Real.exp (-L.x) ≤ L.π := by
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)) (spanLeW h hk)
  have : 0 ≤ (n : ℝ) * L.S.memOfValuationLeOne := mul_nonneg (Nat.cast_nonneg _) h.arithmeticOrder.2.2.2.1
  linarith
/-- 逐点验证该结论。 -/
theorem transferFinish : HeightTransferCond_25 := by
  intro finishAux transfer finishAux_6 finishAux_5 finish A n L hL 𝒜 σ _ _ _ _ 𝒜' σ' _ _ _ _
    z z' w w' a a' D D' c c' hD hD' ok lift lift' Z hZImpl
  have K := finishAux L.S
  have hInlEqArith : LocMes (Z ∘ Sum.inl) z 0 := Arithmetic.E.arithElimInr.1 Z _ 0 hZImpl .inl
  have hInrEqArith : LocMes (Z ∘ Sum.inr) z' 0 := Arithmetic.E.arithElimInr.1 Z _ 0 hZImpl .inr
  obtain ⟨y₁, obj₁, hObjLift_2⟩ := lift _ hInlEqArith
  obtain ⟨y₂, obj₂, hObjLift⟩ := lift' _ hInrEqArith
  have hc : (c : ℝ) + c' ≤ L.U := by exact_mod_cast ok.logLeRk
  have hc₁ : c ≤ L.U := (Nat.le_add_right c c').trans ok.logLeRk
  have hc₂ : c' ≤ L.U := (Nat.le_add_left c' c).trans ok.logLeRk
  have ht := ok.ht
  have hLow4 : L.S.SmH y₁ := finLab_2 hL obj₁ (by linarith [mulLeTop_7 hL hc₁])
  have hLow5 : L.S.SmH y₂ := finLab_2 hL obj₂ (by linarith [mulLeTop_7 hL hc₂])
  obtain ⟨hZeroSmul, hTransfer_13, hTransfer_12⟩ := transfer L.S y₁ y₂ hLow4 hLow5
  have rep : L.S.SmBd Z (inlInr_4 w w') (inlInr_5 a a') ((APF.RMA.box (y₁) (y₂)))
      (c * L.ε + c' * L.ε + L.S.algIndepEqZero) (90 * L.π) (c * L.μ₁ + c' * L.μ₁ + L.S.lamBinEntropy_2) := by
    refine K.mono (K.and (K.and hObjLift_2 hObjLift) hTransfer_12) le_rfl fun P hP hq => ?_
    obtain ⟨⟨r₁, r₂⟩, -, t, -⟩ := hq
    have r := finishAux_5 L.S P (Z ∘ Sum.inl) (Z ∘ Sum.inr) w w' a a' y₁ y₂ _ _ _ _ hP
      (fun α => hZImpl.1 _) (fun α => hZImpl.1 _) r₁ r₂ t
    rw [Sum.elim_comp_inl_inr] at r
    obtain ⟨fr, opTgt⟩ := r
    refine ⟨fr, fun E hE => opTgt E ?_⟩
    obtain ⟨u, valLtOne3⟩ := hE
    exact ⟨u, valLtOne3.trans (by linarith [hL.arithmeticOrder.1])⟩
  have evalEqZero_3 : L.S.GradedFam Z L.π := by
    intro P hP
    obtain ⟨E, u, valLtOne3⟩ := (finishAux_6 Z _ L.x hZImpl).1 L.S ok.exists_ne_zero_ne_one P hP
    exact ⟨E, u, valLtOne3.trans (spanLeW hL ok.card)⟩
  obtain ⟨g, hg⟩ := (finishAux_6 Z _ L.x hZImpl).2 ∅ (fun _ _ => 0) (fun _ => by intro _ _ _; rfl)
    (fun _ _ _ => rfl) fun _ _ _ => by simpa using (Real.exp_pos _).le
  have e : eNNRealId (fun v => v + (fun _ _ => (0 : ℤ)) v) Z = Z := by
    funext β ω
    simp [eNNRealId]
  rw [e] at hg
  have off : saMvP (submAux_21 g (eNNRealId id Z)) Z L.π := le_trans hg (maxBound_18 hL ok.card)
  have hDle : A.D ((APF.RMA.box (y₁) (y₂))) ≤ ((1 : ℝ≥0) : ℝ) * (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h) := by
    obtain ⟨-, -, d₁⟩ := obj₁
    obtain ⟨-, -, d₂⟩ := obj₂
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [leOrGtMulNonposOfNonposOfNonnegLe hL]
  obtain ⟨hIntegrableOnGtRel_2, -, -⟩ := obj₁
  obtain ⟨hIntegrableOnGtRel, -, -⟩ := obj₂
  obtain ⟨y, hFinishInlInr_2, hFinishInlInr⟩ := finish L hL Z Z id (inlInr_4 w w') (inlInr_4 w w')
    (inlInr_5 a a') ((APF.RMA.box (y₁) (y₂))) g 1 (D + D' + ((c + c' + 1 : ℕ) : ℝ) * L.h)
    (c * L.ε + c' * L.ε + L.S.algIndepEqZero) (c * L.μ₁ + c' * L.μ₁ + L.S.lamBinEntropy_2)
    one_pos (hIntegrableOnGtRel_2.box hIntegrableOnGtRel) hDle (by rw [one_smul, NNReal.coe_one, one_mul]; exact rep) evalEqZero_3 hZImpl.1 off
    ⟨⟨fun _ _ => rfl, Function.surjective_id⟩, fun _ _ => rfl⟩ ok.card ok.sum
  refine ⟨y, hFinishInlInr_2, K.mono hFinishInlInr (by push_cast; linarith [addBound_132 hL hTransfer_13]) fun P _ hq => ?_⟩
  obtain ⟨fr, opTgt⟩ := hq
  exact ⟨fr, fun E hE => (opTgt E hE).trans (by push_cast; linarith [submatrixLeTrace hL])⟩
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard
open Arithmetic.E (sm16 LocMes saMvP submAux_21 DependsMes)
open Arithmetic.E.UFRep (eNNRealId)
namespace ElimLogCond_2
variable {𝒜 : Type}
/-- 逐点定义inlInr_50。 -/
def inlInr_50 (u : ℕ) (v : 𝒜 ⊕ 𝒜 → ℤ) : 𝒜 → ℤ := fun α => v (.inl α) + u * v (.inr α)
/-- 逐点验证ValFinty。 -/
theorem inlInr_73 (u : ℕ) : ValFinty (inlInr_50 (𝒜 := 𝒜) u) := by
  refine ⟨fun v v' => ?_, fun v => ⟨Sum.elim v 0, ?_⟩⟩
  · funext α
    simp only [inlInr_50, Pi.add_apply]
    ring
  · funext α
    simp [inlInr_50]
/-- 整理多项式得TopBotCond。 -/
theorem inlInrGtElim [Fintype 𝒜] {R : Type} [CommRing R] (u : ℕ) (w : 𝒜 → R) :
    TopBotCond (inlInr_50 u) (fun _ : Unit => w) fun _ : Unit => Sum.elim w fun l => u * w l := by
  refine ⟨inlInr_73 u, fun _ v => ?_⟩
  simp only [natDeg, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, inlInr_50,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  push_cast
  ring
/-- 改写后证明LocMes。 -/
theorem leOfEq {β : Type} [Fintype β] {V : β → sm16} {w : β → ℝ} {I : Finset MAI}
    (h : DependsMes V w I) : LocMes V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, valEqZero39])⟩
end ElimLogCond_2
open ElimLogCond_2 in
/-- 由多项式不等式推出CardCondCond_6。 -/
theorem finishHlift : CardCondCond_6 := by
  intro finishAux finishAux_3 finishAux_6 finishAux_10 finish A n L hL 𝒜 _ _ z z₁ w a u D c hok hu hz hlift
    Z hZImpl
  obtain ⟨-, -, -, -, -, -, -, boxMeasureEq, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    arithElimInr_2, -, -, -, hZLoc⟩ := Arithmetic.E.arithElimInr
  set z₂ : 𝒜 ⊕ 𝒜 → ℝ := Sum.elim z₁ fun α => z α - Real.log u with hz₂
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast hL.arithAllDegreesFormLe.1
  have hpowA : (100 : ℝ) ≤ (L.U : ℝ) ^ 20 :=
    hU.trans (le_self_pow₀ (by linarith) (by norm_num))
  have hcard : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) ≤ L.N := by exact_mod_cast hok.card
  have hexpAux : Real.exp (-L.x) ≤ Real.exp (n * L.S.memOfValuationLeOne - L.x) :=
    Real.exp_le_exp.2 (by nlinarith [hL.arithmeticOrder.2.2.2.1, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hIsProbabilityMeasureEqUnfold := hL.arithmeticOrder.2.2.1
  have hcard2 : (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) = 2 * Fintype.card 𝒜 := by
    rw [Fintype.card_sum]; push_cast; ring
  have inlInr : (0 : ℝ) ≤ L.N := le_trans (Nat.cast_nonneg _) hcard
  have he0 := (Real.exp_pos (n * L.S.memOfValuationLeOne - L.x)).le
  have finsuppSingle_53 : 20 * (Fintype.card 𝒜 : ℝ) * Real.exp (-L.x) ≤ L.π := by
    have h1 : 20 * (Fintype.card 𝒜 : ℝ) ≤ (L.U : ℝ) ^ 20 * L.N := by nlinarith
    calc _ ≤ (L.U : ℝ) ^ 20 * L.N * Real.exp (n * L.S.memOfValuationLeOne - L.x) :=
          mul_le_mul h1 hexpAux (Real.exp_pos _).le (by positivity)
      _ ≤ L.π := hIsProbabilityMeasureEqUnfold
  have hCardEqBy_49 : 2 * (Fintype.card (𝒜 ⊕ 𝒜) : ℝ) * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π := by
    refine le_trans ?_ hIsProbabilityMeasureEqUnfold
    exact mul_le_mul_of_nonneg_right (by nlinarith) he0
  have hJA : 0 ≤ L.J := by
    have := hL.size.1
    have : 0 ≤ L.H + L.x := by
      linarith [hL.size.2.2.1, hL.size.2.2.2, (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]
    nlinarith [pow_nonneg (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U) 36]
  have hh : 0 ≤ L.h := by unfold LiftData.h; positivity
  have hε : 0 ≤ L.ε := by unfold LiftData.ε; positivity
  have hμ : 0 ≤ L.μ₁ := le_trans (by positivity) hL.lamBinEntropy_2.2.2.1
  obtain ⟨V, I, -, hV⟩ := boxMeasureEq (∅ : Finset MAI) z₂
  have hVc : LocMes V z₂ 0 := leOfEq hV
  obtain ⟨y, hy, hLevelMapEqBy⟩ := hlift V hVc
  have prodMulDistribHprod := finishAux_10 V z z₁ u L.x hu (by linarith [hL.size.2.2.1, hL.size.2.2.2,
    (Nat.cast_nonneg L.U : (0 : ℝ) ≤ L.U)]) hVc hz
  have happ : eNNRealId (fun v α => v (.inl α) + u * v (.inr α)) V = eNNRealId (inlInr_50 u) V := rfl
  rw [happ] at prodMulDistribHprod
  obtain ⟨g, hg⟩ := hZLoc _ Z z _ 0 prodMulDistribHprod hZImpl
  have hoff : saMvP (submAux_21 g (eNNRealId (inlInr_50 u) V)) Z L.π := by
    unfold saMvP at hg ⊢
    linarith
  have hfam : L.S.GradedFam V L.π := by
    intro P hP
    obtain ⟨E, hE⟩ := (finishAux_6 V z₂ L.x hVc).1 L.S hok.exists_ne_zero_ne_one P hP
    exact ⟨E, arithElimInr_2 _ V E _ _ hE hCardEqBy_49⟩
  have hrep : L.S.SmBd V (fun _ : Unit => Sum.elim w fun l => u * w l) ((1 : ℝ≥0) • a) y
      (1 * (c * L.ε)) (90 * L.π) (c * L.μ₁) := by
    rw [one_smul, one_mul]
    refine (finishAux L.S).mono hLevelMapEqBy le_rfl fun P hP hq => ?_
    exact (finishAux_3 L.S P V _ a y _ _ hP hq).opTgt y _ _ (by rw [dist_self, zero_add])
      (by linarith [hL.arithmeticOrder.1])
  have hD : A.D y ≤ (1 : ℝ≥0) * (D + ((c + 1 : ℕ) : ℝ) * L.h) := by
    rw [NNReal.coe_one, one_mul]
    push_cast
    linarith [hy.2.2]
  obtain ⟨y', hy', hHy_5⟩ :=
    finish L hL V Z (inlInr_50 u) _ (fun _ : Unit => w) a y g 1 _ _ _ one_pos
    hy.1 hD hrep hfam (fun α => hVc.1 α) hoff (inlInrGtElim u w)
    (by have := hok.card; rw [Fintype.card_sum] at this; omega) hok.sum
  refine ⟨y', hy', (finishAux L.S).mono hHy_5 ?_ fun P hP hq => ?_⟩
  · push_cast
    nlinarith
  · refine (finishAux_3 L.S P Z _ a y' _ _ hP hq).opTgt y' _ _ ?_ le_rfl
    rw [dist_self, zero_add]
    push_cast
    linarith
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
noncomputable section
namespace Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
open NumberField Module Arithmetic.modularCard
variable {F : Type} [Field F] [NumberField F]
/-- 由discr推出logRootDiscriminant非负。 -/
private theorem valueNonneg_48 : 0 ≤ logRootDiscriminant F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)
/-- 由多项式不等式推出对数的上界。 -/
private theorem logBound_462 : 4 * (1 + Real.log (finrank ℚ F)) ^ 2 ≤ logFinrank_2 F := by
  have := valueNonneg_48 (F := F)
  unfold logFinrank_2
  nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
/-- 由positivity推出logFinrank_2非负。 -/
private theorem valueNonneg_211 : 0 ≤ logFinrank_2 F :=
  le_trans (by positivity) (logBound_462 (F := F))
/-- 由整数约束推出幂的上界。 -/
private theorem clogLeMul (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (d + 1) ≤ 4 * d := by
  have h := Nat.pow_pred_clog_lt_self 2 (x := d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < d + 1 at h
  omega
/-- 化简后证明所需的e存在。 -/
private theorem emptyEq_7 {d r : ℕ} (h : d + 1 ≤ 2 ^ r) :
    ∃ e : Option (Fin d) ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option (Fin d) ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩
/-- 化简后证明localHeight为零。 -/
private theorem valueEqZero_330 : localHeight (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [localHeight, h]
/-- 化简后证明localHeight为零。 -/
private theorem valueEqZero_390 : localHeight (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [localHeight, h]
/-- 改写后证明共轭绝对值的上界。 -/
private theorem houseLeExp (x : 𝓞 F) : house (x : F) ≤ Real.exp (localHeight x) := by
  rw [localHeight, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _
/-- 由多项式不等式推出localHeight的上界。 -/
private theorem oneLeExpExpLe {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (hω : BasisFinrankHouseGramSchmidtData F ω)
    (j : Fin (finrank ℚ F)) : localHeight (ω j) ≤ logFinrank_2 F := by
  have hS : 1 ≤ expLog F := Real.one_le_exp (by positivity)
  have hD : 1 ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp valueNonneg_48
  calc localHeight (ω j) ≤ Real.log (expLog F * Real.exp (logRootDiscriminant F)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (one_le_mul_of_one_le_of_one_le hS hD) (hω.normLeHeight j))
    _ = 4 * (1 + Real.log (finrank ℚ F)) ^ 2 + logRootDiscriminant F := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, expLog, Real.log_exp]
    _ ≤ logFinrank_2 F := by
        unfold logFinrank_2
        nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
/-- 分情形证明TypCondCond。 -/
theorem basisFinrank_2 : TypCondCond := by
  intro basis F _ _
  classical
  obtain ⟨ω, hω⟩ := basis F
  have hd0Aux : 0 < finrank ℚ F := finrank_pos
  obtain ⟨e, he⟩ := emptyEq_7 (d := finrank ℚ F) (r := Nat.clog 2 (finrank ℚ F + 1))
    (Nat.le_pow_clog (by norm_num) _)
  let m : Option (Fin (finrank ℚ F)) → 𝓞 F := fun o => o.elim 1 fun j => ω j
  refine ⟨⟨Nat.clog 2 (finrank ℚ F + 1), clogLeMul _ hd0Aux, Function.extend e m 0, ?_, ?_, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · intro I
    by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      cases o with
      | none => exact valueEqZero_330.trans_le valueNonneg_211
      | some j => exact oneLeExpExpLe hω j
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, valueEqZero_390]
      exact valueNonneg_211
  · intro x
    let c : Option (Fin (finrank ℚ F)) → ℤ := fun o => o.elim 0 fun j => ω.repr x j
    refine ⟨Function.extend e c 0, ?_, ?_, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option]
      · simp only [e.injective.extend_apply, c, m, Option.elim, Int.cast_zero, zero_mul, zero_add]
        conv_lhs => rw [← ω.sum_repr x]
        simp [zsmul_eq_mul]
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · rintro rfl
      funext I
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o <;> simp [c]
      · rw [Function.extend_apply' _ _ _ h]
    · intro I
      have hpos : 0 ≤ Real.exp (logFinrank_2 F + localHeight x) := (Real.exp_pos _).le
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o with
        | none => simpa [c] using hpos
        | some j =>
          have hS : expLog F ≤ Real.exp (logFinrank_2 F) :=
            Real.exp_le_exp.2 logBound_462
          calc |((ω.repr x j : ℤ) : ℝ)| ≤ expLog F * house (x : F) := hω.hReprLeExpLog x j
            _ ≤ Real.exp (logFinrank_2 F) * Real.exp (localHeight x) :=
              mul_le_mul hS (houseLeExp x) (house_nonneg _) (Real.exp_pos _).le
            _ = Real.exp (logFinrank_2 F + localHeight x) := (Real.exp_add _ _).symm
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos
end Arithmetic.AllDegreesForm.BigOperatorsLam.BddDegA
end
end
