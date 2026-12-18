import Conjectures.Goldbach.AlreadFieldsGeneral.ScaleRegimes
import Conjectures.Goldbach.AlreadFieldsGeneral.UltralimitSequences
import Conjectures.Goldbach.AlreadFieldsGeneral.Ultralimits2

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

/- P.M15416 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.Lift
open RMA CAT0
section Cone
variable {X : Type} [MetricSpace X] [RMA X] [CAT0 X] [MulAction MixRen X] [IsIsometricSMul MixRen X]
  [SMulCommClass MixRen ℝ≥0 X]
end Cone
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {C₀ : ℕ}
/-- 清分母后证明幂的上界。 -/
private theorem powBd183 {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have hAlgNeZero : 0 < l := by linarith
  have inlInr : 0 < N := lt_of_lt_of_le (by positivity) hN
  calc 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ l * ((l ^ c) ^ 2 / l ^ (5 * c + 1)) / l⁻¹ ^ c := by gcongr
    _ = (l⁻¹ ^ c) ^ 2 := by
      simp only [inv_pow]
      field_simp
      ring
/-- 由多项式不等式推出所需的C'存在。 -/
theorem bLeIsRat2 (hA : NumMap d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (S : Subgroup MixRen) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (projA S v) ≤ 2 * s.tiA c ∧
      EvalGtNcard (2 * s.tiA c) fun p : sm12 C₀ s.J => dist (A.reduceFil p.1 w) (projA S (A.reduceFil p.1 v)) ≤ 2 * s.tiA c := by
  obtain ⟨C', hC'⟩ := bLeIsRat3 hA h₀ (5 * c + 2)
  refine ⟨C', ?_⟩
  filter_upwards [hC', cLeLam 3, antitoneBd] with s mean hl ⟨_, _, pos, anti⟩ S _ v R B hvAux hR hB
  have := Fintype.ofFinite S
  have h1 : 1 ≤ s.lam := by linarith
  set N := ⌈s.lam ^ (5 * c + 1)⌉₊
  have low : s.lam ^ (5 * c + 1) ≤ N := Nat.le_ceil _
  have hN : 0 < N := Nat.ceil_pos.2 (by positivity)
  have up : (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have : (N : ℝ) < s.lam ^ (5 * c + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have : 1 ≤ s.lam ^ (5 * c + 1) := one_le_pow₀ h1
    rw [pow_succ s.lam (5 * c + 1)]
    nlinarith
  have hv0Aux : radius v ≤ R := (hvAux.range.filterLeB A.mass).1
  have small := powBd183 hl ((valNN v).trans hv0Aux) hR low
  have hOneBd28 : s.tiA c ≤ 1 := by simpa [Sc.tiA] using anti (Nat.zero_le c)
  have hAddEqAnti : s.tiA (5 * c + 2) ≤ s.tiA c := anti (by omega)
  obtain ⟨θ, hθ, hPMembership_2⟩ := EvalGtNcard.choice (C₀ := C₀) (J := s.J) (ε' := 0)
    (fun θ : Fin N → S => dist (spanList (lift7 θ v) N) (projA S v) ^ 2)
    (fun θ p => dist (spanList (lift7 θ (A.reduceFil p.1 v)) N) (projA S (A.reduceFil p.1 v)) ^ 2)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (distLePow S hv0Aux hN) (pos c)
    (EvalGtNcard.filterH le_rfl fun p => distLePow S ((resE2 p.1 v).2.trans_le hv0Aux) hN)
  have rat : ∀ i < N, IsRat d (lift7 θ v i) R B := fun i hi => by
    rw [lift7, dite_eq_left hi]
    exact hvAux.g hA _
  obtain ⟨w, hw, opTgt, hMeanRat⟩ := mean _ N R B hN rat up (hR.trans (pow_le_pow_right₀ h1 (by omega))) hB
  refine ⟨w, hw, ?_, (hMeanRat.depGt hPMembership_2).mono (by linarith) fun p ⟨h₁, h₂⟩ => ?_⟩
  · have : dist (spanList (lift7 θ v) N) (projA S v) ≤ s.tiA c :=
      (sq_le_sq₀ dist_nonneg (pos c).le).1 (hθ.trans ((le_div_self (by positivity) (pos c) hOneBd28).trans small))
    linarith [dist_triangle w (spanList (lift7 θ v) N) (projA S v)]
  · simp only [unfoldExactsEq] at h₁
    have := (sq_le_sq₀ dist_nonneg (pos c).le).1 (h₂.trans small)
    linarith [dist_triangle (A.reduceFil p.1 w) (spanList (lift7 θ (A.reduceFil p.1 v)) N) (projA S (A.reduceFil p.1 v))]
end APF.ResGeo.Lift
end
end

/- P.M57678 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.inrE
open APF APF.Ultralimits Arithmetic.E
/-- 改写后证明moveVar的等价刻画。 -/
private theorem locIffSubm {σ : Type} (g : APF.Ultralimits.sgEquiv) (Z Z' : σ → sm16) (ω : MSS) :
    (moveVar g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω) ↔ ∃ α, submAux_21 g Z α ω ≠ Z' α ω := by
  rw [Ne, funext_iff, not_forall]
  rfl
/-- 用外延性验证saMvP。 -/
private theorem submAux_483 {σ : Type} [Fintype σ] (g : APF.Ultralimits.sgEquiv) (Z Z' : σ → sm16) (π : ℝ)
    (h : prodMes.real {ω | moveVar g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} ≤ π) : saMvP (submAux_21 g Z) Z' π := by
  unfold saMvP eventProb
  have e : {ω | ∃ α, submAux_21 g Z α ω ≠ Z' α ω} = {ω | moveVar g (fun ω α => Z α ω) ω ≠ fun α => Z' α ω} :=
    Set.ext fun ω => (locIffSubm g Z Z' ω).symm
  rw [e]
  exact h
/-- 逐点验证SubmDependsOnCond_4。 -/
theorem hZDependsOn : SubmDependsOnCond_4 := by
  intro σ _ Z Z' I π hZImpl hZ' hπ
  have d : DependsOn (fun ω α => Z α ω) (I : Set MAI) := fun ω ω' e => funext fun α => hZImpl α e
  have d' : DependsOn (fun ω α => Z' α ω) (I : Set MAI) := fun ω ω' e => funext fun α => hZ' α e
  have m := msA (⟨I, d⟩ : Loc fun ω α => Z α ω)
  have m' := msA (⟨I, d'⟩ : Loc fun ω α => Z' α ω)
  haveI : IsProbabilityMeasure (castGtNeSec Z) := isProbabilityMeasureAux_2 m
  haveI : IsProbabilityMeasure (castGtNeSec Z') := isProbabilityMeasureAux_2 m'
  obtain ⟨g, hg, hoff⟩ := ResGeo.renamingBd d d' (ε := π) fun A => by
    have := realBd (castGtNeSec Z) (castGtNeSec Z') A
    unfold castGtNeSec at this
    rw [map_measureReal_apply m MeasurableSet.of_discrete,
      map_measureReal_apply m' MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans (this.trans hπ)
  exact ⟨g, hg, submAux_483 g Z Z' π hoff⟩
/-- 由Z'推出SubmLocCond_5。 -/
theorem hZLoc_2 : SubmLocCond_5 := by
  intro σ _ Z Z' π hZImpl hZ' hπ
  obtain ⟨g, hg⟩ := realBd2 (ResGeo.Loc.prodSubms hZImpl) (ResGeo.Loc.prodSubms hZ')
  exact ⟨g, submAux_483 g Z Z' π (hg.trans hπ)⟩
/-- 改写后证明该结论。 -/
theorem hZLoc : SubmSubgroupEquivCond_5 := by
  intro σ _ Z Z' z π π' hZImpl hZ'
  have m := msA (ResGeo.Loc.prodSubms hZImpl.1)
  have m' := msA (ResGeo.Loc.prodSubms hZ'.1)
  haveI : IsProbabilityMeasure (castGtNeSec Z) := isProbabilityMeasureAux_2 m
  haveI : IsProbabilityMeasure (castGtNeSec Z') := isProbabilityMeasureAux_2 m'
  have ht : fderivEqAdd (castGtNeSec Z) (castGtNeSec Z') ≤ π + π' := by
    refine (addBd17 (castGtNeSec Z) (Measure.pi fun α => mes4 (z α)) (castGtNeSec Z')).trans ?_
    rw [absMesEq (Measure.pi fun α => mes4 (z α)) (castGtNeSec Z')]
    exact add_le_add hZImpl.2 hZ'.2
  exact hZLoc_2 Z Z' (π + π') hZImpl.1 hZ'.1 ht
/-- 由线性关系推出SubmSizedCond。 -/
theorem analyticAtLoc_2 : SubmSizedCond := by
  intro X x π hX hx
  have analyticAtA := BddDeg.loc9 x
  have m0 := msA analyticAtA
  have gMemIdeal := msA hX.1
  haveI : IsProbabilityMeasure (prodMes.map (ResGeo.sm60 x 0)) :=
      isProbabilityMeasureAux_2 m0
  haveI : IsProbabilityMeasure (prodMes.map X) := isProbabilityMeasureAux_2 gMemIdeal
  obtain ⟨g, hg⟩ := realBd2 analyticAtA hX.1
  refine ⟨g, ?_⟩
  have ht : fderivEqAdd (prodMes.map (ResGeo.sm60 x 0)) (prodMes.map X) ≤ π := by
    refine (addBd17 _ (mes4 x) _).trans ?_
    rw [absMesEq (mes4 x) (prodMes.map X)]
    linarith [BddDeg.mesNonpos hx, hX.2]
  exact hg.trans ht
end Arithmetic.E.inrE
end
end

/- P.M77512 -/
/- 分析整数随机变量在平移和取模下的分布。 -/
section
namespace Arithmetic.E
/-- 由arithSubmCond推出SubmCondZSubm。 -/
theorem arithElimInr : SubmCondZSubm :=
  arithSubmCond Arithmetic.E.inrE.unfoldMeasure
    Arithmetic.E.inrE.unfoldMeasure_2
    Arithmetic.E.inrE.locSubm
    Arithmetic.E.inrE.locProductSubms
    Arithmetic.E.inrE.unfoldLeTrans
    Arithmetic.E.inrE.keyMeasure
    Arithmetic.E.inrE.inlInrAbsNonneg
    Arithmetic.E.inrE.boxMeasureEq
    Arithmetic.E.inrE.derivationDetLaw
    Arithmetic.E.inrE.submReal
    Arithmetic.E.inrE.hZDependsOn
    Arithmetic.E.inrE.hZLoc_2
    Arithmetic.E.inrE.analyticAtLoc_2
    Arithmetic.E.inrE.unfoldHQ
    Arithmetic.E.inrE.arithElimInr_3
    Arithmetic.E.inrE.zModDependsOn
    Arithmetic.E.inrE.zModAddBound
    Arithmetic.E.inrE.locZMod_2
    Arithmetic.E.inrE.zModCongrF
    Arithmetic.E.inrE.polynomialZMod_2
    Arithmetic.E.inrE.hbExistsRightInv_2
    Arithmetic.E.inrE.hELoc
    Arithmetic.E.inrE.unfoldLeTrans_2
    Arithmetic.E.inrE.zUnfold
    Arithmetic.E.inrE.arithElimInr_2
    Arithmetic.E.inrE.zModAddMonoidHom_3
    Arithmetic.E.inrE.hZLoc
end Arithmetic.E
end

/- P.M37473 -/
/- 比较不同素数处的剩余几何及点的约化。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA ShareSmul
variable {p : ℕ} [Fact p.Prime] {W : ResGG p} {Γ : Type} [W.IsDense]
/-- 沿滤子验证乘积的上界。 -/
private theorem lamBound_31 (c : ℝ) (b : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ x : ℝ,
    x ≤ c * s.t * s.inverseLogPower (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ s.inverseLogPower b * s.lam := by
  filter_upwards [powBdA19 c 1 (2 * b), antitoneBd, cLeLam 0] with s h ⟨pos, _⟩ hl x hx
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (pos b).le hl, hx.trans ?_⟩
  rw [mul_pow, show s.inverseLogPower b ^ 2 = s.inverseLogPower (2 * b) from (pow_mul' _ 2 b).symm]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using h) (sq_nonneg _)
/-- 清分母后证明所需的a存在。 -/
theorem distLePolyIff (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J)
    (W : ResGG p.1) [W.IsDense] (T : TowerConstsAux W n s.lam s.srMem) (j : ℕ), j < n →
    ∀ B : Box (s.logLeRk2 n C₀ (ex n j + 1)) (s.logLeRk2 n C₀ (ex n j)), ∃ z : W.M.F, StabFix (pairV B.X B.Y) z ∧
      (∀ E, FilterPrimesPrimes s E (lieLeNorm B.Y) → dist z ((APF.RMA.box (s.lamE • entF W B.X) (s.lamE • T.G j E))) ≤ 1) ∧
      (radius (polyIff (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z)) ≤ s.inverseLogPower a * s.lam →
        LeShift T j (s.inverseLogPower a' * s.lam) (locA3 B.smZMod5 (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z)))) := by
  refine ⟨2 * (a' + 1) + 1 + 1, ?_⟩
  filter_upwards [arithSubIff_9 h₀, arithSubIff_10 n C₀, mulLeLam_2 n h₀, lamBd2, lamBound_31 40 (a' + 1), powBdA19 3 0 a',
    oneLeLam_2 (a' + 1), oneLeLam_2 (2 * (a' + 1) + 1 + 1)] with s hp ok sz ⟨ht, htlAux, _⟩ root last one one' p W _ T j hj B
  have hl : 0 < s.lam := by linarith
  have dimA : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, sr8, opTgt, main⟩ := distLeLam (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (lt_add_one _))
  rw [dimA] at opTgt main
  refine ⟨z, sr8, fun E hE => (opTgt E hE).trans (by norm_num), fun hπ => (main _ hπ).mono ?_⟩
  have := root (20 * s.lam * s.t * (s.inverseLogPower (2 * (a' + 1) + 1 + 1) * s.lam + 6 * (1 / 20)))
    (by nlinarith [mul_pos hl (by linarith : 0 < s.t)])
  have := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at this
  linarith
/-- 清分母后证明所需的a存在。 -/
theorem polynomialIffLeLam (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J)
    (W : ResGG p.1) [W.IsDense] (T : TowerConstsAux W n s.lam s.srMem) (j : ℕ), j < n →
    ∀ (B : Box (s.logLeRk2 n C₀ (ex n (j + 1) + 1)) (s.logLeRk2 n C₀ 1)) (δ : ℝ) (yh), SubmSubmCondCond T j δ yh →
    ∃ z : W.M.F, StabFix (pairV B.X B.Y) z ∧
      (∀ E₁ E₂, FilterPrimesPrimes s E₁ (lieLeNorm B.X) → FilterPrimesPrimes s E₂ (lieLeNorm B.Y) → dist z ((APF.RMA.box (yh E₁) (s.lamE • T.G j E₂))) ≤ 4 * δ + 1) ∧
      (δ ≤ s.inverseLogPower a * s.lam → radius (polyIff (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z)) ≤ s.inverseLogPower a * s.lam →
        radius (polyIff (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z))) ≤ s.inverseLogPower a * s.lam →
        ∀ E, FilterPrimesPrimes s E (lieLeNorm B.smZMod5) → dist (stabProj B.smZMod5 (ctbleAlgNums (toNNRealSubm3 s.srMem s.lam) B z)) (T.q j E) ≤ s.inverseLogPower a' * s.lam) := by
  set c := a' + 1
  set b := 2 * c + 1 + 1
  refine ⟨2 * b + 1 + 1, ?_⟩
  filter_upwards [arithSubIff_9 h₀, arithSubIff_10 n C₀, mulLeLam_2 n h₀, lamBd2, lamBound_31 320 b, lamBound_31 572 c, powBdA19 17 0 a',
    oneLeLam_2 (2 * b + 1 + 1), antitoneBd, evalEqDep (2 * √(n + 1))] with
    s hp ok sz ⟨ht, htlAux, _⟩ root algebraMapEqZero_3 last one ⟨_, anti, _⟩ hn p W _ T j hj B δ yh mid
  have hl : 0 < s.lam := by linarith
  have dimA : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, sr8, opTgt, main⟩ := lamLeSubmZMod (ok p) (hp p) hj B (sz p _ _ le_rfl (by unfold ex; omega)) mid
  simp only [mul_assoc 2 s.lam, dimA] at opTgt main
  refine ⟨z, sr8, fun E₁ E₂ h₁ h₂ => (opTgt E₁ E₂ h₁ h₂).trans (by norm_num), fun hδ hπ hπ' E hE => ?_⟩
  set x := s.inverseLogPower (2 * b + 1 + 1) * s.lam with hx
  have idealQuotient : x ≤ s.inverseLogPower b * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have pointSubm_2 : s.inverseLogPower b * s.lam ≤ s.inverseLogPower c * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have isSymmOneUnivEq : s.inverseLogPower b * s.lam ≤ s.lam * s.t := by
    have : s.inverseLogPower b ≤ 1 := anti (Nat.zero_le b) |>.trans_eq (pow_zero _)
    nlinarith
  have r₁ := root (20 * s.lam * s.t * (x + 3 * (5 * x))) (le_of_eq (by rw [hx]; ring))
  have r₂ := algebraMapEqZero_3 (22 * (s.inverseLogPower b * s.lam) * (4 * (s.lam * s.t) + 22 * (s.inverseLogPower b * s.lam))) (by nlinarith)
  have := main x (5 * x) (22 * (s.inverseLogPower b * s.lam)) (s.lam * s.t) (by linarith) hπ hπ' (by linarith) (by nlinarith) E hE
  have hMulLeMulOfNonnegRightEq_24 := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at hMulLeMulOfNonnegRightEq_24
  linarith
end APF.ResGeo
end
end

/- P.M98400 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.Lift
open RMA
section Data
variable {K : Type} [Field K] {M : FMS.{0} K}
variable {hc : Function.Injective fun i => ((toNNRealSubm i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, BinFm.IntStep (z v) ρ}
end Data
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {C₀ : ℕ}
section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, BinFm.IntStep (z v) ρ) (fin : ∀ v, A.IsFinGenerated (z v))
end Exact
/-- 由线性关系推出p.1.1的上界。 -/
theorem smBd4 (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ p : sm12 C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [cBd 7] with s hJA p
  exact_mod_cast (hJA.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
/-- 由多项式不等式推出所需的C'存在。 -/
theorem exArSubIff (hA : NumMap d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ radius w ≤ ∑ v, radius (y v) + 6 ∧
      EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.reduceFil p.1 w) (hZImpl (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (toNNRealSubm v : ℤ)) yb 6) ≤
          ∑ v, dist (A.reduceFil p.1 (y v)) (yb v) + 13 := by
  refine ⟨3 * (c + 1) + 1, ?_⟩
  filter_upwards [sumLeD hA h₀ (c + 2), smBd4 h₀, cLeLam 18, cLeLam (6 + 6 * C), cBd 3, antitoneBd]
    with s fib idealLeOne hl hContDiffAtEq hJA ⟨_, _, _, anti⟩ y R D hy hR hD
  have midFrame : 0 ≤ R := (valNN _).trans ((hy 0).range.filterLeB A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have hAddEqBy_14 : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one midFrame]
  choose z fin cellA ht opTgt mean using fun v => (hy v).inlBd hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, BinFm.IntStep (z v) ρ := fun v => suppMonomialIff.1 (cellA v)
  obtain ⟨range, hRangeInt, hRangeInt_2⟩ := stepEqFin int fin
  have dEqAdd := finEqMul int fin
  have hLamEqBy_6 : ((3 * ρ : ℕ) : ℝ) ≤ s.lam ^ (c + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up : 18 * s.lam ^ (c + 1) ≤ s.lam ^ (c + 2) := by
    rw [pow_succ _ (c + 1), mul_comm]
    gcongr
  have hSumEqBy : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have hEMembership_3 := finLeSum2 hA int fin (one_le_pow₀ (by linarith)) hLamEqBy_6
  set E := injGtMat z ρ int fin
  have spanUniv_33 : |(E.rHBd (atTopElim (6, 1))).mom1| ≤ 6 := by
    rw [hRangeInt]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.isMaxIffAlgMap hA (AGG.imSubset E.toData fin (atTopElim (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (hEMembership_3.trans (add_le_add hSumEqBy ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c + 1), pow_succ, mul_comm]
    gcongr
  · refine (L2F.rBd2 (L := A.M.Sub Unit) A.mass _).trans (hRangeInt_2.trans ?_)
    have : ∀ v, radius (z v) ≤ radius (y v) + 2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, opTgt v, show radius (z v) = dist (z v) 0 from rfl,
        show radius (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have sumNeZero : 0 ≤ s.lam ^ (c + 1) := by positivity
    have log : Real.log (2 * E.H * E.sumR) ≤ s.lam ^ (c + 2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [dEqAdd, show E.H = 3 from rfl]
      push_cast at hLamEqBy_6 ⊢
      linarith
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := hSumEqBy.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) hJA 3])
    refine (fib E (by rw [dEqAdd]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, hSdiffSubset, e⟩ := finE p.1 (idealLeOne p) int fin
    have h₁ : dist (A.reduceFil p.1 (E.rHBd (atTopElim (6, 1))).negShift) (A.reduceFil p.1 (E.rHBd (atTopElim (6, 1)))) ≤ 6 :=
      (distBd3 _ _ _).trans ((dist7 (L := A.M.Sub Unit) A.mass _).trans_le spanUniv_33)
    have h₂ := (hp E' red (6, 1) hSdiffSubset).trans (anti (Nat.zero_le _))
    have h₃ := distBd19 p.1 (injGtCl (idealLeOne p)) (fun v => A.reduceFil p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.reduceFil p.1 (z v)) (yb v) ≤ 2 + dist (A.reduceFil p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.reduceFil p.1 (y v)) _).trans (by linarith [distBd3 p.1 (z v) (y v), opTgt v])
    rw [e, Sc.tiA, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]
end APF.ResGeo.Lift
end
end

/- P.M07574 -/
/- 比较不同素数处的剩余几何及点的约化。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.Lift
open RMA
section Shadow
variable {q q' : ℕ} (B : Box q q') (h : 2 ≤ q) (h' : 2 ≤ q')
include h h'
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense]
end Shadow
/-- 由cc推出radius的上界。 -/
theorem distLeMulNNRealLe {K : Type} [Field K] {W : GsGeo K} {Γ : Type} (Z : MSS → Γ) (u : W.M.F) :
    radius (stabProj Z u) ≤ radius u := by
  have cc := (smMatCl (X := W.M.F) Z).1.projSmul (smMatCl Z).2
  have := (CAT0.lipschitzProj cc).dist_le_mul u 0
  rwa [CAT0.projEqX cc (smMatCl Z).1.zero, NNReal.coe_one, one_mul] at this
/-- 由多项式不等式推出toNNRealSubm3的上界。 -/
theorem lamBound_21 {s : Sc} (h : 0 ≤ s.lam) : (toNNRealSubm3 s.srMem s.lam : ℝ) ≤ 2 * s.lam := by
  have : 0 ≤ s.srMem := sq_nonneg _
  rw [toNNRealSubm3, Real.coe_toNNReal']
  exact max_le (by nlinarith) (by positivity)
variable {A : AGG} {d : ArakDeg A} {C : ℝ} {C₀ : ℕ}
/-- 由多项式不等式推出所需的C'存在。 -/
theorem exSubIffIsRat (hA : NumMap d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in subIff2,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ) (I : Finset MAI) (θ : ℝ≥0), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c →
    D ≤ s.J → H (smSz I) ≤ s.t ^ 2 → θ ≤ 2 * s.lam →
    ∃ w, IsRat d w (3 * R + 2 * s.lam * s.t ^ 2 + 16) (3 * D + s.lam ^ C') ∧
      radius w ≤ ∑ v, radius (y v) + 2 * s.lam * √(H (smSz I)) + 8 ∧
      EvalGtNcard (s.tiA c) fun p : sm12 C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.reduceFil p.1 w) ((APF.RMA.box (hZImpl (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (toNNRealSubm v : ℤ)) yb 6) (θ • negFil (A.res p.1) I))) ≤ ∑ v, dist (A.reduceFil p.1 (y v)) (yb v) + 15 := by
  obtain ⟨C₁, powEqDet⟩ := exArSubIff hA h₀ (c + 3)
  obtain ⟨C₂, neg⟩ := subIffLeIsRat hA (c + 3)
  obtain ⟨C₃, box⟩ := isRatBd hA h₀ (c + 3)
  set m := C₁ + C₂ + C₃ + 1
  refine ⟨m + 1, ?_⟩
  filter_upwards [powEqDet, neg, box, cLeLam 18, evalE9 1 2, lamBd 2 m, cBd 2, lamBd4 2 1 (c + 1), lamBd4 2 0 c,
    antitoneBd] with s powEqDet neg box hl tendstoGtCoeff hm hJA hMulLeNonnegRight4 hMulLeNonnegRight3 ⟨_, _, pos, anti⟩ y R D I θ hy hR hD hI hθ
  have h1 : 1 ≤ s.lam := by linarith
  have rkEqSm : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := pow_le_pow_right₀ h1
  have hOneBd28 : ∀ a, s.tiA a ≤ 1 := fun a => by simpa [Sc.tiA] using anti (Nat.zero_le a)
  have step : ∀ a, 18 * s.lam ^ a ≤ s.lam ^ (a + 1) := fun a => by
    rw [pow_succ, mul_comm]
    gcongr
  have ideal4 : 4 * s.J ≤ s.J ^ 3 := by nlinarith [mul_le_mul hJA hJA (by norm_num) (by linarith)]
  obtain ⟨h, rat, hRat_2, hRat⟩ := powEqDet y R D hy (hR.trans (rkEqSm (by omega))) hD
  obtain ⟨n₀, hNeg, distLeMul2⟩ := neg I hI
  have hIsRatEqBy : IsRat d (θ • n₀) (2 * s.lam * s.t ^ 2) (2 * s.lam ^ m) := by
    refine (hNeg.smul hA θ).mono (by gcongr) ?_
    calc θ * s.lam ^ C₂ ≤ 2 * s.lam * s.lam ^ C₂ := by gcongr
      _ = 2 * s.lam ^ (C₂ + 1) := by ring
      _ ≤ 2 * s.lam ^ m := by gcongr; omega
  have hDistEqBy_7 : dist (θ • n₀) (θ • negFil A.toGsGeo I) ≤ 1 := by
    rw [RMA.distE]
    rw [pow_one] at hMulLeNonnegRight4
    exact le_trans (by gcongr) (hMulLeNonnegRight4.trans (hOneBd28 _))
  have pm : s.lam ^ C₁ ≤ s.lam ^ m ∧ s.lam ^ C₃ ≤ s.lam ^ m ∧ 0 ≤ s.lam ^ m :=
    ⟨rkEqSm (by omega), rkEqSm (by omega), by positivity⟩
  obtain ⟨w, sm67, hBoxRat_2, hBoxRat⟩ := box h (θ • n₀) _ _ _ _ rat hIsRatEqBy
    (by linarith [step c, rkEqSm (show c + 1 ≤ c + 3 by omega), one_le_pow₀ (n := c) h1])
    (by nlinarith [step 2, rkEqSm (show 2 + 1 ≤ c + 3 by omega)]) (by linarith) (by linarith)
  refine ⟨w, sm67.mono (by linarith) (by linarith [step m]), ?_, (hRat.depGt hBoxRat).mono ?_ fun p ⟨h₁, h₂⟩ yb => ?_⟩
  · have negOneSmulValuationEq : radius (negFil A.toGsGeo I) = √(H (smSz I)) := by
      rw [← (powEqSz (W := A.toGsGeo) I).2, Real.sqrt_sq (valNN _)]
    have hMulLeMulOfNonnegLeftEq_8 : radius (θ • negFil A.toGsGeo I) ≤ 2 * s.lam * √(H (smSz I)) := by
      rw [val3, negOneSmulValuationEq]
      gcongr
    have := distBd h (θ • n₀) 0 0
    rw [boxEqTop] at this
    unfold radius at hRat_2 hMulLeMulOfNonnegLeftEq_8 ⊢
    linarith [dist_triangle w ((APF.RMA.box (h) (θ • n₀))) 0, dist_triangle (θ • n₀) (θ • negFil A.toGsGeo I) 0, hOneBd28 (c + 3)]
  · rw [pow_zero, mul_one] at hMulLeNonnegRight3
    linarith [anti (show c + 0 + 1 ≤ c + 3 by omega)]
  · have h₃ := (distBd3 p.1 _ _).trans hDistEqBy_7
    rw [AGG.resE p.1 θ (negFil _ I), res14] at h₃
    refine (dist_triangle _ _ _).trans ((add_le_add h₂ ((distBd _ _ _ _).trans (add_le_add (h₁ yb) h₃))).trans ?_)
    linarith [hOneBd28 (c + 3)]
end APF.ResGeo.Lift
end
end

/- P.M59184 -/
/- 研究高度估计所需的辅助条件。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
variable {K : Type} [Field K] {W : GsGeo K} {Γ Δ Θ : Type}
/-- 化简后证明距离的上界。 -/
theorem distBd17 (x y y' : W.M.F) : dist ((APF.RMA.box (x) (y))) ((APF.RMA.box (x) (y'))) ≤ dist y y' := by simpa using distBd x y x y'
/-- 化简后证明距离的上界。 -/
theorem distBd18 (x x' y : W.M.F) : dist ((APF.RMA.box (x) (y))) ((APF.RMA.box (x') (y))) ≤ dist x x' := by simpa using distBd x y x' y
/-- 化简后证明radius的上界。 -/
theorem spanLeCard (x y : W.M.F) : radius ((APF.RMA.box (x) (y))) ≤ radius x + radius y := by simpa [radius] using distBd x y 0 0
/-- 化简后证明距离的上界。 -/
theorem distBd12 (Z : MSS → Γ) (u u' : W.M.F) : dist (stabProj Z u) (stabProj Z u') ≤ dist u u' := by
  simpa [stabProj] using (CAT0.lipschitzProj (mulFixPoints2 Z)).dist_le_mul u u'
/-- 由CAT0.projMem推出StabFix。 -/
theorem smMat11 (Z : MSS → Γ) (u : W.M.F) : StabFix Z (stabProj Z u) := CAT0.projMem (mulFixPoints2 Z) u
/-- 由CAT0.projEqX推出stabProj恒等式。 -/
theorem uId4 {Z : MSS → Γ} {u : W.M.F} (h : StabFix Z u) : stabProj Z u = u := CAT0.projEqX (mulFixPoints2 Z) h
/-- 由线性关系推出radius的上界。 -/
theorem distBd16 (u u' : W.M.F) : radius (polyIff u) ≤ radius (polyIff u') + dist u u' := by
  have evalBd : dist (polyIff u) (polyIff u') ≤ dist u u' := by
    simpa [polyIff] using (CAT0.lipschitzProj (clAux2.1.projSmul clAux2.2)).dist_le_mul u u'
  have := dist_triangle (polyIff u) (polyIff u') 0
  unfold radius
  linarith
/-- 由smMatCl推出StabFix。 -/
theorem smMatGt {Z : MSS → Γ} {x y : W.M.F} (hx : StabFix Z x) (hy : StabFix Z y) : StabFix Z ((APF.RMA.box (x) (y))) :=
  (smMatCl Z).1.box x hx y hy
/-- 由smMatCl推出StabFix。 -/
theorem smMat7 {Z : MSS → Γ} {x : W.M.F} (hx : StabFix Z x) (c : ℝ≥0) : StabFix Z (c • x) := (smMatCl Z).1.smul c x hx
/-- 由smMat7推出StabFix。 -/
theorem submMatrix_33 [Fintype Γ] {x : (MSS → Γ) → W.M.F} (h : Eqv x) {E : MSS → Γ} (hE : LocU E) {Z : MSS → Δ}
    (hZImpl : DetBy E Z) (c : ℝ≥0) : StabFix Z (c • x E) := smMat7 ((h.evalEqU hE).mono hZImpl) c
/-- 改写后证明Eqv。 -/
theorem eqvSmul [Fintype Γ] {x : (MSS → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E :=
  fun g E hE => by rw [smul_comm, h g E hE]
/-- 由mvPNeEval推出stabProj恒等式。 -/
theorem resEq {A : MSS → Γ} {B : MSS → Δ} {E : MSS → Θ} (h : Indep B A) (hE : DetBy E A) {u : W.M.F}
    (hu : StabFix (pairV B E) u) : stabProj A u = stabProj E u := mvPNeEval (eqNeIndep h hE) hE hu
/-- 由线性关系推出距离的上界。 -/
theorem distLeMul_14 {s : Sc} (hJA : 2 ≤ s.J) {Z Z' : MSS → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ}
    (hN : (Set.range Z).ncard ≤ N) (hN' : (Set.range Z').ncard ≤ N) (hl : Real.log N ≤ s.J)
    (hpr : eventProb (fun ω => Z ω ≠ Z' ω) ≤ s.J⁻¹ ^ 3) : dist (entF W Z) (entF W Z') ≤ 2 * zilberHeights s := by
  have mulReal := powBd430 hJA
  have binBd : ∀ τ : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → √(Real.binEntropy τ + τ * Real.log N) ≤ zilberHeights s := fun τ h0 hτ => by
    refine Real.sqrt_le_sqrt (add_le_add ?_ (mul_le_mul hτ hl (Real.log_natCast_nonneg N) (h0.trans hτ)))
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans hτ, by linarith⟩ hτ
  have swap : H (pairV Z Z') ≤ H (pairV Z' Z) := logBdLe (h'.evalEqZero h) (zAux (smInj2 _ _) (smInj _ _))
  have e₁ := (Real.sqrt_le_sqrt (subLeBinEntropy h h' hN)).trans (binBd _ (valNonneg6 _) hpr)
  have e₂ := (Real.sqrt_le_sqrt ((sub_le_sub_right swap _).trans (subLeBinEntropy h' h hN'))).trans
    (binBd _ (valNonneg6 _) (neCommGt Z Z' ▸ hpr))
  linarith [distadd (W := W) h h']
section Res
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] [Fintype Γ] [AddCommGroup Γ] {s : Sc}
  (hJA : 2 ≤ s.J) (hl : Real.log (Fintype.card Γ) ≤ s.J) {δ : ℝ} {x : (MSS → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
  (h : DistSm δ x fun E => ϱ • entF W E)
include hJA hl hx h
end Res
variable [W.IsDense]
/-- 改写后证明APF.RMA.box恒等式。 -/
theorem indepGtEq {Z : MSS → Γ} {Z' : MSS → Δ} (h : Indep Z Z') {a y b : W.M.F} (hN : IsPolar a) (ha : StabFix Z a)
    (hy : StabFix Z' y) (hb : StabFix Z' b) : (APF.RMA.box (a) (((APF.RMA.box (y) (b))))) = (APF.RMA.box (y) (((APF.RMA.box (a) (b))))) := by
  rw [boxMidEqL y b, (dist3 h hN ha hb hy).2, boxMidEqL]
end APF.ResGeo.ENNIsDns
end
end

/- P.M19417 -/
/- 控制逐层提升所引入的距离误差。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
/-- 汇集powBd9、hLe_6等数据。 -/
structure PowSqLe (s : Sc) (n C₀ p : ℕ) : Prop where
  powBd9 : 10 ≤ s.J
  hLe_6 : 2 ≤ s.t
  addBd6 : (n : ℝ) + 1 ≤ s.t
  powBd15 : s.t ≤ s.lam
  sq_le : s.t ^ 2 ≤ s.J
  powLeRightLeTransLe : 16 * s.lam ^ 2 * zilberHeights s ≤ 1
  hLogBd14 : ∀ k ≤ 2 * n + 51, Real.log (s.logLeRk2 n C₀ k) ≤ s.J
  hLogLePow : Real.log (p ^ n : ℕ) ≤ s.t ^ 2
  ratio : ∀ k, 2 * (s.logLeRk2 n C₀ k : ℝ) * s.J ^ 5 ≤ s.logLeRk2 n C₀ (k + 1)
  toSubmoduleBound : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.logLeRk2 n C₀ (k + 1)
  hOneLeP : 1 ≤ p
/-- 沿滤子验证幂的上界。 -/
theorem lamBd11 (c : ℕ) : ∀ᶠ s : Sc in subIff2, s.lam ^ c * zilberHeights s ≤ s.tiA c := by
  filter_upwards [nLeLam c, cBd 0] with s h h0
  exact h _ _ (by positivity) le_rfl le_rfl
/-- 由多项式不等式推出PowSqLe。 -/
theorem subIff12 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff2, ∀ p : sm12 C₀ s.J, PowSqLe s n C₀ p.1 := by
  filter_upwards [cBd 10, lamBd2, evalEqDep (n + 1), evalE9 1 2, lamBd11 3, cLeLam 16, mulLePow2 n (by omega : 1 ≤ C₀),
    evalE9 ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1, evalEqDep ((n + 4) * C₀ + 21)]
    with s hJA ⟨ht, htlAux, hLamEqDivEqMulInv⟩ hn hsq hκ exp148 ⟨_, hMulEqBy_2, hbase⟩ diffExp hc p
  set b : ℝ := (s.algMap n C₀ : ℝ) with hb
  set A := 2 * s.J ^ C₀ with hA
  have hp : ((p.1 : ℕ) : ℝ) ≤ A := p.2.2
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.2.one_le
  have hA2 : 2 ≤ A := by linarith [one_le_pow₀ (n := C₀) (by linarith : 1 ≤ s.J)]
  have isCM4 : 10 * s.J ^ 5 ≤ s.J ^ 20 :=
    calc 10 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = s.J ^ 6 := by ring
      _ ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ1 : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith)
  have hb1 : 10 * s.J ^ 5 ≤ b :=
    isCM4.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hbase)
  have hb2 : 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ b :=
    calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ (A * A) * A ^ (n + 1) * s.J ^ 20 := by
          gcongr <;> nlinarith
      _ = A ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ b := hbase
  have htLeRk : ∀ k, (s.logLeRk2 n C₀ k : ℝ) = b ^ k + 2 := fun k => by simp [Sc.logLeRk2, hb]
  have hbkAux : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ (by linarith)
  refine ⟨hJA, ht, hn, htlAux, by linarith, ?_, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, hp1⟩
  · have hti : s.tiA 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc 16 * s.lam ^ 2 * zilberHeights s ≤ s.lam * s.lam ^ 2 * zilberHeights s := by gcongr; exact valNonneg23 s
      _ = s.lam ^ 3 * zilberHeights s := by ring
      _ ≤ 1 := hκ.trans hti
  · have hk' : (k : ℝ) + 1 ≤ 2 * n + 52 := by exact_mod_cast (by omega : k + 1 ≤ 2 * n + 52)
    calc Real.log (s.logLeRk2 n C₀ k) ≤ Real.log (b ^ (k + 1)) :=
          Real.log_le_log (by rw [htLeRk]; positivity) (by rw [htLeRk, pow_succ]; nlinarith [hbkAux k])
      _ = (k + 1) * s.logSubIff n C₀ := by rw [Real.log_pow, Sc.logSubIff]; push_cast; rfl
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * s.t) := by
          gcongr
          exact Real.log_natCast_nonneg _
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.logSubIff n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ s.t ^ 2 := by nlinarith
  · rw [htLeRk, htLeRk, pow_succ b]
    nlinarith [hbkAux k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (hbkAux k))]
  · rw [htLeRk, pow_succ b]
    nlinarith [hbkAux k]
namespace PowSqLe
variable {s : Sc} {n C₀ p : ℕ} (h : PowSqLe s n C₀ p)
include h
/-- 由线性关系推出s.J的上界。 -/
theorem powLamLe : 2 ≤ s.J := by linarith [h.powBd9]
/-- 由线性关系推出s.lam为正。 -/
theorem lamStrictBd : 0 < s.lam := by linarith [h.hLe_6, h.powBd15]
/-- 由coe_toNNReal推出s.lamE恒等式。 -/
theorem lamEqEqLam : (s.lamE : ℝ) = s.lam := Real.coe_toNNReal _ h.lamStrictBd.le
/-- 由线性关系推出s.srMem非负。 -/
theorem valNonneg19 : 0 ≤ s.srMem ∧ s.srMem ≤ 1 := by
  have ht : 2 ≤ Real.log s.J := h.hLe_6
  exact ⟨by unfold Sc.srMem; positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))⟩
/-- 由多项式不等式推出s.lam的上界。 -/
theorem lamBound_17 : s.lam ≤ hiN s.srMem s.lam ∧ (hiN s.srMem s.lam : ℝ) ≤ 2 * s.lam := by
  obtain ⟨h0, h1⟩ := h.valNonneg19
  have := h.lamStrictBd
  rw [hiN, Real.coe_toNNReal _ (by unfold hiEnd; positivity), hiEnd]
  constructor <;> nlinarith
/-- 由线性关系推出winMass至多为一。 -/
theorem expBd2 : winMass s.srMem ≤ 1 := by
  obtain ⟨h0, h1⟩ := h.valNonneg19
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  linarith
/-- 由线性关系推出幂至少为一。 -/
theorem matrixZModEqPow (r : ℕ) : 1 ≤ s.stabRenaming r ∧ (s.stabRenaming r : ℝ) = s.t ^ r := by
  have : 1 ≤ s.t ^ r := one_le_pow₀ (by linarith [h.hLe_6])
  exact ⟨Real.one_le_toNNReal.2 this, Real.coe_toNNReal _ (by linarith)⟩
/-- 由多项式不等式推出乘积至多为一。 -/
theorem mulLeOne_3 {ϱ : ℝ} (hLamBd3 : ϱ ≤ 2 * s.lam) : 4 * ϱ * zilberHeights s ≤ 1 := by
  have := valNonneg23 s
  have h1 : 1 ≤ s.lam := by linarith [h.hLe_6, h.powBd15]
  have : ϱ * zilberHeights s ≤ 2 * s.lam ^ 2 * zilberHeights s := by gcongr; nlinarith
  nlinarith [h.powLeRightLeTransLe, mul_nonneg (sq_nonneg s.lam) (valNonneg23 s)]
/-- 改写后证明对数的上界。 -/
theorem logBd27 [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤ s.J := by
  rw [ZMod.card]
  exact h.hLogLePow.trans h.sq_le
/-- 改写后证明对数的上界。 -/
theorem logBound_75 {k : ℕ} (hk : k ≤ 2 * n + 51) : Real.log (Fintype.card (ZMod (s.logLeRk2 n C₀ k))) ≤ s.J := by
  rw [ZMod.card]
  exact h.hLogBd14 k hk
/-- 由线性关系推出商的上界。 -/
theorem addBd22 {m q : ℝ} (hq : 0 < q) (hm : m * s.J ^ 5 ≤ q) : m / q ≤ s.J⁻¹ ^ 5 := by
  have : 0 < s.J := by linarith [h.powBd9]
  rwa [inv_pow, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
/-- 由线性关系推出幂非负。 -/
theorem ncardCard (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤ s.J⁻¹ ^ a := by
  have hJA : 0 < s.J := by linarith [h.powBd9]
  refine ⟨by positivity, ?_⟩
  rw [pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one hJA]; exact h.powBd9)
/-- 由整数约束推出幂的上界。 -/
theorem powBoundAux_87 : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast h.hOneLeP) (by omega)
/-- 由线性关系推出幂的上界。 -/
theorem powLeAdd_5 (k : ℕ) : 2 * (p : ℝ) ^ (n + 1) ≤ s.logLeRk2 n C₀ (k + 1) :=
  (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [h.powBd9]))).trans (h.toSubmoduleBound k)
/-- 由多项式不等式推出幂的上界。 -/
theorem powBoundAux_144 (k : ℕ) : (p : ℝ) ^ n / s.logLeRk2 n C₀ (k + 1) ≤ s.J⁻¹ ^ 5 := by
  refine h.addBd22 (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.toSubmoduleBound k))
  have := h.powBoundAux_87
  have : 0 < s.J := by linarith [h.powBd9]
  gcongr
  nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) p) n]
end PowSqLe
end APF.ResGeo.ENNIsDns
end
end

/- P.M65529 -/
/- 控制逐层提升所引入的距离误差。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
section Defs
variable {K : Type} [Field K] {W : GsGeo K} {q P : ℕ} [NeZero q] [NeZero P] (l ρ : ℝ≥0)
  (yo : (MSS → ZMod q) → W.M.F)
/-- 逐点定义mvPEqDet。 -/
def mvPEqDet (X : MSS → ZMod q) (E : MSS → ZMod P) : W.M.F := (APF.RMA.box (ρ • yo (mvPPoly2 X fun ω => -lieLeNorm E ω)) (l • entF W X))
open Classical in
/-- 按条件分段定义submZMod_17。 -/
def submZMod_17 (E : MSS → ZMod P) : W.M.F :=
  if h : ∃ X : MSS → ZMod q, LocU (pairV X E) then stabProj E (mvPEqDet l ρ yo h.choose E) else 0
variable {yo} (hy : Eqv yo) {X : MSS → ZMod q} {E : MSS → ZMod P}
/-- 由hX推出LocU。 -/
theorem posGt_3 (hu : LocU (pairV X E)) : LocU (mvPPoly2 X fun ω => -lieLeNorm E ω) :=
  let ⟨hX, _, hi⟩ := indepIff.1 hu
  (indep7 hX hi (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))).1
include hy
/-- 改写后证明mvPEqDet恒等式。 -/
theorem locEq_28 (hu : LocU (pairV X E)) (g : MixRen) : g • mvPEqDet l ρ yo X E = mvPEqDet l ρ yo (moveVar g X) (moveVar g E) := by
  rw [mvPEqDet, isoWithEq, smul_comm, hy g _ (posGt_3 hu), smul_comm, locE g (indepIff.1 hu).1.1]
  rfl
/-- 由smMatGt推出StabFix。 -/
theorem submMatrix_75 (hu : LocU (pairV X E)) : StabFix (pairV X E) (mvPEqDet l ρ yo X E) :=
  smMatGt (submMatrix_33 hy (posGt_3 hu) (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) ρ) (submMatrix_33 eqvSm (indepIff.1 hu).1 (smInj _ _) l)
/-- 逐点验证submZMod_17恒等式。 -/
theorem submZModEq_10 (hu : LocU (pairV X E)) : submZMod_17 l ρ yo E = stabProj E (mvPEqDet l ρ yo X E) := by
  have ex : ∃ X : MSS → ZMod q, LocU (pairV X E) := ⟨X, hu⟩
  obtain ⟨g, hg⟩ := conj' ex.choose_spec.1 hu.1 (bothA ex.choose_spec hu)
  have mvPolynomialInl : moveVar g ex.choose = X := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have inlAux_2 : moveVar g E = E := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  rw [submZMod_17, dite_eq_left ex, ← smMat11 E _ g inlAux_2, loc3, locEq_28 l ρ hy ex.choose_spec, mvPolynomialInl, inlAux_2]
/-- 改写后证明Eqv。 -/
theorem eqvSubmZMod : Eqv (submZMod_17 l ρ yo : (MSS → ZMod P) → W.M.F) := fun g E hE => by
  obtain ⟨X, hX, hi⟩ := isRatLeSqrt (ZMod q) hE.1
  have hu := finLI hX hE hi
  rw [submZModEq_10 l ρ hy hu, loc3, locEq_28 l ρ hy hu, submZModEq_10 l ρ hy (X := moveVar g X) (E := moveVar g E) (hu.locA g)]
/-- 改写后证明APF.RMA.box恒等式。 -/
theorem submZModEq_29 [W.IsDense] {Γ : Type} {Z : MSS → Γ} (hu : LocU (pairV X E)) (hi : Indep Z (pairV X E)) {a : W.M.F}
    (hN : IsPolar a) (ha : StabFix Z a) : (APF.RMA.box (a) (submZMod_17 l ρ yo E)) = stabProj (pairV Z E) ((APF.RMA.box (a) (mvPEqDet l ρ yo X E))) := by
  rw [distUEq hi (smInj2 _ _) hN ha (submMatrix_75 l ρ hy hu), submZModEq_10 l ρ hy hu]
end Defs
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {n : ℕ} {lam η : ℝ} {T : TowerConstsAux W n lam η}
  {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] {δ m : ℝ} {yo : (MSS → ZMod q) → W.M.F} (hy : Eqv yo)
  (hP : SubmZModIndepLamData T j δ m yo) (hm : 2 * (p : ℝ) ^ (n + 1) ≤ m) (l ρ : ℝ≥0)
include hj hP hm
omit [W.IsDense] in
/-- 由线性关系推出距离的上界。 -/
theorem distBound_253 {Δ : Type} {X : MSS → ZMod q} {A : MSS → Δ} {V : MSS → ℤ} {E : MSS → ZMod (p ^ n)} (hX : LocU X)
    (hi : Indep X A) (hV : DetBy V A) (hE : DetBy E A) (res : ∀ ω, (V ω : ZMod (p ^ n)) = E ω)
    (size : ∀ ω, (0 : ℝ) ≤ V ω ∧ (V ω : ℝ) ≤ 2 * (p : ℝ) ^ (n + 1)) :
    dist (yo (mvPPoly2 X fun ω => V ω - lieLeNorm E ω)) (yo X) ≤ δ := by
  refine hP.one X _ hX (indep2 hi fun ω ω' e => by simp only [lieLeNorm, hV ω ω' e, hE ω ω' e]) fun ω => ⟨?_, ?_⟩
  · refine (pow_dvd_pow _ hj).trans ?_
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, res, zMod13, sub_self]
  · have h₁ := neZeroSmLe E ω
    have h₂ : (lieLeNorm E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBd3 E ω
    have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
      pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
    have h₄ : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
    rw [Int.cast_sub, abs_le]
    constructor <;> linarith [(size ω).1, (size ω).2]
include hy
/-- 逐点验证DistSm。 -/
theorem submZModSubm_3 : DistSm (ρ * δ) (submZMod_17 l ρ yo : (MSS → ZMod (p ^ n)) → W.M.F) fun E => l • entF W E := fun E E₀ hu => by
  obtain ⟨sub14, eqvAux_53, hBddDeg2⟩ := indepIff.1 hu
  obtain ⟨X, eqv51, iX⟩ := isRatLeSqrt (ZMod q) hu.1
  obtain ⟨hIndep_11, hIndepEqElim⟩ := indep7 (V := lieLeNorm E₀) eqv51 iX (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  obtain ⟨eAux, hElim_2⟩ := shift sub14 hBddDeg2 (smInjSm E₀)
  obtain ⟨hValuationEqValuationIff, subtypeRange⟩ := indep7 (V := fun ω => -lieLeNorm E ω) eqv51 iX (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  set E' := fun ω => E ω + E₀ ω with hEImpl
  have i₀ : Indep E₀ (pairV X E) := indep12 iX hBddDeg2
  have hIndepEq_153 : Indep (mvPPoly2 X (lieLeNorm E₀)) (pairV E' E₀) := indep2 hIndepEqElim (by rw [hEImpl]; (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  have i₁ : Indep E₀ (pairV (mvPPoly2 X (lieLeNorm E₀)) E') := indep12 hIndepEq_153 hElim_2
  have p₀ := finLI eqv51 sub14 (indep2 iX (smInj _ _))
  have p₁ := finLI hIndep_11 eAux (indep2 hIndepEq_153 (smInj _ _))
  have hLamEqSm := (matH (W := W) eqvAux_53.1).smul l
  have submoduleZMod_2 : StabFix E₀ (l • entF W E₀) := smMat7 (smMat3 eqvAux_53.1) l
  have part : DetBy (pairV E₀ E') (pairV E₀ E) ∧ DetBy (pairV E₀ E) (pairV E₀ E') := by
    refine ⟨by rw [hEImpl]; (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]), fun ω ω' e => ?_⟩
    simp only [pairV, Prod.mk.injEq, hEImpl] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [boxMidEqL _ (l • entF W E₀), boxMidEqL _ (l • entF W E₀), submZModEq_29 l ρ hy p₁ i₁ hLamEqSm submoduleZMod_2, submZModEq_29 l ρ hy p₀ i₀ hLamEqSm submoduleZMod_2,
    projMonoEq part.1 part.2]
  refine (distBd12 _ _ _).trans ?_
  have merge : ∀ {Y : MSS → ZMod q} {L : MSS → ZMod (p ^ n)}, LocU (pairV Y L) → Indep E₀ (pairV Y L) →
      (APF.RMA.box (l • entF W E₀) (mvPEqDet l ρ yo Y L)) = (APF.RMA.box (ρ • yo (mvPPoly2 Y fun ω => -lieLeNorm L ω)) (l • entF W (pairV E₀ Y))) := fun {Y L} hY hi => by
    rw [mvPEqDet, indepGtEq hi hLamEqSm submoduleZMod_2 (submMatrix_33 hy (posGt_3 hY) (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) ρ)
      (submMatrix_33 eqvSm (indepIff.1 hY).1 (smInj _ _) l), (entropyindep (indep2 hi (smInj _ _))).1,
      boxE]
  have statement_eq_proof_type : entF W (pairV E₀ (mvPPoly2 X (lieLeNorm E₀))) = entF W (pairV E₀ X) := by
    refine leBdEq (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) fun ω ω' e => ?_
    simp only [pairV, Prod.mk.injEq, mvPPoly2, lieLeNorm] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [merge p₁ i₁, merge p₀ i₀, statement_eq_proof_type]
  refine (distBd18 _ _ _).trans ?_
  rw [RMA.distE]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  have carry := distBound_253 hj hP hm (V := fun ω => lieLeNorm E ω + lieLeNorm E₀ ω) (E := E') hValuationEqValuationIff subtypeRange (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) (by rw [hEImpl]; (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
    (fun ω => by simp [zMod13, hEImpl]) fun ω => by
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) :=
        pow_le_pow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) n.le_succ
      have h₁ : (lieLeNorm E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBd3 E ω
      have h₂ : (lieLeNorm E₀ ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBd3 E₀ ω
      rw [Int.cast_add]
      constructor <;> linarith [neZeroSmLe E ω, neZeroSmLe E₀ ω]
  convert carry using 3
  funext ω
  simp only [mvPPoly2]
  push_cast
  ring
/-- 逐点验证距离的上界。 -/
theorem distLeMul_27 {E E' : MSS → ZMod (p ^ n)} (hu : LocU (pairV E E')) :
    dist ((APF.RMA.box (ρ • hiN η lam • T.G j E') (submZMod_17 l ρ yo (isHomMap E E' p)))) ((APF.RMA.box (ρ • hiN η lam • T.G j E') (submZMod_17 l ρ yo E))) ≤
      2 * (ρ * δ) := by
  obtain ⟨sub14, eAux, hBddDeg2⟩ := indepIff.1 hu
  obtain ⟨X, eqv51, iX⟩ := isRatLeSqrt (ZMod q) hu.1
  have fL : DetBy (isHomMap E E' p) (pairV E E') := by unfold isHomMap; (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])
  obtain ⟨affA, iL⟩ : LocU (isHomMap E E' p) ∧ Indep (isHomMap E E' p) E' := shift sub14 hBddDeg2 (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  have i₀ : Indep E' (pairV X E) := indep12 iX hBddDeg2
  have i₁ : Indep E' (pairV X (isHomMap E E' p)) := indep12 (indep2 iX (zAux fL (smInj2 _ _))) iL
  have p₀ := finLI eqv51 sub14 (indep2 iX (smInj _ _))
  have p₁ := finLI eqv51 affA (indep2 iX fL)
  have eqvRefl := T.eqvReflMat j hj.le
  have real41 := ((eqvRefl.isCentered _ eAux).smul (hiN η lam)).smul ρ
  have sg16 : StabFix E' (ρ • hiN η lam • T.G j E') := smMat7 (submMatrix_33 eqvRefl.eqv eAux (smInjSm _) _) ρ
  have part : DetBy (pairV E' E) (pairV E' (isHomMap E E' p)) := fun ω ω' e => by
    simp only [pairV, Prod.mk.injEq, isHomMap] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [submZModEq_29 l ρ hy p₁ i₁ real41 sg16, submZModEq_29 l ρ hy p₀ i₀ real41 sg16,
    projMonoEq (Z := pairV E' (isHomMap E E' p)) (Z' := pairV E' E) (by unfold isHomMap; (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) part]
  refine (distBd12 _ _ _).trans ?_
  have merge : ∀ {L : MSS → ZMod (p ^ n)}, LocU (pairV X L) → Indep E' (pairV X L) →
      (APF.RMA.box (ρ • hiN η lam • T.G j E') (mvPEqDet l ρ yo X L)) =
        (APF.RMA.box (ρ • ((APF.RMA.box (yo (mvPPoly2 X fun ω => -lieLeNorm L ω)) (hiN η lam • T.G j E')))) (l • entF W X)) := fun {L} hL hi => by
    rw [mvPEqDet, (dist3 hi real41 sg16 (submMatrix_33 hy (posGt_3 hL) (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) ρ)
      (submMatrix_33 eqvSm eqv51 (smInj _ _) l)).2, boxE, boxMidEqL (ρ • hiN η lam • T.G j E')]
  rw [merge p₁ i₁, merge p₀ i₀]
  refine (distBd18 _ _ _).trans ?_
  rw [RMA.distE, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  obtain ⟨hValuationEqValuationIff, subtypeRange⟩ := indep7 (V := fun ω => -lieLeNorm E ω) eqv51 iX (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  obtain ⟨lamSm, i₂⟩ := indep7 (V := fun ω => -(p * lieLeNorm E' ω)) hValuationEqValuationIff subtypeRange (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  have two := hP.two _ E' (finLI hValuationEqValuationIff eAux (indep2 subtypeRange (smInj2 _ _)))
  have carry := distBound_253 hj hP hm (V := fun ω => lieLeNorm E ω + p * lieLeNorm E' ω) (E := isHomMap E E' p) lamSm i₂ (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) fL
    (fun ω => by simp [zMod13, isHomMap]) fun ω => by
      have h₀ : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_le
      have h₃ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ h₀ n.le_succ
      have h₁ : (lieLeNorm E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBd3 E ω
      have h₂ : (p : ℝ) * (lieLeNorm E' ω : ℝ) ≤ (p : ℝ) ^ (n + 1) := by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast qBd3 E' ω) (by positivity)
      have h₄ : 0 ≤ (p : ℝ) * (lieLeNorm E' ω : ℝ) := mul_nonneg (by positivity) (neZeroSmLe E' ω)
      push_cast
      constructor <;> linarith [neZeroSmLe E ω]
  rw [show (mvPPoly2 (mvPPoly2 (mvPPoly2 X fun ω => -lieLeNorm E ω) fun ω => -(p * lieLeNorm E' ω)) fun ω => lieLeNorm E ω + p * lieLeNorm E' ω - lieLeNorm (isHomMap E E' p) ω) =
    mvPPoly2 X fun ω => -lieLeNorm (isHomMap E E' p) ω from funext fun ω => by simp only [mvPPoly2]; push_cast; ring] at carry
  exact (dist_triangle _ _ _).trans ((add_le_add ((distBd18 _ _ _).trans carry) two).trans_eq (two_mul δ).symm)
end APF.ResGeo.ENNIsDns
end
end

/- P.M91534 -/
/- 控制逐层提升所引入的距离误差。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {n j : ℕ} (hj : j < n)
include hj
/-- 逐点验证DistSm。 -/
theorem high {lam η : ℝ} {T : TowerConstsAux W n lam η} {yh : (MSS → ZMod (p ^ n)) → W.M.F} (hy : Eqv yh) {c : ℝ≥0}
    (hc : lam ≤ c) {δ₁ δ₂ D ν : ℝ} (up : DistSm δ₁ yh fun E => lam.toNNReal • entF W E)
    (mapsToE : ∀ E E', LocU (pairV E E') → dist ((APF.RMA.box (c • T.G j E') (yh (isHomMap E E' p)))) ((APF.RMA.box (c • T.G j E') (yh E))) ≤ δ₂)
    (hD : ∀ E E' : MSS → ZMod (p ^ n), LocU E → LocU E' → radius ((APF.RMA.box (lam.toNNReal • entF W E) (c • T.G j E'))) ≤ D)
    (hν : ∀ E, LocU E → radius (polyIff (yh E)) ≤ ν) :
    DistSm (δ₁ + 2 * δ₂ + 2 * √(2 * D * ν)) yh fun E => lam.toNNReal • T.f j E := fun E E₀ hu => by
  obtain ⟨sub14, eqvAux_53, hBddDeg2⟩ := indepIff.1 hu
  obtain ⟨schemeIdealSheafData_4, hZMod_27, hZMod_26⟩ := isRatLeSqrt (ZMod (p ^ n)) hu.1
  obtain ⟨E', eAux, hElim_2⟩ := isRatLeSqrt (ZMod (p ^ n)) (hu.1.evalEqZero hZMod_27.1)
  have i₀ : Indep E₀ schemeIdealSheafData_4 := (indep2 hZMod_26 (smInj2 _ _)).symm
  have fL : ∀ A B : MSS → ZMod (p ^ n), DetBy (isHomMap A B p) (pairV A B) := fun A B => by unfold isHomMap; (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])
  obtain ⟨eA2, hIndepShift⟩ : LocU (isHomMap E₀ schemeIdealSheafData_4 p) ∧ Indep (isHomMap E₀ schemeIdealSheafData_4 p) schemeIdealSheafData_4 := shift eqvAux_53 i₀ (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  set l := lam.toNNReal
  have eqvRefl := T.eqvReflMat j hj.le
  have real41 : ∀ {L}, LocU L → IsPolar (c • T.G j L) := fun hL => (eqvRefl.isCentered _ hL).smul c
  have sg16 : ∀ {L}, LocU L → StabFix L (c • T.G j L) := fun hL => submMatrix_33 eqvRefl.eqv hL (smInjSm _) c
  have submoduleZMod_2 : StabFix (isHomMap E₀ schemeIdealSheafData_4 p) (l • entF W (isHomMap E₀ schemeIdealSheafData_4 p)) := smMat7 (smMat3 eA2.1) l
  set x := (APF.RMA.box (l • entF W (isHomMap E₀ schemeIdealSheafData_4 p)) (c • T.G j schemeIdealSheafData_4)) with hx
  have fx : StabFix (pairV E₀ schemeIdealSheafData_4) x := smMatGt (submoduleZMod_2.mono (fL _ _)) ((sg16 hZMod_27).mono (smInj2 _ _))
  have casesZero : IsPolar x := (polyIffMat hIndepShift ((matH eA2.1).smul l) submoduleZMod_2 (sg16 hZMod_27)).2 (real41 hZMod_27)
  have GcdCond_2 : stabProj E₀ x = l • T.f j E₀ := T.lam13 j hj c hc E₀ schemeIdealSheafData_4 (finLI eqvAux_53 hZMod_27 i₀)
  have step : ∀ {A A' : MSS → ZMod (p ^ n)}, LocU A → LocU A' → Indep A (pairV E₀ schemeIdealSheafData_4) →
      Indep A' (pairV (pairV A E₀) schemeIdealSheafData_4) →
      dist (stabProj (pairV E₀ A) ((APF.RMA.box (((APF.RMA.box (c • T.G j A') (yh A)))) (x)))) ((APF.RMA.box (yh A) (l • T.f j E₀))) ≤ √(2 * D * ν) ∧
      (APF.RMA.box (((APF.RMA.box (c • T.G j A') (yh (isHomMap A A' p))))) (x)) =
        (APF.RMA.box (((APF.RMA.box (c • T.G j A') (c • T.G j schemeIdealSheafData_4)))) (((APF.RMA.box (yh (isHomMap A A' p)) (l • entF W (isHomMap E₀ schemeIdealSheafData_4 p)))))) ∧
      LocU (pairV (isHomMap A A' p) (isHomMap E₀ schemeIdealSheafData_4 p)) := fun {A A'} powMemMem hNegNeZero iA hIndep7 => by
    have xEqZero : StabFix (pairV (pairV A E₀) schemeIdealSheafData_4) (yh A) := (hy.evalEqU powMemMem).mono (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
    have fx' : StabFix (pairV (pairV A E₀) schemeIdealSheafData_4) x := fx.mono (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
    obtain ⟨affA, iL⟩ : LocU (pairV (isHomMap A A' p) (isHomMap E₀ schemeIdealSheafData_4 p)) ∧ Indep (pairV (isHomMap A A' p) (isHomMap E₀ schemeIdealSheafData_4 p)) (pairV A' schemeIdealSheafData_4) :=
      shift (f := fun ω => (((p : ℤ) : ZMod (p ^ n)) * A' ω, ((p : ℤ) : ZMod (p ^ n)) * schemeIdealSheafData_4 ω))
        (finLI powMemMem eqvAux_53 (indep2 iA (smInj _ _))) (hIndep7.elimA (iA.elimA i₀).1).2 (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
    refine ⟨?_, ?_, affA⟩
    · rw [← (dist3 hIndep7 (real41 hNegNeZero) (sg16 hNegNeZero) xEqZero fx').2,
        projMatEq hIndep7 (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) (real41 hNegNeZero) (sg16 hNegNeZero) (smMatGt xEqZero fx'), boxMidEqL (yh A), boxMidEqL (yh A), ← GcdCond_2]
      have := distLeMul17 iA.symm (smInj _ _) (smInjSm A) fx (hy.evalEqU powMemMem) casesZero
        (GcdCond_2 ▸ ((T.eqvInd j hj).isCentered _ eqvAux_53).smul l) (hD _ _ eA2 hZMod_27) ((uId4 (hy.evalEqU powMemMem)).symm ▸ hν A powMemMem)
      rwa [uId4 (hy.evalEqU powMemMem)] at this
    · rw [hx, boxMidEqL (l • entF W _)]
      exact (dist2 iL.symm (real41 hNegNeZero) (real41 hZMod_27)
        ((polyIffMat (indep2 hIndep7 (smInj2 _ _)) (real41 hNegNeZero) (sg16 hNegNeZero) (sg16 hZMod_27)).2 (real41 hZMod_27))
        ((sg16 hNegNeZero).mono (smInj _ _)) ((sg16 hZMod_27).mono (smInj2 _ _))
        ((hy.evalEqU (indepIff.1 affA).1).mono (smInj _ _)) (submoduleZMod_2.mono (smInj2 _ _))).2.2
  have hIndepEq_15 : Indep E (pairV E₀ schemeIdealSheafData_4) := ((indep2 hZMod_26 (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]) : DetBy (pairV E₀ E) (pairV E E₀))).elimA
    hBddDeg2.symm).1.symm.mono (smInjSm _) (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  obtain ⟨powMemMem, iA⟩ := shift sub14 hIndepEq_15 (smInj _ _)
  obtain ⟨hNegNeZero, hIndep7⟩ := shift eAux hElim_2 (smInj2 _ _)
  obtain ⟨a₀, b₀, affA⟩ := step sub14 eAux hIndepEq_15 hElim_2
  obtain ⟨a₁, b₁, -⟩ := step powMemMem hNegNeZero iA (indep2 hIndep7 (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])))
  have hIndepEq_35 := (distBd18 _ _ x).trans (mapsToE E E' (finLI sub14 eAux (indep2 hElim_2 (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))).symm))
  have hIndepEq_41 := (distBd18 _ _ x).trans (mapsToE _ _ (finLI powMemMem hNegNeZero (indep2 hIndep7 (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))).symm))
  have flat := T.hLe_15 j hj.le _ _ (finLI eAux hZMod_27 (indep2 hElim_2 (smInj2 _ _)))
  rw [b₀] at hIndepEq_35
  rw [b₁, ← boxE, flat, boxE, show isHomMap (fun ω => E ω + E₀ ω) (fun ω => E' ω + schemeIdealSheafData_4 ω) p =
    fun ω => isHomMap E E' p ω + isHomMap E₀ schemeIdealSheafData_4 p ω from funext fun ω => by simp only [isHomMap]; ring] at hIndepEq_41
  have mid := (distBd17 ((APF.RMA.box (c • T.G j E') (c • T.G j schemeIdealSheafData_4))) _ _).trans (up _ _ affA)
  have exMatFull := (distBd12 (pairV E₀ E) _ _).trans ((dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add ((dist_comm _ _).trans_le hIndepEq_41) mid) hIndepEq_35))
  have part : DetBy (pairV E₀ E) (pairV E₀ fun ω => E ω + E₀ ω) := fun ω ω' e => by
    simp only [pairV, Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by simpa [e.1] using e.2⟩
  rw [projMonoEq (Z' := pairV E₀ E) (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add a₁ exMatFull) a₀).trans_eq (by ring))
variable {s : Sc} {C₀ : ℕ} (h : PowSqLe s n C₀ p) {T : TowerConstsAux W n s.lam s.srMem} {q : ℕ} [NeZero q] {δ : ℝ}
  {yo : (MSS → ZMod q) → W.M.F} (hS : LeShift T j δ yo) {ρ : ℝ≥0}
include h hS
/-- 由线性关系推出DistSm。 -/
theorem low (realAux_31 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hρ : 1 ≤ ρ) {D ν : ℝ}
    (hD : ∀ E E' : MSS → ZMod (p ^ n), LocU E → LocU E' → radius ((APF.RMA.box (ρ • T.q j E) (s.lamE • entF W E'))) ≤ D)
    (hν : ∀ E : MSS → ZMod (p ^ n), LocU E → radius (polyIff (submZMod_17 s.lamE ρ yo E)) ≤ ν) :
    DistSm (ρ * (δ + 1) + 2 * (√(2 * D * ν) + √(s.lam ^ 2 / ρ))) (fun E => s.lamE • T.G (j + 1) E) (submZMod_17 s.lamE ρ yo) :=
    fun E' E hu => by
  obtain ⟨eAux, sub14, hBddDeg2⟩ := indepIff.1 hu
  obtain ⟨X, eqv51, iX⟩ := isRatLeSqrt (ZMod q) hu.1
  have hIndepEq_74 := finLI eqv51 sub14 (indep2 iX (smInj2 _ _))
  obtain ⟨B, hComapEqHB, iMemRules⟩ := isRatLeSqrt (ZMod (p ^ n)) (eAux.1.evalEqZero hIndepEq_74.1)
  have eqvRefl := T.hLt2 j hj
  have hValuationEqValuationIff := posGt_3 hIndepEq_74
  set arRoth := mvPPoly2 X fun ω => -lieLeNorm E ω with hAlgebraMapCoeff
  have fWCore : DetBy arRoth (pairV X E) := by rw [hAlgebraMapCoeff]; (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])
  have step : ∀ {B₁ A : MSS → ZMod (p ^ n)}, LocU (pairV B₁ A) → Indep (pairV B₁ A) (pairV X E) →
      dist (stabProj (pairV A E) ((APF.RMA.box (((APF.RMA.box (ρ • T.q j B₁) (s.lamE • entF W fun ω => A ω + B₁ ω)))) (mvPEqDet s.lamE ρ yo X E))))
        ((APF.RMA.box (s.lamE • T.G (j + 1) A) (submZMod_17 s.lamE ρ yo E))) ≤ √(2 * D * ν) + √(s.lam ^ 2 / ρ) ∧
      (APF.RMA.box (((APF.RMA.box (ρ • T.q j B₁) (s.lamE • entF W fun ω => A ω + B₁ ω)))) (mvPEqDet s.lamE ρ yo X E)) =
        (APF.RMA.box (ρ • ((APF.RMA.box (T.q j B₁) (yo arRoth)))) (s.lamE • entF W (pairV (fun ω => A ω + B₁ ω) X))) := fun {B₁ A} hProdEq_3 mvPolyAux_1032 => by
    obtain ⟨hIndepIff_23, powMemMem, i₁⟩ := indepIff.1 hProdEq_3
    obtain ⟨uS, algebraMapIdeal⟩ := shift powMemMem i₁.symm (smInjSm B₁)
    have instValSubrMax := (eqvRefl.isCentered _ hIndepIff_23).smul ρ
    have hLamEqSm := (matH (W := W) uS.1).smul s.lamE
    have algMap5 : StabFix (pairV B₁ A) (ρ • T.q j B₁) := submMatrix_33 eqvRefl.eqv hIndepIff_23 (smInj _ _) ρ
    have submoduleZMod_2 : StabFix (pairV B₁ A) (s.lamE • entF W fun ω => A ω + B₁ ω) := submMatrix_33 eqvSm uS (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) _
    have casesZero := (polyIffMat algebraMapIdeal.symm instValSubrMax (submMatrix_33 eqvRefl.eqv hIndepIff_23 (smInjSm _) ρ) (smMat7 (smMat3 uS.1) s.lamE)).2 hLamEqSm
    constructor
    · have e := add17 (eqvSmul eqvRefl.eqv ρ) s.lamE (finLI powMemMem hIndepIff_23 i₁.symm)
      obtain ⟨n₄, rat4⟩ := T.hLamGt j hj ρ hρ A powMemMem
      have e' := submZModEq_10 s.lamE ρ hS.eqv hIndepEq_74
      have := distLeMul17 mvPolyAux_1032 (smInj2 _ _) (smInj2 _ _) (smMatGt algMap5 submoduleZMod_2) (submMatrix_75 s.lamE ρ hS.eqv hIndepEq_74) casesZero (e ▸ n₄)
        (hD _ _ hIndepIff_23 uS) (e' ▸ hν E sub14)
      rw [← e, ← e'] at this
      exact (dist_triangle _ _ _).trans (add_le_add this ((distBd18 _ _ _).trans (Real.le_sqrt_of_sq_le rat4)))
    · rw [mvPEqDet, ← (dist2 mvPolyAux_1032 instValSubrMax hLamEqSm casesZero algMap5 submoduleZMod_2 (submMatrix_33 hS.eqv hValuationEqValuationIff fWCore ρ)
        (submMatrix_33 eqvSm eqv51 (smInj _ _) _)).2.2, (entropyindep (mvPolyAux_1032.mono (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) (smInj _ _))).1, boxE,
        boxE]
  have i₀ : Indep (pairV B E') (pairV X E) := (iMemRules.elimA (iX.elimA hBddDeg2).2).1
  have u₀ := finLI hComapEqHB eAux (indep2 iMemRules (smInj _ _))
  obtain ⟨u₁, i₁⟩ : LocU (pairV (fun ω => B ω + (sm2 _ (lieLeNorm X) ω - E ω)) fun ω => E' ω + E ω) ∧
      Indep (pairV (fun ω => B ω + (sm2 _ (lieLeNorm X) ω - E ω)) fun ω => E' ω + E ω) (pairV X E) :=
    shift (f := fun ω => (sm2 _ (lieLeNorm X) ω - E ω, E ω)) u₀ i₀ (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  obtain ⟨a₀, b₀⟩ := step u₀ i₀
  obtain ⟨a₁, b₁⟩ := step u₁ i₁
  have statement_eq_proof_type : entF W (pairV (fun ω => (E' ω + E ω) + (B ω + (sm2 _ (lieLeNorm X) ω - E ω))) X) =
      entF W (pairV (fun ω => E' ω + B ω) X) := by
    refine leBdEq (fun ω ω' e => ?_) fun ω ω' e => ?_ <;>
      simp only [pairV, Prod.mk.injEq, sm2, lieLeNorm] at e ⊢ <;> obtain ⟨e₁, e₂⟩ := e
    · exact ⟨by rw [e₂]; linear_combination e₁, e₂⟩
    · exact ⟨by rw [e₂] at e₁; linear_combination e₁, e₂⟩
  have part : DetBy (pairV E' E) (pairV (fun ω => E' ω + E ω) E) := fun ω ω' e => by
    simp only [pairV, Prod.mk.injEq] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩
  have hIndepEq_53 : Indep B arRoth := indep2 iMemRules (zA2 fWCore (smInj2 _ _))
  have degEv := hS.degEv arRoth hValuationEqValuationIff B hComapEqHB hIndepEq_53
  have wrap := (smLePow eqv51 (V := fun ω => -lieLeNorm E ω) (indep2 iX (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))) (m := (p : ℝ) ^ n)
    fun ω => by simpa using qBd E ω).trans realAux_31
  have dq := opTgt h.powLamLe h.logBd27 eqvRefl.eqv (valIffComap.1 (T.diagonalLePow j hj)) (indepIff.1 u₁).1
    (shift (f := fun ω => ((arRoth ω).val : ZMod (p ^ n))) hComapEqHB hIndepEq_53 (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))).1
    ((mesSmLe fun ω hNeA hw => hNeA (by
      have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) hw
      simp only [Int.cast_add, Int.cast_neg, zMod13] at this
      rw [sm2, sub_eq_add_neg, ← this, lieLeNorm, Int.cast_natCast])).trans
      (wrap.trans (by linarith [h.ncardCard 3, h.ncardCard 4])))
  have exMatFull : dist ((APF.RMA.box (ρ • ((APF.RMA.box (T.q j (fun ω => B ω + (sm2 _ (lieLeNorm X) ω - E ω))) (yo arRoth)))) (s.lamE • entF W (pairV (fun ω => E' ω + B ω) X))))
      ((APF.RMA.box (ρ • ((APF.RMA.box (T.q j B) (yo arRoth)))) (s.lamE • entF W (pairV (fun ω => E' ω + B ω) X)))) ≤ ρ * (δ + 1) := by
    refine (distBd18 _ _ _).trans ?_
    rw [RMA.distE]
    refine mul_le_mul_of_nonneg_left ((dist_triangle _ _ _).trans
      ((add_le_add ((distBd18 _ _ _).trans dq) degEv).trans ?_)) ρ.coe_nonneg
    linarith [h.mulLeOne_3 h.lamBound_17.2]
  rw [b₀] at a₀
  rw [b₁, statement_eq_proof_type, projMonoEq (Z' := pairV E' E) (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) part, dist_comm] at a₁
  exact (dist_triangle4 _ _ _ _).trans
    ((add_le_add (add_le_add a₁ ((distBd12 _ _ _).trans exMatFull)) a₀).trans_eq (by ring))
/-- 由线性关系推出距离的上界。 -/
theorem distLeAdd_13 (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {m : ℝ} (hP : SubmZModIndepLamData T j δ m yo) {q' : ℕ} [NeZero q']
    (hm : (p : ℝ) ^ n ≤ m) (hm' : (q' : ℝ) ≤ m) {X : MSS → ZMod q} {X' : MSS → ZMod q'} {E : MSS → ZMod (p ^ n)}
    (eqv51 : LocU X) (sub14 : LocU E) (hi : Indep X (pairV E X')) (hat : eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm X') ω) ≤ s.J⁻¹ ^ 3) :
    dist (stabProj X' ((APF.RMA.box (ρ • yo X) (s.lamE • entF W (mvPPoly2 X (lieLeNorm X')))))) (submZMod_17 s.lamE ρ yo E) ≤ ρ * (3 * δ + 1) := by
  classical
  obtain ⟨hValuationEqValuationIff, subtypeRange⟩ := indep7 (V := lieLeNorm X') eqv51 hi (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  have hIndepEq_49 := finLI hValuationEqValuationIff sub14 (indep2 subtypeRange (smInj _ _))
  have xMembership_2 : DetBy X (pairV (mvPPoly2 X (lieLeNorm X')) X') := fun ω ω' e => by
    simp only [pairV, Prod.mk.injEq, mvPPoly2, lieLeNorm] at e
    simpa [e.2] using e.1
  rw [submZModEq_10 s.lamE ρ hS.eqv hIndepEq_49, ← resEq subtypeRange (smInj _ _) (submMatrix_75 s.lamE ρ hS.eqv hIndepEq_49),
    ← resEq subtypeRange (smInj2 _ _) (smMatGt (submMatrix_33 hS.eqv eqv51 xMembership_2 ρ) (submMatrix_33 eqvSm hValuationEqValuationIff (smInj _ _) _))]
  refine (distBd12 _ _ _).trans ((distBd18 _ _ _).trans ?_)
  rw [RMA.distE]
  refine mul_le_mul_of_nonneg_left ?_ ρ.coe_nonneg
  set V : MSS → ℤ := fun ω => if E ω = sm2 _ (lieLeNorm X') ω then lieLeNorm X' ω - lieLeNorm E ω else 0 with hV
  have fVA : DetBy V (pairV E X') := by rw [hV]; (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])
  have one := hP.one X V eqv51 (indep2 hi fVA) fun ω => by
    have h₁ : (lieLeNorm E ω : ℝ) ≤ (p : ℝ) ^ n := by exact_mod_cast qBd3 E ω
    have h₂ := qBd3 X' ω
    have h₃ := neZeroSmLe E ω
    have h₄ := neZeroSmLe X' ω
    simp only [hV]
    split_ifs with e
    · refine ⟨(pow_dvd_pow _ hj).trans ?_, ?_⟩
      · rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, zMod13, e, sm2, sub_self]
      · rw [Int.cast_sub, abs_le]
        constructor <;> linarith
    · exact ⟨dvd_zero _, by rw [Int.cast_zero, abs_zero]; linarith⟩
  have up := opTgt h.powLamLe hq hS.eqv hS.up (indep7 eqv51 hi fVA).1 (posGt_3 hIndepEq_49)
    ((mesSmLe fun ω hNeA e => hNeA (by simp only [mvPPoly2, hV, ite_eq_left e]; push_cast; ring)).trans hat)
  linarith [dist_triangle_left (yo X) (yo (mvPPoly2 (mvPPoly2 X (lieLeNorm X')) fun ω => -lieLeNorm E ω)) (yo (mvPPoly2 X V)),
    h.mulLeOne_3 h.lamBound_17.2]
end APF.ResGeo.ENNIsDns
end
end

/- P.M74619 -/
/- 控制逐层提升所引入的距离误差。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : PowSqLe s n C₀ p)
omit [NeZero p] in
/-- 改写后证明差恒等式。 -/
theorem add56 {Γ Δ : Type} [Fintype Γ] [AddCommGroup Γ] [Fintype Δ] {y : (MSS → Γ) → W.M.F} (hy : Eqv y) (l : ℝ≥0)
    {E L : MSS → Γ} {Q : MSS → Δ} (hu : LocU (pairV E Q)) (hL : LocU L) (hi : Indep (pairV E Q) L) :
    stabProj L ((APF.RMA.box (y (fun ω => E ω - L ω)) (l • entF W (pairV E Q)))) = shiftProj W l y L := by
  obtain ⟨sub14, subalgebraAux_21, hESubtypeRange⟩ := indepIff.1 hu
  have logMvPoly : Indep Q (pairV E L) := (indep12 hi.symm hESubtypeRange).mono (smInjSm _) (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  obtain ⟨uD, frameFrame⟩ := indepGt6 sub14 (indep3 hi (smInj _ _)) (smInjSm L)
  have xEqZero : StabFix (pairV E L) (y fun ω => E ω - L ω) := (hy.evalEqU uD).mono (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  have evenFm : StabFix (pairV E L) (l • entF W E) := submMatrix_33 eqvSm sub14 (smInj _ _) l
  have hMulLeQ := (matH (W := W) subalgebraAux_21.1).smul l
  have mvPolynomialEval_2 : StabFix Q (l • entF W Q) := smMat7 (smMat3 subalgebraAux_21.1) l
  rw [(entropyindep hESubtypeRange).1, boxE, boxMidEqL (l • entF W E), ← indepGtEq logMvPoly hMulLeQ mvPolynomialEval_2 xEqZero evenFm,
    projMatEq logMvPoly (smInj2 _ _) hMulLeQ mvPolynomialEval_2 (smMatGt xEqZero evenFm), add17 hy l (finLI hL uD frameFrame.symm)]
  simp
include h
omit [NeZero p] [W.IsDense] in
/-- 用外延性验证距离的上界。 -/
theorem zModEq_30 {q m : ℕ} [NeZero q] [NeZero m] (hq : Real.log q ≤ s.J) {X : MSS → ZMod q} {E : MSS → ZMod m}
    {Q : MSS → Fin (q / m)} (hX : Loc X) (hu : Loc (pairV E Q))
    (hpr : eventProb (fun ω => lieLeNorm X ω ≠ lieLeNorm E ω + m * (Q ω : ℕ)) ≤ s.J⁻¹ ^ 3) :
    dist (entF W X) (entF W (pairV E Q)) ≤ 2 * zilberHeights s := by
  have back : DetBy (pairV E Q) fun ω => lieLeNorm E ω + m * (Q ω : ℕ) := fun ω ω' e => by
    have cardAux_2 : E ω = E ω' := by simpa [zMod13] using congrArg (Int.cast : ℤ → ZMod m) e
    have m0 : (m : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne m
    simp only [lieLeNorm, cardAux_2, add_right_inj, mul_eq_mul_left_iff, m0, or_false, Nat.cast_inj] at e
    exact Prod.ext cardAux_2 (Fin.ext e)
  have univ6 : DetBy (fun ω => lieLeNorm E ω + m * (Q ω : ℕ)) (pairV E Q) := by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])
  have card : ∀ {Γ : Type} [Fintype Γ] (Z : MSS → Γ) (f : Γ → ℤ), (Set.range (f ∘ Z)).ncard ≤ Fintype.card Γ :=
    fun Z f => by
      rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, Set.range_comp]
      exact (Set.ncard_image_le (Set.toFinite _)).trans (Set.ncard_le_ncard (Set.subset_univ _))
  rw [leBdEq (zInj X) (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]) : DetBy (lieLeNorm X) X), leBdEq back univ6]
  refine distLeMul_14 h.powLamLe (hX.rootConjecture (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))) (hu.rootConjecture univ6) (N := q) ?_ ?_ hq hpr
  · exact (card X fun x => x.val).trans_eq (ZMod.card q)
  · refine (card (pairV E Q) fun a => a.1.val + m * (a.2 : ℕ)).trans ?_
    simpa using Nat.mul_div_le q m
/-- 由多项式不等式推出所需的E₀存在。 -/
theorem maxIdealId2 {T : TowerConstsAux W n s.lam s.srMem} {j : ℕ} (hj : j < n) {q : ℕ} [NeZero q] (hq : Real.log q ≤ s.J)
    (realAux_31 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hle : p ^ n ≤ q) {ρ : ℝ≥0} (hρ : 1 ≤ ρ) (hLamBd4 : ρ ≤ s.lam)
    {X' : MSS → ZMod q} {V : MSS → ℤ} (hX : LocU X') (hi : Indep X' V) {m : ℝ} (hm : ∀ ω, |(V ω : ℝ)| ≤ m)
    (hmqCore : m / q ≤ s.J⁻¹ ^ 5) {X₀ L₀ : MSS → ZMod (p ^ n)} (eAux_3 : LocU X₀)
    (hSubmDistinct_5 : eventProb (fun ω => X₀ ω ≠ sm2 _ (lieLeNorm X') ω) ≤ 2 * s.J⁻¹ ^ 5) (eA2 : LocU L₀)
    (hSmNe3 : eventProb (fun ω => L₀ ω ≠ sm2 _ V ω) ≤ 2 * s.J⁻¹ ^ 5) : ∃ E₀, FilterPrimesPrimes s E₀ (lieLeNorm X') ∧ ∀ E, FilterPrimesPrimes s E V →
      dist (stabProj V ((APF.RMA.box (ρ • T.q j E₀) (s.lamE • entF W (mvPPoly2 X' V))))) (s.lamE • T.G (j + 1) E) ≤ √(s.lam ^ 2 / ρ) + 3 := by
  obtain ⟨cardGt, s4A⟩ := h.ncardCard 4
  obtain ⟨hNcardCard, s3A⟩ := h.ncardCard 3
  obtain ⟨L, affA, iL, idealA5⟩ := exSmZMod (V := sm2 (p ^ n) V) hi.symm (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) eA2
  obtain ⟨E₀, eqvAux_53, hSubm_22, hSubmDistinct_4⟩ := exSmZMod (V := sm2 (p ^ n) (lieLeNorm X')) iL.symm (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) eAux_3
  replace idealA5 := idealA5.trans hSmNe3
  replace hSubmDistinct_4 := hSubmDistinct_4.trans hSubmDistinct_5
  refine ⟨E₀, ⟨eqvAux_53, hSubmDistinct_4.trans (by linarith)⟩, fun E hE => ?_⟩
  obtain ⟨hValuationEqValuationIff, subtypeRange⟩ := indep7 hX iL.symm (smInj2 _ _)
  obtain ⟨E'', Q, hESubtypeRange_2, hESubtypeRange, split⟩ := fEqCoeff hle hValuationEqValuationIff subtypeRange
  replace split := split.trans (by exact_mod_cast realAux_31)
  have wrap := (smLePow hX hi hm).trans hmqCore
  have hIndepIffEq_10 := (indepIff.1 hESubtypeRange_2).1
  have uD := (indepGt6 hIndepIffEq_10 (hESubtypeRange.mono (smInj _ _) (smInj _ _)) (smInjSm L)).1
  have boundRange : eventProb (fun ω => E₀ ω ≠ E'' ω - L ω) ≤ s.J⁻¹ ^ 3 := by
    refine (addBd5 (addBd10 hSubmDistinct_4 idealA5) (addBd10 split wrap) fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)
    simp only [not_or, not_not, sm2] at h₁ h₂
    have := congrArg (Int.cast : ℤ → ZMod (p ^ n)) (h₂.1.symm.trans h₂.2)
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero, zMod13] at this
    rw [h₁.1, h₁.2, this, add_sub_cancel_right]
  have eqvRefl := T.hLt2 j hj
  have dq := opTgt h.powLamLe h.logBd27 eqvRefl.eqv (valIffComap.1 (T.diagonalLePow j hj)) eqvAux_53 uD boundRange
  have natStarEqGt := zModEq_30 (W := W) h hq hValuationEqValuationIff.1 hESubtypeRange_2.1 (split.trans (by linarith))
  have instLogDetMax := opTgt h.powLamLe h.logBd27 (T.eqvReflMat (j + 1) hj).eqv (oneSmulGe (T.diffHj (j + 1) hj)) affA hE.1
    ((addBd5 idealA5 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  set u := (APF.RMA.box (ρ • T.q j E₀) (s.lamE • entF W (mvPPoly2 X' V))) with hu
  set u' := (APF.RMA.box (ρ • T.q j (fun ω => E'' ω - L ω)) (s.lamE • entF W (pairV E'' Q))) with hu'
  have e₁ : stabProj (pairV L V) u = stabProj V u := resEq hSubm_22 (smInj2 _ _)
    (smMatGt (submMatrix_33 eqvRefl.eqv eqvAux_53 (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) ρ) (submMatrix_33 eqvSm hValuationEqValuationIff (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) _))
  have e₂ : stabProj (pairV L V) u' = stabProj L u' := resEq hESubtypeRange (smInj _ _)
    (smMatGt (submMatrix_33 eqvRefl.eqv uD (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) ρ) (submMatrix_33 eqvSm hESubtypeRange_2 (smInj _ _) _))
  have e₃ : stabProj L u' = shiftProj W s.lamE (fun E' => ρ • T.q j E') L :=
    add56 (eqvSmul eqvRefl.eqv ρ) s.lamE hESubtypeRange_2 affA (indep2 hESubtypeRange (smInj _ _))
  have SubmIdealCondCond := Real.le_sqrt_of_sq_le (T.hLamGt j hj ρ hρ L affA).2
  have hDistEqBy_26 : dist u u' ≤ 2 := by
    refine (distBd _ _ _ _).trans ?_
    rw [RMA.distE, RMA.distE, h.lamEqEqLam]
    have h₁ : (ρ : ℝ) * dist (T.q j E₀) (T.q j fun ω => E'' ω - L ω) ≤ s.lam * (4 * (2 * s.lam) * zilberHeights s) := by
      refine mul_le_mul hLamBd4 (dq.trans ?_) dist_nonneg h.lamStrictBd.le
      have := h.lamBound_17.2
      have := valNonneg23 s
      rw [mul_zero, zero_add]
      gcongr
    have h₂ := mul_le_mul_of_nonneg_left natStarEqGt h.lamStrictBd.le
    nlinarith [h.powLeRightLeTransLe, h.mulLeOne_3 (ϱ := s.lam) (by linarith [h.lamStrictBd]), valNonneg23 s, h.lamStrictBd]
  have mAux_3 : dist (s.lamE • T.G (j + 1) L) (s.lamE • T.G (j + 1) E) ≤ 1 := by
    rw [RMA.distE, h.lamEqEqLam]
    refine (mul_le_mul_of_nonneg_left instLogDetMax h.lamStrictBd.le).trans ?_
    simpa [mul_left_comm, mul_assoc] using h.mulLeOne_3 (ϱ := s.lam) (by linarith [h.lamStrictBd])
  have evalBd := (distBd12 (pairV L V) u u').trans hDistEqBy_26
  rw [e₁, e₂, e₃] at evalBd
  linarith [dist_triangle4 (stabProj V u) (shiftProj W s.lamE (fun E' => ρ • T.q j E') L) (s.lamE • T.G (j + 1) L)
    (s.lamE • T.G (j + 1) E), show dist (shiftProj W s.lamE (fun E' => ρ • T.q j E') L) (s.lamE • T.G (j + 1) L) ≤ _ from SubmIdealCondCond]
/-- 逐点验证所需的E₁存在。 -/
theorem symNe {x x' : (MSS → ZMod (p ^ n)) → W.M.F} {X Y : MSS → ℤ} {Q : ℤ} {E' L₀ : MSS → ZMod (p ^ n)} (hx : CtrEqv x)
    (hx' : CtrEqv x') (le : Le x (entF W)) (eA2 : LocU L₀)
    (hSmNe3 : eventProb (fun ω => L₀ ω ≠ sm2 _ (fun ω => X ω + Q * Y ω) ω) ≤ 2 * s.J⁻¹ ^ 5) (eAux : LocU E')
    (hi : Indep E' fun ω => X ω + Q * Y ω) (hSmNe2 : eventProb (fun ω => E' ω ≠ sm2 _ Y ω) ≤ s.J⁻¹ ^ 5) :
    ∃ E₁ E₂, LocU (pairV E₁ E₂) ∧ eventProb (fun ω => E₁ ω ≠ sm2 _ X ω ∨ E₂ ω ≠ sm2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, FilterPrimesPrimes s E (fun ω => X ω + Q * Y ω) →
        dist (stabProj (fun ω => X ω + Q * Y ω) ((APF.RMA.box (x (isHomMap E₁ E₂ Q)) (x' E₂)))) (x E) ≤ 8 * zilberHeights s := by
  obtain ⟨cardGt, s4A⟩ := h.ncardCard 4
  obtain ⟨hNcardCard, s3A⟩ := h.ncardCard 3
  set V := fun ω => X ω + Q * Y ω with hV
  have fVA : DetBy (sm2 (p ^ n) V) V := fun ω ω' e => congrArg Int.cast e
  obtain ⟨L, affA, iL, idealA5⟩ := exSmZMod hi.symm fVA eA2
  replace idealA5 := idealA5.trans hSmNe3
  obtain ⟨u₁, i₁⟩ := indepGt6 (f := fun ω => (Q : ZMod (p ^ n)) * E' ω) affA (indep3 iL (smInj _ _))
    (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  refine ⟨_, E', finLI u₁ eAux i₁, ?_, fun E hE => ?_⟩
  · refine (addBd5 idealA5 hSmNe2 fun ω h₁ h₂ => ?_).trans (by linarith)
    simp only [not_or, not_not, sm2, hV] at h₁ h₂ ⊢
    simp [h₁, h₂]
  rw [show isHomMap (fun ω => L ω - (Q : ZMod (p ^ n)) * E' ω) E' Q = L from funext fun ω => by simp [isHomMap], boxMidEqL,
    projMatEq iL.symm (smInj2 _ _) (hx'.isCentered _ eAux) (hx'.eqv.evalEqU eAux) ((hx.eqv.evalEqU affA).mono (smInj _ _))]
  have d₁ := distLeAdd6 h.powLamLe h.logBd27 hx.eqv (oneSmulGe le) affA hi.2.1 fVA idealA5 (by linarith)
  have d₂ := opTgt h.powLamLe h.logBd27 hx.eqv (oneSmulGe le) affA hE.1
    ((addBd5 idealA5 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  simp only [NNReal.coe_one] at d₁ d₂
  linarith [dist_triangle_left (stabProj V (x L)) (x E) (x L)]
end APF.ResGeo.ENNIsDns
end
end

/- P.M92858 -/
/- 控制逐层提升所引入的距离误差。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : PowSqLe s n C₀ p)
  {T : TowerConstsAux W n s.lam s.srMem} {j : ℕ} (hj : j < n) {q q' : ℕ} [NeZero q] [NeZero q']
  (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J) {δ : ℝ} {yo : (MSS → ZMod q) → W.M.F} (hS : LeShift T j δ yo)
  (hP : PderivGt T s j δ q' yo)
  (mulEqCard : ∀ Y : MSS → ZMod q', LocU Y →
    ∃ E : MSS → ZMod (p ^ n), LocU E ∧ eventProb (fun ω => E ω ≠ sm2 _ (lieLeNorm Y) ω) ≤ 2 * s.J⁻¹ ^ 5)
include h hq hS hP mulEqCard
/-- 逐点验证所需的X存在。 -/
theorem zModLeDist_2 {Δ : Type} {X₁ : MSS → ZMod q} {A : MSS → Δ} {Z : MSS → ℤ} (hX : LocU X₁) (hi : Indep X₁ A)
    (hZImpl : DetBy Z A) {m : ℝ} (hm : ∀ ω, |(Z ω : ℝ)| ≤ m) (hmqCore : m / q' ≤ s.J⁻¹ ^ 5) :
    ∃ (X : MSS → ZMod q) (E : MSS → ZMod (p ^ n)), LocU X ∧ LocU E ∧ Indep X (pairV E A) ∧ Indep E (pairV X₁ A) ∧
      dist ((APF.RMA.box (yo (mvPPoly2 X₁ fun ω => p * Z ω)) (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z))))
        ((APF.RMA.box (yo X) (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z)))) ≤ 3 * δ + 1 ∧
      dist ((APF.RMA.box (yo X₁) (hiN s.srMem s.lam • T.G j E))) ((APF.RMA.box (yo X) (hiN s.srMem s.lam • T.G j E))) ≤ δ := by
  obtain ⟨Y, hY, iY⟩ := isRatLeSqrt (ZMod q') (hX.1.evalEqZero hi.2.1)
  obtain ⟨E₀, dist12, distLeMul2⟩ := mulEqCard Y hY
  obtain ⟨E, hE, hBddDeg2, hMap_81⟩ := exSmZMod (V := sm2 (p ^ n) (lieLeNorm Y)) iY (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) dist12
  have hat := hMap_81.trans distLeMul2
  have hIndepEqElim_2 : Indep X₁ (pairV (pairV E Y) A) := (hBddDeg2.elimA hi).2
  obtain ⟨eqv51, iX⟩ := indep7 (V := fun ω => -(p * lieLeNorm Y ω)) hX hIndepEqElim_2 (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  set X := mvPPoly2 X₁ fun ω => -(p * lieLeNorm Y ω) with hAlgebraMapEqEval
  have hIndepEq_32 : Indep Y A := indep2 iY (smInj2 _ _)
  have hIndepEq_25 : Indep E (pairV X₁ A) := indep3 hBddDeg2 (smInj _ _)
  obtain ⟨hIndep_17, -⟩ := indep7 hY hIndepEq_32 hZImpl
  obtain ⟨hSubm_9, -⟩ := indep7 hE (indep2 hIndepEq_25 (smInj2 _ _)) hZImpl
  have wrap := (smLePow hY (indep2 hIndepEq_32 hZImpl) hm).trans hmqCore
  obtain ⟨cardGt, s4A⟩ := h.ncardCard 4
  obtain ⟨-, s3A⟩ := h.ncardCard 3
  have hWrap : DetBy (mvPPoly2 Y Z) (pairV (pairV E Y) A) := fun ω ω' e => by
    simp only [pairV, Prod.mk.injEq] at e
    simp only [mvPPoly2, e.1.2, hZImpl ω ω' e.2]
  have hByEq_36 : FilterPrimesPrimes s (mvPPoly2 E Z) (lieLeNorm (mvPPoly2 Y Z)) := by
    refine ⟨hSubm_9, (addBd5 hat wrap fun ω h₁ h₂ => not_not.2 ?_).trans (by linarith)⟩
    simp only [sm2, not_not] at h₁ h₂ ⊢
    rw [h₂, mvPPoly2, h₁, Int.cast_add]
  have hIndepEq_41 := hP X (mvPPoly2 Y Z) (mvPPoly2 E Z) (finLI eqv51 hIndep_17 (indep2 iX hWrap)) hByEq_36
  have hIndepEq_35 := hP X Y E (finLI eqv51 hY (indep2 iX (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])))) ⟨hE, hat.trans (by linarith)⟩
  have back : (mvPPoly2 X fun ω => p * lieLeNorm Y ω) = X₁ := funext fun ω => by simp [hAlgebraMapEqEval, mvPPoly2]
  rw [back] at hIndepEq_35
  refine ⟨X, E, eqv51, hE, indep2 iX (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])), hIndepEq_25, ?_, hIndepEq_35⟩
  have u₁ := (indep7 (V := fun ω => p * Z ω) hX hi fun ω ω' e => by simp only [hZImpl ω ω' e]).1
  have lamSm := (indep7 (V := fun ω => p * lieLeNorm (mvPPoly2 Y Z) ω) eqv51 iX fun ω ω' e => by
    simp only [lieLeNorm, hWrap ω ω' e]).1
  have up := opTgt h.powLamLe hq hS.eqv hS.up u₁ lamSm ((mesSmLe fun ω hNeA hw => hNeA (by
    simp only [mvPPoly2, hAlgebraMapEqEval] at hw ⊢
    rw [hw]; push_cast; ring)).trans (wrap.trans (by linarith)))
  have := h.mulLeOne_3 h.lamBound_17.2
  have := distBd18 (yo (mvPPoly2 X₁ fun ω => p * Z ω)) (yo (mvPPoly2 X fun ω => p * lieLeNorm (mvPPoly2 Y Z) ω))
    (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z))
  linarith [dist_triangle ((APF.RMA.box (yo (mvPPoly2 X₁ fun ω => p * Z ω)) (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z))))
    ((APF.RMA.box (yo (mvPPoly2 X fun ω => p * lieLeNorm (mvPPoly2 Y Z) ω)) (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z))))
    ((APF.RMA.box (yo X) (hiN s.srMem s.lam • T.G j (mvPPoly2 E Z))))]
include hj
/-- 由线性关系推出距离的上界。 -/
theorem distLeAdd_7 {m : ℝ} (hmqCore : m / q' ≤ s.J⁻¹ ^ 5) {X₁ : MSS → ZMod q} {V : MSS → ℤ} (hX : LocU X₁) (hi : Indep X₁ V)
    (hV : ∀ ω, (p : ℤ) ^ (j + 1) ∣ V ω ∧ |(V ω : ℝ)| ≤ m) : dist (yo (mvPPoly2 X₁ V)) (yo X₁) ≤ 4 * δ + 1 := by
  have hp : (p : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have div : ∀ ω, (p : ℤ) * (V ω / p) = V ω := fun ω =>
    Int.mul_ediv_cancel' ((dvd_pow_self _ j.succ_ne_zero).trans (hV ω).1)
  have small : ∀ ω, |((V ω / p : ℤ) : ℝ)| ≤ m := fun ω => by
    refine le_trans ?_ (hV ω).2
    exact_mod_cast Int.abs_ediv_le_abs _ _
  have hValRingEqRangeStep : DetBy (fun ω => V ω / p) V := by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])
  obtain ⟨X, E, -, sub14, -, hBddDeg2, d₁, d₀⟩ := zModLeDist_2 h hq hS hP mulEqCard hX hi hValRingEqRangeStep small hmqCore
  have statement_eq_proof_type : T.G j (mvPPoly2 E fun ω => V ω / p) = T.G j E := by
    refine T.zMod_24 j hj.le _ _ (indep7 sub14 (indep2 hBddDeg2 (smInj2 _ _)) hValRingEqRangeStep).1 sub14 fun ω => ?_
    have : (p : ℤ) ^ j ∣ V ω / p := by
      rw [← mul_dvd_mul_iff_left hp, div, ← pow_succ']
      exact (hV ω).1
    simpa [mvPPoly2] using (Int.castRingHom (ZMod (p ^ n))).map_dvd this
  simp only [statement_eq_proof_type, div] at d₁
  have eqvRefl := T.eqvReflMat j hj.le
  have cancel := (dist3 hBddDeg2 ((eqvRefl.isCentered E sub14).smul (hiN s.srMem s.lam)) (submMatrix_33 eqvRefl.eqv sub14 (smInjSm _) _)
    ((hS.eqv.evalEqU (indep7 hX hi (smInjSm V)).1).mono (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))) ((hS.eqv.evalEqU hX).mono (smInj _ _))).1
  rw [← cancel, boxMidEqL _ (yo (mvPPoly2 X₁ V)), boxMidEqL _ (yo X₁)]
  linarith [dist_triangle_right ((APF.RMA.box (yo (mvPPoly2 X₁ V)) (hiN s.srMem s.lam • T.G j E))) ((APF.RMA.box (yo X₁) (hiN s.srMem s.lam • T.G j E)))
    ((APF.RMA.box (yo X) (hiN s.srMem s.lam • T.G j E)))]
/-- 逐点验证距离的上界。 -/
theorem distLeAdd_10 (hmqCore : (p : ℝ) ^ n / q' ≤ s.J⁻¹ ^ 5) {X₁ : MSS → ZMod q} {E' : MSS → ZMod (p ^ n)}
    (hu : LocU (pairV X₁ E')) : dist ((APF.RMA.box (yo (mvPPoly2 X₁ fun ω => -(p * lieLeNorm E' ω))) (hiN s.srMem s.lam • T.G j E')))
      ((APF.RMA.box (yo X₁) (hiN s.srMem s.lam • T.G j E'))) ≤ 4 * δ + 1 := by
  obtain ⟨hX, eAux, hi⟩ := indepIff.1 hu
  have hValRingEqRangeStep : DetBy (fun ω => -lieLeNorm E' ω) E' := by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])
  obtain ⟨X, E, eqv51, sub14, iX, hBddDeg2, d₁, d₀⟩ := zModLeDist_2 h hq hS hP mulEqCard hX hi hValRingEqRangeStep
    (m := (p : ℝ) ^ n) (fun ω => by simpa using qBd E' ω) hmqCore
  simp only [mul_neg] at d₁
  set R := hiN s.srMem s.lam
  have eqvRefl := T.eqvReflMat j hj.le
  have hIndepEq_13 : Indep E E' := indep2 hBddDeg2 (smInj2 _ _)
  obtain ⟨uD, frameFrame⟩ := indep7 sub14 hIndepEq_13 hValRingEqRangeStep
  have real41 : ∀ {L}, LocU L → IsPolar (R • T.G j L) := fun hL => (eqvRefl.isCentered _ hL).smul R
  have sg16 : ∀ {L}, LocU L → StabFix L (R • T.G j L) := fun hL => submMatrix_33 eqvRefl.eqv hL (smInjSm _) R
  have flat : (APF.RMA.box (R • T.G j (mvPPoly2 E fun ω => -lieLeNorm E' ω)) (R • T.G j E')) = (APF.RMA.box (R • T.G j E) (R • T.G j E')) := by
    have := T.hLe_15 j hj.le _ _ (finLI uD eAux frameFrame)
    rw [show (fun ω => mvPPoly2 E (fun ω => -lieLeNorm E' ω) ω + E' ω) = E from funext fun ω => by simp [mvPPoly2, zMod13]] at this
    rw [← boxE, ← boxE, this]
  have move : ∀ {X₂ : MSS → ZMod q}, LocU X₂ → Indep E (pairV X₂ E') →
      (APF.RMA.box (((APF.RMA.box (yo X₂) (R • T.G j (mvPPoly2 E fun ω => -lieLeNorm E' ω))))) (R • T.G j E')) = (APF.RMA.box (R • T.G j E) (((APF.RMA.box (yo X₂) (R • T.G j E'))))) ∧
      (APF.RMA.box (((APF.RMA.box (yo X₂) (R • T.G j E)))) (R • T.G j E')) = (APF.RMA.box (R • T.G j E) (((APF.RMA.box (yo X₂) (R • T.G j E'))))) := fun {X₂} lamSm i₂ => by
    have xEqZero := (hS.eqv.evalEqU lamSm).mono (smInj X₂ E')
    have fb := (sg16 eAux).mono (smInj2 X₂ E')
    have i₃ := (indep7 sub14 i₂ (zA2 hValRingEqRangeStep (smInj2 _ _))).2
    constructor
    · rw [boxMidEqL (yo X₂), ← (dist3 i₃ (real41 uD) (sg16 uD) xEqZero fb).2, indepGtEq i₃ (real41 uD) (sg16 uD) xEqZero fb, flat,
        indepGtEq i₂ (real41 sub14) (sg16 sub14) xEqZero fb]
    · rw [boxMidEqL (yo X₂), ← (dist3 i₂ (real41 sub14) (sg16 sub14) xEqZero fb).2]
  have u₁ := (indep7 (V := fun ω => -(p * lieLeNorm E' ω)) hX hi (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))).1
  have i₁ : Indep E (pairV (mvPPoly2 X₁ fun ω => -(p * lieLeNorm E' ω)) E') := indep2 hBddDeg2 (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))
  have hIndepEqElim : Indep E (pairV X E') := (iX.elimA hIndepEq_13).2
  have e₁ := (distBd18 _ _ (R • T.G j E')).trans d₁
  have e₀ := (distBd18 _ _ (R • T.G j E')).trans d₀
  rw [(move u₁ i₁).1, (move eqv51 hIndepEqElim).1] at e₁
  rw [(move hX hBddDeg2).2, (move eqv51 hIndepEqElim).2] at e₀
  have fb := (sg16 eAux).mono (smInj2 X₁ E')
  rw [← (dist3 hBddDeg2 (real41 sub14) (sg16 sub14) (smMatGt ((hS.eqv.evalEqU u₁).mono (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))) fb)
    (smMatGt ((hS.eqv.evalEqU hX).mono (smInj _ _)) fb)).1]
  exact (dist_triangle_right _ _ _).trans ((add_le_add e₁ e₀).trans_eq (by ring))
end APF.ResGeo.ENNIsDns
end
end

/- P.M13212 -/
/- 控制逐层提升所引入的距离误差。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.ENNIsDns
open RMA
/-- 改写后证明polyIff恒等式。 -/
theorem conjHEEq_2 {K : Type} [Field K] {W : GsGeo K} {Γ : Type} [Fintype Γ] {x : (MSS → Γ) → W.M.F} (hx : Eqv x)
    {E E' : MSS → Γ} (hE : LocU E) (hEImpl : LocU E') : polyIff (x E) = polyIff (x E') := by
  obtain ⟨g, rfl⟩ := conj' hE.1 hEImpl.1 (bothA hE hEImpl)
  rw [← hx g E hE, (polyIffE g _).1]
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGG p} [W.IsDense] {s : Sc} {n C₀ : ℕ} (h : PowSqLe s n C₀ p)
  {T : TowerConstsAux W n s.lam s.srMem} {j : ℕ} (hj : j < n)
include h
omit [W.IsDense] in
/-- 由线性关系推出radius的上界。 -/
theorem lamEqLeLam {E : MSS → ZMod (p ^ n)} (hE : LocU E) : radius (s.lamE • entF W E) ≤ s.lam * s.t := by
  rw [val3, h.lamEqEqLam]
  refine mul_le_mul_of_nonneg_left (abs_le_of_sq_le_sq' ?_ (by linarith [h.hLe_6])).2 h.lamStrictBd.le
  rw [radiusentropy hE.1, hE.H, ZMod.card]
  exact h.hLogLePow
include hj
omit [W.IsDense] in
/-- 由多项式不等式推出radius的上界。 -/
theorem lamBound_19 {E : MSS → ZMod (p ^ n)} (hE : LocU E) : radius (hiN s.srMem s.lam • T.G j E) ≤ 2 * s.lam * s.t := by
  rw [val3]
  refine mul_le_mul h.lamBound_17.2 (abs_le_of_sq_le_sq' ?_ (by linarith [h.hLe_6])).2 (valNN _)
    (by linarith [h.lamStrictBd])
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj.le
  rw [(T.hPowEqMul j hj.le E hE).1]
  nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) j) h.expBd2, h.addBd6, h.hLe_6]
omit [W.IsDense] in
/-- 由多项式不等式推出radius的上界。 -/
theorem lamBd20 {E : MSS → ZMod (p ^ n)} (hE : LocU E) : radius (T.q j E) ≤ 2 * s.lam * s.t := by
  refine (T.hLamBd j hj E hE).trans (mul_le_mul_of_nonneg_left ?_ (by linarith [h.lamStrictBd]))
  exact Real.sqrt_le_iff.2 ⟨by linarith [h.hLe_6], by nlinarith [h.addBd6, h.hLe_6]⟩
/-- 由线性关系推出所需的yh存在。 -/
theorem eval8 {q q' : ℕ} [NeZero q] [NeZero q'] (hq : Real.log (Fintype.card (ZMod q)) ≤ s.J)
    (realAux_31 : (p : ℝ) ^ n / q ≤ s.J⁻¹ ^ 5) (hq' : 2 * (p : ℝ) ^ (n + 1) ≤ q') {δ ε : ℝ} {ρ : ℝ≥0} (hρ : 1 ≤ ρ)
    (hδ : 1 ≤ δ) (e₁ : 10 * (ρ * δ) ≤ ε) (e₂ : √(2 * (3 * ρ * s.lam * s.t) * (5 * (ρ * δ))) ≤ ε)
    (e₃ : √(s.lam ^ 2 / ρ) ≤ ε) {yo : (MSS → ZMod q) → W.M.F} {X : MSS → ZMod q} {X' : MSS → ZMod q'}
    (hS : LeShift T j δ yo) (hP : SubmZModIndepLamData T j δ (2 * q') yo) (hu : LocU (pairV X X')) {E₀ : MSS → ZMod (p ^ n)}
    (eqvAux_53 : LocU E₀) (hSubmDistinct_4 : eventProb (fun ω => E₀ ω ≠ sm2 _ (lieLeNorm X') ω) ≤ 2 * s.J⁻¹ ^ 5)
    (hvAux : radius (polyIff (stabProj X' ((APF.RMA.box (ρ • yo X) (s.lamE • entF W (mvPPoly2 X (lieLeNorm X'))))))) ≤ δ) :
    ∃ yh, SubmSubmCondCond T j (5 * ε) yh ∧
      ∀ E, FilterPrimesPrimes s E (lieLeNorm X') → dist (stabProj X' ((APF.RMA.box (ρ • yo X) (s.lamE • entF W (mvPPoly2 X (lieLeNorm X')))))) (yh E) ≤ 5 * ε := by
  obtain ⟨eqv51, -, iX⟩ := indepIff.1 hu
  obtain ⟨cardGt, s4A⟩ := h.ncardCard 4
  obtain ⟨hNcardCard, s3A⟩ := h.ncardCard 3
  have hLamBd4 : (1 : ℝ) ≤ ρ := hρ
  have hMulEqLeMulOfOneLeLeft : δ ≤ ρ * δ := le_mul_of_one_le_left (by linarith) hLamBd4
  have algMap148 : (ρ : ℝ) ≤ ρ * δ := le_mul_of_one_le_right ρ.coe_nonneg hδ
  have hq0Aux : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hP0 : (0 : ℝ) ≤ (p : ℝ) ^ n := by positivity
  have hlt : 0 ≤ s.lam * s.t := mul_nonneg h.lamStrictBd.le (by linarith [h.hLe_6])
  have hlt' : s.lam * s.t ≤ ρ * (s.lam * s.t) := le_mul_of_one_le_left hlt hLamBd4
  have eqv : Eqv (submZMod_17 s.lamE ρ yo : (MSS → ZMod (p ^ n)) → W.M.F) := eqvSubmZMod s.lamE ρ hS.eqv
  have up := submZModSubm_3 hj hS.eqv hP (by linarith) s.lamE ρ
  obtain ⟨E₁, hSubm_9, hIndepEq_15, hSubm_16⟩ := exSmZMod (V := sm2 (p ^ n) (lieLeNorm X')) iX.symm (by (intro ω ω' h; simp only [pairV, mvPPoly2, lieLeNorm, sm2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h])) eqvAux_53
  replace hSubm_16 := hSubm_16.trans hSubmDistinct_4
  have d₁ := distLeAdd_13 hj h hS (ρ := ρ) hq hP (by linarith [h.powBoundAux_87]) (by linarith) eqv51 hSubm_9 hIndepEq_15.symm
    (hSubm_16.trans (by linarith))
  have hν : ∀ E : MSS → ZMod (p ^ n), LocU E → radius (polyIff (submZMod_17 s.lamE ρ yo E)) ≤ 5 * (ρ * δ) := fun E hE => by
    rw [conjHEEq_2 eqv hE hSubm_9]
    refine (distBd16 _ _).trans ((add_le_add hvAux ((dist_comm _ _).trans_le d₁)).trans ?_)
    linarith
  have low := low hj h hS realAux_31 hρ (D := 3 * ρ * s.lam * s.t) (fun E E' hE hEImpl => by
    refine (spanLeCard _ _).trans ?_
    rw [val3]
    linarith [lamEqLeLam (W := W) h hEImpl, mul_le_mul_of_nonneg_left (lamBd20 (T := T) h hj hE) ρ.coe_nonneg]) hν
  have high := high hj (T := T) eqv (c := ρ * hiN s.srMem s.lam)
    (h.lamBound_17.1.trans (by push_cast; exact le_mul_of_one_le_left (NNReal.coe_nonneg _) hLamBd4)) up
    (fun E E' hE => by simpa only [mul_smul] using distLeMul_27 hj hS.eqv hP (by linarith) s.lamE ρ hE)
    (D := 3 * ρ * s.lam * s.t) (fun E E' hE hEImpl => by
      refine (spanLeCard _ _).trans ?_
      rw [mul_smul, val3 ρ]
      linarith [show radius (s.lam.toNNReal • entF W E) ≤ _ from lamEqLeLam h hE,
        mul_le_mul_of_nonneg_left (lamBound_19 (T := T) h hj hEImpl) ρ.coe_nonneg]) hν
  refine ⟨submZMod_17 s.lamE ρ yo, ⟨eqv, fun E E' hE => (up E E' hE).trans (by linarith),
    fun E E' hE => (low E E' hE).trans (by linarith), fun E E' hE => (high E E' hE).trans (by linarith)⟩,
    fun E hE => ?_⟩
  have d₂ := opTgt h.powLamLe h.logBd27 eqv up hSubm_9 hE.1
    ((addBd5 hSubm_16 hE.2 fun ω h₁ h₂ => not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)).trans (by linarith))
  have := h.mulLeOne_3 (ϱ := s.lamE) (by rw [h.lamEqEqLam]; linarith [h.lamStrictBd])
  exact (dist_triangle _ _ _).trans ((add_le_add d₁ d₂).trans (by linarith))
end APF.ResGeo.ENNIsDns
end
end

/- P.M88908 -/
/- 控制逐层提升所引入的距离误差。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo
open RMA ENNIsDns
/-- 由整数约束推出ex恒等式。 -/
private theorem addEq_187 {n j : ℕ} (hj : j < n) : ex n j = ex n (j + 1) + 1 + 1 := by unfold ex; omega
/-- 由整数约束推出ex恒等式。 -/
private theorem valPos29 (n j : ℕ) : ex n j = (ex n j - 1) + 1 := by unfold ex; omega
/-- 由整数约束推出和式的上界。 -/
private theorem sumLeCard (n j : ℕ) : ex n j + 1 ≤ 2 * n + 51 := by unfold ex; omega
/-- 由Nat.le_self_pow推出s.algMap的上界。 -/
private theorem addBound_181 (s : Sc) (n C₀ k : ℕ) : s.algMap n C₀ ≤ s.logLeRk2 n C₀ (k + 1) :=
  (Nat.le_self_pow k.succ_ne_zero _).trans (Nat.le_add_right _ _)
/-- 清分母后证明幂恒等式。 -/
private theorem lamEq_22 {s : Sc} {n C₀ p : ℕ} (h : PowSqLe s n C₀ p) (a : ℕ) :
    √(s.lam ^ 2 / s.stabRenaming (2 * a)) = s.inverseLogPower a * s.lam := by
  have ht : 0 < s.t := by linarith [h.hLe_6]
  have := h.lamStrictBd
  rw [(h.matrixZModEqPow _).2, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by unfold Sc.inverseLogPower; positivity), Sc.inverseLogPower, inv_pow]
  field_simp
  ring
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
/-- 由线性关系推出SubmZModIndepLamData。 -/
theorem arithSubIff_13 : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense] (T : TowerConstsAux W n s.lam s.srMem)
    (j : ℕ), j < n → ∀ (δ : ℝ) (yo : (MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) → W.M.F), LeShift T j δ yo →
    PderivGt T s j δ (s.logLeRk2 n C₀ (ex n j)) yo → SubmZModIndepLamData T j (10 * δ + 1) (2 * s.logLeRk2 n C₀ (ex n (j + 1) + 1)) yo := by
  filter_upwards [subIff12 n h₀, arSubIff n (by omega : 1 ≤ C₀)] with s num mulEqCard p W _ T j hj δ yo hS hP
  have h := num p
  have hq := h.logBound_75 (sumLeCard n j)
  have subMemQ := fun (Y : MSS → ZMod (s.logLeRk2 n C₀ (ex n j))) hY =>
    (mulEqCard _ Y (by rw [valPos29 n j]; exact addBound_181 s n C₀ _) hY).2 p
  have hδ : 0 ≤ δ := by
    obtain ⟨E, sub14, -⟩ := isRatLeSqrt (ZMod (s.logLeRk2 n C₀ (ex n j + 1))) (Z := fun _ => ()) ⟨∅, fun _ _ _ => rfl⟩
    obtain ⟨E', eAux, hElim_2⟩ := isRatLeSqrt (ZMod (s.logLeRk2 n C₀ (ex n j + 1))) sub14.1
    exact dist_nonneg.trans (hS.up E' E (finLI eAux sub14 hElim_2))
  refine ⟨fun X V hX hi hV => (distLeAdd_7 h hj hq hS hP subMemQ ?_ hX hi hV).trans (by linarith),
    fun X E hu => (distLeAdd_10 h hj hq hS hP subMemQ ?_ hu).trans (by linarith)⟩
  · exact h.addBd22 (by exact_mod_cast NeZero.pos _) (by rw [addEq_187 hj]; exact h.ratio _)
  · rw [valPos29 n j]
    exact_mod_cast h.powBoundAux_144 _
/-- 由线性关系推出所需的r存在。 -/
theorem existsSubIffIsDense (a' : ℕ) : ∃ r a : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem) (j : ℕ), j < n → ∀ (yo : (MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) → W.M.F)
    (X : MSS → ZMod (s.logLeRk2 n C₀ (ex n j + 1))) (X' : MSS → ZMod (s.logLeRk2 n C₀ (ex n (j + 1) + 1))),
    LeShift T j (s.inverseLogPower a * s.lam) yo → SubmZModIndepLamData T j (s.inverseLogPower a * s.lam) (2 * s.logLeRk2 n C₀ (ex n (j + 1) + 1)) yo →
    LocU (pairV X X') →
    let v := stabProj X' ((APF.RMA.box (s.stabRenaming r • yo X) (s.lamE • entF W (mvPPoly2 X (lieLeNorm X')))))
    radius (polyIff v) ≤ s.inverseLogPower a * s.lam →
    ∃ yh, SubmSubmCondCond T j (s.inverseLogPower a' * s.lam) yh ∧ ∀ E, FilterPrimesPrimes s E (lieLeNorm X') → dist v (yh E) ≤ s.inverseLogPower a' * s.lam := by
  refine ⟨2 * (a' + 1), 2 * (a' + 1) + (2 * (2 * (a' + 1)) + 1) + 1, ?_⟩
  set r := 2 * (a' + 1) with hr
  filter_upwards [subIff12 n h₀, arSubIff n (by omega : 1 ≤ C₀), oneLeLam_2 (r + (2 * r + 1) + 1), antitoneBd,
    powBdA19 10 r (a' + 1), powBdA19 30 (2 * r + 1) r, powBdA19 5 0 a']
    with s num mulEqCard one ⟨pos, anti, _⟩ lin distBd4 last p W _ T j hj yo X X' hS hP hu v hvAux
  have h := num p
  have hl := h.lamStrictBd
  have ht : 0 < s.t := by linarith [h.hLe_6]
  obtain ⟨E₀, eqvAux_53, hSubmDistinct_4⟩ := (mulEqCard _ X' (addBound_181 s n C₀ _) (indepIff.1 hu).2.1).2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.matrixZModEqPow r
  have e₁ : 10 * (s.stabRenaming r * (s.inverseLogPower (r + (2 * r + 1) + 1) * s.lam)) ≤ s.inverseLogPower (a' + 1) * s.lam := by
    have := anti (show a' + 1 + r + 1 ≤ r + (2 * r + 1) + 1 by omega)
    calc _ = 10 * s.t ^ r * s.inverseLogPower (r + (2 * r + 1) + 1) * s.lam := by rw [ρ₂]; ring
      _ ≤ 10 * s.t ^ r * s.inverseLogPower (a' + 1 + r + 1) * s.lam := by gcongr
      _ ≤ _ := by gcongr
  have e₂ : √(2 * (3 * s.stabRenaming r * s.lam * s.t) * (5 * (s.stabRenaming r * (s.inverseLogPower (r + (2 * r + 1) + 1) * s.lam)))) ≤
      s.inverseLogPower (a' + 1) * s.lam := by
    refine Real.sqrt_le_iff.2 ⟨(mul_pos (pos _) hl).le, ?_⟩
    calc _ = 30 * s.t ^ (2 * r + 1) * s.inverseLogPower (r + (2 * r + 1) + 1) * s.lam ^ 2 := by rw [ρ₂]; ring
      _ ≤ s.inverseLogPower r * s.lam ^ 2 := by gcongr
      _ = _ := by rw [hr, Sc.inverseLogPower, Sc.inverseLogPower]; ring
  obtain ⟨yh, hM, hd⟩ := eval8 h hj (h.logBound_75 (sumLeCard n j)) (h.powBoundAux_144 _) (h.powLeAdd_5 _) ρ₁ one e₁ e₂
    (lamEq_22 h (a' + 1)).le hS hP hu eqvAux_53 hSubmDistinct_4 hvAux
  have fin : 5 * (s.inverseLogPower (a' + 1) * s.lam) ≤ s.inverseLogPower a' * s.lam := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by simpa using last) hl.le
  exact ⟨yh, hM.mono fin, fun E hE => (hd E hE).trans fin⟩
/-- 由线性关系推出所需的r存在。 -/
theorem distLeLam_4 (a' : ℕ) : ∃ r : ℕ, ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (T : TowerConstsAux W n s.lam s.srMem) (j : ℕ), j < n → ∀ (X' : MSS → ZMod (s.logLeRk2 n C₀ (ex n (j + 1) + 1))) (V : MSS → ℤ),
    LocU X' → Indep X' V → MatPosBits s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.logLeRk2 n C₀ (ex n (j + 1))) →
    ∃ E₀, FilterPrimesPrimes s E₀ (lieLeNorm X') ∧ ∀ E, FilterPrimesPrimes s E V →
      dist (stabProj V ((APF.RMA.box (s.stabRenaming r • T.q j E₀) (s.lamE • entF W (mvPPoly2 X' V))))) (s.lamE • T.G (j + 1) E) ≤ s.inverseLogPower a' * s.lam := by
  refine ⟨2 * (a' + 1), ?_⟩
  filter_upwards [subIff12 n h₀, arSubIff n (by omega : 1 ≤ C₀), oneLeLam_2 (a' + 1), powBdA19 4 0 a',
    evalE9 1 (2 * (a' + 1))] with s num mulEqCard one last hρ p W _ T j hj X' V hX hi hV hm
  have h := num p
  obtain ⟨X₀, eAux_3, hSubmDistinct_5⟩ := (mulEqCard _ X' (addBound_181 s n C₀ _) hX).2 p
  obtain ⟨L₀, eA2, hSmNe3⟩ := hV.2 p
  obtain ⟨ρ₁, ρ₂⟩ := h.matrixZModEqPow (2 * (a' + 1))
  have hP0 : (0 : ℝ) ≤ ((p.1 : ℕ) : ℝ) ^ n := by positivity
  have hle : (p.1 : ℕ) ^ n ≤ s.logLeRk2 n C₀ (ex n (j + 1) + 1) := by
    exact_mod_cast (by linarith [h.powLeAdd_5 (ex n (j + 1)), h.powBoundAux_87] :
      ((p.1 : ℕ) : ℝ) ^ n ≤ s.logLeRk2 n C₀ (ex n (j + 1) + 1))
  have hmqCore : (s.logLeRk2 n C₀ (ex n (j + 1)) : ℝ) / s.logLeRk2 n C₀ (ex n (j + 1) + 1) ≤ s.J⁻¹ ^ 5 := by
    refine h.addBd22 (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.ratio _))
    have : 0 < s.J := by linarith [h.powBd9]
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) (s.logLeRk2 n C₀ (ex n (j + 1)))]
  obtain ⟨E₀, dist12, hd⟩ := maxIdealId2 h (T := T) hj (h.hLogBd14 _ (sumLeCard n (j + 1))) (h.powBoundAux_144 _) hle ρ₁
    (by rw [ρ₂]; linarith) hX hi hm hmqCore eAux_3 hSubmDistinct_5 eA2 hSmNe3
  refine ⟨E₀, dist12, fun E hE => (hd E hE).trans ?_⟩
  have := mul_le_mul_of_nonneg_right last h.lamStrictBd.le
  simp only [pow_zero, mul_one, add_zero] at this
  rw [lamEq_22 h]
  linarith
/-- 由线性关系推出所需的E₁存在。 -/
theorem smBd5 (c : ℕ) : ∀ᶠ s : Sc in subIff2, ∀ (p : sm12 C₀ s.J) (W : ResGG p.1) [W.IsDense]
    (x x' : (MSS → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : MSS → ℤ) (Q : ℤ) (E' : MSS → ZMod ((p.1 : ℕ) ^ n)),
    CtrEqv x → CtrEqv x' → Le x (entF W) → Le x' (entF W) → Loc X → Loc Y → MatPosBits s n C₀ (fun ω => X ω + Q * Y ω) →
    LocU E' → Indep E' (fun ω => X ω + Q * Y ω) → eventProb (fun ω => E' ω ≠ sm2 _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, LocU (pairV E₁ E₂) ∧ eventProb (fun ω => E₁ ω ≠ sm2 _ X ω ∨ E₂ ω ≠ sm2 _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, FilterPrimesPrimes s E (fun ω => X ω + Q * Y ω) →
        dist (stabProj (fun ω => X ω + Q * Y ω) ((APF.RMA.box (x (isHomMap E₁ E₂ Q)) (x' E₂)))) (x E) ≤ s.tiA c := by
  filter_upwards [subIff12 n h₀, lamBd11 (c + 1), lamBd4 8 0 c, cLeLam 1]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ mulEqCard eAux hi hSmNe2
  obtain ⟨L₀, eA2, hSmNe3⟩ := mulEqCard.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := symNe (num p) hx hx' le eA2 hSmNe3 eAux hi hSmNe2
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (valNonneg23 s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end APF.ResGeo
end
end

/- P.M00348 -/
/- 在轨道作用下分拆数据，控制距离和维数。 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.ResGeo.InjNat
open RMA
section SaturatedFil
variable {K : Type} [Field K] {M : FMS.{0} K}
/-- 化简后证明距离的上界。 -/
theorem distBound_169 (hM : M.mass = 1) (R : ℕ) (z : M.F) : dist z (BinFm.roundedTruncation R z) ≤ dist z (z.truncate R) + 1 := by
  have hm : totalRank (M.Sub Unit) = 1 := hM
  refine (dist_triangle _ (z.truncate R) _).trans (add_le_add le_rfl ?_)
  simpa [hm, BinFm.roundedTruncation] using L2F.distLeMul (θ := 0) one_pos (z.truncate R)
/-- 由BinFm.toZeroMat构造dAux5。 -/
def dAux5 {k : ℕ} (c : Fin k → K) (h : Function.Injective c) (R : ℕ) (z : Fin k → M.F) : BinFm.Data M k where
  g v := BinFm.toZeroMat (c v : OnePoint K)
  det v := onePtNeZero (c v)
  pairwise_point_ne := pairwiseNeOnePt h
  z v := BinFm.roundedTruncation R (z v)
  R _ := R
  int v := BinFm.rangeStep R (z v)
variable [Infinite K] {hM : M.mass = 1}
/-- 由多项式不等式推出rHEqSupp的上界。 -/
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
/-- 逐点验证所需的h存在。 -/
theorem toRealDistinct_2 (L : LatticeEvaluation M hM) {k : ℕ} (D : BinFm.Data M k) : ∃ h : L2F L.S,
    (∀ s, L.evalEq_14 s h = D.saturatedFil.fiber (s, 1)) ∧ StepH h D.sumR ∧ L.stepSub_2 h ≠ ∞ ∧ (L.stepSub_2 h).toReal ≤ (D.sumR : ℝ) ^ 2 / 4 := by
  obtain ⟨h, ev, dg, -⟩ := L.hn D
  have fib : ∀ s, L.evalEq_14 s h = D.saturatedFil.fiber (s, 1) := fun s => L2F.ext (funext (ev s))
  refine ⟨h, fib, (L.stepCondIff 0).1 ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top dg, ?_⟩
  · rw [fib]
    exact leBotIffLtCeil (D.oneInfty (by simp))
  · exact ENNReal.toReal_le_of_le_ofReal (by positivity) (dg.trans (ENNReal.ofReal_le_ofReal (powBoundAux_101 hM D)))
end SaturatedFil
/-- 由线性关系推出所需的χ存在。 -/
theorem existsRootLam {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {hM : M.mass = 1} (L : LatticeEvaluation M hM) (p : ℕ)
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
