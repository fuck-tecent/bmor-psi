import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer6
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer7
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer8
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer9
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer10
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.FieldTransfer11
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.LocalDegrees2
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.ResidueModules7
import Conjectures.Goldbach.AlreadFieldsFixed.NumberFieldBounds.LocalDegrees3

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

/-! 从素数处子模的相对秩定义局部次数，比较直和与矩阵像的贡献。 把二元型的高度界用于 XY(X−Y)，再分别估计次数对数项的指数和误差项的系数。 利用二元齐次型的消失阶，比较分式的高度与赋值满足限制的素理想之和。 -/

/- P.M84219 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.SlopeReduction
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.modularCard Arithmetic.BinaryForms FpDual

private def inlAux_13 (q r : ℕ) (h o A J c : ℝ) (x : ArithAllDegreesFormCarrier r) : ℝ :=
  if x = .inl 0 ∨ x = .inl 1 then (h + o) / J
  else if x = .inl 2 then (q * h - A + o) / (r * J)
  else if x = .inl 3 then (A + o) / J else c

private theorem inlEq_45 (q r : ℕ) (h o A J c : ℝ) :
    inlAux_13 q r h o A J c ∘ elimInl r = betaAux q r h o A J (fun _ => c) := by
  funext x
  rcases x with i | j
  · fin_cases i <;> simp (config := {decide := true}) [inlAux_13, betaAux, elimInl]
  · simp [inlAux_13, betaAux, elimInl]

/-- 分情况证明商的比较关系。 -/
private theorem inlBound_5 {r q K : ℕ} (hr : 1 ≤ r) {h o A J : ℝ} {ℓ : ArithAllDegreesFormCarrier r → ℝ}
    (ho : 0 ≤ o)
    (hOLeH : o ≤ h) (hA : 0 ≤ A) (hALeAdd : A ≤ q * h + o) (hJ0Aux : 0 < J) (hJA : 8 * ((K + q + 1) * h) ≤ J)
    (ha : ℓ (.inl 0) ≤ h + o) (hb : ℓ (.inl 1) ≤ h + o) (hβ : r * ℓ (.inl 2) ≤ q * h - A + o)
    (hc : ℓ (.inl 3) ≤ A + o) (hallAux : ∀ x, ℓ x ≤ (K + q + 1) * (h + o)) (x : ArithAllDegreesFormCarrier r) :
    ℓ x ≤ inlAux_13 q r h o A J ((K + q + 1) * (h + o) / J) x * J ∧
      inlAux_13 q r h o A J ((K + q + 1) * (h + o) / J) x ≤ 1 / 4 ∧
      0 ≤ inlAux_13 q r h o A J ((K + q + 1) * (h + o) / J) x := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hh : 0 ≤ h := ho.trans hOLeH
  have coeffAux_59 : 0 ≤ q * h := mul_nonneg hq hh
  have hLe_64 : 0 ≤ K * h := mul_nonneg hK hh
  have hJ' : 8 * (K * h) + 8 * (q * h) + 8 * h ≤ J := by linarith
  unfold inlAux_13
  split_ifs with h1 h2 h3
  · refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ hJ0Aux.ne']
      rcases h1 with rfl | rfl <;> assumption
    · rw [div_le_iff₀ hJ0Aux]
      linarith
  · subst h2
    refine ⟨?_, ?_, div_nonneg (by linarith) (by positivity)⟩
    · have e : (q * h - A + o) / (r * J) * J = (q * h - A + o) / r := by field_simp
      rw [e, le_div_iff₀ (by linarith)]
      linarith
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hr') hJ0Aux.le]
  · subst h3
    refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ hJ0Aux.ne']
      exact hc
    · rw [div_le_iff₀ hJ0Aux]
      linarith
  · refine ⟨by rw [div_mul_cancel₀ _ hJ0Aux.ne']; exact hallAux x, ?_, by positivity⟩
    rw [div_le_iff₀ hJ0Aux]
    have : (K + q + 1) * (h + o) ≤ (K + q + 1) * (2 * h) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

/-- 用反证法证明关于商的断言。 -/
theorem unfoldLeRfl {e₀ : ℕ} (he : 1 ≤ e₀) (hcomapEq : NumFieldMvPolyCond_14) (B : ℕ → ℕ) (s : ℕ)
    (memSupportIffCoeffSum kf : ℕ → ℕ) (q n : ℕ) (hq : 3 ≤ q)
    (hcert : IhCasesCond q s memSupportIffCoeffSum kf) (hB : NumFieldCardCond_4 (fun F _ _ ι κ _ _ => ArithAllDegreesFormCond_6 F ι κ) e₀
        (memSupportIffCoeffSum (cardMaxCandidateOrder s q n) + 1)
      (max (maxCandidateOrder q n ^ 2 + 11) (memSupportIffCoeffSum (cardMaxCandidateOrder s q n) + 1)) B) :
    NumFieldMvPolyCond_15 q (1 / (n + 1)) e₀ (maxCandidateOrder_2 B s memSupportIffCoeffSum kf q n) := by
  intro F _ _ G H hG hsq hH hHG a b hb hy intermediateFieldAdjoin_53
  -- 假设相反的条件 hcon，以下推出矛盾。
  by_contra hcon
  unfold maxCandidateOrder_2 arithmeticAllDegreesForm_5 at intermediateFieldAdjoin_53
  obtain ⟨hgk, -, hMulEqMulLeMul, hk2Aux, hmkImpl, hdegAux, hr2Aux, hLBound, hKLeJ⟩ :=
    maxCandidateOrderUnfold s (memSupportIffCoeffSum (cardMaxCandidateOrder s q n)) (kf (cardMaxCandidateOrder s q n)) 1 q n le_rfl hq
  set l := cardMaxCandidateOrder s q n
  set m := memSupportIffCoeffSum l
  set κ := kf l
  set r := maxCandidateOrder q n
  set k := arithmeticAbelianHeights_8 s m κ 1 q n
  set Q := B k
  set Φ := 100 * (q + r) ^ 5 * (3 * submodMaxBeta q s l m + 9 + Q) + Q with hΦ
  set hgt := AbcStatement.ht ((a : F) / b)
  set N := heightOneSpectrumIntVal_2 q G a b
  set o := logFinrank_7 q r F H
  obtain ⟨hR0Aux, hmono, -, hpowA, -⟩ := logBound_18 e₀ F
  have hd1Aux : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  have hL : 1 ≤ 1 + Real.log (Module.finrank ℚ F) := by linarith [Real.log_nonneg hd1Aux]
  have indepAux_39 : 1 ≤ (1 + Real.log (Module.finrank ℚ F) + logRootDiscr F) := by linarith
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hqr : (1 : ℝ) ≤ ((q : ℝ) + r) ^ 5 := one_le_pow₀ (by linarith)
  have hoe : o = 100 * ((q : ℝ) + r) ^ 5 *
      (H + (1 + Real.log (Module.finrank ℚ F) + logRootDiscr F)) := rfl
  have hPrimrecSuccEq : 100 ≤ o := by
    have hX : 1 ≤ H + (1 + Real.log (Module.finrank ℚ F) + logRootDiscr F) := by linarith
    have := mul_le_mul hqr hX zero_le_one (by linarith)
    rw [hoe]
    linarith
  have hFieldTermLeMul := hpowA Φ 1 he
  have hHahnSeriesEq_5 : (Φ : ℝ) = 100 * ((q : ℝ) + r) ^ 5 * (3 * submodMaxBeta q s l m + 9 + Q) + Q := by
    rw [hΦ]
    push_cast
    ring
  have hAevalGtElim : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have haE : (0 : ℝ) ≤ submodMaxBeta q s l m := Nat.cast_nonneg _
  have hPrimrecSuccEqZero_3 : (3 * (submodMaxBeta q s l m : ℝ) + 9 + Q) * o ≤ hgt := by
    have e : (Φ : ℝ) * H + Φ * ((1 + Real.log (Module.finrank ℚ F)) ^ 1 + logRootDiscr F) =
        (3 * (submodMaxBeta q s l m : ℝ) + 9 + Q) * o + Q *
            (H + (1 + Real.log (Module.finrank ℚ F) + logRootDiscr F)) := by
      rw [hHahnSeriesEq_5, hoe]
      ring
    have : (0 : ℝ) ≤ Q * (H + (1 + Real.log (Module.finrank ℚ F) + logRootDiscr F)) :=
      mul_nonneg hAevalGtElim (by linarith)
    linarith
  have hByEq_109 : exLogCard e₀ Q F ≤ hgt := by
    have h1 := hmono Q Φ (Nat.le_add_left _ _)
    have h2 : (0 : ℝ) ≤ Φ * H := mul_nonneg (Nat.cast_nonneg _) hH
    linarith
  have hONonneg_2 : 0 ≤ o := by linarith
  have hOLeH : o ≤ hgt := (le_mul_of_one_le_left hONonneg_2 (by linarith)).trans hPrimrecSuccEqZero_3
  have hExpEqExpLeExp_4 : (3 * (submodMaxBeta q s l m : ℝ) + 8) * o ≤ hgt :=
      (mul_le_mul_of_nonneg_right (by linarith) hONonneg_2).trans hPrimrecSuccEqZero_3
  have hIsOpenEqErase : (Q : ℝ) * o ≤ hgt := (mul_le_mul_of_nonneg_right (by linarith) hONonneg_2).trans hPrimrecSuccEqZero_3
  have listHeightLog : 0 < hgt := by linarith
  obtain ⟨j, A, z, s₀, n₀, M, fd⟩ := hcomapEq F q r (submodMaxBeta_2 q m) G H a b hr2Aux hG hH hHG hb hy hOLeH
  set G' := mvPolyAux_46 j G
  replace fd : NumFieldMvPolyRelInlData q r (submodMaxBeta_2 q m) G' hgt N A o z s₀ n₀ M := fd
  have hCoeffEqBy : G'.IsHomogeneous q := (arithmeticAux_47 (𝓞 F) (j : 𝓞 F) G).1 q hG
  obtain ⟨wittVectorSubfield_16, u₀, w₀, weierstrassCurve_32, hrootsAux_8, hLead⟩ :=
      hcoefMvPoly F q j G o (by omega) hG hsq fd.lead hONonneg_2 fd.castNonnegDivNonneg.2.2.2
  set J := arithmeticAux_25 1 q m hgt with hJA
  have hMvPolyEqCoeff : J = 10 * (2 * (submodMaxBeta_2 q m : ℝ) + 9 * q) * hgt := by
    rw [hJA, arithmeticAux_25]
    push_cast
    ring
  have hK0 : (0 : ℝ) ≤ submodMaxBeta_2 q m := Nat.cast_nonneg _
  have hLe_64 : 0 ≤ (submodMaxBeta_2 q m : ℝ) * hgt := mul_nonneg hK0 listHeightLog.le
  have coeffAux_59 : 3 * hgt ≤ q * hgt := mul_le_mul_of_nonneg_right hq' listHeightLog.le
  have hJ0Aux : 0 < J := by rw [hMvPolyEqCoeff]; positivity
  have hPowEqLeSelfPow_3 : 8 * (((submodMaxBeta_2 q m : ℝ) + q + 1) * hgt) ≤ J := by rw [hMvPolyEqCoeff]; linarith
  have hMulEq_79 : 90 * q * hgt ≤ J := by rw [hMvPolyEqCoeff]; linarith
  have hJ2 : 2 * hgt ≤ J := by linarith
  set c := ((submodMaxBeta_2 q m : ℝ) + q + 1) * (hgt + o) / J
  set τ := inlAux_13 q r hgt o A J c
  have hwt := inlBound_5 (K := submodMaxBeta_2 q m) (ℓ := fun x => varLocalHeight (z x))
      (by omega : 1 ≤ r) hONonneg_2 hOLeH
    fd.range.1 fd.range.2 hJ0Aux hPowEqLeSelfPow_3 fd.point.1 fd.point.2.1 fd.unit.1 fd.unit.2 fd.all
  have hLe_54 : τ ∘ elimInl r = betaAux q r hgt o A J (fun _ => c) :=
      inlEq_45 q r hgt o A J c
  set γ := stageDegreeBound 1 q r s l m κ (τ ∘ elimInl r)
  have hN' : N ≤ ((q : ℝ) - 2 - 1 / (n + 1)) * hgt := (not_le.1 hcon).le
  obtain ⟨g0A, g1⟩ := maxCandidateOrderUnfold_2 1 q n s m κ hgt o A N (fun _ => c) le_rfl hq listHeightLog hONonneg_2
    (by rw [Nat.cast_one, mul_one]; exact hExpEqExpLeExp_4) fd.range.1 fd.range.2 hN'
  obtain ⟨g2, contMap⟩ := hdUnfold 1 q n s m κ hgt o A (fun _ => c) le_rfl hq listHeightLog hONonneg_2
    (by rw [Nat.cast_one, mul_one]; exact (mul_le_mul_of_nonneg_right (by linarith) hONonneg_2).trans hPrimrecSuccEqZero_3)
    fd.range.1 fd.range.2 1 le_rfl le_rfl
  rw [← hLe_54] at g0A g1 g2 contMap
  have hcard : r ^ 2 + 11 ≤ k := by
    have h4 : 2 * 2 ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul hr2Aux hr2Aux
    have e : r ^ 4 = r ^ 2 * r ^ 2 := by ring
    have : 4 * r ^ 2 ≤ r ^ 2 * r ^ 2 := Nat.mul_le_mul_right _ h4
    rw [e] at hdegAux
    omega
  have hC := hB F (ArithAllDegreesFormCarrier r) (Fin 5) 2 k J
    (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
        (by simp only [Fintype.card_fin]; omega) (by omega)
    (max_le hcard hmkImpl)
    (by linarith)
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (by omega : 1 ≤ r)
  have hMulEqDivMulCancel : ∀ x, varLocalHeight (z x) ≤ τ x * J ∧ τ x ≤ 1 / 4 := fun x => ⟨(hwt x).1, (hwt x).2.1⟩
  have toNatAux_17 : ∀ i, TotalDegreeCoeffCond k Q J (mvPolyAux_33 r (submodMaxBeta_2 q m) G' s₀ n₀ M i) ∧
      eval z (mvPolyAux_33 r (submodMaxBeta_2 q m) G' s₀ n₀ M i) = 0 := fun i => by
    obtain ⟨d1, d2⟩ := systemAux_3 F q r
        (submodMaxBeta_2 q m) G' s₀ n₀ M o hr2Aux hCoeffEqBy hONonneg_2 fd.castNonnegDivNonneg.2.2.2 fd.castNonnegDivNonneg.1 fd.castNonnegDivNonneg.2.1
      fd.castNonnegDivNonneg.2.2.1 i
    refine ⟨⟨d1.trans hdegAux, fun e => ?_⟩, fd.rel i⟩
    have := mul_le_mul_of_nonneg_left (d2 e) hAevalGtElim
    linarith
  have hXMemBound : ∀ i < 2, submodAux_151 q s l m κ i ≤ k ∧ z (inlAux_19 r i) ≠ 0 ∧ 0 ≤ γ i ∧
      γ i + 1 / (k : ℝ) ≤ submodAux_151 q s l m κ i * (logNorm (z (inlAux_19 r i)) / J) := by
    intro i hi
    interval_cases i
    · have hg : ((1 : ℕ) : ℝ) * ((submodMaxBeta_2 q m : ℝ) * (hgt - o) + (1 - 2 / (r : ℝ)) * A - N - o) ≤
          logNorm (z (inlAux_19 r 0)) := by
        have hSphereMem : (submodMaxBeta_2 q m : ℝ) * (hgt - o) + ((1 - 2 / (r : ℝ)) * A - N - o) ≤
            logNorm (z (.inl 7)) :=
          fd.mvP4
        show _ ≤ logNorm (z (.inl 7))
        rw [Nat.cast_one, one_mul]
        linarith
      exact ⟨hgk 0 (by omega), fd.ne.2.2.2.2, g0A,
        g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg hJ0Aux.le)
            (Nat.cast_nonneg _))⟩
    · have hg : ((1 : ℕ) : ℝ) * (hgt - o) ≤ logNorm (z (inlAux_19 r 1)) := by
        rw [Nat.cast_one, one_mul]
        exact fd.point.2.2
      exact ⟨hgk 1 le_rfl, fd.ne.2.2.2.1, g2,
        contMap.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg hJ0Aux.le)
            (Nat.cast_nonneg _))⟩
  have hInlDistinct : s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * wittVectorSubfield_16 ≠ 0 := by
    obtain ⟨e1, e2, e3A, e4, -⟩ := fd.ne
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero e1 e2) e3A) e4)
        fd.lead) weierstrassCurve_32
  have hMvPolyLeNorm : logNorm (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * wittVectorSubfield_16) ≤ k * J := by
    have e0 := (arithmeticAllDegreesForm_7 F (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G' * wittVectorSubfield_16) 1).2
    have e1 := (arithmeticAllDegreesForm_7 F (s₀ * n₀ * M * z (.inl 0) * eval ![0, 1] G') wittVectorSubfield_16).1
    have e2 := (arithmeticAllDegreesForm_7 F (s₀ * n₀ * M * z (.inl 0)) (eval ![0, 1] G')).1
    have e3A := (arithmeticAllDegreesForm_7 F (s₀ * n₀ * M) (z (.inl 0))).1
    have e4 := (arithmeticAllDegreesForm_7 F (s₀ * n₀) M).1
    have e5 := (arithmeticAllDegreesForm_7 F s₀ n₀).1
    have hs0 : varLocalHeight s₀ ≤ o := (le_mul_of_one_le_left (valueNonneg_7 _) hr1).trans fd.castNonnegDivNonneg.1
    have h01Aux : varLocalHeight (eval ![0, 1] G') ≤ o := by
      rw [show eval ![0, 1] G' = G'.coeff
          (Finsupp.single 1 q) from NumFieldMvPolyCond_36.rangeCoeffEqCoeff hCoeffEqBy]
      exact fd.castNonnegDivNonneg.2.2.2 _
    have hMulEqBy_37 : (90 : ℝ) * q ≤ k := by
      have : 90 * q ≤ k := by omega
      exact_mod_cast this
    have hq2Aux : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by
      rw [sq]
      linarith [mul_le_mul hq' hq' (by norm_num) (by linarith)]
    have t1 : 90 * q * J ≤ k * J := mul_le_mul_of_nonneg_right hMulEqBy_37 hJ0Aux.le
    have t2 : 90 * q * (90 * q * hgt) ≤ 90 * q * J := mul_le_mul_of_nonneg_left hMulEq_79 (by positivity)
    have t3A : 9 * hgt ≤ (q : ℝ) ^ 2 * hgt := mul_le_mul_of_nonneg_right hq2Aux listHeightLog.le
    have univPiFinset : 8 * (q : ℝ) ^ 2 * (o + 1) ≤ 8 * (q : ℝ) ^ 2 * (2 * hgt) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [fd.castNonnegDivNonneg.2.1, fd.castNonnegDivNonneg.2.2.1, fd.point.1]
  obtain ⟨p, hp, σ, hMvPolyEqAeval, hkp, hkill⟩ := hC z (mvPolyAux_33 r (submodMaxBeta_2 q m) G' s₀ n₀ M) (inlAux_19 r)
    (submodAux_151 q s l m κ) τ γ _ hMulEqDivMulCancel toNatAux_17 hXMemBound hInlDistinct hMvPolyLeNorm
  simp only [map_mul, IsUnit.mul_iff] at hMvPolyEqAeval
  obtain ⟨⟨⟨⟨⟨us, un⟩, matA133⟩, arithmeticActionDistBound⟩, hZMod_2⟩, hMatrix_31⟩ := hMvPolyEqAeval
  obtain ⟨θ, hθ, hPoint_4⟩ := rangeCoeffEval F p σ q G' wittVectorSubfield_16 u₀ w₀ (by omega) hCoeffEqBy hrootsAux_8 hZMod_2 hMatrix_31
  obtain ⟨E, hE⟩ := AlgA.arithmeticAlg q s l m κ r k (hcert l) (by omega) hr2Aux hLBound le_rfl p hkp
      (σ (eval ![0, 1] G')) θ (σ s₀)
    (σ n₀) (σ M) hZMod_2 hθ us un matA133 τ (fun x => (hwt x).2.2)
  have hρ : (fun i => MvPolynomial.map σ (mvPolyAux_33 r (submodMaxBeta_2 q m) G' s₀ n₀ M i)) =
      mvPolyAux_33 r (submodMaxBeta_2 q m) (mvPolyAux_67 (σ (eval ![0, 1] G')) θ) (σ s₀) (σ n₀) (σ M) := by
    funext i
    rw [finCasesMvPoly, hPoint_4]
  rw [← hρ] at hE
  exact mapPowCoeffEq p (m + 1) (fun x => σ (z x)) (.inl 0) E (Nat.succ_pos m) arithmeticActionDistBound (hkill _ hE)

end Arithmetic.AllDegreesForm.SlopeReduction
end
end

/- P.M11723 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.SlopeReduction
open NumberField Module MvPolynomial BinaryForms BinaryForms.MonicCond

/-- 把 XY(X−Y) 写成两个单项式之差，以便逐项读取系数。 -/
private lemma mvPolyEqMonom_5 (R : Type) [CommRing R] :
    (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) R) =
      monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 -
        monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 := by
  have e1 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 0 1 =
      Finsupp.single 0 2 + Finsupp.single 1 1 := by
    ext j; fin_cases j <;> simp
  have e2 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 1 + Finsupp.single 1 1 =
      Finsupp.single 0 1 + Finsupp.single 1 2 := by
    ext j; fin_cases j <;> simp
  simp only [X, monomial_mul_monomial, one_mul, mul_sub, e1, e2]

/-- 三次型的系数仅可能为零或正负一，因此各共轭的绝对值至多为一。 -/
private lemma houseLeExp_6 {F : Type} [Field F] [NumberField F] (i : Fin 2 →₀ ℕ) :
    house (((X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).coeff i : 𝓞 F) : F) ≤
        Real.exp 0 := by
  have h1 : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  have h0 : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  have hn : house (-1 : F) = 1 := by simpa using house_intCast (K := F) (-1)
  rw [mvPolyEqMonom_5, coeff_sub, coeff_monomial, coeff_monomial, Real.exp_zero]
  split_ifs <;> simp [h0, h1, hn]

/-- 把 x 写成两个代数整数的商。高度较小时直接用误差项控制，否则应用三次型估计。 -/
theorem isFractionRingDivSurjective_4 {e₀ n B : ℕ} (hform : NumFieldMvPolyCond_15 3 (1 / ((n + 1 : ℕ) + 1)) e₀ B) :
    HeightBound (1 / (n + 1)) e₀ B := by
  intro F _ _ x hx0 hx1
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 F) x
  simp only [← RingOfIntegers.coe_eq_algebraMap] at hx0 hx1 ⊢
  have hb0Aux : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb0Aux
  have ha0 : a ≠ 0 := by rintro rfl; simp at hx0
  have hab : a ≠ b := by rintro rfl; exact hx1 (div_self hbF)
  have hT := (logBound_18 e₀ F).2.2.2.2 B
  have hN := abcStatementNonneg ((a : F) / b)
  have hε : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
  -- 按条件 hlt 是否成立分支。
  by_cases hlt : AbcStatement.ht ((a : F) / b) < exLogCard e₀ B F
  · nlinarith
  push Not at hlt
  have hhom : (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)).IsHomogeneous 3 :=
    ((isHomogeneous_X _ 0).mul (isHomogeneous_X _ 1)).mul
        ((isHomogeneous_X _ 0).sub (isHomogeneous_X _ 1))
  have hsq : Squarefree (map (algebraMap (𝓞 F) F)
      (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F))) := by
    simpa only [map_mul, map_sub, map_X] using squarefreeMvPoly_2 F
  have htRank : eval ![a, b] (X 0 * X 1 * (X 0 - X 1) : MvPolynomial (Fin 2) (𝓞 F)) ≠ 0 := by
    simp [ha0, hb0Aux, sub_eq_zero, hab]
  have key := hform F _ 0 hhom hsq le_rfl houseLeExp_6 a b hb0Aux htRank (by simpa using hlt)
  have hradAux := mulLeAbcStatement a b ha0 hb0Aux hab
  push_cast at key
  have e : (1 + 1 / ((n : ℝ) + 1)) * ((3 : ℝ) - 2 - 1 / ((n : ℝ) + 1 + 1)) = 1 := by
    field_simp; ring
  have hmainA : AbcStatement.ht ((a : F) / b) ≤ (1 + 1 / ((n : ℝ) + 1)) * AbcStatement.logarithmicRadical ((a : F) / b) := calc
    AbcStatement.ht ((a : F) / b) = (1 + 1 / ((n : ℝ) + 1)) * (((3 : ℝ) - 2 - 1 / ((n : ℝ) + 1 + 1)) *
        AbcStatement.ht ((a : F) / b)) := by rw [← mul_assoc, e, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (key.trans hradAux) (by positivity)
  linarith

/-- 在指数级数中保留第 B 项，得到对数幂的阶乘上界。 -/
private lemma logLeFactorial (B : ℕ) {d : ℝ} (hd : 1 ≤ d) :
    (1 + Real.log d) ^ B ≤ B.factorial * (Real.exp 1 * d) := by
  have hy : 0 ≤ 1 + Real.log d := by linarith [Real.log_nonneg hd]
  have h := Real.pow_div_factorial_le_exp _ hy B
  rw [Real.exp_add, Real.exp_log (by linarith), div_le_iff₀ (by positivity)] at h
  linarith

/-- 用判别式控制域次数，把总误差界为 9B 乘以指数的阶乘，再乘以一加对数判别式。 -/
theorem facBd2 (e₀ B : ℕ) (F : Type) [Field F] [NumberField F] :
    exLogCard e₀ B F ≤ (9 * B * e₀.factorial : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
  set d : ℝ := (finrank ℚ F : ℝ) with hSubEqD
  set L : ℝ := Real.log |(discr F : ℝ)| with logAux_181
  have hd1Aux : (1 : ℝ) ≤ d := by
    rw [hSubEqD]; exact_mod_cast Module.finrank_pos
  have hL : 0 ≤ L := by
    apply Real.log_nonneg
    have h0 : (discr F : ℝ) ≠ 0 := by exact_mod_cast discr_ne_zero F
    have : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (by exact_mod_cast h0)
    exact this
  have algebraMapAux_150 : d ≤ 2 * (1 + L) := finrankLeLog_2 F
  have hpowA := logLeFactorial e₀ hd1Aux
  have he := Real.exp_one_lt_d9
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hf : (0 : ℝ) ≤ e₀.factorial := Nat.cast_nonneg _
  have hr : 0 ≤ 1 + L / d := by positivity
  have key : (1 + L / d) * d = d + L := by field_simp
  unfold exLogCard logRootDiscr
  rw [← hSubEqD, ← logAux_181]
  push_cast
  have one : 1 ≤ (1 + Real.log d) ^ e₀ := one_le_pow₀ (by linarith [Real.log_nonneg hd1Aux])
  have hq : 0 ≤ L / d := by positivity
  -- 把所需的比较拆成以下逐项可验证的关系。
  calc (B : ℝ) * ((1 + Real.log d) ^ e₀ + L / d) ≤ B * (1 + Real.log d) ^ e₀ * (1 + L / d) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (by nlinarith) hB
    _ ≤ B * (e₀.factorial * (Real.exp 1 * d)) * (1 + L / d) := by gcongr
    _ = B * e₀.factorial * Real.exp 1 * (d + L) := by rw [← key]; ring
    _ ≤ B * e₀.factorial * 3 * (3 * (1 + L)) := by
        have hBf : 0 ≤ (B : ℝ) * e₀.factorial := mul_nonneg hB hf
        gcongr
        · linarith
        · linarith
    _ = 9 * B * e₀.factorial * (1 + L) := by ring

/-- 正参数对应的次数指数至少为一。 -/
theorem oneBound_192 {n : ℕ} (hn : 0 < n) : 1 ≤ maxConstantFamily n :=
  Nat.mul_pos (by omega) (pow_pos (by unfold E.WidthExpThry.max5; omega) 2)

variable (slope : SlopeEstimate)
include slope

/-- 将降阶估计由给定规模的系统推广到两组有界指标集。 -/
theorem leSelfPowTwoNeZeroGt {n a : ℕ} (hn : 0 < n) (hna : n ≤ a) :
    NumFieldCardCond_4 (fun F _ _ ι κ _ _ => ArithAllDegreesFormCond_6 F ι κ) (maxConstantFamily n) n a (towerConstantsMax_2 n a) :=
  have sq : ∀ {b c : ℕ}, n ≤ b → n ≤ (c + 1) * b ^ 2 := fun h =>
    h.trans ((Nat.le_self_pow two_ne_zero _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have h₃ : n ≤ 3 * a := by omega
  transLeHBGt (oneBound_192 hn) hnormValuePos hn hna
    (constantHGt (oneBound_192 hn) huFractionalIdeal hn h₃
      (ConstTuple.RuleSystem.Over.letITransLeGt hn (sq h₃) (cardCond_16 slope (sq (sq h₃)))))

/-- 把提升得到的估计应用于次数至少为三的无平方因子二元型。 -/
theorem expAux_63 {q : ℕ} (hq : 3 ≤ q) (t : ℕ) :
    NumFieldMvPolyCond_15 q (1 / (t + 1)) (maxConstantFamily (maxMaxCandidateOrder q t)) (expFactorialFactorial_3 q t) :=
  unfoldLeRfl (oneBound_192 (Nat.succ_pos _))
      (FpDual.Data.hcoefHleadHcoeffHnorm hnormValuePos huFractionalIdeal)
    _ _ _ _ q t hq (factorialAux_40 q)
    (leSelfPowTwoNeZeroGt slope (Nat.succ_pos _) (le_max_right _ _))

/-- 对三次型选取参数 t+1，使高度界中的对数根基系数为 1+1/(t+1)。 -/
theorem expSlope (t : ℕ) : HeightBound (1 / (t + 1)) (expFactorialFactorial_2 t) (expFactorial t) :=
  isFractionRingDivSurjective_4 (expAux_63 slope le_rfl (t + 1))

/-- 使用阶乘上界，把带次数项的估计化为相对不等式。 -/
theorem expSlopeSlope : AbcStatementRelativeInequalityAt_4 expFactorialFactorial :=
  fun t _ F _ _ _ x h0 h1 =>
  (expSlope slope t F x h0 h1).trans (add_le_add le_rfl (facBd2 _ _ F))

end Arithmetic.AllDegreesForm.SlopeReduction

end

end

namespace Arithmetic.AllDegreesForm.SlopeReduction
open E E.LamStmt modularCard BinaryForms BinaryForms.MonicCond NumberField
open AbcStatement (tower)

open SubIffFamCond_2 (belowAux_4 belowAux_7)
open TowerConstsAux (belowAux_3)

/-- 若 n 不超过二的 x 次幂，则次数指数至多为二的 3x+56 次幂。 -/
theorem powBoundAux_146 {x n : ℕ} (h₀ : 0 < n) (hn : n ≤ 2 ^ x) : maxConstantFamily n ≤ 2 ^ (3 * x + 56) :=
  calc maxConstantFamily n ≤ 2 ^ 14 * 2 ^ x * (2 ^ 21 * 2 ^ x) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by norm_num) hn)
          (Nat.pow_le_pow_left ((AbcPoly.maxLePow2 h₀).trans
              (Nat.mul_le_mul_left _ hn)) 2)
    _ = _ := by ring

/-- 在 n 和 a 都不超过 2^x 时，将复合常数的幂塔初值控制在 36x+460 以内。 -/
theorem belowAux_17 {x n a k : ℕ} (hx : 20 ≤ x) (h₀ : 0 < n) (hn : n ≤ 2 ^ x)
    (ha : a ≤ 2 ^ x)
    (hk : BelowA 0 (2 * x + 100) 0 k) : BelowA 0 (36 * x + 460) 0 (towerConstantsMax_2 n a k) := by
  have c := @belowBelow 0 (2 * x + 100) (by omega)
  have one : ∀ i, 1 ≤ 2 ^ i := fun _ => Nat.one_le_two_pow
  have a₁ : 6 * (3 * a) ^ 2 ≤ 2 ^ (2 * x + 6) :=
    calc _ = 54 * a ^ 2 := by ring
      _ ≤ 2 ^ 6 * (2 ^ x) ^ 2 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left ha 2)
      _ = _ := by ring
  unfold towerConstantsMax_2 arithmeticAllDegreesForm_9 TowerConstsAux.ar16 towerConstantsMax constantFamilyComparisonConstant_3 constantFamilyComparisonConstant
  -- 用 b 代表上式，随后只需处理这个新变量。
  generalize 6 * (3 * a) ^ 2 = b at a₁
  have a₂ : (5 * b ^ 2) ^ 2 ≤ 2 ^ (8 * x + 30) :=
    calc _ = 25 * b ^ 4 := by ring
      _ ≤ 2 ^ 6 * (2 ^ (2 * x + 6)) ^ 4 := Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left a₁ 4)
      _ = _ := by ring
  have e : (4 * b + 14) * ((2 * b + 3) * b * n) + 10 * (b + 2) ≤ 2 ^ (7 * x + 25) := by
    have h₁ := one (2 * x + 6)
    have h₂ : 2 ^ (2 * x + 6) ≤ 2 ^ (7 * x + 18) := Nat.pow_le_pow_right two_pos (by omega)
    have h₃ : (4 * b + 14) * ((2 * b + 3) * b * n) ≤ 90 * 2 ^ (7 * x + 18) :=
      calc _ ≤ 18 * 2 ^ (2 * x + 6) * (5 * 2 ^ (2 * x + 6) * 2 ^ (2 * x + 6) * 2 ^ x) :=
            Nat.mul_le_mul (by omega) (Nat.mul_le_mul (Nat.mul_le_mul (by omega) a₁) hn)
        _ = _ := by ring
    rw [show 2 ^ (7 * x + 25) = 128 * 2 ^ (7 * x + 18) by ring]
    omega
  have k' : BelowA 0 (2 * x + 100) 4 (8 * k ^ 2) := (c 8).mul (hk.pow 2)
  have T : BelowA 0 (9 * x + 145) 0 (RationalAbc.towerSz2 b b n (1000 * (8 * k ^ 2) ^ 8)) :=
    belowAux_4 (belowAux_3
      ((((c 2).mul ((c 1000).mul (k'.pow 8))).add (c 2)).mono (c' := 20) (by decide)) e) (by omega)
  generalize RationalAbc.towerSz2 b b n (1000 * (8 * k ^ 2) ^ 8) = R at T
  have c₁ := @belowBelow 0 (9 * x + 145) (by omega)
  have h2 : BelowA 0 (x + 4) 0 (2 * (5 * b ^ 2) ^ 2) := by
    refine le_trans (show _ ≤ 2 ^ (8 * x + 30 + 1) by rw [pow_succ 2]; omega)
        (Nat.pow_le_pow_right two_pos ?_)
    have : x < 2 ^ x := Nat.lt_two_pow_self
    change _ ≤ 2 ^ (x + 4)
    rw [pow_add]
    omega
  have D := SubIffFamCond_2.belowConstantFamily (y := 9 * x + 145 + 6) (by omega) a₂ (by omega)
    (belowAux_4 (belowAux_3 h2 a₂) (by omega))
    (((c₁ 20).mul (T.pow 4)).mono (c' := 6) (by decide)).isTranscendenceBasisA
  have m := ((belowAux_4 (((c₁ 2).mul T).mono (c' := 2) (by decide)) (by omega)).mul D).mono
      (c' := 2) (by decide)
  have Q := ((belowAux_4 (c₁ 200) (by omega)).mul (m.pow 3)).mono (c' := 7) (by decide)
  have M := belowAux_4 (belowAux_3 Q (powBoundAux_146 h₀ hn))
      (show _ ≤ 36 * x + 420 by omega)
  have u := @belowBelow 0 (36 * x + 420) (by omega) 1
  have A := belowAux_4 (((c (10 ^ 4)).mul (k'.pow 8)).mono (c' := 14) (by decide))
      (show _ ≤ 36 * x + 420 by omega)
  have A' := belowAux_4 (((c 100).mul (hk.pow 2)).mono (c' := 4) (by decide))
      (show _ ≤ 36 * x + 420 by omega)
  exact belowAux_4 ((A'.mul (((A.mul (((M.add u).mul (belowAux_4 T (by omega))).add u)).pow 2).add
      u)).mono
    (c' := 20) (by decide)) (by omega)

/-- 取线性尺度 1488(t+2)，同时估计次数指数和外部系数。 -/
theorem belowBound {t l : ℕ} (hl : 1488 * (t + 2) = l) :
    expFactorialFactorial_2 t ≤ 2 ^ (3 * l + 83) ∧ BelowA 0 (36 * l + 784) 10 (expFactorial t) := by
  have mvPolySubring : arithmeticMonicCond 3 = 61 := rfl
  have el : cardMaxCandidateOrder 61 3 (t + 1) = l := by rw [cardMaxCandidateOrder, ← hl]; ring
  have hr₂ : 2 * maxCandidateOrder 3 (t + 1) ≤ l := by rw [maxCandidateOrder]; omega
  have hy : 20 ≤ l := by omega
  rw [expFactorialFactorial_2, expFactorial, expFactorialFactorial_3, maxMaxCandidateOrder_2, maxMaxCandidateOrder, FpDual.factorialAux_48, FpDual.maxCandidateOrder_2,
      FpDual.arithmeticAllDegreesForm_5, arithmeticAbelianHeights_8, mvPolySubring, el]
  clear hl el
  -- 用 r 代表上式，随后只需处理这个新变量。
  generalize maxCandidateOrder 3 (t + 1) = r at hr₂
  have hr : r ≤ l := by omega
  have n₀ := @belowBelow 0 l hy
  have n₁ := @belowBelow 0 (2 * l + 60) (by omega)
  have up : ∀ {c x : ℕ}, BelowA 0 l c x → c ≤ 60 → BelowA 0 (2 * l + 60) 0 x :=
      fun h hc => belowAux_4 h (by omega)
  have one : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have L : BelowA 0 l 0 l := belowAux Nat.lt_two_pow_self.le
  have R : BelowA 0 l 0 r := L.lam2 hr
  have m0 : 2 * sizeDepthFactorial 3 l ≤ 2 ^ (l + 9) := by
    have : 4 ^ ((l + (3 + 4) + 1) / 2) ≤ 2 ^ (l + 8) := by
      rw [show (4 : ℕ) ^ ((l + (3 + 4) + 1) / 2) = (2 ^ 2) ^ ((l + (3 + 4) + 1) / 2) from rfl,
          ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by omega)
    rw [sizeDepthFactorial, arithmeticMonicCond_2, pow_succ]
    omega
  have M : BelowA 0 l 11 (sizeDepthFactorial 3 l + 1) := (belowAux (c := 9) (by omega)).add (n₀ 1)
  have T := (n₀ 8).mul (M.pow 2)
  have S : 4 * sizeDepthFactorial 3 l + 2 ≤ 2 ^ (l + 11) := by
    rw [pow_add] at m0 ⊢
    omega
  have κ : BelowA 0 (2 * l + 60) 0 (arithmeticMonicCond_5 3 l) := belowAux_4 (belowAux_3
    ((((n₀ 2).mul (T.mul (L.add (n₀ (arithmeticMonicCond_3 3 + 2) (by decide))))).add (n₀ 1)).mono (c' := 30)
        (by decide)) S)
    (by omega)
  have P : BelowA 0 l 13 (submodMaxBeta_2 3 (sizeDepthFactorial 3 l)) := (n₀ (4 * 3)).mul M
  have A : BelowA 0 l 20 (submodMaxBeta 3 61 l (sizeDepthFactorial 3 l)) :=
      (P.mul (T.mul (L.lam2 (Nat.sub_le _ _)))).mono (by decide)
  have C : BelowA 0 l 22 (submodMaxBeta_4 61 l (sizeDepthFactorial 3 l)) :=
      (M.mul (((n₀ 2).mul T).mul (L.add (n₀ 61)))).mono (by decide)
  have Z : BelowA 0 (2 * l + 60) 20 (cardAux 1 3 r 61 l (sizeDepthFactorial 3 l) (arithmeticMonicCond_5 3 l)) :=
    ((up ((n₀ (100 * 1 * 3)).mul (R.pow 4)) (by decide)).mul ((up ((P.add C).add A) (by decide)).add
      ((n₁ ((8 * 1) ^ (1 + 1))).mul (((up A (by decide)).add κ).add (n₁ 1))))).mono (by decide)
  have order : sizeDepthFactorial 3 l + 1 ≤ 2 ^ (l + 9) := by
    rw [pow_add] at m0 ⊢
    omega
  have shape : max (r ^ 2 + 11) (sizeDepthFactorial 3 l + 1) ≤ 2 ^ (l + 9) := by
    have : r ^ 2 ≤ 2 ^ l := (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 2).trans
      (by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega))
    exact max_le (by rw [pow_add]; omega) order
  have lift : ∀ {c x : ℕ}, BelowA 0 l c x → c ≤ 60 → BelowA 0 (36 * l + 784) 0 x :=
      fun h hc => belowAux_4 h (by omega)
  have B := belowAux_4 (belowAux_17 (x := l + 9) (by omega) (Nat.succ_pos _) order shape
    (belowAux_4 Z (by omega))) (show _ ≤ 36 * l + 784 by omega)
  exact ⟨(powBoundAux_146 (Nat.succ_pos _) order).trans (Nat.pow_le_pow_right two_pos (by omega)),
    (((lift ((n₀ 100).mul (((n₀ 3).add R).pow 5)) (by decide)).mul
      ((lift (((n₀ 3).mul A).add (n₀ 9)) (by decide)).add B)).add B).mono (by decide)⟩

/-- 把域次数对数项的指数放宽为 2^(8192(t+2))。 -/
theorem powBoundAux_735 (t : ℕ) : expFactorialFactorial_2 t ≤ 2 ^ (2 ^ 13 * (t + 2)) :=
  le_trans (belowBound rfl).1 (Nat.pow_le_pow_right two_pos (by omega))

/-- 由幂塔单调性，用初值 65536(t+2) 的二层幂塔控制误差系数。 -/
theorem towerBoundAux_19 (t : ℕ) : expFactorial t ≤ tower 2 (2 ^ 16 * (t + 2)) :=
  le_trans (belowBound rfl).2 (monotoneTower 2 (by omega))

/-- 用阶乘不超过自身的自身次幂，控制相对不等式中的系数。 -/
theorem towerBoundAux_20 (t : ℕ) : expFactorialFactorial t ≤ tower 2 (2 ^ 16 * (t + 2)) := by
  obtain ⟨E, C⟩ := belowBound (t := t) rfl
  have E' : BelowA 0 (36 * (1488 * (t + 2)) + 784) 0 (expFactorialFactorial_2 t).factorial := belowAux_4
    ((belowAux_3 (belowAux_7 E le_rfl) E).lam2 (Nat.factorial_le_pow _))
        (by omega)
  exact le_trans ((((belowBelow (by omega) 9).mul C).mul E').mono (c' := 20) (by decide))
      (monotoneTower 2 (by omega))

/-- 依次放宽外部系数和次数指数，保持根基前的斜率不变。 -/
theorem abcOfSlope (slope : SlopeEstimate) (t : ℕ) :
    HeightBound (1 / (t + 1)) (2 ^ (2 ^ 13 * (t + 2))) (tower 2 (2 ^ 16 * (t + 2))) := by
  intro F _ _ x h0 h1
  refine (expSlope slope t F x h0 h1).trans (add_le_add le_rfl
    (((logBound_18 _ F).2.1 _ _ (towerBoundAux_19 t)).trans ?_))
  exact (logBound_18 _ F).2.2.2.1 _ _ (powBoundAux_735 t)

/-- 对相对界使用幂塔估计，利用对数判别式的非负性保持不等号方向。 -/
theorem towerGt (slope : SlopeEstimate) :
    AbcStatementRelativeInequalityAt_4 fun t => tower 2 (2 ^ 16 * (t + 2)) := fun t d F _ _ hd x h0 h1 =>
  (expSlopeSlope slope t d F hd x h0 h1).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (Nat.cast_le.2 (towerBoundAux_20 t)) (add_nonneg zero_le_one (Real.log_nonneg (by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs (discr_ne_zero F))))))

end Arithmetic.AllDegreesForm.SlopeReduction
end

/- P.M46914 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory

theorem subEqGrpOver : MatrixSubCond :=
  hqNatCastNeZero (VolumePositivity.divisorsBoundMatrixEq (VolumePositivity.grpOverSubmodSystem VolumePositivity.subEq_23)) (VolumePositivity.evalDistinctMulLeMulOfNonnegLeft VolumePositivity.degEqEquivFin)
    (VolumePositivity.cutDirectSumSubmods VolumePositivity.degEqEquivFin)
    (VolumePositivity.submodSystemSub_15 (VolumePositivity.matrixGrpOver VolumePositivity.subEq_23)
        (VolumePositivity.castRingHomMatrix VolumePositivity.subEq_23) VolumePositivity.degEqEquivFin)
    (VolumePositivity.unfoldTsumCongrMap (VolumePositivity.grpOver_4 VolumePositivity.subEq_23))

theorem arithmeticAllDegreesForm_18 : PrimesLogCond_2 := oneBoundOneLePow (subDirectSumSubmods_2 subEqGrpOver submodSystemInf_2) lamDegEq

theorem arithmeticAllDegreesForm_27 : PadicValIntENNRealTheory.LogDegCond_2 := PadicValIntENNRealTheory.gamSumEmpty arithmeticAllDegreesForm_18

theorem arithmeticAllDegreesForm_32 : InjectiveSupportMonomCond := detCastDet

theorem finAux_9 : LogFinrankLogCond :=
  fiberSumMap finAux_10 integralFinsetSumIntegrable submodSystemSub_10 matrixFinCases logLogBound arithmeticAllDegreesForm_18

theorem injInjective_4 : PrimesBelowCond :=
  valueNonnegUnit pairwiseSubDivisibility subNonnegTransGe distLeRange injInjective_2 arithmeticAllDegreesForm_18

end Arithmetic.AllDegreesForm.ColumnAxioms.SubBigOperatorsTheory
end

/- P.M89444 -/
section
section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits NumberField modularCard Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod APF.BinFm
  Arithmetic.AllDegreesForm.ColumnAxioms

namespace PrimesBelowCond_2
variable {A : SmMask}

private theorem relBd16 {k : ℕ} (E : A.B.SuppDeg k) {π : A.PrA} {E' : BinFm.Data (A.rkBd π).M k}
    (h : E.ResH π E')
    (s q : A.psIdl) (e : ℕ) :
    RLat.rel ((E'.sections e).map (monomialRow (π.rkBd s, π.rkBd q) e) : (A.rkBd π).M.Sub Unit)
      (A.polyE π ((E.sections e).map (monomialRow ((s : A.F), (q : A.F)) e))) ≤
          FMS.rank (E'.sections e) - FMS.rank (E.sections e) := by
  have low := A.B.pairMatrix π (monomialRow (s, q) e) (E.sections e)
  rw [BinFm.mat69, mvPolyFractionRing, BinFm.mat69] at low
  refine (RLat.relBd _ low).trans ?_
  rw [← FMS.rel4, ← A.B.finrankBoundPolynomialIdentity π (E.sections e),
    ← FMS.relEqSub (SubBigOperatorsTheory.DataResCond.resBd E h e)]
  exact ENNReal.toReal_mono (FMS.relNe _ _) (MSys.relBd5 _ _ _ _)

private theorem extIffInt {k : ℕ} (E : A.B.SuppDeg k) {π : A.PrA} {E' : BinFm.Data (A.rkBd π).M k}
    (h : E.ResH π E')
    {s q : A.psIdl} (hs : E'.saMvP (π.rkBd s, π.rkBd q)) : E.saMvP ((s : A.F), (q : A.F)) := by
  refine ⟨fun h₀ => hs.1 ?_, fun v h₀ => hs.2 v ?_⟩
  · have h₁ : s = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.fst h₀)
    have h₂ : q = 0 := RingOfIntegers.coe_injective (by simpa using congrArg Prod.snd h₀)
    simp [h₁, h₂]
  have int : (E.exIsFac v 0 0 : A.psIdl) * s + (E.exIsFac v 0 1 : A.psIdl) * q = 0 := by
    apply RingOfIntegers.coe_injective
    simpa [BinFm.Data.degNeEval, E.cast v, matZ] using h₀
  simpa [BinFm.Data.degNeEval, h.1 v, matZ] using congrArg π.rkBd int

/-- 用多项式估计证明秩的比较关系。 -/
private theorem distLeRange {k : ℕ} (E : A.B.SuppDeg k) (π : A.PrA) (E' : BinFm.Data (A.rkBd π).M k)
    (s q : A.psIdl)
    (h : E.ResH π E') (hs' : E'.saMvP (π.rkBd s, π.rkBd q)) :
    dist (A.reduceFil π (E.rHBd ((s : A.F), (q : A.F)))) (E'.rHBd (π.rkBd s, π.rkBd q)) ^ 2 ≤
      4 * E.sumR * ∑ j ∈ Finset.range (2 * E.sumR),
          (FMS.rank (E'.sections (j + 1)) - FMS.rank (E.sections (j + 1))) := by
  have hp := extIffInt E h hs'
  have hCardLeR : E'.sumR = E.sumR := by rw [BinFm.Data.sumR, h.2.2, BinFm.Data.sumR]
  have hx : StepLog (E'.rHBd (π.rkBd s, π.rkBd q)) 1 E.sumR :=
    suppMonomialIff.2 (hCardLeR ▸ E'.stepVarEq hs' ▸ E'.oneInfty hs'.1)
  have hy : StepLog (A.reduceFil π (E.rHBd ((s : A.F), (q : A.F)))) 1 E.sumR :=
    suppMonomialIff.2 (SmMask.suppRes π (E.stepVarEq hp ▸ E.oneInfty hp.1))
  have mean : (E'.rHBd (π.rkBd s, π.rkBd q)).mom1 =
      (A.reduceFil π (E.rHBd ((s : A.F), (q : A.F)))).mom1 := by
    rw [SmMask.resE2, ← E.stepVarEq hp, ← E'.stepVarEq hs', E.sum3 hp.1, E'.sum3 hs'.1]
    exact Finset.sum_congr rfl fun v _ => by rw [h.2.1 v]; exact SmMask.resE2 π (E.z v)
  have l1 : ∫ a, RLat.rel ((E'.rHBd (π.rkBd s, π.rkBd q)).step a)
      ((A.reduceFil π (E.rHBd ((s : A.F), (q : A.F)))).step a) ≤
      ∑ j ∈ Finset.range (2 * E.sumR), (FMS.rank (E'.sections (j + 1)) - FMS.rank (E.sections (j + 1))) := by
    rw [intEqIoc one_pos (r := E.sumR) (fun a => by rw [← hx.1, ← hy.1])
      (fun a ha => RLat.relEqZero (by rw [hy.exComputableCase.low a (mul_one (E.sumR : ℝ) ▸ ha)]; exact
                                          le_top))
      (fun a ha => RLat.relEqZero (by rw [hx.2.2 a (mul_one (E.sumR : ℝ) ▸ ha)]; exact bot_le))]
    simp only [one_mul, mul_one]
    rw [RedEmptyLeft.iocEqRange _ fun a => RLat.rel ((E'.rHBd (π.rkBd s, π.rkBd q)).step a)
      ((A.reduceFil π (E.rHBd ((s : A.F), (q : A.F)))).step a)]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [SmMask.resEqRed, RedEmptyLeft.stepEqAdd E.toData hp, ← hCardLeR,
        RedEmptyLeft.stepEqAdd E' hs']
    exact relBd16 E h s q _
  have law := (L2F.distLeMes hx.exComputableCase hy.exComputableCase).1
  rw [L2F.mesEqRel mean, dist_comm] at law
  nlinarith [mul_le_mul_of_nonneg_left l1 (E.sumR.cast_nonneg (α := ℝ))]

private theorem matMatIdEq {K : Type} [Field K] [Infinite K] {M : FMS.{0} K} {k : ℕ}
    (D : BinFm.Data M k) (p : K × K) {c : K}
    (hc : c ≠ 0) (hp : D.saMvP p) : D.saMvP (c • p) ∧ D.rHBd (c • p) = D.rHBd p := by
  have off : D.saMvP (c • p) := by
    refine ⟨smul_ne_zero hc hp.1, fun v h' => hp.2 v ?_⟩
    simp only [BinFm.Data.degNeEval, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h' ⊢
    have : c * (D.g v 0 0 * p.1 + D.g v 0 1 * p.2) = 0 := by rw [← h']; ring
    exact (mul_eq_zero.1 this).resolve_left hc
  refine ⟨off, ?_⟩
  rw [← D.stepVarEq off, ← D.stepVarEq hp]
  exact L2F.ext (funext fun a => (D.saturatedHull (D.sectionAt a)).matMatIdEq p hc)

end PrimesBelowCond_2
open PrimesBelowCond_2

/-- 逐步推得条件 PrimesBelowCond_2。 -/
theorem valueNonnegUnit_2 : PrimesBelowCond_2 := by
  intro A k R H N z C
  have rr : (C.E.sumR : ℝ) = k * R := by exact_mod_cast PrimesBelowCond.rangeInclusionCast C
  refine ⟨PrimesBelowCond.intCoeff C.E, PrimesBelowCond.imageSubsetLhs C.E,
    ⟨PrimesBelowCond.valNonneg65 SubBigOperatorsTheory.subNonnegTransGe C.E,
        PrimesBelowCond.sumLeDim SubBigOperatorsTheory.subNonnegTransGe C.E⟩,
    ⟨PrimesBelowCond.valueNonneg_130 C.E, fun t => ?_⟩, fun P s Q σ hP hQ hσ unit => ?_⟩
  · refine (PrimesBelowCond.logBound_128 SubBigOperatorsTheory.arithmeticAllDegreesForm_18 C.E t).trans ?_
    have hz : ∀ v, C.E.z v = z v := C.lab
    simp only [hz, C.diteEqLeftConstEq, rr, logAux_6]
    have kronMapEqTr : (0 : ℝ) ≤ k * R := by positivity
    have L : 0 ≤ Real.log (2 * H * (k * R)) := by
      exact_mod_cast Real.log_natCast_nonneg (2 * H * (k * R))
    have : 90 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) ≤
        2000 * (k * R : ℝ) ^ 2 * Real.log (2 * H * (k * R)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)) L
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * (k * R))
    nlinarith
  obtain ⟨hex, inj⟩ := SubBigOperatorsTheory.pairwiseSubDivisibility A C P hP
  have hE := hex.choose_spec
  have hFinrankBoundEqPair : P.rkBd (Q : A.psIdl) = (Q : AlgClosZMod P.1) := by simp [Pair.rkBd]
  have hc : (Q : AlgClosZMod P.1) ≠ 0 := by
    have := (hQ.map (WittVector.constantCoeff (p := P.1))).ne_zero
    simpa using this
  have hFinrankBoundEqCoeff_2 : P.rkBd s = (Q : AlgClosZMod P.1) * σ.coeff 0 := by
    show WittVector.constantCoeff (P.2 s) = _
    rw [← hσ, map_mul, map_natCast]
    rfl
  have hPowEq_337 : (Q : AlgClosZMod P.1) ^ ((P.1 : ℕ) - 2) * (Q : AlgClosZMod P.1) = 1 := by
    have := Fact.mk P.1.2
    have hz : (Q : ZMod P.1) ≠ 0 := by
      intro h
      apply hc
      rw [← map_natCast (algebraMap (ZMod P.1) (AlgClosZMod P.1)), h, map_zero]
    have two := P.1.2.two_le
    rw [← pow_succ, show (P.1 : ℕ) - 2 + 1 = (P.1 : ℕ) - 1 by omega,
      ← map_natCast (algebraMap (ZMod P.1) (AlgClosZMod P.1)), ← map_pow, ZMod.pow_card_sub_one_eq_one hz,
          map_one]
  set s' : A.psIdl := ((Q ^ ((P.1 : ℕ) - 2) : ℕ) : A.psIdl) * s with hsAux_2
  have hFinrankBoundEqCoeff : P.rkBd s' = σ.coeff 0 := by
    rw [hsAux_2, map_mul, map_natCast, hFinrankBoundEqCoeff_2, Nat.cast_pow, ← mul_assoc, hPowEq_337, one_mul]
  have hTop4 : hex.choose.saMvP (P.rkBd s', 1) := by
    refine ⟨fun h => one_ne_zero (congrArg Prod.snd h), fun v => ?_⟩
    have hu := ((unit v).map (WittVector.constantCoeff (p := P.1))).ne_zero
    rw [map_sub, map_intCast] at hu
    change σ.coeff 0 - _ ≠ 0 at hu
    simpa [BinFm.Data.degNeEval, hE.1 v, C.exIsFac v, PrimesMass.exMvIdeal, hFinrankBoundEqCoeff, sub_eq_add_neg] using hu
  have hptAux : (P.rkBd s, P.rkBd (Q : A.psIdl)) = (Q : AlgClosZMod P.1) • (P.rkBd s', (1 : AlgClosZMod P.1)) := by
    rw [hFinrankBoundEqCoeff, hFinrankBoundEqCoeff_2, hFinrankBoundEqPair]
    simp [Prod.smul_mk]
  obtain ⟨hCanonicalHeightsFinrankBound, canonicalHeights_26⟩ := matMatIdEq hex.choose (P.rkBd s', 1) hc hTop4
  rw [← hptAux] at hCanonicalHeightsFinrankBound canonicalHeights_26
  have d := distLeRange C.E P hex.choose s (Q : A.psIdl) hE hCanonicalHeightsFinrankBound
  have hres : onePointSubfield_2 σ = onePointSubfield_2 (P.2 s') := by
    simp only [onePointSubfield_2]
    rw [← hFinrankBoundEqCoeff]
    rfl
  have powLeDist := SubBigOperatorsTheory.injInjective_2 A C P hex.choose s' hE inj hTop4
  rw [hres, powLeDist, ← canonicalHeights_26, PrimesBelowCond.rangeEq_46 C.E hex, ← rr]
  simpa [arFm2] using d

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF APF.Ultralimits RMA NumberField modularCard

namespace SubmodSystemSubCond_3
variable {A : SmMask} {k R H : ℕ} {N : Fin k → ℤ} {z : Fin k → A.M.F}

theorem algMap21 (C : A.MvPBall k R H N z) (v : Fin k) (a b : A.F) : C.E.degNeEval v (a, b) =
    a - (N v : A.F) * b := by
  simp [BinFm.Data.degNeEval, C.E.cast v, C.exIsFac v, matZ, PrimesMass.exMvIdeal]
  ring

theorem exMvPEval (C : A.MvPBall k R H N z) {s : A.psIdl} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q) :
    C.E.saMvP ((s : A.F), (Q : A.F)) := by
  refine ⟨fun h => (Nat.cast_ne_zero.2 hQ.ne') (congrArg Prod.snd h), fun v => ?_⟩
  rw [algMap21, sub_ne_zero]
  exact fun h => hs v (RingOfIntegers.coe_injective (by simpa using h))

theorem extIffLinearCombination (C : A.MvPBall k R H N z) {a b : A.F} (hp : C.E.saMvP (a, b)) : C.E.saMvP (-a, -b) := by
  refine ⟨fun h => hp.1 ?_, fun v h => hp.2 v ?_⟩
  · simpa [Prod.ext_iff] using h
  · rw [algMap21] at h ⊢
    linear_combination -h

theorem mulEq_120 (C : A.MvPBall k R H N z) : C.E.sumR = k * R := by simp [BinFm.Data.sumR, C.range]

theorem supportMonomEq_22 (s : A.psIdl) (Q e : ℕ) :
    mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) e) = BinFm.monomialRow ((s : A.F), (Q : A.F)) e := by
  rw [mvPolyFractionRing, BinFm.mat69]
  simp

theorem supportMonomEq_15 (s : A.psIdl) (Q e : ℕ) :
    mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) e) = BinFm.linMat (Q : A.F) (-(s : A.F)) e := by
  rw [mvPolyFractionRing, BinFm.mat130]
  simp

theorem fin (C : A.MvPBall k R H N z) {p : A.F × A.F} (hp : C.E.saMvP p) : A.IsFinGenerated (C.E.rHBd p) := by
  rw [← C.E.stepVarEq hp]
  refine ⟨(C.E.rangeGtIsSaturated.image (·.fiber p)).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
      fun a => ?_⟩
  rw [BinFm.Data.stepE4, C.E.isSaturatedE _ hp.1]
  exact SMS.GeneratedBy.map _ (C.E.submSys2 (fun v => (C.E.fin v).2) _ _).1

theorem mulGeVal (C : A.MvPBall k R H N z) {p : A.F × A.F} (hp : C.E.saMvP p) :
    BinFm.IntStep (C.E.rHBd p) (k * R) := by
  rw [← C.E.stepVarEq hp, ← mulEq_120 C]
  exact C.E.oneInfty hp.1

theorem eNNRealLeBall (C : A.MvPBall k R H N z) {p : A.F × A.F} (hp : C.E.saMvP p) : (C.E.rHBd p).mom1 = ∑ v,
    (z v).mom1 := by
  rw [← C.E.stepVarEq hp, C.E.sum3 hp.1]
  simp [C.lab]

theorem idealEqRH (C : A.MvPBall k R H N z) {s : A.psIdl} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q)
    (j : ℕ) :
    C.E.sections (j + 1) ⊓ SMS.Sub.comap (mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1))) (⊥ : A.M.Sub Unit) =
      (C.E.sections j).map (mvPolyFractionRing (BinFm.linMat (Q : A.psIdl) (-s) j)) := by
  have hp := exMvPEval C hs hQ
  rw [supportMonomEq_22, supportMonomEq_15, BinFm.smsSub2 hp.1, ← C.E.comapSmId5 (extIffLinearCombination C hp) j,
      SMS.Sub.comapEqSub,
    inf_comm]

theorem suppEqStep (C : A.MvPBall k R H N z) {s : A.psIdl} {Q : ℕ} (hs : ∀ v, s ≠ N v * Q) (hQ : 0 < Q)
    (j : ℕ) :
    (C.E.sections (j + 1)).map (mvPolyFractionRing (BinFm.monomialRow (s, (Q : A.psIdl)) (j + 1))) =
      (arFm2 C s Q).step ((k * R : ℕ) - (j : ℝ)) := by
  have hp := exMvPEval C hs hQ
  have idx : C.E.sectionAt ((k * R : ℕ) - (j : ℝ)) = j + 1 := by
    rw [BinFm.Data.sectionAt, mulEq_120, show ((k * R : ℕ) - j : ℝ) = ((k * R - j : ℤ) : ℝ) by push_cast; ring,
      Int.ceil_intCast]
    omega
  rw [arFm2, C.E.stepEqComapNe hp, supportMonomEq_22]
  exact congrArg (fun e => (C.E.sections e).map (BinFm.monomialRow ((s : A.F), (Q : A.F)) e)) idx.symm

private theorem range26 (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range j, a i = ∑ i ∈ Finset.range n, (n - 1 - i) * a i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, ← Finset.sum_add_distrib]
    push_cast
    rw [show (n + 1 - 1 - n : ℝ) = 0 by ring, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem rangeEqPow_10 (C : A.MvPBall k R H N z) {p : A.F × A.F} (hp : C.E.saMvP p) :
    ∑ j ∈ Finset.range (2 * (k * R)), (FMS.rank (C.E.sections j) - j * FMS.rank
        ((C.E.rHBd p).step ((k * R : ℕ) - (j : ℝ)))) =
      radius (C.E.rHBd p) ^ 2 - (k * R : ℝ) ^ 2 := by
  simp only [C.E.range12 hp.1, C.E.stepVarEq hp, mulEq_120 C]
  rw [(mulGeVal C hp).powEqRk, A.eNNRealLeMetric, mul_one, Finset.sum_sub_distrib, range26,
      ← Finset.sum_sub_distrib]
  push_cast
  rw [add_sub_cancel_left]
  exact Finset.sum_congr rfl fun i _ => by ring

end SubmodSystemSubCond_3

theorem finAux_8 : SubmodSystemSubCond_3 := fun _ _ _ _ _ _ C _ _ hs hQ =>
  have hp := SubmodSystemSubCond_3.exMvPEval C hs hQ
  ⟨SubmodSystemSubCond_3.fin C hp, SubmodSystemSubCond_3.mulGeVal C hp, SubmodSystemSubCond_3.eNNRealLeBall C hp,
    fun j => ⟨SubmodSystemSubCond_3.idealEqRH C hs hQ j, SubmodSystemSubCond_3.suppEqStep C hs hQ j⟩, SubmodSystemSubCond_3.rangeEqPow_10 C hp⟩

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end

section

open Polynomial Matrix

namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

open APF.BinFm

private theorem matrixEq_674 {R : Type} [CommRing R] (g : Matrix (Fin 2) (Fin 2) R)
    (α β : R) (e : ℕ) :
    symMat g (e + 1) * linMat α β e =
      linMat (α * g 0 0 + β * g 1 0) (α * g 0 1 + β * g 1 1) e * symMat g e := by
  have hl : C (α * g 0 0 + β * g 1 0) * X + C (α * g 0 1 + β * g 1 1) =
      C α * rowPoly g 0 + C β * rowPoly g 1 := by
    simp only [rowPoly, map_add, map_mul]
    ring
  ext i j
  have hc : (polyMat (C α * rowPoly g 0 + C β * rowPoly g 1) e (e + 1) * symMat g e) i j =
      (polyMat (C α * rowPoly g 0 + C β * rowPoly g 1) e (e + 1) *ᵥ
        ValNat.prodGt e (rowPoly g 0 ^ (j : ℕ) * rowPoly g 1 ^ (e - 1 - j))) i := rfl
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  rw [mat30 (α * g 0 0 + β * g 1 0), hl, hc,
    ValNat.matEqProdGt _ (ValNat.matLtE g j), suppEqSucc]
  simp only [symMat, ValNat.prodGt, Fin.val_succ, Fin.val_castSucc, h₁, h₂,
      ← coeff_mul_C, ← coeff_add]
  exact congrArg (fun Q : Polynomial R => Q.coeff i) (by ring)

/-- 利用外延性证明条件 IsCoprimeMatrixCond。 -/
theorem matrixMatrix_7 : IsCoprimeMatrixCond := by
  intro R _ s Q hSMemQ
  obtain ⟨u, v, huv⟩ := hSMemQ
  refine ⟨fun e => symMat !![v, s; -u, Q] e, fun e => symMat !![Q, -s; u, v] e, fun e =>
      ⟨?_, ?_, ?_⟩⟩
  · have hg : !![v, s; -u, Q] * !![Q, -s; u, v] = (1 : Matrix (Fin 2) (Fin 2) R) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> first | ring1 | linear_combination huv
    rw [← matE16, hg, matEqOne3]
  · rw [mat38]
    simp
  · rw [matrixEq_674]
    have h₀ : Q * !![v, s; -u, Q] 0 0 + -s * !![v, s; -u, Q] 1 0 = 1 := by
      simp
      linear_combination huv
    have h₁ : Q * !![v, s; -u, Q] 0 1 + -s * !![v, s; -u, Q] 1 1 = 0 := by
      simp
      ring
    rw [h₀, h₁]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF RMA Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.GaussianGeometryMethod

namespace PrimesIntegralEqCond_7

theorem subEqZero5 (A : SmMask) (q : Nat.Primes) (n : A.X q) : A.B.grpPrimes q (⊥ : A.M.Sub Unit) n = 0 := by
  rw [NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 q).subEqBot, CSys.subEqZero2 n.pt.2]

theorem subEqZero4 (A : SmMask) (q : Nat.Primes) {n : A.X q} (hn : (A.natNeEval2 q).intE n = 0) :
    A.B.grpPrimes q (⊤ : A.M.Sub Unit) n = 0 := by
  have top := CSys.card6 (ι := Unit) n.pt.2
  rw [CSys.nId] at top
  rw [NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl, (A.natNeEval2 q).realizeTop, top]
  exact mul_eq_zero_of_right _ hn

theorem degLogEqZero_2 (A : SmMask) (q : Nat.Primes) (n : A.X q) :
    degLog A q n (⊥ : A.M.Sub Unit) = 0 := by
  rw [degLog, subEqZero5 A q n, mul_zero, add_zero]
  exact A.degEqZero

theorem degLogEqZero (A : SmMask) (q : Nat.Primes) {n : A.X q} (hn : (A.natNeEval2 q).intE n = 0) :
    degLog A q n (⊤ : A.M.Sub Unit) = 0 := by
  rw [degLog, subEqZero4 A q hn, mul_zero, add_zero]
  exact A.degEqZero2

theorem degLogEq (A : SmMask) (q : Nat.Primes) {n : A.X q} {y : A.M.F}
    (hn : (A.natNeEval2 q).intE n = 0)
    (hy : A.IsFinGenerated y) : A.logAux_2 q n y = -∫ a, degLog A q n (y.step a) := by
  have hb : Integrable fun a => Real.log q * A.B.grpPrimes q (y.step a) n :=
    (L2F.intgGtStep3 hy.1 (fun S => A.B.grpPrimes q S n) (subEqZero5 A q n)
        (subEqZero4 A q hn)).const_mul _
  have hIntegralClosureMvPoly : (A.natNeEval2 q).b y n = ∫ a, A.B.grpPrimes q (y.step a) n := by
    simp only [(A.natNeEval2 q).grpOver2 y hy.1 n hn, NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_eq_pl]
  have hd : Integrable fun a => A.dg.deg (y.step a) := A.intgGtDeg hy
  simp only [SmMask.logAux_2, SmMask.D, degLog, hIntegralClosureMvPoly]
  rw [integral_add hd hb, integral_const_mul]
  simp only [SmMask.idlEqP]
  ring

/-- 求出 ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i 的等价表达式。 -/
theorem iocEqRange2 (R : ℕ) (f : ℝ → ℝ) :
    ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, f i = ∑ j ∈ Finset.range (2 * R), f ((R : ℝ) - j) := by
  refine Finset.sum_nbij' (fun i => ((R : ℤ) - i).toNat) (fun j => (R : ℤ) - j) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro j hj
    simp only [Finset.mem_Ioc, Finset.mem_range] at *
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    omega
  · intro j _
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    have h : (((R : ℤ) - i).toNat : ℝ) = (R : ℝ) - i := by
      have e : ((((R : ℤ) - i).toNat : ℤ) : ℝ) = (((R : ℤ) - i : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg (by omega)]
      push_cast at e
      exact e
    rw [h, sub_sub_cancel]

end PrimesIntegralEqCond_7

open PrimesIntegralEqCond_7 in
theorem degLogStep : PrimesIntegralEqCond_7 := by
  intro A q n y R hn hy hR
  rw [degLogEq A q hn hy,
    hR.stepEqIoc (degLog A q n) (degLogEqZero_2 A q n) (degLogEqZero A q hn),
    iocEqRange2 R fun a => degLog A q n (y.step a)]

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

end

end
end

/- P.M68810 -/
section
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
open APF NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.ColumnAxioms SMS.Sub

namespace PrimesIntegralEqCond_6

section Graph
variable {K : Type} [Field K] {M : FMS.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem comapSubmodEq_55 (t : Matrix κ ι K) (Λ : M.Sub κ) :
    RedEmptyLeft.evalNeEqSm t Λ = (Λ.comap t).map (Matrix.fromRows (1 : Matrix ι ι K) t) := by
  refine aEqB fun x => ?_
  rw [RedEmptyLeft.comapIffInr]
  simp only [specIffTop, sysActIff, arEqElim, arEqEval]
  constructor
  · rintro ⟨hx, e⟩
    refine ⟨fun i => x (.inl i), e ▸ hx, ?_⟩
    funext j
    cases j with
    | inl i => rfl
    | inr k => exact congrFun e k
  · rintro ⟨y, hy, rfl⟩
    exact ⟨hy, rfl⟩

end Graph

variable (A : SmMask) (q : Nat.Primes) {n : A.X q}

theorem subEqZero5 {ι : Type} [Fintype ι] (n : A.X q) : A.B.grpPrimes q (⊥ : A.M.Sub ι) n = 0 := by
  rw [NumFieldPrimesPlaceDegData.grpPrimes, SubBigOperatorsTheory.VolumePositivity.PrimesMatrixCond_3.subEqBot, CSys.subEqZero2 n.pt.2]

theorem subEqZero4 {ι : Type} [Fintype ι] (hn : (A.natNeEval2 q).intE n = 0) : A.B.grpPrimes q (⊤ : A.M.Sub ι) n = 0 := by
  have intE : (A.natNeEval2 q).T.toLatSys.logIdx n.pt.1 = 0 := hn
  rw [NumFieldPrimesPlaceDegData.grpPrimes, SubBigOperatorsTheory.VolumePositivity.PrimesMatrixCond_3.subE2, CSys.card6 n.pt.2, intE, mul_zero]

theorem directSumSubmodsEqAdd_4 {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X q) :
    A.B.grpPrimes q (S.directSum S' : A.M.Sub (ι ⊕ κ)) n = A.B.grpPrimes q S n + A.B.grpPrimes q S' n := by
  rw [NumFieldPrimesPlaceDegData.grpPrimes, A.B.realize_directSum, CSys.dirEqAdd3 (A.B.isPurerank q S).1 (A.B.isPurerank q S').1 n.pt.2]
  rfl

theorem closedEq_2 {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {t : Matrix κ ι ℤ}
    {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) (n : A.X q) :
    A.B.grpPrimes q (S.map (matZ A.F t)) n = A.B.grpPrimes q S n := by
  rw [NumFieldPrimesPlaceDegData.grpPrimes, PadicValIntENNRealTheory.PrimesPadicValIntCond.grpOverEq_8 A q h S, CSys.limEqInfCommEq h (A.B.isPurerank q S).1 n.pt.2]
  rfl

theorem actArithActionEq {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι) {T : A.M.Sub κ}
    (h : ∀ x, x ∈ T.1 ↔ (fun i => x (e i)) ∈ S.1) (n : A.X q) : A.B.grpPrimes q T n = A.B.grpPrimes q S n := by
  classical
  have act : ∀ x : ι → A.M.W, arAct A.M.W (reindexMat A.F e) x = fun k => x (e.symm k) :=
    arAct10 e.symm _ (fun k => by simp [reindexMat]) fun k i hi => by
      simp only [reindexMat, ite_eq_right_iff, one_ne_zero, imp_false]
      exact fun he => hi (by rw [← he, Equiv.symm_apply_apply])
  have eq : T = S.map (matZ A.F (reindexMat ℤ e)) := by
    rw [applyCastEq]
    refine aEqB fun x => (h x).trans ?_
    constructor
    · exact fun hx => ⟨_, hx, by simp [act]⟩
    · rintro ⟨y, hy, rfl⟩
      simpa [act] using hy
  rw [eq, closedEq_2 A q (matEqOne36 e)]

theorem valueEqZero_702 {ι : Type} [Fintype ι] [IsEmpty ι] (S : A.M.Sub ι) (n : A.X q) : A.B.grpPrimes q S n = 0 := by
  have eq : S = ⊥ := aEqB fun x => by
    rw [Subsingleton.elim x 0]
    exact ⟨fun _ => (⊥ : A.M.Sub ι).1.zero_mem, fun _ => S.1.zero_mem⟩
  rw [eq, subEqZero5]

/-- 逐步推得左端表达式等于 ∑ j, A.B.grpPrimes q (S j) n。 -/
theorem subEqSum_3 {ι : Type} [Fintype ι] (n : A.X q) (J : Type) [Fintype J] :
    ∀ S : J → A.M.Sub ι, A.B.grpPrimes q (SMS.Sub.pi S : A.M.Sub (ι × J)) n = ∑ j, A.B.grpPrimes q (S j) n := by
  refine Fintype.induction_empty_option
    (P := fun J _ => ∀ S : J → A.M.Sub ι, A.B.grpPrimes q (SMS.Sub.pi S : A.M.Sub (ι × J)) n = ∑ j, A.B.grpPrimes q (S j) n)
    ?_ ?_ ?_ J
  · intro J J' _ e ih S
    let := Fintype.ofEquiv J' e.symm
    rw [← e.sum_comp, ← ih _]
    refine actArithActionEq A q ((Equiv.refl ι).prodCongr e) _ (fun x => ?_) n
    rw [smsIff, smsIff]
    exact (e.forall_congr_right (q := fun j => (fun i => x (i, j)) ∈ (S j).1)).symm
  · exact fun S => (valueEqZero_702 A q _ n).trans Finset.sum_empty.symm
  · intro J _ ih S
    rw [Fintype.sum_option, ← ih, ← directSumSubmodsEqAdd_4]
    let e : ι ⊕ ι × J ≃ ι × Option J :=
      { toFun := Sum.elim (fun i => (i, none)) fun p => (p.1, some p.2)
        invFun := fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j)
        left_inv := by rintro (i | p) <;> rfl
        right_inv := by rintro ⟨i, _ | j⟩ <;> rfl }
    refine actArithActionEq A q e _ (fun x => ?_) n
    rw [smsIff, dirIffInl, smsIff, Option.forall]
    rfl

theorem sum69 {ι : Type} [Fintype ι] (U : ι → A.M.Sub Unit) (n : A.X q) :
    A.B.grpPrimes q (BinFm.piSp U) n = ∑ j, A.B.grpPrimes q (U j) n := by
  rw [← subEqSum_3 A q n ι U]
  refine actArithActionEq A q (Equiv.uniqueProd ι Unit) _ (fun x => ?_) n
  rw [smsIff, BinFm.iffEquiv]
  rfl

variable {A q} {k : ℕ} (E : A.B.SuppDeg k)

theorem lamEqSum_2 (hn : (A.natNeEval2 q).intE n = 0) :
    A.B.grpPrimes q (RedEmptyLeft.lam E.z E.R) n = ∑ v, (A.natNeEval2 q).b (E.z v) n := by
  rw [RedEmptyLeft.lam, sum69 A q (fun i : RedEmptyLeft.TruncCarrier E.R => (E.z i.1).step ((E.R i.1 : ℝ) - (i.2 : ℕ))),
    Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [PadicValIntENNRealTheory.PrimesIsCoprimeCond_2.ioc3 q (E.int v) hn,
    PadicValIntENNRealTheory.PrimesIsCoprimeCond_2.iocEqRange2 (E.R v) fun a => A.B.grpPrimes q ((E.z v).step a) n, Finset.sum_range]

theorem lam20 : A.B.toGsGeo.StepGen (RedEmptyLeft.lam E.z E.R) := by
  rw [RedEmptyLeft.lam, BinFm.piSp, ← Finset.inf_univ_eq_iInf]
  exact SMS.GeneratedBy.infGtPow _ fun i _ => ((E.fin i.1).2 _).comap _

/-- 以 A.B.grpPrimes q (E.sections e) n 为上界。 -/
theorem subBound_12 (hn : (A.natNeEval2 q).intE n = 0) {e : ℕ} (he : 2 * E.sumR ≤ e) :
    ∑ v, (A.natNeEval2 q).b (E.z v) n - (A.B.localReal q (RedEmptyLeft.evalNeElim (RedEmptyLeft.co E.exIsFac E.R e))
      ((⊤ : A.M.Sub (Fin e)).directSum (RedEmptyLeft.lam E.z E.R))).toReal ≤ A.B.grpPrimes q (E.sections e) n := by
  classical
  set co := RedEmptyLeft.co E.exIsFac E.R e
  set Λ := RedEmptyLeft.lam E.z E.R
  set S : A.M.Sub (Fin e ⊕ RedEmptyLeft.TruncCarrier E.R) := (⊤ : A.M.Sub (Fin e)).directSum Λ
  set t := RedEmptyLeft.evalNeElim co
  have word : A.B.toGsGeo.StepGen S :=
    SMS.GeneratedBy.dirSubmodules (SMS.GeneratedBy.top _) (lam20 E)
  have fin : A.B.localReal q t S ≠ ∞ := PadicValIntENNRealTheory.PrimesSupportMonomCond.matNe A q (A.dg.summable t S word)
  have hK : (A.natNeEval2 q).T.IsPure ((A.B.grpOver q S) ⊓ SMS.Sub.comap t ⊥) := by
    rw [← SubBigOperatorsTheory.VolumePositivity.PrimesMatrixCond_3.sms4]
    exact (A.B.isPurerank q _).1
  have law := CSys.smsBd2 t (A.B.isPurerank q S).1 hK (A.B.isPurerank q (S.map (matZ A.F t))).1
    (SubBigOperatorsTheory.VolumePositivity.PrimesMatrixCond_3.grpOverBound_5 A q t S) fin n.pt.2
  rw [← SubBigOperatorsTheory.VolumePositivity.PrimesMatrixCond_3.sms4] at law
  change A.B.grpPrimes q S n ≤ A.B.grpPrimes q _ n + A.B.grpPrimes q (S.map (matZ A.F t)) n + (A.B.localReal q t S).toReal at law
  have evalNe : S.map (matZ A.F t) = ⊤ := by
    rw [RedEmptyLeft.oneApplyEq]
    exact RedEmptyLeft.subEqTop14 _ _ (RedEmptyLeft.subEqTop12 E.toData E.cast E.one he)
  have split : Matrix.fromCols (1 : Matrix (Fin e) (Fin e) ℤ) (0 : Matrix (Fin e) (RedEmptyLeft.TruncCarrier E.R) ℤ) *
      Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co = 1 := by
    rw [Matrix.fromCols_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, add_zero]
  have cast : matZ A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co) =
      Matrix.fromRows 1 (matZ A.F co) := by
    ext (i | i) j <;> simp [matZ, Matrix.one_apply]
  have ker : S ⊓ SMS.Sub.comap (matZ A.F t) ⊥ = (E.sections e).map (matZ A.F (Matrix.fromRows (1 : Matrix (Fin e) (Fin e) ℤ) co)) := by
    rw [RedEmptyLeft.oneApplyEq, cast, RedEmptyLeft.lam7 E.toData E.cast E.one e]
    exact comapSubmodEq_55 _ _
  rw [ker, closedEq_2 A q split, evalNe, subEqZero4 A q hn, add_zero] at law
  rw [directSumSubmodsEqAdd_4, subEqZero4 A q hn, zero_add, lamEqSum_2 E hn] at law
  linarith

end PrimesIntegralEqCond_6

open PrimesIntegralEqCond_6 in
/-- 用多项式估计证明条件 PrimesIntegralEqCond_6。 -/
theorem logLogNonneg : PrimesIntegralEqCond_6 := by
  intro A k E q n hn
  have hL : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
  have hneg : ∀ v, -A.logAux_2 q n (E.z v) = -A.D (E.z v) + Real.log q * (A.natNeEval2 q).b (E.z v) n := fun v => by
    rw [SmMask.logAux_2]
    ring
  simp only [hneg, Finset.sum_add_distrib, ← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos E.sumR with hR | hR
  · have hValueEqZero_16 : ∀ v, E.R v = 0 := fun v =>
      Nat.eq_zero_of_le_zero (hR ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ v))
    have hD : ∀ v, A.D (E.z v) = 0 := fun v => by
      have := SubBigOperatorsTheory.DegLamCond.iocEq_5 A (E.z v) (E.int v)
      rw [hValueEqZero_16 v] at this
      simpa using this
    have hb : ∀ v, (A.natNeEval2 q).b (E.z v) n = 0 := fun v => by
      have := PadicValIntENNRealTheory.PrimesIsCoprimeCond_2.ioc3 q (E.int v) hn
      rw [hValueEqZero_16 v] at this
      simpa using this
    simp only [hD, hb, neg_zero, Finset.sum_const_zero, mul_zero, add_zero, hR, Nat.cast_zero]
    rw [degLog, hR, mul_zero, SubBigOperatorsTheory.DegLamCond.degEqZero3, valueEqZero_702 A q]
    simp
  · have gam := SubBigOperatorsTheory.arithmeticAllDegreesForm_18 A E (2 * E.sumR) {q} hR (by omega)
    rw [Finset.sum_singleton] at gam
    have twist := subBound_12 E hn (le_refl (2 * E.sumR))
    have diffExp := PadicValIntENNRealTheory.LogDegCond_2.logNonneg_19 E.H E.sumR hR
    have hsq : 0 ≤ (E.sumR : ℝ) ^ 2 := sq_nonneg _
    have facBd := mul_nonneg hsq diffExp
    have domDeg := mul_le_mul_of_nonneg_left twist hL
    rw [degLog]
    nlinarith

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end
end

/- P.M95430 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory

theorem iocIntegrable_2 : PrimesLogCond_4 :=
  imageSubsetLhs (partToReal (arithmeticAllDegreesForm_41 SubBigOperatorsTheory.subEqGrpOver) matrixSubmodSystem) SubBigOperatorsTheory.arithmeticAllDegreesForm_27
      iocIntegrable

theorem intFinDivFin : LogCond_7 :=
  mapNatCastMapIntCast (intFin (divFin (arithmeticAllDegreesForm_42 SubBigOperatorsTheory.subEqGrpOver) finTransEq)
    (arithmeticAllDegreesForm_35 SubBigOperatorsTheory.subEqGrpOver) iocIntegrable) SubBigOperatorsTheory.arithmeticAllDegreesForm_27

theorem iocIntegrableFinLab : PrimesLogCond_5 := kposSupportMonom iocIntegrable_2 (finLab finDet)

theorem iocIntegrableHsSub : PrimesStepCond := toRealZero iocIntegrable_2 (hsSub matrixDet_13)

end Arithmetic.AllDegreesForm.ColumnAxioms.PadicValIntENNRealTheory
end

/- P.M39612 -/
section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

theorem frobBGtSubAnti : NumFieldCond_14 :=
  frobBGt basisFinrankCharPrime (cardCond_21 degLogStep logLogNonneg
    (logMulNonneg matrixMatrix_7 matrixCond_33) (logInsert matrixMatrix_7) finAux_8
    (subNeZeroLog subAnti relGrpOver_8 subStep isEmptyOrNonemptyIsEmptyElim_2 mulOneStep finAux_8)
        valueNonnegUnit_2)

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end

/- P.M86846 -/
section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA

/-- 由 finishAux 推出 SchemeBranchSmoothCurveIntegralData。 -/
theorem evalEqPow : SchemeBranchSmoothCurveIntegralData where
  finishAux := monoAnd
  arithmeticAllDegreesForm_7 := logNonnegMulBound
  transfer := oneBoundBddDegree
  finishAux_9 := sumBound_35
  finishAux_4 := contMatrix
  finishAux_3 := arithmeticCont
  finishAux_6 := arithmeticPos_3
  finishAux_10 := isProbabilityMeasureUnfold
  finishAux_12 := hyHR
  finishAux_15 := hgoodHterm
  finishAux_8 := bGtRed
  finishAux_11 := topBot_6
  finishAux_2 := arithmeticRep
  finishAux_17 := locFix
  heightTransferHlocMon := subgroupEquivArith
  finishAux_7 := haBGt
  midpoint := leTransSubNonneg
  finishAux_5 := hZMatrixCond
  finishAux_13 := triDistTriangle
  finishAux_14 := hzDivLeIff
  finishAux_16 := bGtCont

/-- 化简后得到条件 BirationalData。 -/
theorem filter2 : BirationalData where
  finish := repLoc
  liouvilleAux_54 := aevalIffMono
  liouvilleAux_50 := transferFinish
  liouvilleAux_65 := housePoint
  liouvilleAux_70 := cardCond_10
  liouvilleAux_47 := finishHlift
  liouvilleAux_53 := basisFinrank_2
  codeEquivFin := mvPolyHo
  liouvilleAux_68 := matrixMulApply_4
  swapAt := isUnitCastMul
  liouvilleAux_58 := pointOrder
  hflatCharZero := topBot_8
  liouvilleAux_66 := topBot_11
  liouvilleAux_69 := houseMove_2
  liouvilleAux_31 := lawClose
  hMap_30 := housePoint_2
  liouvilleAux_64 := houseMove
  liouvilleAux_51 := sumBoundUnfold
  liouvilleAux_55 := houseBasic
  liouvilleAux_61 := leTransSize
  liouvilleAux_46 := valueNonnegLeTrans
  liouvilleAux_62 := sizeCastNonneg
  liouvilleAux_60 := sizeAux_8
  liouvilleAux_56 := hcardPowBound
  arithmeticCond := transferAux
  liouvilleAux_2 := transferPoint
  liouvilleAux_6 := depInt
  liouvilleAux_26 := hzeroHrows
  liouvilleAux_9 := depMatrixDep
  liouvilleAux_5 := submodCard_6
  liouvilleAux_3 := hyHi
  liouvilleAux_13 := varArithHComp
  liouvilleAux_45 := hsizeHcard_2
  liouvilleAux_29 := fibreHframe
  liouvilleAux_17 := varArithVar
  liouvilleAux_67 := transferArith
  exMatDiagonal := hsizeHcard
  upperBound := hdistLog
  linearIndependentFintypeCardLe := hxSub
  liouvilleAux := depAux_33
  liouvilleAux_38 := depDepEq_2
  liouvilleAux_4 := depPderivGt
  liouvilleAux_12 := depInjective
  liouvilleAux_41 := varArithDep_6
  pointRep := varArithDep_2
  liouvilleAux_14 := depHshape
  liouvilleAux_15 := depLoc
  liouvilleAux_11 := varArithDep_4
  denDom := midpointGram
  liouvilleAux_16 := varArithLattice
  liouvilleAux_40 := depUnfold
  liouvilleAux_42 := depOneLt
  liouvilleAux_36 := depHComp
  liouvilleAux_34 := varArithDep_3
  liouvilleAux_39 := depLeTrans
  liouvilleAux_37 := varArithDep
  liouvilleAux_32 := hframeDep
  liouvilleAux_19 := depMvPoly
  liouvilleAux_33 := varArithDep_7
  liouvilleAux_22 := hKDep
  liouvilleAux_20 := depVar
  liouvilleAux_35 := varArithDep_9
  liouvilleAux_8 := boxOps
  liouvilleAux_7 := depSubgroupEquiv
  liouvilleAux_10 := fixDep
  liouvilleAux_21 := depMatrix_3
  corner := depMatrix_2
  liouvilleAux_23 := depBGt
  liouvilleAux_27 := varArithDep_5
  congruence := varArithDep_8
  liouville := cornerDep
  reduction := varHouse
  liouvilleAux_28 := cardLtOfLtOfLe
  othersAux := oneLtOnePos
  liouvilleAux_24 := hshapeEquivFin
  liouvilleAux_25 := depZMod
  liouvilleAux_43 := congruenceLiouville
  liouvilleAux_52 := transLeArith
  liouvilleAux_18 := depthSize_2
  liouvilleAux_30 := hQPowLePowLeft
  liouvilleAux_57 := hcardPar
  liouvilleAux_63 := dsimpPar
  liouvilleAux_49 := hcountPar
  liouvilleAux_48 := hcardPar_2
  liouvilleAux_59 := parAux_8

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BddDegA
end

/- P.M28988 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
open Arithmetic.AllDegreesForm.ColumnAxioms

theorem goodKeyHSClosed : PrimesIntegralEqCond_2 :=
  hyLeMaxLeft (hyLeRfl valuationCondVal (goodKey valuationCondVal) hyLeRfl_2) SummableNeTopOfTsumNeTopTheory.hSClosed

theorem boxAux_18 (box : LogLog) : PrimesIntegralEqCond_4 := logLogNatCastNonneg box goodKeyHSClosed

theorem submodHN : PrimesSupportMonomCond_2 := submodHN_2 goodKeyHSClosed

end Arithmetic.AllDegreesForm.ColumnAxioms.ConvIndexTheory
end

/- P.M72686 -/
section
namespace Arithmetic.AllDegreesForm.ColumnAxioms
open Arithmetic.AllDegreesForm.GaussianGeometryMethod

/-- 合并盒子估计的两个分支，得到统一界。 -/
theorem mes4 : LogLog :=
  Box.sumRed
    (Box.finSumLeTsum
      (ConvIndexTheory.hyLeRfl ConvIndexTheory.valuationCondVal (ConvIndexTheory.goodKey ConvIndexTheory.valuationCondVal) ConvIndexTheory.hyLeRfl_2)
      SummableNeTopOfTsumNeTopTheory.subCond_2 (Box.hyHz ConvIndexTheory.hyLeRfl_2) (Box.goodStep ConvIndexTheory.valuationCondVal))
    (Box.primesCastNonneg
      (Box.boundSumLeSum (Box.stepSupportMonom (Box.goodStep ConvIndexTheory.valuationCondVal))
        (Box.hyHz ConvIndexTheory.hyLeRfl_2)))

/-- 将盒子界与各项局部和的估计合成为高度转移所需的条件。 -/
theorem measureBox : ModelCondCond_3 :=
  boxSums mes4 (partsHU ⟨SummableNeTopOfTsumNeTopTheory.subCond_2, SummableNeTopOfTsumNeTopTheory.finSummable, Box.supBelow⟩) stepNegNonneg
    derivationDerivationEq polynomialLog hnPolyLog logPoly (ConvIndexTheory.boxAux_18 mes4)
    SummableNeTopOfTsumNeTopTheory.finSummableHSClosed SummableNeTopOfTsumNeTopTheory.subBound_26 arithmeticAux_122 ConvIndexTheory.submodHN CMS.constantFamilyComparisonConstant_4 unfoldSumAddDistrib
    CMS.assembleSupFinSummable SubBigOperatorsTheory.arithmeticAllDegreesForm_32 SubBigOperatorsTheory.finAux_9 SubBigOperatorsTheory.injInjective_4 PadicValIntENNRealTheory.intFinDivFin
    PadicValIntENNRealTheory.iocIntegrableFinLab PadicValIntENNRealTheory.iocIntegrableHsSub

end Arithmetic.AllDegreesForm.ColumnAxioms
end

/- P.M30189 -/
section
namespace Arithmetic.AllDegreesForm.BoundedDegree
open APF

/-- 把素数提升、盒子测度和剩余模的估计代入高度转移定理，验证斜率估计所需的阈值。 -/
theorem slopeBound : SlopeReduction.SlopeEstimate := fun F _ _ T s m J hyp one hJA =>
  GaussianGeometryMethod.BddDegA.transferHeightTransfer (resRed_2 (G.nonempty_binaryGaussianModel.elim nonempbinModel))
      GaussianGeometryMethod.BddDegA.frobBGtSubAnti
    ColumnAxioms.measureBox
    (primeLift arithmeticAllDegreesForm_13 linearMapCharpolyMonic) finrankFinrankPos_4 dualValue
        (arithmeticAllDegreesForm_16 ModuleRealization.arithmeticAllDegreesForm_15)
    GaussianGeometryMethod.BddDegA.evalEqPow GaussianGeometryMethod.BddDegA.filter2 F T s m J hyp one
        (by rwa [GaussianGeometryMethod.BddDegA.logFinrank_9, add_comm])

/-- 将斜率估计用于三次型，再展开误差项，使根判别式的对数与域次数项分列。 -/
theorem inequalityFixedDegree : InequalityFixedDegree := fun t F _ _ x h₀ h₁ => by
  have := SlopeReduction.abcOfSlope slopeBound t F x h₀ h₁
  rwa [SlopeReduction.exLogCard, add_comm _ (logRootDiscr F)] at this

end Arithmetic.AllDegreesForm.BoundedDegree
end

namespace w439130.w906888
open Arithmetic.AllDegreesForm

/-- 原项目的斜率推论入口。给定高斯几何估计，三次型特化给出根基系数。 -/
theorem v033979.w205976 (slope : SlopeReduction.SlopeEstimate) (t : ℕ) :
    SlopeReduction.HeightBound (1 / (t + 1)) (2 ^ (2 ^ 13 * (t + 2)))
      (AbcStatement.tower 2 (2 ^ 16 * (t + 2))) :=
  SlopeReduction.abcOfSlope slope t

/-- 原项目的无条件输入，可与前一条斜率推论直接组合。 -/
theorem v992012.w282740 : SlopeReduction.SlopeEstimate :=
  BoundedDegree.slopeBound

/-- 兼容原项目的数域判别式不等式名称。 -/
theorem v992012.w737428 : BoundedDegree.InequalityFixedDegree :=
  BoundedDegree.inequalityFixedDegree

end w439130.w906888
