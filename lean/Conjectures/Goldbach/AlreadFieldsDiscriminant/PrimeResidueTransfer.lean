import Conjectures.Goldbach.AlreadFieldsDiscriminant.UltralimitSequences3
import Conjectures.Goldbach.AlreadFieldsDiscriminant.NullSpaceVanishing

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

/- P.M44110 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
namespace Arithmetic.E.InlH
/-- 要求SubmFamCond_4。 -/
def HeightTransferCond_32 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmFamCond_4
/-- 要求SubmFamCond_3。 -/
def HeightTransferCond_38 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmFamCond_3
/-- 要求SubmMatrixCond_8。 -/
def HeightTransferCond_29 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmMatrixCond_8
/-- 要求HtTransferA。 -/
def HeightTransferCond_36 : Prop := SubmCondZSubm → MaxCondCardCondCond → HtTransferA
/-- 要求SubmPrimesCond_2。 -/
def HeightTransferCond_28 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmPrimesCond_2
/-- 要求PrimesSubmCond。 -/
def HeightTransferCond_31 : Prop := SubmCondZSubm → MaxCondCardCondCond → PrimesSubmCond
/-- 要求ArithInlCondCond。 -/
def HeightTransferCond_35 : Prop := SubmCondZSubm → MaxCondCardCondCond → ArithInlCondCond
/-- 要求ArithInlCondCond_3。 -/
def HeightTransferCond_51 : Prop := SubmCondZSubm → MaxCondCardCondCond → ArithInlCondCond_3
/-- 要求SubmSizesCond_2。 -/
def HeightTransferCond_42 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmPrimesCond_2 → ArithInlCondCond_3 → SubmSizesCond_2
/-- 要求SubmSizesCond。 -/
def HeightTransferCond_30 : Prop := SubmCondZSubm → MaxCondCardCondCond → HtTransferA → SubmPrimesCond_2 → ArithInlCondCond_3 → SubmSizesCond_2 → SubmSizesCond
/-- 要求SubmCond_23。 -/
def SubmCondCond_17 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmCond_23
/-- 要求SubmCond_37。 -/
def SubmCondCond_20 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmCond_37
/-- 要求SubmLocCond_7。 -/
def SubmCondCond_31 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmLocCond_7
/-- 要求该结论。 -/
def HeightTransferCond_46 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmLocCond_7 → SubmSubgroupEquivCond_6
/-- 要求SubmCond_33。 -/
def HeightTransferCond_44 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmCond_33
/-- 要求SubmDistCond_2。 -/
def HeightTransferCond_37 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmDistCond_2
/-- 要求SubmDistCond_3。 -/
def HeightTransferCond_40 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmDistCond_3
/-- 要求SubmPrimesCond_3。 -/
def HeightTransferCond_49 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmPrimesCond_3
/-- 要求SubmCond_34。 -/
def HeightTransferCond_47 : Prop := SubmCondZSubm → MaxCondCardCondCond → HtTransferA → SubmCond_34
/-- 要求SubmMCond_2。 -/
def HeightTransferCond_48 : Prop := SubmCondZSubm → MaxCondCardCondCond → HtTransferA → SubmMCond_2
/-- 要求SubmCond_44。 -/
def SubmCondCond_26 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmCond_37 → SubmCond_44
/-- 要求SubmRangeCond。 -/
def HeightTransferCond_41 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmRangeCond
/-- 要求SubmExpCond_2。 -/
def HeightTransferCond_39 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmExpCond_2
/-- 要求SubmExpCond_4。 -/
def HeightTransferCond_43 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmExpCond_4
/-- 要求SubmCond_45。 -/
def HeightTransferCond_45 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmCond_34 → SubmCond_45
/-- 要求SubmCond_31。 -/
def HeightTransferCond_34 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmCond_31
/-- 要求SubmMCond_3。 -/
def HeightTransferCond_33 : Prop := SubmCondZSubm → MaxCondCardCondCond → HtTransferA → PrimesSubmCond → SubmMCond_2 → SubmMCond_3
/-- 要求SubmMCond_4。 -/
def SubmMCondSubm : Prop := SubmCondZSubm → MaxCondCardCondCond → PrimesSubmCond → SubmMCond_4
/-- 要求SubmCond_43。 -/
def SubmCondSubmCond : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmCond_43
/-- 要求SubmPrimesCond_4。 -/
def SubmMCondCond_2 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmPrimesCond_4
/-- 要求SubmMCond。 -/
def SubmMCondCond : Prop := SubmCondZSubm → MaxCondCardCondCond → SubmMCond_3 → SubmMCond_4 → SubmMCond
/-- 要求该结论。 -/
def ArithInlCondCond_7 : Prop := SubmCondZSubm → MaxCondCardCondCond → SubgroupEquivSupportMonomial
/-- 要求该结论。 -/
def ArithInlCondCond_6 : Prop := SubmCondZSubm → MaxCondCardCondCond → SupportMonomialCond_4
/-- 要求该结论。 -/
def ArithInlCondCond_4 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmContainsSpecialLinear_4
/-- 要求该结论。 -/
def ArithInlCondCond_5 : Prop := SubmCondZSubm → MaxCondCardCondCond → HeightTransferSubmCond → SubmContainsSpecialLinear_3
end Arithmetic.E.InlH
end

/- P.M83151 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.PowSqLe
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
/-- 清分母后证明指数的上界。 -/
theorem expLeCard2 {n : ℕ} {σ : Type} [Fintype σ] (J t memOfValuationLeOne : ℝ) (z : σ → ℝ)
    (hJA : 20 ≤ J) (diffExp : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t) (hValueNonneg_30 : memOfValuationLeOne = 11 * t)
    (hz : ∀ α, t ^ 2 ≤ z α) (hcard : (Fintype.card σ : ℝ) ≤ J) :
    ∑ α, 2 * Real.exp (n * memOfValuationLeOne - z α) ≤ J⁻¹ := by
  have hJ0Aux : 0 < J := by linarith
  have hLog9 : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ht0Aux : 0 ≤ t := by linarith
  have h3 : 3 * Real.log J = Real.log (J ^ 3) := by rw [Real.log_pow]; norm_num
  have hw : Real.exp (-(3 * Real.log J)) = (J ^ 3)⁻¹ := by
    rw [Real.exp_neg, h3, Real.exp_log (by positivity)]
  have htermA : ∀ α, 2 * Real.exp (n * memOfValuationLeOne - z α) ≤ 2 * (J ^ 3)⁻¹ := by
    intro α
    rw [← hw]
    have h1 : (n : ℝ) * memOfValuationLeOne - z α ≤ -(3 * Real.log J) := by
      rw [hValueNonneg_30]
      have := hz α
      nlinarith [mul_nonneg ht0Aux (sub_nonneg.2 ht)]
    have := Real.exp_le_exp.mpr h1
    linarith
  have hc0 : (0 : ℝ) ≤ 2 * (J ^ 3)⁻¹ := by positivity
  calc ∑ α, 2 * Real.exp (n * memOfValuationLeOne - z α) ≤ ∑ _α : σ, 2 * (J ^ 3)⁻¹ :=
        Finset.sum_le_sum fun α _ => htermA α
    _ = (Fintype.card σ : ℝ) * (2 * (J ^ 3)⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ J * (2 * (J ^ 3)⁻¹) := mul_le_mul_of_nonneg_right hcard hc0
    _ = 2 / J * J⁻¹ := by field_simp <;> ring
    _ ≤ 1 * J⁻¹ := by
        have : 2 / J ≤ 1 := by rw [div_le_one hJ0Aux]; linarith
        exact mul_le_mul_of_nonneg_right this (inv_nonneg.2 hJ0Aux.le)
    _ = J⁻¹ := one_mul _
/-- 由线性关系推出该结论。 -/
theorem hclosureHcard_2 (hR : HeightTransferSubmCond) : SubmContainsSpecialLinear_4 := by
  obtain ⟨hclosureCore, -⟩ := hR
  intro A d n S σ _ _ b C J t Z z π hN hB hC hz hcard
  have h := hclosureCore S Z z π hC
  have hs := expLeCard2 (n := n) J t S.memOfValuationLeOne z hB.powBd9 hB.logBd7 hB.hLe_6.2.1 hN.memOfValuationLeOne hz hcard
  unfold GradedFam PrimesPmin.EvalGtNcard at h ⊢
  obtain ⟨B, hBc, hq⟩ := h
  refine ⟨B, hBc, fun P hP logHt8 => ?_⟩
  obtain ⟨E, hE1, hE2Core⟩ := hq P hP logHt8
  exact ⟨E, hE1, hE2Core.trans (by linarith)⟩
/-- 由hR推出ArithInlCondCond_4。 -/
theorem hclosureHcard : ArithInlCondCond_4 := fun _ _ hR => hclosureHcard_2 hR
/-- 用反证法证明幂的上界。 -/
theorem tol (J : ℝ) (hJA : 64 ≤ J) :
    J⁻¹ ^ 4 + J ^ (-1 / 2 : ℝ) ≤ J ^ (-1 / 3 : ℝ) ∧ 2 * J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by
  have hJ0Aux : 0 < J := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = J ^ (-1 / 6 : ℝ) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := hs ▸ Real.rpow_nonneg hJ0Aux.le _
  have hpowA : ∀ k : ℕ, s ^ k = J ^ (-1 / 6 * (k : ℝ)) := by
    intro k; rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux.le]
  have h6Aux : s ^ 6 = J⁻¹ := by
    rw [hpowA, show (-1 / 6 * ((6 : ℕ) : ℝ)) = -1 by norm_num, Real.rpow_neg_one]
  have h2 : s ^ 2 = J ^ (-1 / 3 : ℝ) := by
    rw [hpowA, show (-1 / 6 * ((2 : ℕ) : ℝ)) = -1 / 3 by norm_num]
  have h3 : s ^ 3 = J ^ (-1 / 2 : ℝ) := by
    rw [hpowA, show (-1 / 6 * ((3 : ℕ) : ℝ)) = -1 / 2 by norm_num]
  have hJi : J⁻¹ ≤ 1 / 64 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) hJA
  have hExpBd9 : s ≤ 1 / 2 := by
    by_contra h
    push_neg at h
    have : (1 / 2 : ℝ) ^ 6 < s ^ 6 := by gcongr
    rw [h6Aux] at this
    norm_num at this
    linarith
  have zModCastHom_3 : J⁻¹ ^ 4 = s ^ 2 * s ^ 22 := by rw [← h6Aux, ← pow_mul, ← pow_add]
  have memComplSingletonIff_2 : s ^ 22 ≤ 1 / 2 := (pow_le_of_le_one hs0 (by linarith) (by norm_num)).trans hExpBd9
  rw [← h2, ← h3, zModCastHom_3]
  have hs2Core : 0 ≤ s ^ 2 := by positivity
  constructor
  · have e : s ^ 3 = s ^ 2 * s := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left memComplSingletonIff_2 hs2Core, mul_le_mul_of_nonneg_left hExpBd9 hs2Core]
  · nlinarith [mul_le_mul_of_nonneg_left hExpBd9 hs0]
/-- 整理多项式得htKCore恒等式。 -/
theorem cardEq_129 {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n) {σ : Type} [Fintype σ]
    [DecidableEq σ]
    (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    htKCore S z a = (1 + S.hL) * ∑ α, eNNRealLeMetric n S.κ (fun j => a (α, j)) * z α + S.reprAux * ∑ x, (a x : ℝ) +
      Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) := by
  unfold htKCore
  congr 1
  simp only [Ultralimits.eNNRealLeMetric, Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
/-- 整理多项式得和式恒等式。 -/
theorem eNNRealEq_2 {n : ℕ} {σ : Type} [Fintype σ] (κ : ℝ) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    ∑ α, eNNRealLeMetric n κ (fun j => a (α, j)) * z α = ∑ x : σ × Fin n,
        (a x : ℝ) * (((x.2 : ℕ) + 1) * κ * z x.1) := by
  simp only [Ultralimits.eNNRealLeMetric, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1600000 in
/-- 清分母后证明该结论。 -/
theorem hcardCastNonneg (hW : MaxCondCardCondCond) (hR : HeightTransferSubmCond) : SubmContainsSpecialLinear_3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hNS⟩ := hW
  obtain ⟨-, -, -, -, -, -, -, -, hBoundedDegreeMemUniv, -, symplecticGroupAux_18, -⟩ := hR
  intro A d n S σ _ _ b C J t Z z π a hN hB hz hπ hcard ha
  obtain ⟨-, htrAux, hCardEqBy⟩ := hNS S b C J t hN hB
  have hn0Aux : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hTol := hB.hLe_6.2.1
  have hLog12 : 20 ≤ t := by linarith
  have ht1Aux : 1 ≤ t := by linarith
  have ht0Aux : 0 ≤ t := by linarith
  have hnt : (n : ℝ) ≤ t := by linarith
  have hb20 : 20 ≤ b := hB.hBBd2
  have hJpow : t ^ (10 * (b + 30)) ≤ J := hB.hPowLeJ_3
  have htJ : t ^ 2 ≤ J := (pow_le_pow_right₀ ht1Aux (by omega)).trans hJpow
  have hJBound_4 : 400 ≤ J := by nlinarith
  have hJ0Aux : 0 < J := by linarith
  have ha0 : 0 ≤ ∑ x, (a x : ℝ) := Finset.sum_nonneg fun x _ => (a x).2
  have hax : ∀ x, (a x : ℝ) ≤ t ^ 3 := fun x =>
    (Finset.single_le_sum (f := fun y => (a y : ℝ)) (fun y _ => (a y).2)
        (Finset.mem_univ x)).trans ha
  have hK : (Fintype.card (σ × Fin n) : ℝ) ≤ t ^ 7 := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; exact hcard
  have hK0 : (0 : ℝ) ≤ Fintype.card (σ × Fin n) := Nat.cast_nonneg _
  have hTranscendentalDistinct_2 : (0 : ℝ) ≤ t ^ b := by positivity
  have hL1Aux : t ^ b ≤ (S.lam : ℝ) := by rw [hN.lam]; exact Nat.le_ceil _
  have hL2 : (S.lam : ℝ) ≤ t ^ b + 1 := by rw [hN.lam]; exact (Nat.ceil_lt_add_one hTranscendentalDistinct_2).le
  have hL0Aux : (0 : ℝ) ≤ S.lam := S.lam.2
  have hPowEqOneLePow_36 : 1 ≤ t ^ b := one_le_pow₀ ht1Aux
  obtain ⟨hTol_4, hTol_3⟩ := tol J (by linarith)
  have hp0 : 0 ≤ J ^ (-1 / 3 : ℝ) := Real.rpow_nonneg hJ0Aux.le _
  have listHeightLog : 0 ≤ J ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hJ0Aux.le _
  have hπ' : max π 0 ≤ J ^ (-1 / 2 : ℝ) := max_le hπ listHeightLog
  have hz' : ∀ α, z α ∈ S.sizes ∧ SizedCore (Z α) (z α) (max π 0) := fun α =>
    ⟨(hz α).1, (hz α).2.1, (hz α).2.2.trans (le_max_left _ _)⟩
  have hq0Aux : 0 ≤ S.realAux_14 + max π 0 + J ^ (-1 / 3 : ℝ) := by
    have := hN.realAux_14.1; have := le_max_right π 0; linarith
  have hq1Aux : S.realAux_14 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 2 * J ^ (-1 / 3 : ℝ) := by
    have := hN.realAux_14.2; linarith
  have coeffAux_59 : S.realAux_14 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by linarith
  have hρ := hN.naturalAux_4
  have hr : ∀ x, ⌈(a x : ℝ) * S.naturalAux_4⌉₊ + 1 ≤ ⌈t ^ 3 * (S.naturalAux_4 : ℝ)⌉₊ + 1 := fun x =>
    Nat.add_le_add_right (Nat.ceil_mono (mul_le_mul_of_nonneg_right (hax x) (Nat.cast_nonneg _))) 1
  have hrR : ((⌈t ^ 3 * (S.naturalAux_4 : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ t ^ (b + 8) + 2 := by
    have h1 := Nat.ceil_lt_add_one (mul_nonneg (pow_nonneg ht0Aux 3) (Nat.cast_nonneg S.naturalAux_4))
    have h2 : t ^ 3 * (S.naturalAux_4 : ℝ) ≤ t ^ (b + 8) := by
      calc t ^ 3 * (S.naturalAux_4 : ℝ) ≤ t ^ 3 * t ^ (b + 5) := mul_le_mul_of_nonneg_left hρ (by positivity)
        _ = t ^ (b + 8) := by ring
    push_cast
    linarith
  have hKr : (((Fintype.card (σ × Fin n)) * (⌈t ^ 3 * (S.naturalAux_4 : ℝ)⌉₊ + 1) : ℕ) : ℝ) ≤
      t ^ (b + 16) := by
    rw [Nat.cast_mul]
    have h1 : (Fintype.card (σ × Fin n) : ℝ) * ((⌈t ^ 3 * (S.naturalAux_4 : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤
        t ^ 7 * (t ^ (b + 8) + 2) :=
      mul_le_mul hK hrR (Nat.cast_nonneg _) (by positivity)
    have e1 : t ^ 7 * (t ^ (b + 8) + 2) = t ^ (b + 15) + 2 * t ^ 7 := by ring
    have e2 : t ^ (b + 16) = t * t ^ (b + 15) := by ring
    have h7 : t ^ 7 ≤ t ^ (b + 15) := pow_le_pow_right₀ ht1Aux (by omega)
    have hpos : 0 ≤ t ^ (b + 15) := by positivity
    nlinarith
  have h4 : (t ^ (b + 16)) ^ 4 ≤ J := by
    calc (t ^ (b + 16)) ^ 4 = t ^ (4 * b + 64) := by ring
      _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ ht1Aux (by omega)
      _ ≤ J := hJpow
  have htbAux : t ^ (b + 16) ≤ J ^ (1 / 4 : ℝ) := by
    calc t ^ (b + 16) = ((t ^ (b + 16)) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ :=
          (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
      _ ≤ J ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by positivity)
      _ = J ^ (1 / 4 : ℝ) := by norm_num
  have isLtAux_6 : Fintype.card (σ × Fin n) * (⌈t ^ 3 * (S.naturalAux_4 : ℝ)⌉₊ + 1) ≤ S.ratFuncSubmodule := by
    rw [hN.ratFuncSubmodule]; exact Nat.le_floor (hKr.trans htbAux)
  have hByEq_26 : (S.ratFuncSubmodule : ℝ) ^ 2 ≤ J := by
    have h1 : (S.ratFuncSubmodule : ℝ) ≤ J ^ (1 / 4 : ℝ) := by
      rw [hN.ratFuncSubmodule]; exact Nat.floor_le (Real.rpow_nonneg hJ0Aux.le _)
    have h2 : (J ^ (1 / 4 : ℝ)) ^ 4 = J := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux.le]; norm_num
    have h3 : (1 : ℝ) ≤ S.ratFuncSubmodule := by exact_mod_cast S.one_le
    calc (S.ratFuncSubmodule : ℝ) ^ 2 ≤ (S.ratFuncSubmodule : ℝ) ^ 4 := pow_le_pow_right₀ h3 (by norm_num)
      _ ≤ (J ^ (1 / 4 : ℝ)) ^ 4 := pow_le_pow_left₀ (by linarith) h1 4
      _ = J := h2
  obtain ⟨y, onePtD, hCardEq_16, hD, hunitAux_4⟩ := hBoundedDegreeMemUniv S Z z (max π 0) (J ^ (-1 / 3 : ℝ)) a _ hz' hr isLtAux_6 coeffAux_59
  have hLogEqMulNonneg_2 : S.hL = 3 / √t := hN.hL
  have hsq : 3 ≤ √t := Real.le_sqrt_of_sq_le (by nlinarith)
  have hSqrtEqMulNonneg : 0 < √t := by linarith
  have h3s : 3 / √t ≤ 1 := (div_le_one hSqrtEqMulNonneg).2 hsq
  have hTol_2 : 0 ≤ 3 / √t := by positivity
  have hValueNonneg_22 := S.hValueNonneg_3
  have hκ : S.κ ≤ 2 / 5 * (S.lam : ℝ) ^ 2 := hN.zilberHeights.2.1.trans hN.zilberHeights.2.2.2
  set L : ℝ := (S.lam : ℝ) with hLdef
  set M : ℝ := ∑ α, eNNRealLeMetric n S.κ (fun j => a (α, j)) * z α with hMdefA
  have hsplit := cardEq_129 S z a
  rw [← hMdefA, hLogEqMulNonneg_2] at hsplit
  have hX : t ^ 26 ≤ L ^ 2 / t ^ 14 := by
    rw [le_div_iff₀ (by positivity)]
    calc t ^ 26 * t ^ 14 = (t ^ 20) ^ 2 := by ring
      _ ≤ (t ^ b) ^ 2 := pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ ht1Aux hb20) 2
      _ ≤ L ^ 2 := pow_le_pow_left₀ hTranscendentalDistinct_2 hL1Aux 2
  have hALeL : S.reprAux * ∑ x, (a x : ℝ) ≤ L ^ 2 / t ^ 14 * J := by
    calc S.reprAux * ∑ x, (a x : ℝ) ≤ L ^ 2 * J / t ^ 17 * t ^ 3 :=
          mul_le_mul hN.reprAux.2 ha ha0 (by positivity)
      _ = L ^ 2 / t ^ 14 * J := by field_simp <;> ring
  have hc : (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) ≤ 2 * t ^ 9 * J := by
    have h1 : 2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ 2 * t ^ 2 * J := by
      have hR0Aux : (0 : ℝ) ≤ (S.ratFuncSubmodule : ℝ) ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hN.c₀ hR0Aux
      have := mul_le_mul_of_nonneg_left hByEq_26 (sq_nonneg t)
      linarith
    calc (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2)
        ≤ (Fintype.card (σ × Fin n) : ℝ) * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_left h1 hK0
      _ ≤ t ^ 7 * (2 * t ^ 2 * J) := mul_le_mul_of_nonneg_right hK (by positivity)
      _ = 2 * t ^ 9 * J := by ring
  have finsuppSingle_53 : S.reprAux * ∑ x, (a x : ℝ) + (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2)
      ≤ L ^ 2 * J / t ^ 13 := by
    have e : L ^ 2 * J / t ^ 13 = L ^ 2 / t ^ 14 * t * J := by field_simp <;> ring
    rw [e]
    have h9Aux : t ^ 9 ≤ t ^ 26 := pow_le_pow_right₀ ht1Aux (by norm_num)
    have hClosedBallMembership : 0 ≤ L ^ 2 / t ^ 14 := by positivity
    have : 2 * t ^ 9 ≤ L ^ 2 / t ^ 14 * (t - 1) := by
      have hA : t ^ 26 * 19 ≤ t ^ 26 * (t - 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hB' := mul_le_mul_of_nonneg_right hX (by linarith : (0 : ℝ) ≤ t - 1)
      have : (0 : ℝ) ≤ t ^ 9 := by positivity
      linarith
    have hJLeIsRing := mul_le_mul_of_nonneg_right this hJ0Aux.le
    have e2 : L ^ 2 / t ^ 14 * (t - 1) * J = L ^ 2 / t ^ 14 * t * J - L ^ 2 / t ^ 14 * J := by ring
    have e3A : 2 * t ^ 9 * J = 2 * t ^ 9 * J := rfl
    linarith
  have hPowEqBy_229 : htKCore S z a ≤ (1 + 3 / √t) * M + L ^ 2 * J / t ^ 13 := by
    rw [hsplit]; linarith
  have hMb : M ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
    rw [hMdefA, eNNRealEq_2]
    have htermA : ∀ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * S.κ * z x.1) ≤
        (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by
      intro x
      have hj : ((x.2 : ℕ) : ℝ) + 1 ≤ t := by
        have : (x.2 : ℕ) + 1 ≤ n := x.2.isLt
        have : (((x.2 : ℕ) + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at this; linarith
      have hzx := hN.sizes _ (hz x.1).1
      have hz0Aux : 0 ≤ z x.1 := (sq_nonneg t).trans hzx.1
      apply mul_le_mul_of_nonneg_left _ (a x).2
      apply mul_le_mul _ hzx.2 hz0Aux (by positivity)
      exact mul_le_mul hj hκ hValueNonneg_22 ht0Aux
    calc ∑ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * S.κ * z x.1)
        ≤ ∑ x : σ × Fin n, (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) :=
            Finset.sum_le_sum fun x _ => htermA x
      _ = (∑ x, (a x : ℝ)) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by rw [Finset.sum_mul]
      _ ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := mul_le_mul_of_nonneg_right ha (by positivity)
  have hPowEqBy_291 : L ^ 2 ≤ 4 * (t ^ b) ^ 2 := by
    have := pow_le_pow_left₀ hL0Aux (by linarith : L ≤ 2 * t ^ b) 2
    linarith [show (2 * t ^ b) ^ 2 = 4 * (t ^ b) ^ 2 by ring]
  have hJ2 : t ^ (2 * b + 7) ≤ J := (pow_le_pow_right₀ ht1Aux (by omega)).trans hJpow
  have hPowEqBy_170 : htKCore S z a ≤ J ^ 3 / 2 := by
    have h1 : (1 + 3 / √t) * M ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) := by
      calc (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
            mul_le_mul_of_nonneg_left hMb (by linarith)
        _ ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : L ^ 2 * J / t ^ 13 ≤ L ^ 2 * J := div_le_self (by positivity) (one_le_pow₀ ht1Aux)
    have h3 : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J ≤ t ^ (2 * b + 7) * J := by
      have e : t ^ (2 * b + 7) = (t ^ b) ^ 2 * t ^ 4 * t ^ 3 := by ring
      have addBound_7 : 8000 ≤ t ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) hLog12 3
        norm_num at this; linarith
      have idealMembershipAddBound : 1 ≤ t ^ 4 := one_le_pow₀ ht1Aux
      have hA : 0 ≤ (t ^ b) ^ 2 * t ^ 4 := by positivity
      rw [e]
      have : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J =
          (8 / 5 * t ^ 4 + 1) * L ^ 2 * J := by ring
      rw [this]
      have hLogHeightEq_3 : (8 / 5 * t ^ 4 + 1) * L ^ 2 ≤ (8 / 5 * t ^ 4 + 1) * (4 * (t ^ b) ^ 2) :=
        mul_le_mul_of_nonneg_left hPowEqBy_291 (by positivity)
      have : (8 / 5 * t ^ 4 + 1) * (4 * (t ^ b) ^ 2) ≤ (t ^ b) ^ 2 * t ^ 4 * t ^ 3 := by
        have q1A := mul_le_mul_of_nonneg_left idealMembershipAddBound (sq_nonneg (t ^ b))
        have q2A := mul_le_mul_of_nonneg_right addBound_7 hA
        linarith
      have := mul_le_mul_of_nonneg_right (hLogHeightEq_3.trans this) hJ0Aux.le
      linarith
    have h4 : t ^ (2 * b + 7) * J ≤ J * J := mul_le_mul_of_nonneg_right hJ2 hJ0Aux.le
    have h5 : J * J ≤ J ^ 3 / 2 := by
      have := mul_le_mul_of_nonneg_left hJBound_4 (mul_self_nonneg J)
      nlinarith [mul_self_nonneg J]
    linarith
  refine ⟨y, onePtD, hCardEq_16.mono (Nat.le_floor hKr), ⟨onePtD, hCardEq_16.mono isLtAux_6, ?_⟩, hD.trans hPowEqBy_229, ?_⟩
  · rw [hN.TrdegOverCondition]; have : (0 : ℝ) ≤ J ^ 3 := by positivity
    linarith
  · refine symplecticGroupAux_18 S Z (fun P E => S.ζ P E a) y _ _ _ _ _ _ hunitAux_4 ?_ le_rfl ?_
    ·
      have hf := hCardEqBy _ hq0Aux hq1Aux
      have hELeL := hN.eL
      have hTranscendentalEqRestrictScalars : S.algIndepEqZero ≤ 3 := by
        have : J ^ (-7 / 8 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
            (by norm_num)
        linarith
      have hAnalyticAtEqFunProp : (Fintype.card (σ × Fin n) : ℝ) * (2 + S.algIndepEqZero) ≤ 5 * t ^ 7 := by
        calc (Fintype.card (σ × Fin n) : ℝ) * (2 + S.algIndepEqZero) ≤ (Fintype.card (σ × Fin n) : ℝ) * 5 :=
              mul_le_mul_of_nonneg_left (by linarith) hK0
          _ ≤ t ^ 7 * 5 := mul_le_mul_of_nonneg_right hK (by norm_num)
          _ = 5 * t ^ 7 := by ring
      have h1 : 1 / t ^ 5 + 1 / t ^ 6 ≤ 1 / t ^ 4 := by
        have e : 1 / t ^ 5 + 1 / t ^ 6 = 1 / t ^ 4 * (1 / t + 1 / t ^ 2) := by field_simp <;> ring
        rw [e]
        have : 1 / t ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) hLog12
        have : 1 / t ^ 2 ≤ 1 / 400 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        have : 0 ≤ 1 / t ^ 4 := by positivity
        have := mul_le_mul_of_nonneg_left (by linarith : 1 / t + 1 / t ^ 2 ≤ 1) this
        linarith
      have h2 : 5 * t ^ 7 ≤ L / t ^ 4 := by
        rw [le_div_iff₀ (by positivity)]
        have : t ^ 12 ≤ t ^ b := pow_le_pow_right₀ ht1Aux (by omega)
        have e : 5 * t ^ 7 * t ^ 4 = 5 * t ^ 11 := by ring
        have e2 : t ^ 12 = t * t ^ 11 := by ring
        have : 0 ≤ t ^ 11 := by positivity
        have := mul_le_mul_of_nonneg_right hLog12 this
        linarith
      set genSubgroupEquiv : ℝ := ∑ x, (a x : ℝ) with hIsRatBound
      calc genSubgroupEquiv * (S.eL + S.binBd (S.realAux_14 + max π 0 + J ^ (-1 / 3 : ℝ))) +
            (Fintype.card (σ × Fin n) : ℝ) * (2 + S.algIndepEqZero)
          ≤ genSubgroupEquiv * (L * (4 / t ^ 3 + 1 / t ^ 5) + L / t ^ 6) + 5 * t ^ 7 :=
            (add_le_add) (mul_le_mul_of_nonneg_left (add_le_add hELeL hf) ha0) hAnalyticAtEqFunProp
        _ = 4 * genSubgroupEquiv * L / t ^ 3 + genSubgroupEquiv * L * (1 / t ^ 5 + 1 / t ^ 6) + 5 * t ^ 7 := by ring
        _ ≤ 4 * genSubgroupEquiv * L / t ^ 3 + genSubgroupEquiv * L * (1 / t ^ 4) + L / t ^ 4 :=
            (add_le_add) (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1 (mul_nonneg ha0 hL0Aux))) h2
        _ = L * (4 * ∑ x, (a x : ℝ) / t ^ 3 + (1 + genSubgroupEquiv) / t ^ 4) := by
            rw [← Finset.sum_div, ← hIsRatBound]; ring
    ·
      rw [hN.η, div_eq_mul_inv, inv_pow, inv_inv]
      have : 0 ≤ J ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_right hPowEqBy_170 this
      linarith
/-- 由hW推出ArithInlCondCond_5。 -/
theorem arithInlCond_3 : ArithInlCondCond_5 := fun _ hW hR => hcardCastNonneg hW hR
end Arithmetic.E.InlH.WinWt.PowSqLe
end
end

/- P.M18023 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.SubmPrimesCond_2
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
/-- 由定义得ResGeo.LocU。 -/
theorem evalAddMonoidHomZMod_2 {q : ℕ} [NeZero q] {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → MSS → ZMod q}
    (h : ResGeo.LocU (fun ω α => E α ω)) (β : σ) : ResGeo.LocU (E β) :=
  h.comp (ResGeo.cardEqSubtype (Pi.evalAddMonoidHom (fun _ : σ => ZMod q) β) fun c =>
      ⟨fun _ => c, rfl⟩)
section
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResGeo.ResGG p} {n : ℕ} {ζ : BotCases W n}
  {κ κ₁ : ℝ} {l : ℝ≥0}
/-- 逐点验证q.1恒等式。 -/
theorem subsingletonElimGt_2 (hz : SmOnePt ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ)
    (hF : ResGeo.LocU (fun ω α => F α ω)) :
    ζ F (fun q => if q.1 = β then a q else 0) = ζ (fun _ : Unit => F β) (fun q => a (β, q.2)) := by
  let i : Unit ↪ σ := ⟨fun _ => β, fun x y _ => Subsingleton.elim x y⟩
  have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (if q.1 = β then a q else 0) = 0 := by
    intro q hq
    rw [if_neg]
    intro h
    exact hq ⟨(), h.symm⟩
  rw [hz.sub F i _ hF hc]
  congr 1
  funext q
  exact if_pos rfl
/-- 改写后证明距离的上界。 -/
theorem distLeSum_8 (hz : SmOnePt ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (β : σ)
    (hE : ResGeo.LocU (fun ω α => E α ω)) (hEImpl : ResGeo.LocU (fun ω α => E' α ω)) :
    dist (ζ E (fun q => if q.1 = β then a q else 0)) (ζ E' (fun q => if q.1 = β then a q else 0))
      ≤ 4 * (l * ∑ j, a (β, j)) * √(ResGeo.H fun ω => E β ω - E' β ω) := by
  rw [subsingletonElimGt_2 hz E a β hE, subsingletonElimGt_2 hz E' a β hEImpl]
  exact hz.mod (E β) (E' β) (fun q => a (β, q.2)) (evalAddMonoidHomZMod_2 hE β) (evalAddMonoidHomZMod_2 hEImpl β)
/-- 用归纳法证明距离的上界。 -/
theorem distLeSum_7 (hz : SmOnePt ζ κ κ₁ l) {σ : Type} [Fintype σ] [DecidableEq σ]
    (E E' : σ → MSS → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : ResGeo.LocU (fun ω α => E α ω)) (hEImpl : ResGeo.LocU (fun ω α => E' α ω)) :
    dist (ζ E a) (ζ E' a) ≤ ∑ α, 4 * (l * ∑ j, a (α, j)) *
        √(ResGeo.H fun ω => E α ω - E' α ω) := by
  have hsplit : ∀ s : Finset σ, dist (ζ E fun q => if q.1 ∈ s then a q else 0)
      (ζ E' fun q => if q.1 ∈ s then a q else 0)
      ≤ ∑ α ∈ s, 4 * (l * ∑ j, a (α, j)) * √(ResGeo.H fun ω => E α ω - E' α ω) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      let i : Empty ↪ σ := Function.Embedding.ofIsEmpty
      have hc : ∀ q : σ × Fin n, q.1 ∉ Set.range i →
          (if q.1 ∈ (∅ : Finset σ) then a q else 0) = 0 :=
        fun q _ => by simp
      rw [hz.sub E i _ hE hc, hz.sub E' i _ hEImpl hc, show E ∘ i = E' ∘ i from funext fun x => x.elim,
          dist_self]
      simp
    | insert β s hβ ih =>
      have hspCore : (fun q : σ × Fin n => if q.1 ∈ insert β s then a q else 0) =
          (fun q => if q.1 = β then a q else 0) + fun q => if q.1 ∈ s then a q else 0 := by
        funext q
        by_cases h : q.1 = β
        · simp [h, hβ]
        · simp [h]
      rw [hspCore, hz.add E _ _ hE, hz.add E' _ _ hEImpl, Finset.sum_insert hβ]
      exact (distBd _ _ _ _).trans (add_le_add (distLeSum_8 hz E E' a β hE hEImpl) ih)
  simpa using hsplit Finset.univ
end
/-- 由线性关系推出该结论。 -/
theorem hEHu : HeightTransferCond_28 := by
  intro hV isAffineOpen_4
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hPAux_6, -⟩ := hV
  intro A d n S σ _ _ Z P E E' p p' a hP hE hEImpl hpp
  obtain ⟨hu, hpr⟩ := hE
  obtain ⟨hu', hpr'⟩ := hEImpl
  have hp0 : 0 ≤ p := le_trans (by exact MeasureTheory.measureReal_nonneg) hpr
  have hConstantCoeffEqZero_3 : 0 ≤ p' := le_trans (by exact MeasureTheory.measureReal_nonneg) hpr'
  have diffExp : Real.log (((P : ℕ) ^ n : ℕ) : ℝ) ≤ n * S.memOfValuationLeOne := by
    rw [Nat.cast_pow, Real.log_pow]
    exact mul_le_mul_of_nonneg_left (S.hP P hP).2 (Nat.cast_nonneg n)
  have hH : ∀ α, ResGeo.H (fun ω => E α ω - E' α ω) ≤
      Real.binEntropy (p + p') + (p + p') * (n * S.memOfValuationLeOne) := by
    intro α
    have h1 := hPAux_6 _ Z E E' p p' ⟨hu, hpr⟩ ⟨hu', hpr'⟩ hpp α
    have h2 := mul_le_mul_of_nonneg_left diffExp (add_nonneg hp0 hConstantCoeffEqZero_3)
    linarith
  refine (distLeSum_7 (S.lam3 P hP) E E' a hu hu').trans ?_
  calc ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(ResGeo.H fun ω => E α ω - E' α ω)
      ≤ ∑ α, 4 * (S.lam * ∑ j, a (α, j)) * √(Real.binEntropy (p + p') + (p + p') * (n * S.memOfValuationLeOne)) := by
        gcongr with α
        exact hH α
    _ = (∑ x, (a x : ℝ)) * S.binBd (p + p') := by
        rw [PrimesPmin.binBd, Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl fun α _ => ?_
        push_cast
        ring
end Arithmetic.E.InlH.WinWt.SubmPrimesCond_2
end
end

/- P.M72367 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.EqSelfIffTrueSqrtEqZero
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
variable {A : AGG} {d : ArakDeg A} {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]
/-- 分情形证明cardEqT恒等式。 -/
lemma unfoldIfPosEq (κ : ℝ) (x y : σ × Fin n) : cardEqT σ n κ x y = cardEqT σ n κ y x := by
  unfold cardEqT
  by_cases h : x.1 = y.1
  · rw [if_pos h, if_pos h.symm, min_comm]
  · rw [if_neg h, if_neg (Ne.symm h)]
/-- 整理多项式得singleLe恒等式。 -/
lemma unfoldSumCommEq (S : PrimesPmin d n) (a b : σ × Fin n → ℝ) : singleLe S a b = singleLe S b a := by
  unfold singleLe
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [unfoldIfPosEq]; ring
/-- 整理多项式得差恒等式。 -/
lemma subEqAdd (S : PrimesPmin d n) (a b : σ × Fin n → ℝ) :
    singleLe S (fun x => a x - b x) (fun x => a x - b x) = singleLe S a a + singleLe S b b - 2 * singleLe S a b := by
  have h : singleLe S (fun x => a x - b x) (fun x => a x - b x) =
      singleLe S a a - singleLe S a b - singleLe S b a + singleLe S b b := by
    simp only [singleLe, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [h, unfoldSumCommEq S b a]; ring
/-- 整理多项式得RMA.cPair恒等式。 -/
lemma matEqPow {X : Type*} [MetricSpace X] [RMA X] (x : X) : RMA.cPair x x = RMA.radius x ^ 2 := by
  unfold RMA.cPair; rw [dist_self]; ring
/-- 逐点验证PrimesSubmCond。 -/
theorem gramAux_4 : PrimesSubmCond := by
  intro A d n S σ _ _ P E a b hP hU
  have hZImpl := S.lam3 P hP
  have hip : ∀ u v : σ × Fin n → ℝ≥0,
      RMA.cPair (S.ζ P E u) (S.ζ P E v) = singleLe S (fun x => (u x : ℝ)) fun x => (v x : ℝ) :=
    fun u v => hZImpl.gram E u v hU
  have hn : ∀ u : σ × Fin n → ℝ≥0,
      RMA.radius (S.ζ P E u) ^ 2 = singleLe S (fun x => (u x : ℝ)) fun x => (u x : ℝ) := by
    intro u; rw [← hip u u, matEqPow]
  have hs := subEqAdd S (fun x => (a x : ℝ)) (fun x => (b x : ℝ))
  have hd : dist (S.ζ P E a) (S.ζ P E b) ^ 2 = singleLe S (fun x => (a x : ℝ) - b x) fun x =>
      (a x : ℝ) - b x := by
    rw [hs, ← hn a, ← hn b, ← hip a b]; unfold RMA.cPair; ring
  refine ⟨?_, ?_, hip a b⟩
  · unfold valLtOne; rw [← hd, Real.sqrt_sq dist_nonneg]
  · unfold valLtOne
    have h0 : (fun x => (a x : ℝ) - ((0 : σ × Fin n → ℝ≥0) x : ℝ)) = fun x => (a x : ℝ) := by
      funext x; simp
    rw [h0, ← hn a, Real.sqrt_sq (by unfold RMA.radius; exact dist_nonneg)]
/-- 整理多项式得和式恒等式。 -/
lemma row (S : PrimesPmin d n) (c : σ × Fin n → ℝ) (x : σ × Fin n) :
    ∑ y, (if x.1 = y.1 then (n : ℝ) * S.κ * (|c x| * |c y|) else 0) =
        n * S.κ * |c x| * ∑ k, |c (x.1, k)| := by
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single x.1]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eq_self_iff_true, if_true]
    ring
  · intro β hβ
    simp [Ne.symm hβ]
/-- 由多项式不等式推出singleLe的上界。 -/
lemma multiplicativeIff (S : PrimesPmin d n) (c : σ × Fin n → ℝ) :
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
      have hgleCore : (((min (x.2 : ℕ) (y.2 : ℕ) : ℕ) : ℝ) + 1) * S.κ ≤ n * S.κ :=
          mul_le_mul_of_nonneg_right hm hκ
      have hcc : c x * c y ≤ |c x| * |c y| := by rw [← abs_mul]; exact le_abs_self _
      have hab : 0 ≤ |c x| * |c y| := by positivity
      push_cast at hg0 hgleCore ⊢
      nlinarith [mul_le_mul_of_nonneg_left hcc hg0, mul_le_mul_of_nonneg_right hgleCore hab]
    · simp
  refine step.trans (le_of_eq ?_)
  rw [Finset.sum_congr rfl fun x _ => row S c x, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  ring
/-- 分情形证明ArithInlCondCond。 -/
theorem keyUnfold : ArithInlCondCond := by
  intro A d n S σ _ _ a b
  have key := multiplicativeIff S (fun x => (a x : ℝ) - b x)
  have hR : 0 ≤ (n : ℝ) * S.κ * ∑ α, (∑ j, |(a (α, j) : ℝ) - b (α, j)|) ^ 2 := by
    have := S.hValueNonneg_3; positivity
  unfold valLtOne
  by_cases h0 : 0 ≤ singleLe S (fun x => (a x : ℝ) - b x) fun x => (a x : ℝ) - b x
  · rw [Real.sq_sqrt h0]; exact key
  · rw [Real.sqrt_eq_zero'.mpr (not_le.mp h0).le]; simpa using hR
/-- 由gramAux_4推出该结论。 -/
theorem gramKeyUnfold : HeightTransferCond_31 := fun _ _ => gramAux_4
/-- 由keyUnfold推出该结论。 -/
theorem keyUnfold_2 : HeightTransferCond_35 := fun _ _ => keyUnfold
end Arithmetic.E.InlH.WinWt.EqSelfIffTrueSqrtEqZero
end
end

/- P.M08720 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.SubmFamCond_2
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
section EvalGtNcard
variable {A : AGG} {d : ArakDeg A} {n : ℕ} (S : PrimesPmin d n)
/-- 由线性关系推出S.EvalGtNcard等条件同时成立。 -/
theorem addGt_50 {m m' : ℝ} {q q' : Nat.Primes → Prop} (h : S.EvalGtNcard m q) (h' : S.EvalGtNcard m' q') :
    S.EvalGtNcard (m + m') fun P => q P ∧ q' P := by
  obtain ⟨B, hB, hq⟩ := h
  obtain ⟨B', hB', hq'⟩ := h'
  refine ⟨B ∪ B', ?_, fun P hP hn => ⟨hq P hP fun hb => hn (Finset.mem_union_left _ hb),
    hq' P hP fun hb => hn (Finset.mem_union_right _ hb)⟩⟩
  have h1 : ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by
    exact_mod_cast Finset.card_union_le B B'
  linarith
/-- 用反证法证明所需的P存在。 -/
theorem existsPushNegCard {m : ℝ} {q : Nat.Primes → Prop} (h : S.EvalGtNcard m q) (hlt : m < S.W.card) :
    ∃ P ∈ S.W, q P := by
  obtain ⟨B, hB, hq⟩ := h
  by_contra hNeA
  push_neg at hNeA
  have hsub : S.W ⊆ B := fun P hP => by
    by_contra hn
    exact hNeA P hP (hq P hP hn)
  have hc : (S.W.card : ℝ) ≤ B.card := by exact_mod_cast Finset.card_le_card hsub
  linarith
end EvalGtNcard
/-- 改写后证明该结论。 -/
theorem hyDist : HeightTransferCond_45 := by
  intro _ _ hTB A d n S σ _ _ Z a b y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hT⟩ := hTB S Z _ y e p m _ y' e' m' h h' hy hy'
  refine ⟨B, hB, fun P hP hn E hE => ?_⟩
  have hU : LocU (fun ω α => E α ω) := hE.1
  have t := hT P hP hn E hE
  simp only at t
  show dist (A.reduceFil P ((APF.RMA.box (y) (y')))) (S.ζ P E (a + b)) ≤ _
  rw [(S.lam3 P hP).add E a b hU]
  exact t
/-- 改写后证明SubmMCondSubm。 -/
theorem mAddGt : SubmMCondSubm := by
  intro _ _ extAux_22 A d n S σ _ _ Z a y e p m m'' h hF hlt
  obtain ⟨P, hP, hT, E, hE⟩ := existsPushNegCard S (addGt_50 S h hF) hlt
  have hd : dist (A.reduceFil P y) (S.ζ P E a) ≤ e := hT E hE
  have hU : LocU (fun ω α => E α ω) := hE.1
  obtain ⟨-, hn, -⟩ := extAux_22 S P E a a hP hU
  have hm : (S.ζ P E a).mom1 = 0 := (S.lam3 P hP).mean E a hU
  have key : ∀ x z : (A.res P).M.F, |radius x - radius z| ≤ dist x z := fun x z => abs_dist_sub_le x z 0
  refine ⟨?_, ?_, ?_⟩
  · rw [← AGG.res3 P y, ← hn]
    exact (key _ _).trans hd
  · have hc : A.reduceFil P y.negShift = (A.reduceFil P y).negShift := by
      rw [show y.negShift = y.shift (-y.mom1) from rfl, AGG.res9, ← AGG.resE2 P y]
      rfl
    have hz : (S.ζ P E a).negShift = S.ζ P E a := by
      rw [show (S.ζ P E a).negShift = (S.ζ P E a).shift (-(S.ζ P E a).mom1) from rfl, hm, neg_zero]
      simp
    rw [← AGG.res3 P y.negShift, hc, ← hn, ← hz]
    exact (key _ _).trans ((L2F.distBd2 (L := (A.res P).M.Sub Unit)
        (A.res P).mass _ _).trans hd)
  · have t := L2F.subLeDist2 (L := (A.res P).M.Sub Unit) (A.res P).mass (A.reduceFil P y)
        (S.ζ P E a)
    rw [AGG.resE2, hm, sub_zero] at t
    exact t.trans hd
/-- 由线性关系推出该结论。 -/
theorem mHy_3 : HeightTransferCond_33 := by
  intro _ _ hTr extAux_22 _ A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  obtain ⟨P, hP, ⟨⟨h1, h2⟩, E, hE⟩, hX⟩ :=
    existsPushNegCard S (addGt_50 S (addGt_50 S (addGt_50 S h h') hF) (hTr S y y' hy hy')) hlt
  obtain ⟨-, -, hd, hip⟩ := hX
  have d1 : dist (A.reduceFil P y) (S.ζ P E a) ≤ e := h1 E hE
  have d2 : dist (A.reduceFil P y') (S.ζ P E b) ≤ e' := h2 E hE
  have hU : LocU (fun ω α => E α ω) := hE.1
  obtain ⟨hdist, -, hgam⟩ := extAux_22 S P E a b hP hU
  obtain ⟨-, hnb, -⟩ := extAux_22 S P E b a hP hU
  have evalBd : dist (A.reduceFil P y) (A.reduceFil P y') ≤ dist y y' := by
    simpa using (AGG.distBd3 (A := A) P).dist_le_mul y y'
  have hMatrixBoundEq_2 := AGG.matBd4 (A := A) P y y'
  constructor
  · rw [← hdist]
    have q := dist_dist_dist_le (A.reduceFil P y) (A.reduceFil P y') (S.ζ P E a) (S.ζ P E b)
    rw [Real.dist_eq] at q
    have q' := abs_le.1 q
    rw [abs_le]
    constructor <;> linarith [q'.1, q'.2]
  · rw [← hgam]
    have i1A := matLeDist2 (A.reduceFil P y) (A.reduceFil P y') (S.ζ P E b)
    have i2A := matLeDist2 (S.ζ P E b) (A.reduceFil P y) (S.ζ P E a)
    rw [matE (S.ζ P E b) (A.reduceFil P y), matE (S.ζ P E b) (S.ζ P E a), hnb] at i2A
    rw [AGG.res3] at i1A
    have hg : 0 ≤ valLtOne S b 0 := Real.sqrt_nonneg _
    have m1 : radius y * dist (A.reduceFil P y') (S.ζ P E b) ≤ e' * radius y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d2 (valNN _)
    have prodEqMul : valLtOne S b 0 * dist (A.reduceFil P y) (S.ζ P E a) ≤ e * valLtOne S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d1 hg
    have j1A := abs_le.1 i1A
    have j2A := abs_le.1 i2A
    rw [abs_le]
    constructor <;> linarith [j1A.1, j1A.2, j2A.1, j2A.2]
end Arithmetic.E.InlH.WinWt.SubmFamCond_2
end
end

/- P.M70352 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.SubmSizesCond_2
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
/-- 逐点验证SubmSizesCond_2。 -/
theorem hCompAux (hV : SubmCondZSubm) (hZN : SubmPrimesCond_2) : SubmSizesCond_2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hHComp_3, -, -, -, oneInfty2, hZAux, -, -, -, -, -, -, -,
      hComp, -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π p α j ξ hz hZImpl hp
  have hz0Aux : 0 ≤ z α := S.hZNonneg _ hz
  obtain ⟨g, hg⟩ := hHComp_3 (Z α) (z α) π hZImpl hz0Aux
  obtain ⟨fL, lL, matrixIdentityToLieHom, hL⟩ := S.sizesLift (z α) hz j
  obtain ⟨y, xEqZero, valueEqZero_14, ny, ly⟩ := TransIsLtOne.exAlgRange d (fL.valStrictBd g) ξ
  refine ⟨y, xEqZero, ly _ (TransIsLtOne.mapTopBot lL g), ?_, ?_⟩
  · rw [d.actAbsEq g fL] at valueEqZero_14
    exact valueEqZero_14.trans (mul_le_mul_of_nonneg_left matrixIdentityToLieHom ξ.coe_nonneg)
  intro P hP E hE
  have hZP := S.lam3 P hP
  obtain ⟨subalgebraAux_4, hE0, hSubalgebra_3⟩ := hL P hP
  have loc : Loc (ResGeo.sm60 (z α) 0) := ⟨_, ResGeo.dependsSm (z α) 0⟩
  have h1 := hZAux _ _ _ _ hE0 (fun _ => loc) g
  have hoff : saMvP (submAux_21 g fun _ : Unit => ResGeo.sm60 (z α) 0) (fun _ : Unit => Z α) π := by
    unfold saMvP submAux_21
    simpa using hg
  have h1Core := oneInfty2 _ _ _ _ _ _ h1 hoff
  have h2 := hComp _ _ _ _ hE (IsBigAsymptotics.only α)
  have opTgt := hZN S (fun _ : Unit => Z α) P (fun u => moveVar g (subalgebraAux_4 u)) (E ∘ IsBigAsymptotics.only α)
      (S.realAux_14 + π) p
    (Pi.single ((), j) 1) hP h1Core h2 (by linarith)
  have hs : (∑ x, ((Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) x : ℝ)) = 1 := by
    rw [← NNReal.coe_sum]; simp
  rw [hs, one_mul] at opTgt
  have valuationEqOne_5 : g • S.ζ P subalgebraAux_4 (Pi.single ((), j) 1) =
      S.ζ P (fun u => moveVar g (subalgebraAux_4 u)) (Pi.single ((), j) 1) :=
    hZP.zMod_5 subalgebraAux_4 _ g hE0.1
  have logDetEqMax : S.ζ P E (Pi.single (α, j) 1) = S.ζ P (E ∘ IsBigAsymptotics.only α) (Pi.single ((), j) 1) :=
    IsBigAsymptotics.single23 hZP hE.1 (α, j) 1
  have smA : S.ζ P E (Pi.single (α, j) ξ) = ξ • S.ζ P E (Pi.single (α, j) 1) := by
    rw [← hZP.smul E ξ _ hE.1]
    congr 1
    funext x
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    split_ifs <;> simp
  have red : A.reduceFil P (ξ • A.toGsGeo.actFil g (S.lift (z α) j)) =
      ξ • (A.res P).actFil g (A.reduceFil P (S.lift (z α) j)) := by
    rw [AGG.resE, AGG.res5]
  have t1 : dist (A.reduceFil P y) (A.reduceFil P (ξ • A.toGsGeo.actFil g (S.lift (z α) j))) ≤ 2 :=
    ((AGG.distBd3 P).dist_le_mul _ _).trans (by simpa using ny)
  have iso : dist ((A.res P).actFil g (A.reduceFil P (S.lift (z α) j)))
      (g • S.ζ P subalgebraAux_4 (Pi.single ((), j) 1)) ≤ S.eL := by
    rw [GsGeo.arLeftMat, ((A.res P).isoAux2 g).dist_eq]
    exact hSubalgebra_3
  have t2 : dist ((A.res P).actFil g (A.reduceFil P (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) 1)) ≤
      S.eL + S.binBd (S.realAux_14 + π + p) := by
    rw [logDetEqMax]
    calc _ ≤ dist ((A.res P).actFil g (A.reduceFil P (S.lift (z α) j)))
          (g • S.ζ P subalgebraAux_4 (Pi.single ((), j) 1)) +
          dist (g • S.ζ P subalgebraAux_4 (Pi.single ((), j) 1))
              (S.ζ P (E ∘ IsBigAsymptotics.only α) (Pi.single ((), j) 1)) :=
          dist_triangle _ _ _
      _ ≤ S.eL + S.binBd (S.realAux_14 + π + p) := by
          exact add_le_add iso (by rw [valuationEqOne_5]; exact opTgt)
  calc dist (A.reduceFil P y) (S.ζ P E (Pi.single (α, j) ξ))
      ≤ dist (A.reduceFil P y) (A.reduceFil P (ξ • A.toGsGeo.actFil g (S.lift (z α) j))) +
        dist (A.reduceFil P (ξ • A.toGsGeo.actFil g (S.lift (z α) j))) (S.ζ P E (Pi.single (α, j) ξ)) :=
        dist_triangle _ _ _
    _ ≤ 2 + ξ * (S.eL + S.binBd (S.realAux_14 + π + p)) := by
        refine add_le_add t1 ?_
        rw [red, smA, RMA.distE]
        exact mul_le_mul_of_nonneg_left t2 ξ.coe_nonneg
    _ = ξ * (S.eL + S.binBd (S.realAux_14 + π + p)) + 2 := by ring
/-- 由hV推出该结论。 -/
theorem hCompAux_2 : HeightTransferCond_42 := fun hV _ hZN _ => hCompAux hV hZN
end Arithmetic.E.InlH.WinWt.SubmSizesCond_2
end
end

/- P.M06163 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
namespace Arithmetic.E.InlH
/-- 由hTransfer_4推出该结论。 -/
theorem transferHeightTransfer_2 (hV : SubmCondZSubm) (hW : MaxCondCardCondCond)
    (transferAux_37 : HeightTransferCond_32)
    (transferAux_27 : HeightTransferCond_38)
    (transferAux_21 : HeightTransferCond_29)
    (transferAux_8 : HeightTransferCond_36)
    (transferAux_24 : HeightTransferCond_28)
    (transferAux_6 : HeightTransferCond_31)
    (transferAux_15 : HeightTransferCond_35)
    (transferAux_5 : HeightTransferCond_51)
    (transferAux_20 : HeightTransferCond_42)
    (transferAux_9 : HeightTransferCond_30)
    (transferAux_38 : SubmCondCond_17)
    (transferAux_10 : SubmCondCond_20)
    (transferAux_7 : SubmCondCond_31)
    (transferAux_34 : HeightTransferCond_46)
    (transferAux_35 : HeightTransferCond_44)
    (transferAux_32 : HeightTransferCond_37)
    (transferAux_26 : HeightTransferCond_40)
    (transferAux_13 : HeightTransferCond_49)
    (transferAux_28 : HeightTransferCond_47)
    (transferAux_31 : HeightTransferCond_48)
    (transferAux_30 : SubmCondCond_26)
    (transferAux_12 : HeightTransferCond_41)
    (transferAux_25 : HeightTransferCond_39)
    (transferAux_19 : HeightTransferCond_43)
    (transferAux_29 : HeightTransferCond_45)
    (transferAux_17 : HeightTransferCond_34)
    (transferAux_14 : HeightTransferCond_33)
    (transferAux_23 : SubmMCondSubm)
    (transferAux_36 : SubmCondSubmCond)
    (transferAux_18 : SubmMCondCond_2)
    (transferAux_22 : SubmMCondCond)
    (transferAux_4 : ArithInlCondCond_7)
    (transferAux_11 : ArithInlCondCond_6) :
    HeightTransferSubmCond := by
  have hTransfer_4 : SubmFamCond_4 := transferAux_37 hV hW
  have hTransfer_3 : SubmFamCond_3 := transferAux_27 hV hW
  have hTransfer_6 : SubmMatrixCond_8 := transferAux_21 hV hW
  have transfer : HtTransferA := transferAux_8 hV hW
  have hTransfer_8 : SubmPrimesCond_2 := transferAux_24 hV hW
  have gramAux_4 : PrimesSubmCond := transferAux_6 hV hW
  have keyUnfold : ArithInlCondCond := transferAux_15 hV hW
  have zModZeta : ArithInlCondCond_3 := transferAux_5 hV hW
  have hCompAux : SubmSizesCond_2 := transferAux_20 hV hW hTransfer_8 zModZeta
  have hTransferEq_2 : SubmSizesCond := transferAux_9 hV hW transfer hTransfer_8 zModZeta hCompAux
  have submCond_8 : SubmCond_23 := transferAux_38 hV hW
  have liftRes : SubmCond_37 := transferAux_10 hV hW
  have hTransfer_10 : SubmLocCond_7 := transferAux_7 hV hW
  have hTransfer : SubmSubgroupEquivCond_6 := transferAux_34 hV hW hTransfer_10
  have subAddCancel : SubmCond_33 := transferAux_35 hV hW
  have distDistLeMul : SubmDistCond_2 := transferAux_32 hV hW
  have distTriangle : SubmDistCond_3 := transferAux_26 hV hW
  have hTransfer_9 : SubmPrimesCond_3 := transferAux_13 hV hW
  have hyHB_2 : SubmCond_34 := transferAux_28 hV hW transfer
  have mHy : SubmMCond_2 := transferAux_31 hV hW transfer
  have hLiftResEq : SubmCond_44 := transferAux_30 hV hW liftRes
  have hTransfer_2 : SubmRangeCond := transferAux_12 hV hW
  have hTransfer_7 : SubmExpCond_2 := transferAux_25 hV hW
  have hTransfer_5 : SubmExpCond_4 := transferAux_19 hV hW
  have hSubmCondEq_7 : SubmCond_45 := transferAux_29 hV hW hyHB_2
  have hSubmCondEq_2 : SubmCond_31 := transferAux_17 hV hW
  have hTransferEq : SubmMCond_3 := transferAux_14 hV hW transfer gramAux_4 mHy
  have hGramEq : SubmMCond_4 := transferAux_23 hV hW gramAux_4
  have hSubmCondEq_8 : SubmCond_43 := transferAux_36 hV hW
  have distLeMul_48 : SubmPrimesCond_4 := transferAux_18 hV hW
  have hSubmMCondEq : SubmMCond := transferAux_22 hV hW hTransferEq hGramEq
  have arithInlCond_2 : SubgroupEquivSupportMonomial := transferAux_4 hV hW
  have smulLeOfEq : SupportMonomialCond_4 := transferAux_11 hV hW
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> assumption
/-- 由transferAux_16推出ArithInlCondCond_2。 -/
theorem arithInlCond (hV : SubmCondZSubm) (hW : MaxCondCardCondCond) (hR : HeightTransferSubmCond) (transferAux_16 : ArithInlCondCond_4)
    (transferAux_33 : ArithInlCondCond_5) :
    ArithInlCondCond_2 :=
  ⟨transferAux_16 hV hW hR, transferAux_33 hV hW hR⟩
end Arithmetic.E.InlH
end

/- P.M00386 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.UnitSpecIsUnitOfDvdUnit
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
/-- 改写后证明该结论。 -/
theorem castAbs : HeightTransferCond_39 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, botAux_3, hZMod_20, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, primesCond_5, hAnd, -, -, -, -, hLevelEq, -⟩ := hW
  intro A d n S σ _ _ Z a y e p m α γ β χ T hNeA hβ hT hlev
  have transcendentalZMod := hLevelEq S β T hβ (by simpa [Int.cast_abs] using hT)
  constructor
  · intro h
    refine primesCond_5 S _ _ _ _ (hAnd S m (2 * T) _ _ h transcendentalZMod) le_rfl ?_
    rintro P hP ⟨h1, -, hu⟩ E' hEImpl
    obtain ⟨E, hE, rfl⟩ := hZMod_20 ((P : ℕ) ^ n) Z E' p α γ β χ hNeA hu hEImpl
    show dist (A.reduceFil P y) (S.ζ P _ a) ≤ e
    rw [(S.lam3 P hP).mvPDvdEval E a α γ (β : ZMod ((P : ℕ) ^ n))
        (χ : ZMod ((P : ℕ) ^ n)) hNeA hu hE.1 hlev]
    exact h1 E hE
  · intro h
    refine primesCond_5 S _ _ _ _ (hAnd S m (2 * T) _ _ h transcendentalZMod) le_rfl ?_
    rintro P hP ⟨h1, -, hu⟩ E hE
    have h2 : dist (A.reduceFil P y) (S.ζ P _ a) ≤ e := h1 _ (botAux_3 ((P : ℕ) ^ n) Z E p α γ β χ hE hNeA hu)
    rwa [(S.lam3 P hP).mvPDvdEval E a α γ (β : ZMod ((P : ℕ) ^ n))
        (χ : ZMod ((P : ℕ) ^ n)) hNeA hu hE.1 hlev] at h2
/-- 逐点验证该结论。 -/
theorem castAbs_2 : HeightTransferCond_43 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hconstAux, -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, primesCond_5, hAnd, -, -, -, -, hLevelEq, -⟩ := hW
  intro A d n S σ _ _ Z a y e p m β T h hβ hT
  have transcendentalZMod := hLevelEq S (∏ α, β α) T hβ (by simpa [Int.cast_abs] using hT)
  refine primesCond_5 S _ _ _ _ (hAnd S m (2 * T) _ _ h transcendentalZMod) le_rfl ?_
  rintro P hP ⟨h1, -, hu⟩ E' hEImpl
  have hu' : ∀ α, IsUnit ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) := fun α =>
    isUnit_of_dvd_unit (map_dvd (Int.castRingHom (ZMod ((P : ℕ) ^ n)))
      (Finset.dvd_prod_of_mem β (Finset.mem_univ α))) hu
  let u : σ → (ZMod ((P : ℕ) ^ n))ˣ := fun α => (hu' α).unit
  have hu1 : ∀ α, ((u α : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) =
      ((β α : ℤ) : ZMod ((P : ℕ) ^ n)) :=
    fun α => (hu' α).unit_spec
  let Φ : (σ → ZMod ((P : ℕ) ^ n)) →+ (σ → ZMod ((P : ℕ) ^ n)) :=
    { toFun := fun v α => (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * v α
      map_zero' := by funext α; simp
      map_add' := by intro v w; funext α; simp [mul_add] }
  have hsurj : Function.Surjective Φ := by
    intro w
    refine ⟨fun α => (u α : ZMod ((P : ℕ) ^ n)) * w α, ?_⟩
    funext α
    show (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) *
        ((u α : ZMod ((P : ℕ) ^ n)) * w α) = w α
    rw [← mul_assoc, Units.inv_mul, one_mul]
  have hcomp : ∀ ω, Φ (fun α => (((fun α ω => β α * Z α ω) α ω : ℤ) : ZMod ((P : ℕ) ^ n))) =
      fun α => ((Z α ω : ℤ) : ZMod ((P : ℕ) ^ n)) := by
    intro ω
    funext α
    show (((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) *
        (((β α * Z α ω : ℤ)) : ZMod ((P : ℕ) ^ n)) = _
    rw [Int.cast_mul, ← hu1 α, ← mul_assoc, Units.inv_mul, one_mul]
  have hE := hconstAux ((P : ℕ) ^ n) (fun α ω => β α * Z α ω) E' p Z Φ hEImpl hsurj hcomp
  have hEqCore : (fun α ω => (u α : ZMod ((P : ℕ) ^ n)) * Φ (fun α' => E' α' ω) α) = E' := by
    funext α ω
    show (u α : ZMod ((P : ℕ) ^ n)) * ((((u α)⁻¹ : (ZMod ((P : ℕ) ^ n))ˣ) : ZMod ((P : ℕ) ^ n)) * E'
        α ω) = E' α ω
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have h2 := S.unit P hP (fun α ω => Φ (fun α' => E' α' ω) α) a u hE.1
  rw [hEqCore] at h2
  show dist (A.reduceFil P y) (S.ζ P E' a) ≤ e
  rw [h2]
  exact h1 _ hE
end Arithmetic.E.InlH.WinWt.UnitSpecIsUnitOfDvdUnit
end
end

/- P.M11536 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.SubmSizesCond
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA Arithmetic.E Arithmetic.E.InlH
/-- 由线性关系推出该结论。 -/
theorem hcardAux_2 : HeightTransferCond_30 := by
  intro _ hW _ _ _ hK
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hclosedAux, -⟩ := hW
  intro A d n S σ _ _ Z z π p a r hZImpl hr hcard hπ
  have hx : ∀ x : σ × Fin n, ∃ y, A.IsFinGenerated y ∧ BinFm.IntStep y (⌈(a x : ℝ) * S.naturalAux_4⌉₊ + 1) ∧
      d.D y ≤ a x * ((1 + S.hL) * ((x.2 : ℕ) + 1) * S.κ * z x.1 + S.reprAux) ∧
      ∀ P ∈ S.W, ∀ E, ZModCond ((P : ℕ) ^ n) Z E p →
        dist (A.reduceFil P y) (S.ζ P E (Pi.single x (a x))) ≤
            a x * (S.eL + S.binBd (S.realAux_14 + π + p)) + 2 :=
    fun x => hK S Z z π p x.1 x.2 (a x) (hZImpl x.1).1 (hZImpl x.1).2 hπ
  choose y xEqZero ly algebraMapEq_8 ry using hx
  have hs : (Finset.univ : Finset (σ × Fin n)).card * r ≤ S.ratFuncSubmodule := by
    rw [Finset.card_univ]; exact hcard
  obtain ⟨Y, err, core14, hY⟩ := exErrMonomial d y S.hA (r := r) S.one_le xEqZero
      (fun x => (ly x).lam2 (hr x))
    Finset.univ hs
  rw [Finset.card_univ] at core14
  have hD : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)), d.D (y x) +
      (Finset.univ : Finset (σ × Fin n)).card * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) ≤ htKCore S z a := by
    rw [Finset.card_univ, htKCore]
    have := Finset.sum_le_sum (s := (Finset.univ : Finset (σ × Fin n))) fun x _ => algebraMapEq_8 x
    linarith
  have hY0Aux := d.valNonneg4 hY.fin
  have hM := hclosedAux S err (htKCore S z a) S.η hY.valueNonneg_13 S.hValuePos_2 fun s => by
    linarith [hY.height s]
  refine ⟨Y, hY.fin, core14, ?_, ?_⟩
  · have h0 := hY.height ∅
    simp only [Finset.sum_empty, add_zero] at h0
    linarith
  obtain ⟨B, hB, hgood⟩ := hM
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have hErrBd := hgood P hP logHt8
  have hz := S.lam3 P hP
  have pairEq : S.ζ P E 0 = 0 := by
    have h := hz.smul E 0 0 hE.1
    rwa [zero_smul, zero_smul'] at h
  have red := hY.red P (fun w => S.ζ P E w) (fun x => Pi.single x (a x)) pairEq
    (fun u v => hz.add E u v hE.1)
  rw [Finset.univ_sum_single a] at red
  have htermA : ∑ x ∈ (Finset.univ : Finset (σ × Fin n)),
      dist (A.reduceFil P (y x)) (S.ζ P E (Pi.single x (a x))) ≤
      (∑ x, (a x : ℝ)) * (S.eL + S.binBd (S.realAux_14 + π + p)) + Fintype.card (σ × Fin n) * 2 := by
    refine (Finset.sum_le_sum fun x _ => ry x P hP E hE).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hsq : √(8 * (S.ratFuncSubmodule : ℝ) * err P) ≤ S.algIndepEqZero :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hErrBd (by positivity))
  have hcs := mul_le_mul_of_nonneg_left hsq
      (Nat.cast_nonneg (α := ℝ) (Finset.univ : Finset (σ × Fin n)).card)
  rw [Finset.card_univ] at hcs
  have existsBasisRepr : dist (A.reduceFil P Y) (S.ζ P E a) ≤
      ∑ x ∈ (Finset.univ : Finset (σ × Fin n)),
          dist (A.reduceFil P (y x)) (S.ζ P E (Pi.single x (a x))) +
        (Finset.univ : Finset (σ × Fin n)).card * √(8 * (S.ratFuncSubmodule : ℝ) * err P) := red
  rw [Finset.card_univ] at existsBasisRepr
  calc dist (A.reduceFil P Y) (S.ζ P E a) ≤ _ := existsBasisRepr
    _ ≤ _ := add_le_add htermA hcs
    _ = _ := by ring
end Arithmetic.E.InlH.WinWt.SubmSizesCond
end
end

/- P.M87892 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.SubmCond_34
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
/-- 由线性关系推出SubmCond_34。 -/
theorem hyHB_2 (hT : HtTransferA) : SubmCond_34 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' h h' hy hy'
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  refine ⟨B ∪ B' ∪ C, ?_, fun P hP logHt8 E hE => ?_⟩
  · have h1 := Finset.card_union_le (B ∪ B') C
    have h2 := Finset.card_union_le B B'
    have h3 : ((B ∪ B' ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  · simp only [Finset.mem_union, not_or] at logHt8
    obtain ⟨⟨hP1, hP2⟩, hdimLe⟩ := logHt8
    have t := (hc P hP hdimLe).2.1
    have d1 := hw P hP hP1 E hE
    have d2 := hw' P hP hP2 E hE
    have powInj := APF.RMA.distBd (A.reduceFil P y) (A.reduceFil P y') (w P E) (w' P E)
    have triA := dist_triangle (A.reduceFil P ((APF.RMA.box (y) (y')))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P y'))) ((APF.RMA.box (w P E) (w' P E)))
    linarith
/-- 用反证法证明SubmMCond_2。 -/
theorem mHy (hT : HtTransferA) : SubmMCond_2 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' m'' h h' hy hy' hF hlt
  obtain ⟨B, hB, hw⟩ := h
  obtain ⟨B', hB', hw'⟩ := h'
  obtain ⟨F, hFc, hf⟩ := hF
  obtain ⟨C, hC, hc⟩ := hT S y y' hy hy'
  have hcard : ((B ∪ B' ∪ F ∪ C).card : ℝ) < S.W.card := by
    have h1 := Finset.card_union_le (B ∪ B' ∪ F) C
    have h2 := Finset.card_union_le (B ∪ B') F
    have h3 := Finset.card_union_le B B'
    have h4 : ((B ∪ B' ∪ F ∪ C).card : ℝ) ≤ (B.card : ℝ) + B'.card + F.card + C.card := by
      exact_mod_cast (h1.trans (by omega))
    linarith
  obtain ⟨P, hP, logHt8⟩ : ∃ P ∈ S.W, P ∉ B ∪ B' ∪ F ∪ C := by
    by_contra hNeA
    push_neg at hNeA
    have hsub : S.W ⊆ B ∪ B' ∪ F ∪ C := fun P hP => hNeA P hP
    have h5 : (S.W.card : ℝ) ≤ (B ∪ B' ∪ F ∪ C).card := by exact_mod_cast Finset.card_le_card hsub
    linarith
  simp only [Finset.mem_union, not_or] at logHt8
  obtain ⟨⟨⟨hP1, hP2⟩, hdimLe⟩, modularGroup⟩ := logHt8
  obtain ⟨E, hE⟩ := hf P hP hdimLe
  refine ⟨P, hP, E, hE.1, ?_⟩
  have d1 := hw P hP hP1 E hE
  have d2 := hw' P hP hP2 E hE
  have t := (hc P hP modularGroup).2.2.1
  have evalBd : dist (A.reduceFil P y) (A.reduceFil P y') ≤ dist y y' := by
    simpa using (APF.AGG.distBd3 (A := A) P).dist_le_mul y y'
  have dDvdT : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
  have submMemSupRightMem := dist_triangle4 (w P E) (A.reduceFil P y) (A.reduceFil P y') (w' P E)
  have mulEqZero_8 := dist_triangle4 (A.reduceFil P y) (w P E) (w' P E) (A.reduceFil P y')
  rw [dist_comm (w P E) (A.reduceFil P y)] at submMemSupRightMem
  rw [dist_comm (w' P E) (A.reduceFil P y')] at mulEqZero_8
  rw [abs_le]
  constructor <;> linarith
/-- 由hT推出该结论。 -/
theorem arithInlCond_9 : HeightTransferCond_47 := fun _ _ hT => hyHB_2 hT
/-- 由hT推出该结论。 -/
theorem mHy_4 : HeightTransferCond_48 := fun _ _ hT => mHy hT
end Arithmetic.E.InlH.WinWt.SubmCond_34
end
end

/- P.M03142 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.FamA
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
/-- 逐步推得幂的上界。 -/
theorem powLeExp2 (n : ℕ) {memOfValuationLeOne : ℝ} (P : Nat.Primes) (h : Real.log (P : ℕ) ≤ memOfValuationLeOne) :
    ((P : ℕ) : ℝ) ^ n ≤ Real.exp (n * memOfValuationLeOne) := by
  have hp : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.2.pos
  have h1 : ((P : ℕ) : ℝ) ≤ Real.exp memOfValuationLeOne := by
    rw [← Real.exp_log hp]; exact Real.exp_le_exp.mpr h
  calc ((P : ℕ) : ℝ) ^ n ≤ Real.exp memOfValuationLeOne ^ n := pow_le_pow_left₀ hp.le h1 n
    _ = Real.exp (n * memOfValuationLeOne) := by rw [← Real.exp_nat_mul]
/-- 借助单调性证明该结论。 -/
theorem unfoldFam_2 : HeightTransferCond_32 := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hclosedAux_4, hEx, -, -, -, -, -, -, -, -, -, primesCond_5, -,
      -, -, -⟩ := hV
  intro A d n S σ _ _ Z z π hC
  unfold GradedFam
  refine ⟨∅, by simp, fun P hP _ => ?_⟩
  have hq : ∀ α : σ, 1 ≤ (fun _ : σ => (P : ℕ) ^ n) α := fun _ => Nat.one_le_pow _ _ P.2.pos
  have hR := hclosedAux_4 Z z π hC _ hq
  obtain ⟨E, hE⟩ := hEx ((P : ℕ) ^ n) Z _ hC.1 hR
  refine ⟨E, primesCond_5 _ Z E _ _ hE ?_⟩
  beta_reduce
  gcongr with α
  split_ifs
  · positivity
  · rw [Real.exp_sub, ← mul_div_assoc]
    gcongr
    push_cast
    exact powLeExp2 n P (S.hP P hP).2
/-- 由hV推出该结论。 -/
theorem unfoldFam_3 : HeightTransferCond_38 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, botAux_3, -, -, -, -, -, -, -, -,
      -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, hMulEqOne_2, hCoeffEqMulPos, -, -, -, -, transcendentalZMod, -⟩ := hW
  intro A d n S σ _ _ Z p m α γ β χ T hF hαγ hβ hT
  unfold GradedFam at hF ⊢
  refine hMulEqOne_2 S _ _ _ _ (hCoeffEqMulPos S _ _ _ _ hF (transcendentalZMod S β T hβ hT)) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, -, hu⟩
  exact ⟨_, botAux_3 _ Z E p α γ β χ hE hαγ hu⟩
/-- 逐点验证该结论。 -/
theorem unfoldFam : HeightTransferCond_29 := by
  intro hV hW
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hconstAux, -, -, -, -, -, -, -, -, -,
      -⟩ := hV
  obtain ⟨-, -, -, -, -, -, -, hMulEqOne_2, hCoeffEqMulPos, -⟩ := hW
  intro A d n S σ _ _ τ _ _ Z p m m' M hF hM
  unfold GradedFam at hF ⊢
  refine hMulEqOne_2 S _ _ _ _ (hCoeffEqMulPos S _ _ _ _ hF hM) le_rfl ?_
  rintro P - ⟨⟨E, hE⟩, hs⟩
  refine ⟨_, hconstAux _ Z E p _ (M.map (Int.cast : ℤ → ZMod ((P : ℕ) ^ n))).mulVecLin.toAddMonoidHom hE
      (by exact hs) ?_⟩
  intro ω
  funext β
  simp [Matrix.mulVec, dotProduct]
end Arithmetic.E.InlH.WinWt.FamA
end
end

/- P.M75531 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal BigOperators
namespace Arithmetic.E.InlH.WinWt.HtTransferA
open Arithmetic.E Arithmetic.E.InlH APF APF.Ultralimits RMA
/-- 由多项式不等式推出HtTransferA。 -/
theorem transfer : HtTransferA := by
  intro A d n S y y' hy hy'
  classical
  obtain ⟨xEqZero, ly, algebraMapEq_8⟩ := hy
  obtain ⟨closeA, hHy_3, hHy_2⟩ := hy'
  set B : Finset Nat.Primes := S.W.filter fun P => S.η < A.scalarIm P y y' with hB
  have hsum := APF.Ultralimits.BddDeg.scalarLePow d S.hA S.one_le xEqZero closeA ly hHy_3 B
  have hD0 := d.valNonneg4 (xEqZero.box closeA)
  have hη := S.hValuePos_2
  have hcard : (B.card : ℝ) * (S.η / 2) ≤ ∑ P ∈ B, A.scalarIm P y y' * Real.log P := by
    rw [← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun P hP => ?_
    have hc := (Finset.mem_filter.1 hP).2
    have hl := APF.Ultralimits.PrimesCard2.logBd26 P.2
    nlinarith
  refine ⟨B, ?_, fun P hP logHt8 => ?_⟩
  · unfold PrimesPmin.lamBinEntropy_2
    rw [le_div_iff₀ hη]
    nlinarith
  · have hc : A.scalarIm P y y' ≤ S.η := not_lt.1 fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)
    have my := suppMonomialIff.2 ly
    have hMsE := suppMonomialIff.2 hHy_3
    obtain ⟨h1, h2⟩ := d.distLeIm one_pos xEqZero closeA my hMsE P
    have c0 := AGG.scalarNonneg P y y'
    have hR0Aux : (0 : ℝ) ≤ S.ratFuncSubmodule := Nat.cast_nonneg _
    have hSumEqDivLeIff : 0 ≤ 8 * (S.ratFuncSubmodule : ℝ) * S.η := by positivity
    have htrAux : S.algIndepEqZero ^ 2 = 8 * (S.ratFuncSubmodule : ℝ) * S.η := Real.sq_sqrt hSumEqDivLeIff
    have hTraceIntermediateField : 0 ≤ S.algIndepEqZero := Real.sqrt_nonneg _
    have key : 8 * (S.ratFuncSubmodule : ℝ) * A.scalarIm P y y' ≤ 8 * (S.ratFuncSubmodule : ℝ) * S.η := by gcongr
    have h2' := h2
    simp only [RMA.cPair, AGG.res3] at h2'
    have d0 := dist_nonneg (x := A.reduceFil P y) (y := A.reduceFil P y')
    have d1 := dist_nonneg (x := y) (y := y')
    refine ⟨hc, ?_, ?_, ?_⟩
    · calc dist (A.reduceFil P ((APF.RMA.box (y) (y')))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P y')))
          = √(dist (A.reduceFil P ((APF.RMA.box (y) (y')))) ((APF.RMA.box (A.reduceFil P y) (A.reduceFil P y'))) ^ 2) :=
              (Real.sqrt_sq dist_nonneg).symm
        _ ≤ √(8 * (S.ratFuncSubmodule : ℝ) * S.η) := Real.sqrt_le_sqrt (h1.trans key)
        _ = S.algIndepEqZero := rfl
    · have hsq : dist y y' ^ 2 ≤ dist (A.reduceFil P y) (A.reduceFil P y') ^ 2 + S.algIndepEqZero ^ 2 := by nlinarith
      nlinarith [mul_nonneg d0 hTraceIntermediateField]
    · nlinarith
/-- 由transfer推出该结论。 -/
theorem transferAux_3 : HeightTransferCond_36 := fun _ _ => transfer
end Arithmetic.E.InlH.WinWt.HtTransferA
end

/- P.M36131 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
namespace Arithmetic.E.InlH.WinWt.DistLeMulMass
open APF Arithmetic.E Arithmetic.E.InlH
/-- 由e'推出SubmCond_23。 -/
theorem submCond_8 : SubmCond_23 := by
  intro A d n S σ _ _ Z w y e p m e' p' m' h he hp hm
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB.trans hm, fun P hP logHt8 E hE => (h P hP logHt8 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩
/-- 改写后证明SubmCond_37。 -/
theorem liftRes : SubmCond_37 := by
  intro A d n S σ _ _ Z w y e p m h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  rw [APF.ResGeo.Lift.res6]
  exact (L2F.distBd2 (show APF.totalRank ((A.res P).M.Sub Unit) = 1 from (A.res P).mass) _ _).trans
      (h P hP logHt8 E hE)
/-- 由zModAddBound推出SubmCond_33。 -/
theorem subAddCancel (hV : SubmCondZSubm) : SubmCond_33 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, zModAddBound, _, _, _, _, _, unfoldLeTrans_2,
      _⟩ := hV
  intro A d n S σ _ _ Z w y e p m Z' π h hoff
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => h P hP logHt8 E ?_⟩
  have := zModAddBound _ Z' Z E (p - π) π hE (unfoldLeTrans_2 Z Z' π hoff)
  rwa [sub_add_cancel] at this
/-- 由线性关系推出SubmDistCond_2。 -/
theorem distDistLeMul : SubmDistCond_2 := by
  intro A d n S σ _ _ Z w y e p m y' e' h hy
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have h1 : dist (A.reduceFil P y') (A.reduceFil P y) ≤ dist y' y := by
    simpa using (AGG.distBd3 (A := A) P).dist_le_mul y' y
  linarith [dist_triangle (A.reduceFil P y') (A.reduceFil P y) (w P E), h P hP logHt8 E hE]
/-- 由线性关系推出SubmDistCond_3。 -/
theorem distTriangle : SubmDistCond_3 := by
  intro A d n S σ _ _ Z w y e p m w' e' h hw
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  linarith [dist_triangle (A.reduceFil P y) (w P E) (w' P E), h P hP logHt8 E hE, hw P hP E hE.1]
/-- 由submCond_8推出SubmCondCond_17。 -/
theorem liftResDistTriangle_2 : SubmCondCond_17 := fun _ _ => submCond_8
/-- 由liftRes推出SubmCondCond_20。 -/
theorem liftResDistTriangle : SubmCondCond_20 := fun _ _ => liftRes
/-- 由hV推出该结论。 -/
theorem distTriangle_2 : HeightTransferCond_44 := fun hV _ => subAddCancel hV
/-- 由distDistLeMul推出该结论。 -/
theorem distTriangle_4 : HeightTransferCond_37 := fun _ _ => distDistLeMul
/-- 由distTriangle推出该结论。 -/
theorem distTriangle_3 : HeightTransferCond_40 := fun _ _ => distTriangle
end Arithmetic.E.InlH.WinWt.DistLeMulMass
end

/- P.M79714 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.HCompMean
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
/-- 化简后证明SubmCondCond_26。 -/
theorem lamMean : SubmCondCond_26 := by
  intro _ _ hT
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := hT S Z _ y e p m h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have h1 := hq P hP logHt8 E hE
  have hm : (S.ζ P E a).mom1 = 0 := (S.lam3 P hP).mean E a hE.1
  have hc : (S.ζ P E a).negShift = S.ζ P E a := by
    simp only [L2F.negShift, hm, neg_zero, L2F.natAbsEqX]
  dsimp only at h1 ⊢
  rwa [hc] at h1
/-- 由hV推出该结论。 -/
theorem hCompHE : HeightTransferCond_41 := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hComp, -, -,
      -⟩ := hV
  intro A d n S σ _ _ τ _ _ i Z a y e p m h ha
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have hEImpl := hComp _ Z E p hE i
  have h1 := hq P hP logHt8 (E ∘ i) hEImpl
  dsimp only at h1 ⊢
  rwa [(S.lam3 P hP).sub E i a hE.1 ha]
/-- 改写后证明该结论。 -/
theorem dsimpResEq : HeightTransferCond_34 := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m ξ h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have h1 := hq P hP logHt8 E hE
  dsimp only at h1 ⊢
  rw [AGG.resE, (S.lam3 P hP).smul E ξ a hE.1, RMA.distE]
  exact mul_le_mul_of_nonneg_left h1 ξ.coe_nonneg
/-- 由线性关系推出SubmCondSubmCond。 -/
theorem dsimpDist : SubmCondSubmCond := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have h1 := hq P hP logHt8 E hE
  have h2 := S.opTgt P hP E a hE.1
  dsimp only at h1 ⊢
  calc dist (A.reduceFil P y) (S.ζ' P E a)
      ≤ dist (A.reduceFil P y) (S.ζ P E a) + dist (S.ζ P E a) (S.ζ' P E a) := dist_triangle _ _ _
    _ ≤ e + S.eXA * ∑ x, (a x : ℝ) := by rw [dist_comm (S.ζ P E a)]; linarith
end Arithmetic.E.InlH.WinWt.HCompMean
end
end

/- P.M32689 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
namespace Arithmetic.E.InlH.WinWt.SubmMCond
open APF Arithmetic.E Arithmetic.E.InlH RMA
/-- 由线性关系推出SubmMCondCond。 -/
theorem mHy_2 : SubmMCondCond := by
  intro _ _ valRingAux_116 hNM
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' hy hy' hMulEq_27 mHy_5 hF hcard
  have h2 := (valRingAux_116 S Z a b y y' e e' p m m' m'' hy hy' hMulEq_27 mHy_5 hF hcard).2
  have hm0 : 0 ≤ m := by
    obtain ⟨B, hB, -⟩ := hy
    exact (Nat.cast_nonneg _).trans hB
  have hPderivEq : 0 ≤ m' := by
    obtain ⟨B, hB, -⟩ := hy'
    exact (Nat.cast_nonneg _).trans hB
  have hByEq_2 : 0 ≤ S.lamBinEntropy_2 := by
    have hD : 0 ≤ S.TrdegOverCondition := (d.valNonneg4 hMulEq_27.1).trans hMulEq_27.2.2
    unfold PrimesPmin.lamBinEntropy_2
    exact div_nonneg (mul_nonneg (by norm_num)
        (add_nonneg hD (mul_nonneg S.hA.nonneg (by positivity))))
      S.hValuePos_2.le
  have hymCore := (hNM S Z a y e p m m'' hy hF (by linarith)).2.2
  have hMEq_2 := (hNM S Z b y' e' p m' m'' hy' hF (by linarith)).2.2
  have hprodA : |y.mom1 * y'.mom1| ≤ e * e' := by
    rw [abs_mul]
    exact mul_le_mul hymCore hMEq_2 (abs_nonneg _) ((abs_nonneg _).trans hymCore)
  rw [L2F.matE23 (show APF.totalRank (A.M.Sub Unit) = 1 from A.mass)]
  have a1 := abs_le.mp h2
  have a2 := abs_le.mp hprodA
  rw [abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
end Arithmetic.E.InlH.WinWt.SubmMCond
end

/- P.M53353 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
namespace Arithmetic.E.InlH.WinWt.SubmSubgroupEquivCond_6
open APF APF.Ultralimits Arithmetic.E Arithmetic.E.InlH
/-- 逐点验证SubmCondCond_31。 -/
theorem submEEq : SubmCondCond_31 := by
  intro hV _ A d n S σ _ _ Z w y e p m h hw hL
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hZAux, _⟩ := hV
  obtain ⟨B, hB, hT⟩ := h
  refine ⟨B, hB, fun P hP logHt8 g E hE => ?_⟩
  have hZImpl : submAux_21 g⁻¹ (submAux_21 g Z) = Z := funext fun α => ResGeo.ILeSqLe.eIdL g (Z α)
  have hEImpl : ZModCond ((P : ℕ) ^ n) Z (fun α => moveVar g⁻¹ (E α)) p := by
    have := hZAux _ (submAux_21 g Z) E p hE (fun α => (hL α).locA g) g⁻¹
    rwa [hZImpl] at this
  have hEE : (fun α => moveVar g (moveVar g⁻¹ (E α))) = E := funext fun α => by
    simpa using ResGeo.ILeSqLe.eIdL g⁻¹ (E α)
  have key := hw P hP (fun α => moveVar g⁻¹ (E α)) g hEImpl.1
  rw [hEE] at key
  have hred : A.reduceFil P (g • y) = g • A.reduceFil P y := AGG.res5 P g y
  rw [← key, hred, dist_smul]
  exact hT P hP logHt8 _ hEImpl
/-- 由hA推出该结论。 -/
theorem arithInlCond_6 : HeightTransferCond_46 := by
  intro _ _ hA A d n S σ _ _ Z w y e p m g h hw hL
  obtain ⟨B, hB, h'⟩ := hA S Z w y e p m h hw hL
  exact ⟨B, hB, fun P hP logHt8 E hE => h' P hP logHt8 g E hE⟩
end Arithmetic.E.InlH.WinWt.SubmSubgroupEquivCond_6
end

/- P.M47076 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
open scoped NNReal
namespace Arithmetic.E.InlH.WinWt.SmH
open APF Arithmetic.E Arithmetic.E.InlH
/-- 由hF推出该结论。 -/
theorem arithInlCond_2 : SubgroupEquivSupportMonomial := by
  intro A d y R g hF hI
  exact ⟨hF.valStrictBd g, APF.Ultralimits.TransIsLtOne.mapTopBot hI g, d.actAbsEq g hF⟩
/-- 改写后证明该结论。 -/
theorem smulLeOfEq : SupportMonomialCond_4 := by
  intro A d y R k hF hI
  refine ⟨hF.smul _, hI.smul k, le_of_eq ?_⟩
  have h := d.natAbsEqMul2 (k : ℝ≥0) 0 y
  rw [APF.L2F.natAbsEqX] at h
  rw [h, NNReal.coe_natCast]
/-- 由arithInlCond_2推出ArithInlCondCond_7。 -/
theorem arithInlCond_8 : ArithInlCondCond_7 := fun _ _ => arithInlCond_2
/-- 由smulLeOfEq推出ArithInlCondCond_6。 -/
theorem arithInlCond_7 : ArithInlCondCond_6 := fun _ _ => smulLeOfEq
end Arithmetic.E.InlH.WinWt.SmH
end

/- P.M87947 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
namespace Arithmetic.E.InlH.WinWt.SubmPrimesCond_3
open Arithmetic.E Arithmetic.E.InlH
/-- 逐步推得该结论。 -/
theorem hBCard_2 : HeightTransferCond_49 := by
  intro hV _ A d n S σ _ _ τ _ _ Z Y v y e p m m' Φ hT hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP logHt8 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at logHt8
    obtain ⟨hs, hc⟩ := hM P hP logHt8.2
    exact hT P hP logHt8.1 _ (hH _ Z E p Y (Φ P) hE hs hc)
end Arithmetic.E.InlH.WinWt.SubmPrimesCond_3
end

/- P.M81756 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
namespace Arithmetic.E.InlH.WinWt.SubmPrimesCond_4
open Arithmetic.E Arithmetic.E.InlH
/-- 改写后证明SubmPrimesCond_4。 -/
theorem distLeMul_48 : SubmPrimesCond_4 := by
  intro A d n S σ _ _ Z w y e p m f mvPolynomialPowerSeries hL hc h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  rw [hc P hP]
  exact ((hL P hP).dist_le_mul _ _).trans (by simpa using h P hP logHt8 E hE)
/-- 由distLeMul_48推出SubmMCondCond_2。 -/
theorem arithInlCond_4 : SubmMCondCond_2 := fun _ _ => distLeMul_48
end Arithmetic.E.InlH.WinWt.SubmPrimesCond_4
end

/- P.M60342 -/
/- 在各素数处传递剩余近似与距离界。 -/
section
namespace Arithmetic.E.InlH.WinWt.ArithInlCondCond_3
open Arithmetic.E Arithmetic.E.InlH
/-- 由hP推出ArithInlCondCond_3。 -/
theorem zModZeta : ArithInlCondCond_3 := by
  intro A d n S σ _ _ a
  refine ⟨fun P hP E g hU => (S.lam3 P hP).zMod_5 E a g hU, fun P hP E g hU => ?_⟩
  obtain ⟨κ₁, l, hz⟩ := (S.exact P hP).zeta
  exact hz.zMod_5 E a g hU
/-- 由zModZeta推出该结论。 -/
theorem arithInlCond_5 : HeightTransferCond_51 := fun _ _ => zModZeta
end Arithmetic.E.InlH.WinWt.ArithInlCondCond_3
end

/- P.M19802 -/
/- 估计数域上用消失条件构造的格表达式。 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.ConstTuple.AtomDep.Over
open APF APF.PPM.WCP MvPolynomial NumberField Arithmetic.AllDegreesForm Arithmetic.AllDegreesForm.IntegerPrimeVanishingCriterion
open APF.PPM (sm6 finrankAux)
variable [CardAbs]
namespace CardPrimeCond_4
section lists
/-- 用归纳法证明乘积恒等式。 -/
theorem sumEq_80 {α : Type} (L : List α) (w c : α → ℝ) (D : ℝ) (h : ∀ f ∈ L, c f = D) :
    (L.map fun f => w f * c f).sum = (L.map w).sum * D := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih (fun f hf => h f (List.mem_cons_of_mem a hf)), h a (by simp), add_mul]
/-- 用归纳法证明L.filter恒等式。 -/
theorem filterEqSum {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]
/-- 改写后证明Finset.univ恒等式。 -/
theorem univEq_6 {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [filterEqSum, Finset.sum_filter]
  exact Finset.sum_map_toList _ _
end lists
section specIdentity
variable {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
  {y : V → ι → WittField p}
/-- 由h1推出evalSubmSubfield非负。 -/
theorem depNonneg_3 (h1 : PrimeDepCond_7) (x x' : sm6 (IhCases ι V)) : 0 ≤ evalSubmSubfield p dep N y x x' :=
  (h1 p dep N y x x' x').2.2.1
/-- 由h1推出evalSubmSubfield为零。 -/
theorem depEqZero_11 (h1 : PrimeDepCond_7) {x x' : sm6 (IhCases ι V)}
    (h : submDep_8 p dep N y x' ≤ submDep_8 p dep N y x) :
    evalSubmSubfield p dep N y x x' = 0 :=
  (h1 p dep N y x x' x').2.2.2.2.1 h
/-- 由h1推出evalSubmSubfield的上界。 -/
theorem depBound_19 (h1 : PrimeDepCond_7) (x x' x'' : sm6 (IhCases ι V)) :
    evalSubmSubfield p dep N y x x'' ≤ evalSubmSubfield p dep N y x x' + evalSubmSubfield p dep N y x' x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.1
/-- 由h1推出交的上界。 -/
theorem depBound_18 (h1 : PrimeDepCond_7) (x x' x'' : sm6 (IhCases ι V)) :
    evalSubmSubfield p dep N y x (x' ⊓ x'') ≤ evalSubmSubfield p dep N y x x' + evalSubmSubfield p dep N y x x'' :=
  (h1 p dep N y x x' x'').2.2.2.2.2.2.1
/-- 改写后证明submDep_8的上界。 -/
theorem submDepBound_9 (hloc : PrimeDepCond_4) {v w : V} {T T' : Finset ι} {θ : ℝ} (hT : T ⊆ T')
    (hc : ∀ l ∈ T, y v l = y w l) :
    submDep_8 p dep N y (.atom (.t v T θ)) ≤ submDep_8 p dep N y (.atom (.t w T' θ)) := by
  show (smDep4 dep _ (y v) (valLtOne2 T) (θ * N)).comap (smDep5 p dep (ResGeo.PFC p) N).subtype ≤
    (smDep4 dep _ (y w) (valLtOne2 T') (θ * N)).comap (smDep5 p dep (ResGeo.PFC p) N).subtype
  exact Submodule.comap_mono (hloc p dep (y v) (y w) T T' (θ * N)
      (fun l hl _ _ => by rw [hc l hl]) hT)
omit [Fintype ι] in
/-- 用归纳法证明submDep_8的上界。 -/
theorem submDepBound_11 {x₀ b : sm6 (IhCases ι V)} {l : List (sm6 (IhCases ι V))} (hb : b ∈ l) :
    submDep_8 p dep N y (sm6.sm45 x₀ l) ≤ submDep_8 p dep N y b := by
  induction l with
  | nil => simp at hb
  | cons a t ih =>
    change submDep_8 p dep N y a ⊓ submDep_8 p dep N y (sm6.sm45 x₀ t) ≤ submDep_8 p dep N y b
    rcases List.mem_cons.1 hb with rfl | h
    · exact inf_le_left
    · exact inf_le_right.trans (ih h)
end specIdentity
/-- 改写后证明乘积的上界。 -/
theorem sumLeRel {ι V : Type} {len : sm6 (IhCases ι V) → sm6 (IhCases ι V) → ℝ} {r : SmRules ι V} {o : V}
    {dp : V → ι → ℝ} {e D : ℝ}
    (hR : ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g *
          (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + e)
    (hP : ∀ f ∈ r.pl, len r.S f.P = D) (hz : ∀ f ∈ r.pl, len r.S (.atom (.t r.z {f.ϖ} r.θ)) = 0) :
    ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) * len r.S (r.K o) ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D + e := by
  have h : (r.pl.map fun f => dp r.z f.ϖ * f.g *
      (len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum =
      (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * D :=
    sumEq_80 r.pl (fun f => dp r.z f.ϖ * f.g)
        (fun f => len r.S f.P + len r.S (.atom (.t r.z {f.ϖ} r.θ))) D
      (fun f hf => by simp only [hP f hf, hz f hf, add_zero])
  rw [h] at hR
  exact hR
section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}
omit [Fintype ι] [Fintype κ] [Fintype φ] in
/-- 由整数约束推出subgroupAux_11的上界。 -/
theorem addBound_32 (hn : 0 < n) (l : sgA ι κ φ s) : subgroupAux_11 ι κ φ n s l ≤ n := by
  rcases l with m | c | castGt | matrixMvPoly | u <;> simp [subgroupAux_11]; omega
/-- 化简后证明属于subgroupAux_10。 -/
theorem inrMemSubgroup (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : sgA ι κ φ s) ∈ (subgroupAux_10 κ i : Finset (sgA ι κ φ s)) := by
  simp [subgroupAux_10]
/-- 化简后证明subgroupAux_10的包含关系。 -/
theorem subgroupInclusion {i j : Fin s} (h : j ≤ i) : (subgroupAux_10 κ j : Finset (sgA ι κ φ s)) ⊆ subgroupAux_10 κ i := by
  intro l hl
  rcases l with m | c | castGt | ⟨j', m⟩ | u <;> simp [subgroupAux_10] at hl ⊢
  exact hl.trans h
/-- 化简后证明subgroupAux_29的包含关系。 -/
theorem subgroupInclusion_2 (i : Fin s) : (subgroupAux_29 κ : Finset (sgA ι κ φ s)) ⊆ subgroupAux_10 κ i := by
  intro l hl
  rcases l with m | c | castGt | ⟨j', m⟩ | u <;> simp [subgroupAux_10, subgroupAux_29] at hl ⊢
end spec
section values
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
omit [Fintype κ] in
/-- 化简后证明valuesAux恒等式。 -/
theorem valuesValuationBound {z : ι → WittField p} {ρ : κ → MvPolynomial ι (WittField p)} {pl : ℕ → ι}
    {v w : elim6 ι s (trEnd ι n s k)} {l : sgA ι κ Unit s}
    (h : elimTraceEnd_2 (s := s) (k := k) n z ρ pl v l = elimTraceEnd_2 (s := s) (k := k) n z ρ pl w l) :
    valuesAux (s := s) (k := k) n z ρ pl v l = valuesAux (s := s) (k := k) n z ρ pl w l := by
  simp only [valuesAux, Pt.valBd3, h]
/-- 化简后证明elimTraceEnd_2恒等式。 -/
theorem inrInl_29 (z : ι → WittField p) (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι)
    {i j : Fin s}
    (h : j ≤ i) (l : sgA ι κ Unit s) (hl : l ∈ (subgroupAux_10 κ j : Finset (sgA ι κ Unit s))) :
    elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl j)) l =
        elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u
  all_goals first
    | rfl
    | (simp [subgroupAux_10] at hl; simp [elimTraceEnd_2, hl, hl.trans h])
/-- 化简后证明elimTraceEnd_2恒等式。 -/
theorem inlInr_67 (z : ι → WittField p) (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι)
    (i : Fin s)
    (l : sgA ι κ Unit s) (hl : l ∈ (subgroupAux_29 κ : Finset (sgA ι κ Unit s))) :
    elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inl ()) l =
        elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u <;> simp [subgroupAux_29] at hl <;> rfl
/-- 定义subgroupMvPoly_2的取值规则。 -/
def subgroupMvPoly_2 {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι) (i : Fin s) :
    sgA ι κ Unit s → MvPolynomial (Fin d) (WittField p)
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, _))) => X (e (pl j))
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0
omit [Fintype κ] in
/-- 化简后证明求值恒等式。 -/
theorem evalEq_162 {d : ℕ} (e : ι ≃ Fin d) (z : ι → WittField p)
    (ρ : κ → MvPolynomial ι (WittField p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (trEnd ι n s k + 1)) (l : sgA ι κ Unit s) :
    eval (fun a => ((g (e.symm a) : ℕ) : WittField p)) (subgroupMvPoly_2 e ρ pl i l) =
      elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [subgroupMvPoly_2, elimTraceEnd_2] <;>
      (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]
omit [Fintype κ] in
/-- 化简后证明求值恒等式。 -/
theorem evalEq_160 {d : ℕ} (e : ι ≃ Fin d) {z : ι → WittField p}
    {ρ : κ → MvPolynomial ι (WittField p)}
    (pl : ℕ → ι) (i : Fin s) (hρ : ∀ c, eval z (ρ c) = 0) (l : sgA ι κ Unit s) :
    eval (fun a => z (e.symm a)) (subgroupMvPoly_2 e ρ pl i l) =
      elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u <;> simp only [subgroupMvPoly_2, elimTraceEnd_2] <;>
      (try split_ifs) <;>
    simp [eval_rename, Function.comp_def, hρ]
end values
section main
variable {ι κ : Type} [Fintype ι] [Fintype κ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]
/-- 由submDepBound_9推出submDep_8的上界。 -/
theorem submDepValues_2 (hloc : PrimeDepCond_4) (z : ι → WittField p) (ρ : κ → MvPolynomial ι (WittField p))
    (pl : ℕ → ι) (N : ℝ)
    (i : Fin s) :
    submDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)
        (natAddZeta (ι := ι) (φ := Unit) (s := s) (k := k) κ n) ≤
      submDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)
          (submSubgroup_2 (ι := ι) (φ := Unit) (k := k) κ n i) :=
  submDepBound_9 hloc (subgroupInclusion_2 i) (fun l hl => valuesValuationBound (inlInr_67 z ρ pl i l hl))
/-- 由submDepBound_9推出submDep_8的上界。 -/
theorem submDepValues_3 (hloc : PrimeDepCond_4) (z : ι → WittField p) (ρ : κ → MvPolynomial ι (WittField p))
    (pl : ℕ → ι) (N : ℝ)
    {i j : Fin s} (h : j ≤ i) :
    submDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)
        (submSubgroup_2 (ι := ι) (φ := Unit) (k := k) κ n j) ≤
      submDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)
          (submSubgroup_2 (ι := ι) (φ := Unit) (k := k) κ n i) :=
  submDepBound_9 hloc (subgroupInclusion h) (fun l hl => valuesValuationBound (inrInl_29 z ρ pl h l hl))
/-- 逐点验证submDep_8的上界。 -/
theorem submDepValues (hspanA : PrimeDepCond_8 CardAbs.normLePow) (hL : toAffPt2 ι κ Unit n s k) (hk : 1 ≤ k)
    (hn : 0 < n) {z : ι → WittField p} {ρ : κ → MvPolynomial ι (WittField p)} (pl : ℕ → ι)
    (hρ : ∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) (hp : CardAbs.sz k < p) {N : ℝ}
    (hN : (CardAbs.sz k : ℝ) ≤ N)
    (i : Fin s) :
    submDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)
        (singleLe (ι := ι) (φ := Unit) (k := k) κ n i) ≤
      submDep_8 p (subgroupAux_11 ι κ Unit n s) N (valuesAux (s := s) (k := k) n z ρ pl)
          (submSubgroup_2 (ι := ι) (φ := Unit) (k := k) κ n i) := by
  have hθ := hL.pos
  have hR : (0 : ℝ) < CardAbs.sz k := by exact_mod_cast
                                           (show 0 < CardAbs.sz k by have := CardAbs.exists_ne_zero_ne_one k; omega)
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le hR hN
  have hspecA : CardAbs.normLePow (Fintype.card ι) n (intermediateFieldAux_7 k s) < p := lt_trans hL.normLePow hp
  have hM : ((k : ℕ) : ℝ) * N ≤ ((intermediateFieldAux_7 k s : ℕ) : ℝ) * (intermediateFieldAux_2 k s * N) := by
    have h0 : (k : ℝ) / intermediateFieldAux_2 k s ≤ intermediateFieldAux_7 k s := Nat.le_ceil _
    rw [div_le_iff₀ hθ] at h0
    nlinarith
  set e := Fintype.equivFin ι
  have hdegAux : ∀ l, (subgroupMvPoly_2 e ρ pl i l).totalDegree ≤ k := by
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
    · simp only [subgroupMvPoly_2, totalDegree_X]; exact hk
    · exact (totalDegree_rename_le _ _).trans (hρ c).1
    · simp only [subgroupMvPoly_2, totalDegree_X]; exact hk
    · simp only [subgroupMvPoly_2]
      split_ifs
      · rw [totalDegree_X]; exact hk
      · simp
    · simp [subgroupMvPoly_2]
  intro q hq
  change (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) ∈ smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p)
    (valuesAux (s := s) (k := k) n z ρ pl (.inr (.inl i))) (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldAux_2 k s * N)
  have hQ : (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) ∈ smDep p (subgroupAux_11 ι κ Unit n s)
      (ResGeo.PFC p) 1 N :=
    depIffSupp.2 fun a ha => (depIffSupp4.1 q.2 a ha).le
  have hgr : ∀ ω : Fin (Fintype.card ι) → ℤ,
      (∀ a, 0 ≤ ω a ∧ ω a ≤ CardAbs.normLePow (Fintype.card ι) n (intermediateFieldAux_7 k s)) →
      (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) ∈ smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p)
        (Pt.valBd3 (fun l => n - subgroupAux_11 ι κ Unit n s l) fun l =>
            eval (fun a => ((ω a : ℤ) : WittField p)) (subgroupMvPoly_2 e ρ pl i l))
        (valLtOne2 (subgroupAux_10 κ i)) (intermediateFieldAux_2 k s * N + intermediateFieldAux_2 k s * N) := by
    intro ω hω
    let g₀ : ι → Fin (resultantIffRoots ι n s k + 1) := fun m =>
      ⟨(ω (e m)).toNat, Nat.lt_succ_of_le (Int.toNat_le.2 (hω _).2)⟩
    let g : ι → Fin (trEnd ι n s k + 1) := traceEnd_2 g₀
    have hg : ∀ a, ((ω a : ℤ) : WittField p) = ((g (e.symm a) : ℕ) : WittField p) := by
      intro a
      have h0 : ((g (e.symm a) : ℕ) : ℤ) = ω a := by
        conv_rhs => rw [← e.apply_symm_apply a]
        exact Int.toNat_of_nonneg (hω _).1
      rw [← h0, Int.cast_natCast]
    have htRank : (fun l => eval (fun a => ((ω a : ℤ) : WittField p)) (subgroupMvPoly_2 e ρ pl i l)) =
        elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) := by
      funext l
      simp only [hg]
      exact evalEq_162 e z ρ pl i g l
    rw [htRank]
    unfold singleLe at hq
    have hmem := submDepBound_11 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (N := N)
      (y := valuesAux (s := s) (k := k) n z ρ pl) (List.mem_map.2 ⟨g₀, by simp, rfl⟩) hq
    change (q : psIdl (ResGeo.PFC p) (subgroupAux_11 ι κ Unit n s)) ∈ smDep4 (subgroupAux_11 ι κ Unit n s) (ResGeo.PFC p)
      (valuesAux (s := s) (k := k) n z ρ pl (.inr (.inr (i, g)))) (valLtOne2 (subgroupAux_10 κ i))
          (2 * intermediateFieldAux_2 k s * N) at hmem
    rwa [show 2 * intermediateFieldAux_2 k s * N = intermediateFieldAux_2 k s * N + intermediateFieldAux_2 k s * N by ring] at hmem
  have key := hspanA (Fintype.card ι) n (intermediateFieldAux_7 k s) p hspecA (sgA ι κ Unit s) (subgroupAux_11 ι κ Unit n s)
    (subgroupMvPoly_2 e ρ pl i) k (subgroupAux_10 κ i) N (intermediateFieldAux_2 k s * N) (intermediateFieldAux_2 k s * N) q (addBound_32 hn) hdegAux
    (mul_pos hθ hNpos) hM hQ hgr (fun a => z (e.symm a))
  have hEvalEq_14 : (fun l => eval (fun a => z (e.symm a)) (subgroupMvPoly_2 e ρ pl i l)) =
      elimTraceEnd_2 (s := s) (k := k) n z ρ pl (.inr (.inl i)) :=
    funext (evalEq_160 e pl i fun c => (hρ c).2)
  rw [hEvalEq_14] at key
  exact key
end main
section valEqZero23
/-- 用幂运算定义mvPolyAux_82。 -/
def mvPolyAux_82 (k : ℕ) : ℝ := (k : ℝ) ^ 2 / (3 * eCCore k)
/-- 由比值定义lenAux_5。 -/
def lenAux_5 (k s : ℕ) : ℝ := 1 / ((CardAbs.sz k : ℝ) * (mvPolyBound k s 1 * eCCore k))
/-- 由hk0Aux推出eCCore为正。 -/
theorem valuePos_28 {k : ℕ} (hk : 1 ≤ k) : 0 < eCCore k := by
  have hk0Aux : (0 : ℝ) < k := by exact_mod_cast hk
  unfold eCCore
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos hk0Aux 2))
/-- 由多项式不等式推出幂至多为一。 -/
theorem powLeOne {k : ℕ} (hk : 1 ≤ k) : eCCore k / (k : ℝ) ^ 2 ≤ 1 := by
  have hk1Aux : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1Aux
  rw [div_le_one (by linarith)]
  unfold eCCore
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith
/-- 化简后证明mvPolyBound为正。 -/
theorem valuePos_24 {k s j : ℕ} (hk : 1 ≤ k) (hj : j ≠ 0) : 0 < mvPolyBound k s j := by
  have hk0Aux : (0 : ℝ) < k := by exact_mod_cast hk
  unfold mvPolyBound
  simp only [hj, ↓reduceIte]
  apply mul_pos
  · unfold mvPolyGt
    exact div_pos one_pos (mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) hk0Aux))
  · exact pow_pos (div_pos (valuePos_28 hk) (pow_pos hk0Aux 2)) _
/-- 由整数约束推出mvPolyBound的上界。 -/
theorem unfoldIfNegLe {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : mvPolyBound k s 1 ≤ mvPolyBound k s j := by
  unfold mvPolyBound
  simp only [one_ne_zero, show j ≠ 0 by omega, ↓reduceIte]
  apply mul_le_mul_of_nonneg_left _ (by unfold mvPolyGt; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (valuePos_28 hk).le (sq_nonneg _)) (powLeOne hk) (by omega)
end valEqZero23
end CardPrimeCond_4
open CardPrimeCond_4 in
/-- 用归纳法证明CardPrimeCond_4。 -/
theorem hspanValuePos : CardPrimeCond_4 := by
  intro h1 hloc hspanA ι κ _ _ n s k hι hκ hn hnk hL p _ z ρ pl x N dp dq hρ hp hN hPowBound_4 hdpCore hMatBd hR
  have hsk := hL.le
  have hk : 1 ≤ k := by omega
  have he := valuePos_28 hk
  have hc1 : 0 < mvPolyBound k s 1 := valuePos_24 hk one_ne_zero
  have hR0Aux : (0 : ℝ) < CardAbs.sz k := by exact_mod_cast
                                                (show 0 < CardAbs.sz k by have := CardAbs.exists_ne_zero_ne_one k; omega)
  have hA : 0 ≤ mvPolyAux_82 k := div_nonneg (sq_nonneg _) (by linarith)
  have hE : 0 ≤ lenAux_5 k s := (one_div_pos.2 (mul_pos hR0Aux (mul_pos hc1 he))).le
  set Y := valuesAux (s := s) (k := k) n z ρ pl
  have hInrEq_19 : ∀ (i : Fin s) (f : Unit), dp (.inr (.inl i)) (.inr (.inr (.inl (i, f)))) =
      dq i f := by
    intro i f
    cases f
    exact hdpCore i
  let r : ℕ → ℝ := fun j =>
    if h : j < s then evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n ⟨j, h⟩) (sgElim κ n x ⟨j, h⟩) else 0
  have hrj : ∀ i : Fin s, r i = evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n i) (sgElim κ n x i) :=
    fun i => by simp only [r, i.2, ↓reduceDIte]
  have hr0 : ∀ j, 0 ≤ r j := by
    intro j
    simp only [r]
    split_ifs
    · exact depNonneg_3 h1 _ _
    · exact le_rfl
  have hSYCore : ∀ i : Fin s, evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n i) (natAddZeta κ n) = 0 :=
    fun i => depEqZero_11 h1 (submDepValues_2 hloc z ρ pl N i)
  have ext4 : ∀ i j : Fin s, j ≤ i → evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n i) (submSubgroup_2 κ n j) = 0 :=
    fun i j h => depEqZero_11 h1 (submDepValues_3 hloc z ρ pl N h)
  have hSLeSubmCompletion : ∀ i : Fin s, evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n i) (singleLe κ n i) = 0 :=
    fun i => depEqZero_11 h1 (submDepValues hspanA hL hk hn pl hρ hp hN i)
  have hpre : ∀ (i : Fin s) (j : ℕ), j ≤ i →
      evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n i) (subgroupElim_3 κ n x j) ≤ ∑ j' ∈ Finset.range j, r j' := by
    intro i j
    induction j with
    | zero =>
      intro _
      rw [Finset.sum_range_zero]
      exact (hSYCore i).le
    | succ j ih =>
      intro hj
      have hi := i.2
      have hjs : j < s := by omega
      have hji : (⟨j, hjs⟩ : Fin s) ≤ i := show j ≤ (i : ℕ) by omega
      rw [subgroupElim_3]
      simp only [hjs, ↓reduceDIte]
      rw [Finset.sum_range_succ]
      refine (depBound_18 h1 _ _ _).trans ?_
      have h2' := depBound_19 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (N := N) (y := Y) h1
          (submSubgroup_2 κ n i)
        (submSubgroup_2 κ n ⟨j, hjs⟩) (sgElim κ n x ⟨j, hjs⟩)
      rw [ext4 i ⟨j, hjs⟩ hji, zero_add, ← hrj] at h2'
      exact add_le_add (ih (by omega)) h2'
  have hstepA : ∀ i : Fin s, r i ≤ mvPolyAux_82 k * ∑ j ∈ Finset.range i, r j + lenAux_5 k s := by
    intro i
    rw [hrj i]
    have hD : evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n) ≤
        ∑ j ∈ Finset.range i, r j := by
      refine (depBound_18 h1 _ _ _).trans ?_
      rw [hSYCore i, add_zero]
      refine (depBound_18 h1 _ _ _).trans ?_
      rw [hSLeSubmCompletion i, add_zero]
      exact hpre i i le_rfl
    have hD0 := depNonneg_3 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (N := N) (y := Y) h1 (submSubgroup_2 κ n i)
      (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n)
    have hClosedBallMembership := depNonneg_3 (p := p) (dep := subgroupAux_11 ι κ Unit n s) (N := N) (y := Y) h1 (submSubgroup_2 κ n i)
        (sgElim κ n x i)
    have hmem : subgroupElim_4 κ n x i (subgroupElim_3 κ n x i) ∈ (subgroupElim_2 ι κ Unit n s k x).rules :=
      List.mem_map.2 ⟨i, List.mem_finRange i, rfl⟩
    have hsum : ((subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).pl.map fun f =>
        dp (subgroupElim_4 κ n x i (subgroupElim_3 κ n x i)).z f.ϖ * f.g).sum =
        ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f) := by
      simp only [subgroupElim_4, List.map_map, Function.comp_def, hInrEq_19]
      exact univEq_6 _ _
    have hrule : ((∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
          dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) - intermediateFieldAux_14 k s (i + 1) (subEvalEq x i)) *
          evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n i) (sgElim κ n x i) ≤
        (∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
            dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)) *
          evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n) + 1 /
              (CardAbs.sz k : ℝ) := by
      have h := sumLeRel (len := evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y)
          (o := (.inl () : elim6 ι s (trEnd ι n s k)))
        (dp := dp) (e := 1 / (CardAbs.sz k : ℝ))
        (D := evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n))
            (hR _ hmem)
        (fun f hf => by obtain ⟨pairEq, -, rfl⟩ := List.mem_map.1 hf; rfl)
        (fun f hf => by
          obtain ⟨pairEq, -, rfl⟩ := List.mem_map.1 hf
          exact depEqZero_11 h1 (submDepBound_9 hloc
              (Finset.singleton_subset_iff.2 (inrMemSubgroup i i pairEq))
            (fun l _ => rfl)))
      rw [hsum] at h
      exact h
    have hXAux_2 := hMatBd.2.2 i
    have hc : mvPolyBound k s 1 ≤ mvPolyBound k s (i + 1) := unfoldIfNegLe hk (by omega)
    have hcpos : 0 < mvPolyBound k s (i + 1) := valuePos_24 hk (by omega)
    set S0 := ∑ f ∈ Finset.univ.filter (fun f => x.2.2.2 i f = true),
        dq i f * maxIntermediateField k s (i + 1) (x.2.2.1 i f)
    set X := evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n i) (sgElim κ n x i)
    set D := evalSubmSubfield p (subgroupAux_11 ι κ Unit n s) N Y (submSubgroup_2 κ n i) (subgroupElim_3 κ n x i ⊓ singleLe κ n i ⊓ natAddZeta κ n)
    set sr5 := ∑ j ∈ Finset.range i, r j
    set c := mvPolyBound k s (i + 1)
    have h3 : c * eCCore k * X ≤ c * (k : ℝ) ^ 2 / 3 * sr5 + 1 / (CardAbs.sz k : ℝ) := by
      have h4 : c * eCCore k * X ≤ (S0 - intermediateFieldAux_14 k s (i + 1) (subEvalEq x i)) * X :=
        mul_le_mul_of_nonneg_right (by linarith [hMatBd.2.1 i]) hClosedBallMembership
      have h5 : S0 * D ≤ c * (k : ℝ) ^ 2 / 3 * sr5 :=
          mul_le_mul hXAux_2 hD hD0 (div_nonneg (mul_nonneg hcpos.le (sq_nonneg _)) (by norm_num))
      linarith
    have hce : 0 < c * eCCore k := mul_pos hcpos he
    apply le_of_mul_le_mul_left ?_ hce
    have e1 : c * eCCore k * (mvPolyAux_82 k * sr5 + lenAux_5 k s) =
        c * (k : ℝ) ^ 2 / 3 * sr5 + c / ((CardAbs.sz k : ℝ) * mvPolyBound k s 1) := by
      have heAux : eCCore k ≠ 0 := he.ne'
      have hOneLeC_3 : mvPolyBound k s 1 ≠ 0 := hc1.ne'
      have hR' : (CardAbs.sz k : ℝ) ≠ 0 := hR0Aux.ne'
      unfold mvPolyAux_82 lenAux_5
      field_simp
    have e2 : 1 / (CardAbs.sz k : ℝ) ≤ c / ((CardAbs.sz k : ℝ) * mvPolyBound k s 1) := by
      rw [div_le_div_iff₀ hR0Aux (mul_pos hR0Aux hc1)]
      nlinarith
    rw [e1]
    linarith
  have hExp4 : ∀ j, j ≤ s → ∑ j' ∈ Finset.range j, r j' + lenAux_5 k s ≤
      (mvPolyAux_82 k + 2) ^ j * lenAux_5 k s := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hjs : j < s := by omega
      have h' : r j ≤ mvPolyAux_82 k * ∑ j' ∈ Finset.range j, r j' + lenAux_5 k s := hstepA ⟨j, hjs⟩
      have hS0 : 0 ≤ ∑ j' ∈ Finset.range j, r j' := Finset.sum_nonneg fun j _ => hr0 j
      have h4 := mul_le_mul_of_nonneg_left (ih (by omega))
          (by linarith : (0 : ℝ) ≤ mvPolyAux_82 k + 2)
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_nonneg hA hE]
  intro i
  have h5 := hstepA i
  have h6Aux := hExp4 i (le_of_lt i.2)
  have hS0 : 0 ≤ ∑ j ∈ Finset.range i, r j := Finset.sum_nonneg fun j _ => hr0 j
  have h7 := mul_le_mul_of_nonneg_left h6Aux (by linarith : (0 : ℝ) ≤ mvPolyAux_82 k + 2)
  have bAux_3 : arithConstantTuple k s i / (CardAbs.sz k : ℝ) = (mvPolyAux_82 k + 2) ^ ((i : ℕ) + 1) * lenAux_5 k s := by
    unfold arithConstantTuple mvPolyAux_82 lenAux_5
    rw [mul_one_div, div_div]
    ring
  rw [bAux_3, ← hrj i, pow_succ]
  nlinarith [mul_nonneg hA hE]
end Arithmetic.ConstTuple.AtomDep.Over
end
end
