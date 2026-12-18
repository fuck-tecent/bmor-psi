import Conjectures.Goldbach.AlreadFourTerm.Abc.PairCounting
/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 形式系统 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M83151 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.PowSqLe
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
theorem expLeCard2 {n : ℕ} {σ : Type} [Fintype σ] (J t real18 : ℝ) (z : σ → ℝ)
    (hJA : 20 ≤ J) (diffExp : Real.log J ≤ t) (ht : 11 * (n : ℝ) + 20 ≤ t) (hValueNonneg_30 : real18 = 11 * t)
    (hz : ∀ α, t ^ 2 ≤ z α) (hcard : (Fintype.card σ : ℝ) ≤ J) :
    ∑ α, 2 * Real.exp (n * real18 - z α) ≤ J⁻¹ := by
  have hJ0Aux : 0 < J := by linarith
  have hLog9 : 0 ≤ Real.log J := Real.log_nonneg (by linarith)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have ht0Aux : 0 ≤ t := by linarith
  have h3 : 3 * Real.log J = Real.log (J ^ 3) := by rw [Real.log_pow]; norm_num
  have hw : Real.exp (-(3 * Real.log J)) = (J ^ 3)⁻¹ := by
    rw [Real.exp_neg, h3, Real.exp_log (by positivity)]
  have htermA : ∀ α, 2 * Real.exp (n * real18 - z α) ≤ 2 * (J ^ 3)⁻¹ := by
    intro α
    rw [← hw]
    have h1 : (n : ℝ) * real18 - z α ≤ -(3 * Real.log J) := by
      rw [hValueNonneg_30]
      have := hz α
      nlinarith [mul_nonneg ht0Aux (sub_nonneg.2 ht)]
    have := Real.exp_le_exp.mpr h1
    linarith
  have hc0 : (0 : ℝ) ≤ 2 * (J ^ 3)⁻¹ := by positivity
  calc ∑ α, 2 * Real.exp (n * real18 - z α) ≤ ∑ _α : σ, 2 * (J ^ 3)⁻¹ :=
        Finset.sum_le_sum fun α _ => htermA α
    _ = (Fintype.card σ : ℝ) * (2 * (J ^ 3)⁻¹) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ J * (2 * (J ^ 3)⁻¹) := mul_le_mul_of_nonneg_right hcard hc0
    _ = 2 / J * J⁻¹ := by field_simp <;> ring
    _ ≤ 1 * J⁻¹ := by
        have : 2 / J ≤ 1 := by rw [div_le_one hJ0Aux]; linarith
        exact mul_le_mul_of_nonneg_right this (inv_nonneg.2 hJ0Aux.le)
    _ = J⁻¹ := one_mul _
theorem hclosureHcard_2 (hR : HeightTransferSubmodCond) : SubmodContainsSpecialLinear_4 := by
  obtain ⟨hclosureImpl, -⟩ := hR
  intro A d n S σ _ _ b C J t Z z π hN hB hC hz hcard
  have h := hclosureImpl S Z z π hC
  have hs := expLeCard2 (n := n) J t S.real18 z hB.hJBound hB.logBd7 hB.hPowBd14.2.1 hN.real18 hz hcard
  unfold FamA Frobenius.EvalGtNcard at h ⊢
  obtain ⟨B, hBc, hq⟩ := h
  refine ⟨B, hBc, fun P hP logHt8 => ?_⟩
  obtain ⟨E, hE1, hE2Aux⟩ := hq P hP logHt8
  exact ⟨E, hE1, hE2Aux.trans (by linarith)⟩
theorem hclosureHcard : ArithInlCondCond_4 := fun _ _ hR => hclosureHcard_2 hR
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
  have hs2Aux : 0 ≤ s ^ 2 := by positivity
  constructor
  · have e : s ^ 3 = s ^ 2 * s := by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left memComplSingletonIff_2 hs2Aux, mul_le_mul_of_nonneg_left hExpBd9 hs2Aux]
  · nlinarith [mul_le_mul_of_nonneg_left hExpBd9 hs0]
theorem cardEq_129 {A : AGG} {d : ArakDeg A} {n : ℕ} (S : Frobenius d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    htKImpl S z a = (1 + S.hL) * ∑ α, eNNRealLeMetric n S.κ (fun j => a (α, j)) * z α + S.logAck * ∑ x, (a x : ℝ) +
      Fintype.card (σ × Fin n) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) := by
  unfold htKImpl
  congr 1
  simp only [Ultralimits.eNNRealLeMetric, Finset.mul_sum, Finset.sum_mul, Fintype.sum_prod_type]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring
theorem eNNRealEq_2 {n : ℕ} {σ : Type} [Fintype σ] (κ : ℝ) (z : σ → ℝ) (a : σ × Fin n → ℝ≥0) :
    ∑ α, eNNRealLeMetric n κ (fun j => a (α, j)) * z α = ∑ x : σ × Fin n, (a x : ℝ) * (((x.2 : ℕ) + 1) * κ * z x.1) := by
  simp only [Ultralimits.eNNRealLeMetric, Finset.sum_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun j _ => ?_
  ring
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem hcardCastNonneg (hW : MaxCondCardCondCond) (hR : HeightTransferSubmodCond) : SubmodContainsSpecialLinear_3 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hNS⟩ := hW
  obtain ⟨-, -, -, -, -, -, -, -, hBddUniv, -, symplecticGroupAux_18, -⟩ := hR
  intro A d n S σ _ _ b C J t Z z π a hN hB hz hπ hcard ha
  obtain ⟨-, htrAux, hCardEqBy⟩ := hNS S b C J t hN hB
  have hn0Aux : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hTol := hB.hPowBd14.2.1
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
    (Finset.single_le_sum (f := fun y => (a y : ℝ)) (fun y _ => (a y).2) (Finset.mem_univ x)).trans ha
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
  have hz' : ∀ α, z α ∈ S.sizes ∧ Sized (Z α) (z α) (max π 0) := fun α =>
    ⟨(hz α).1, (hz α).2.1, (hz α).2.2.trans (le_max_left _ _)⟩
  have hq0Aux : 0 ≤ S.real26 + max π 0 + J ^ (-1 / 3 : ℝ) := by
    have := hN.real26.1; have := le_max_right π 0; linarith
  have hq1Aux : S.real26 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 2 * J ^ (-1 / 3 : ℝ) := by
    have := hN.real26.2; linarith
  have coeffAux_59 : S.real26 + max π 0 + J ^ (-1 / 3 : ℝ) ≤ 1 / 2 := by linarith
  have hρ := hN.hEvenA
  have hr : ∀ x, ⌈(a x : ℝ) * S.hEvenA⌉₊ + 1 ≤ ⌈t ^ 3 * (S.hEvenA : ℝ)⌉₊ + 1 := fun x =>
    Nat.add_le_add_right (Nat.ceil_mono (mul_le_mul_of_nonneg_right (hax x) (Nat.cast_nonneg _))) 1
  have hrR : ((⌈t ^ 3 * (S.hEvenA : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ t ^ (b + 8) + 2 := by
    have h1 := Nat.ceil_lt_add_one (mul_nonneg (pow_nonneg ht0Aux 3) (Nat.cast_nonneg S.hEvenA))
    have h2 : t ^ 3 * (S.hEvenA : ℝ) ≤ t ^ (b + 8) := by
      calc t ^ 3 * (S.hEvenA : ℝ) ≤ t ^ 3 * t ^ (b + 5) := mul_le_mul_of_nonneg_left hρ (by positivity)
        _ = t ^ (b + 8) := by ring
    push_cast
    linarith
  have hKr : (((Fintype.card (σ × Fin n)) * (⌈t ^ 3 * (S.hEvenA : ℝ)⌉₊ + 1) : ℕ) : ℝ) ≤ t ^ (b + 16) := by
    rw [Nat.cast_mul]
    have h1 : (Fintype.card (σ × Fin n) : ℝ) * ((⌈t ^ 3 * (S.hEvenA : ℝ)⌉₊ + 1 : ℕ) : ℝ) ≤ t ^ 7 * (t ^ (b + 8) + 2) :=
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
  have isLtAux_6 : Fintype.card (σ × Fin n) * (⌈t ^ 3 * (S.hEvenA : ℝ)⌉₊ + 1) ≤ S.ratFuncSubmodule := by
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
  obtain ⟨y, onePtD, hCardEq_16, hD, hunitAux_4⟩ := hBddUniv S Z z (max π 0) (J ^ (-1 / 3 : ℝ)) a _ hz' hr isLtAux_6 coeffAux_59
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
  have hALeL : S.logAck * ∑ x, (a x : ℝ) ≤ L ^ 2 / t ^ 14 * J := by
    calc S.logAck * ∑ x, (a x : ℝ) ≤ L ^ 2 * J / t ^ 17 * t ^ 3 :=
          mul_le_mul hN.logAck.2 ha ha0 (by positivity)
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
  have finsuppSingle_53 : S.logAck * ∑ x, (a x : ℝ) + (Fintype.card (σ × Fin n) : ℝ) * (2 * S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2)
      ≤ L ^ 2 * J / t ^ 13 := by
    have e : L ^ 2 * J / t ^ 13 = L ^ 2 / t ^ 14 * t * J := by field_simp <;> ring
    rw [e]
    have h9Aux : t ^ 9 ≤ t ^ 26 := pow_le_pow_right₀ ht1Aux (by norm_num)
    have hClBallMem : 0 ≤ L ^ 2 / t ^ 14 := by positivity
    have : 2 * t ^ 9 ≤ L ^ 2 / t ^ 14 * (t - 1) := by
      have hA : t ^ 26 * 19 ≤ t ^ 26 * (t - 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hB' := mul_le_mul_of_nonneg_right hX (by linarith : (0 : ℝ) ≤ t - 1)
      have : (0 : ℝ) ≤ t ^ 9 := by positivity
      linarith
    have hJLeIsRing := mul_le_mul_of_nonneg_right this hJ0Aux.le
    have e2 : L ^ 2 / t ^ 14 * (t - 1) * J = L ^ 2 / t ^ 14 * t * J - L ^ 2 / t ^ 14 * J := by ring
    have e3A : 2 * t ^ 9 * J = 2 * t ^ 9 * J := rfl
    linarith
  have hPowEqBy_229 : htKImpl S z a ≤ (1 + 3 / √t) * M + L ^ 2 * J / t ^ 13 := by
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
        ≤ ∑ x : σ × Fin n, (a x : ℝ) * (t * (2 / 5 * L ^ 2) * (2 * J)) := Finset.sum_le_sum fun x _ => htermA x
      _ = (∑ x, (a x : ℝ)) * (t * (2 / 5 * L ^ 2) * (2 * J)) := by rw [Finset.sum_mul]
      _ ≤ t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J)) := mul_le_mul_of_nonneg_right ha (by positivity)
  have hPowEqBy_291 : L ^ 2 ≤ 4 * (t ^ b) ^ 2 := by
    have := pow_le_pow_left₀ hL0Aux (by linarith : L ≤ 2 * t ^ b) 2
    linarith [show (2 * t ^ b) ^ 2 = 4 * (t ^ b) ^ 2 by ring]
  have hJ2 : t ^ (2 * b + 7) ≤ J := (pow_le_pow_right₀ ht1Aux (by omega)).trans hJpow
  have hPowEqBy_170 : htKImpl S z a ≤ J ^ 3 / 2 := by
    have h1 : (1 + 3 / √t) * M ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) := by
      calc (1 + 3 / √t) * M ≤ (1 + 3 / √t) * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
            mul_le_mul_of_nonneg_left hMb (by linarith)
        _ ≤ 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : L ^ 2 * J / t ^ 13 ≤ L ^ 2 * J := div_le_self (by positivity) (one_le_pow₀ ht1Aux)
    have h3 : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J ≤ t ^ (2 * b + 7) * J := by
      have e : t ^ (2 * b + 7) = (t ^ b) ^ 2 * t ^ 4 * t ^ 3 := by ring
      have addBd7 : 8000 ≤ t ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num) hLog12 3
        norm_num at this; linarith
      have idealMembershipAddBound : 1 ≤ t ^ 4 := one_le_pow₀ ht1Aux
      have hA : 0 ≤ (t ^ b) ^ 2 * t ^ 4 := by positivity
      rw [e]
      have : 2 * (t ^ 3 * (t * (2 / 5 * L ^ 2) * (2 * J))) + L ^ 2 * J = (8 / 5 * t ^ 4 + 1) * L ^ 2 * J := by ring
      rw [this]
      have hLogHeightEq_3 : (8 / 5 * t ^ 4 + 1) * L ^ 2 ≤ (8 / 5 * t ^ 4 + 1) * (4 * (t ^ b) ^ 2) :=
        mul_le_mul_of_nonneg_left hPowEqBy_291 (by positivity)
      have : (8 / 5 * t ^ 4 + 1) * (4 * (t ^ b) ^ 2) ≤ (t ^ b) ^ 2 * t ^ 4 * t ^ 3 := by
        have q1A := mul_le_mul_of_nonneg_left idealMembershipAddBound (sq_nonneg (t ^ b))
        have q2A := mul_le_mul_of_nonneg_right addBd7 hA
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
        have : J ^ (-7 / 8 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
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
      calc genSubgroupEquiv * (S.eL + S.binBd (S.real26 + max π 0 + J ^ (-1 / 3 : ℝ))) + (Fintype.card (σ × Fin n) : ℝ) * (2 + S.algIndepEqZero)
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
theorem arithmeticInlCond_3 : ArithInlCondCond_5 := fun _ hW hR => hcardCastNonneg hW hR
end Arithmetic.E.InlH.WinWt.PowSqLe
end
end
/- P.M00409 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open APF APF.Ultralimits APF.Ultralimits.BddDeg
theorem powBoundAux_135 {J : ℝ} (hJA : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ primes5 J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨h1, Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩
theorem cardEq_44 (J : ℝ) : (primes5 J).card = idealNeZero J := by
  unfold primes5
  convert Finset.card_subtype Nat.Prime ((Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime) using 1
  all_goals first
    | rfl
    | (simp only [idealNeZero, Finset.filter_filter, and_self])
    | (simp [idealNeZero, Finset.filter_filter])
    | (congr 1; ext; simp)
end Arithmetic.E.PairUpper
namespace Arithmetic.E.PairUpper.WinWt
open Arithmetic.E APF APF.Ultralimits APF.Ultralimits.BddDeg
theorem leTransOneLePow : PrimesCond_4 := by
  intro J hJA
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hJA
  have hx : (1 : ℝ) ≤ J ^ 10 := one_le_pow₀ h1
  set m := ⌊J ^ 10⌋₊ with hm
  have hlt : J ^ 10 < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ J ^ 10 := Nat.floor_le (le_trans zero_le_one hx)
  have hsub : APF.ResGeo.UFRep.iocFilter m ⊆
      (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hq1Aux, hq2Aux⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast hq1Aux)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast hq2Aux
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hTendstoEqBy : J ^ 10 ≤ 2 * (m : ℝ) := by linarith
  exact (APF.ResGeo.UFRep.powLeFilter hJA hTendstoEqBy).trans (Nat.cast_le.2 (Finset.card_le_card hsub))
theorem leTransLtOfLtOfLe : PrimesCondCond_3 := by
  intro hW J hJA B hB
  have h1 : (1 : ℝ) ≤ J := le_trans (by norm_num) hJA
  have hJ0Aux : (0 : ℝ) < J := lt_of_lt_of_le one_pos h1
  have hValueNeZero_34 : (0 : ℝ) < J ^ 10 := pow_pos hJ0Aux 10
  refine ⟨?_, ?_⟩
  · have hn : (primes5 J).card ≤ ((primes5 J) \ B).card + B.card := Finset.card_le_card_sdiff_add_card
    have hr : ((primes5 J).card : ℝ) ≤ (((primes5 J) \ B).card : ℝ) + B.card := by exact_mod_cast hn
    rw [cardEq_44] at hr
    have h9Aux := hW J hJA
    have h4 : (3 : ℝ) ≤ J ^ 4 := le_trans (by linarith) (le_self_pow₀ h1 (by norm_num))
    have h5 : 3 * J ^ 5 ≤ J ^ 9 := by
      calc 3 * J ^ 5 ≤ J ^ 4 * J ^ 5 := mul_le_mul_of_nonneg_right h4 (pow_pos hJ0Aux 5).le
        _ = J ^ 9 := by ring
    linarith
  · intro P hP
    obtain ⟨ha, hA, hB2⟩ := powBoundAux_135 hJ0Aux.le hP
    refine ⟨hA, hB2, ha, ?_⟩
    have hP0 : 0 < ((P : ℕ) : ℝ) := lt_of_lt_of_le hValueNeZero_34 hA
    have hl2Aux : Real.log 2 ≤ Real.log J := Real.log_le_log (by norm_num) (by linarith)
    calc Real.log ((P : ℕ) : ℝ) ≤ Real.log (2 * J ^ 10) := Real.log_le_log hP0 hB2
      _ = Real.log 2 + 10 * Real.log J := by
        rw [Real.log_mul (by norm_num) hValueNeZero_34.ne', Real.log_pow]; push_cast; ring
      _ ≤ 11 * Real.log J := by linarith
end Arithmetic.E.PairUpper.WinWt
end
end
/- P.M82934 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
theorem hzNonneg : ErrPrimes := by
  intro A d n W j z hz hz'
  have hB := W.containsSpecialLinearLog
  have e : W.t = Real.log W.J := rfl
  rw [e] at hz
  have memComplSingletonIff : (20 : ℝ) ≤ Real.log W.J := by
    have := hB.hPowBd14.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hsq : Real.log W.J ^ 2 = Real.log W.J * Real.log W.J := sq _
  have hCt := mul_le_mul_of_nonneg_right hB.hPowBd14.1 (by linarith : (0 : ℝ) ≤ Real.log W.J)
  have hC : (W.C : ℝ) * Real.log W.J ≤ z := by linarith
  have hJ0Aux : (0 : ℝ) ≤ W.J := by linarith [hB.hJBound]
  have hz0Aux : 0 ≤ z := by nlinarith
  exact W.log11.exErrLog W.hA j hC hz' (ResGeo.sm83 hJ0Aux hz0Aux 0)
theorem powLeJ_3 {t J : ℝ} {b : ℕ} (ht : 20 ≤ t) (hpb : t ^ (10 * (b + 30)) ≤ J) (k : ℕ)
    (hk : k + 4 ≤ 10 * (b + 30)) : 16 * t ^ k ≤ J := by
  have exp148 : (16 : ℝ) ≤ t ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 20) ht 4
    norm_num at this
    linarith
  calc 16 * t ^ k ≤ t ^ 4 * t ^ k := mul_le_mul_of_nonneg_right exp148 (by positivity)
    _ = t ^ (k + 4) := by ring
    _ ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) hk
    _ ≤ J := hpb
theorem powNonneg_10 {J t : ℝ} {b : ℕ} {Λ : Finset ℝ} (ht : 0 ≤ t) (hη : 0 < srMem J ∧ srMem J < 1 / 4)
    (hmem : ∀ l ∈ Λ, 0 < l ∧ ResGeo.hiEnd (srMem J) l ≤ t ^ b) (hcard : (Λ.card : ℝ) ≤ 2 * t ^ 2) :
    0 ≤ zilberHeights J Λ ∧ zilberHeights J Λ ≤ 2 * t ^ 2 * t ^ (2 * b) := by
  obtain ⟨hValueNonneg_21, hOneBd22⟩ := hη
  have hlo : ∀ l ∈ Λ, 0 ≤ ResGeo.lo (srMem J) l ∧ ResGeo.lo (srMem J) l ≤ t ^ b := by
    intro l hl
    obtain ⟨h0, h1⟩ := hmem l hl
    unfold ResGeo.hiEnd at h1
    unfold ResGeo.lo
    refine ⟨mul_nonneg h0.le (by linarith), le_trans ?_ h1⟩
    exact mul_le_mul_of_nonneg_left (by linarith) h0.le
  have hWLeD : 0 ≤ ResGeo.winMass (srMem J) ∧ ResGeo.winMass (srMem J) ≤ 1 := by
    unfold ResGeo.winMass
    have hpos : 0 < 1 - srMem J / 4 := by linarith
    have hr1 : 1 ≤ (1 + srMem J / 2) / (1 - srMem J / 4) := by
      rw [one_le_div hpos]; linarith
    have hr2Aux : (1 + srMem J / 2) / (1 - srMem J / 4) ≤ 2 := by
      rw [div_le_iff₀ hpos]; linarith
    refine ⟨Real.log_nonneg hr1, ?_⟩
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < (1 + srMem J / 2) / (1 - srMem J / 4))
    linarith
  refine ⟨Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) hWLeD.1, ?_⟩
  calc zilberHeights J Λ ≤ Λ.card • (t ^ b) ^ 2 := Finset.sum_le_card_nsmul _ _ _ fun l hl =>
        (mul_le_of_le_one_right (sq_nonneg _) hWLeD.2).trans (pow_le_pow_left₀ (hlo l hl).1 (hlo l hl).2 2)
    _ = (Λ.card : ℝ) * (t ^ b) ^ 2 := nsmul_eq_mul _ _
    _ ≤ 2 * t ^ 2 * (t ^ b) ^ 2 := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 * t ^ 2 * t ^ (2 * b) := by ring
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem powBoundAux_927 {t J κ z c₀ x : ℝ} {b C : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (hJA : 20 ≤ J) (hz0Aux : 0 ≤ z)
    (hz : z ≤ 2 * J) (hValueNonneg_22 : 0 ≤ κ) (hκ : κ ≤ 2 * t ^ 2 * t ^ (2 * b)) (hx0 : 0 ≤ x) (hx : x + 1 ≤ t)
    (hc0 : c₀ ≤ t ^ 2) (hPowLeJ_6 : t ^ C ≤ J) (hpb : t ^ (10 * (b + 30)) ≤ J) :
    (1 + 3 / √t) * (x + 1) * κ * z + 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤ J ^ 2 := by
  have h9Aux : (3 : ℝ) ≤ √t := by
    have : √(9 : ℝ) ≤ √t := Real.sqrt_le_sqrt (by linarith)
    rwa [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
  have h3 : 3 / √t ≤ 1 := by
    rw [div_le_one (by linarith)]; exact h9Aux
  have e1 : (1 + 3 / √t) * (x + 1) ≤ 2 * t :=
    mul_le_mul (by linarith) hx (by positivity) (by norm_num)
  have e2 := mul_le_mul e1 hκ hValueNonneg_22 (by positivity)
  have e3A := mul_le_mul e2 hz hz0Aux (by positivity)
  have e4 : t ^ b * t ^ C ≤ t ^ b * J := mul_le_mul_of_nonneg_left hPowLeJ_6 (by positivity)
  have e5 : 2 * c₀ * (t ^ (b + 5)) ^ 2 ≤ 2 * t ^ 2 * (t ^ (b + 5)) ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have e6 : 2 * t ^ 2 * (t ^ b * t ^ C + 2 * c₀ * (t ^ (b + 5)) ^ 2) ≤
      2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) :=
    mul_le_mul_of_nonneg_left (add_le_add e4 e5) (by positivity)
  have i1A : 2 * t * (2 * t ^ 2 * t ^ (2 * b)) * (2 * J) = 8 * t ^ (2 * b + 3) * J := by ring
  have i2A : 2 * t ^ 2 * (t ^ b * J + 2 * t ^ 2 * (t ^ (b + 5)) ^ 2) =
      2 * t ^ (b + 2) * J + 4 * t ^ (2 * b + 14) := by ring
  have hJ0Aux : (0 : ℝ) ≤ J := by linarith
  have k1A := mul_le_mul_of_nonneg_right (powLeJ_3 ht hpb (2 * b + 3) (by omega)) hJ0Aux
  have k2A := mul_le_mul_of_nonneg_right (powLeJ_3 ht hpb (b + 2) (by omega)) hJ0Aux
  have k3 := powLeJ_3 ht hpb (2 * b + 14) (by omega)
  have hJJ : 4 * J ≤ J ^ 2 := by nlinarith
  have hsq : J ^ 2 = J * J := sq J
  linarith
theorem cLePow_9 {c J : ℝ} (hJA : 0 < J) (h : c * (J⁻¹ ^ 2 * (1 / 2)) ≤ J ^ 2) : c ≤ 2 * J ^ 4 := by
  have e : c = c * (J⁻¹ ^ 2 * (1 / 2)) * (2 * J ^ 2) := by
    field_simp
  rw [e]
  calc _ ≤ J ^ 2 * (2 * J ^ 2) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = 2 * J ^ 4 := by ring
theorem expLePow_21 {J z : ℝ} {n p : ℕ} (hJA : 20 ≤ J) (ht : 11 * (n : ℝ) + 20 ≤ Real.log J)
    (hz : Real.log J ^ 2 ≤ z) (hp : (p : ℝ) ≤ 2 * J ^ 10) :
    2 * (((p ^ n : ℕ)) : ℝ) / Real.exp z ≤ J⁻¹ ^ 4 := by
  have hJ0Aux : 0 < J := by linarith
  have hn0Aux : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hExpEqExpLog : Real.exp (Real.log J) = J := Real.exp_log hJ0Aux
  have hSumMemRange : (((p ^ n : ℕ)) : ℝ) ≤ J ^ (11 * n) := by
    push_cast
    have hZMod9 : 2 * J ^ 10 ≤ J ^ 11 := by
      rw [show J ^ 11 = J * J ^ 10 by ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc (p : ℝ) ^ n ≤ (2 * J ^ 10) ^ n := pow_le_pow_left₀ (by positivity) hp n
      _ ≤ (J ^ 11) ^ n := pow_le_pow_left₀ (by positivity) hZMod9 n
      _ = J ^ (11 * n) := by rw [← pow_mul]
  have hX : 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ Real.exp z := by
    calc 2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4 ≤ J * J ^ (11 * n) * J ^ 4 := by
          gcongr
          linarith
      _ = J ^ (11 * n + 5) := by ring
      _ = Real.exp (((11 * n + 5 : ℕ) : ℝ) * Real.log J) := by rw [Real.exp_nat_mul, hExpEqExpLog]
      _ ≤ Real.exp z := by
          rw [Real.exp_le_exp]
          push_cast
          have : (11 * (n : ℝ) + 5) * Real.log J ≤ Real.log J * Real.log J :=
            mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          nlinarith
  rw [div_le_iff₀ (Real.exp_pos z)]
  calc 2 * (((p ^ n : ℕ)) : ℝ) = J⁻¹ ^ 4 * (2 * (((p ^ n : ℕ)) : ℝ) * J ^ 4) := by
        field_simp
    _ ≤ J⁻¹ ^ 4 * Real.exp z := mul_le_mul_of_nonneg_left hX (by positivity)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem powBoundAux_864 {t J e : ℝ} {b : ℕ} (ht : 20 ≤ t) (hb : 20 ≤ b) (hpb : t ^ (10 * (b + 30)) ≤ J)
    (he0 : 0 ≤ e) (he : e ≤ J⁻¹ ^ 2) :
    2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * e)) ≤ 2 * t ^ 2 * (3 + 2 * t ^ (b - 5)) := by
  have ht0Aux : 0 < t := by linarith
  have hBernoulliEqBernoulli'EqZeroOfOdd : t ^ b * (2 * t⁻¹ ^ 5) = 2 * t ^ (b - 5) := by
    have : t ^ b = t ^ (b - 5) * t ^ 5 := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [this]
    field_simp
  have k4 := powLeJ_3 ht hpb (b + 5) (by omega)
  have hp1 : (1 : ℝ) ≤ t ^ (b + 5) := one_le_pow₀ (by linarith)
  have hJA : 1 ≤ J := by linarith
  have hJJ : J ≤ J ^ 2 := by nlinarith
  have hJ2 : 8 * t ^ (b + 5) ≤ J ^ 2 := by linarith
  have hs : 8 * t ^ (b + 5) * e ≤ 1 := by
    calc 8 * t ^ (b + 5) * e ≤ J ^ 2 * J⁻¹ ^ 2 := mul_le_mul hJ2 he he0 (by positivity)
      _ = 1 := by field_simp
  have hsq1 : √(8 * t ^ (b + 5) * e) ≤ 1 := (Real.sqrt_le_sqrt hs).trans_eq Real.sqrt_one
  rw [hBernoulliEqBernoulli'EqZeroOfOdd]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith
open Classical in
theorem hzErr : ErrH := by
  intro srMem2 A d n W j z hz hz'
  obtain ⟨y, suppLeLog, err, ⟨fin, lab⟩, sl⟩ := srMem2 W j z hz hz'
  have hB := W.containsSpecialLinearLog
  have e : W.t = Real.log W.J := rfl
  simp only [PairUpper.srMem2, PairUpper.srCard2, PairUpper.srCard, PairUpper.srMem7, e] at hz hz' ⊢
  have hn0Aux : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hLog12 : (20 : ℝ) ≤ Real.log W.J := by linarith [hB.hPowBd14.2.1]
  have hJ0Aux : 0 < W.J := by linarith [hB.hJBound]
  have hz0Aux : 0 ≤ z := by nlinarith
  have hκ : 0 ≤ zilberHeights W.J W.Λ ∧ zilberHeights W.J W.Λ ≤ 2 * Real.log W.J ^ 2 * Real.log W.J ^ (2 * W.b) :=
    powNonneg_10 (by linarith) (valNonneg19 W.log11.largeAux) W.log11.mem W.log11.card
  have hj : ((j : ℕ) : ℝ) + 1 ≤ Real.log W.J := by
    have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    linarith [hB.hPowBd14.2.1]
  have hH := powBoundAux_927 hLog12 hB.hBBd2 hB.hJBound hz0Aux hz' hκ.1 hκ.2 (Nat.cast_nonneg _) hj hB.hPowBd14.2.2
    hB.hPowLeJ_4 hB.hPowLeJ_3
  have hD := d.valNonneg4 fin
  have hsum : ∑ P ∈ primes5 W.J, err P * Real.log ((P : ℕ) : ℝ) ≤ W.J ^ 2 := by
    linarith [sl.height (primes5 W.J)]
  have hM2 := cLePow_9 hJ0Aux (filterLeT_2 (primes5 W.J) err sl.valueNonneg_13 (ε := W.J⁻¹ ^ 2) hsum)
  have hB1 : (((primes5 W.J).filter fun P : Nat.Primes => P.1 ∈ suppLeLog).card : ℝ) ≤ suppLeLog.card := by
    have hsub : ((primes5 W.J).filter fun P : Nat.Primes => P.1 ∈ suppLeLog).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
        suppLeLog := by
      intro x hx
      obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hx
      exact (Finset.mem_filter.1 hP).2
    exact_mod_cast (Finset.card_map _).symm.trans_le (Finset.card_le_card hsub)
  refine ⟨y, (primes5 W.J).filter fun P => P.1 ∈ suppLeLog ∨ W.J⁻¹ ^ 2 < err P, fin, lab, ?_, ?_, ?_⟩
  · have h0 := sl.height ∅
    rw [Finset.sum_empty, add_zero] at h0
    have q1A : Real.log W.J ^ W.b * Real.log W.J ^ W.C = Real.log W.J ^ (W.b + W.C) := by ring
    have q2A : (Real.log W.J ^ (W.b + 5)) ^ 2 = Real.log W.J ^ (2 * W.b + 10) := by ring
    rw [q1A, q2A] at h0
    exact h0
  · have hsub : ((primes5 W.J).filter fun P => P.1 ∈ suppLeLog ∨ W.J⁻¹ ^ 2 < err P) ⊆
        ((primes5 W.J).filter fun P : Nat.Primes => P.1 ∈ suppLeLog) ∪ ((primes5 W.J).filter fun P => W.J⁻¹ ^ 2 < err P) := by
      intro P hP
      rw [Finset.mem_filter] at hP
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hP.2 with h | h
      · exact Or.inl ⟨hP.1, h⟩
      · exact Or.inr ⟨hP.1, h⟩
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc' : (((primes5 W.J).filter fun P => P.1 ∈ suppLeLog ∨ W.J⁻¹ ^ 2 < err P).card : ℝ) ≤
        (((primes5 W.J).filter fun P : Nat.Primes => P.1 ∈ suppLeLog).card : ℝ) +
          (((primes5 W.J).filter fun P => W.J⁻¹ ^ 2 < err P).card : ℝ) := by exact_mod_cast hc
    linarith [sl.hCardLeLog]
  · intro P hP logHt8
    have hnot : ¬ (P.1 ∈ suppLeLog ∨ W.J⁻¹ ^ 2 < err P) := fun h => logHt8 (Finset.mem_filter.2 ⟨hP, h⟩)
    push_neg at hnot
    obtain ⟨-, h1, h2⟩ := powBoundAux_135 hJ0Aux.le hP
    haveI : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    obtain ⟨E, squarefree10, hMaxEqBy⟩ := zLeExp z ((P : ℕ) ^ n)
    have submoduleZMod_124 := (hMaxEqBy hz0Aux).trans (expLePow_21 hB.hJBound hB.hPowBd14.2.1 hz h2)
    refine ⟨E, by unfold ZMod2; exact ⟨squarefree10, submoduleZMod_124⟩, ?_⟩
    exact (sl.red P h1 h2 hnot.1 E squarefree10 submoduleZMod_124).trans
      (powBoundAux_864 hLog12 hB.hBBd2 hB.hPowLeJ_3 (sl.valueNonneg_13 P) hnot.2)
end Arithmetic.E.PairUpper
end
end
/- P.M29501 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
theorem partsDep : PrNeZero82 := by
  intro n σ _ _ α γ hNeA a ha k p _ _ W η Λ 𝒥 l hK hη existsCongr hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, hENNRealGt, parts⟩ := CombToNNRealThry.cardBdE3 hNeA ha
  have dep : ∀ (l : Λ) m, subMemL (fun j => CombToNNRealThry.cardBd η Λ a (α, l, j)) (m + 1) ≤
      subMemL (fun j => CombToNNRealThry.cardBd η Λ a (γ, l, j)) m := fun l m => by
    rw [CombToNNRealThry.subMem5, CombToNNRealThry.subMem5]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, limNe 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (CombToNNRealThry.evNIdl E α γ (zMod32 (N v))) (CombToNNRealThry.cardBd η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := CombToNNRealThry.zMod34 (N v)
    simpa only [one_mul, CombToNNRealThry.expEqPoly] using CombToNNRealThry.comb3 hE hNeA 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := CombToNNRealThry.exliftA hs
  simp only [label]
  rw [CombToNNRealThry.expEqPoly, CombToNNRealThry.expEqPoly, CombToNNRealThry.comb3 hE hNeA 𝒥 hβ hχ dep, CombToNNRealThry.comb4 𝒥 hE, hENNRealGt,
    CombToNNRealThry.evalIdEqUniv hN fun t => 𝒥.comb (CombToNNRealThry.evNIdl E α γ t) (CombToNNRealThry.cardBd η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := CombToNNRealThry.sumEqCard 𝒥 hE hNeA hK hη existsCongr hl (b := CombToNNRealThry.cardBd η Λ b)
    (fun l m => by simp only [CombToNNRealThry.completionE, CombToNNRealThry.subMem5, hb, sub_self]) hc (parts η Λ) (card.symm ▸ hp) s
  have size := (CombToNNRealThry.sumBd29 (Finset.univ.map ⟨_, hN⟩) _ s).trans (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
    CombToNNRealThry.combLeCard 𝒥 (CombToNNRealThry.zInfty hE hNeA t) hη existsCongr hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, ResGeo.lo η x ^ 2 * ResGeo.winMass η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (CombToNNRealThry.valNonneg31 hη existsCongr)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := CombToNNRealThry.numNonneg (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (CombToNNRealThry.cardNonneg hη existsCongr hl) (size.trans_eq (nsmul_eq_mul _ _))
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]
theorem cardNonneg_9 (n k t J lam L zilberHeights card s P : ℝ) (hn : 0 ≤ n) (hnt : n ≤ t) (ht : 20 ≤ t) (hJA : 20 ≤ J)
    (hPowLeJ_8 : t ^ 7 ≤ J) (hL : 0 ≤ L) (hLLeLam : L ≤ lam)
    (real51 : |zilberHeights - (1 - (1 / 2 : ℝ) ^ 2) / 2 * L ^ 2| ≤ 3 * (t⁻¹ ^ 2) * L ^ 2)
    (hc0 : 0 ≤ card) (hc : card ≤ 2 * t ^ 2) (hk0Aux : 0 ≤ k) (hk : k ≤ J) (hs0 : 0 ≤ s) (hs : s ≤ J)
    (hP : J ^ 10 ≤ P) :
    0 ≤ t⁻¹ ^ 2 * (n * zilberHeights) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ∧
    t⁻¹ ^ 2 * (n * zilberHeights) + 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P ≤ n * lam ^ 2 / (2 * t ^ 2) := by
  have t0 : 0 < t := by linarith
  have J0A : 0 < J := by linarith
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  have eta_pos : 0 ≤ t⁻¹ ^ 2 := by positivity
  have hOneBd26 : t⁻¹ ^ 2 ≤ 1 / 400 := by
    rw [inv_pow, ← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have L2 : L ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hL hLLeLam 2
  rw [abs_le] at real51
  have hLBd2 : t⁻¹ ^ 2 * L ^ 2 ≤ 1 / 400 * L ^ 2 := mul_le_mul_of_nonneg_right hOneBd26 (sq_nonneg L)
  have row2 : 0 ≤ zilberHeights := by nlinarith [sq_nonneg L]
  have hLamEqSqNonneg : zilberHeights ≤ 2 / 5 * lam ^ 2 := by nlinarith [sq_nonneg L]
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ 2 + 2 * n + n * s := by positivity
  have hX : 2 + 2 * n + n * s ≤ 3 * t * J := by
    have : n * s ≤ t * J := mul_le_mul hnt hs hs0 t0.le
    nlinarith
  have hcomapA : card + 1 ≤ 3 * t ^ 2 := by nlinarith
  have hC : (card + 1) ^ 2 ≤ (3 * t ^ 2) ^ 2 := pow_le_pow_left₀ (by linarith) hcomapA 2
  set Q := 2 * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 with hQEqAdd
  have LatticeSubmoduleCondition : 0 ≤ Q := by positivity
  have hQ : Q ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 := by
    have a1 : 2 * k ≤ 2 * J := by linarith
    have a2 : 2 * k * (2 + 2 * n + n * s) ≤ 2 * J * (3 * t * J) := mul_le_mul a1 hX xNeZeroIsHomogeneousXNotMem (by linarith)
    exact mul_le_mul a2 hC (by positivity) (by positivity)
  have hPowEqBy_15 : (1080 : ℝ) ≤ J ^ 7 := by
    have : (20 : ℝ) ^ 7 ≤ J ^ 7 := pow_le_pow_left₀ (by norm_num) hJA 7
    norm_num at this ⊢
    linarith
  have hQP : Q * (10 * t ^ 2) ≤ P := by
    have e1 : Q * (10 * t ^ 2) ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) :=
      mul_le_mul_of_nonneg_right hQ (by positivity)
    have e2 : 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) = 540 * t ^ 7 * J ^ 2 := by ring
    have e3A : 540 * t ^ 7 * J ^ 2 ≤ 540 * J * J ^ 2 := by
      have := mul_le_mul_of_nonneg_right hPowLeJ_8 (sq_nonneg J)
      nlinarith
    have e4 : 540 * J * J ^ 2 ≤ J ^ 10 := by
      have : J ^ 10 = J ^ 7 * J ^ 3 := by ring
      rw [this]
      have h3 : 0 ≤ J ^ 3 := by positivity
      nlinarith
    linarith
  have A0A : 0 ≤ n * lam ^ 2 := by positivity
  have hCardEqLam : 2 * n * k * (2 + 2 * n + n * s) * (card + 1) ^ 2 * lam ^ 2 / P = n * lam ^ 2 * (Q / P) := by
    rw [hQEqAdd]; ring
  have MvPolynomialIccCondition : Q / P ≤ 1 / (10 * t ^ 2) := by
    rw [div_le_div_iff₀ P0 (by positivity)]
    linarith
  have T2A : n * lam ^ 2 * (Q / P) ≤ n * lam ^ 2 * (1 / (10 * t ^ 2)) := mul_le_mul_of_nonneg_left MvPolynomialIccCondition A0A
  have T1 : t⁻¹ ^ 2 * (n * zilberHeights) ≤ t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLamEqSqNonneg hn) eta_pos
  have hsum : t⁻¹ ^ 2 * (n * (2 / 5 * lam ^ 2)) + n * lam ^ 2 * (1 / (10 * t ^ 2)) = n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  have hLamEqMulNonneg_3 : 0 ≤ n * lam ^ 2 * (Q / P) := mul_nonneg A0A (div_nonneg LatticeSubmoduleCondition P0.le)
  rw [hCardEqLam]
  constructor
  · have : 0 ≤ t⁻¹ ^ 2 * (n * zilberHeights) := mul_nonneg eta_pos (mul_nonneg hn row2)
    linarith
  · linarith
theorem logPowBd : PrimesH := by
  intro evalEval14 A d n W
  have hB := W.containsSpecialLinearLog
  have hT := W.log11
  have hJA : (0 : ℝ) ≤ W.J := by linarith [hB.hJBound]
  have hη := valNonneg19 hT.largeAux
  obtain ⟨𝒥, msSet35, -⟩ := hT.matNeZero
  have hl : ∀ x ∈ W.Λ, 0 < x ∧ ResGeo.hiEnd (srMem W.J) x ≤ ((lePrimes W.b W.J : ℕ) : ℝ) := fun x hx =>
    ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans (by exact_mod_cast logBd17)⟩
  refine ⟨?_, ?_⟩
  · intro P hP σ _ _ α γ a k hNeA ha hk
    obtain ⟨hc, h1, h2⟩ := powBoundAux_135 hJA hP
    obtain ⟨hCNImpl, hζ⟩ := msSet35 P h1 h2
    have coreA : 2 * k + 8 ≤ (P : ℕ) := hk.trans hc
    have key := evalEval14 hNeA a ha k (P : ℕ) (A.res P) (srMem W.J) W.Λ (𝒥 P h1 h2) ((lePrimes W.b W.J : ℕ) : ℝ) hCNImpl hη.1 hη.2
      hl coreA
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    refine le_trans ?_ (key E N β χ s hE hN hβ hs)
    have hpos : (0 : ℝ) < (⌈W.J ^ 10⌉₊ : ℝ) := by
      have : (0 : ℝ) < W.J ^ 10 := by have := hB.hJBound; positivity
      exact this.trans_le (Nat.le_ceil _)
    have hnum : 0 ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((lePrimes W.b W.J : ℕ) : ℝ) ^ 2 := by positivity
    have hdivAux : 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 *
        ((lePrimes W.b W.J : ℕ) : ℝ) ^ 2 / ((P : ℕ) : ℝ) ≤ 2 * (n : ℝ) * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) *
        (W.Λ.card + 1) ^ 2 * ((lePrimes W.b W.J : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) :=
      div_le_div_of_nonneg_left hnum hpos (by exact_mod_cast hc)
    have e : W.srCard4 k (∑ q, (a q : ℝ)) = srMem W.J * (n * zilberHeights W.J W.Λ) + 2 * (n : ℝ) * k *
        (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (W.Λ.card + 1) ^ 2 * ((lePrimes W.b W.J : ℕ) : ℝ) ^ 2 / (⌈W.J ^ 10⌉₊ : ℝ) := rfl
    rw [e]
    exact sub_le_sub_left (add_le_add le_rfl hdivAux) _
  · intro k s hk hs0 hs
    have ht : 11 * (n : ℝ) + 20 ≤ Real.log W.J := hB.hPowBd14.2.1
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hLog12 : (20 : ℝ) ≤ Real.log W.J := by linarith
    have hPowLeJ_8 : Real.log W.J ^ 7 ≤ W.J :=
      le_trans (pow_le_pow_right₀ (by linarith) (by have := hB.hBBd2; omega)) hB.hPowLeJ_3
    have hL : 0 < Real.log W.J ^ W.b := by positivity
    have hsq := rangeBdNonneg (θ := 1 / 2) (by norm_num) (by norm_num) hη.1 hη.2 hL
    have hcard : (W.Λ.card : ℝ) ≤ 2 * Real.log W.J ^ 2 := hT.card
    have hP : W.J ^ 10 ≤ (⌈W.J ^ 10⌉₊ : ℝ) := Nat.le_ceil _
    have := cardNonneg_9 n k (Real.log W.J) W.J ((lePrimes W.b W.J : ℕ) : ℝ) (Real.log W.J ^ W.b) (zilberHeights W.J W.Λ) W.Λ.card s
      (⌈W.J ^ 10⌉₊ : ℝ) hn (by linarith) hLog12 hB.hJBound hPowLeJ_8 hL.le logBd17 hsq (Nat.cast_nonneg _) hcard
      (Nat.cast_nonneg _) hk hs0 hs hP
    exact this
end Arithmetic.E.PairUpper
end
end
/- P.M72620 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
theorem powLog : SrMemSm := by
  intro A d n W P hP
  have hJA : (0 : ℝ) ≤ W.J := by linarith [W.containsSpecialLinearLog.hJBound]
  obtain ⟨-, h, h'⟩ := powBoundAux_135 hJA hP
  obtain ⟨𝒥, msSet35, -⟩ := W.log11.matNeZero
  have eq := (msSet35 P h h').2
  have B := W.comapSm3 P h h'
  refine ⟨?_, B.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [eq]
    exact sumMem5 (𝒥 P h h') (lePrimes W.b W.J) (valNonneg19 W.log11.largeAux) fun x hx =>
      ⟨(W.log11.mem x hx).1, (W.log11.mem x hx).2.trans (by exact_mod_cast logBd17)⟩
  · refine (B.opTgt E a hE).trans (le_of_eq ?_)
    simp only [PairUpper.srCard3]
    push_cast
    ring
  · rw [eq]
    exact (𝒥 P h h').unit E _ β hE
end Arithmetic.E.PairUpper
end
end
/- P.M10955 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA
theorem powBoundAux_640 (t X Y J c L : ℝ) (t1 : 1 ≤ t) (hX : 4 * t ^ 19 ≤ X) (hY0Aux : 0 ≤ Y) (hY : Y ≤ J)
    (hJA : 8 * t ^ 31 ≤ J) (hc0 : 0 ≤ c) (hc : c ≤ t ^ 2) (hL : X ≤ L) :
    2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) ≤ L ^ 2 * J / t ^ 17 := by
  have evalEqAbove : 0 < t := by linarith
  have hPowEqPowPos_8 : 0 < t ^ 17 := pow_pos evalEqAbove 17
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ X := le_trans (by positivity) hX
  have J0A : 0 ≤ J := le_trans (by positivity) hJA
  rw [le_div_iff₀ hPowEqPowPos_8]
  have a1 : 2 * t ^ 19 * X * Y ≤ X * X * J / 2 := by
    have h1 : 2 * t ^ 19 * Y ≤ X / 2 * J := mul_le_mul (by linarith) hY hY0Aux (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left h1 xNeZeroIsHomogeneousXNotMem]
  have a2 : 4 * c * t ^ 29 * X * X ≤ X * X * J / 2 := by
    have h2 : 4 * c * t ^ 29 ≤ J / 2 := by
      have : c * t ^ 29 ≤ t ^ 2 * t ^ 29 := mul_le_mul_of_nonneg_right hc (by positivity)
      have e : t ^ 2 * t ^ 29 = t ^ 31 := by ring
      linarith
    nlinarith [mul_le_mul_of_nonneg_right h2 (mul_nonneg xNeZeroIsHomogeneousXNotMem xNeZeroIsHomogeneousXNotMem)]
  have a3 : X * X ≤ L ^ 2 := by rw [sq]; exact mul_le_mul hL hL xNeZeroIsHomogeneousXNotMem (xNeZeroIsHomogeneousXNotMem.trans hL)
  calc 2 * t ^ 2 * (X * Y + 2 * c * (X * X * t ^ 10)) * t ^ 17
        = 2 * t ^ 19 * X * Y + 4 * c * t ^ 29 * X * X := by ring
    _ ≤ X * X * J := by linarith
    _ ≤ L ^ 2 * J := mul_le_mul_of_nonneg_right a3 J0A
theorem powBoundAux_823 (t L : ℝ) (k : ℕ) (hTBd5 : 20 ≤ t) (hk : 15 ≤ k) (hL : t ^ k * t ^ 5 ≤ L) :
    2 * t ^ 2 * (3 + 2 * t ^ k) ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := by
  have evalEqAbove : 0 < t := by linarith
  have q : 0 ≤ 4 / t ^ 3 + 1 / t ^ 5 := by positivity
  have e : t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) = 4 * t ^ 2 * t ^ k + t ^ k := by
    field_simp
  have idealA2 : 6 * t ^ 2 ≤ t ^ k := by
    have h3 : t ^ 3 ≤ t ^ k := pow_le_pow_right₀ (by linarith) (by omega)
    have e3A : t ^ 3 = t * t ^ 2 := by ring
    nlinarith [mul_le_mul_of_nonneg_right hTBd5 (sq_nonneg t)]
  calc 2 * t ^ 2 * (3 + 2 * t ^ k) ≤ t ^ k * t ^ 5 * (4 / t ^ 3 + 1 / t ^ 5) := by rw [e]; nlinarith
    _ ≤ L * (4 / t ^ 3 + 1 / t ^ 5) := mul_le_mul_of_nonneg_right hL q
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem castNonnegLog : Primes2 := by
  intro sizes7 isInt182 sizes6 hZImpl hK A d n W 𝔖 h𝔖 hc
  have hB := W.containsSpecialLinearLog
  have hTBd5 : (20 : ℝ) ≤ W.t := by
    have h := hB.hPowBd14.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    show (20 : ℝ) ≤ Real.log W.J
    linarith
  have t0 : 0 ≤ W.t := by linarith
  have t1 : 1 ≤ W.t := by linarith
  have tpos : 0 < W.t := by linarith
  have tb : W.t ^ (10 * (W.b + 30)) ≤ W.J := hB.hPowLeJ_3
  have fromRowsEqMul : ∀ i : ℕ, i ≤ 500 → W.t ^ i ≤ W.J := fun i hi =>
    (pow_le_pow_right₀ t1 (by have := hB.hBBd2; omega)).trans tb
  have hNameA : 0 < W.J := by have := hB.hJBound; linarith
  have hJ1 : 1 ≤ W.J := by have := hB.hJBound; linarith
  have hPowEqBy_84 : (361 : ℝ) ^ 2 ≤ W.J := by
    have h4 : (20 : ℝ) ^ 4 ≤ W.t ^ 4 := pow_le_pow_left₀ (by norm_num) hTBd5 4
    have := fromRowsEqMul 4 (by norm_num)
    norm_num at h4 ⊢
    linarith
  have hPow88 : W.t ^ 2 ≤ 2 * W.J := by have := fromRowsEqMul 2 (by norm_num); linarith
  have hPow93 : W.t ^ 3 ≤ W.J := fromRowsEqMul 3 (by norm_num)
  have F : ∀ (z : ℝ) (j : Fin n), ∃ (y : A.M.F) (B : Finset Nat.Primes), W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J →
      (A.IsFinGenerated y ∧ BinFm.IntStep y W.srMem7 ∧ d.D y ≤ (1 + W.srMem2) * ((j : ℕ) + 1) * zilberHeights W.J W.Λ * z + W.srCard2 ∧
      (B.card : ℝ) ≤ 2 * W.t⁻¹ ^ 3 * idealNeZero W.J + 2 * W.J ^ 4 ∧
      ∀ P ∈ primes5 W.J, P ∉ B → ∃ E, ZMod2 ((P : ℕ) ^ n) (fun _ : Unit => ResGeo.sm60 z 0) E (W.J⁻¹ ^ 4) ∧
        dist (A.reduceFil P y) (W.ζ P E (Pi.single ((), j) 1)) ≤ W.srCard) := by
    intro z j
    by_cases hz : W.t ^ 2 ≤ z ∧ z ≤ 2 * W.J
    · obtain ⟨y, B, h⟩ := isInt182 W j z hz.1 hz.2
      exact ⟨y, B, fun _ => h⟩
    · obtain ⟨y, B, -⟩ := isInt182 W j (W.t ^ 2) le_rfl hPow88
      exact ⟨y, B, fun h => absurd h hz⟩
  choose y B hyBAux using F
  set Ball : Finset Nat.Primes := 𝔖.biUnion fun z => Finset.univ.biUnion fun j : Fin n => B z j with padicNormA
  have hBallEqBy_2 : (Ball.card : ℝ) ≤ (idealNeZero W.J : ℝ) / 50 + W.J ^ 5 := by
    set X : ℝ := 2 * W.t⁻¹ ^ 3 * idealNeZero W.J + 2 * W.J ^ 4 with hX
    have h1 : Ball.card ≤ ∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card :=
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun z _ => Finset.card_biUnion_le)
    have h2 : (((∑ z ∈ 𝔖, ∑ j : Fin n, (B z j).card : ℕ)) : ℝ) ≤ ∑ z ∈ 𝔖, ∑ _j : Fin n, X := by
      push_cast
      exact Finset.sum_le_sum fun z hz => Finset.sum_le_sum fun j _ => (hyBAux z j (h𝔖 z hz)).2.2.2.1
    have h3 : (∑ z ∈ 𝔖, ∑ _j : Fin n, X) = (𝔖.card : ℝ) * n * X := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    have addBd7 : W.t ^ 3 * W.t⁻¹ ^ 3 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ tpos.ne', one_pow]
    have hPowEqPowNonneg_3 : 0 ≤ W.t⁻¹ ^ 3 := pow_nonneg (inv_nonneg.2 t0) 3
    have e1 : (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ 1 / 100 := by
      calc (n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 ≤ (W.t ^ 3 / 100) * W.t⁻¹ ^ 3 :=
            mul_le_mul_of_nonneg_right (by linarith) hPowEqPowNonneg_3
        _ = (W.t ^ 3 * W.t⁻¹ ^ 3) / 100 := by ring
        _ = 1 / 100 := by rw [addBd7]
    have hIsEqIdeal : (n : ℝ) * 𝔖.card ≤ W.J / 100 := by linarith
    have e2 : (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) ≤ W.J / 100 * (2 * W.J ^ 4) :=
      mul_le_mul_of_nonneg_right hIsEqIdeal (by positivity)
    have hP0 : (0 : ℝ) ≤ idealNeZero W.J := Nat.cast_nonneg _
    have e3A := mul_le_mul_of_nonneg_right e1 hP0
    have Gcd2 : 0 ≤ W.J ^ 5 := by positivity
    calc (Ball.card : ℝ) ≤ (𝔖.card : ℝ) * n * X := by
          rw [← h3]; exact le_trans (by exact_mod_cast h1) h2
      _ = 2 * ((n : ℝ) * 𝔖.card * W.t⁻¹ ^ 3 * idealNeZero W.J) + (n : ℝ) * 𝔖.card * (2 * W.J ^ 4) := by
          rw [hX]; ring
      _ ≤ (idealNeZero W.J : ℝ) / 50 + W.J ^ 5 := by nlinarith
  obtain ⟨hcard, hIcoInclusion⟩ := sizes7 W.J hPowEqBy_84 Ball hBallEqBy_2
  have hsub : ∀ P ∈ primes5 W.J \ Ball, P ∈ primes5 W.J := fun P hP => (Finset.mem_sdiff.1 hP).1
  have hl : ((lePrimes W.b W.J : ℝ≥0) : ℝ) = ((lePrimes W.b W.J : ℕ) : ℝ) := NNReal.coe_natCast _
  have hlam : W.t ^ W.b ≤ ((lePrimes W.b W.J : ℕ) : ℝ) := Nat.le_ceil _
  have hKW := hK W
  have c0 : 0 ≤ W.c₀ := W.hA.nonneg
  refine ⟨{
    c₀ := W.c₀
    hA := W.hA
    W := primes5 W.J \ Ball
    pmin := ⌈W.J ^ 10⌉₊
    real18 := 11 * W.t
    hP := fun P hP => ⟨(hIcoInclusion P (hsub P hP)).2.2.1, (hIcoInclusion P (hsub P hP)).2.2.2⟩
    lam := (lePrimes W.b W.J : ℝ≥0)
    κ := zilberHeights W.J W.Λ
    κ₁ := srMem3 W.J W.Λ
    κ' := PPM.zetaA (srMem W.J) W.Λ
    hValueNonneg_3 := le_trans (by positivity) hKW.1
    eXA := W.srCard3
    ζ := W.ζ
    ζ' := W.ζ'
    lam3 := fun P hP => (hZImpl W P (hsub P hP)).1
    unit := by
      intro P hP
      exact (hZImpl W P (hsub P hP)).2.2.2
    exact := fun P hP => (hZImpl W P (hsub P hP)).2.1
    opTgt := by
      intro P hP
      exact (hZImpl W P (hsub P hP)).2.2.1
    srScale2 := W.srCard4
    cbA := by
      intro P hP
      exact (sizes6 W).1 P (hsub P hP)
    sizes := 𝔖
    hZNonneg := fun z hz => le_trans (pow_nonneg t0 2) (h𝔖 z hz).1
    hEvenA := W.srMem7
    hL := W.srMem2
    logAck := W.srCard2
    eL := W.srCard
    real26 := W.J⁻¹ ^ 4
    lift := y
    lift_spec := by
      intro z hz j
      obtain ⟨h1, h2, h3, -, h5⟩ := hyBAux z j (h𝔖 z hz)
      refine ⟨h1, h2, h3, fun P hP => h5 P (hsub P hP) fun logHt8 => (Finset.mem_sdiff.1 hP).2 ?_⟩
      exact Finset.mem_biUnion.2 ⟨z, hz, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, logHt8⟩⟩
    ratFuncSubmodule := ⌊W.J ^ (1 / 4 : ℝ)⌋₊
    TrdegOverCondition := W.J ^ 3
    η := W.J⁻¹ ^ 2
    one_le := Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hJ1 (by norm_num))
    hValuePos_2 := pow_pos (inv_pos.2 hNameA) 2 }, ?_, rfl, rfl, rfl, rfl⟩
  refine
    { card := hcard
      subA := fun P hP => ⟨(hIcoInclusion P (hsub P hP)).1, (hIcoInclusion P (hsub P hP)).2.1⟩
      pmin := Nat.le_ceil _
      real18 := rfl
      c₀ := hB.hPowBd14.2.2
      lam := ?_
      zilberHeights := ?_
      eXA := ?_
      srScale2 := ?_
      hEvenA := Nat.floor_le (pow_nonneg t0 _)
      hL := rfl
      logAck := ?_
      eL := ?_
      real26 := ⟨by positivity, le_rfl⟩
      sizes := h𝔖
      ratFuncSubmodule := rfl
      TrdegOverCondition := rfl
      η := rfl }
  · show ((lePrimes W.b W.J : ℝ≥0) : ℝ) = ((⌈W.t ^ W.b⌉₊ : ℕ) : ℝ)
    rw [hl]
    rfl
  · show ((lePrimes W.b W.J : ℝ≥0) : ℝ) ^ 2 / 3 ≤ zilberHeights W.J W.Λ ∧ zilberHeights W.J W.Λ ≤ PPM.zetaA (srMem W.J) W.Λ ∧
      PPM.zetaA (srMem W.J) W.Λ ≤ (1 + 3 / W.t ^ 2) * zilberHeights W.J W.Λ ∧
      PPM.zetaA (srMem W.J) W.Λ ≤ 2 / 5 * ((lePrimes W.b W.J : ℝ≥0) : ℝ) ^ 2
    rw [hl]
    exact hKW
  · show 0 ≤ W.srCard3 ∧ W.srCard3 ≤ √(2 * n) * ((lePrimes W.b W.J : ℝ≥0) : ℝ) / W.t ^ 2
    rw [hl]
    unfold PairUpper.srCard3 srMem
    refine ⟨by positivity, le_of_eq ?_⟩
    show √(2 * n) * (Real.log W.J)⁻¹ ^ 2 * ((lePrimes W.b W.J : ℕ) : ℝ) =
      √(2 * n) * ((lePrimes W.b W.J : ℕ) : ℝ) / Real.log W.J ^ 2
    ring
  · intro k s hk hs0 hs
    show 0 ≤ W.srCard4 k s ∧ W.srCard4 k s ≤ n * ((lePrimes W.b W.J : ℝ≥0) : ℝ) ^ 2 / (2 * W.t ^ 2)
    rw [hl]
    exact (sizes6 W).2 k s hk hs0 hs
  · show 0 ≤ W.srCard2 ∧ W.srCard2 ≤ ((lePrimes W.b W.J : ℝ≥0) : ℝ) ^ 2 * W.J / W.t ^ 17
    rw [hl]
    have eA : W.srCard2 = 2 * W.t ^ 2 * (W.t ^ W.b * W.t ^ W.C + 2 * W.c₀ * (W.t ^ W.b * W.t ^ W.b * W.t ^ 10)) := by
      unfold PairUpper.srCard2
      ring
    rw [eA]
    refine ⟨by positivity, ?_⟩
    have hX : 4 * W.t ^ 19 ≤ W.t ^ W.b := by
      have memComplSingletonIff : W.t ^ 20 ≤ W.t ^ W.b := pow_le_pow_right₀ t1 (by have := hB.hBBd2; omega)
      have memComplSingletonIff_6 := pow_nonneg t0 19
      calc 4 * W.t ^ 19 ≤ 20 * W.t ^ 19 := by linarith
        _ ≤ W.t * W.t ^ 19 := mul_le_mul_of_nonneg_right hTBd5 memComplSingletonIff_6
        _ = W.t ^ 20 := by ring
        _ ≤ W.t ^ W.b := memComplSingletonIff
    have hPowEqLeSelfPow_3 : 8 * W.t ^ 31 ≤ W.J := by
      have h32 := fromRowsEqMul 32 (by norm_num)
      have h31 := pow_nonneg t0 31
      calc 8 * W.t ^ 31 ≤ 20 * W.t ^ 31 := by linarith
        _ ≤ W.t * W.t ^ 31 := mul_le_mul_of_nonneg_right hTBd5 h31
        _ = W.t ^ 32 := by ring
        _ ≤ W.J := h32
    exact powBoundAux_640 W.t (W.t ^ W.b) (W.t ^ W.C) W.J W.c₀ _ t1 hX (pow_nonneg t0 _) hB.hPowLeJ_4 hPowEqLeSelfPow_3 c0 hB.hPowBd14.2.2 hlam
  · show W.srCard ≤ ((lePrimes W.b W.J : ℝ≥0) : ℝ) * (4 / W.t ^ 3 + 1 / W.t ^ 5)
    rw [hl]
    unfold PairUpper.srCard
    have hBernoulliEqBernoulli'EqZeroOfOdd : 5 ≤ W.b := by have := hB.hBBd2; omega
    refine powBoundAux_823 W.t _ (W.b - 5) hTBd5 (by have := hB.hBBd2; omega) ?_
    rw [← pow_add, Nat.sub_add_cancel hBernoulliEqBernoulli'EqZeroOfOdd]
    exact hlam
end Arithmetic.E.PairUpper
end
end
/- P.M62582 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
theorem powBoundCastNonneg : ContainsSpecialLinearLamCond := by
  intro A d n S b C J t hN hB
  have hByEq_5 := hB.hJBound
  have hJ0Aux : (0:ℝ) ≤ J := by linarith
  have hJ1 : (1:ℝ) ≤ J := by linarith
  have hIdealEqBy : (0:ℝ) < J := by linarith
  obtain ⟨_, subIff_4, _⟩ := hB.hPowBd14
  have hn0Aux : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hLog12 : (20:ℝ) ≤ t := by linarith
  have ht1Aux : (1:ℝ) ≤ t := by linarith
  have ht0Aux : (0:ℝ) < t := by linarith
  have hPowEqBy_109 : t ^ 500 ≤ J := by
    have hb := hB.hBBd2
    calc t ^ 500 ≤ t ^ (10 * (b + 30)) := pow_le_pow_right₀ ht1Aux (by omega)
      _ ≤ J := hB.hPowLeJ_3
  set w : ℝ := J ^ (1/24 : ℝ) with hw
  have hw0 : 0 < w := Real.rpow_pos_of_pos hIdealEqBy _
  have hw1 : 1 ≤ w := Real.one_le_rpow hJ1 (by norm_num)
  have hwJ : w ^ 24 = J := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux]; norm_num
  have vAdd_7 : J ^ (1/4 : ℝ) = w ^ 6 := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux]; norm_num
  have hMapDivEq_4 : J ^ (-7/8 : ℝ) = (w ^ 21)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux, ← Real.rpow_neg hJ0Aux]; norm_num
  have hPowEqU : J ^ (-1/3 : ℝ) = (w ^ 8)⁻¹ := by
    rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul hJ0Aux, ← Real.rpow_neg hJ0Aux]; norm_num
  have isLtAux_6 : (S.ratFuncSubmodule : ℝ) ≤ w ^ 6 := by
    rw [hN.ratFuncSubmodule, ← vAdd_7]; exact Nat.floor_le (Real.rpow_nonneg hJ0Aux _)
  have ht2Aux : t ^ 2 ≤ J := le_trans (pow_le_pow_right₀ ht1Aux (by norm_num)) hPowEqBy_109
  have hByEq_2 : S.lamBinEntropy_2 ≤ 5 * J ^ 5 := by
    have hR2Impl : (S.ratFuncSubmodule : ℝ) ^ 2 ≤ J := by
      calc (S.ratFuncSubmodule : ℝ) ^ 2 ≤ (w ^ 6) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) isLtAux_6 2
        _ = w ^ 12 := by ring
        _ ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
        _ = J := hwJ
    have hX : S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ J ^ 2 := by
      calc S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2 ≤ t ^ 2 * (S.ratFuncSubmodule : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_right hN.c₀ (by positivity)
        _ ≤ J * J := mul_le_mul ht2Aux hR2Impl (by positivity) hJ0Aux
        _ = J ^ 2 := by ring
    have h4 : 4 * J ^ 2 ≤ J ^ 3 := by nlinarith [sq_nonneg J]
    have hJne : J ≠ 0 := hIdealEqBy.ne'
    show 4 * (S.TrdegOverCondition + S.c₀ * (S.ratFuncSubmodule : ℝ) ^ 2) / S.η ≤ 5 * J ^ 5
    rw [hN.TrdegOverCondition, hN.η, div_le_iff₀ (by positivity)]
    have e : 5 * J ^ 5 * J⁻¹ ^ 2 = 5 * J ^ 3 := by field_simp <;> ring
    rw [e]
    linarith
  have htrAux : S.algIndepEqZero ≤ 3 * J ^ (-7/8 : ℝ) := by
    rw [hMapDivEq_4]
    show Real.sqrt (8 * S.ratFuncSubmodule * S.η) ≤ _
    rw [hN.η, ← hwJ]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hwne : w ≠ 0 := hw0.ne'
    calc 8 * (S.ratFuncSubmodule : ℝ) * ((w ^ 24)⁻¹) ^ 2 ≤ 8 * w ^ 6 * ((w ^ 24)⁻¹) ^ 2 := by gcongr
      _ = 8 / w ^ 42 := by field_simp <;> ring
      _ ≤ 9 / w ^ 42 := by gcongr; norm_num
      _ = (3 * (w ^ 21)⁻¹) ^ 2 := by field_simp <;> ring
  refine ⟨hByEq_2, htrAux, ?_⟩
  intro p hp0 hp
  rw [hPowEqU] at hp
  have hwt : 32 * t ^ 14 ≤ w ^ 8 := by
    have idealMembershipAddBound : (20:ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) hLog12 4
    have h3 : (32 * t ^ 14) ^ 3 ≤ (w ^ 8) ^ 3 := by
      calc (32 * t ^ 14) ^ 3 = 32768 * t ^ 42 := by ring
        _ ≤ t ^ 4 * t ^ 42 := by gcongr; norm_num at idealMembershipAddBound; linarith
        _ = t ^ 46 := by ring
        _ ≤ t ^ 500 := pow_le_pow_right₀ ht1Aux (by norm_num)
        _ ≤ J := hPowEqBy_109
        _ = w ^ 24 := hwJ.symm
        _ = (w ^ 8) ^ 3 := by ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h3
  have hPowEq_347 : 0 < w ^ 8 := by positivity
  have hPowEqOneLePow_32 : (1:ℝ) ≤ t ^ 14 := one_le_pow₀ ht1Aux
  have hPowEq_381 : (4:ℝ) ≤ w ^ 8 := by linarith
  set q : ℝ := 2 * (w ^ 8)⁻¹ with hq
  have hCastPos : 0 < q := by positivity
  have hByEq_278 : q ≤ 2⁻¹ := by
    calc q = 2 * (w ^ 8)⁻¹ := hq
      _ ≤ 2 * (4:ℝ)⁻¹ := by gcongr
      _ = 2⁻¹ := by norm_num
  have hq1Aux : 1 - q > 0 := by linarith
  have hHp : Real.binEntropy p ≤ Real.binEntropy q :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hp0, le_trans hp hByEq_278⟩ ⟨hCastPos.le, hByEq_278⟩ hp
  have mvPolynomialEval_43 : Real.binEntropy q ≤ q * t + q := by
    unfold Real.binEntropy
    have hA : Real.log q⁻¹ ≤ t := by
      have hInvLtOneOfOneLtEq : q⁻¹ ≤ J := by
        rw [hq, mul_inv, inv_inv, ← hwJ]
        have : w ^ 8 ≤ w ^ 24 := pow_le_pow_right₀ hw1 (by norm_num)
        linarith
      calc Real.log q⁻¹ ≤ Real.log J := Real.log_le_log (inv_pos.mpr hCastPos) hInvLtOneOfOneLtEq
        _ ≤ t := hB.logBd7
    have hB' : (1 - q) * Real.log (1 - q)⁻¹ ≤ q := by
      have h1 := Real.one_sub_inv_le_log_of_pos hq1Aux
      have h2 : (1 - q) * (1 - (1 - q)⁻¹) ≤ (1 - q) * Real.log (1 - q) :=
        mul_le_mul_of_nonneg_left h1 hq1Aux.le
      have h3 : (1 - q) * (1 - (1 - q)⁻¹) = -q := by
        rw [mul_sub, mul_inv_cancel₀ hq1Aux.ne']; ring
      rw [Real.log_inv]
      linarith
    have hA' : q * Real.log q⁻¹ ≤ q * t := mul_le_mul_of_nonneg_left hA hCastPos.le
    linarith
  have hX : Real.binEntropy p + p * (n * S.real18) ≤ 2 * t ^ 2 * (w ^ 8)⁻¹ := by
    rw [hN.real18]
    have hpn : p * (n * (11 * t)) ≤ q * (n * (11 * t)) := mul_le_mul_of_nonneg_right hp (by positivity)
    have httAux : t * (11 * (n : ℝ) + 20) ≤ t * t := mul_le_mul_of_nonneg_left subIff_4 ht0Aux.le
    have hkeyAux : t + 1 + n * (11 * t) ≤ t ^ 2 := by nlinarith
    have hk : q * (t + 1 + n * (11 * t)) ≤ q * t ^ 2 := mul_le_mul_of_nonneg_left hkeyAux hCastPos.le
    have hq2Aux : 2 * t ^ 2 * (w ^ 8)⁻¹ = q * t ^ 2 := by rw [hq]; ring
    rw [hq2Aux]
    nlinarith
  have hsq : Real.sqrt (Real.binEntropy p + p * (n * S.real18)) ≤ 1 / (4 * t ^ 6) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have e1 : 2 * t ^ 2 * (w ^ 8)⁻¹ = (2 * t ^ 2) / w ^ 8 := by ring
    have e2 : (1 / (4 * t ^ 6)) ^ 2 = 1 / (16 * t ^ 12) := by ring
    calc _ ≤ 2 * t ^ 2 * (w ^ 8)⁻¹ := hX
      _ ≤ (1 / (4 * t ^ 6)) ^ 2 := by
        rw [e1, e2, div_le_div_iff₀ hPowEq_347 (by positivity)]
        calc 2 * t ^ 2 * (16 * t ^ 12) = 32 * t ^ 14 := by ring
          _ ≤ w ^ 8 := hwt
          _ = 1 * w ^ 8 := by ring
  show 4 * (S.lam : ℝ) * Real.sqrt (Real.binEntropy p + p * (n * S.real18)) ≤ S.lam / t ^ 6
  have hlam : (0:ℝ) ≤ S.lam := S.lam.2
  calc 4 * (S.lam : ℝ) * Real.sqrt (Real.binEntropy p + p * (n * S.real18))
      ≤ 4 * S.lam * (1 / (4 * t ^ 6)) := by gcongr
    _ = S.lam / t ^ 6 := by ring
end Arithmetic.E.PairUpper
end
end
/- P.M32469 -/
section
noncomputable section
namespace Arithmetic.E.PairUpper
theorem powLeExp_22 (u : ℝ) (hu : 0 ≤ u) : u ^ 2 ≤ Real.exp u := by
  have h1 : u ≤ Real.exp (u / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := u / 2) (by linarith)
    nlinarith [sq_nonneg (u - 2)]
  have h2 : Real.exp u = Real.exp (u / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [h2]
  exact pow_le_pow_left₀ hu h1 2
theorem powLeExp_13 (t : ℝ) (K : ℕ) (hK : (K : ℝ) ^ 2 ≤ t) : t ^ K ≤ Real.exp t := by
  have ht0Aux : 0 ≤ t := le_trans (sq_nonneg _) hK
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · rw [h0, pow_zero]
    exact Real.one_le_exp ht0Aux
  · have hk : (1 : ℝ) ≤ K := by exact_mod_cast hpos
    have hk0Aux : (0 : ℝ) < K := by linarith
    have hku : (K : ℝ) * (t / K) = t := by field_simp
    have hu : (K : ℝ) ≤ t / K := by
      rw [le_div_iff₀ hk0Aux]; nlinarith
    have hu0 : 0 ≤ t / K := by linarith
    calc t ^ K = ((K : ℝ) * (t / K)) ^ K := by rw [hku]
      _ ≤ ((t / K) ^ 2) ^ K := pow_le_pow_left₀ (by positivity) (by nlinarith) K
      _ ≤ (Real.exp (t / K)) ^ K := pow_le_pow_left₀ (by positivity) (powLeExp_22 _ hu0) K
      _ = Real.exp t := by rw [← Real.exp_nat_mul, hku]
theorem logBound_176 : (1 : ℝ) ≤ Real.log 3 := by
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have := Real.log_le_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at this
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem unfoldLtOfLtOfLe_2 : SubmodPowerSeriesCond := by
  intro M n J hJA
  have hR3 : (3 : ℝ) ^ Sm16 M n ≤ J := by
    have h := hJA
    unfold sm72 at h
    push_cast at h
    exact h
  have hIdealEqBy : 0 < J := lt_of_lt_of_le (by positivity) hR3
  have hLogEq_5 := logBound_176
  have hSmEqMaxSm : (Sm16 M n : ℝ) = (maxSubmod M n : ℝ) ^ 2 + 10 ^ 6 * ((max18 M n : ℝ) + 1) ^ 3 + (maxAux_13 M n : ℝ)
      + 11 * (n : ℝ) + 20 + 10 ^ 30 := by
    simp only [Sm16]; push_cast; ring
  have normAddLe : (Sm16 M n : ℝ) ≤ Real.log J := by
    have h1 : Real.log ((3 : ℝ) ^ Sm16 M n) ≤ Real.log J := Real.log_le_log (by positivity) hR3
    rw [Real.log_pow] at h1
    have : (0 : ℝ) ≤ Sm16 M n := Nat.cast_nonneg _
    nlinarith
  have hJt : J = Real.exp (Real.log J) := (Real.exp_log hIdealEqBy).symm
  have hK2 : (0 : ℝ) ≤ (maxSubmod M n : ℝ) ^ 2 := by positivity
  have hMBound : (0 : ℝ) ≤ 10 ^ 6 * ((max18 M n : ℝ) + 1) ^ 3 := by positivity
  have hC0Aux : (0 : ℝ) ≤ (maxAux_13 M n : ℝ) := Nat.cast_nonneg _
  have hn0Aux : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hT0Aux : pSL ≤ Real.log J := by unfold pSL; linarith
  have hAlgebraMapNeMapNeZero_2 : (10 : ℝ) ^ 30 ≤ Real.log J := hT0Aux
  have ht1Aux : (1 : ℝ) ≤ Real.log J := by linarith
  have hExpEqExpLeExp : Real.log J ^ maxSubmod M n ≤ J := by
    rw [hJt, Real.log_exp]
    exact powLeExp_13 _ _ (by linarith)
  have hmono : ∀ a : ℕ, a ≤ maxSubmod M n → Real.log J ^ a ≤ J := fun a ha =>
    le_trans (pow_le_pow_right₀ ht1Aux ha) hExpEqExpLeExp
  have hbc : rootsAux_2 M n * cW n ≤ maxSubmod M n := by unfold maxSubmod; omega
  have hCK : maxAux_13 M n ≤ maxSubmod M n := by unfold maxSubmod; omega
  have hValueEqZero_18 : 10 * (rootsAux_2 M n + 30) ≤ maxSubmod M n := by unfold maxSubmod; omega
  refine ⟨hT0Aux, by linarith, hmono _ hbc, fun c₀ hc₀ => ?_⟩
  have hByEq_5 : (20 : ℝ) ≤ J := by
    have := Real.add_one_le_exp (Real.log J)
    rw [← hJt] at this
    linarith
  have hb20 : 20 ≤ rootsAux_2 M n := by
    have h1 : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 10 ≤ max18 M n := le_trans (le_max_right n 10) (le_max_left _ _)
    unfold rootsAux_2; omega
  have monicAux_38 : (M : ℝ) ≤ (max18 M n : ℝ) := by exact_mod_cast le_max_right (max n 10) M
  have hx0 : (0 : ℝ) ≤ (max18 M n : ℝ) := Nat.cast_nonneg _
  have hmxImpl : (max18 M n : ℝ) ≤ 10 ^ 6 * ((max18 M n : ℝ) + 1) ^ 3 := by
    nlinarith only [hx0, pow_nonneg hx0 3, sq_nonneg (max18 M n : ℝ)]
  have httAux : Real.log J ≤ Real.log J ^ 2 := by nlinarith only [ht1Aux]
  exact ⟨le_rfl, hByEq_5, hb20, ⟨by linarith, by linarith, by linarith⟩, hmono _ hCK, hmono _ hValueEqZero_18⟩
end Arithmetic.E.PairUpper
end
end
/- P.M28314 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open APF APF.Ultralimits APF.Ultralimits.BddDeg
theorem powBoundAux_828 {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1 / 400) : (1 + η) ^ 2 * (3 / 8 + 3 * η) ≤ 2 / 5 := by
  have e2 : η * η ≤ η / 400 := by nlinarith
  have e3A : η * η * η ≤ η / 400 := by nlinarith [mul_nonneg h0 h0]
  nlinarith
theorem logTpos : SrMem := by
  intro A d n W
  have hB := W.containsSpecialLinearLog
  have hTBd5 : (20 : ℝ) ≤ Real.log W.J := by
    have h := hB.hPowBd14.2.1
    have : (0 : ℝ) ≤ 11 * (n : ℝ) := by positivity
    linarith
  have tpos : 0 < Real.log W.J := by linarith
  have b1A : 1 ≤ W.b := by have := hB.hBBd2; omega
  have hη : srMem W.J = (Real.log W.J ^ 2)⁻¹ := by
    show (Real.log W.J)⁻¹ ^ 2 = _
    rw [inv_pow]
  have hSrMem3 : 0 < srMem W.J := by rw [hη]; positivity
  have hSrEqSimp : srMem W.J * Real.log W.J ^ 2 = 1 := by rw [hη]; field_simp
  have hLog80 : (400 : ℝ) ≤ Real.log W.J ^ 2 := by nlinarith
  have hSrEqLeMul : srMem W.J ≤ 1 / 400 := by nlinarith [mul_le_mul_of_nonneg_left hLog80 hSrMem3.le]
  have hSrMem2 : srMem W.J < 1 / 4 := by linarith
  have hLogEqBy_66 : (20 : ℝ) ≤ Real.log W.J ^ W.b := by
    have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log W.J) b1A
    rw [pow_one] at this
    linarith
  have hLog81 : 0 < Real.log W.J ^ W.b := by linarith
  have hs := rangeBdNonneg (θ := 1 / 2) (η := srMem W.J) (L := Real.log W.J ^ W.b) (by norm_num) (by norm_num)
    hSrMem3 hSrMem2 hLog81
  have hmem := memPosMem (θ := 1 / 2) (η := srMem W.J) (L := Real.log W.J ^ W.b) (by norm_num) (by norm_num)
    hSrMem3 hSrMem2 hLog81
  have hΛ : ∀ l ∈ W.Λ, 0 < l := fun l hl => by have := (hmem l hl).1; linarith
  have hX := PPM.SideWindows.sumBd18 hSrMem3 hSrMem2 hΛ
  have hk : zilberHeights W.J W.Λ = ∑ l ∈ cardLI (1 / 2) (srMem W.J) (Real.log W.J ^ W.b),
      ResGeo.lo (srMem W.J) l ^ 2 * ResGeo.winMass (srMem W.J) := rfl
  rw [← hk] at hs
  replace hX : zilberHeights W.J W.Λ ≤ PPM.zetaA (srMem W.J) W.Λ ∧
      PPM.zetaA (srMem W.J) W.Λ ≤ (1 + srMem W.J) ^ 2 * zilberHeights W.J W.Λ := hX
  have hLogEqBd : Real.log W.J ^ W.b ≤ ((lePrimes W.b W.J : ℕ) : ℝ) := logBd17
  have hLogEqCeilLtAddOne : ((lePrimes W.b W.J : ℕ) : ℝ) < Real.log W.J ^ W.b + 1 := Nat.ceil_lt_add_one hLog81.le
  set L := Real.log W.J ^ W.b with hL
  set K := zilberHeights W.J W.Λ with hK
  set X := PPM.zetaA (srMem W.J) W.Λ with hAlgEqEval
  set η := srMem W.J with antidiagonalTuple5
  set lam := ((lePrimes W.b W.J : ℕ) : ℝ) with hlam
  rw [abs_le] at hs
  obtain ⟨hs₁, hs₂⟩ := hs
  have hPowEqSqNonneg : η * L ^ 2 ≤ L ^ 2 / 400 := by nlinarith [sq_nonneg L]
  have hPow134 : 3 / 8 * L ^ 2 - 3 * η * L ^ 2 ≤ K := by nlinarith
  have hSideE : K ≤ (3 / 8 + 3 * η) * L ^ 2 := by nlinarith
  have valueNeZero_21 : 0 ≤ lam := by positivity
  have hLam18 : lam ^ 2 ≤ (L + 1) ^ 2 := by nlinarith
  have L1 : (L + 1) ^ 2 ≤ 441 / 400 * L ^ 2 := by nlinarith
  have one : lam ^ 2 / 3 ≤ K := by nlinarith
  have K0 : 0 ≤ K := le_trans (by positivity) one
  have powLeAck_5 : (1 + η) ^ 2 ≤ 1 + 3 * η := by nlinarith
  have three : X ≤ (1 + 3 / W.t ^ 2) * K := by
    have e : 3 / W.t ^ 2 = 3 * η := by
      show 3 / Real.log W.J ^ 2 = 3 * η
      rw [hη, div_eq_mul_inv]
    rw [e]
    exact hX.2.trans (mul_le_mul_of_nonneg_right powLeAck_5 K0)
  have four : X ≤ 2 / 5 * lam ^ 2 := by
    have a := mul_le_mul_of_nonneg_left hSideE (sq_nonneg (1 + η))
    have b := mul_le_mul_of_nonneg_right (powBoundAux_828 hSrMem3.le hSrEqLeMul) (sq_nonneg L)
    have c : L ^ 2 ≤ lam ^ 2 := by rw [sq, sq]; exact mul_le_mul hLogEqBd hLogEqBd hLog81.le valueNeZero_21
    have a' : (1 + η) ^ 2 * ((3 / 8 + 3 * η) * L ^ 2) = (1 + η) ^ 2 * (3 / 8 + 3 * η) * L ^ 2 := by ring
    linarith [hX.2]
  exact ⟨one, hX.1, three, four⟩
end Arithmetic.E.PairUpper
end
end
/- P.M52441 -/
section
namespace Arithmetic.E.PairUpper
open Arithmetic.E
theorem powBoundAux_1692 (n : ℕ) : Sm16 2000 n ≤ 2 ^ 110 * (2 ^ n) ^ 24 := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = 2 ^ n := ⟨_, rfl⟩
  rw [← hA]
  have hnA : n < A := hA ▸ Nat.lt_two_pow_self (n := n)
  have hA1 : 1 ≤ A := hA ▸ Nat.one_le_two_pow
  have hle : ∀ i j : ℕ, i ≤ j → A ^ i ≤ A ^ j := fun i j h => Nat.pow_le_pow_right hA1 h
  have hm : max18 2000 n ≤ 2001 * A := by
    unfold max18
    exact max_le (max_le (by omega) (by omega)) (by omega)
  have hPowEqBy_616 : 1755 ^ n ≤ A ^ 11 := by
    calc 1755 ^ n ≤ 2048 ^ n := Nat.pow_le_pow_left (by norm_num) n
      _ = A ^ 11 := by
        rw [hA, show (2048 : ℕ) = 2 ^ 11 by norm_num, ← pow_mul, ← pow_mul, Nat.mul_comm]
  have hGcdDvdRightEq : A ^ 1 ≤ A ^ 11 := hle 1 11 (by norm_num)
  have artinLSeriesFilter_4 : A ^ 0 ≤ A ^ 11 := hle 0 11 (by norm_num)
  rw [pow_one] at hGcdDvdRightEq
  rw [pow_zero] at artinLSeriesFilter_4
  have hb : rootsAux_2 2000 n ≤ 2023 * A ^ 11 := by
    unfold rootsAux_2
    omega
  have hc : cW n = 1729 * A := by unfold cW; rw [hA]
  have hbc : rootsAux_2 2000 n * cW n ≤ 3497767 * A ^ 12 := by
    calc rootsAux_2 2000 n * cW n ≤ (2023 * A ^ 11) * (1729 * A) := Nat.mul_le_mul hb hc.le
      _ = 3497767 * A ^ 12 := by ring
  have hPowEq_21 : A ^ 1 ≤ A ^ 12 := hle 1 12 (by norm_num)
  have hAddCommEq : A ^ 11 ≤ A ^ 12 := hle 11 12 (by norm_num)
  have valueEqZero_94 : A ^ 0 ≤ A ^ 12 := hle 0 12 (by norm_num)
  rw [pow_one] at hPowEq_21
  rw [pow_zero] at valueEqZero_94
  have hC : maxAux_13 2000 n ≤ 3497767 * A ^ 12 := by
    unfold maxAux_13
    exact max_le hbc (by omega)
  have hK : maxSubmod 2000 n ≤ 7016064 * A ^ 12 := by
    unfold maxSubmod
    omega
  have hK2 : maxSubmod 2000 n ^ 2 ≤ 7016064 ^ 2 * A ^ 24 := by
    calc maxSubmod 2000 n ^ 2 ≤ (7016064 * A ^ 12) ^ 2 := Nat.pow_le_pow_left hK 2
      _ = 7016064 ^ 2 * A ^ 24 := by ring
  have hm1 : max18 2000 n + 1 ≤ 2002 * A := by omega
  have hMBound : (max18 2000 n + 1) ^ 3 ≤ 2002 ^ 3 * A ^ 3 := by
    calc (max18 2000 n + 1) ^ 3 ≤ (2002 * A) ^ 3 := Nat.pow_le_pow_left hm1 3
      _ = 2002 ^ 3 * A ^ 3 := by ring
  have hLogEqBy_70 : A ^ 1 ≤ A ^ 24 := hle 1 24 (by norm_num)
  have hPowEq_461 : A ^ 3 ≤ A ^ 24 := hle 3 24 (by norm_num)
  have hPowEqPowAdd_3 : A ^ 12 ≤ A ^ 24 := hle 12 24 (by norm_num)
  have hPowEq_676 : A ^ 0 ≤ A ^ 24 := hle 0 24 (by norm_num)
  rw [pow_one] at hLogEqBy_70
  rw [pow_zero] at hPowEq_676
  unfold Sm16
  norm_num at hK2 hMBound ⊢
  omega
theorem unfoldSubmod_2 : AuxConstantCond := by
  intro n m hnm
  unfold sm72 auxiliaryConstant
  have h2 : 2 * Sm16 2000 n ≤ 2 ^ (100000 * m + 100000) := by
    have hr := powBoundAux_1692 n
    calc 2 * Sm16 2000 n ≤ 2 * (2 ^ 110 * (2 ^ n) ^ 24) := Nat.mul_le_mul_left 2 hr
      _ = 2 ^ (24 * n + 111) := by
        rw [← pow_mul, pow_add, Nat.mul_comm n 24]
        ring
      _ ≤ 2 ^ (100000 * m + 100000) := Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 3 ^ Sm16 2000 n ≤ 4 ^ Sm16 2000 n := Nat.pow_le_pow_left (by norm_num) _
    _ = 2 ^ (2 * Sm16 2000 n) := by rw [pow_mul]; norm_num
    _ ≤ 2 ^ 2 ^ (100000 * m + 100000) := Nat.pow_le_pow_right (by norm_num) h2
end Arithmetic.E.PairUpper
end
/- P.M82650 -/
section
open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open APF APF.Ultralimits APF.Ultralimits.BddDeg RMA APF.PPM.SideWindows
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
theorem logCastNonneg : ContainsSpecialLinearLogCond := by
  classical
  intro A d c₀ n b C J hA hB matNeZero
  have ht : (20 : ℝ) ≤ Real.log J := by
    have := hB.hPowBd14.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have addBd7 : 3 ≤ Real.log J := by linarith
  have hJA : (20 : ℝ) ≤ J := hB.hJBound
  have hb2 : 2 ≤ b := le_trans (by norm_num) hB.hBBd2
  obtain ⟨hη, existsCongr⟩ := valNonneg19 addBd7
  have h0 : (1 : ℝ) / 2 ≤ 1 / 2 := le_rfl
  have h1 : (1 : ℝ) / 2 < 1 := by norm_num
  have small : 3 * srMem J < 1 - 1 / 2 := by
    have e1 : srMem J ≤ 1 / 400 := by
      rw [srMem, inv_pow]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hL : 0 < Real.log J ^ b := by positivity
  set Λ : Finset ℝ := cardLI (1 / 2) (srMem J) (Real.log J ^ b) with hΛ
  have mem := memPosMem h0 h1 hη existsCongr hL
  have pos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := matNeZero Λ (fun l hl => ⟨(mem l hl).1,
    le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (hlImMem h0 hη existsCongr hL)
  have low : 27 ≤ Real.log J ^ b := by
    have : Real.log J ^ 2 ≤ Real.log J ^ b := pow_le_pow_right₀ (by linarith) hb2
    nlinarith
  have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
    have p1 : Real.log J ^ b ≤ Real.log J ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) (by omega)
    have p2 := hB.hPowLeJ_3
    have p3A : J ^ 2 ≤ J ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  choose ζ' comapSm3 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    exLam (hKN P h.1 h.2).2 hη.le (nonempIffNeEmptyEmpty h0 h1 hη existsCongr hL small)
      (lowSubset h0 h1 hη existsCongr low (high.trans h.1)) (cardBd21 h0 h1 hη existsCongr) (lam := lePrimes b J)
      fun l hl => (mem l hl).2.trans logBd17
  let ζ : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then limNe (𝒥 P h.1 h.2) else fun _ _ => 0
  let adjoinRange_26 : ∀ P : Nat.Primes, BotCases (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0
  have log11 : PrimesResErr d b C J Λ ζ := ⟨addBd7, fun l hl => ⟨pos l hl, (mem l hl).2⟩,
    (cardBd16 h0 h1 hη existsCongr).trans_eq ?_, 𝒥, fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩
  rotate_left
  · rw [srMem, inv_pow, div_inv_eq_mul]
  · have hh : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := ⟨h, h'⟩
    funext σ _
    exact dif_pos hh
  have hPowBound_146 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
      PrNeZeroSide (srMem J) Λ (lePrimes b J) (adjoinRange_26 P) (ζ P) := by
    intro P h h'
    have hh : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := ⟨h, h'⟩
    exact (comapSm3 P hh).congr (by funext σ _; exact dif_pos hh) (by funext σ _; exact dif_pos hh)
  exact ⟨⟨b, C, c₀, J, hA, hB, ζ, adjoinRange_26, log11, hPowBound_146⟩, rfl, rfl, rfl, rfl⟩
end Arithmetic.E.PairUpper
end
end
/- P.M77259 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.PairUpper
open Arithmetic.E
theorem maxCond_3 : MaxCond_10 := by
  intro Q x w w' hQ hx hww
  exact ⟨hx.le.trans (zpow_le_zpow_right₀ hQ hww)⟩
theorem maxCond_6 : MaxCond_15 := by
  intro Q x y w w' hQ hx hy
  have hQ1Aux : (1:ℝ) ≤ Q := hQ.out
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ1Aux).ne'
  refine ⟨?_⟩
  rw [abs_mul, zpow_add₀ hAevalGtElim]
  exact mul_le_mul hx.le hy.le (abs_nonneg _) (zpow_nonneg (by linarith) _)
theorem maxCond : MaxCond_14 := by
  intro Q x y w w' hQ hx hy
  have hQ2Aux : (2:ℝ) ≤ Q := hQ.out
  have hQ1Aux : (1:ℝ) ≤ Q := by linarith
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ1Aux).ne'
  refine ⟨?_⟩
  have h1 : Q ^ w ≤ Q ^ (max w w') := zpow_le_zpow_right₀ hQ1Aux (le_max_left _ _)
  have h2 : Q ^ w' ≤ Q ^ (max w w') := zpow_le_zpow_right₀ hQ1Aux (le_max_right _ _)
  have h3 : Q ^ (max w w' + 1) = Q ^ (max w w') * Q := by rw [zpow_add₀ hAevalGtElim, zpow_one]
  have h4 : 0 ≤ Q ^ (max w w') := zpow_nonneg (by linarith) _
  have h5 : Q ^ (max w w') * 2 ≤ Q ^ (max w w') * Q := mul_le_mul_of_nonneg_left hQ2Aux h4
  have hx' := abs_le.mp (hx.le.trans h1)
  have hy' := abs_le.mp (hy.le.trans h2)
  rw [h3, abs_le]
  constructor <;> linarith [hx'.1, hx'.2, hy'.1, hy'.2]
theorem absPowMulComm : CardCondCond_17 := by
  intro Q x w k hQ hx
  refine ⟨?_⟩
  rw [abs_pow, mul_comm, zpow_mul, zpow_natCast]
  gcongr
  exact hx.le
theorem cardCond_27 : CardCond_41 := by
  intro Q x w hQ hx
  have hQ1Aux : (1:ℝ) ≤ Q := hQ.out
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ1Aux).ne'
  refine ⟨?_⟩
  set m : ℤ := (w + 1) / 2 with hm
  have hwmAux : w ≤ m + m := by omega
  have isMaxAux12 : 0 ≤ Q ^ m := zpow_nonneg (by linarith) _
  rw [abs_of_nonneg (Real.sqrt_nonneg x)]
  have h1 : x ≤ Q ^ m * Q ^ m := by
    calc x ≤ |x| := le_abs_self x
      _ ≤ Q ^ w := hx.le
      _ ≤ Q ^ (m + m) := zpow_le_zpow_right₀ hQ1Aux hwmAux
      _ = Q ^ m * Q ^ m := zpow_add₀ hAevalGtElim m m
  calc √x ≤ √(Q ^ m * Q ^ m) := Real.sqrt_le_sqrt h1
    _ = Q ^ m := Real.sqrt_mul_self isMaxAux12
theorem addLePow_253 (n : ℕ) : (n : ℝ) + 1 ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [pow_succ]
    push_cast
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    linarith
theorem cardCond_32 : CardCond_34 := by
  intro Q k hQ
  have hQ2Aux : (2:ℝ) ≤ Q := hQ.out
  refine ⟨?_⟩
  rw [zpow_natCast, abs_of_nonneg (Nat.cast_nonneg k)]
  calc (k:ℝ) ≤ 2 ^ k := by linarith [addLePow_253 k]
    _ ≤ Q ^ k := by gcongr
theorem cardCond_30 : CardCond_32 := by
  intro ι Q s f w k hQ hcard hf
  have hAevalGtElim : Q ≠ 0 := (lt_of_lt_of_le one_pos hQ).ne'
  have hAevalEqZero_2 : 0 ≤ Q ^ w := zpow_nonneg (by linarith) _
  refine ⟨?_⟩
  calc |∑ i ∈ s, f i| ≤ ∑ i ∈ s, |f i| := Finset.abs_sum_le_sum_abs f s
    _ ≤ ∑ i ∈ s, Q ^ w := Finset.sum_le_sum fun i hi => (hf i hi).le
    _ = (s.card : ℝ) * Q ^ w := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Q ^ k * Q ^ w := mul_le_mul_of_nonneg_right hcard hAevalEqZero_2
    _ = Q ^ ((k : ℤ) + w) := by rw [zpow_add₀ hAevalGtElim, zpow_natCast]
end Arithmetic.E.PairUpper
end
end
/- P.M37072 -/
section
open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM
open Ultralimits Ultralimits.BddDeg
theorem resLim {R : UFTopUnif} (S : IndepH R) (mvPolynomialIff naturalAux_20 : ℕ → ℝ)
    (ζ : ∀ p : ℕ × Nat.Primes, BotCases (p := p.2) (S.A.res p.2) R.n)
    (lim : Tendsto (fun i => mvPolynomialIff i / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 S.κ))
    (hTendstoGtLam_3 : Tendsto (fun i => naturalAux_20 i / S.lam i) (R.U : Filter ℕ) (𝓝 S.κ₁))
    (zeta : ∀ᶠ p in R.filterPrimes, SmOnePt (ζ p) (mvPolynomialIff p.1) (naturalAux_20 p.1) (S.lam p.1))
    (opTgt : ∀ ε > 0, ∀ᶠ p in R.filterPrimes, ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
      (E : σ → MSS → ZMod ((p.2 : ℕ) ^ R.n)) (a : σ × Fin R.n → ℝ≥0), LocU (fun ω α => E α ω) →
      dist (ζ p E a) (S.ζ p E a) ≤ ε * (∑ q, (a q : ℝ)) * S.lam p.1) :
    ∃ S' : IndepH R, S'.κ = S.κ ∧ S'.κ₁ = S.κ₁ ∧ S'.mvPolynomialIff = mvPolynomialIff ∧
      ∀ q : ∀ p : ℕ × Nat.Primes, ∀ W : ResGeo.ResGG p.2, BotCases (p := p.2) W R.n → Prop,
        (∀ᶠ p in R.filterPrimes, q p _ (ζ p)) → ∀ᶠ p in R.filterPrimes, q p _ (S'.ζ p) :=
  ⟨{ S with
      mvPolynomialIff := mvPolynomialIff
      naturalAux_20 := naturalAux_20
      hTendstoGtLam := lim
      hTendstoGtLam_2 := hTendstoGtLam_3
      ζ := ζ
      lam3 := zeta
      rangeAux_3 := fun _ _ _ k _ hNeA ha hε => SideWindows.filterPrimesLam lim opTgt k hNeA ha hε
      lift := fun z hz j => by
        obtain ⟨L, y, E, size, adm, height, hat, red⟩ := S.lift z hz j
        exact ⟨L, y, E, size, adm, height, hat, SideWindows.distEqFilterPrimes opTgt hat.1 red⟩ },
    rfl, rfl, rfl, fun _ h => h⟩
theorem filterPrimesEq_2 {A : AGG} (d : ArakDeg A) {C} (hA : d.NumMap C) {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1)
    (R : UFTopUnif) : ∃ S : IndepH R, S.κ = (1 - θ ^ 2) / 2 ∧ S.κ₁ = 1 - θ ∧
      ∀ᶠ p in R.filterPrimes, ValMvP (S.ζ p) (S.mvPolynomialIff p.1) := by
  obtain ⟨b, C', Λ, ζ, ζ', hb, both, hκ, hκ₁⟩ := SideWindows.primesRes_3 (andLamBoundGt d hA) R.n h0 h1
  have hT := both.mono fun _ h => h.1
  have largeAux := R.hJA.eventually (Real.tendsto_log_atTop.eventually_ge_atTop 3)
  let S : IndepH R := {
    A := A
    d := d
    c₀ := C
    hA := hA
    lam := fun i => lePrimes b (R.J i)
    tendstoGtLam_2 := tendsto_nat_ceil_atTop.comp ((tendstoGtLog_6 (by omega)).comp R.hJA)
    powBd15 := largeAux.mono fun i ht => (le_self_pow₀ (by linarith) (by omega)).trans logBd17
    lamLeExp := by
      filter_upwards [largeAux, R.hJA.eventually (logLePow_6 (b + 1) (by norm_num : (0 : ℝ) < 1 / 20))]
        with i ht le using (logBound_87 ht).trans le
    κ := (1 - θ ^ 2) / 2
    κ₁ := 1 - θ
    hValuePos_7 := by nlinarith
    mvPolynomialIff := fun i => zilberHeights (R.J i) (Λ (R.J i))
    naturalAux_20 := fun i => srMem3 (R.J i) (Λ (R.J i))
    hTendstoGtLam := hκ.comp R.tendstoFilter
    hTendstoGtLam_2 := hκ₁.comp R.tendstoFilter
    ζ := fun p => ζ (R.J p.1) p.2
    lam3 := filterPrimesSubringMembership hT
    rangeAux_3 := fun _ _ _ k _ hNeA ha hε => filterPrimes_5 hT hκ k hNeA ha hε
    lift := fun _ hz j => exliftA hA hb hT hκ hz j }
  have lim := SideWindows.tendstoGtAtTop_36 (g := fun J => zetaA (srMem J) (Λ J)) 2 (fun _ => sq_nonneg _) hκ
    (hT.mono fun _ h => SideWindows.sumBd18 (valNonneg19 h.largeAux).1 (valNonneg19 h.largeAux).2 fun l hl => (h.mem l hl).1)
  have hTendstoGtLam_3 := SideWindows.tendstoGtAtTop_36 (g := fun J => zeta2 (srMem J) (Λ J)) 1 (fun _ => Nat.cast_nonneg _) hκ₁
    (hT.mono fun _ h => by
      simpa only [pow_one] using
        SideWindows.windowSumBounds (valNonneg19 h.largeAux).1 (valNonneg19 h.largeAux).2 fun l hl => (h.mem l hl).1)
  have comapSm3 : ∀ᶠ p in R.filterPrimes, SideWindows.PrNeZeroSide (srMem (R.J p.1)) (Λ (R.J p.1)) (lePrimes b (R.J p.1))
      (ζ' (R.J p.1) p.2) (ζ (R.J p.1) p.2) := by
    filter_upwards [powBoundAux_316, R.tendstoFilterPrimes.eventually (filter3 both)] with p subA h using h.2 p.2 subA.1 subA.2
  have small := (tendstoSubringMembership.const_mul √(2 * R.n)).comp (R.tendstoFilter.comp R.tendstoFilterPrimes)
  rw [mul_zero] at small
  obtain ⟨S', e, e₁, mvPolynomialIff, keep⟩ := resLim S (fun i => zetaA (srMem (R.J i)) (Λ (R.J i)))
    (fun i => zeta2 (srMem (R.J i)) (Λ (R.J i))) (fun p => ζ' (R.J p.1) p.2) (lim.comp R.tendstoFilter)
    (hTendstoGtLam_3.comp R.tendstoFilter) (comapSm3.mono fun _ h => h.lam3) fun ε hε => by
      filter_upwards [comapSm3, small.eventually_le_const hε] with p h le σ _ _ E a hE
      exact (h.opTgt E a hE).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right le (by positivity)) (Nat.cast_nonneg _))
  refine ⟨S', e, e₁, ?_⟩
  rw [mvPolynomialIff]
  exact keep (fun p _ ξ => ValMvP ξ (zetaA (srMem (R.J p.1)) (Λ (R.J p.1)))) (comapSm3.mono fun _ h => h.exact)
end APF.PPM
end
end
/- P.M79333 -/
section
namespace Arithmetic.G
open APF APF.PPM APF.Ultralimits
theorem matrixAux_461 (h : HasBinModel) (R : UFTopUnif) : Nonempty (FSF matrixAux_219 R) := by
  obtain ⟨m⟩ := h
  obtain ⟨A⟩ := nonempbinModel m
  obtain ⟨d⟩ := nonempDeg A
  obtain ⟨C, hA⟩ := d.existsAtTopFilterUpwards
  obtain ⟨S, -, -, hS⟩ := filterPrimesEq_2 d hA (θ := 1 / 2) le_rfl one_half_lt_one R
  exact ⟨⟨S, hS, hS.mono fun _ hp => hp.normal⟩⟩
end Arithmetic.G
end
/- P.M14770 -/
section
namespace Arithmetic.G
open APF
theorem cardEq_88 (hD : DepSubmodCond PPM.matrixAux_219) (hW : ArithCond_154 PPM.matrixAux_219)
    (hA : ArithCond_145 PPM.matrixAux_219) (hR : DepSmallCond PPM.matrixAux_219) (hB : ValCondCond_2 PPM.matrixAux_219) : ComputableMonotoneCond :=
  keyVal (fun R _ => matrixAux_461 nonempty_binaryGaussianModel R) hD hW hA hR hB
end Arithmetic.G
end
/- P.M34259 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial ConstTuple ConstTuple.ContainsSpecialLinearNumField
namespace OneMonomZeroTheory
variable {ι κ φ : Type} {m s k : ℕ} {τ : ι → ℝ} {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
theorem mulEqEval {L : Type} (v : inrE fun _ : L => m + 1) : natBd p v * (p : ℝ) ^ m = (p : ℝ) ^ v.1.2 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [natBd]
  field_simp
  ring
theorem inlInrEqDep_2 (a : ProjH fun _ : ArithCarrier ι φ s => m + 1) :
    idlEqP p (inlInr_3 (m + 1) k τ) a * (p : ℝ) ^ m = dep3 p (m + 1) k τ a := by
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP, dep3]
  | add a b ha hb => rw [mLeAdd, add_mul, ha, hb, dep3, dep3, dep3, map_add, Nat.cast_add]
  | single v c =>
    have e : inlInr_3 (m + 1) k τ v.1.1 = inlInr_14 (m + 1) k τ v.1.1 := by
      rcases v.1.1 with l | l | l <;> simp [inlInr_3, inlInr_14]
    rw [SigDep.finsuppEqMul, dep3, Finsupp.weight_single, mul_assoc, mul_assoc, mulEqEval, e, smul_eq_mul]
    push_cast
    rfl
theorem addIffInlInr {N : ℕ} {F : psIdl K fun _ : ArithCarrier ι φ s => m + 1} :
    F ∈ submodAux_141 p K (m + 1) k τ N ↔ F ∈ smDep p _ K (inlInr_3 (m + 1) k τ) (N / (p : ℝ) ^ m) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  refine forall₂_congr fun a _ => ?_
  show dep3 p (m + 1) k τ a ≤ N ↔ idlEqP p _ a ≤ _
  rw [le_div_iff₀ hp, inlInrEqDep_2, Nat.cast_le]
theorem succPosMemAdd {N : ℕ} {T : psIdl K fun _ : ArithCarrier ι φ s => m + 1} (h : T ∈ submodAux_111 p K (m + 1) k τ N) :
    pNeTotalDegree K (m + 1) m.succ_pos T ∈ submodAux_141 p K (m + 1) k τ N := by
  classical
  have key := (WVD.mvP14 K fun v : inrE (fun _ : ArithCarrier ι φ s => m + 1) =>
      ((inlInr_14 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).mvPEqMap2 (WVD.mvPMem _)
    (fun v => ((inlInr_14 (m + 1) k τ v.1.1 * p ^ v.1.2 : ℕ) : ℤ))
    (fun v => pNeTotalDegree K (m + 1) m.succ_pos (X v)) N T (fun v _ => by
      rw [pNeTotalDegree, aeval_X]
      split_ifs
      · exact WVD.monotoneMvP _ (Int.natCast_nonneg _) (WVD.MulSubgroups.one _)
      · exact WVD.mvPMem2 _ v)
    fun a ha => by rw [WVD.finsupp2]; exact congrArg _ (h ha)
  intro a ha
  have e : aeval (fun v => pNeTotalDegree K (m + 1) m.succ_pos (X v)) T = pNeTotalDegree K (m + 1) m.succ_pos T :=
    DFunLike.congr_fun (algHom_ext fun v => aeval_X _ v) T
  have := WVD.mvPIffSupp.1 (e ▸ key) a ha
  rw [WVD.finsupp2] at this
  exact Int.ofNat_le.1 this
variable [Fintype κ] [DecidableEq κ]
def detNeZMod (κ : Type) [Fintype κ] : Finset (κ ⊕ κ) := Finset.univ.map Function.Embedding.inr
theorem aevalEqMemMul {x : ℝ} {B : psIdl K fun _ : κ => m + 1} (h : B ∈ smDep3 p _ K 1 1 ⊓ smDep p _ K 1 x) :
    ev K _ (fun i => aevalId p (fun _ : κ ⊕ κ => m + 1) K (.inl i) * aevalId p (fun _ : κ ⊕ κ => m + 1) K (.inr i)) B ∈
      smDep3 p _ K (valLtOne2 (detNeZMod κ)) 1 ⊓ smDep p _ K 1 ((2 : ℕ) * x) := by
  refine ⟨ContainsSpecialLinearNumField.tensorProductMemAdjoin _ fun a ha => ?_, SigDep.depMemDep (fun _ => le_rfl) (fun i => ?_) h.2⟩
  · have hi : ∀ y : κ ⊕ κ, WVD.AnalyticAtH (dep10 (fun _ : κ ⊕ κ => m + 1) K (m + 1) (detNeZMod κ) (0 : Pt p _ K))
        (if y ∈ detNeZMod κ then -1 else 0) m (aevalId p (fun _ : κ ⊕ κ => m + 1) K y) := fun y => by
      have := depMem9 (dep := fun _ : κ ⊕ κ => m + 1) (K := K) (n := m + 1) (detNeZMod κ) (0 : Pt p _ K) y
        (Nat.lt_succ_self m)
      simpa [Pt.map] using this
    have h1 := SigDep.depMemSubmodDep_5 (dep := fun _ : κ ⊕ κ => m + 1) (fun _ => le_rfl)
      (fun i => ((hi (.inl i)).mul (hi (.inr i))).ofeqA (by simp [detNeZMod])) a
    rw [depEqHom, AlgHom.id_apply] at h1
    exact depIffSupp3.2 fun b hb => (depIffSupp3.1 h.1 a ha).trans (depIffSupp3.1 h1 b hb)
  · exact ((depMem3 (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inl i) m).mul
      (depMem3 (dep := fun _ : κ ⊕ κ => m + 1) (n := m + 1) Finset.univ (.inr i) m)).ofeqA (by simp)
theorem evalEqEval {b : Pt p κ (psIdl K fun _ : ArithCarrier ι φ s => m + 1)}
    {r : Pt p (ArithCarrier_3 κ φ s) (psIdl K fun _ : ArithCarrier ι φ s => m + 1)} {e : κ → ℕ} {c : ℕ} (he : ∀ i, e i ≤ c)
    (hb : ∀ i, ∀ j < m + 1, (b i).coeff j ∈ submodAux_141 p K (m + 1) k τ (m * p ^ j) ⊓
      restrictSupport K {a : ProjH (fun _ : ArithCarrier ι φ s => m + 1) | ∀ v, a v ≠ 0 → v.1.1 = evalIff5 ∧ 0 < v.1.2})
    (hr : ∀ i, ∀ j < m + 1, (r (.inl i)).coeff j ∈ submodAux_111 p K (m + 1) k τ (e i * p ^ j))
    (a : ProjH fun _ : κ ⊕ κ => m + 1) :
    ∃ (N : ℕ) (β : psIdl K fun _ : ArithCarrier ι φ s => m + 1) (a' : ProjH fun _ : ArithCarrier_3 κ φ s => m + 1),
      ev K _ (Sum.elim b fun i => WittVector.map (pNeTotalDegree K (m + 1) m.succ_pos).toRingHom (r (.inl i))) (monomial a 1) =
        pNeTotalDegree K (m + 1) m.succ_pos (ev K _ r (monomial a' 1)) * β ∧
      ev K _ r (monomial a' 1) ∈ submodAux_111 p K (m + 1) k τ N ∧ idlEqP p 1 a' = idlEqP p (valLtOne2 (detNeZMod κ)) a ∧
      (N : ℝ) ≤ c * idlEqP p 1 a * (p : ℝ) ^ m ∧
      β ∈ smDep p _ K (inlInr_3 (m + 1) k τ) (m * idlEqP p 1 a) ∧ β ∈ smDep p _ K 1 (m * idlEqP p 1 a) := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have one : ∀ (ω : ArithCarrier ι φ s → ℝ) {x : ℝ}, 0 ≤ x → (1 : psIdl K fun _ : ArithCarrier ι φ s => m + 1) ∈ smDep p _ K ω x :=
    fun ω x hx => depBound_3 hx (by simpa using powDep (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0)
  have one' : ev K (fun _ : ArithCarrier_3 κ φ s => m + 1) r (monomial 0 1) ∈ submodAux_111 p K (m + 1) k τ 0 := fun x hx => by
    classical
    rw [monomial_zero', C_1, map_one] at hx
    rw [Finset.mem_singleton.1 (support_monomial_subset (s := 0) (a := (1 : K)) hx)]
    exact map_zero (Finsupp.weight _)
  have hm : a ∈ AddSubmonoid.closure (Set.range fun v => (Finsupp.single v 1 : ProjH fun _ : κ ⊕ κ => m + 1)) := by
    induction a using Finsupp.induction_linear with
    | zero => exact zero_mem _
    | add a b ha hb => exact add_mem ha hb
    | single v c =>
      rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single]
      exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self v)) c
  induction hm using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, 1, 0, by simp, one', by simp [idlEqP], by simp [idlEqP], one _ (by simp [idlEqP]), one _ (by simp [idlEqP])⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, β, a', e1, e2, e3A, e4, e5, e6⟩ := hx
    obtain ⟨N', β', a'', f1, f2, f3A, f4, f5, pairEq_2⟩ := hy
    have sp : ∀ {σ : Type} (u v : σ →₀ ℕ), (monomial (u + v) 1 : MvPolynomial σ K) = monomial u 1 * monomial v 1 :=
      fun u v => by rw [MvPolynomial.monomial_mul_monomial, one_mul]
    refine ⟨N + N', β * β', a' + a'', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sp, sp, map_mul, map_mul, map_mul, e1, f1]
      ring
    · rw [sp, map_mul]
      intro z hz
      obtain ⟨u, hu, v, hvAux, rfl⟩ := suppEqAdd hz
      exact (map_add _ u v).trans (congrArg₂ (· + ·) (e2 hu) (f2 hvAux))
    · rw [mLeAdd, mLeAdd, e3A, f3A]
    · rw [mLeAdd, Nat.cast_add]
      linarith
    · rw [mLeAdd, mul_add]
      exact mulDep e5 f5
    · rw [mLeAdd, mul_add]
      exact mulDep e6 pairEq_2
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    have hd := mulEqEval (p := p) v
    have h0 := (valPos16 (p := p) v).le
    simp only [SigDep.finsuppEqMul v, Nat.cast_one, one_mul, Pi.one_apply]
    rw [show (monomial (Finsupp.single v 1) 1 : psIdl K fun _ : κ ⊕ κ => m + 1) = X v from rfl, depEqCoeff]
    generalize hvAux : natBd p v = d at hd h0
    obtain ⟨⟨i | i, j⟩, hj⟩ := v
    · have h1 := addIffInlInr.1 (hb i j hj).1
      rw [Nat.cast_mul, Nat.cast_pow, ← hd, ← mul_assoc, mul_div_cancel_right₀ _ hp.ne'] at h1
      refine ⟨0, (b i).coeff j, 0, by simp, one', by simp [idlEqP, valLtOne2, detNeZMod],
        by rw [Nat.cast_zero]; positivity, h1,
        depIffSupp.2 fun z hz => le_trans (le_of_eq ?_) (depIffSupp.1 h1 z hz)⟩
      simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [((hb i j hj).2 hz w (Finsupp.mem_support_iff.1 hw)).1]
      rfl
    · obtain ⟨w, hw⟩ : ∃ w : inrE fun _ : ArithCarrier_3 κ φ s => m + 1, w.1 = (.inl i, j) := ⟨⟨(.inl i, j), hj⟩, rfl⟩
      have vAddRingChar : ev K (fun _ : ArithCarrier_3 κ φ s => m + 1) r (monomial (Finsupp.single w 1) 1) = (r (.inl i)).coeff j := by
        rw [show (monomial (Finsupp.single w 1) 1 : psIdl K fun _ : ArithCarrier_3 κ φ s => m + 1) = X w from rfl, depEqCoeff, hw]
      refine ⟨e i * p ^ j, 1, Finsupp.single w 1, by rw [vAddRingChar, mul_one]; rfl, vAddRingChar ▸ hr i j hj, ?_, ?_,
        one _ (by positivity), one _ (by positivity)⟩
      · rw [SigDep.finsuppEqMul, ← hvAux]
        simp [valLtOne2, detNeZMod, natBd, hw]
      · rw [mul_assoc, hd, Nat.cast_mul, Nat.cast_pow]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (he i)) (by positivity)
end OneMonomZeroTheory
open OneMonomZeroTheory
theorem powPosCastPos_4 (hH : PrimeSubmodCond) (hΦ : PrimeRestrictSupportCond) (hB : PrimeWittVectorCond_5) (hP : MvPolyPrimeCond_6) (hR : MvPolyPrimeCond_8) : MvPolyPrimeCond_11 := by
  classical
  intro ι κ φ _ _ _ n s k hn ofNatH τ ρ u p _ hτ hρ
  rintro _ ⟨B, hMatrixBound_2, rfl⟩ A hA
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hp : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have law := hH ι φ (m + 1) s k hn τ p (ResGeo.PFC p)
  have hAddEq_83 := fun l => CardMvPolyCond_3.powLeRightLeTransLe (m + 1) k τ l (hτ l).2
  obtain ⟨dA, hHasFDerivAtContinuousLinear⟩ := (hΦ ι φ (m + 1) s k hn τ p (ResGeo.PFC p) A).2.2.1 k (((m + 1 + 1) * k ^ 2 : ℕ) * k) hA
    (depIffSupp.2 fun a ha => (suppLeSumLe (ω' := fun _ => (((m + 1 + 1) * k ^ 2 : ℕ) : ℝ))
      (fun l => Nat.cast_le.2 (hAddEq_83 l)) a).trans (by
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (depIffSupp.1 hA a ha) (Nat.cast_nonneg _))
        simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, Pi.one_apply, nsmul_eq_mul]
        exact Finset.sum_congr rfl fun v _ => by ring))
  have fac := evalEqEval (r := subfieldAux_16 (s := s) p (m + 1) k τ ρ u) (c := k * ((m + 1 + 1) * k ^ 2))
    (fun i => (CardMvPolyCond_3.totalDegreeBound_10 _ (ρ i) _ hAddEq_83).trans (Nat.mul_le_mul_right _ (hρ i)))
    (fun i => hB ι φ (m + 1) s k τ p (ResGeo.PFC p) (supportSup (zilberHeights (m + 1) k τ) (ρ i))) (hR ι κ φ (m + 1) s k τ ρ u p)
  have phi := hP ι κ φ (m + 1) s k hn τ ρ u p
  have logBd : k * ((m + 1 + 1) * k ^ 2) * (2 * k) + (m + 1 + 1) * k ^ 2 * k + 3 * ((m + 1) * k) ≤ arithmeticAux_29 (m + 1) k := by
    have scale : ∀ a ≤ 5, (m + 2) * k ^ a ≤ (m + 2) * k ^ 5 := fun a ha =>
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
    have h2 := scale 4 (by norm_num)
    have h3 := scale 3 (by norm_num)
    have h4 := scale 1 (by norm_num)
    rw [arithmeticAux_29, mvPolySupport]
    nlinarith
  have facBd : 2 * k ≤ trEqMul k := by
    have := Nat.le_self_pow (show 8 ≠ 0 by norm_num) k
    rw [trEqMul]
    omega
  generalize aevalEqInl_3 (s := s) (φ := φ) p (ResGeo.PFC p) (m + 1) k τ = Φ at dA hHasFDerivAtContinuousLinear phi ⊢
  generalize hz : (Sum.elim (fun i => wittVector_5 (ι := ι) (φ := φ) (s := s) p (ResGeo.PFC p) (m + 1)
    (supportSup (zilberHeights (m + 1) k τ) (ρ i))) fun i => WittVector.map (pNeTotalDegree (ResGeo.PFC p) (m + 1) m.succ_pos).toRingHom
      (subfieldAux_16 (s := s) p (m + 1) k τ ρ u (.inl i))) = z at fac
  have e : Φ (ev (ResGeo.PFC p) _ (subfieldAux_49 p (m + 1) ρ) B) = ev (ResGeo.PFC p) (fun _ : κ ⊕ κ => m + 1) z
      (ev (ResGeo.PFC p) _ (fun i => aevalId p (fun _ : κ ⊕ κ => m + 1) (ResGeo.PFC p) (.inl i) *
        aevalId p (fun _ : κ ⊕ κ => m + 1) (ResGeo.PFC p) (.inr i)) B) := by
    rw [sfE, sfE]
    refine DFunLike.congr_fun (evalId5L fun i => ?_) B
    have t := fun y => wittVecE2 (K := ResGeo.PFC p) (dep := fun _ : κ ⊕ κ => m + 1) z y
    have t1 := WVD.wittIffCoeff.2 fun j hj => (phi i j (Nat.lt_succ_of_le hj)).1
    have t2 : WittVector.truncate (m + 1) (z (.inr i)) = WittVector.truncate (m + 1)
        (aeval (inrInl_8 p (ResGeo.PFC p) (m + 1)) (hom (s := s) (zilberHeights (m + 1) k τ) (supportSup (zilberHeights (m + 1) k τ) (ρ i)) (ρ i))) :=
      WVD.wittIffCoeff.2 fun j hj => by rw [← hz]; exact (phi i j (Nat.lt_succ_of_le hj)).2
    refine t1.trans ?_
    simp only [Pt.map] at t ⊢
    rw [map_mul, map_mul, map_mul, t, t, t2, ← hz]
    rfl
  obtain ⟨Z, hZImpl⟩ : ∃ Z : Submodule (ResGeo.PFC p) (psIdl (ResGeo.PFC p) fun _ : ArithCarrier ι φ s => m + 1), ∀ X, X ∈ Z ↔
      X * Φ A ∈ smDep p _ _ (inlInr_3 (m + 1) k τ) (arithmeticAux_29 (m + 1) k) ∧ supportMonom_2 p _ (m + 1) k hn τ (arithmeticAux_29 (m + 1) k) (X * Φ A) ∈
        sm15 p _ (m + 1) (trEqMul k) (subfieldAux_16 (s := s) p (m + 1) k τ ρ u) * smDep p _ _ 1 (2 * (arithmeticAux_29 (m + 1) k : ℝ)) :=
    ⟨(smDep p _ _ (inlInr_3 (m + 1) k τ) (arithmeticAux_29 (m + 1) k) ⊓ (sm15 p _ (m + 1) (trEqMul k) (subfieldAux_16 (s := s) p (m + 1) k τ ρ u) *
      smDep p _ _ 1 (2 * (arithmeticAux_29 (m + 1) k : ℝ))).comap ({
        toFun := supportMonom_2 p _ (m + 1) k hn τ (arithmeticAux_29 (m + 1) k)
        map_add' := fun F G => (law _ 0 F G).2.2.1
        map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[ResGeo.PFC p] _)).comap
      (LinearMap.mulRight _ (Φ A)), fun _ => Iff.rfl⟩
  rw [AlgHom.toLinearMap_apply, map_mul, ← hZImpl, e]
  refine ContainsSpecialLinearNumField.tensorProductMemAdjoin _ fun a ha => ?_
  have lo := depIffSupp3.1 (aevalEqMemMul hMatrixBound_2).1 a ha
  have hi := depIffSupp.1 (aevalEqMemMul hMatrixBound_2).2 a ha
  obtain ⟨N, β, a', e1, e2, e3A, e4, e5, e6⟩ := fac a
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have mvPA : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have n1 : (N : ℝ) / (p : ℝ) ^ m ≤ (k * ((m + 1 + 1) * k ^ 2) : ℕ) * ((2 : ℕ) * (k : ℝ)) :=
    ((div_le_iff₀ hp).2 e4).trans (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _))
  have n0 : 0 ≤ (N : ℝ) / (p : ℝ) ^ m := by positivity
  have n2A := mul_le_mul_of_nonneg_left hi m0
  have scAux_2 := (Nat.cast_le (α := ℝ)).2 logBd
  have q1A : (0 : ℝ) ≤ (m + 1 + 1) * k ^ 2 * k := by positivity
  have q2A : (0 : ℝ) ≤ m * k := by positivity
  push_cast at n1 n2A scAux_2 dA hHasFDerivAtContinuousLinear hi
  obtain ⟨N', hN'⟩ : ∃ N', p ^ m * arithmeticAux_29 (m + 1) k = N + N' := Nat.exists_eq_add_of_le (by
    have : (N : ℝ) ≤ arithmeticAux_29 (m + 1) k * (p : ℝ) ^ m := (div_le_iff₀ hp).1 (by linarith)
    rw [mul_comm]
    exact_mod_cast this)
  have toNNRealSubm : (N' : ℝ) / (p : ℝ) ^ m = arithmeticAux_29 (m + 1) k - N / (p : ℝ) ^ m := by
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hp.ne', add_comm, mul_comm]
    exact_mod_cast hN'.symm
  have w1A := succPosMemAdd e2
  have w2A : β * Φ A ∈ smDep p _ _ (inlInr_3 (m + 1) k τ) (N' / (p : ℝ) ^ m) := depBound_3 (by linarith) (mulDep e5 dA)
  rw [hZImpl, e1, mul_assoc]
  refine ⟨depBound_3 (by linarith) (mulDep (addIffInlInr.1 w1A) w2A), ?_⟩
  rw [supportMonom_2, Nat.add_sub_cancel, hN', (law N N' _ _).1 w1A (addIffInlInr.2 w2A), (law N 0 0 _).2.2.2.2.2.2.2.2 e2]
  refine Submodule.mul_mem_mul ⟨monomial a' 1, ⟨depIffSupp3.2 fun x hx => ?_, depIffSupp.2 fun x hx => ?_⟩, rfl⟩
    (depBound_3 ?_ ((law N' 0 _ 0).2.2.2.2.2.1 _ (mulDep e6 hHasFDerivAtContinuousLinear)))
  · rwa [Finset.mem_singleton.1 (support_monomial_subset hx), e3A]
  · rw [Finset.mem_singleton.1 (support_monomial_subset hx), e3A]
    refine ((suppLeSumLe (fun l => ?_) a).trans hi).trans (by exact_mod_cast facBd)
    unfold valLtOne2
    split_ifs <;> simp
  · rw [Nat.add_sub_cancel]
    linarith
theorem phiAux_3 : ArithCond_230 := fun hH hΦ hB _ hP hR => powPosCastPos_4 hH hΦ hB hP hR
end Arithmetic.E.ConstStmt
end
end
/- P.M30708 -/
section
open scoped NNReal
namespace Arithmetic.E.ConstStmt
open Arithmetic.ConstTuple
theorem constantSizeCUnfold : SubgroupElimCond := by
  intro ι κ φ _ _ _ n s k x _ l
  have hR : 2 ≤ constantSizeC k := by
    unfold constantSizeC
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ 2 ^ (k + 4) := Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow
  have hM : ∀ m : ι, maxSubgroup x m ≤ 1 := fun m => by
    unfold maxSubgroup
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast max_le hR (x.1 m).isLt.le
  show Arithmetic.ConstTuple.subgroupAux_14 x l ≤ 1
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u
  · exact hM m
  · exact le_rfl
  · exact le_rfl
  · exact hM m
  · exact le_rfl
end Arithmetic.E.ConstStmt
end
/- P.M79714 -/
section
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.InlH.WinWt.HCompMeanTheory
open APF APF.Ultralimits RMA Arithmetic.E Arithmetic.E.InlH
theorem lamMean : SubmodCondCond_26 := by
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
theorem hCompHE : HeightTransferCond_41 := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hComp, -, -, -⟩ := hV
  intro A d n S σ _ _ τ _ _ i Z a y e p m h ha
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have hEImpl := hComp _ Z E p hE i
  have h1 := hq P hP logHt8 (E ∘ i) hEImpl
  dsimp only at h1 ⊢
  rwa [(S.lam3 P hP).sub E i a hE.1 ha]
theorem dsimpResEq : HeightTransferCond_34 := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m ξ h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP logHt8 E hE => ?_⟩
  have h1 := hq P hP logHt8 E hE
  dsimp only at h1 ⊢
  rw [AGG.resE, (S.lam3 P hP).smul E ξ a hE.1, RMA.distE]
  exact mul_le_mul_of_nonneg_left h1 ξ.coe_nonneg
theorem dsimpDist : SubmodCondSubmodCond := by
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
end Arithmetic.E.InlH.WinWt.HCompMeanTheory
end
end
/- P.M39091 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.E.ConstStmt
open APF APF.PPM.WCP MvPolynomial
section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
theorem powEqFinsupp_2 {σ : Type} (c : σ → ℕ) (a : ProjH (fun _ : σ => n)) :
    idlEqP p (fun l => (c l : ℝ)) a * (p : ℝ) ^ n =
      (Finsupp.weight (fun v : inrE (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℝ) * p := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [idlEqP]
  | add a b ha hb =>
    simp only [idlEqP, map_add, Nat.cast_add] at ha hb ⊢
    linear_combination ha + hb
  | single v k =>
    simp only [idlEqP, Finsupp.weight_single, natBd, nsmul_eq_mul, smul_eq_mul]
    push_cast
    field_simp
    ring
theorem qMemSubmodDep_14 {σ : Type} (c : σ → ℕ) {x : ℤ} {Q : psIdl K (fun _ : σ => n)}
    (h : Q ∈ (WVD.mvP14 K fun v : inrE (fun _ : σ => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ)).F x) :
    Q ∈ smDep p _ K (fun l => (c l : ℝ)) (x * p / (p : ℝ) ^ n) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine depIffSupp.2 fun a ha => ?_
  have h1 := WVD.mvPIffSupp.1 h a ha
  rw [WVD.finsupp2] at h1
  have h2 : ((Finsupp.weight (fun v : inrE (fun _ : σ => n) => c v.1.1 * p ^ v.1.2) a : ℕ) : ℝ) ≤ x := by
    exact_mod_cast h1
  rw [le_div_iff₀ (pow_pos hp n), powEqFinsupp_2]
  exact mul_le_mul_of_nonneg_right h2 hp.le
theorem finsuppEq_44 {σ : Type} (f g : σ → ℤ) (c : ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => f v + c * g v) a = Finsupp.weight f a + c * Finsupp.weight g a := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]; ring
  | single v k => simp only [Finsupp.weight_single, nsmul_eq_mul, smul_eq_mul]; ring
theorem finsuppEqZero_4 {σ : Type} (a : σ →₀ ℕ) : Finsupp.weight (fun _ : σ => (0 : ℤ)) a = 0 := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, add_zero]
  | single v k => simp [Finsupp.weight_single]
theorem finsuppEq_61 {σ : Type} [DecidableEq σ] (w : σ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => if v = w then (1 : ℤ) else 0) a = a w := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb, Finsupp.add_apply, Nat.cast_add]
  | single v k =>
    rw [Finsupp.weight_single, Finsupp.single_apply]
    split_ifs <;> simp
variable {ι φ : Type} {s : ℕ}
def inrAux_21 : ArithCarrier ι φ s → ℕ
  | Sum.inr (Sum.inr _) => 1
  | _ => 0
theorem wittVectorCastRingHom (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ) (m : ℕ) (c : ℤ) :
    WVD.AnalyticAtH (p := p) (WVD.mvP14 K u) 0 m (c : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n))) := fun j _ => by
  have e : (c : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n))) =
      WittVector.map (Int.castRingHom _) (c : WittVector p ℤ) := (map_intCast _ c).symm
  rw [e, WittVector.map_coeff, zero_mul, eq_intCast, ← map_intCast (C : K →+* psIdl K (fun _ : ArithCarrier ι φ s => n))]
  exact WVD.mvPMem u _
theorem aevalEqGtInl (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ) (γ : ℤ) (l : ι)
    (h : ∀ j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    WVD.AnalyticAtH (WVD.mvP14 K u) γ m (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l)) := fun j _ => by
  simp only [aevalId, WittVector.coeff_mk]
  split_ifs with hj
  · exact WVD.monotoneMvP u (h j hj) (WVD.mvPMem2 u _)
  · exact zero_mem _
theorem wittVector_89 (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ) (γ : ℤ)
    (h : ∀ j (hj : 0 < j ∧ j < n), u ⟨(evalIff5, j), hj.2⟩ ≤ γ * (p : ℤ) ^ j) (m : ℕ) :
    WVD.AnalyticAtH (WVD.mvP14 K u) γ m (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n) := fun j _ => by
  simp only [wittVector_26, WittVector.coeff_mk]
  split_ifs with hj
  · exact WVD.monotoneMvP u (h j hj) (WVD.mvPMem2 u _)
  · exact zero_mem _
theorem wittVectorUnfold (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (kkA m : ℕ)
    (hν : WVD.AnalyticAtH (WVD.mvP14 K u) γ m (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n)) :
    WVD.AnalyticAtH (WVD.mvP14 K u) (((n : ℤ) - 1) * γ) m (wittVector_5 (ι := ι) (φ := φ) (s := s) p K n kkA) := by
  unfold wittVector_5
  refine WVD.AnalyticAtH.mprA fun i hi => ?_
  have hi' : (i : ℤ) ≤ (n : ℤ) - 1 := by have := Finset.mem_range.1 hi; omega
  exact (((wittVectorCastRingHom u m _).mul (hν.pow i)).ofeqA (zero_add _)).mono (WVD.monotoneMvP u)
    (mul_le_mul_of_nonneg_right hi' hγ)
theorem aevalEqInl_8 (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ) (integerAux_31 : ℤ) {γ : ℤ} (hγ : 0 ≤ γ) (l : ι)
    (kkA j : ℕ) (hx : WVD.AnalyticAtH (WVD.mvP14 K u) integerAux_31 j (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l)))
    (hν : WVD.AnalyticAtH (WVD.mvP14 K u) γ j (wittVector_26 (ι := ι) (φ := φ) (s := s) p K n)) :
    (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l) * wittVector_5 p K n kkA).coeff j ∈
      (WVD.mvP14 K u).F ((integerAux_31 + ((n : ℤ) - 1) * γ) * (p : ℤ) ^ j) :=
  (hx.mul (wittVectorUnfold u hγ kkA j hν)) j le_rfl
theorem aevalElimInr_2 (k : ℕ) (τ : ι → ℝ) :
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ = aeval fun v : inrE (fun _ : ι => n) =>
      (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl v.1.1) * wittVector_5 p K n (zilberHeights n k τ v.1.1)).coeff v.1.2 := rfl
theorem elimInrAevalEq (k : ℕ) (τ : ι → ℝ) (l : ι) (j : ℕ) (hj : j < n) :
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ (X (⟨(l, j), hj⟩ : inrE (fun _ : ι => n))) =
      (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l) * wittVector_5 p K n (zilberHeights n k τ l)).coeff j :=
  aeval_X _ _
theorem monomialFinsupp (k : ℕ) (τ : ι → ℝ) (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ)
    (G : inrE (fun _ : ι => n) → ℤ)
    (hG : ∀ v : inrE (fun _ : ι => n), (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl v.1.1) *
      wittVector_5 p K n (zilberHeights n k τ v.1.1)).coeff v.1.2 ∈ (WVD.mvP14 K u).F (G v))
    (a : ProjH (fun _ : ι => n)) (c : K) :
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ (monomial a c) ∈ (WVD.mvP14 K u).F (Finsupp.weight G a) := by
  rw [aevalElimInr_2]
  have hC : ∀ c : K, algebraMap K (psIdl K (fun _ : ArithCarrier ι φ s => n)) c ∈ (WVD.mvP14 K u).F 0 := fun c => by
    rw [MvPolynomial.algebraMap_eq]
    exact WVD.mvPMem u c
  exact WVD.MulSubgroups.mvPLeSupp (WVD.mvP14 K u) (WVD.monotoneMvP u) hC G _ _ _ (fun v _ => hG v)
    fun b hb => le_of_eq (by rw [Finset.mem_singleton.1 (support_monomial_subset hb)])
theorem asSumMapSum_2 (k : ℕ) (τ : ι → ℝ) (u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ)
    (hx : ∀ l j (hj : j < n), u ⟨(Sum.inl l, j), hj⟩ ≤ 0)
    (hν : ∀ j (hj : 0 < j ∧ j < n), u ⟨(evalIff5, j), hj.2⟩ ≤ 0) (P : psIdl K (fun _ : ι => n)) :
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ P ∈ (WVD.mvP14 K u).F 0 := by
  rw [P.as_sum, map_sum]
  refine sum_mem fun a _ => ?_
  have hG : ∀ v : inrE (fun _ : ι => n), (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl v.1.1) *
      wittVector_5 p K n (zilberHeights n k τ v.1.1)).coeff v.1.2 ∈ (WVD.mvP14 K u).F ((fun _ => 0) v) := fun v =>
    WVD.monotoneMvP u (le_of_eq (by simp))
      (aevalEqInl_8 u 0 le_rfl v.1.1 _ v.1.2
        (aevalEqGtInl u 0 v.1.1 (fun j hj => (hx _ j hj).trans (by simp)) _)
        (wittVector_89 u 0 (fun j hj => (hν j hj).trans (by simp)) _))
  have h := monomialFinsupp k τ u _ hG a (P.coeff a)
  rwa [finsuppEqZero_4] at h
theorem monomialSubmodDep (k : ℕ) (τ : ι → ℝ) (padicIntDistinct : ArithCarrier ι φ s → ℕ) (c : ι → ℕ) (g : ℕ)
    (hc : ∀ l, padicIntDistinct (Sum.inl l) ≤ c l) (hg : padicIntDistinct evalIff5 ≤ g) (a : ProjH (fun _ : ι => n)) (c₀ : K) :
    aevalEqInl_3 (s := s) (φ := φ) p K n k τ (monomial a c₀) ∈ smDep p _ K (fun l => (padicIntDistinct l : ℝ))
      (idlEqP p (fun l => (c l : ℝ)) a + ((n : ℝ) - 1) * idlEqP p (fun _ => (g : ℝ)) a) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  set u : inrE (fun _ : ArithCarrier ι φ s => n) → ℤ := fun v => ((padicIntDistinct v.1.1 * p ^ v.1.2 : ℕ) : ℤ) with hu
  have hG : ∀ v : inrE (fun _ : ι => n), (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl v.1.1) *
      wittVector_5 p K n (zilberHeights n k τ v.1.1)).coeff v.1.2 ∈ (WVD.mvP14 K u).F
        ((fun v : inrE (fun _ : ι => n) => ((c v.1.1 * p ^ v.1.2 : ℕ) : ℤ) +
          ((n : ℤ) - 1) * ((g * p ^ v.1.2 : ℕ) : ℤ)) v) := fun v =>
    WVD.monotoneMvP u (le_of_eq (by push_cast; ring))
      (aevalEqInl_8 u (c v.1.1) (Nat.cast_nonneg g) v.1.1 _ v.1.2
        (aevalEqGtInl u _ v.1.1 (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc v.1.1) (by positivity)) _)
        (wittVector_89 u _ (fun j hj => by
          simp only [hu]; push_cast
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hg) (by positivity)) _))
  have h := qMemSubmodDep_14 padicIntDistinct (monomialFinsupp k τ u _ hG a c₀)
  rw [finsuppEq_44, WVD.finsupp2, WVD.finsupp2] at h
  refine depIffSupp.2 fun b hb => (depIffSupp.1 h b hb).trans (le_of_eq ?_)
  have subalgebraAux_29 := powEqFinsupp_2 (p := p) c a
  have Eval6 := powEqFinsupp_2 (p := p) (fun _ : ι => g) a
  rw [div_eq_iff (pow_pos hp n).ne']
  push_cast
  linear_combination -subalgebraAux_29 - ((n : ℝ) - 1) * Eval6
theorem wittVector_79 (hn : 0 < n) (kkA : ℕ) : (wittVector_5 (ι := ι) (φ := φ) (s := s) p K n kkA).coeff 0 = 1 := by
  let c₀ : WittVector p (psIdl K (fun _ : ArithCarrier ι φ s => n)) →+* psIdl K (fun _ : ArithCarrier ι φ s => n) :=
    { toFun := fun x => x.coeff 0
      map_one' := by simp
      map_mul' := fun x y => WittVector.mul_coeff_zero x y
      map_zero' := by simp
      map_add' := fun x y => WittVector.add_coeff_zero x y }
  have hν : c₀ (wittVector_26 p K n) = 0 := by simp [c₀, wittVector_26]
  have e : (wittVector_5 (ι := ι) (φ := φ) (s := s) p K n kkA).coeff 0 = c₀ (wittVector_5 p K n kkA) := rfl
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [e, wittVector_5, map_sum, Finset.sum_range_succ']
  simp [hν]
theorem aevalEqEqElimInr_6 {σ : Type} (hn : 0 < n) (l : σ) :
    (aevalId p (fun _ : σ => n) K l).coeff 0 = X (⟨(l, 0), hn⟩ : inrE (fun _ : σ => n)) := by
  simp only [aevalId, WittVector.coeff_mk]
  exact dif_pos hn
theorem grpOverRename_2 (hn : 0 < n) (k : ℕ) (τ : ι → ℝ) :
    (aevalEqInl_3 (s := s) (φ := φ) p K n k τ).comp (grpOver p (fun _ : ι => n) K) =
      (grpOver p (fun _ : ArithCarrier ι φ s => n) K).comp (rename Sum.inl) := by
  refine MvPolynomial.algHom_ext fun l => ?_
  have e : aevalEqInl_3 (s := s) (φ := φ) p K n k τ ((aevalId p (fun _ : ι => n) K l).coeff 0) =
      (aevalId p (fun _ : ArithCarrier ι φ s => n) K (Sum.inl l)).coeff 0 :=
    ((congrArg _ (aevalEqEqElimInr_6 hn l)).trans (elimInrAevalEq k τ l 0 hn)).trans
      (by rw [WittVector.mul_coeff_zero, wittVector_79 hn, mul_one])
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, grpOver, grpOver, aeval_X, aeval_X, map_pow, e]
end
open Classical in
theorem castPosOut : PrimeRestrictSupportCond := by
  intro ι φ _ _ n s k hn τ p _ K _ P
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine ⟨?_, ?_, fun d e hd he => ⟨?_, ?_⟩, fun U => ?_⟩
  ·
    have h := asSumMapSum_2 (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => if v = tendstoAtTop n hn then (1 : ℤ) else 0)
      (fun l j hj => (if_neg fun e => Sum.inl_ne_inr (congrArg (fun v => v.1.1) e)).le)
      (fun j hj => (if_neg fun e => hj.1.ne' (congrArg (fun v => v.1.2) e)).le) P
    rw [mem_restrictSupport_iff]
    intro b hb
    have h1 := WVD.mvPIffSupp.1 h b hb
    rw [finsuppEq_61] at h1
    show b (tendstoAtTop n hn) = 0
    omega
  ·
    have h := asSumMapSum_2 (s := s) (φ := φ) (p := p) (K := K) k τ
      (fun v => ((inrAux_21 (ι := ι) (φ := φ) (s := s) v.1.1 * p ^ v.1.2 : ℕ) : ℤ)) (fun l j hj => by simp [inrAux_21])
      (fun j hj => by simp [inrAux_21, evalIff5]) P
    have h' := qMemSubmodDep_14 inrAux_21 h
    have hω : ∀ l, algebraicIndependent_2 (ι := ι) (φ := φ) (s := s) l ≤ (inrAux_21 l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [algebraicIndependent_2, inrAux_21]
    refine depIffSupp.2 fun b hb => (suppLeSumLe hω b).trans ((depIffSupp.1 h' b hb).trans (le_of_eq (by simp)))
  ·
    have hω : ∀ l, inlInr_3 (ι := ι) (φ := φ) (s := s) n k τ l ≤ (inlInr_14 n k τ l : ℝ) := by
      intro l; rcases l with l | _ | _ <;> simp [inlInr_3, inlInr_14]
    have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : aevalEqInl_3 (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ smDep p _ K (fun l => (inlInr_14 n k τ l : ℝ))
        (idlEqP p (fun l => (zilberHeights n k τ l : ℝ)) a + ((n : ℝ) - 1) * idlEqP p 1 a) := by
      have := monomialSubmodDep (s := s) (φ := φ) (p := p) (K := K) k τ (inlInr_14 n k τ) (zilberHeights n k τ) 1
        (fun l => le_rfl) (by simp [inlInr_14, evalIff5]) a (P.coeff a)
      rw [Nat.cast_one] at this
      exact this
    refine depIffSupp.2 fun b hb => (suppLeSumLe hω b).trans ((depIffSupp.1 h b hb).trans ?_)
    exact add_le_add (depIffSupp.1 he a ha) (mul_le_mul_of_nonneg_left (depIffSupp.1 hd a ha) hn1)
  ·
    rw [P.as_sum, map_sum]
    refine sum_mem fun a ha => ?_
    have h : aevalEqInl_3 (s := s) (φ := φ) p K n k τ (monomial a (P.coeff a)) ∈ smDep p _ K 1
        (idlEqP p 1 a + ((n : ℝ) - 1) * idlEqP p 1 a) := by
      have := monomialSubmodDep (s := s) (φ := φ) (p := p) (K := K) k τ (fun _ => 1) (fun _ => 1) 1
        (fun l => le_rfl) le_rfl a (P.coeff a)
      simp only [Nat.cast_one] at this
      exact this
    refine depIffSupp.2 fun b hb => (depIffSupp.1 h b hb).trans ?_
    calc idlEqP p 1 a + ((n : ℝ) - 1) * idlEqP p 1 a = n * idlEqP p 1 a := by ring
      _ ≤ n * d := mul_le_mul_of_nonneg_left (depIffSupp.1 hd a ha) (Nat.cast_nonneg n)
  ·
    rw [map_rename]
    exact AlgHom.congr_fun (grpOverRename_2 hn k τ) _
end Arithmetic.E.ConstStmt
end
end
