import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleSmoothMainPart2
namespace Conjectures.Goldbach.Maynard11over21.TripleSmooth
open Finset MeasureTheory Filter
open Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.PairPrimeMoment Erdos287.DICutoff
open scoped BigOperators FourierTransform Classical
noncomputable section
private lemma stage4_pos_bd_le {a : ℤ} (ha : a ≠ 0)
    {ε c₁ c₂ x Q K L M T C_DI x_DI C_div : ℝ} {D_cut C_sm d J : ℕ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hx16 : 16 ≤ x) (hxDI : x_DI ≤ x)
    (hQ : 1 ≤ Q) (hc1_le : c₁ * x ≤ K * L * M) (hc2_le : K * L * M ≤ c₂ * x)
    (hK : x ^ ε ≤ K) (hL : x ^ ε ≤ L) (hM : x ^ ε ≤ M)
    (hQKL : Q * x ^ ε < K * L) (hK3Q : K ^ 3 * Q < L * x ^ (1 - ε)) (hKQ2 : K * Q ^ 2 < L * x ^ (1 - ε))
    (hQ_med : M * x ^ (-(ε / 8)) < Q)
    (hd1 : 1 ≤ d) (hd_x : (d : ℝ) ≤ x ^ (ε / 1000))
    (hJ1 : 1 ≤ J) (hJ_ub : (J : ℝ) ≤ 4 * (d : ℝ) * (Q / L) * (Real.log x + 1) ^ C_sm * x ^ (ε / 20))
    (hLx_ge20 : 20 ≤ Real.log x + 1)
    (hLx_pow : (Real.log x + 1) ^ (4 * D_cut + 3 * C_sm + 10) ≤ x ^ (ε / 100))
    (hT_eq : T = (Real.log x + 1) ^ D_cut)
    (hCDI : 1 ≤ C_DI) (hCdiv : 1 ≤ C_div)
    (hCbig : 1000000 * C_DI * C_div * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 ≤ x ^ (ε / 100))
    (hxe100 : 1000000 ≤ x ^ (ε / 100))
    (hY100 : (100 * Real.exp 6) ^ 2 ≤ x ^ (1 / 2 : ℝ))
    (hdiv_bd : ∀ {n : ℕ}, 0 < n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ (ε / 1000))
    (hDI : ∀ {x' U V D C Q' : ℝ},
      x_DI ≤ x' → 1 < U → 1 ≤ V → 1 ≤ Q' → Q' ≤ U * V →
      1 ≤ D → D ≤ x' ^ (3 : ℕ) → 1 ≤ C → C ≤ x' ^ (3 : ℕ) →
      U ≤ x' ^ (3 : ℕ) → V ≤ x' ^ (3 : ℕ) → Q' ≤ x' ^ (3 : ℕ) → 4 * (U * V) ≤ x' ^ (3 : ℕ) →
      ∀ (negativeW : Bool) (B : ℕ → ℕ → ℤ → ℂ),
        (∀ j ∈ Finset.range (secondHRoundIndex (completionHeight (diCompletionLoss (ε / 200)) x' V C D) + 1),
          100 * Real.exp 6 ≤ sourceWindowY U V C (secondHWindowScale j) Q') →
        (∀ j ∈ Finset.range (secondHRoundIndex (completionHeight (diCompletionLoss (ε / 200)) x' V C D) + 1),
          sourceWindowY U V C (secondHWindowScale j) Q' ≤ x' ^ (3 : ℕ)) →
        ‖∑ u ∈ TwinSwitch.ETwo.diWindow U, ∑ v ∈ TwinSwitch.ETwo.diWindow V, ∑ k ∈ TwinSwitch.ETwo.diWindow Q',
            B u v (TwinSwitch.ETwo.diSign negativeW k) *
              ∑ c ∈ Finset.Icc 1 ⌈5 * C⌉₊, ∑ m ∈ Finset.Icc 1 ⌈5 * D⌉₊,
                if Nat.Coprime (m * u) (c * v) then
                  (TwinSwitch.ETwo.spectralWeight C c : ℂ) * (TwinSwitch.ETwo.spectralWeight D m : ℂ) *
                    TwinSwitch.ETwo.phaseInv (m * u) (c * v) (TwinSwitch.ETwo.diSign negativeW k)
                else 0‖ ^ 2 ≤
          C_DI * x' ^ (ε / 200) * correctedKSq U V Q' C D *
            (∑ u ∈ TwinSwitch.ETwo.diWindow U, ∑ v ∈ TwinSwitch.ETwo.diWindow V, ∑ k ∈ TwinSwitch.ETwo.diWindow Q',
              ‖B u v (TwinSwitch.ETwo.diSign negativeW k)‖ ^ 2))
    (η' β' φ : ℕ → ℂ)
    (hη' : ∀ k ∈ dyadicIoc K, ‖η' k‖ ≤ T) (hβ' : ∀ m ∈ dyadicIoc M, ‖β' m‖ ≤ T)
    (hφ : ∀ j ∈ Finset.Icc 1 J, ‖φ j‖ ≤ 1) :
    (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
      ‖∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
        if Nat.Coprime (d * k * m) q then
          η' k * β' m * φ j * TwinSwitch.ETwo.phaseInv (d * k * m) q (a * (j : ℤ))
        else 0‖) ≤
    2 * T * (d : ℝ) * K * M * Q * x ^ (-(7 * ε / 40)) := by
  set L_x : ℝ := Real.log x + 1
  have hxpos : 0 < x := by linarith only [hx16]
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hKpos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hK
  have hLpos : 0 < L := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hL
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hM
  have hQpos : 0 < Q := by linarith only [hQ]
  have hK1 : 1 ≤ K := (Real.one_le_rpow hx1 hε.le).trans hK
  have hL1R : 1 ≤ L := (Real.one_le_rpow hx1 hε.le).trans hL
  have hM1 : 1 ≤ M := (Real.one_le_rpow hx1 hε.le).trans hM
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hT_nn : 0 ≤ T := by rw [hT_eq]; positivity
  have hT4 : T ^ 4 ≤ x ^ (ε / 100) := by
    rw [hT_eq, ← pow_mul, mul_comm D_cut 4]
    exact (pow_le_pow_right₀ (by linarith only [hLx_ge20]) (by omega : 4 * D_cut ≤ 4 * D_cut + 3 * C_sm + 10)).trans hLx_pow
  have hLsm3 : L_x ^ (3 * C_sm) ≤ x ^ (ε / 100) :=
    (pow_le_pow_right₀ (by linarith only [hLx_ge20]) (by omega : 3 * C_sm ≤ 4 * D_cut + 3 * C_sm + 10)).trans hLx_pow
  have hcs := h5TripleSmoothMain_stage4_cs_to_smooth_sq (a := a) (K := K) (d := d) (J := J) hQ hM1 hT_nn η' β' φ hβ'
  have hexp := h5TripleSmoothMain_stage4_expand_diag_offdiag (a := a) (Q := Q) (K := K) (M := M) (d := d) (J := J) η' φ
  have hdiag := h5TripleSmoothMain_stage4_diag_le (a := a) (d := d) hQ hK1 hM1 hJ1 hT_nn (by positivity : 0 < ε / 1000) hCdiv hdiv_bd η' φ hη' hφ
  have hoff := h5TripleSmoothMain_stage4_offdiag_le ha hε hε1 hc₁ hc₂ hx16 hxDI hQ hc1_le hc2_le hK hL hM hQKL hK3Q hKQ2 hQ_med
    hd1 hd_x hJ1 hJ_ub hT_nn hT4 hLsm3 hCDI hCdiv hCbig hY100 hdiv_bd hDI η' φ hη' hφ
  have hdiag_le : 36 * Q * M * T ^ 2 * (2 * K * (J : ℝ)) * (C_div * (2 * K * (J : ℝ)) ^ (ε / 1000)) ≤
      (1 / 2 : ℝ) * ((d : ℝ) ^ 2 * K ^ 2 * M * Q * x ^ (-(7 * ε / 20))) := by
    have hKJ_x3 : 2 * K * (J : ℝ) ≤ x ^ (3 : ℕ) := by
      have hQ_le_KL : Q ≤ K * L := by
        have h1 : 1 ≤ x ^ ε := Real.one_le_rpow hx1 hε.le; nlinarith only [hQKL, h1, hQpos]
      have hK_x : K ≤ c₂ * x := by
        have hLM1 : 1 ≤ L * M := one_le_mul_of_one_le_of_one_le hL1R hM1; nlinarith only [hc2_le, hLM1, hKpos]
      have hJ_le : (J : ℝ) ≤ 4 * x ^ (ε / 1000) * K * x ^ (ε / 100) * x ^ (ε / 20) := by
        have hQL_le : Q / L ≤ K := (div_le_iff₀ hLpos).mpr (by linarith only [hQ_le_KL])
        have hLsm1 : L_x ^ C_sm ≤ x ^ (ε / 100) :=
          (pow_le_pow_right₀ (by linarith only [hLx_ge20]) (by omega : C_sm ≤ 4 * D_cut + 3 * C_sm + 10)).trans hLx_pow
        calc (J : ℝ) ≤ 4 * (d : ℝ) * (Q / L) * L_x ^ C_sm * x ^ (ε / 20) := hJ_ub
          _ ≤ 4 * x ^ (ε / 1000) * K * x ^ (ε / 100) * x ^ (ε / 20) :=
              mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hd_x (by norm_num))
                hQL_le (by positivity) (by positivity)) hLsm1 (by positivity) (by positivity)) (Real.rpow_nonneg hxpos.le _)
      have h8c2 : 8 * c₂ ^ 2 ≤ x ^ (ε / 100) := by
        have h1 : 8 * c₂ ^ 2 ≤ 1000000 * (1 + c₂) ^ 2 := by nlinarith only [hc₂]
        have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
        have hrest : 1 ≤ C_DI * C_div * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 :=
          h5TripleSmoothMain_one_le_prod4 hCDI hCdiv (one_le_pow₀ (by have := inv_pos.mpr hc₁; linarith only [this]))
            (one_le_pow₀ (by linarith only [ha1]))
        have hm := le_mul_of_one_le_left (show 0 ≤ 1000000 * (1 + c₂) ^ 2 by positivity) hrest
        have h2 : 1000000 * (1 + c₂) ^ 2 ≤ 1000000 * C_DI * C_div * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 := by
          linarith only [hm]
        exact h1.trans (h2.trans hCbig)
      calc 2 * K * (J : ℝ) ≤ 2 * K * (4 * x ^ (ε / 1000) * K * x ^ (ε / 100) * x ^ (ε / 20)) :=
            mul_le_mul_of_nonneg_left hJ_le (by positivity)
        _ = 8 * K ^ 2 * (x ^ (ε / 1000) * x ^ (ε / 100) * x ^ (ε / 20)) := by ring
        _ ≤ (8 * c₂ ^ 2) * x ^ (2 : ℕ) * (x ^ (ε / 1000) * x ^ (ε / 100) * x ^ (ε / 20)) := by
            have hK2 : K ^ 2 ≤ c₂ ^ 2 * x ^ (2 : ℕ) := (pow_le_pow_left₀ hKpos.le hK_x 2).trans_eq (by ring)
            exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hK2 (by norm_num)).trans_eq (by ring)) (by positivity)
        _ ≤ x ^ (ε / 100) * x ^ (2 : ℕ) * (x ^ (ε / 1000) * x ^ (ε / 100) * x ^ (ε / 20)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h8c2 (sq_nonneg x)) (by positivity)
        _ = x ^ (2 + 71 * ε / 1000) := by
            rw [← Real.rpow_natCast x 2, mul_assoc, mul_assoc, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos,
              ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 1; norm_num; ring
        _ ≤ x ^ (3 : ℕ) := by rw [← Real.rpow_natCast x 3]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε1])
    have hKJ_pow : (2 * K * (J : ℝ)) ^ (ε / 1000) ≤ x ^ (ε / 200) := by
      calc _ ≤ (x ^ (3 : ℕ)) ^ (ε / 1000) := Real.rpow_le_rpow (by positivity) hKJ_x3 (by positivity)
        _ = x ^ (3 * ε / 1000) := by rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hxpos.le]; congr 1; norm_num; ring
        _ ≤ x ^ (ε / 200) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])
    have hT2 : T ^ 2 ≤ x ^ (ε / 100) := by
      rw [hT_eq, ← pow_mul, mul_comm D_cut 2]
      exact (pow_le_pow_right₀ (by linarith only [hLx_ge20]) (by omega : 2 * D_cut ≤ 4 * D_cut + 3 * C_sm + 10)).trans hLx_pow
    have hLsm1 : L_x ^ C_sm ≤ x ^ (ε / 100) :=
      (pow_le_pow_right₀ (by linarith only [hLx_ge20]) (by omega : C_sm ≤ 4 * D_cut + 3 * C_sm + 10)).trans hLx_pow
    have h576 : 576 * C_div ≤ x ^ (ε / 100) := by
      have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
      have hrest : 1 ≤ C_DI * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 :=
        h5TripleSmoothMain_one_le_prod4 hCDI (one_le_pow₀ (by linarith only [hc₂]))
          (one_le_pow₀ (by have := inv_pos.mpr hc₁; linarith only [this])) (one_le_pow₀ (by linarith only [ha1]))
      have hm := le_mul_of_one_le_right (show 0 ≤ 576 * C_div by positivity) hrest
      have h2 : 576 * C_div * (C_DI * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2) ≤
          1000000 * C_DI * C_div * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 := by
        have hnn : 0 ≤ C_DI * C_div * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 := by positivity
        linarith only [hnn]
      exact hm.trans (h2.trans hCbig)
    have hQ_KL : Q / (K * L) ≤ x ^ (-ε) := by
      rw [Real.rpow_neg hxpos.le, ← one_div, div_le_iff₀ (mul_pos hKpos hLpos)]
      have h1 : Q ≤ K * L / x ^ ε := (le_div_iff₀ (Real.rpow_pos_of_pos hxpos ε)).mpr hQKL.le
      exact h1.trans_eq (by ring)
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hd_inv : (1 : ℝ) / (d : ℝ) ≤ 1 := (div_le_one hdpos).mpr hd1R
    calc 36 * Q * M * T ^ 2 * (2 * K * (J : ℝ)) * (C_div * (2 * K * (J : ℝ)) ^ (ε / 1000))
        ≤ 36 * Q * M * x ^ (ε / 100) * (2 * K * (4 * (d : ℝ) * (Q / L) * L_x ^ C_sm * x ^ (ε / 20))) * (C_div * x ^ (ε / 200)) :=
          mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hT2 (by positivity))
            (mul_le_mul_of_nonneg_left hJ_ub (by positivity)) (by positivity) (by positivity))
            (mul_le_mul_of_nonneg_left hKJ_pow (by linarith only [hCdiv])) (by positivity) (by positivity)
      _ = (288 * C_div) * (1 / (d : ℝ)) * (Q / (K * L)) * L_x ^ C_sm *
            (x ^ (ε / 100) * x ^ (ε / 20) * x ^ (ε / 200)) * ((d : ℝ) ^ 2 * K ^ 2 * M * Q) := by
          field_simp [hdpos.ne', hKpos.ne', hLpos.ne']; norm_num
      _ ≤ ((1 / 2 : ℝ) * x ^ (ε / 100)) * 1 * x ^ (-ε) * x ^ (ε / 100) *
            (x ^ (ε / 100) * x ^ (ε / 20) * x ^ (ε / 200)) * ((d : ℝ) ^ 2 * K ^ 2 * M * Q) := by
          have h288 : 288 * C_div ≤ (1 / 2 : ℝ) * x ^ (ε / 100) := by linarith only [h576]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul (mul_le_mul (mul_le_mul h288 hd_inv (by positivity) (by positivity)) hQ_KL (by positivity) (by positivity))
              hLsm1 (by positivity) (by positivity)) (by positivity)) (by positivity)
      _ = (1 / 2 : ℝ) * ((d : ℝ) ^ 2 * K ^ 2 * M * Q * x ^ (-(183 * ε / 200))) := by
          have hxpow : x ^ (ε / 100) * x ^ (-ε) * x ^ (ε / 100) * (x ^ (ε / 100) * x ^ (ε / 20) * x ^ (ε / 200)) =
              x ^ (-(183 * ε / 200)) := by
            rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos,
              ← Real.rpow_add hxpos]; congr 1; ring
          rw [mul_one, ← hxpow]; ring
      _ ≤ (1 / 2 : ℝ) * ((d : ℝ) ^ 2 * K ^ 2 * M * Q * x ^ (-(7 * ε / 20))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by positivity)) (by norm_num)
  have hoff_le : 80 * L_x ^ 2 * (d : ℝ) ^ 2 * K ^ 2 * M * Q * x ^ (-(3 * ε / 8)) ≤
      (1 / 2 : ℝ) * ((d : ℝ) ^ 2 * K ^ 2 * M * Q * x ^ (-(7 * ε / 20))) := by
    have h160 : (160 : ℝ) ≤ x ^ (ε / 100) := (by norm_num : (160 : ℝ) ≤ 1000000).trans hxe100
    have hLx2 : L_x ^ 2 ≤ x ^ (ε / 100) :=
      (pow_le_pow_right₀ (by linarith only [hLx_ge20]) (by omega : 2 ≤ 4 * D_cut + 3 * C_sm + 10)).trans hLx_pow
    calc 80 * L_x ^ 2 * (d : ℝ) ^ 2 * K ^ 2 * M * Q * x ^ (-(3 * ε / 8))
        = (1 / 2 : ℝ) * (160 * L_x ^ 2 * x ^ (-(3 * ε / 8))) * ((d : ℝ) ^ 2 * K ^ 2 * M * Q) := by ring
      _ ≤ (1 / 2 : ℝ) * (x ^ (ε / 100) * x ^ (ε / 100) * x ^ (-(3 * ε / 8))) * ((d : ℝ) ^ 2 * K ^ 2 * M * Q) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul h160 hLx2 (sq_nonneg _) (by positivity)) (Real.rpow_nonneg hxpos.le _)) (by norm_num)) (by positivity)
      _ = (1 / 2 : ℝ) * ((d : ℝ) ^ 2 * K ^ 2 * M * Q * x ^ (-(71 * ε / 200))) := by
          rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos, show ε / 100 + ε / 100 + -(3 * ε / 8) = -(71 * ε / 200) by ring]; ring
      _ ≤ (1 / 2 : ℝ) * ((d : ℝ) ^ 2 * K ^ 2 * M * Q * x ^ (-(7 * ε / 20))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by positivity)) (by norm_num)
  have hsm_le :
      (∑ q ∈ Finset.Icc 1 ⌈5 * Q⌉₊, ∑ m ∈ Finset.Icc 1 ⌈5 * M⌉₊,
        TwinSwitch.ETwo.spectralWeight Q q * TwinSwitch.ETwo.spectralWeight M m *
          ‖∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
            if Nat.Coprime (d * k * m) q then
              η' k * φ j * TwinSwitch.ETwo.phaseInv (d * k * m) q (a * (j : ℤ))
            else 0‖ ^ 2) ≤
      (d : ℝ) ^ 2 * K ^ 2 * M * Q * x ^ (-(7 * ε / 20)) := by
    have htot := hexp.trans (add_le_add (hdiag.trans hdiag_le) (hoff.trans hoff_le))
    linarith only [htot]
  refine hcs.trans ?_
  calc T * Real.sqrt (4 * Q * M) * Real.sqrt _
      ≤ T * Real.sqrt (4 * Q * M) * Real.sqrt ((d : ℝ) ^ 2 * K ^ 2 * M * Q * x ^ (-(7 * ε / 20))) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsm_le) (by positivity)
    _ = T * Real.sqrt (4 * Q * M * ((d : ℝ) ^ 2 * K ^ 2 * M * Q * x ^ (-(7 * ε / 20)))) := by
        rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    _ = T * Real.sqrt ((2 * (d : ℝ) * K * M * Q * x ^ (-(7 * ε / 40))) ^ 2) := by
        refine congrArg (fun z => T * Real.sqrt z) ?_
        rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
          ← Real.rpow_natCast (x ^ (-(7 * ε / 40))) 2, ← Real.rpow_mul hxpos.le,
          show -(7 * ε / 40) * (2 : ℕ) = -(7 * ε / 20) by norm_num; ring]; ring
    _ = 2 * T * (d : ℝ) * K * M * Q * x ^ (-(7 * ε / 40)) := by rw [Real.sqrt_sq (by positivity)]; ring

private lemma stage4_deep_termB_le {a : ℤ} {ε c₂ x Q K L M A' B' Δ' T C₁ : ℝ} {D_cut C_sm : ℕ}
    (hε : 0 < ε) (hc₂ : 0 < c₂) (hx16 : 16 ≤ x) (hQ : 1 ≤ Q) (hc2_le : K * L * M ≤ c₂ * x)
    (hK : x ^ ε ≤ K) (hL : x ^ ε ≤ L) (hM : x ^ ε ≤ M) (hC₁ : 0 < C₁)
    (hLx_ge20 : 20 ≤ Real.log x + 1)
    (hLx_pow : (Real.log x + 1) ^ (4 * D_cut + 3 * C_sm + 10) ≤ x ^ (ε / 100))
    (hT_eq : T = (Real.log x + 1) ^ D_cut)
    (hwidth_nn : 0 ≤ (B' - A' + 4 * Δ') / Δ')
    (hwidth : (B' - A' + 4 * Δ') / Δ' ≤ 2 * (Real.log x + 1) ^ C_sm)
    (hlog2Q_le : Real.log (2 * Q) + 1 ≤ 2 * (Real.log x + 1))
    (h128c : 128 * c₂ * C₁ ≤ (1 / 3 : ℝ) * x ^ (ε / 100)) :
    4 * K * M * T ^ 2 * ((B' - A' + 4 * Δ') / Δ') *
      (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) ≤ (1 / 3 : ℝ) * x ^ (1 - ε / 40) := by
  set L_x : ℝ := Real.log x + 1
  have hxpos : 0 < x := by linarith only [hx16]
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hKpos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hK
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hM
  have h2Q1 : 1 ≤ ⌊2 * Q⌋₊ := Nat.le_floor (by rw [Nat.cast_one]; linarith only [hQ])
  have hlog2Q_nn : 0 ≤ Real.log (2 * Q) := Real.log_nonneg (by linarith only [hQ])
  have hlog_le : Real.log ((⌊2 * Q⌋₊ : ℕ) : ℝ) ≤ Real.log (2 * Q) :=
    Real.log_le_log (by exact_mod_cast h2Q1) (Nat.floor_le (by positivity))
  have hsub : (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs) ⊆ Finset.Icc 1 ⌊2 * Q⌋₊ := fun q hq => by
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp (mem_filter.mp hq).1; exact mem_Icc.mpr ⟨by omega, hhi⟩
  have hsum_q : (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
      C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) ≤ 16 * C₁ * L_x ^ 3 := by
    have h1 : (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ)) ≤ 2 * C₁ * (Real.log (2 * Q) + 1) ^ 3 := by
      calc _ ≤ ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ) :=
            sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (2 * C₁ * (Real.log (2 * Q) + 1)) * ((q.divisors.card : ℝ) ^ 1 / (q : ℝ)) := by
            refine sum_le_sum fun q hq => ?_
            have hq1 : 1 ≤ q := (mem_Icc.mp hq).1
            have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
            have htot := ExceptionalModuli.div_totient_le_two_mul_one_add_log q hq1
            have hql : Real.log (q : ℝ) ≤ Real.log (2 * Q) :=
              (Real.log_le_log hqpos (by exact_mod_cast (mem_Icc.mp hq).2)).trans hlog_le
            have hinv : (1 : ℝ) / (Nat.totient q : ℝ) ≤ (2 * (Real.log (2 * Q) + 1)) / (q : ℝ) := by
              rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1)) hqpos]
              have h1 := (div_le_iff₀ (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq1))).mp htot
              nlinarith only [h1, hql, (Nat.cast_nonneg (Nat.totient q) : (0 : ℝ) ≤ _)]
            rw [pow_one]
            calc C₁ * (q.divisors.card : ℝ) / (Nat.totient q : ℝ) = C₁ * (q.divisors.card : ℝ) * (1 / (Nat.totient q : ℝ)) := by ring
              _ ≤ C₁ * (q.divisors.card : ℝ) * ((2 * (Real.log (2 * Q) + 1)) / (q : ℝ)) := mul_le_mul_of_nonneg_left hinv (by positivity)
              _ = (2 * C₁ * (Real.log (2 * Q) + 1)) * ((q.divisors.card : ℝ) / (q : ℝ)) := by ring
        _ = (2 * C₁ * (Real.log (2 * Q) + 1)) * ∑ q ∈ Finset.Icc 1 ⌊2 * Q⌋₊, (q.divisors.card : ℝ) ^ 1 / (q : ℝ) := (mul_sum _ _ _).symm
        _ ≤ (2 * C₁ * (Real.log (2 * Q) + 1)) * (Real.log (2 * Q) + 1) ^ 2 :=
            mul_le_mul_of_nonneg_left ((sum_divisors_pow_div_le 1 ⌊2 * Q⌋₊ h2Q1).trans
              (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity)
                ((harmonic_le_log_add_one h2Q1).trans (by linarith only [hlog_le])) 2)) (by positivity)
        _ = 2 * C₁ * (Real.log (2 * Q) + 1) ^ 3 := by ring
    have h2 : (Real.log (2 * Q) + 1) ^ 3 ≤ (2 * L_x) ^ 3 :=
      pow_le_pow_left₀ (by linarith only [hlog2Q_nn]) hlog2Q_le 3
    calc _ ≤ 2 * C₁ * (Real.log (2 * Q) + 1) ^ 3 := h1
      _ ≤ 2 * C₁ * (2 * L_x) ^ 3 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 16 * C₁ * L_x ^ 3 := by ring
  have hKM_le : K * M ≤ c₂ * x ^ (1 - ε) := by
    have h1 : K * M * x ^ ε ≤ c₂ * x :=
      ((mul_le_mul_of_nonneg_left hL (mul_pos hKpos hMpos).le).trans_eq (by ring)).trans hc2_le
    calc K * M ≤ c₂ * x / x ^ ε := (le_div_iff₀ (Real.rpow_pos_of_pos hxpos ε)).mpr h1
      _ = c₂ * x ^ (1 - ε) := by rw [mul_div_assoc, Real.rpow_sub hxpos, Real.rpow_one]
  have hLx_b : L_x ^ (2 * D_cut + C_sm + 3) ≤ x ^ (ε / 100) :=
    (pow_le_pow_right₀ (by linarith only [hLx_ge20]) (by omega : 2 * D_cut + C_sm + 3 ≤ 4 * D_cut + 3 * C_sm + 10)).trans hLx_pow
  calc 4 * K * M * T ^ 2 * ((B' - A' + 4 * Δ') / Δ') *
        ∑ q ∈ dyadicIoc Q with Nat.Coprime q a.natAbs, C₁ * (q.divisors.card : ℝ) / (q.totient : ℝ)
      = 4 * (K * M) * T ^ 2 * ((B' - A' + 4 * Δ') / Δ') *
        ∑ q ∈ dyadicIoc Q with Nat.Coprime q a.natAbs, C₁ * (q.divisors.card : ℝ) / (q.totient : ℝ) := by ring
    _ ≤ 4 * (c₂ * x ^ (1 - ε)) * T ^ 2 * (2 * L_x ^ C_sm) * (16 * C₁ * L_x ^ 3) :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hKM_le (show (0 : ℝ) ≤ 4 by norm_num)) (sq_nonneg T))
          hwidth hwidth_nn (by positivity)) hsum_q (sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = (128 * c₂ * C₁) * L_x ^ (2 * D_cut + C_sm + 3) * x ^ (1 - ε) := by
        rw [hT_eq]
        have hp : (L_x ^ D_cut) ^ 2 * L_x ^ C_sm * L_x ^ 3 = L_x ^ (2 * D_cut + C_sm + 3) := by
          rw [← pow_mul, mul_comm D_cut 2, ← pow_add, ← pow_add]
        rw [← hp]; ring
    _ ≤ ((1 / 3 : ℝ) * x ^ (ε / 100)) * x ^ (ε / 100) * x ^ (1 - ε) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h128c hLx_b (by positivity) (by positivity)) (Real.rpow_nonneg hxpos.le _)
    _ = (1 / 3 : ℝ) * x ^ (1 - 49 * ε / 50) := by
        rw [mul_assoc, mul_assoc, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos]; congr 2; ring
    _ ≤ (1 / 3 : ℝ) * x ^ (1 - ε / 40) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by norm_num)

private lemma stage4_deep_termC_le {ε c₂ x Q K L M A' B' Δ' T C_sep B_pos : ℝ} {D_cut C_sm d J : ℕ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hc₂ : 0 < c₂) (hx16 : 16 ≤ x) (hQ : 1 ≤ Q)
    (hc2_le : K * L * M ≤ c₂ * x) (hK : x ^ ε ≤ K) (hL : x ^ ε ≤ L) (hM : x ^ ε ≤ M)
    (hQKL : Q * x ^ ε < K * L) (hd1 : 1 ≤ d) (hd_x : (d : ℝ) ≤ x ^ (ε / 1000))
    (hJ1 : 1 ≤ J) (hJ_ub : (J : ℝ) ≤ 4 * (d : ℝ) * (Q / L) * (Real.log x + 1) ^ C_sm * x ^ (ε / 20))
    (hCsep : 0 < C_sep) (hLx_ge20 : 20 ≤ Real.log x + 1)
    (hLx_pow : (Real.log x + 1) ^ (4 * D_cut + 3 * C_sm + 10) ≤ x ^ (ε / 100))
    (hT_eq : T = (Real.log x + 1) ^ D_cut)
    (hB3_nn : 0 ≤ B' + 3 * Δ') (hB3_le : B' + 3 * Δ' ≤ 2 * L / (d : ℝ)) (hBA4_le : B' - A' + 4 * Δ' ≤ 2 * L / (d : ℝ))
    (hBpos_eq : B_pos = 2 * T * (d : ℝ) * K * M * Q * x ^ (-(7 * ε / 40)))
    (h16c2 : 16 * c₂ ≤ x ^ (ε / 100)) (h2592 : 2592 * C_sep * c₂ ≤ (1 / 3 : ℝ) * x ^ (ε / 100)) :
    2 * (((B' - A' + 4 * Δ') / Q) *
      (C_sep * (Real.log (4 * (J : ℝ)) + 3) * (1 + (B' + 3 * Δ') * ((J : ℝ) / Q)) ^ 2) * B_pos) ≤
    (1 / 3 : ℝ) * x ^ (1 - ε / 40) := by
  set L_x : ℝ := Real.log x + 1
  have hxpos : 0 < x := by linarith only [hx16]
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hQpos : 0 < Q := by linarith only [hQ]
  have hKpos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hK
  have hLpos : 0 < L := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hL
  have hL1R : 1 ≤ L := (Real.one_le_rpow hx1 hε.le).trans hL
  have hM1 : 1 ≤ M := (Real.one_le_rpow hx1 hε.le).trans hM
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hBpos_nn : 0 ≤ B_pos := by rw [hBpos_eq, hT_eq]; positivity
  have hlog4J : Real.log (4 * (J : ℝ)) + 3 ≤ 4 * L_x := by
    have h4J_le : 4 * (J : ℝ) ≤ x ^ (3 : ℕ) := by
      have hQ_KL : Q ≤ K * L := by have h1 : 1 ≤ x ^ ε := Real.one_le_rpow hx1 hε.le; nlinarith only [hQKL, h1, hQpos]
      have hQL_K : Q / L ≤ K := (div_le_iff₀ hLpos).mpr (by linarith only [hQ_KL])
      have hK_x : K ≤ c₂ * x := by
        have hLM1 : 1 ≤ L * M := one_le_mul_of_one_le_of_one_le hL1R hM1; nlinarith only [hc2_le, hLM1, hKpos]
      have hLsm1 : L_x ^ C_sm ≤ x ^ (ε / 100) :=
        (pow_le_pow_right₀ (by linarith only [hLx_ge20]) (by omega : C_sm ≤ 4 * D_cut + 3 * C_sm + 10)).trans hLx_pow
      calc 4 * (J : ℝ) ≤ 4 * (4 * (d : ℝ) * (Q / L) * L_x ^ C_sm * x ^ (ε / 20)) := mul_le_mul_of_nonneg_left hJ_ub (by norm_num)
        _ ≤ 16 * x ^ (ε / 1000) * (c₂ * x) * x ^ (ε / 100) * x ^ (ε / 20) := by
            have hm := mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hd_x (show (0 : ℝ) ≤ 16 by norm_num))
              (hQL_K.trans hK_x) (by positivity) (by positivity)) hLsm1 (by positivity) (by positivity))
              (le_refl (x ^ (ε / 20))) (by positivity) (by positivity)
            linarith only [hm, show 4 * (4 * (d : ℝ) * (Q / L) * L_x ^ C_sm * x ^ (ε / 20)) =
              16 * (d : ℝ) * (Q / L) * L_x ^ C_sm * x ^ (ε / 20) by ring]
        _ = (16 * c₂) * (x * x ^ (ε / 1000) * x ^ (ε / 100) * x ^ (ε / 20)) := by ring
        _ ≤ x ^ (ε / 100) * (x * x ^ (ε / 1000) * x ^ (ε / 100) * x ^ (ε / 20)) :=
            mul_le_mul_of_nonneg_right h16c2 (by positivity)
        _ = x ^ (1 + 71 * ε / 1000) := by
            have h1 : x * x ^ (ε / 1000) * x ^ (ε / 100) * x ^ (ε / 20) = x ^ (1 + 61 * ε / 1000) := by
              rw [show (1 + 61 * ε / 1000 : ℝ) = 1 + ε / 1000 + ε / 100 + ε / 20 by ring,
                Real.rpow_add hxpos, Real.rpow_add hxpos, Real.rpow_add hxpos, Real.rpow_one]
            rw [h1, ← Real.rpow_add hxpos]; congr 1; ring
        _ ≤ x ^ (3 : ℕ) := by rw [← Real.rpow_natCast x 3]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε1])
    have h1 := Real.log_le_log (by positivity : 0 < 4 * (J : ℝ)) h4J_le
    rw [Real.log_pow] at h1; norm_num only [Nat.cast_ofNat] at h1; dsimp only [L_x]; linarith only [h1, hLx_ge20]
  have hBJQ : (1 + (B' + 3 * Δ') * ((J : ℝ) / Q)) ^ 2 ≤ 81 * L_x ^ (2 * C_sm) * x ^ (ε / 10) := by
    have h1 : (B' + 3 * Δ') * ((J : ℝ) / Q) ≤ 8 * L_x ^ C_sm * x ^ (ε / 20) := by
      calc _ ≤ (2 * L / (d : ℝ)) * ((4 * (d : ℝ) * (Q / L) * L_x ^ C_sm * x ^ (ε / 20)) / Q) :=
            mul_le_mul hB3_le (div_le_div_of_nonneg_right hJ_ub hQpos.le) (by positivity) (by positivity)
        _ = 8 * L_x ^ C_sm * x ^ (ε / 20) := by field_simp [hdpos.ne', hLpos.ne', hQpos.ne']; norm_num
    have hge1 : 1 ≤ L_x ^ C_sm * x ^ (ε / 20) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hLx_ge20])) (Real.one_le_rpow hx1 (by positivity))
    have hsum : 1 + (B' + 3 * Δ') * ((J : ℝ) / Q) ≤ 9 * L_x ^ C_sm * x ^ (ε / 20) := by linarith only [h1, hge1]
    calc _ ≤ (9 * L_x ^ C_sm * x ^ (ε / 20)) ^ 2 :=
          pow_le_pow_left₀ (by have hnn : 0 ≤ (B' + 3 * Δ') * ((J : ℝ) / Q) := mul_nonneg hB3_nn (by positivity); linarith only [hnn]) hsum 2
      _ = 81 * L_x ^ (2 * C_sm) * x ^ (ε / 10) := by
          rw [mul_pow, mul_pow, ← pow_mul, mul_comm C_sm 2, ← Real.rpow_natCast (x ^ (ε / 20)) 2,
            ← Real.rpow_mul hxpos.le, show ε / 20 * (2 : ℕ) = ε / 10 by norm_num; ring]; ring
  have hLx_c : L_x ^ (D_cut + 2 * C_sm + 1) ≤ x ^ (ε / 100) :=
    (pow_le_pow_right₀ (by linarith only [hLx_ge20]) (by omega : D_cut + 2 * C_sm + 1 ≤ 4 * D_cut + 3 * C_sm + 10)).trans hLx_pow
  have hlog4J_nn : 0 ≤ Real.log (4 * (J : ℝ)) + 3 := by
    have h1 : (1 : ℝ) ≤ 4 * (J : ℝ) := by
      have hJ1R : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ1
      linarith only [hJ1R]
    linarith only [Real.log_nonneg h1]
  calc 2 * (((B' - A' + 4 * Δ') / Q) *
        (C_sep * (Real.log (4 * (J : ℝ)) + 3) * (1 + (B' + 3 * Δ') * ((J : ℝ) / Q)) ^ 2) * B_pos)
      ≤ 2 * (((2 * L / (d : ℝ)) / Q) * (C_sep * (4 * L_x) * (81 * L_x ^ (2 * C_sm) * x ^ (ε / 10))) * B_pos) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul
          (div_le_div_of_nonneg_right hBA4_le hQpos.le)
          (mul_le_mul (mul_le_mul_of_nonneg_left hlog4J hCsep.le) hBJQ (sq_nonneg _) (by positivity))
          (by positivity) (by positivity)) hBpos_nn) zero_le_two
    _ = (2592 * C_sep) * (K * L * M) * L_x ^ (D_cut + 2 * C_sm + 1) * (x ^ (ε / 10) * x ^ (-(7 * ε / 40))) := by
        rw [hBpos_eq, hT_eq]
        have hp : L_x * L_x ^ (2 * C_sm) * L_x ^ D_cut = L_x ^ (D_cut + 2 * C_sm + 1) := by
          conv_lhs => arg 1; arg 1; rw [← pow_one L_x]
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [← hp]; field_simp [hdpos.ne', hQpos.ne']; ring
    _ ≤ (2592 * C_sep) * (c₂ * x) * x ^ (ε / 100) * (x ^ (ε / 10) * x ^ (-(7 * ε / 40))) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hc2_le (by positivity)) hLx_c
          (by positivity) (by positivity)) (by positivity)
    _ = (2592 * C_sep * c₂) * (x * x ^ (ε / 100) * x ^ (ε / 10) * x ^ (-(7 * ε / 40))) := by ring
    _ ≤ ((1 / 3 : ℝ) * x ^ (ε / 100)) * (x * x ^ (ε / 100) * x ^ (ε / 10) * x ^ (-(7 * ε / 40))) :=
        mul_le_mul_of_nonneg_right h2592 (by positivity)
    _ = (1 / 3 : ℝ) * x ^ (1 - 11 * ε / 200) := by
        have h1 : x * x ^ (ε / 100) * x ^ (ε / 10) * x ^ (-(7 * ε / 40)) = x ^ (1 - 13 * ε / 200) := by
          rw [show (1 - 13 * ε / 200 : ℝ) = 1 + ε / 100 + ε / 10 + -(7 * ε / 40) by ring,
            Real.rpow_add hxpos, Real.rpow_add hxpos, Real.rpow_add hxpos, Real.rpow_one]
        rw [h1, mul_assoc, ← Real.rpow_add hxpos]; congr 2; ring
    _ ≤ (1 / 3 : ℝ) * x ^ (1 - ε / 40) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by norm_num)



private theorem smoothTrunc_deep_regime (a : ℤ) (ha : a ≠ 0) (ε c₁ c₂ : ℝ) (D_cut C_sm : ℕ)
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (hc₁ : 0 < c₁) (hc12 : c₁ ≤ c₂) :
    ∃ x₀ : ℝ, 16 ≤ x₀ ∧
      ∀ (x Q K L M : ℝ) (d : ℕ) (ηt βt : ℕ → ℂ) (L₁ L₂ : ℕ) (A_L B_L Δ_L : ℝ),
        x₀ ≤ x → 1 ≤ Q →
        c₁ * x ≤ K * L * M → K * L * M ≤ c₂ * x →
        x ^ ε ≤ K → x ^ ε ≤ L → x ^ ε ≤ M →
        Q * x ^ ε < K * L →
        K ^ 3 * Q < L * x ^ (1 - ε) →
        K * Q ^ 2 < L * x ^ (1 - ε) →
        L * x ^ (-(ε / 25)) < Q →
        M * x ^ (-(ε / 8)) < Q →
        1 ≤ d → d ≤ ⌊y0Param x⌋₊ →
        ⌊L⌋₊ ≤ L₁ → L₂ ≤ ⌊2 * L⌋₊ →
        Δ_L = L / (Real.log x + 1) ^ C_sm →
        (L₁ : ℝ) + 12 * Δ_L ≤ (L₂ : ℝ) →
        A_L = (L₁ : ℝ) + 5 * Δ_L →
        B_L = (L₂ : ℝ) - 5 * Δ_L →
        (∀ k ∈ dyadicIoc K, ‖ηt k‖ ≤ (Real.log x + 1) ^ D_cut) →
        (∀ m ∈ dyadicIoc M, ‖βt m‖ ≤ (Real.log x + 1) ^ D_cut) →
        (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
          ‖smoothTruncSum a q d (⌊3 * L⌋₊ / d) K M (A_L / (d : ℝ)) (B_L / (d : ℝ)) (Δ_L / (d : ℝ)) ηt βt‖) ≤
          x ^ (1 - ε / 40) := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc12
  let K_deg : ℕ := ⌈(500 : ℝ) / ε⌉₊ + 1
  have hKdeg1 : 1 ≤ K_deg := Nat.le_add_left 1 _
  have hKdeg_eps : 25 ≤ (K_deg : ℝ) * (ε / 20) := by
    have h1 : (500 : ℝ) / ε ≤ (K_deg : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have h2 := (div_le_iff₀ hε).mp h1; linarith only [h2]
  obtain ⟨C_K, hCK, hpoiss⟩ := TripleDivisor.trapBump_poisson_ap_trunc K_deg hKdeg1
  obtain ⟨C₁, hC₁, hcop_sum⟩ := TripleDivisor.trapBump_coprime_sum
  obtain ⟨C_sep, hCsep, hsep⟩ := shiftBumpHat_log_fourier_sep
  obtain ⟨C_DI, x_DI, hCDI1, _hxDI100k, hDI⟩ := physical_classical_bound_unrestricted_eps (η := ε / 200) (by positivity)

  let r_div : ℕ := ⌈(2000 : ℝ) / ε⌉₊ + 1
  let C_div : ℝ := (2 : ℝ) ^ ((2 : ℝ) ^ r_div)
  have hCdiv1 : 1 ≤ C_div := Real.one_le_rpow (by norm_num) (by positivity)
  have hdiv_bd : ∀ {n : ℕ}, 0 < n → (n.divisors.card : ℝ) ≤ C_div * (n : ℝ) ^ (ε / 1000) := by
    intro n hn
    have hr_pos : 0 < r_div := Nat.succ_pos _
    have h2r : 2 / (r_div : ℝ) ≤ ε / 1000 := by
      have h1 : (2000 : ℝ) / ε ≤ (r_div : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
      rw [div_le_iff₀ (by exact_mod_cast hr_pos)]
      have h2 := (div_le_iff₀ hε).mp h1; linarith only [h2]
    exact (IntervalMean.divisor_card_explicit r_div hr_pos hn).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) h2r) (by linarith only [hCdiv1]))
  obtain ⟨x_l1, _, hxl1⟩ := eventually_log_add_one_rpow_le ((4 * D_cut + 3 * C_sm + 10 : ℕ) : ℝ)
    (by positivity) (by positivity : 0 < ε / 100)
  obtain ⟨x_y0, _, hxy0⟩ := eventually_y0Param_le_rpow (by positivity : 0 < ε / 1000)
  let C_master : ℝ :=
    1000000 * C_DI * C_div * (1 + C_K) * (1 + C₁) * (1 + C_sep) *
      (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2
  obtain ⟨x_c, _, hxc⟩ := eventually_const_le_rpow C_master (by positivity : 0 < ε / 100)
  obtain ⟨x_y100, _, hxy100⟩ := eventually_const_le_rpow ((100 * Real.exp 6) ^ 2) (by norm_num : (0 : ℝ) < 1 / 2)
  let x₀ : ℝ := max (max (max (max x_DI x_l1) (max x_y0 x_c)) x_y100) (Real.exp (20 + Real.log (4 * c₂ + 2)))
  refine ⟨max 16 x₀, le_max_left _ _, ?_⟩
  intro x Q K L M d ηt βt L₁ L₂ A_L B_L Δ_L hx hQ hc1_le hc2_le hK hL hM hQKL hK3Q hKQ2 hQ_25 hQ_med
    hd1 hdy0 hL1 hL2 hΔ_eq hlong hA_eq hB_eq hη hβ
  have hx16 : 16 ≤ x := (le_max_left 16 x₀).trans hx
  have hx0 : x₀ ≤ x := (le_max_right 16 x₀).trans hx
  have hxpos : 0 < x := by linarith only [hx16]
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hxDI' : x_DI ≤ x := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hx0)
  have hxl1' := hxl1 x ((((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hx0))
  have hxy0' := hxy0 x ((((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hx0))
  have hxc' : C_master ≤ x ^ (ε / 100) :=
    hxc x ((((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans ((le_max_left _ _).trans hx0))
  have hY100' : (100 * Real.exp 6) ^ 2 ≤ x ^ (1 / 2 : ℝ) := hxy100 x ((le_max_right _ _).trans ((le_max_left _ _).trans hx0))
  have hxexp : Real.exp (20 + Real.log (4 * c₂ + 2)) ≤ x := (le_max_right _ _).trans hx0
  have hlogx_ge : 20 + Real.log (4 * c₂ + 2) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hxexp; rwa [Real.log_exp] at this
  have hlog4_nn : 0 ≤ Real.log (4 * c₂ + 2) := Real.log_nonneg (by linarith only [hc₂])
  set L_x : ℝ := Real.log x + 1
  have hLx_ge20 : 20 ≤ L_x := by dsimp only [L_x]; linarith only [hlogx_ge, hlog4_nn]
  have hLx_pos : 0 < L_x := by linarith only [hLx_ge20]
  have hKpos : 0 < K := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hK
  have hLpos : 0 < L := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hL
  have hMpos : 0 < M := lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos ε) hM
  have hQpos : 0 < Q := by linarith only [hQ]
  have hK1 : 1 ≤ K := (Real.one_le_rpow hx1 hε.le).trans hK
  have hL1R : 1 ≤ L := (Real.one_le_rpow hx1 hε.le).trans hL
  have hM1 : 1 ≤ M := (Real.one_le_rpow hx1 hε.le).trans hM
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hd_x : (d : ℝ) ≤ x ^ (ε / 1000) :=
    ((Nat.cast_le.mpr hdy0).trans (Nat.floor_le (by unfold y0Param; positivity))).trans hxy0'
  have hCbig : 1000000 * C_DI * C_div * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 ≤ x ^ (ε / 100) := by
    have hfac : 1 ≤ (1 + C_K) * (1 + C₁) * (1 + C_sep) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith only [hCK]) (by linarith only [hC₁]))
        (by linarith only [hCsep])
    have hm := le_mul_of_one_le_right
      (show 0 ≤ 1000000 * C_DI * C_div * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 by positivity) hfac
    exact hm.trans ((by dsimp only [C_master]; ring : _ = _).trans_le hxc')
  have hxe100 : 1000000 ≤ x ^ (ε / 100) := by
    have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
    have h1 : (1 : ℝ) ≤ C_DI * C_div * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 :=
      h5TripleSmoothMain_one_le_prod5 hCDI1 hCdiv1 (one_le_pow₀ (by linarith only [hc₂]))
        (one_le_pow₀ (by have := inv_pos.mpr hc₁; linarith only [this])) (one_le_pow₀ (by linarith only [ha1]))
    nlinarith only [h1, hCbig]
  have hLx_pow : L_x ^ (4 * D_cut + 3 * C_sm + 10) ≤ x ^ (ε / 100) := by
    simpa only [Real.rpow_natCast] using hxl1'
  let T : ℝ := L_x ^ D_cut
  have hT_nn : 0 ≤ T := by dsimp only [T]; positivity
  have hT4 : T ^ 4 ≤ x ^ (ε / 100) := by
    dsimp only [T]; rw [← pow_mul, mul_comm D_cut 4]
    exact (pow_le_pow_right₀ (by linarith only [hLx_ge20]) (by omega : 4 * D_cut ≤ 4 * D_cut + 3 * C_sm + 10)).trans hLx_pow
  have hLsm3 : L_x ^ (3 * C_sm) ≤ x ^ (ε / 100) :=
    (pow_le_pow_right₀ (by linarith only [hLx_ge20]) (by omega : 3 * C_sm ≤ 4 * D_cut + 3 * C_sm + 10)).trans hLx_pow

  have hΔ_pos : 0 < Δ_L := by rw [hΔ_eq]; positivity
  let A' : ℝ := A_L / (d : ℝ)
  let B' : ℝ := B_L / (d : ℝ)
  let Δ' : ℝ := Δ_L / (d : ℝ)
  let N' : ℕ := ⌊3 * L⌋₊ / d
  have hΔ'_pos : 0 < Δ' := div_pos hΔ_pos hdpos
  have hAB' : A' ≤ B' := div_le_div_of_nonneg_right (by linarith only [hA_eq, hB_eq, hlong, hΔ_pos]) hdpos.le
  have hA4' : 4 * Δ' ≤ A' := by
    dsimp only [A', Δ']; rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by rw [hA_eq]; linarith only [hΔ_pos, (Nat.cast_nonneg L₁ : (0 : ℝ) ≤ (L₁ : ℝ))]) hdpos.le
  have hd_small : 10 * ((d : ℝ) + 1) ≤ L := by
    have h20 : (20 : ℝ) ≤ x ^ (999 * ε / 1000) := (by norm_num : (20 : ℝ) ≤ 1000000).trans
      (hxe100.trans (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])))
    have h1 : (1 : ℝ) ≤ x ^ (ε / 1000) := Real.one_le_rpow hx1 (by positivity)
    have hprod : 20 * x ^ (ε / 1000) ≤ x ^ ε := by
      calc 20 * x ^ (ε / 1000) ≤ x ^ (999 * ε / 1000) * x ^ (ε / 1000) := mul_le_mul_of_nonneg_right h20 (by positivity)
        _ = x ^ ε := by rw [← Real.rpow_add hxpos]; congr 1; ring
    linarith only [hd_x, h1, hprod, hL]
  have hBN' : B' + 5 * Δ' ≤ (N' : ℝ) := by
    have hBL5 : B_L + 5 * Δ_L ≤ 2 * L := by
      rw [hB_eq]; linarith only [(Nat.cast_le.mpr hL2).trans (Nat.floor_le (by positivity : 0 ≤ 2 * L))]
    have hdiv : ((⌊3 * L⌋₊ : ℕ) : ℝ) / (d : ℝ) - 1 < (N' : ℝ) := by
      have hlt : ⌊3 * L⌋₊ < d * (N' + 1) := by
        have := Nat.lt_div_mul_add (a := ⌊3 * L⌋₊) (show 0 < d by omega)
        dsimp only [N']; linarith only [this]
      have hltR : ((⌊3 * L⌋₊ : ℕ) : ℝ) < (d : ℝ) * ((N' : ℝ) + 1) := by exact_mod_cast hlt
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hdpos]; linarith only [hltR]
    have hfl : 3 * L - 1 < ((⌊3 * L⌋₊ : ℕ) : ℝ) := by linarith only [Nat.lt_floor_add_one (3 * L)]
    have hstep : (B_L + 5 * Δ_L) / (d : ℝ) ≤ ((⌊3 * L⌋₊ : ℕ) : ℝ) / (d : ℝ) - 1 := by
      rw [le_sub_iff_add_le, div_add_one hdpos.ne', div_le_div_iff_of_pos_right hdpos]; linarith only [hBL5, hfl, hd_small]
    calc B' + 5 * Δ' = (B_L + 5 * Δ_L) / (d : ℝ) := by dsimp only [B', Δ']; ring
      _ ≤ (N' : ℝ) := by linarith only [hstep, hdiv]
  have hB3_le : B' + 3 * Δ' ≤ 2 * L / (d : ℝ) := by
    have hBL3 : B_L + 3 * Δ_L ≤ 2 * L := by
      rw [hB_eq]; linarith only [(Nat.cast_le.mpr hL2).trans (Nat.floor_le (by positivity : 0 ≤ 2 * L)), hΔ_pos]
    calc B' + 3 * Δ' = (B_L + 3 * Δ_L) / (d : ℝ) := by dsimp only [B', Δ']; ring
      _ ≤ 2 * L / (d : ℝ) := div_le_div_of_nonneg_right hBL3 hdpos.le
  have hBA4_le : B' - A' + 4 * Δ' ≤ 2 * L / (d : ℝ) := by
    have h1 : B_L - A_L + 4 * Δ_L ≤ 2 * L := by
      rw [hA_eq, hB_eq]; linarith only [(Nat.cast_le.mpr hL2).trans (Nat.floor_le (by positivity : 0 ≤ 2 * L)), hΔ_pos,
        (Nat.cast_nonneg L₁ : (0 : ℝ) ≤ (L₁ : ℝ))]
    calc B' - A' + 4 * Δ' = (B_L - A_L + 4 * Δ_L) / (d : ℝ) := by dsimp only [A', B', Δ']; ring
      _ ≤ 2 * L / (d : ℝ) := div_le_div_of_nonneg_right h1 hdpos.le
  have hwidth : (B' - A' + 4 * Δ') / Δ' ≤ 2 * L_x ^ C_sm := by
    have h1 : (B' - A' + 4 * Δ') / Δ' = (B_L - A_L + 4 * Δ_L) * L_x ^ C_sm / L := by
      dsimp only [A', B', Δ']; rw [hΔ_eq]; field_simp [hdpos.ne', hLpos.ne', hLx_pos.ne']
    have h2 : B_L - A_L + 4 * Δ_L ≤ 2 * L := by
      rw [hA_eq, hB_eq]; linarith only [(Nat.cast_le.mpr hL2).trans (Nat.floor_le (by positivity : 0 ≤ 2 * L)), hΔ_pos,
        (Nat.cast_nonneg L₁ : (0 : ℝ) ≤ (L₁ : ℝ))]
    rw [h1, div_le_iff₀ hLpos]; exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring)
  let J : ℕ := ⌊x ^ (ε / 20) * (2 * Q) / Δ'⌋₊ + 1
  have hJ1 : 1 ≤ J := Nat.le_add_left 1 _
  have hJ_arg_ge1 : 1 ≤ x ^ (ε / 20) * (2 * Q) / Δ' := by
    have hEq : x ^ (ε / 20) * (2 * Q) / Δ' = 2 * (d : ℝ) * (Q / L) * L_x ^ C_sm * x ^ (ε / 20) := by
      dsimp only [Δ']; rw [hΔ_eq]; field_simp [hdpos.ne', hLpos.ne', hLx_pos.ne']
    rw [hEq]
    have hQL : x ^ (-(ε / 25)) ≤ Q / L := (le_div_iff₀ hLpos).mpr (by linarith only [hQ_25])
    have hd1R : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
    have hLsm1 : (1 : ℝ) ≤ L_x ^ C_sm := one_le_pow₀ (by linarith only [hLx_ge20])
    calc (1 : ℝ) ≤ x ^ (ε / 100) := Real.one_le_rpow hx1 (by positivity)
      _ = x ^ (-(ε / 25)) * x ^ (ε / 20) := by rw [← Real.rpow_add hxpos]; congr 1; ring
      _ ≤ (Q / L) * x ^ (ε / 20) := mul_le_mul_of_nonneg_right hQL (Real.rpow_nonneg hxpos.le _)
      _ ≤ 2 * (d : ℝ) * (Q / L) * L_x ^ C_sm * x ^ (ε / 20) := by
          have hfac : 1 ≤ 2 * (d : ℝ) * L_x ^ C_sm := by nlinarith only [hd1R, hLsm1]
          have hm := le_mul_of_one_le_left (show 0 ≤ (Q / L) * x ^ (ε / 20) by positivity) hfac
          linarith only [hm]
  have hJ_lo : x ^ (ε / 20) * (2 * Q) / Δ' ≤ (J : ℝ) := by
    have h := (Nat.lt_floor_add_one (x ^ (ε / 20) * (2 * Q) / Δ')).le
    dsimp only [J]; push_cast; linarith only [h]
  have hJ_ub : (J : ℝ) ≤ 4 * (d : ℝ) * (Q / L) * L_x ^ C_sm * x ^ (ε / 20) := by
    have h1 : (J : ℝ) ≤ 2 * (x ^ (ε / 20) * (2 * Q) / Δ') := by
      dsimp only [J]; push_cast
      have hfl := Nat.floor_le (show 0 ≤ x ^ (ε / 20) * (2 * Q) / Δ' by positivity)
      linarith only [hfl, hJ_arg_ge1]
    refine h1.trans_eq ?_; dsimp only [Δ']; rw [hΔ_eq]; field_simp [hdpos.ne', hLpos.ne', hLx_pos.ne']; ring

  let B_pos : ℝ := 2 * T * (d : ℝ) * K * M * Q * x ^ (-(7 * ε / 40))
  have hBpos_nn : 0 ≤ B_pos := by dsimp only [B_pos]; positivity
  have hpos_bd : ∀ (η' β' φ : ℕ → ℂ),
      (∀ k ∈ dyadicIoc K, ‖η' k‖ ≤ T) → (∀ m ∈ dyadicIoc M, ‖β' m‖ ≤ T) →
      (∀ j ∈ Finset.Icc 1 J, ‖φ j‖ ≤ 1) →
      (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ‖∑ m ∈ dyadicIoc M, ∑ k ∈ dyadicIoc K, ∑ j ∈ Finset.Icc 1 J,
          if Nat.Coprime (d * k * m) q then
            η' k * β' m * φ j * TwinSwitch.ETwo.phaseInv (d * k * m) q (a * (j : ℤ))
          else 0‖) ≤ B_pos := fun η' β' φ hη' hβ' hφ =>
    stage4_pos_bd_le ha hε hε1 hc₁ hc₂ hx16 hxDI' hQ hc1_le hc2_le hK hL hM hQKL hK3Q hKQ2 hQ_med
      hd1 hd_x hJ1 hJ_ub hLx_ge20 hLx_pow rfl hCDI1 hCdiv1 hCbig hxe100 hY100' hdiv_bd hDI η' β' φ hη' hβ' hφ

  have hred := h5TripleSmoothMain_stage4_poisson_reduce hQ hKpos hMpos hΔ'_pos hA4' hAB' hBN' hJ1 hT_nn hCK hC₁ hCsep hBpos_nn
    hpoiss hcop_sum hsep ηt βt hη hβ hpos_bd
  have hQ_le_x : Q ≤ c₂ * x := by
    have hQ1 : Q ≤ K * L := by have h1 : 1 ≤ x ^ ε := Real.one_le_rpow hx1 hε.le; nlinarith only [hQKL, h1, hQpos]
    have hKL : K * L ≤ c₂ * x := by
      have hKL0 : 0 ≤ K * L := mul_nonneg hKpos.le hLpos.le
      nlinarith only [hc2_le, hM1, hKL0]
    exact hQ1.trans hKL
  have hlog2Q_le : Real.log (2 * Q) + 1 ≤ 2 * L_x := by
    have h1 := Real.log_le_log (by positivity : 0 < 2 * Q) (by nlinarith only [hQ_le_x, hx16, hc₂] : 2 * Q ≤ (4 * c₂ + 2) * x)
    rw [Real.log_mul (by positivity) hxpos.ne'] at h1; dsimp only [L_x]; linarith only [h1, hlogx_ge, hlog4_nn]

  have hTermA : 8 * Q * K * M * T ^ 2 * C_K * ((B' - A' + 4 * Δ') / Δ') * ((2 * Q) / ((J : ℝ) * Δ')) ^ K_deg ≤
      (1 / 3 : ℝ) * x ^ (1 - ε / 40) := by
    have hratio : (2 * Q) / ((J : ℝ) * Δ') ≤ x ^ (-(ε / 20)) := by
      rw [div_le_iff₀ (by positivity), Real.rpow_neg hxpos.le, ← one_div]
      have h1 : x ^ (ε / 20) * (2 * Q) ≤ (J : ℝ) * Δ' := (div_le_iff₀ hΔ'_pos).mp hJ_lo
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 1 / x ^ (ε / 20) by positivity)
      have hl : 1 / x ^ (ε / 20) * (x ^ (ε / 20) * (2 * Q)) = 2 * Q := by field_simp [(Real.rpow_pos_of_pos hxpos _).ne']
      linarith only [h2, hl, show 1 / x ^ (ε / 20) * ((J : ℝ) * Δ') = 1 / x ^ (ε / 20) * ((J : ℝ) * Δ') by ring]
    have hpow_K : ((2 * Q) / ((J : ℝ) * Δ')) ^ K_deg ≤ x ^ (-25 : ℝ) := by
      calc _ ≤ (x ^ (-(ε / 20))) ^ K_deg := pow_le_pow_left₀ (by positivity) hratio K_deg
        _ = x ^ (-((K_deg : ℝ) * (ε / 20))) := by
            rw [← Real.rpow_natCast (x ^ (-(ε / 20))) K_deg, ← Real.rpow_mul hxpos.le]; congr 1; ring
        _ ≤ x ^ (-25 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hKdeg_eps])
    have hT2 : T ^ 2 ≤ x ^ (ε / 100) := by
      dsimp only [T]; rw [← pow_mul, mul_comm D_cut 2]
      exact (pow_le_pow_right₀ (by linarith only [hLx_ge20]) (by omega : 2 * D_cut ≤ 4 * D_cut + 3 * C_sm + 10)).trans hLx_pow
    have hLsm1 : L_x ^ C_sm ≤ x ^ (ε / 100) :=
      (pow_le_pow_right₀ (by linarith only [hLx_ge20]) (by omega : C_sm ≤ 4 * D_cut + 3 * C_sm + 10)).trans hLx_pow
    have hQKM : Q * K * M ≤ c₂ ^ 2 * x ^ (2 : ℕ) := by
      have hKM : K * M ≤ c₂ * x := by
        have hKM0 : 0 ≤ K * M := mul_nonneg hKpos.le hMpos.le
        nlinarith only [hc2_le, hL1R, hKM0]
      calc Q * K * M = Q * (K * M) := by ring
        _ ≤ (c₂ * x) * (c₂ * x) := mul_le_mul hQ_le_x hKM (by positivity) (by positivity)
        _ = c₂ ^ 2 * x ^ (2 : ℕ) := by ring
    have h16c : 16 * c₂ ^ 2 * C_K ≤ (1 / 3 : ℝ) * x ^ (ε / 100) := by
      have h1 : 48 * c₂ ^ 2 * C_K ≤ 1000000 * (1 + C_K) * (1 + c₂) ^ 2 := by nlinarith only [hCK, hc₂]
      have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
      have hrest : 1 ≤ C_DI * C_div * (1 + C₁) * (1 + C_sep) * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 :=
        h5TripleSmoothMain_one_le_prod6 hCDI1 hCdiv1 (by linarith only [hC₁]) (by linarith only [hCsep])
          (one_le_pow₀ (by have := inv_pos.mpr hc₁; linarith only [this])) (one_le_pow₀ (by linarith only [ha1]))
      have hm := le_mul_of_one_le_left (show 0 ≤ 1000000 * (1 + C_K) * (1 + c₂) ^ 2 by positivity) hrest
      have h2 : 48 * c₂ ^ 2 * C_K ≤ C_master := h1.trans (hm.trans_eq (by dsimp only [C_master]; ring))
      linarith only [h2, hxc']
    calc _ ≤ 8 * (c₂ ^ 2 * x ^ (2 : ℕ)) * x ^ (ε / 100) * C_K * (2 * x ^ (ε / 100)) * x ^ (-25 : ℝ) := by
          have h1 : 8 * Q * K * M * T ^ 2 * C_K * ((B' - A' + 4 * Δ') / Δ') =
              8 * (Q * K * M) * T ^ 2 * C_K * ((B' - A' + 4 * Δ') / Δ') := by ring
          rw [h1]
          exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hQKM (by norm_num))
            hT2 (sq_nonneg T) (by positivity)) hCK.le) (hwidth.trans (mul_le_mul_of_nonneg_left hLsm1 zero_le_two))
            (by positivity) (by positivity)) hpow_K (by positivity) (by positivity)
      _ = (16 * c₂ ^ 2 * C_K) * (x ^ (2 : ℕ) * x ^ (ε / 100) * x ^ (ε / 100) * x ^ (-25 : ℝ)) := by ring
      _ ≤ ((1 / 3 : ℝ) * x ^ (ε / 100)) * (x ^ (2 : ℕ) * x ^ (ε / 100) * x ^ (ε / 100) * x ^ (-25 : ℝ)) :=
          mul_le_mul_of_nonneg_right h16c (by positivity)
      _ = (1 / 3 : ℝ) * x ^ (-23 + 3 * ε / 100) := by
          rw [← Real.rpow_natCast x 2, mul_assoc, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos,
            ← Real.rpow_add hxpos]; congr 2; norm_num; ring
      _ ≤ (1 / 3 : ℝ) * x ^ (1 - ε / 40) := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε1])) (by norm_num)

  have h128c : 128 * c₂ * C₁ ≤ (1 / 3 : ℝ) * x ^ (ε / 100) := by
    have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
    have h1 : 384 * c₂ * C₁ ≤ 1000000 * (1 + C₁) * (1 + c₂) ^ 2 := by
      have hp : c₂ * C₁ ≤ (1 + c₂) ^ 2 * (1 + C₁) :=
        mul_le_mul (by nlinarith only [hc₂]) (by linarith only [hC₁]) hC₁.le (by positivity)
      calc 384 * c₂ * C₁ = 384 * (c₂ * C₁) := by ring
        _ ≤ 1000000 * ((1 + c₂) ^ 2 * (1 + C₁)) := by
            have hnn : 0 ≤ (1 + c₂) ^ 2 * (1 + C₁) := by positivity
            linarith only [hp, hnn]
        _ = 1000000 * (1 + C₁) * (1 + c₂) ^ 2 := by ring
    have hrest : 1 ≤ C_DI * C_div * (1 + C_K) * (1 + C_sep) * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 :=
      h5TripleSmoothMain_one_le_prod6 hCDI1 hCdiv1 (by linarith only [hCK]) (by linarith only [hCsep])
        (one_le_pow₀ (by have := inv_pos.mpr hc₁; linarith only [this])) (one_le_pow₀ (by linarith only [ha1]))
    have hm := le_mul_of_one_le_left (show 0 ≤ 1000000 * (1 + C₁) * (1 + c₂) ^ 2 by positivity) hrest
    have h2 : 384 * c₂ * C₁ ≤ C_master := h1.trans (hm.trans_eq (by dsimp only [C_master]; ring))
    linarith only [h2, hxc']
  have hTermB := stage4_deep_termB_le (a := a) hε hc₂ hx16 hQ hc2_le hK hL hM hC₁
    hLx_ge20 hLx_pow (show T = L_x ^ D_cut from rfl) (div_nonneg (by linarith only [hAB', hΔ'_pos]) hΔ'_pos.le)
    hwidth hlog2Q_le h128c

  have h16c2 : 16 * c₂ ≤ x ^ (ε / 100) := by
    have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
    have h1 : 16 * c₂ ≤ 1000000 * (1 + c₂) ^ 2 := by nlinarith only [hc₂]
    have hrest : 1 ≤ C_DI * C_div * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 :=
      h5TripleSmoothMain_one_le_prod4 hCDI1 hCdiv1 (one_le_pow₀ (by have := inv_pos.mpr hc₁; linarith only [this]))
        (one_le_pow₀ (by linarith only [ha1]))
    have hm := le_mul_of_one_le_left (show 0 ≤ 1000000 * (1 + c₂) ^ 2 by positivity) hrest
    have h2 : 1000000 * (1 + c₂) ^ 2 ≤
        1000000 * C_DI * C_div * (1 + c₂) ^ 2 * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 := by
      linarith only [hm]
    exact h1.trans (h2.trans hCbig)
  have h2592 : 2592 * C_sep * c₂ ≤ (1 / 3 : ℝ) * x ^ (ε / 100) := by
    have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
    have h1 : 7776 * C_sep * c₂ ≤ 1000000 * (1 + C_sep) * (1 + c₂) ^ 2 := by
      have hp : C_sep * c₂ ≤ (1 + C_sep) * (1 + c₂) ^ 2 :=
        mul_le_mul (by linarith only [hCsep]) (by nlinarith only [hc₂]) hc₂.le (by positivity)
      calc 7776 * C_sep * c₂ = 7776 * (C_sep * c₂) := by ring
        _ ≤ 1000000 * ((1 + C_sep) * (1 + c₂) ^ 2) := by
            have hnn : 0 ≤ (1 + C_sep) * (1 + c₂) ^ 2 := by positivity
            linarith only [hp, hnn]
        _ = 1000000 * (1 + C_sep) * (1 + c₂) ^ 2 := by ring
    have hrest : 1 ≤ C_DI * C_div * (1 + C_K) * (1 + C₁) * (1 + c₁⁻¹) ^ 2 * (1 + (a.natAbs : ℝ)) ^ 2 :=
      h5TripleSmoothMain_one_le_prod6 hCDI1 hCdiv1 (by linarith only [hCK]) (by linarith only [hC₁])
        (one_le_pow₀ (by have := inv_pos.mpr hc₁; linarith only [this])) (one_le_pow₀ (by linarith only [ha1]))
    have hm := le_mul_of_one_le_left (show 0 ≤ 1000000 * (1 + C_sep) * (1 + c₂) ^ 2 by positivity) hrest
    have h2 : 7776 * C_sep * c₂ ≤ C_master := h1.trans (hm.trans_eq (by dsimp only [C_master]; ring))
    linarith only [h2, hxc']
  have hTermC := stage4_deep_termC_le hε hε1 hc₂ hx16 hQ hc2_le hK hL hM hQKL hd1 hd_x hJ1 hJ_ub
    hCsep hLx_ge20 hLx_pow (show T = L_x ^ D_cut from rfl) (by linarith only [hΔ'_pos, hAB', hA4']) hB3_le hBA4_le rfl h16c2 h2592
  linarith only [hred, hTermA, hTermB, hTermC]


private lemma tripleSmooth_small_x (a : ℤ) (ε A B₀ c₂ x_big : ℝ)
    (hε : 0 < ε) (hA : 0 < A) (hB₀ : 0 ≤ B₀) (hc₂ : 0 < c₂) (hxbig : 16 ≤ x_big) :
    ∃ C_sm : ℝ, 0 < C_sm ∧
      ∀ (x Q K L M : ℝ), 16 ≤ x → x ≤ x_big → 1 ≤ Q →
        K * L * M ≤ c₂ * x → x ^ ε ≤ K → x ^ ε ≤ L → x ^ ε ≤ M →
        Q * x ^ ε < K * L →
        ∀ (η β : ℕ → ℂ), DivisorBounded B₀ η → DivisorBounded B₀ β →
          ∀ (L₁ L₂ : ℕ), ⌊L⌋₊ ≤ L₁ → L₂ ≤ ⌊2 * L⌋₊ →
            (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
              ‖tripleSmoothDisc a q x K M L₁ L₂ η β‖) ≤
            C_sm * x / (Real.log x) ^ A := by
  let U_max : ℝ := max 2 (2 * c₂ * x_big)
  have hU2 : 2 ≤ U_max := le_max_left _ _
  have hU_ge : 2 * c₂ * x_big ≤ U_max := le_max_right _ _
  have hlog_pos : 0 < Real.log x_big := Real.log_pos (by linarith only [hxbig])
  let C_sm : ℝ := 2 * U_max ^ (4 : ℕ) * U_max ^ (2 * B₀) * (Real.log x_big) ^ A / 16 + 1
  refine ⟨C_sm, by dsimp only [C_sm]; positivity, ?_⟩
  intro x Q K L M hx16 hxle hQ hc2_le hK hL hM hQKL η β hη hβ L₁ L₂ hL1_lo hL2
  have hxpos : 0 < x := by linarith only [hx16]
  have hx1 : 1 ≤ x := by linarith only [hx16]
  have hK1 : 1 ≤ K := (Real.one_le_rpow hx1 hε.le).trans hK
  have hL1 : 1 ≤ L := (Real.one_le_rpow hx1 hε.le).trans hL
  have hM1 : 1 ≤ M := (Real.one_le_rpow hx1 hε.le).trans hM
  have hK_le : 2 * K ≤ U_max := by
    have : K ≤ c₂ * x := by nlinarith only [hc2_le, one_le_mul_of_one_le_of_one_le hL1 hM1, hK1]
    exact (by nlinarith only [this, hxle, hc₂] : 2 * K ≤ 2 * c₂ * x_big).trans hU_ge
  have hL_le : 2 * L ≤ U_max := by
    have : L ≤ c₂ * x := by nlinarith only [hc2_le, one_le_mul_of_one_le_of_one_le hK1 hM1, hL1]
    exact (by nlinarith only [this, hxle, hc₂] : 2 * L ≤ 2 * c₂ * x_big).trans hU_ge
  have hM_le : 2 * M ≤ U_max := by
    have : M ≤ c₂ * x := by nlinarith only [hc2_le, one_le_mul_of_one_le_of_one_le hK1 hL1, hM1]
    exact (by nlinarith only [this, hxle, hc₂] : 2 * M ≤ 2 * c₂ * x_big).trans hU_ge
  have hQ_le : 2 * Q ≤ U_max := by
    have hQ1 : Q ≤ K * L := by have h1 : 1 ≤ x ^ ε := Real.one_le_rpow hx1 hε.le; nlinarith only [hQKL, h1, hQ]
    have hKL0 : 0 ≤ K * L := mul_nonneg (by linarith only [hK1]) (by linarith only [hL1])
    have hKL : K * L ≤ c₂ * x := by nlinarith only [hc2_le, hM1, hKL0]
    exact (by nlinarith only [hQ1, hKL, hxle, hc₂] : 2 * Q ≤ 2 * c₂ * x_big).trans hU_ge
  have hseq_bd (f : ℕ → ℂ) (hf : DivisorBounded B₀ f) (N : ℝ) (hN0 : 0 ≤ N) (hN : 2 * N ≤ U_max) :
      ∀ n ∈ dyadicIoc N, ‖f n‖ ≤ U_max ^ B₀ := fun n hn => by
    have hn1 : 1 ≤ n := by have := (mem_Ioc.mp hn).1; omega
    have hn_le : (n : ℝ) ≤ U_max := ((Nat.cast_le.mpr (mem_Ioc.mp hn).2).trans (Nat.floor_le (by linarith only [hN0]))).trans hN
    have hdiv_le : (n.divisors.card : ℝ) ≤ (n : ℝ) := by
      have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd =>
        mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hn1, Nat.le_of_dvd hn1 (Nat.mem_divisors.mp hd).1⟩
      exact_mod_cast ((card_le_card hsub).trans_eq (by rw [Nat.card_Icc, Nat.add_sub_cancel]))
    exact (hf n hn1).trans (Real.rpow_le_rpow (Nat.cast_nonneg _) (hdiv_le.trans hn_le) hB₀)
  have hap_le (q n : ℕ) (hq : 1 ≤ q) : ‖apWeightC a q n‖ ≤ 2 := by
    unfold apWeightC apWeightR
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hphi1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
    have hinv : (1 : ℝ) / (Nat.totient q : ℝ) ≤ 1 := (div_le_one (by linarith only [hphi1])).mpr hphi1
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith only [hinv, show (0 : ℝ) ≤ 1 / (Nat.totient q : ℝ) by positivity]
  have hcard_Q : (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) ≤ U_max :=
    ((Nat.cast_le.mpr ((card_filter_le _ _).trans (by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega))).trans
      (Nat.floor_le (by positivity))).trans hQ_le
  have hcard_K : ((dyadicIoc K).card : ℝ) ≤ U_max :=
    ((Nat.cast_le.mpr (by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega)).trans (Nat.floor_le (by positivity))).trans hK_le
  have hcard_M : ((dyadicIoc M).card : ℝ) ≤ U_max :=
    ((Nat.cast_le.mpr (by unfold dyadicIoc; simp only [Nat.card_Ioc]; omega)).trans (Nat.floor_le (by positivity))).trans hM_le
  have hcard_L : (((Finset.Icc L₁ L₂).filter (IsRoughGe (z0Param x))).card : ℝ) ≤ U_max := by
    have hL1_pos : 1 ≤ L₁ := (Nat.le_floor (by exact_mod_cast hL1)).trans hL1_lo
    have h1 : ((Finset.Icc L₁ L₂).filter (IsRoughGe (z0Param x))).card ≤ L₂ :=
      (card_filter_le _ _).trans (by simp only [Nat.card_Icc]; omega)
    exact ((Nat.cast_le.mpr (h1.trans hL2)).trans (Nat.floor_le (by positivity))).trans hL_le
  have hsum_le :
      (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs), ‖tripleSmoothDisc a q x K M L₁ L₂ η β‖) ≤
      2 * U_max ^ (4 : ℕ) * U_max ^ (2 * B₀) := by
    have hper_q (q : ℕ) (hq : q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)) :
        ‖tripleSmoothDisc a q x K M L₁ L₂ η β‖ ≤ 2 * U_max ^ (3 : ℕ) * U_max ^ (2 * B₀) := by
      have hq1 : 1 ≤ q := by have := (mem_Ioc.mp (mem_filter.mp hq).1).1; omega
      unfold tripleSmoothDisc
      calc _ ≤ ∑ _k ∈ dyadicIoc K, ∑ _m ∈ dyadicIoc M, ∑ _ℓ ∈ (Finset.Icc L₁ L₂).filter (IsRoughGe (z0Param x)),
              (U_max ^ B₀ * U_max ^ B₀ * 2) :=
            (norm_sum_le _ _).trans (sum_le_sum fun k hk => (norm_sum_le _ _).trans (sum_le_sum fun m hm =>
              (norm_sum_le _ _).trans (sum_le_sum fun ℓ _ => by
                rw [norm_mul, norm_mul]
                exact mul_le_mul (mul_le_mul (hseq_bd η hη K (by linarith only [hK1]) hK_le k hk)
                  (hseq_bd β hβ M (by linarith only [hM1]) hM_le m hm)
                  (norm_nonneg _) (by positivity)) (hap_le q _ hq1) (norm_nonneg _) (by positivity))))
        _ = ((dyadicIoc K).card : ℝ) * ((dyadicIoc M).card : ℝ) *
              (((Finset.Icc L₁ L₂).filter (IsRoughGe (z0Param x))).card : ℝ) * (U_max ^ B₀ * U_max ^ B₀ * 2) := by
            simp only [sum_const, nsmul_eq_mul]; ring
        _ ≤ U_max * U_max * U_max * (U_max ^ (2 * B₀) * 2) := by
            have hpow : U_max ^ B₀ * U_max ^ B₀ = U_max ^ (2 * B₀) := by
              rw [← Real.rpow_add (by linarith only [hU2])]; congr 1; ring
            rw [hpow]
            exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul hcard_K hcard_M (Nat.cast_nonneg _) (by positivity))
              hcard_L (Nat.cast_nonneg _) (by positivity)) (by positivity)
        _ = 2 * U_max ^ (3 : ℕ) * U_max ^ (2 * B₀) := by ring
    calc _ ≤ ∑ _q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs), (2 * U_max ^ (3 : ℕ) * U_max ^ (2 * B₀)) :=
          sum_le_sum hper_q
      _ = (((dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs)).card : ℝ) * (2 * U_max ^ (3 : ℕ) * U_max ^ (2 * B₀)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ U_max * (2 * U_max ^ (3 : ℕ) * U_max ^ (2 * B₀)) := mul_le_mul_of_nonneg_right hcard_Q (by positivity)
      _ = 2 * U_max ^ (4 : ℕ) * U_max ^ (2 * B₀) := by ring
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  have hlog_le : (Real.log x) ^ A ≤ (Real.log x_big) ^ A :=
    Real.rpow_le_rpow hlogx_pos.le (Real.log_le_log hxpos hxle) hA.le
  have hfrac : 16 / (Real.log x_big) ^ A ≤ x / (Real.log x) ^ A :=
    div_le_div₀ hxpos.le hx16 (Real.rpow_pos_of_pos hlogx_pos A) hlog_le
  calc (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs), ‖tripleSmoothDisc a q x K M L₁ L₂ η β‖)
      ≤ 2 * U_max ^ (4 : ℕ) * U_max ^ (2 * B₀) := hsum_le
    _ = (2 * U_max ^ (4 : ℕ) * U_max ^ (2 * B₀) * (Real.log x_big) ^ A / 16) * (16 / (Real.log x_big) ^ A) := by
        field_simp [(Real.rpow_pos_of_pos hlog_pos A).ne']
    _ ≤ C_sm * (x / (Real.log x) ^ A) :=
        mul_le_mul (by dsimp only [C_sm]; linarith only) hfrac (by positivity) (by dsimp only [C_sm]; positivity)
    _ = C_sm * x / (Real.log x) ^ A := by ring



theorem lemmaTripleSmooth_proved : Conjectures.Goldbach.Maynard11over21.LemmaTripleSmoothHyp := by
  intro a ha ε A B₀ c₁ c₂ hε hε1 hA hB₀ hc₁ hc12
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc12
  obtain ⟨x₁, hx₁16, hred⟩ := tripleSmooth_reduce_to_smoothTrunc a ha ε A B₀ c₁ c₂ hε hε1 hA hB₀ hc₁ hc12
  obtain ⟨x₂, hx₂16, heasy⟩ := h5TripleSmoothMain_smoothTrunc_easy_regime_25 a ε c₂ (stage1Dcut A B₀) (stage1Csm A B₀) hε hc₂
  obtain ⟨x₃, hx₃16, hmed⟩ := smoothTrunc_medium_regime a ε c₂ (stage1Dcut A B₀) (stage1Csm A B₀) hε hc₂
  obtain ⟨x₄, hx₄16, hdeep⟩ := smoothTrunc_deep_regime a ha ε c₁ c₂ (stage1Dcut A B₀) (stage1Csm A B₀) hε hε1 hc₁ hc12
  let x_big : ℝ := max (max x₁ x₂) (max x₃ x₄)
  have hxbig16 : 16 ≤ x_big := hx₁16.trans ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨C_sm, hCsm_pos, hsmall⟩ := tripleSmooth_small_x a ε A B₀ c₂ x_big hε hA hB₀ hc₂ hxbig16
  refine ⟨max 1 C_sm, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x Q K L M hx16 hQ hc1_le hc2_le hK hL hM hQKL hK3Q hKQ2 η β hη hβ L₁ L₂ hL1 hL2
  have hxpos : 0 < x := by linarith only [hx16]
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith only [hx16])
  by_cases hx_ge : x_big ≤ x
  · have hx1 : x₁ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx_ge
    have hx2 : x₂ ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx_ge
    have hx3 : x₃ ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx_ge
    have hx4 : x₄ ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx_ge
    have hmain : (∑ q ∈ (dyadicIoc Q).filter (fun q => Nat.Coprime q a.natAbs),
        ‖tripleSmoothDisc a q x K M L₁ L₂ η β‖) ≤ x / (Real.log x) ^ A := by
      refine hred x Q K L M hx1 hQ hc1_le hc2_le hK hL hM hQKL η β hη hβ L₁ L₂ hL1 hL2 ?_
      intro d ηt βt A_L B_L Δ_L hd1 hdy0 hηt hβt hΔ_eq hlong hA_eq hB_eq
      by_cases hQ_25 : Q ≤ L * x ^ (-(ε / 25))
      · exact heasy x Q K L M d ηt βt L₁ L₂ A_L B_L Δ_L hx2 hQ hc2_le hK hL hM hQ_25
          hd1 hdy0 hL1 hL2 hΔ_eq hlong hA_eq hB_eq hηt hβt
      · push Not at hQ_25
        by_cases hQ_med : Q ≤ M * x ^ (-(ε / 8))
        · exact hmed x Q K L M d ηt βt L₁ L₂ A_L B_L Δ_L hx3 hQ hc2_le hK hL hM hQKL hQ_med
            hd1 hdy0 hL1 hL2 hΔ_eq hlong hA_eq hB_eq hηt hβt
        · push Not at hQ_med
          exact hdeep x Q K L M d ηt βt L₁ L₂ A_L B_L Δ_L hx4 hQ hc1_le hc2_le hK hL hM hQKL
            hK3Q hKQ2 hQ_25 hQ_med hd1 hdy0 hL1 hL2 hΔ_eq hlong hA_eq hB_eq hηt hβt
    calc _ ≤ 1 * x / (Real.log x) ^ A := by simpa only [one_mul] using hmain
      _ ≤ max 1 C_sm * x / (Real.log x) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hxpos.le) (by positivity)
  · push Not at hx_ge
    have hs := hsmall x Q K L M hx16 hx_ge.le hQ hc2_le hK hL hM hQKL η β hη hβ L₁ L₂ hL1 hL2
    exact hs.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hxpos.le) (by positivity))

end

end Conjectures.Goldbach.Maynard11over21.TripleSmooth
