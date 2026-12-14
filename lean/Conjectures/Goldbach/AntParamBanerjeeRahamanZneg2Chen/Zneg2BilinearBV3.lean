import Mathlib
import Conjectures.Goldbach.CosetLograngeAp
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Arithmetic
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Characters
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2LargeSieve
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2PNT
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2LFunctions
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2Siegel
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2SiegelWalfisz
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2BilinearBV1
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2BilinearBV2

namespace Zneg2Chen

open scoped BigOperators
open Finset Complex Real Classical

noncomputable section

/-- Piece 2: Separated boxes over large conductors `L₀ < gnorm c ≤ Q`. -/
lemma separated_large_cond_bound {X Q L₀ M_max K_max : ℕ} (hX : 2 ≤ X) (hQ : 1 ≤ Q) (hQX : Q ≤ X)
    (hL₀ : 1 ≤ L₀)
    {C_α C_β Δ : ℝ} (hCα : 1 ≤ C_α) (hCβ : 1 ≤ C_β) (hΔ : 0 < Δ)
    {α β : ZInt → ℂ}
    (hα : ∀ m ∈ gPrimaryBall M_max, ‖α m‖ ≤ C_α * (gTau m : ℝ))
    (hβ : ∀ k ∈ gPrimaryBall K_max, ‖β k‖ ≤ C_β * (Real.log (X : ℝ) + 1))
    (J : ℕ) :
    let R := 1 + Δ
    let L := Real.log (X : ℝ) + 1
    ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
      (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
        ∑ c ∈ (gPrimaryBall Q).filter (fun c => L₀ < gnorm c),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ∑ j ∈ Finset.range J,
                  ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j,
                      β (primary (h * k')) * gCharEval χ k'‖) ≤
      (10 ^ 8 : ℝ) * C_α * C_β * (J : ℝ) * (20 * L) ^ 10 *
        ((Q : ℝ) * Real.sqrt (X : ℝ) + Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
          Real.sqrt ((X : ℝ) * (K_max : ℝ)) + (X : ℝ) / (L₀ : ℝ)) := by
  intro R L
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hL₀pos : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast (by omega : 0 < L₀)
  have hL1 : (1 : ℝ) ≤ L := by dsimp only [L]; linarith only [Real.log_nonneg hX1]
  have h20L1 : (1 : ℝ) ≤ 20 * L := by linarith only [hL1]
  have hR0 : 0 < R := by dsimp only [R]; linarith only [hΔ]
  have hlogQ_nn : 0 ≤ 20 * (Real.log (Q : ℝ) + 1) := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    linarith only [Real.log_nonneg hQ1]
  have hlogQ_le : Real.log (Q : ℝ) + 1 ≤ L := by
    dsimp only [L]; linarith only [Real.log_le_log hQpos (by exact_mod_cast hQX : (Q : ℝ) ≤ (X : ℝ))]
  have hdyad_cnt : (((Finset.range (Nat.log 2 Q + 1)).filter (fun r => L₀ < 2 * 2 ^ r)).card : ℝ) ≤ 2 * L := by
    have h1 : ((Finset.range (Nat.log 2 Q + 1)).filter (fun r => L₀ < 2 * 2 ^ r)).card ≤ Nat.log 2 Q + 1 :=
      (Finset.card_filter_le _ _).trans (by simp)
    have h2 : (Nat.log 2 Q : ℝ) ≤ Real.log (Q : ℝ) / Real.log 2 := by
      have hpow : (2 : ℝ) ^ Nat.log 2 Q ≤ (Q : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : Q ≠ 0)
      have hl := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hl
      exact (le_div_iff₀ (Real.log_pos (by norm_num))).2 hl
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h2' : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have h := Real.exp_one_lt_d9
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith only [h, hsq, Real.exp_pos (1 / 2 : ℝ)]
      have hl := Real.log_le_log (Real.exp_pos _) h2'
      rwa [Real.log_exp] at hl
    have hdiv : Real.log (Q : ℝ) / Real.log 2 ≤ 2 * Real.log (Q : ℝ) := by
      have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
      rw [div_le_iff₀ (by linarith only [hlog2])]
      nlinarith only [hlog2, hlogQ_nn]
    have hcast : (((Finset.range (Nat.log 2 Q + 1)).filter (fun r => L₀ < 2 * 2 ^ r)).card : ℝ) ≤
        (Nat.log 2 Q : ℝ) + 1 := by exact_mod_cast h1
    linarith only [hcast, h2, hdiv, hlogQ_le, hL1]
  have hper_gh : ∀ g ∈ gPrimaryBall Q, ∀ h ∈ gPrimaryBall Q,
      (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
        ∑ c ∈ (gPrimaryBall Q).filter (fun c => L₀ < gnorm c),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ∑ j ∈ Finset.range J,
                  ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j,
                      β (primary (h * k')) * gCharEval χ k'‖) ≤
      ((10 ^ 8 : ℝ) * C_α * C_β * (J : ℝ) * (20 * L) ^ 4) *
        ((gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) * ((gTau h : ℝ) / (gnorm h : ℝ)) *
        ((Q : ℝ) * Real.sqrt (X : ℝ) + Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
          Real.sqrt ((X : ℝ) * (K_max : ℝ)) + (X : ℝ) / (L₀ : ℝ)) := by
    intro g hg h hh
    have hgp := (mem_gPrimaryBall.1 hg).1
    have hhp := (mem_gPrimaryBall.1 hh).1
    have hg0 := isPrimary_ne_zero hgp
    have hh0 := isPrimary_ne_zero hhp
    let G := gnorm g
    let H := gnorm h
    let Y := X / (G * H)
    have hGpos : (0 : ℝ) < (G : ℝ) := by exact_mod_cast (gnorm_pos_iff g).2 hg0
    have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (gnorm_pos_iff h).2 hh0
    have hG1 : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast (gnorm_pos_iff g).2 hg0
    have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast (gnorm_pos_iff h).2 hh0
    have hY_le_div : (Y : ℝ) ≤ (X : ℝ) / ((G : ℝ) * (H : ℝ)) := by
      rw [le_div_iff₀ (mul_pos hGpos hHpos)]; exact_mod_cast Nat.div_mul_le_self X (G * H)
    -- Swap ∑_c and ∑_j, then bound each j ∈ range J
    have hswap_j :
        ∑ c ∈ (gPrimaryBall Q).filter (fun c => L₀ < gnorm c),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ∑ j ∈ Finset.range J,
                  ‖∑ m' ∈ gBoxM M_max G R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max H Y R j, β (primary (h * k')) * gCharEval χ k'‖) ≤
        ∑ j ∈ Finset.range J,
          ∑ c ∈ (gPrimaryBall Q).filter (fun c => L₀ < gnorm c),
            (1 / (gPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
                  ‖∑ m' ∈ gBoxM M_max G R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max H Y R j, β (primary (h * k')) * gCharEval χ k'‖) := by
      have h1 : ∀ c : ZInt,
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ∑ j ∈ Finset.range J,
                  ‖∑ m' ∈ gBoxM M_max G R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max H Y R j, β (primary (h * k')) * gCharEval χ k'‖) ≤
          ∑ j ∈ Finset.range J,
            (1 / (gPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
                  ‖∑ m' ∈ gBoxM M_max G R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max H Y R j, β (primary (h * k')) * gCharEval χ k'‖) := by
        intro c; split_ifs with hc
        · simp
        · letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
          intro χ hχ; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hχ).2.1⟩
      exact (Finset.sum_le_sum fun c _ => h1 c).trans_eq Finset.sum_comm
    have hper_j : ∀ j ∈ Finset.range J,
        ∑ c ∈ (gPrimaryBall Q).filter (fun c => L₀ < gnorm c),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
                ‖∑ m' ∈ gBoxM M_max G R j, α (primary (g * m')) * gCharEval χ m'‖ *
                ‖∑ k' ∈ gBoxK K_max H Y R j, β (primary (h * k')) * gCharEval χ k'‖) ≤
        (10 ^ 8 : ℝ) * C_α * C_β * (20 * L) ^ 4 * (gTau g : ℝ) *
          ((Q : ℝ) * Real.sqrt (Y : ℝ) +
            Real.sqrt ((Y : ℝ) * ((M_max : ℝ) / (G : ℝ))) +
            Real.sqrt ((Y : ℝ) * ((K_max : ℝ) / (H : ℝ))) +
            (Y : ℝ) / (L₀ : ℝ)) := by
      intro j _
      let sM := gBoxM M_max G R j
      let sK := gBoxK K_max H Y R j
      by_cases hemp : sM = ∅ ∨ sK = ∅
      · have hz : ∑ c ∈ (gPrimaryBall Q).filter (fun c => L₀ < gnorm c),
            (1 / (gPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
                  ‖∑ m' ∈ sM, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ sK, β (primary (h * k')) * gCharEval χ k'‖) = 0 := by
          refine Finset.sum_eq_zero fun c _ => ?_
          split_ifs with hc
          · simp
          · rcases hemp with h0 | h0 <;> simp [h0]
        rw [hz]; positivity
      · push Not at hemp
        have hMne : sM.Nonempty := hemp.1
        have hKne : sK.Nonempty := hemp.2
        let Mj := min (M_max / G) ⌊R ^ (j + 1)⌋₊
        let Kj := min (K_max / H) ⌊(Y : ℝ) / R ^ (j + 1)⌋₊
        have hsM_le : ∀ m' ∈ sM, gnorm m' ≤ Mj := by
          intro m' hm'
          rcases Finset.mem_filter.1 hm' with ⟨hmB, _, hlt⟩
          exact le_min (mem_gPrimaryBall.1 hmB).2 (Nat.le_floor hlt.le)
        have hsK_le : ∀ k' ∈ sK, gnorm k' ≤ Kj := fun k' hk' => (mem_gPrimaryBall.1 hk').2
        have hMj1 : 1 ≤ Mj := by
          rcases hMne with ⟨m0, hm0⟩
          have h1 := (gnorm_pos_iff m0).2 (isPrimary_ne_zero (mem_gPrimaryBall.1 (Finset.mem_filter.1 hm0).1).1)
          exact (Nat.succ_le_of_lt h1).trans (hsM_le m0 hm0)
        have hKj1 : 1 ≤ Kj := by
          rcases hKne with ⟨k0, hk0⟩
          have h1 := (gnorm_pos_iff k0).2 (isPrimary_ne_zero (mem_gPrimaryBall.1 hk0).1)
          exact (Nat.succ_le_of_lt h1).trans (hsK_le k0 hk0)
        have hMj_le_MG : (Mj : ℝ) ≤ (M_max : ℝ) / (G : ℝ) := by
          have h1 : Mj ≤ M_max / G := min_le_left _ _
          have h2 : ((M_max / G : ℕ) : ℝ) ≤ (M_max : ℝ) / (G : ℝ) := by
            rw [le_div_iff₀ hGpos]; exact_mod_cast Nat.div_mul_le_self M_max G
          exact (by exact_mod_cast h1 : (Mj : ℝ) ≤ _).trans h2
        have hKj_le_KH : (Kj : ℝ) ≤ (K_max : ℝ) / (H : ℝ) := by
          have h1 : Kj ≤ K_max / H := min_le_left _ _
          have h2 : ((K_max / H : ℕ) : ℝ) ≤ (K_max : ℝ) / (H : ℝ) := by
            rw [le_div_iff₀ hHpos]; exact_mod_cast Nat.div_mul_le_self K_max H
          exact (by exact_mod_cast h1 : (Kj : ℝ) ≤ _).trans h2
        have hMjKj_le_Y : (Mj : ℝ) * (Kj : ℝ) ≤ (Y : ℝ) := by
          have h1 : (Mj : ℝ) ≤ R ^ (j + 1) :=
            (by exact_mod_cast min_le_right (M_max / G) ⌊R ^ (j + 1)⌋₊ : (Mj : ℝ) ≤ _).trans
              (Nat.floor_le (by positivity))
          have h2 : (Kj : ℝ) ≤ (Y : ℝ) / R ^ (j + 1) :=
            (by exact_mod_cast min_le_right (K_max / H) ⌊(Y : ℝ) / R ^ (j + 1)⌋₊ : (Kj : ℝ) ≤ _).trans
              (Nat.floor_le (by positivity))
          calc (Mj : ℝ) * (Kj : ℝ) ≤ R ^ (j + 1) * ((Y : ℝ) / R ^ (j + 1)) :=
                mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
            _ = (Y : ℝ) := mul_div_cancel₀ _ (pow_pos hR0 _).ne'
        have hMj_le_X : Mj ≤ X := by
          have h1 : Mj * 1 ≤ Mj * Kj := Nat.mul_le_mul_left Mj hKj1
          have h2 : Mj * Kj ≤ Y := by exact_mod_cast hMjKj_le_Y
          have hYX : Y ≤ X := Nat.div_le_self X (G * H)
          omega
        -- L^2 bounds on α_g and β_h
        have hL2_α : Real.sqrt (∑ m' ∈ sM, ‖α (primary (g * m'))‖ ^ 2) ≤
            C_α * (gTau g : ℝ) * Real.sqrt (Mj : ℝ) * (20 * L) ^ 2 := by
          have hsum_le : ∑ m' ∈ sM, ‖α (primary (g * m'))‖ ^ 2 ≤
              (C_α * (gTau g : ℝ)) ^ 2 * ∑ m' ∈ gPrimaryBall Mj, (gTau m' : ℝ) ^ 2 := by
            calc ∑ m' ∈ sM, ‖α (primary (g * m'))‖ ^ 2
                ≤ ∑ m' ∈ sM, (C_α * (gTau g : ℝ)) ^ 2 * (gTau m' : ℝ) ^ 2 := by
                  refine Finset.sum_le_sum fun m' hm' => ?_
                  rcases mem_gPrimaryBall.1 (Finset.mem_filter.1 hm').1 with ⟨hm'p, hm'M⟩
                  have hm'0 := isPrimary_ne_zero hm'p
                  have hgm_mem : primary (g * m') ∈ gPrimaryBall M_max := by
                    refine mem_gPrimaryBall.2 ⟨isPrimary_primary (mul_ne_zero hg0 hm'0), ?_⟩
                    rw [gnorm_primary, gnorm_mul]
                    exact (Nat.mul_le_mul_left _ hm'M).trans (Nat.mul_div_le M_max G)
                  have h1 := hα _ hgm_mem
                  have htau : (gTau (primary (g * m')) : ℝ) ≤ (gTau g : ℝ) * (gTau m' : ℝ) := by
                    rw [gTau_primary]; exact_mod_cast gTau_mul_le hg0 hm'0
                  calc ‖α (primary (g * m'))‖ ^ 2 ≤ (C_α * ((gTau g : ℝ) * (gTau m' : ℝ))) ^ 2 :=
                        pow_le_pow_left₀ (norm_nonneg _) (h1.trans (mul_le_mul_of_nonneg_left htau (by positivity))) 2
                    _ = (C_α * (gTau g : ℝ)) ^ 2 * (gTau m' : ℝ) ^ 2 := by ring
              _ = (C_α * (gTau g : ℝ)) ^ 2 * ∑ m' ∈ sM, (gTau m' : ℝ) ^ 2 := by rw [← Finset.mul_sum]
              _ ≤ (C_α * (gTau g : ℝ)) ^ 2 * ∑ m' ∈ gPrimaryBall Mj, (gTau m' : ℝ) ^ 2 := by
                  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _) (sq_nonneg _)
                  intro m' hm'
                  exact mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 (Finset.mem_filter.1 hm').1).1, hsM_le m' hm'⟩
          have hmom := sum_gTau_sq_le hMj1
          have hlogMj : Real.log (Mj : ℝ) + 1 ≤ L := by
            dsimp only [L]
            have hMjpos : (0 : ℝ) < (Mj : ℝ) := by exact_mod_cast hMj1
            linarith only [Real.log_le_log hMjpos (by exact_mod_cast hMj_le_X : (Mj : ℝ) ≤ (X : ℝ))]
          have htot : ∑ m' ∈ sM, ‖α (primary (g * m'))‖ ^ 2 ≤
              (C_α * (gTau g : ℝ) * Real.sqrt (Mj : ℝ) * (20 * L) ^ 2) ^ 2 := by
            have h4 : (20 * (Real.log (Mj : ℝ) + 1)) ^ 4 ≤ (20 * L) ^ 4 :=
              pow_le_pow_left₀ (by have h1 : (1 : ℝ) ≤ (Mj : ℝ) := (by exact_mod_cast hMj1); linarith only [Real.log_nonneg h1])
                (by linarith only [hlogMj]) 4
            calc ∑ m' ∈ sM, ‖α (primary (g * m'))‖ ^ 2
                ≤ (C_α * (gTau g : ℝ)) ^ 2 * ((Mj : ℝ) * (20 * L) ^ 4) :=
                  hsum_le.trans (mul_le_mul_of_nonneg_left (hmom.trans (mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg _))) (sq_nonneg _))
              _ = (C_α * (gTau g : ℝ)) ^ 2 * (Real.sqrt (Mj : ℝ)) ^ 2 * (20 * L) ^ 4 := by
                  rw [Real.sq_sqrt (Nat.cast_nonneg _)]; ring
              _ = _ := by ring
          calc Real.sqrt (∑ m' ∈ sM, ‖α (primary (g * m'))‖ ^ 2)
              ≤ Real.sqrt ((C_α * (gTau g : ℝ) * Real.sqrt (Mj : ℝ) * (20 * L) ^ 2) ^ 2) := Real.sqrt_le_sqrt htot
            _ = _ := Real.sqrt_sq (by positivity)
        have hL2_β : Real.sqrt (∑ k' ∈ sK, ‖β (primary (h * k'))‖ ^ 2) ≤
            5 * C_β * L * Real.sqrt (Kj : ℝ) := by
          have hsum_le : ∑ k' ∈ sK, ‖β (primary (h * k'))‖ ^ 2 ≤
              20 * (Kj : ℝ) * (C_β * L) ^ 2 := by
            calc ∑ k' ∈ sK, ‖β (primary (h * k'))‖ ^ 2
                ≤ ∑ _k' ∈ sK, (C_β * L) ^ 2 := by
                  refine Finset.sum_le_sum fun k' hk' => ?_
                  rcases mem_gPrimaryBall.1 hk' with ⟨hk'p, hk'K⟩
                  have hhk_mem : primary (h * k') ∈ gPrimaryBall K_max := by
                    refine mem_gPrimaryBall.2 ⟨isPrimary_primary (mul_ne_zero hh0 (isPrimary_ne_zero hk'p)), ?_⟩
                    rw [gnorm_primary, gnorm_mul]
                    exact (Nat.mul_le_mul_left _ (hk'K.trans (min_le_left _ _))).trans (Nat.mul_div_le K_max H)
                  exact pow_le_pow_left₀ (norm_nonneg _) (hβ _ hhk_mem) 2
              _ = (sK.card : ℝ) * (C_β * L) ^ 2 := by simp
              _ ≤ (20 * (Kj : ℝ)) * (C_β * L) ^ 2 :=
                  mul_le_mul_of_nonneg_right (card_gPrimaryBall_le_20 Kj) (sq_nonneg _)
          have htot : ∑ k' ∈ sK, ‖β (primary (h * k'))‖ ^ 2 ≤ (5 * C_β * L * Real.sqrt (Kj : ℝ)) ^ 2 := by
            have hsq : (5 * C_β * L * Real.sqrt (Kj : ℝ)) ^ 2 = 25 * (Kj : ℝ) * (C_β * L) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; ring
            have hnn : 0 ≤ (Kj : ℝ) * (C_β * L) ^ 2 := by positivity
            linarith only [hsum_le, hsq, hnn]
          calc Real.sqrt (∑ k' ∈ sK, ‖β (primary (h * k'))‖ ^ 2)
              ≤ Real.sqrt ((5 * C_β * L * Real.sqrt (Kj : ℝ)) ^ 2) := Real.sqrt_le_sqrt htot
            _ = _ := Real.sqrt_sq (by positivity)
        -- Apply dyadic_bilinear_large_sieve over dyadic blocks 2^r > L₀ / 2
        refine (sum_over_dyadic_blocks hQ hL₀ _ fun c => by
          refine mul_nonneg (by positivity) ?_
          split_ifs
          · exact le_rfl
          · exact Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)).trans ?_
        calc ∑ r ∈ (Finset.range (Nat.log 2 Q + 1)).filter (fun r => L₀ < 2 * 2 ^ r),
              ∑ c ∈ (gPrimaryBall (2 * 2 ^ r)).filter (fun c => 2 ^ r < gnorm c),
                (1 / (gPhi c : ℝ)) *
                  (if hc : c = 0 then 0 else
                    letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                    ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter gIsPrimitive,
                      ‖∑ m' ∈ sM, α (primary (g * m')) * gCharEval χ m'‖ *
                      ‖∑ k' ∈ sK, β (primary (h * k')) * gCharEval χ k'‖)
            ≤ ∑ _r ∈ (Finset.range (Nat.log 2 Q + 1)).filter (fun r => L₀ < 2 * 2 ^ r),
                (7000 * (4 * (Q : ℝ) + 2 * Real.sqrt (Mj : ℝ) + 2 * Real.sqrt (Kj : ℝ) +
                    2 * Real.sqrt ((Mj : ℝ) * (Kj : ℝ)) / (L₀ : ℝ)) *
                  (C_α * (gTau g : ℝ) * Real.sqrt (Mj : ℝ) * (20 * L) ^ 2) *
                  (5 * C_β * L * Real.sqrt (Kj : ℝ))) := by
              refine Finset.sum_le_sum fun r hr => ?_
              have h2r_le : 2 ^ r ≤ Q := (Nat.pow_le_pow_right (by norm_num)
                (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 hr).1))).trans
                (Nat.pow_log_le_self 2 (by omega : Q ≠ 0))
              have h2r_gt : L₀ < 2 * 2 ^ r := (Finset.mem_filter.1 hr).2
              have h2r_pos : (0 : ℝ) < ((2 ^ r : ℕ) : ℝ) := by positivity
              have hls := dyadic_bilinear_large_sieve (2 ^ r) Mj Kj
                (Nat.one_le_pow r 2 (by norm_num)) hMj1 hKj1 sM sK hsM_le hsK_le
                (fun m' => α (primary (g * m'))) (fun k' => β (primary (h * k')))
              have hfac : (7000 / ((2 ^ r : ℕ) : ℝ)) *
                  Real.sqrt (((2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Mj : ℝ)) * ((2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Kj : ℝ))) ≤
                  7000 * (4 * (Q : ℝ) + 2 * Real.sqrt (Mj : ℝ) + 2 * Real.sqrt (Kj : ℝ) +
                    2 * Real.sqrt ((Mj : ℝ) * (Kj : ℝ)) / (L₀ : ℝ)) := by
                rw [Real.sqrt_mul (by positivity)]
                have hsq1 : Real.sqrt ((2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Mj : ℝ)) ≤
                    2 * ((2 ^ r : ℕ) : ℝ) + Real.sqrt (Mj : ℝ) := by
                  have hsq : (2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Mj : ℝ) ≤ (2 * ((2 ^ r : ℕ) : ℝ) + Real.sqrt (Mj : ℝ)) ^ 2 := by
                    have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) Mj)
                    nlinarith only [this, h2r_pos, Real.sqrt_nonneg (Mj : ℝ)]
                  calc _ ≤ Real.sqrt ((2 * ((2 ^ r : ℕ) : ℝ) + Real.sqrt (Mj : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
                    _ = _ := Real.sqrt_sq (by positivity)
                have hsq2 : Real.sqrt ((2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Kj : ℝ)) ≤
                    2 * ((2 ^ r : ℕ) : ℝ) + Real.sqrt (Kj : ℝ) := by
                  have hsq : (2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Kj : ℝ) ≤ (2 * ((2 ^ r : ℕ) : ℝ) + Real.sqrt (Kj : ℝ)) ^ 2 := by
                    have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) Kj)
                    nlinarith only [this, h2r_pos, Real.sqrt_nonneg (Kj : ℝ)]
                  calc _ ≤ Real.sqrt ((2 * ((2 ^ r : ℕ) : ℝ) + Real.sqrt (Kj : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
                    _ = _ := Real.sqrt_sq (by positivity)
                have h2rQ : ((2 ^ r : ℕ) : ℝ) ≤ (Q : ℝ) := by exact_mod_cast h2r_le
                have hinv : 1 / ((2 ^ r : ℕ) : ℝ) ≤ 2 / (L₀ : ℝ) := by
                  rw [div_le_div_iff₀ h2r_pos hL₀pos, one_mul]
                  have : (L₀ : ℝ) ≤ 2 * ((2 ^ r : ℕ) : ℝ) := by exact_mod_cast h2r_gt.le
                  linarith only [this]
                calc (7000 / ((2 ^ r : ℕ) : ℝ)) *
                      (Real.sqrt ((2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Mj : ℝ)) *
                       Real.sqrt ((2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Kj : ℝ)))
                    ≤ (7000 / ((2 ^ r : ℕ) : ℝ)) *
                        ((2 * ((2 ^ r : ℕ) : ℝ) + Real.sqrt (Mj : ℝ)) *
                         (2 * ((2 ^ r : ℕ) : ℝ) + Real.sqrt (Kj : ℝ))) :=
                      mul_le_mul_of_nonneg_left
                        (mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (by positivity)) (by positivity)
                  _ = 7000 * (4 * ((2 ^ r : ℕ) : ℝ) + 2 * Real.sqrt (Mj : ℝ) + 2 * Real.sqrt (Kj : ℝ) +
                        (Real.sqrt (Mj : ℝ) * Real.sqrt (Kj : ℝ)) * (1 / ((2 ^ r : ℕ) : ℝ))) := by
                      field_simp [h2r_pos.ne']; ring
                  _ ≤ 7000 * (4 * (Q : ℝ) + 2 * Real.sqrt (Mj : ℝ) + 2 * Real.sqrt (Kj : ℝ) +
                        Real.sqrt ((Mj : ℝ) * (Kj : ℝ)) * (2 / (L₀ : ℝ))) := by
                      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
                      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
                      have hm1 : 4 * ((2 ^ r : ℕ) : ℝ) ≤ 4 * (Q : ℝ) := by linarith only [h2rQ]
                      have hm2 := mul_le_mul_of_nonneg_left hinv
                        (mul_nonneg (Real.sqrt_nonneg (Mj : ℝ)) (Real.sqrt_nonneg (Kj : ℝ)))
                      linarith only [hm1, hm2]
                  _ = 7000 * (4 * (Q : ℝ) + 2 * Real.sqrt (Mj : ℝ) + 2 * Real.sqrt (Kj : ℝ) +
                        2 * Real.sqrt ((Mj : ℝ) * (Kj : ℝ)) / (L₀ : ℝ)) := by ring
              calc _ ≤ (7000 / ((2 ^ r : ℕ) : ℝ)) *
                      Real.sqrt (((2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Mj : ℝ)) * ((2 * ((2 ^ r : ℕ) : ℝ)) ^ 2 + (Kj : ℝ))) *
                      Real.sqrt (∑ m' ∈ sM, ‖α (primary (g * m'))‖ ^ 2) *
                      Real.sqrt (∑ k' ∈ sK, ‖β (primary (h * k'))‖ ^ 2) := hls
                _ ≤ _ := by gcongr
          _ = (((Finset.range (Nat.log 2 Q + 1)).filter (fun r => L₀ < 2 * 2 ^ r)).card : ℝ) *
                (7000 * (4 * (Q : ℝ) + 2 * Real.sqrt (Mj : ℝ) + 2 * Real.sqrt (Kj : ℝ) +
                    2 * Real.sqrt ((Mj : ℝ) * (Kj : ℝ)) / (L₀ : ℝ)) *
                  (C_α * (gTau g : ℝ) * Real.sqrt (Mj : ℝ) * (20 * L) ^ 2) *
                  (5 * C_β * L * Real.sqrt (Kj : ℝ))) := by simp
          _ ≤ (2 * L) * (7000 * (4 * (Q : ℝ) + 2 * Real.sqrt (Mj : ℝ) + 2 * Real.sqrt (Kj : ℝ) +
                    2 * Real.sqrt ((Mj : ℝ) * (Kj : ℝ)) / (L₀ : ℝ)) *
                  (C_α * (gTau g : ℝ) * Real.sqrt (Mj : ℝ) * (20 * L) ^ 2) *
                  (5 * C_β * L * Real.sqrt (Kj : ℝ))) :=
              mul_le_mul_of_nonneg_right hdyad_cnt (by positivity)
          _ ≤ (10 ^ 8 : ℝ) * C_α * C_β * (20 * L) ^ 4 * (gTau g : ℝ) *
                ((Q : ℝ) * Real.sqrt (Y : ℝ) +
                  Real.sqrt ((Y : ℝ) * ((M_max : ℝ) / (G : ℝ))) +
                  Real.sqrt ((Y : ℝ) * ((K_max : ℝ) / (H : ℝ))) +
                  (Y : ℝ) / (L₀ : ℝ)) := by
              have hsqMK : Real.sqrt (Mj : ℝ) * Real.sqrt (Kj : ℝ) ≤ Real.sqrt (Y : ℝ) := by
                rw [← Real.sqrt_mul (Nat.cast_nonneg _)]; exact Real.sqrt_le_sqrt hMjKj_le_Y
              have hM_le : Real.sqrt (Mj : ℝ) ≤ Real.sqrt ((M_max : ℝ) / (G : ℝ)) := Real.sqrt_le_sqrt hMj_le_MG
              have hK_le : Real.sqrt (Kj : ℝ) ≤ Real.sqrt ((K_max : ℝ) / (H : ℝ)) := Real.sqrt_le_sqrt hKj_le_KH
              have h4 : (4 * (Q : ℝ) + 2 * Real.sqrt (Mj : ℝ) + 2 * Real.sqrt (Kj : ℝ) +
                  2 * Real.sqrt ((Mj : ℝ) * (Kj : ℝ)) / (L₀ : ℝ)) *
                  (Real.sqrt (Mj : ℝ) * Real.sqrt (Kj : ℝ)) ≤
                  4 * ((Q : ℝ) * Real.sqrt (Y : ℝ) +
                    Real.sqrt ((Y : ℝ) * ((M_max : ℝ) / (G : ℝ))) +
                    Real.sqrt ((Y : ℝ) * ((K_max : ℝ) / (H : ℝ))) +
                    (Y : ℝ) / (L₀ : ℝ)) := by
                have hA : Real.sqrt (Mj : ℝ) * (Real.sqrt (Mj : ℝ) * Real.sqrt (Kj : ℝ)) ≤
                    Real.sqrt ((Y : ℝ) * ((M_max : ℝ) / (G : ℝ))) := by
                  rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_comm (Real.sqrt (Y : ℝ))]
                  exact mul_le_mul hM_le hsqMK (by positivity) (Real.sqrt_nonneg _)
                have hB : Real.sqrt (Kj : ℝ) * (Real.sqrt (Mj : ℝ) * Real.sqrt (Kj : ℝ)) ≤
                    Real.sqrt ((Y : ℝ) * ((K_max : ℝ) / (H : ℝ))) := by
                  rw [Real.sqrt_mul (Nat.cast_nonneg _), mul_comm (Real.sqrt (Y : ℝ))]
                  exact mul_le_mul hK_le hsqMK (by positivity) (Real.sqrt_nonneg _)
                have hC : (Real.sqrt ((Mj : ℝ) * (Kj : ℝ)) / (L₀ : ℝ)) *
                    (Real.sqrt (Mj : ℝ) * Real.sqrt (Kj : ℝ)) ≤ (Y : ℝ) / (L₀ : ℝ) := by
                  rw [← Real.sqrt_mul (Nat.cast_nonneg _), div_mul_eq_mul_div,
                    Real.mul_self_sqrt (by positivity)]
                  exact div_le_div_of_nonneg_right hMjKj_le_Y hL₀pos.le
                have hC2 : (2 * Real.sqrt ((Mj : ℝ) * (Kj : ℝ)) / (L₀ : ℝ)) *
                    (Real.sqrt (Mj : ℝ) * Real.sqrt (Kj : ℝ)) ≤ 2 * ((Y : ℝ) / (L₀ : ℝ)) := by
                  rw [mul_div_assoc]; linarith only [hC]
                have hQ1 : (Q : ℝ) * (Real.sqrt (Mj : ℝ) * Real.sqrt (Kj : ℝ)) ≤ (Q : ℝ) * Real.sqrt (Y : ℝ) :=
                  mul_le_mul_of_nonneg_left hsqMK hQpos.le
                have hnn : 0 ≤ Real.sqrt ((Y : ℝ) * ((M_max : ℝ) / (G : ℝ))) +
                    Real.sqrt ((Y : ℝ) * ((K_max : ℝ) / (H : ℝ))) + (Y : ℝ) / (L₀ : ℝ) := by positivity
                nlinarith only [hA, hB, hC2, hQ1, hnn, hQpos, Real.sqrt_nonneg (Y : ℝ)]
              have hcoeff : 4 * (2 * L * 7000 * (C_α * (gTau g : ℝ) * (20 * L) ^ 2) * (5 * C_β * L)) ≤
                  (10 ^ 8 : ℝ) * C_α * C_β * (20 * L) ^ 4 * (gTau g : ℝ) := by
                have hL2 : L ^ 2 ≤ (20 * L) ^ 2 := by nlinarith only [hL1]
                calc 4 * (2 * L * 7000 * (C_α * (gTau g : ℝ) * (20 * L) ^ 2) * (5 * C_β * L))
                    = 280000 * C_α * C_β * (L ^ 2 * (20 * L) ^ 2) * (gTau g : ℝ) := by ring
                  _ ≤ 280000 * C_α * C_β * ((20 * L) ^ 2 * (20 * L) ^ 2) * (gTau g : ℝ) := by gcongr
                  _ = 280000 * C_α * C_β * (20 * L) ^ 4 * (gTau g : ℝ) := by ring
                  _ ≤ (10 ^ 8 : ℝ) * C_α * C_β * (20 * L) ^ 4 * (gTau g : ℝ) := by
                      have hnn : 0 ≤ C_α * C_β * (20 * L) ^ 4 * (gTau g : ℝ) := by positivity
                      nlinarith only [hnn]
              calc (2 * L) * (7000 * (4 * (Q : ℝ) + 2 * Real.sqrt (Mj : ℝ) + 2 * Real.sqrt (Kj : ℝ) +
                      2 * Real.sqrt ((Mj : ℝ) * (Kj : ℝ)) / (L₀ : ℝ)) *
                    (C_α * (gTau g : ℝ) * Real.sqrt (Mj : ℝ) * (20 * L) ^ 2) *
                    (5 * C_β * L * Real.sqrt (Kj : ℝ)))
                  = (2 * L * 7000 * (C_α * (gTau g : ℝ) * (20 * L) ^ 2) * (5 * C_β * L)) *
                      ((4 * (Q : ℝ) + 2 * Real.sqrt (Mj : ℝ) + 2 * Real.sqrt (Kj : ℝ) +
                        2 * Real.sqrt ((Mj : ℝ) * (Kj : ℝ)) / (L₀ : ℝ)) *
                       (Real.sqrt (Mj : ℝ) * Real.sqrt (Kj : ℝ))) := by ring
                _ ≤ (2 * L * 7000 * (C_α * (gTau g : ℝ) * (20 * L) ^ 2) * (5 * C_β * L)) *
                      (4 * ((Q : ℝ) * Real.sqrt (Y : ℝ) +
                        Real.sqrt ((Y : ℝ) * ((M_max : ℝ) / (G : ℝ))) +
                        Real.sqrt ((Y : ℝ) * ((K_max : ℝ) / (H : ℝ))) +
                        (Y : ℝ) / (L₀ : ℝ))) :=
                    mul_le_mul_of_nonneg_left h4 (by positivity)
                _ = (4 * (2 * L * 7000 * (C_α * (gTau g : ℝ) * (20 * L) ^ 2) * (5 * C_β * L))) * _ := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (by positivity)
    -- Combine hphi_lcm and sum over j < J
    have hphi_lcm : (1 : ℝ) / (gPhi (gPrimaryLcm g h) : ℝ) ≤
        ((gTau g : ℝ) / Real.sqrt (G : ℝ)) * ((gTau h : ℝ) / Real.sqrt (H : ℝ)) := by
      have h1 : (1 : ℝ) / (gPhi (gPrimaryLcm g h) : ℝ) ≤ 1 / Real.sqrt ((gPhi g : ℝ) * (gPhi h : ℝ)) :=
        div_le_div_of_nonneg_left zero_le_one
          (Real.sqrt_pos.2 (mul_pos (by exact_mod_cast gPhi_pos hg0) (by exact_mod_cast gPhi_pos hh0)))
          (sqrt_gPhi_mul_le_gPhi_gPrimaryLcm hg0 hh0)
      rw [Real.sqrt_mul (Nat.cast_nonneg _), ← one_div_mul_one_div] at h1
      exact h1.trans (mul_le_mul (inv_sqrt_gPhi_le hg0) (inv_sqrt_gPhi_le hh0) (by positivity) (by positivity))
    have hGH_div :
        ((1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ))) *
          ((Q : ℝ) * Real.sqrt (Y : ℝ) +
            Real.sqrt ((Y : ℝ) * ((M_max : ℝ) / (G : ℝ))) +
            Real.sqrt ((Y : ℝ) * ((K_max : ℝ) / (H : ℝ))) +
            (Y : ℝ) / (L₀ : ℝ)) ≤
        ((1 / (G : ℝ)) * (1 / (H : ℝ))) *
          ((Q : ℝ) * Real.sqrt (X : ℝ) + Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
            Real.sqrt ((X : ℝ) * (K_max : ℝ)) + (X : ℝ) / (L₀ : ℝ)) := by
      have hsqY : Real.sqrt (Y : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.sqrt (G : ℝ) * Real.sqrt (H : ℝ)) := by
        calc Real.sqrt (Y : ℝ) ≤ Real.sqrt ((X : ℝ) / ((G : ℝ) * (H : ℝ))) := Real.sqrt_le_sqrt hY_le_div
          _ = Real.sqrt (X : ℝ) / (Real.sqrt (G : ℝ) * Real.sqrt (H : ℝ)) := by
              rw [Real.sqrt_div hXpos.le, Real.sqrt_mul hGpos.le]
      have h1G : (1 : ℝ) / Real.sqrt (G : ℝ) ≤ 1 := div_le_one_of_le₀ (Real.one_le_sqrt.2 hG1) (Real.sqrt_nonneg _)
      have h1H : (1 : ℝ) / Real.sqrt (H : ℝ) ≤ 1 := div_le_one_of_le₀ (Real.one_le_sqrt.2 hH1) (Real.sqrt_nonneg _)
      have ht1 : (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * ((Q : ℝ) * Real.sqrt (Y : ℝ)) ≤
          (1 / (G : ℝ)) * (1 / (H : ℝ)) * ((Q : ℝ) * Real.sqrt (X : ℝ)) := by
        calc _ ≤ (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
              ((Q : ℝ) * (Real.sqrt (X : ℝ) / (Real.sqrt (G : ℝ) * Real.sqrt (H : ℝ)))) := by gcongr
          _ = (1 / (Real.sqrt (G : ℝ) * Real.sqrt (G : ℝ))) * (1 / (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ))) *
                ((Q : ℝ) * Real.sqrt (X : ℝ)) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hGpos.le, Real.mul_self_sqrt hHpos.le]
      have ht2 : (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * Real.sqrt ((Y : ℝ) * ((M_max : ℝ) / (G : ℝ))) ≤
          (1 / (G : ℝ)) * (1 / (H : ℝ)) * Real.sqrt ((X : ℝ) * (M_max : ℝ)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _)]
        calc (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
              (Real.sqrt (Y : ℝ) * (Real.sqrt (M_max : ℝ) / Real.sqrt (G : ℝ)))
            ≤ (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
                ((Real.sqrt (X : ℝ) / (Real.sqrt (G : ℝ) * Real.sqrt (H : ℝ))) *
                 (Real.sqrt (M_max : ℝ) / Real.sqrt (G : ℝ))) := by gcongr
          _ = (1 / Real.sqrt (G : ℝ)) * (1 / (Real.sqrt (G : ℝ) * Real.sqrt (G : ℝ))) *
                (1 / (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ))) * (Real.sqrt (X : ℝ) * Real.sqrt (M_max : ℝ)) := by ring
          _ = (1 / Real.sqrt (G : ℝ)) * ((1 / (G : ℝ)) * (1 / (H : ℝ)) * Real.sqrt ((X : ℝ) * (M_max : ℝ))) := by
              rw [Real.mul_self_sqrt hGpos.le, Real.mul_self_sqrt hHpos.le, ← Real.sqrt_mul hXpos.le]; ring
          _ ≤ 1 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) * Real.sqrt ((X : ℝ) * (M_max : ℝ))) :=
              mul_le_mul_of_nonneg_right h1G (by positivity)
          _ = _ := one_mul _
      have ht3 : (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * Real.sqrt ((Y : ℝ) * ((K_max : ℝ) / (H : ℝ))) ≤
          (1 / (G : ℝ)) * (1 / (H : ℝ)) * Real.sqrt ((X : ℝ) * (K_max : ℝ)) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_div (Nat.cast_nonneg _)]
        calc (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
              (Real.sqrt (Y : ℝ) * (Real.sqrt (K_max : ℝ) / Real.sqrt (H : ℝ)))
            ≤ (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) *
                ((Real.sqrt (X : ℝ) / (Real.sqrt (G : ℝ) * Real.sqrt (H : ℝ))) *
                 (Real.sqrt (K_max : ℝ) / Real.sqrt (H : ℝ))) := by gcongr
          _ = (1 / Real.sqrt (H : ℝ)) * (1 / (Real.sqrt (G : ℝ) * Real.sqrt (G : ℝ))) *
                (1 / (Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ))) * (Real.sqrt (X : ℝ) * Real.sqrt (K_max : ℝ)) := by ring
          _ = (1 / Real.sqrt (H : ℝ)) * ((1 / (G : ℝ)) * (1 / (H : ℝ)) * Real.sqrt ((X : ℝ) * (K_max : ℝ))) := by
              rw [Real.mul_self_sqrt hGpos.le, Real.mul_self_sqrt hHpos.le, ← Real.sqrt_mul hXpos.le]; ring
          _ ≤ 1 * ((1 / (G : ℝ)) * (1 / (H : ℝ)) * Real.sqrt ((X : ℝ) * (K_max : ℝ))) :=
              mul_le_mul_of_nonneg_right h1H (by positivity)
          _ = _ := one_mul _
      have ht4 : (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * ((Y : ℝ) / (L₀ : ℝ)) ≤
          (1 / (G : ℝ)) * (1 / (H : ℝ)) * ((X : ℝ) / (L₀ : ℝ)) := by
        calc (1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ)) * ((Y : ℝ) / (L₀ : ℝ))
            ≤ (1 * 1) * (((X : ℝ) / ((G : ℝ) * (H : ℝ))) / (L₀ : ℝ)) :=
              mul_le_mul (mul_le_mul h1G h1H (by positivity) zero_le_one)
                (div_le_div_of_nonneg_right hY_le_div hL₀pos.le) (by positivity) (by norm_num)
          _ = (1 / (G : ℝ)) * (1 / (H : ℝ)) * ((X : ℝ) / (L₀ : ℝ)) := by ring
      linarith only [ht1, ht2, ht3, ht4]
    have hsum_j :
        ∑ c ∈ (gPrimaryBall Q).filter (fun c => L₀ < gnorm c),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ∑ j ∈ Finset.range J,
                  ‖∑ m' ∈ gBoxM M_max G R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max H Y R j, β (primary (h * k')) * gCharEval χ k'‖) ≤
        (J : ℝ) * ((10 ^ 8 : ℝ) * C_α * C_β * (20 * L) ^ 4 * (gTau g : ℝ) *
          ((Q : ℝ) * Real.sqrt (Y : ℝ) +
            Real.sqrt ((Y : ℝ) * ((M_max : ℝ) / (G : ℝ))) +
            Real.sqrt ((Y : ℝ) * ((K_max : ℝ) / (H : ℝ))) +
            (Y : ℝ) / (L₀ : ℝ))) := by
      refine hswap_j.trans ((Finset.sum_le_sum hper_j).trans_eq ?_)
      simp
    calc _ ≤ (((gTau g : ℝ) / Real.sqrt (G : ℝ)) * ((gTau h : ℝ) / Real.sqrt (H : ℝ))) *
              ((J : ℝ) * ((10 ^ 8 : ℝ) * C_α * C_β * (20 * L) ^ 4 * (gTau g : ℝ) *
                ((Q : ℝ) * Real.sqrt (Y : ℝ) +
                  Real.sqrt ((Y : ℝ) * ((M_max : ℝ) / (G : ℝ))) +
                  Real.sqrt ((Y : ℝ) * ((K_max : ℝ) / (H : ℝ))) +
                  (Y : ℝ) / (L₀ : ℝ)))) :=
          mul_le_mul hphi_lcm hsum_j
            (Finset.sum_nonneg fun c _ => mul_nonneg (by positivity) (by
              split_ifs
              · exact le_rfl
              · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
            (by positivity)
      _ = ((10 ^ 8 : ℝ) * C_α * C_β * (J : ℝ) * (20 * L) ^ 4 * ((gTau g : ℝ) ^ 2 * (gTau h : ℝ))) *
            (((1 / Real.sqrt (G : ℝ)) * (1 / Real.sqrt (H : ℝ))) *
              ((Q : ℝ) * Real.sqrt (Y : ℝ) +
                Real.sqrt ((Y : ℝ) * ((M_max : ℝ) / (G : ℝ))) +
                Real.sqrt ((Y : ℝ) * ((K_max : ℝ) / (H : ℝ))) +
                (Y : ℝ) / (L₀ : ℝ))) := by ring
      _ ≤ ((10 ^ 8 : ℝ) * C_α * C_β * (J : ℝ) * (20 * L) ^ 4 * ((gTau g : ℝ) ^ 2 * (gTau h : ℝ))) *
            (((1 / (G : ℝ)) * (1 / (H : ℝ))) *
              ((Q : ℝ) * Real.sqrt (X : ℝ) + Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
                Real.sqrt ((X : ℝ) * (K_max : ℝ)) + (X : ℝ) / (L₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left hGH_div (by positivity)
      _ = _ := by ring
  -- Sum over g, h ∈ gPrimaryBall Q
  have hsum_g0 : ∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ≤ (20 * L) ^ 4 := by
    have h := sum_gTau_pow_div_gnorm_le 2 hQ
    have h4 : (2 ^ 2 : ℕ) = 4 := by norm_num
    rw [h4] at h
    exact h.trans (pow_le_pow_left₀ hlogQ_nn (by linarith only [hlogQ_le]) 4)
  have hsum_h0 : ∑ h ∈ gPrimaryBall Q, (gTau h : ℝ) / (gnorm h : ℝ) ≤ (20 * L) ^ 2 := by
    have h := sum_gTau_pow_div_gnorm_le 1 hQ
    simp only [pow_one] at h
    exact h.trans (pow_le_pow_left₀ hlogQ_nn (by linarith only [hlogQ_le]) 2)
  calc ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q, _
      ≤ ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
          ((10 ^ 8 : ℝ) * C_α * C_β * (J : ℝ) * (20 * L) ^ 4) *
            ((gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) * ((gTau h : ℝ) / (gnorm h : ℝ)) *
            ((Q : ℝ) * Real.sqrt (X : ℝ) + Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
              Real.sqrt ((X : ℝ) * (K_max : ℝ)) + (X : ℝ) / (L₀ : ℝ)) :=
        Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun h hh => hper_gh g hg h hh
    _ = ((10 ^ 8 : ℝ) * C_α * C_β * (J : ℝ) * (20 * L) ^ 4) *
          ((∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) *
           (∑ h ∈ gPrimaryBall Q, (gTau h : ℝ) / (gnorm h : ℝ))) *
          ((Q : ℝ) * Real.sqrt (X : ℝ) + Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
            Real.sqrt ((X : ℝ) * (K_max : ℝ)) + (X : ℝ) / (L₀ : ℝ)) := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ ((10 ^ 8 : ℝ) * C_α * C_β * (J : ℝ) * (20 * L) ^ 4) * ((20 * L) ^ 4 * (20 * L) ^ 2) *
          ((Q : ℝ) * Real.sqrt (X : ℝ) + Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
            Real.sqrt ((X : ℝ) * (K_max : ℝ)) + (X : ℝ) / (L₀ : ℝ)) := by
        have hmul := mul_le_mul hsum_g0 hsum_h0 (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        gcongr
    _ = _ := by ring

/-- Piece 3: Separated boxes over small conductors `1 < gnorm c ≤ L₀`. -/
lemma separated_small_cond_bound {X Q L₀ M_max K_max : ℕ} (hX : 2 ≤ X) (hQ : 1 ≤ Q) (hQX : Q ≤ X)
    {δ E C_α C_β C_sw Δ : ℝ} (hCα : 1 ≤ C_α) (hCβ : 1 ≤ C_β) (hCsw : 1 ≤ C_sw) (hΔ : 0 < Δ)
    {α β : ZInt → ℂ}
    (hα : ∀ m ∈ gPrimaryBall M_max, ‖α m‖ ≤ C_α * (gTau m : ℝ))
    (hsw : ∀ T : ℕ, T ≤ K_max → ∀ c : ZInt, IsPrimary c → 1 < gnorm c → gnorm c ≤ L₀ →
      ∀ χ : GaussianChar c, gIsPrimitive χ → IsEvenChar χ → χ ≠ 1 →
        ‖∑ k ∈ gPrimaryBall T, β k * gCharEval χ k‖ ≤
          C_sw * (T : ℝ) / (Real.log (X : ℝ)) ^ E + C_sw * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1))
    (hmult : ∀ h : ZInt, IsPrimary h → 2 ≤ gnorm h → ∀ T : ℕ, T ≤ K_max →
      ∀ c : ZInt, IsPrimary c → 1 < gnorm c → gnorm c ≤ L₀ →
      ∀ χ : GaussianChar c, gIsPrimitive χ → IsEvenChar χ → χ ≠ 1 →
        ‖∑ k' ∈ gPrimaryBall (T / gnorm h), β (primary (h * k')) * gCharEval χ k'‖ ≤
          C_β * (Real.log (X : ℝ) + 1) ^ 2)
    (J : ℕ) :
    let R := 1 + Δ
    let L := Real.log (X : ℝ) + 1
    ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
      (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
        ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ∑ j ∈ Finset.range J,
                  ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j,
                      β (primary (h * k')) * gCharEval χ k'‖) ≤
      20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 8 *
        (C_sw * ((X : ℝ) / (Real.log (X : ℝ)) ^ E + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L) +
         C_β * (M_max : ℝ)) := by
  intro R L
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  have hL1 : (1 : ℝ) ≤ L := by dsimp only [L]; linarith only [Real.log_nonneg hX1]
  have hR0 : 0 < R := by dsimp only [R]; linarith only [hΔ]
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogQ_nn : 0 ≤ 20 * (Real.log (Q : ℝ) + 1) := by
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    linarith only [Real.log_nonneg hQ1]
  have hlogQ_le : Real.log (Q : ℝ) + 1 ≤ L := by
    dsimp only [L]; linarith only [Real.log_le_log hQpos (by exact_mod_cast hQX : (Q : ℝ) ≤ (X : ℝ))]
  have hcard_c : (((gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀)).card : ℝ) ≤ 20 * (L₀ : ℝ) := by
    have hsub : (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀) ⊆ gPrimaryBall L₀ := fun c hc =>
      mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 (Finset.mem_filter.1 hc).1).1, (Finset.mem_filter.1 hc).2.2⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ ((gPrimaryBall L₀).card : ℝ)).trans
      (card_gPrimaryBall_le_20 L₀)
  -- Uniform L^1 bound on S_α(g, j, χ)
  have hL1_α : ∀ (g : ZInt), IsPrimary g → ∀ (j : ℕ) {c : ZInt} (hc0 : c ≠ 0) (χ : GaussianChar c)
      (hY_X : ∀ m' ∈ gBoxM M_max (gnorm g) R j, gnorm m' ≤ X),
      ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ ≤
        C_α * (gTau g : ℝ) * (min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1))) * (20 * L) ^ 2 := by
    intro g hgp j c hc0 χ _
    have hg0 := isPrimary_ne_zero hgp
    have hGpos : (0 : ℝ) < (gnorm g : ℝ) := by exact_mod_cast (gnorm_pos_iff g).2 hg0
    let sM := gBoxM M_max (gnorm g) R j
    by_cases hemp : sM = ∅
    · dsimp only [sM] at hemp; rw [hemp]; simp; positivity
    · let Mj := min (M_max / gnorm g) ⌊R ^ (j + 1)⌋₊
      have hsM_le : ∀ m' ∈ sM, gnorm m' ≤ Mj := fun m' hm' =>
        le_min (mem_gPrimaryBall.1 (Finset.mem_filter.1 hm').1).2
          (Nat.le_floor (Finset.mem_filter.1 hm').2.2.le)
      have hMj1 : 1 ≤ Mj := by
        rcases Finset.nonempty_iff_ne_empty.2 hemp with ⟨m0, hm0⟩
        exact (Nat.succ_le_of_lt ((gnorm_pos_iff m0).2 (isPrimary_ne_zero (mem_gPrimaryBall.1 (Finset.mem_filter.1 hm0).1).1))).trans
          (hsM_le m0 hm0)
      have hMj_le : (Mj : ℝ) ≤ min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) := by
        refine le_min ?_ ?_
        · have h1 : (Mj : ℝ) ≤ ((M_max / gnorm g : ℕ) : ℝ) := by exact_mod_cast min_le_left _ _
          have h2 : ((M_max / gnorm g : ℕ) : ℝ) ≤ (M_max : ℝ) / (gnorm g : ℝ) := by
            rw [le_div_iff₀ hGpos]; exact_mod_cast Nat.div_mul_le_self M_max (gnorm g)
          exact h1.trans h2
        · exact (by exact_mod_cast min_le_right _ _ : (Mj : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
      -- Bound ∑_{m' ∈ sM} gTau m' ≤ Mj * (20 * L)^2 (using Mj ≤ X or direct sum_gTau_pow_le 1)
      have hsum_tau : ∑ m' ∈ sM, (gTau m' : ℝ) ≤ (Mj : ℝ) * (20 * L) ^ 2 := by
        by_cases hMjX : Mj ≤ X
        · have h1 : ∑ m' ∈ sM, (gTau m' : ℝ) ≤ ∑ m' ∈ gPrimaryBall Mj, (gTau m' : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.cast_nonneg _
            intro m' hm'; exact mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 (Finset.mem_filter.1 hm').1).1, hsM_le m' hm'⟩
          have h2 := sum_gTau_pow_le 1 hMj1
          simp only [pow_one] at h2
          have hlogMj : Real.log (Mj : ℝ) + 1 ≤ L := by
            dsimp only [L]
            have hMjpos : (0 : ℝ) < (Mj : ℝ) := by exact_mod_cast hMj1
            linarith only [Real.log_le_log hMjpos (by exact_mod_cast hMjX : (Mj : ℝ) ≤ (X : ℝ))]
          have hMj_nn : 0 ≤ 20 * (Real.log (Mj : ℝ) + 1) := by
            have h1' : (1 : ℝ) ≤ (Mj : ℝ) := by exact_mod_cast hMj1
            linarith only [Real.log_nonneg h1']
          exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hMj_nn (by linarith only [hlogMj]) 2) (Nat.cast_nonneg _)))
        · -- When Mj > X, bound via gnorm m' ≤ X from hY_X
          have h1 : ∑ m' ∈ sM, (gTau m' : ℝ) ≤ ∑ m' ∈ gPrimaryBall (min Mj X), (gTau m' : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.cast_nonneg _
            intro m' hm'
            exact mem_gPrimaryBall.2 ⟨(mem_gPrimaryBall.1 (Finset.mem_filter.1 hm').1).1,
              le_min (hsM_le m' hm') (‹∀ m' ∈ gBoxM M_max (gnorm g) R j, gnorm m' ≤ X› m' hm')⟩
          have hmin1 : 1 ≤ min Mj X := le_min hMj1 (by omega)
          have h2 := sum_gTau_pow_le 1 hmin1
          simp only [pow_one] at h2
          have hlogm : Real.log ((min Mj X : ℕ) : ℝ) + 1 ≤ L := by
            dsimp only [L]
            have hpos : (0 : ℝ) < ((min Mj X : ℕ) : ℝ) := by exact_mod_cast hmin1
            linarith only [Real.log_le_log hpos (by exact_mod_cast min_le_right Mj X : ((min Mj X : ℕ) : ℝ) ≤ (X : ℝ))]
          have hmin_nn : 0 ≤ 20 * (Real.log ((min Mj X : ℕ) : ℝ) + 1) := by
            have h1' : (1 : ℝ) ≤ ((min Mj X : ℕ) : ℝ) := by exact_mod_cast hmin1
            linarith only [Real.log_nonneg h1']
          have hleMj : ((min Mj X : ℕ) : ℝ) ≤ (Mj : ℝ) := by exact_mod_cast min_le_left Mj X
          calc ∑ m' ∈ sM, (gTau m' : ℝ)
              ≤ ((min Mj X : ℕ) : ℝ) * (20 * (Real.log ((min Mj X : ℕ) : ℝ) + 1)) ^ 2 := h1.trans h2
            _ ≤ (Mj : ℝ) * (20 * L) ^ 2 :=
                mul_le_mul hleMj (pow_le_pow_left₀ hmin_nn (by linarith only [hlogm]) 2) (by positivity) (Nat.cast_nonneg _)
      calc ‖∑ m' ∈ sM, α (primary (g * m')) * gCharEval χ m'‖
          ≤ ∑ m' ∈ sM, ‖α (primary (g * m')) * gCharEval χ m'‖ := norm_sum_le _ _
        _ ≤ ∑ m' ∈ sM, C_α * (gTau g : ℝ) * (gTau m' : ℝ) := by
            refine Finset.sum_le_sum fun m' hm' => ?_
            rcases mem_gPrimaryBall.1 (Finset.mem_filter.1 hm').1 with ⟨hm'p, hm'M⟩
            have hm'0 := isPrimary_ne_zero hm'p
            have hgm_mem : primary (g * m') ∈ gPrimaryBall M_max := by
              refine mem_gPrimaryBall.2 ⟨isPrimary_primary (mul_ne_zero hg0 hm'0), ?_⟩
              rw [gnorm_primary, gnorm_mul]
              exact (Nat.mul_le_mul_left _ hm'M).trans (Nat.mul_div_le M_max (gnorm g))
            rw [norm_mul]
            have hchar : ‖gCharEval χ m'‖ ≤ 1 := norm_gCharEval_le_one hc0 χ m'
            have htau : (gTau (primary (g * m')) : ℝ) ≤ (gTau g : ℝ) * (gTau m' : ℝ) := by
              rw [gTau_primary]; exact_mod_cast gTau_mul_le hg0 hm'0
            calc ‖α (primary (g * m'))‖ * ‖gCharEval χ m'‖
                ≤ ‖α (primary (g * m'))‖ * 1 := mul_le_mul_of_nonneg_left hchar (norm_nonneg _)
              _ = ‖α (primary (g * m'))‖ := mul_one _
              _ ≤ C_α * ((gTau g : ℝ) * (gTau m' : ℝ)) :=
                  (hα _ hgm_mem).trans (mul_le_mul_of_nonneg_left htau (by positivity))
              _ = C_α * (gTau g : ℝ) * (gTau m' : ℝ) := by ring
        _ = C_α * (gTau g : ℝ) * ∑ m' ∈ sM, (gTau m' : ℝ) := by rw [← Finset.mul_sum]
        _ ≤ C_α * (gTau g : ℝ) * ((Mj : ℝ) * (20 * L) ^ 2) :=
            mul_le_mul_of_nonneg_left hsum_tau (by positivity)
        _ = C_α * (gTau g : ℝ) * (Mj : ℝ) * (20 * L) ^ 2 := by ring
        _ ≤ C_α * (gTau g : ℝ) * (min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1))) * (20 * L) ^ 2 := by
            gcongr
  -- Split h = 1 vs h ≠ 1 inside ∑ h ∈ gPrimaryBall Q
  have h1_mem : (1 : ZInt) ∈ gPrimaryBall Q := mem_gPrimaryBall.2 ⟨isPrimary_one, by rw [gnorm_one]; exact hQ⟩
  -- Bound the h = 1 piece
  have hpiece_eq1 :
      ∑ g ∈ gPrimaryBall Q, (1 / (gPhi (gPrimaryLcm g 1) : ℝ)) *
        ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ∑ j ∈ Finset.range J,
                  ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max (gnorm (1 : ZInt)) (X / (gnorm g * gnorm (1 : ZInt))) R j,
                      β (primary (1 * k')) * gCharEval χ k'‖) ≤
      20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 8 *
        (C_sw * ((X : ℝ) / (Real.log (X : ℝ)) ^ E + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L)) := by
    have hper_g : ∀ g ∈ gPrimaryBall Q,
        (1 / (gPhi (gPrimaryLcm g 1) : ℝ)) *
          ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀),
            (1 / (gPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                    (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                  ∑ j ∈ Finset.range J,
                    ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                    ‖∑ k' ∈ gBoxK K_max (gnorm (1 : ZInt)) (X / (gnorm g * gnorm (1 : ZInt))) R j,
                        β (primary (1 * k')) * gCharEval χ k'‖) ≤
        20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 2 * ((gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) *
          (C_sw * ((X : ℝ) / (Real.log (X : ℝ)) ^ E + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L)) := by
      intro g hg
      have hgp := (mem_gPrimaryBall.1 hg).1
      have hg0 := isPrimary_ne_zero hgp
      have hGpos : (0 : ℝ) < (gnorm g : ℝ) := by exact_mod_cast (gnorm_pos_iff g).2 hg0
      have hphi_g : (1 : ℝ) / (gPhi (gPrimaryLcm g 1) : ℝ) ≤ (gTau g : ℝ) / (gnorm g : ℝ) := by
        have h1 : (1 : ℝ) / (gPhi (gPrimaryLcm g 1) : ℝ) ≤ (1 : ℝ) / (gPhi g : ℝ) :=
          div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast gPhi_pos hg0)
            (by exact_mod_cast gPhi_le_of_dvd (gPrimaryLcm_ne_zero hg0 one_ne_zero) (dvd_gPrimaryLcm_left hg0))
        have h2 : (1 : ℝ) / (gPhi g : ℝ) ≤ (gTau g : ℝ) / (gnorm g : ℝ) := by
          rw [div_le_div_iff₀ (by exact_mod_cast gPhi_pos hg0) hGpos, one_mul]
          exact (div_le_iff₀ (by exact_mod_cast gPhi_pos hg0)).1 (gnorm_div_gPhi_le_gTau hg0)
        exact h1.trans h2
      -- Note: when K_j = 0 the inner β sum is 0; when K_j ≥ 1, every m' ∈ sM has gnorm m' ≤ X!
      have hinner_c : ∀ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ∑ j ∈ Finset.range J,
                  ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max (gnorm (1 : ZInt)) (X / (gnorm g * gnorm (1 : ZInt))) R j,
                      β (primary (1 * k')) * gCharEval χ k'‖) ≤
          (J : ℝ) * (C_α * (gTau g : ℝ) * (20 * L) ^ 2 *
            (C_sw * ((X : ℝ) / (gnorm g : ℝ) / (Real.log (X : ℝ)) ^ E +
              ((M_max : ℝ) / (gnorm g : ℝ)) * (X : ℝ) ^ (δ / 2) * L))) := by
        intro c hcF
        rcases Finset.mem_filter.1 hcF with ⟨hcB, hc_gt, hc_le⟩
        have hcp := (mem_gPrimaryBall.1 hcB).1
        have hc0 := isPrimary_ne_zero hcp
        rw [dite_eq_right hc0]
        letI : Fintype (GaussianChar c) := fintypeGaussianChar hc0
        have hcard_χ : (((Finset.univ : Finset (GaussianChar c)).filter
            (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1)).card : ℝ) ≤ (gPhi c : ℝ) := by
          have h1 : ((Finset.univ : Finset (GaussianChar c)).filter
              (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1)).card ≤ Fintype.card (GaussianChar c) :=
            Finset.card_filter_le _ _
          rw [card_gaussianChar hc0] at h1; exact_mod_cast h1
        have hper_χ : ∀ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
              (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
            ∑ j ∈ Finset.range J,
              ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
              ‖∑ k' ∈ gBoxK K_max (gnorm (1 : ZInt)) (X / (gnorm g * gnorm (1 : ZInt))) R j,
                  β (primary (1 * k')) * gCharEval χ k'‖ ≤
            (J : ℝ) * (C_α * (gTau g : ℝ) * (20 * L) ^ 2 *
              (C_sw * ((X : ℝ) / (gnorm g : ℝ) / (Real.log (X : ℝ)) ^ E +
                ((M_max : ℝ) / (gnorm g : ℝ)) * (X : ℝ) ^ (δ / 2) * L))) := by
          intro χ hχ
          rcases (Finset.mem_filter.1 hχ).2 with ⟨hprim, hev, hne1⟩
          calc ∑ j ∈ Finset.range J, _
              ≤ ∑ _j ∈ Finset.range J, (C_α * (gTau g : ℝ) * (20 * L) ^ 2 *
                  (C_sw * ((X : ℝ) / (gnorm g : ℝ) / (Real.log (X : ℝ)) ^ E +
                    ((M_max : ℝ) / (gnorm g : ℝ)) * (X : ℝ) ^ (δ / 2) * L))) := by
                refine Finset.sum_le_sum fun j _ => ?_
                let T := min (K_max / gnorm (1 : ZInt)) ⌊((X / (gnorm g * gnorm (1 : ZInt)) : ℕ) : ℝ) / R ^ (j + 1)⌋₊
                by_cases hT0 : T = 0
                · have hemp : gBoxK K_max (gnorm (1 : ZInt)) (X / (gnorm g * gnorm (1 : ZInt))) R j = ∅ := by
                    change gPrimaryBall T = ∅; rw [hT0]
                    ext k'; simp only [mem_gPrimaryBall, notMem_empty, iff_false]
                    intro ⟨hkp, hk0⟩; have := (gnorm_pos_iff k').2 (isPrimary_ne_zero hkp); omega
                  rw [hemp]; simp; positivity
                · have hT1 : 1 ≤ T := Nat.pos_of_ne_zero hT0
                  have hT_le_K : T ≤ K_max := by
                    have h1 : T ≤ K_max / gnorm (1 : ZInt) := min_le_left _ _
                    rwa [gnorm_one, Nat.div_one] at h1
                  have hT_le_div : (T : ℝ) ≤ ((X : ℝ) / (gnorm g : ℝ)) / R ^ (j + 1) := by
                    have h1 : (T : ℝ) ≤ ((X / (gnorm g * gnorm (1 : ZInt)) : ℕ) : ℝ) / R ^ (j + 1) :=
                      (by exact_mod_cast min_le_right _ _ : (T : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
                    have h2 : ((X / (gnorm g * gnorm (1 : ZInt)) : ℕ) : ℝ) ≤ (X : ℝ) / (gnorm g : ℝ) := by
                      rw [gnorm_one, mul_one, le_div_iff₀ hGpos]; exact_mod_cast Nat.div_mul_le_self X (gnorm g)
                    exact h1.trans (div_le_div_of_nonneg_right h2 (by positivity))
                  have hR_le_X : R ^ (j + 1) ≤ (X : ℝ) := by
                    have h1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT1
                    have h2 := h1.trans hT_le_div
                    rw [le_div_iff₀ (pow_pos hR0 _), one_mul] at h2
                    have h3 : (X : ℝ) / (gnorm g : ℝ) ≤ (X : ℝ) :=
                      div_le_self hXpos.le (by exact_mod_cast (gnorm_pos_iff g).2 hg0)
                    linarith only [h2, h3]
                  have hm_le_X : ∀ m' ∈ gBoxM M_max (gnorm g) R j, gnorm m' ≤ X := fun m' hm' => by
                    have hlt : (gnorm m' : ℝ) < R ^ (j + 1) := (Finset.mem_filter.1 hm').2.2
                    exact_mod_cast hlt.le.trans hR_le_X
                  have hα_bd := hL1_α g hgp j hc0 χ hm_le_X
                  have hβ_eq : ∑ k' ∈ gBoxK K_max (gnorm (1 : ZInt)) (X / (gnorm g * gnorm (1 : ZInt))) R j,
                        β (primary (1 * k')) * gCharEval χ k' =
                      ∑ k' ∈ gPrimaryBall T, β k' * gCharEval χ k' := by
                    refine Finset.sum_congr rfl fun k' hk' => ?_
                    rw [one_mul, primary_eq_self (mem_gPrimaryBall.1 hk').1]
                  rw [hβ_eq]
                  have hβ_bd := hsw T hT_le_K c hcp hc_gt hc_le χ hprim hev hne1
                  have hprod_le : min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) *
                      (C_sw * (T : ℝ) / (Real.log (X : ℝ)) ^ E + C_sw * (X : ℝ) ^ (δ / 2) * L) ≤
                      C_sw * ((X : ℝ) / (gnorm g : ℝ) / (Real.log (X : ℝ)) ^ E +
                        ((M_max : ℝ) / (gnorm g : ℝ)) * (X : ℝ) ^ (δ / 2) * L) := by
                    have h1 : min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) * (C_sw * (T : ℝ) / (Real.log (X : ℝ)) ^ E) ≤
                        C_sw * ((X : ℝ) / (gnorm g : ℝ) / (Real.log (X : ℝ)) ^ E) := by
                      have hRT : R ^ (j + 1) * (T : ℝ) ≤ (X : ℝ) / (gnorm g : ℝ) := by
                        calc R ^ (j + 1) * (T : ℝ) ≤ R ^ (j + 1) * (((X : ℝ) / (gnorm g : ℝ)) / R ^ (j + 1)) :=
                              mul_le_mul_of_nonneg_left hT_le_div (by positivity)
                          _ = (X : ℝ) / (gnorm g : ℝ) := mul_div_cancel₀ _ (pow_pos hR0 _).ne'
                      calc min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) * (C_sw * (T : ℝ) / (Real.log (X : ℝ)) ^ E)
                          ≤ R ^ (j + 1) * (C_sw * (T : ℝ) / (Real.log (X : ℝ)) ^ E) :=
                            mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
                        _ = C_sw * (R ^ (j + 1) * (T : ℝ)) / (Real.log (X : ℝ)) ^ E := by ring
                        _ ≤ C_sw * ((X : ℝ) / (gnorm g : ℝ)) / (Real.log (X : ℝ)) ^ E := by gcongr
                        _ = C_sw * ((X : ℝ) / (gnorm g : ℝ) / (Real.log (X : ℝ)) ^ E) := by ring
                    have h2 : min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) * (C_sw * (X : ℝ) ^ (δ / 2) * L) ≤
                        C_sw * (((M_max : ℝ) / (gnorm g : ℝ)) * (X : ℝ) ^ (δ / 2) * L) := by
                      calc min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) * (C_sw * (X : ℝ) ^ (δ / 2) * L)
                          ≤ ((M_max : ℝ) / (gnorm g : ℝ)) * (C_sw * (X : ℝ) ^ (δ / 2) * L) :=
                            mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
                        _ = _ := by ring
                    linarith only [h1, h2, show min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) *
                        (C_sw * (T : ℝ) / (Real.log (X : ℝ)) ^ E + C_sw * (X : ℝ) ^ (δ / 2) * L) =
                      min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) * (C_sw * (T : ℝ) / (Real.log (X : ℝ)) ^ E) +
                      min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) * (C_sw * (X : ℝ) ^ (δ / 2) * L) by ring]
                  calc ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                        ‖∑ k' ∈ gPrimaryBall T, β k' * gCharEval χ k'‖
                      ≤ (C_α * (gTau g : ℝ) * (min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1))) * (20 * L) ^ 2) *
                          (C_sw * (T : ℝ) / (Real.log (X : ℝ)) ^ E + C_sw * (X : ℝ) ^ (δ / 2) * L) :=
                        mul_le_mul hα_bd hβ_bd (norm_nonneg _) (by positivity)
                    _ = C_α * (gTau g : ℝ) * (20 * L) ^ 2 *
                          (min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) *
                            (C_sw * (T : ℝ) / (Real.log (X : ℝ)) ^ E + C_sw * (X : ℝ) ^ (δ / 2) * L)) := by ring
                    _ ≤ C_α * (gTau g : ℝ) * (20 * L) ^ 2 *
                          (C_sw * ((X : ℝ) / (gnorm g : ℝ) / (Real.log (X : ℝ)) ^ E +
                            ((M_max : ℝ) / (gnorm g : ℝ)) * (X : ℝ) ^ (δ / 2) * L)) :=
                        mul_le_mul_of_nonneg_left hprod_le (by positivity)
            _ = _ := by simp
        have hphi_pos : (0 : ℝ) < (gPhi c : ℝ) := by exact_mod_cast gPhi_pos hc0
        calc (1 / (gPhi c : ℝ)) * ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1), _
            ≤ (1 / (gPhi c : ℝ)) * (((Finset.univ : Finset (GaussianChar c)).filter
                (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1)).card : ℝ) *
                ((J : ℝ) * (C_α * (gTau g : ℝ) * (20 * L) ^ 2 *
                  (C_sw * ((X : ℝ) / (gnorm g : ℝ) / (Real.log (X : ℝ)) ^ E +
                    ((M_max : ℝ) / (gnorm g : ℝ)) * (X : ℝ) ^ (δ / 2) * L)))) := by
              rw [mul_assoc]
              refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hper_χ).trans_eq (by simp)) (by positivity)
          _ ≤ (1 / (gPhi c : ℝ)) * (gPhi c : ℝ) * _ := by gcongr
          _ = _ := by field_simp [hphi_pos.ne']
      have hGge1 : (1 : ℝ) ≤ (gnorm g : ℝ) := by exact_mod_cast (gnorm_pos_iff g).2 hg0
      have hdiv_le : (X : ℝ) / (gnorm g : ℝ) / (Real.log (X : ℝ)) ^ E +
          ((M_max : ℝ) / (gnorm g : ℝ)) * (X : ℝ) ^ (δ / 2) * L ≤
          (X : ℝ) / (Real.log (X : ℝ)) ^ E + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L := by
        have h1 : (X : ℝ) / (gnorm g : ℝ) ≤ (X : ℝ) := div_le_self hXpos.le hGge1
        have h2 : (M_max : ℝ) / (gnorm g : ℝ) ≤ (M_max : ℝ) := div_le_self (Nat.cast_nonneg _) hGge1
        gcongr
      calc (1 / (gPhi (gPrimaryLcm g 1) : ℝ)) * ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀), _
          ≤ ((gTau g : ℝ) / (gnorm g : ℝ)) *
              ((((gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀)).card : ℝ) *
                ((J : ℝ) * (C_α * (gTau g : ℝ) * (20 * L) ^ 2 *
                  (C_sw * ((X : ℝ) / (gnorm g : ℝ) / (Real.log (X : ℝ)) ^ E +
                    ((M_max : ℝ) / (gnorm g : ℝ)) * (X : ℝ) ^ (δ / 2) * L))))) :=
            mul_le_mul hphi_g ((Finset.sum_le_sum hinner_c).trans_eq (by simp))
              (Finset.sum_nonneg fun c _ => mul_nonneg (by positivity) (by
                split_ifs
                · exact le_rfl
                · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
              (by positivity)
        _ ≤ ((gTau g : ℝ) / (gnorm g : ℝ)) *
              ((20 * (L₀ : ℝ)) * ((J : ℝ) * (C_α * (gTau g : ℝ) * (20 * L) ^ 2 *
                (C_sw * ((X : ℝ) / (Real.log (X : ℝ)) ^ E + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L))))) := by
            gcongr
        _ = _ := by ring
    have hsum_g : ∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ) ≤ (20 * L) ^ 4 := by
      have h := sum_gTau_pow_div_gnorm_le 2 hQ
      have h4 : (2 ^ 2 : ℕ) = 4 := by norm_num
      rw [h4] at h
      exact h.trans (pow_le_pow_left₀ hlogQ_nn (by linarith only [hlogQ_le]) 4)
    have hpow : (20 * L) ^ 2 * (20 * L) ^ 4 ≤ (20 * L) ^ 8 := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by linarith only [hL1]) (by norm_num)
    calc ∑ g ∈ gPrimaryBall Q, _
        ≤ ∑ g ∈ gPrimaryBall Q,
            20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 2 * ((gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) *
              (C_sw * ((X : ℝ) / (Real.log (X : ℝ)) ^ E + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L)) :=
          Finset.sum_le_sum hper_g
      _ = 20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 2 *
            (∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) *
            (C_sw * ((X : ℝ) / (Real.log (X : ℝ)) ^ E + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L)) := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ 20 * (L₀ : ℝ) * (J : ℝ) * C_α * ((20 * L) ^ 2 * (20 * L) ^ 4) *
            (C_sw * ((X : ℝ) / (Real.log (X : ℝ)) ^ E + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L)) := by
          have : 20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 2 *
              (∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) ^ 2 / (gnorm g : ℝ)) ≤
              20 * (L₀ : ℝ) * (J : ℝ) * C_α * ((20 * L) ^ 2 * (20 * L) ^ 4) := by
            rw [← mul_assoc (20 * (L₀ : ℝ) * (J : ℝ) * C_α)]
            exact mul_le_mul_of_nonneg_left hsum_g (by positivity)
          exact mul_le_mul_of_nonneg_right this (by positivity)
      _ ≤ _ := by gcongr
  -- Bound the h ≠ 1 piece using 1 / gPhi (gPrimaryLcm g h) ≤ 1 / gPhi h!
  have hpiece_ne1 :
      ∑ g ∈ gPrimaryBall Q, ∑ h ∈ (gPrimaryBall Q).erase 1,
        (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
          ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀),
            (1 / (gPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                    (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                  ∑ j ∈ Finset.range J,
                    ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                    ‖∑ k' ∈ gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j,
                        β (primary (h * k')) * gCharEval χ k'‖) ≤
      20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 8 * (C_β * (M_max : ℝ)) := by
    have hper_gh : ∀ g ∈ gPrimaryBall Q, ∀ h ∈ (gPrimaryBall Q).erase 1,
        (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
          ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀),
            (1 / (gPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                    (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                  ∑ j ∈ Finset.range J,
                    ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                    ‖∑ k' ∈ gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j,
                        β (primary (h * k')) * gCharEval χ k'‖) ≤
        20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 4 * (C_β * (M_max : ℝ)) *
          ((gTau g : ℝ) / (gnorm g : ℝ)) * (1 / (gPhi h : ℝ)) := by
      intro g hg h hh_er
      have hgp := (mem_gPrimaryBall.1 hg).1
      have hhp := (mem_gPrimaryBall.1 (Finset.mem_erase.1 hh_er).2).1
      have hh_ne1 : h ≠ 1 := (Finset.mem_erase.1 hh_er).1
      have hg0 := isPrimary_ne_zero hgp
      have hh0 := isPrimary_ne_zero hhp
      have hh_ge2 : 2 ≤ gnorm h := by
        by_contra hlt; push Not at hlt
        have hgn1 : gnorm h = 1 := le_antisymm (by omega) ((gnorm_pos_iff h).2 hh0)
        exact hh_ne1 (primary_unique hhp isPrimary_one (associated_one_iff_isUnit.2 ((isUnit_iff_gnorm_eq_one h).2 hgn1)))
      have hphi_h : (1 : ℝ) / (gPhi (gPrimaryLcm g h) : ℝ) ≤ (1 : ℝ) / (gPhi h : ℝ) :=
        div_le_div_of_nonneg_left zero_le_one (by exact_mod_cast gPhi_pos hh0)
          (by exact_mod_cast gPhi_le_of_dvd (gPrimaryLcm_ne_zero hg0 hh0) (dvd_gPrimaryLcm_right hh0))
      have hinner_c : ∀ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ∑ j ∈ Finset.range J,
                  ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j,
                      β (primary (h * k')) * gCharEval χ k'‖) ≤
          (J : ℝ) * (C_α * ((gTau g : ℝ) / (gnorm g : ℝ)) * (M_max : ℝ) * (20 * L) ^ 2 * (C_β * L ^ 2)) := by
        intro c hcF
        rcases Finset.mem_filter.1 hcF with ⟨hcB, hc_gt, hc_le⟩
        have hcp := (mem_gPrimaryBall.1 hcB).1
        have hc0 := isPrimary_ne_zero hcp
        rw [dite_eq_right hc0]
        letI : Fintype (GaussianChar c) := fintypeGaussianChar hc0
        have hcard_χ : (((Finset.univ : Finset (GaussianChar c)).filter
            (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1)).card : ℝ) ≤ (gPhi c : ℝ) := by
          have h1 : ((Finset.univ : Finset (GaussianChar c)).filter
              (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1)).card ≤ Fintype.card (GaussianChar c) :=
            Finset.card_filter_le _ _
          rw [card_gaussianChar hc0] at h1; exact_mod_cast h1
        have hper_χ : ∀ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
              (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
            ∑ j ∈ Finset.range J,
              ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
              ‖∑ k' ∈ gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j,
                  β (primary (h * k')) * gCharEval χ k'‖ ≤
            (J : ℝ) * (C_α * ((gTau g : ℝ) / (gnorm g : ℝ)) * (M_max : ℝ) * (20 * L) ^ 2 * (C_β * L ^ 2)) := by
          intro χ hχ
          rcases (Finset.mem_filter.1 hχ).2 with ⟨hprim, hev, hne1⟩
          calc ∑ j ∈ Finset.range J, _
              ≤ ∑ _j ∈ Finset.range J, (C_α * ((gTau g : ℝ) / (gnorm g : ℝ)) * (M_max : ℝ) * (20 * L) ^ 2 * (C_β * L ^ 2)) := by
                refine Finset.sum_le_sum fun j _ => ?_
                let Kj := min (K_max / gnorm h) ⌊((X / (gnorm g * gnorm h) : ℕ) : ℝ) / R ^ (j + 1)⌋₊
                by_cases hKj0 : Kj = 0
                · have hemp : gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j = ∅ := by
                    change gPrimaryBall Kj = ∅; rw [hKj0]
                    ext k'; simp only [mem_gPrimaryBall, notMem_empty, iff_false]
                    intro ⟨hkp, hk0⟩; have := (gnorm_pos_iff k').2 (isPrimary_ne_zero hkp); omega
                  rw [hemp]; simp; positivity
                · have hKj1 : 1 ≤ Kj := Nat.pos_of_ne_zero hKj0
                  -- Pick T = min K_max (Kj * gnorm h) so T / gnorm h = Kj!
                  have hKj_le : Kj * gnorm h ≤ K_max :=
                    (Nat.mul_le_mul_right (gnorm h) (min_le_left _ _)).trans (Nat.div_mul_le_self K_max (gnorm h))
                  have hdiv_eq : (Kj * gnorm h) / gnorm h = Kj :=
                    Nat.mul_div_cancel Kj ((gnorm_pos_iff h).2 hh0)
                  have hR_le_X : R ^ (j + 1) ≤ (X : ℝ) := by
                    have h1 : (1 : ℝ) ≤ (Kj : ℝ) := by exact_mod_cast hKj1
                    have h2 : (Kj : ℝ) ≤ ((X / (gnorm g * gnorm h) : ℕ) : ℝ) / R ^ (j + 1) :=
                      (by exact_mod_cast min_le_right _ _ : (Kj : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
                    have h3 := (le_div_iff₀ (pow_pos hR0 _)).1 (h1.trans h2)
                    have h4 : ((X / (gnorm g * gnorm h) : ℕ) : ℝ) ≤ (X : ℝ) := by
                      exact_mod_cast Nat.div_le_self X (gnorm g * gnorm h)
                    linarith only [h3, h4]
                  have hm_le_X : ∀ m' ∈ gBoxM M_max (gnorm g) R j, gnorm m' ≤ X := fun m' hm' =>
                    by exact_mod_cast (Finset.mem_filter.1 hm').2.2.le.trans hR_le_X
                  have hα_bd := (hL1_α g hgp j hc0 χ hm_le_X).trans (by
                    have hmin : min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) ≤ (M_max : ℝ) / (gnorm g : ℝ) := min_le_left _ _
                    calc C_α * (gTau g : ℝ) * min ((M_max : ℝ) / (gnorm g : ℝ)) (R ^ (j + 1)) * (20 * L) ^ 2
                        ≤ C_α * (gTau g : ℝ) * ((M_max : ℝ) / (gnorm g : ℝ)) * (20 * L) ^ 2 := by gcongr
                      _ = C_α * ((gTau g : ℝ) / (gnorm g : ℝ)) * (M_max : ℝ) * (20 * L) ^ 2 := by ring)
                  have hβ_bd : ‖∑ k' ∈ gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j,
                        β (primary (h * k')) * gCharEval χ k'‖ ≤ C_β * L ^ 2 := by
                    change ‖∑ k' ∈ gPrimaryBall Kj, β (primary (h * k')) * gCharEval χ k'‖ ≤ C_β * L ^ 2
                    rw [← hdiv_eq]
                    exact hmult h hhp hh_ge2 (Kj * gnorm h) hKj_le c hcp hc_gt hc_le χ hprim hev hne1
                  exact mul_le_mul hα_bd hβ_bd (norm_nonneg _) (by positivity)
            _ = _ := by simp
        have hphi_pos : (0 : ℝ) < (gPhi c : ℝ) := by exact_mod_cast gPhi_pos hc0
        calc (1 / (gPhi c : ℝ)) * ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1), _
            ≤ (1 / (gPhi c : ℝ)) * (((Finset.univ : Finset (GaussianChar c)).filter
                (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1)).card : ℝ) *
                ((J : ℝ) * (C_α * ((gTau g : ℝ) / (gnorm g : ℝ)) * (M_max : ℝ) * (20 * L) ^ 2 * (C_β * L ^ 2))) := by
              rw [mul_assoc]
              refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum hper_χ).trans_eq (by simp)) (by positivity)
          _ ≤ (1 / (gPhi c : ℝ)) * (gPhi c : ℝ) * _ := by gcongr
          _ = _ := by field_simp [hphi_pos.ne']
      have hL2 : L ^ 2 ≤ (20 * L) ^ 2 := by nlinarith only [hL1]
      calc (1 / (gPhi (gPrimaryLcm g h) : ℝ)) * _
          ≤ (1 / (gPhi h : ℝ)) *
              ((((gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀)).card : ℝ) *
                ((J : ℝ) * (C_α * ((gTau g : ℝ) / (gnorm g : ℝ)) * (M_max : ℝ) * (20 * L) ^ 2 * (C_β * L ^ 2)))) :=
            mul_le_mul hphi_h ((Finset.sum_le_sum hinner_c).trans_eq (by simp))
              (Finset.sum_nonneg fun c _ => mul_nonneg (by positivity) (by
                split_ifs
                · exact le_rfl
                · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
              (by positivity)
        _ ≤ (1 / (gPhi h : ℝ)) *
              ((20 * (L₀ : ℝ)) * ((J : ℝ) * (C_α * ((gTau g : ℝ) / (gnorm g : ℝ)) * (M_max : ℝ) * (20 * L) ^ 2 * (C_β * (20 * L) ^ 2)))) := by
            gcongr
        _ = _ := by ring
    have hsum_g : ∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) / (gnorm g : ℝ) ≤ (20 * L) ^ 2 := by
      have h := sum_gTau_pow_div_gnorm_le 1 hQ
      simp only [pow_one] at h
      exact h.trans (pow_le_pow_left₀ hlogQ_nn (by linarith only [hlogQ_le]) 2)
    have hsum_h : ∑ h ∈ (gPrimaryBall Q).erase 1, (1 : ℝ) / (gPhi h : ℝ) ≤ (20 * L) ^ 2 := by
      have h1 : ∑ h ∈ (gPrimaryBall Q).erase 1, (1 : ℝ) / (gPhi h : ℝ) ≤
          ∑ h ∈ gPrimaryBall Q, (1 : ℝ) / (gPhi h : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity
      exact h1.trans ((sum_inv_gPhi_le hQ).trans (pow_le_pow_left₀ hlogQ_nn (by linarith only [hlogQ_le]) 2))
    calc ∑ g ∈ gPrimaryBall Q, ∑ h ∈ (gPrimaryBall Q).erase 1, _
        ≤ ∑ g ∈ gPrimaryBall Q, ∑ h ∈ (gPrimaryBall Q).erase 1,
            20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 4 * (C_β * (M_max : ℝ)) *
              ((gTau g : ℝ) / (gnorm g : ℝ)) * (1 / (gPhi h : ℝ)) :=
          Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun h hh => hper_gh g hg h hh
      _ = 20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 4 * (C_β * (M_max : ℝ)) *
            ((∑ g ∈ gPrimaryBall Q, (gTau g : ℝ) / (gnorm g : ℝ)) *
             (∑ h ∈ (gPrimaryBall Q).erase 1, (1 : ℝ) / (gPhi h : ℝ))) := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ 20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 4 * (C_β * (M_max : ℝ)) * ((20 * L) ^ 2 * (20 * L) ^ 2) := by
          have hmul := mul_le_mul hsum_g hsum_h (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = _ := by ring
  -- Combine h = 1 and h ≠ 1
  have hsplit : ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
        (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
          ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀),
            (1 / (gPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                    (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                  ∑ j ∈ Finset.range J,
                    ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                    ‖∑ k' ∈ gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j,
                        β (primary (h * k')) * gCharEval χ k'‖) =
      (∑ g ∈ gPrimaryBall Q, (1 / (gPhi (gPrimaryLcm g 1) : ℝ)) *
        ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀),
          (1 / (gPhi c : ℝ)) *
            (if hc : c = 0 then 0 else
              letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
              ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                  (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                ∑ j ∈ Finset.range J,
                  ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                  ‖∑ k' ∈ gBoxK K_max (gnorm (1 : ZInt)) (X / (gnorm g * gnorm (1 : ZInt))) R j,
                      β (primary (1 * k')) * gCharEval χ k'‖)) +
      ∑ g ∈ gPrimaryBall Q, ∑ h ∈ (gPrimaryBall Q).erase 1,
        (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
          ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀),
            (1 / (gPhi c : ℝ)) *
              (if hc : c = 0 then 0 else
                letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                    (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                  ∑ j ∈ Finset.range J,
                    ‖∑ m' ∈ gBoxM M_max (gnorm g) R j, α (primary (g * m')) * gCharEval χ m'‖ *
                    ‖∑ k' ∈ gBoxK K_max (gnorm h) (X / (gnorm g * gnorm h)) R j,
                        β (primary (h * k')) * gCharEval χ k'‖) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => (Finset.add_sum_erase _ _ h1_mem).symm
  rw [hsplit]
  linarith only [hpiece_eq1, hpiece_ne1]

end

end Zneg2Chen
