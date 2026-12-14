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
import Conjectures.Goldbach.AntParamBanerjeeRahamanZneg2Chen.Zneg2BilinearBV3

namespace Zneg2Chen

open scoped BigOperators
open Finset Complex Real Classical

noncomputable section

theorem gaussian_bilinear_bv (A δ C_α C_β C_sw : ℝ)
    (hA : 0 < A) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2)
    (hCα : 1 ≤ C_α) (hCβ : 1 ≤ C_β) (hCsw : 1 ≤ C_sw) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 2 ≤ X →
      ∀ Q : ℕ, 1 ≤ Q → Q ≤ X → (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (5 * A + 700) →
      ∀ M_max K_max : ℕ, (M_max : ℝ) ≤ (X : ℝ) ^ (1 - δ) → (K_max : ℝ) ≤ (X : ℝ) ^ (1 - δ) →
      ∀ α β : ZInt → ℂ,
        (∀ m ∈ gPrimaryBall M_max, ‖α m‖ ≤ C_α * (gTau m : ℝ)) →
        (∀ k ∈ gPrimaryBall K_max, ‖β k‖ ≤ C_β * (Real.log (X : ℝ) + 1)) →
        (∀ T : ℕ, T ≤ K_max → ∀ c : ZInt, IsPrimary c → 1 < gnorm c →
          (gnorm c : ℝ) ≤ (Real.log (X : ℝ)) ^ (5 * A + 700) →
          ∀ χ : GaussianChar c, gIsPrimitive χ → IsEvenChar χ → χ ≠ 1 →
            ‖∑ k ∈ gPrimaryBall T, β k * gCharEval χ k‖ ≤
              C_sw * (T : ℝ) / (Real.log (X : ℝ)) ^ (10 * A + 1400) +
              C_sw * (X : ℝ) ^ (δ / 2) * (Real.log (X : ℝ) + 1)) →
        (∀ h : ZInt, IsPrimary h → 2 ≤ gnorm h → ∀ T : ℕ, T ≤ K_max →
          ∀ c : ZInt, IsPrimary c → 1 < gnorm c →
          (gnorm c : ℝ) ≤ (Real.log (X : ℝ)) ^ (5 * A + 700) →
          ∀ χ : GaussianChar c, gIsPrimitive χ → IsEvenChar χ → χ ≠ 1 →
            ‖∑ k' ∈ gPrimaryBall (T / gnorm h), β (primary (h * k')) * gCharEval χ k'‖ ≤
              C_β * (Real.log (X : ℝ) + 1) ^ 2) →
        ∀ a : ZInt,
          ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
            ‖gBilinearCongSum X M_max K_max α β d a - gBilinearMainSum X M_max K_max α β d‖ ≤
            C * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  have hev1 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (20 * A + 3000) (by linarith only [hδ] : (0 : ℝ) < δ / 8)
  have hev2 := Filter.eventually_ge_atTop (Real.exp 2)
  have hev := hev1.and hev2
  rw [Filter.eventually_atTop] at hev
  obtain ⟨X0, hX0⟩ := hev
  have hCα0 : 0 < C_α := by linarith only [hCα]
  have hCβ0 : 0 < C_β := by linarith only [hCβ]
  have hCsw0 : 0 < C_sw := by linarith only [hCsw]
  let N0 : ℕ := max 8 ⌈X0⌉₊
  let Csmall : ℝ := 10 ^ 8 * C_α * C_β * (N0 : ℝ) ^ 4 * (Real.log (N0 : ℝ) + 1) * (Real.log (N0 : ℝ)) ^ A
  let Cbig : ℝ := (10 : ℝ) ^ 20 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw
  have hCbig_pos : 0 < Cbig := by
    have h1 : (0 : ℝ) < (10 : ℝ) ^ 20 := pow_pos (by norm_num) 20
    have h2 : (0 : ℝ) < (40 : ℝ) ^ (80 : ℝ) := Real.rpow_pos_of_pos (by norm_num) 80
    have h3 : (0 : ℝ) < (10 : ℝ) ^ 20 * (40 : ℝ) ^ (80 : ℝ) := mul_pos h1 h2
    have h4 : (0 : ℝ) < (10 : ℝ) ^ 20 * (40 : ℝ) ^ (80 : ℝ) * C_α := mul_pos h3 hCα0
    have h5 : (0 : ℝ) < (10 : ℝ) ^ 20 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β := mul_pos h4 hCβ0
    exact mul_pos h5 hCsw0
  refine ⟨max Csmall Cbig, ?_, ?_⟩
  · exact lt_of_lt_of_le hCbig_pos (le_max_right Csmall Cbig)
  intro X hX Q hQ hQX hQ_le M_max K_max hM_le hK_le α β hα hβ hsw hmult a
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  by_cases hsmall : X ≤ N0
  · have hM_leX : M_max ≤ X := by
      have h1 : (X : ℝ) ^ (1 - δ) ≤ (X : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hδ] : 1 - δ ≤ 1)
      exact_mod_cast hM_le.trans h1
    have hK_leX : K_max ≤ X := by
      have h1 : (X : ℝ) ^ (1 - δ) ≤ (X : ℝ) := by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hX1 (by linarith only [hδ] : 1 - δ ≤ 1)
      exact_mod_cast hK_le.trans h1
    have hXN0 : (X : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hsmall
    have hlogXN0 : Real.log (X : ℝ) ≤ Real.log (N0 : ℝ) := Real.log_le_log hXpos hXN0
    have hlogN0_pos : 0 < Real.log (N0 : ℝ) := lt_of_lt_of_le hlogX_pos hlogXN0
    have htau_bd : ∀ m ∈ gPrimaryBall M_max, (gTau m : ℝ) ≤ 20 * (N0 : ℝ) := by
      intro m hm
      have hsub : gDivisors m ⊆ gPrimaryBall (gnorm m) := fun e he => by
        rcases mem_gDivisors.1 he with ⟨hm0, hep, hed⟩
        exact mem_gPrimaryBall.2 ⟨hep, gnorm_le_of_dvd hm0 hed⟩
      have h1 : (gTau m : ℝ) ≤ ((gPrimaryBall (gnorm m)).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      have h2 := card_gPrimaryBall_le_20 (gnorm m)
      have h3 : (gnorm m : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast ((mem_gPrimaryBall.1 hm).2.trans hM_leX).trans hsmall
      linarith only [h1, h2, h3]
    have hterm_bd : ∀ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
        ‖gBilinearCongSum X M_max K_max α β d a - gBilinearMainSum X M_max K_max α β d‖ ≤
        8 * (20 * (N0 : ℝ)) ^ 3 * C_α * C_β * (Real.log (N0 : ℝ) + 1) := by
      intro d hd
      have hd0 : d ≠ 0 := isPrimary_ne_zero (mem_gPrimaryBall.1 (Finset.mem_filter.1 hd).1).1
      have hphi1 : (1 : ℝ) ≤ (gPhi d : ℝ) := by exact_mod_cast gPhi_pos hd0
      have hmk_bd : ∀ (P : ZInt → ZInt → Prop) [DecidablePred (fun p : ZInt × ZInt => P p.1 p.2)],
          ∀ (fP : ZInt → Finset ZInt),
            (∀ m, fP m ⊆ gPrimaryBall K_max) →
            ‖∑ m ∈ gPrimaryBall M_max, ∑ k ∈ fP m, α m * β k‖ ≤
              (20 * (N0 : ℝ)) ^ 3 * C_α * C_β * (Real.log (N0 : ℝ) + 1) := by
        intro _ _ fP hfP
        calc ‖∑ m ∈ gPrimaryBall M_max, ∑ k ∈ fP m, α m * β k‖
            ≤ ∑ m ∈ gPrimaryBall M_max, ∑ k ∈ fP m, ‖α m * β k‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => norm_sum_le _ _)
          _ ≤ ∑ _m ∈ gPrimaryBall M_max, ∑ _k ∈ gPrimaryBall K_max,
                (C_α * (20 * (N0 : ℝ))) * (C_β * (Real.log (N0 : ℝ) + 1)) := by
              refine Finset.sum_le_sum fun m hm => ?_
              refine (Finset.sum_le_sum_of_subset_of_nonneg (hfP m) fun _ _ _ => norm_nonneg _).trans ?_
              refine Finset.sum_le_sum fun k hk => ?_
              rw [norm_mul]
              exact mul_le_mul ((hα m hm).trans (mul_le_mul_of_nonneg_left (htau_bd m hm) (by positivity)))
                ((hβ k hk).trans (mul_le_mul_of_nonneg_left (by linarith only [hlogXN0]) (by positivity)))
                (norm_nonneg _) (by positivity)
          _ = ((gPrimaryBall M_max).card : ℝ) * (((gPrimaryBall K_max).card : ℝ) *
                ((C_α * (20 * (N0 : ℝ))) * (C_β * (Real.log (N0 : ℝ) + 1)))) := by simp
          _ ≤ (20 * (N0 : ℝ)) * ((20 * (N0 : ℝ)) * ((C_α * (20 * (N0 : ℝ))) * (C_β * (Real.log (N0 : ℝ) + 1)))) := by
              have hMcard : ((gPrimaryBall M_max).card : ℝ) ≤ 20 * (N0 : ℝ) :=
                (card_gPrimaryBall_le_20 M_max).trans (by
                  have : (M_max : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hM_leX.trans hsmall
                  linarith only [this])
              have hKcard : ((gPrimaryBall K_max).card : ℝ) ≤ 20 * (N0 : ℝ) :=
                (card_gPrimaryBall_le_20 K_max).trans (by
                  have : (K_max : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hK_leX.trans hsmall
                  linarith only [this])
              gcongr
          _ = (20 * (N0 : ℝ)) ^ 3 * C_α * C_β * (Real.log (N0 : ℝ) + 1) := by ring
      have hcong : ‖gBilinearCongSum X M_max K_max α β d a‖ ≤
          4 * ((20 * (N0 : ℝ)) ^ 3 * C_α * C_β * (Real.log (N0 : ℝ) + 1)) := by
        unfold gBilinearCongSum
        calc ‖∑ u ∈ gUnits, _‖ ≤ ∑ u ∈ gUnits, ‖∑ m ∈ gPrimaryBall M_max,
                ∑ k ∈ (gPrimaryBall K_max).filter (fun k => gnorm m * gnorm k ≤ X ∧ gModMk d (u * m * k) = gModMk d a),
                  α m * β k‖ := norm_sum_le _ _
          _ ≤ ∑ _u ∈ gUnits, ((20 * (N0 : ℝ)) ^ 3 * C_α * C_β * (Real.log (N0 : ℝ) + 1)) :=
              Finset.sum_le_sum fun u _ => hmk_bd (fun _ _ => True) _ (fun _ => Finset.filter_subset _ _)
          _ = 2 * ((20 * (N0 : ℝ)) ^ 3 * C_α * C_β * (Real.log (N0 : ℝ) + 1)) := by
              rw [Finset.sum_const, card_gUnits, nsmul_eq_mul]; norm_num
          _ ≤ 4 * ((20 * (N0 : ℝ)) ^ 3 * C_α * C_β * (Real.log (N0 : ℝ) + 1)) := by
              have hnn : 0 ≤ (20 * (N0 : ℝ)) ^ 3 * C_α * C_β * (Real.log (N0 : ℝ) + 1) := by positivity
              linarith only [hnn]
      have hmain : ‖gBilinearMainSum X M_max K_max α β d‖ ≤
          4 * ((20 * (N0 : ℝ)) ^ 3 * C_α * C_β * (Real.log (N0 : ℝ) + 1)) := by
        unfold gBilinearMainSum
        rw [norm_mul, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_natCast]
        have h4 : 2 / (gPhi d : ℝ) ≤ 4 := (div_le_self (by norm_num) hphi1).trans (by norm_num)
        exact mul_le_mul h4 (hmk_bd (fun _ _ => True) _ (fun _ => Finset.filter_subset _ _)) (norm_nonneg _) (by norm_num)
      exact (norm_sub_le _ _).trans (by linarith only [hcong, hmain])
    have hcard_d : (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) ≤ 20 * (N0 : ℝ) := by
      have h1 : (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) ≤ ((gPrimaryBall Q).card : ℝ) := by
        exact_mod_cast Finset.card_filter_le _ _
      have h2 := card_gPrimaryBall_le_20 Q
      have h3 : (Q : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast hQX.trans hsmall
      linarith only [h1, h2, h3]
    have hlogA : (Real.log (X : ℝ)) ^ A ≤ (Real.log (N0 : ℝ)) ^ A :=
      Real.rpow_le_rpow hlogX_pos.le hlogXN0 hA.le
    calc ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
            ‖gBilinearCongSum X M_max K_max α β d a - gBilinearMainSum X M_max K_max α β d‖
        ≤ (((gPrimaryBall Q).filter (fun d => IsCoprime a d)).card : ℝ) *
            (8 * (20 * (N0 : ℝ)) ^ 3 * C_α * C_β * (Real.log (N0 : ℝ) + 1)) :=
          (Finset.sum_le_sum hterm_bd).trans_eq (by simp)
      _ ≤ (20 * (N0 : ℝ)) * (8 * (20 * (N0 : ℝ)) ^ 3 * C_α * C_β * (Real.log (N0 : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right hcard_d (by positivity)
      _ = 1280000 * C_α * C_β * (N0 : ℝ) ^ 4 * (Real.log (N0 : ℝ) + 1) := by ring
      _ ≤ (Csmall / (Real.log (N0 : ℝ)) ^ A) * (X : ℝ) := by
          dsimp only [Csmall]
          have hr : 10 ^ 8 * C_α * C_β * (N0 : ℝ) ^ 4 * (Real.log (N0 : ℝ) + 1) * (Real.log (N0 : ℝ)) ^ A /
              (Real.log (N0 : ℝ)) ^ A =
              10 ^ 8 * C_α * C_β * (N0 : ℝ) ^ 4 * (Real.log (N0 : ℝ) + 1) :=
            mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hlogN0_pos A).ne'
          rw [hr]
          have hnn : 0 ≤ C_α * C_β * (N0 : ℝ) ^ 4 * (Real.log (N0 : ℝ) + 1) := by positivity
          nlinarith only [hnn, hX1]
      _ ≤ (Csmall / (Real.log (X : ℝ)) ^ A) * (X : ℝ) :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by dsimp only [Csmall]; positivity)
              (Real.rpow_pos_of_pos hlogX_pos A) hlogA) hXpos.le
      _ = Csmall * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
      _ ≤ max Csmall Cbig * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hXpos.le) (by positivity)
  · -- Large X > N0: assemble primitive reduction + fine-box split + Pieces 1, 2, 3
    push Not at hsmall
    have hX_ge_X0 : X0 ≤ (X : ℝ) := by
      have h1 : (⌈X0⌉₊ : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast le_max_right 8 ⌈X0⌉₊
      have h2 : (N0 : ℝ) < (X : ℝ) := by exact_mod_cast hsmall
      linarith only [Nat.le_ceil X0, h1, h2]
    obtain ⟨hpoly_le, hexp2⟩ := hX0 (X : ℝ) hX_ge_X0
    let lX : ℝ := Real.log (X : ℝ)
    let L : ℝ := lX + 1
    have hlX2 : 2 ≤ lX := by
      calc (2 : ℝ) = Real.log (Real.exp 2) := (Real.log_exp 2).symm
        _ ≤ Real.log (X : ℝ) := Real.log_le_log (Real.exp_pos 2) hexp2
    have hlX1 : 1 ≤ lX := by linarith only [hlX2]
    have hlX0 : 0 < lX := by linarith only [hlX2]
    have hL_le : L ≤ 2 * lX := by dsimp only [L]; linarith only [hlX2]
    have h20L_le : 20 * L ≤ 40 * lX := by linarith only [hL_le]
    let Δ : ℝ := lX ^ (-(4 * A + 600))
    have hΔpos : 0 < Δ := Real.rpow_pos_of_pos hlX0 _
    have hΔ1 : Δ ≤ 1 := by
      dsimp only [Δ]
      rw [Real.rpow_neg hlX0.le]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlX1 (by linarith only [hA]))
    let R : ℝ := 1 + Δ
    have hR1 : 1 < R := by dsimp only [R]; linarith only [hΔpos]
    have hlogR_ge : Δ / 2 ≤ Real.log R := by
      -- log(1 + Δ) ≥ Δ / (1 + Δ) ≥ Δ / 2 for Δ ∈ (0, 1]
      have h1 : 1 - 1 / R ≤ Real.log R := by
        have := Real.log_le_sub_one_of_pos (inv_pos.2 (by linarith only [hR1] : 0 < R))
        rw [Real.log_inv] at this
        linarith only [this, one_div R]
      have h2 : 1 - 1 / R = Δ / R := by dsimp only [R]; field_simp [(by linarith only [hΔpos] : (1 : ℝ) + Δ ≠ 0)]; ring
      have h3 : Δ / 2 ≤ Δ / R := div_le_div_of_nonneg_left hΔpos.le (by linarith only [hR1]) (by dsimp only [R]; linarith only [hΔ1])
      linarith only [h1, h2, h3]
    let J : ℕ := ⌈lX / Real.log R⌉₊ + 1
    have hJ_gt : ∀ g h : ZInt, ((X / (gnorm g * gnorm h) : ℕ) : ℝ) < R ^ J := by
      intro g h
      have hY_le : ((X / (gnorm g * gnorm h) : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast Nat.div_le_self X _
      have hlogR_pos : 0 < Real.log R := lt_of_lt_of_le (by positivity) hlogR_ge
      have hlt : lX < (J : ℝ) * Real.log R := by
        have hc : lX / Real.log R ≤ (⌈lX / Real.log R⌉₊ : ℝ) := Nat.le_ceil _
        have hJ_eq : (J : ℝ) = (⌈lX / Real.log R⌉₊ : ℝ) + 1 := by dsimp only [J]; push_cast; ring
        have hmul := (div_le_iff₀ hlogR_pos).1 hc
        nlinarith only [hmul, hJ_eq, hlogR_pos]
      have hexp : (X : ℝ) < R ^ J := by
        calc (X : ℝ) = Real.exp lX := (Real.exp_log hXpos).symm
          _ < Real.exp ((J : ℝ) * Real.log R) := Real.exp_lt_exp.2 hlt
          _ = R ^ J := by rw [← Real.log_pow, Real.exp_log (pow_pos (by linarith only [hR1]) J)]
      exact lt_of_le_of_lt hY_le hexp
    have hJ_le : (J : ℝ) ≤ 4 * lX ^ (4 * A + 601) := by
      have h1 : (J : ℝ) ≤ lX / Real.log R + 2 := by
        have := Nat.ceil_lt_add_one (div_nonneg hlX0.le (lt_of_lt_of_le (by positivity) hlogR_ge).le)
        have hJ_eq : (J : ℝ) = (⌈lX / Real.log R⌉₊ : ℝ) + 1 := by dsimp only [J]; push_cast; ring
        linarith only [this, hJ_eq]
      have h2 : lX / Real.log R ≤ 2 * lX ^ (4 * A + 601) := by
        calc lX / Real.log R ≤ lX / (Δ / 2) := div_le_div_of_nonneg_left hlX0.le (by positivity) hlogR_ge
          _ = 2 * (lX * lX ^ (4 * A + 600)) := by
              dsimp only [Δ]; rw [Real.rpow_neg hlX0.le, div_div_eq_mul_div, div_inv_eq_mul]; ring
          _ = 2 * lX ^ (4 * A + 601) := by
              rw [← Real.rpow_one_add' hlX0.le (by linarith only [hA])]
              congr 2; ring
      have hpow1 : 1 ≤ lX ^ (4 * A + 601) := Real.one_le_rpow hlX1 (by linarith only [hA])
      linarith only [h1, h2, hpow1]
    let L₀ : ℕ := ⌊lX ^ (5 * A + 700)⌋₊
    have hL₀_ge_half : lX ^ (5 * A + 700) / 2 ≤ (L₀ : ℝ) := by
      have hpow2 : (2 : ℝ) ≤ lX ^ (5 * A + 700) := by
        calc (2 : ℝ) ≤ lX := hlX2
          _ = lX ^ (1 : ℝ) := (Real.rpow_one lX).symm
          _ ≤ lX ^ (5 * A + 700) := Real.rpow_le_rpow_of_exponent_le hlX1 (by linarith only [hA])
      have := Nat.lt_floor_add_one (lX ^ (5 * A + 700))
      linarith only [this, hpow2]
    have hL₀1 : 1 ≤ L₀ := by
      have : (1 : ℝ) ≤ (L₀ : ℝ) := by
        have h2 : (2 : ℝ) ≤ lX ^ (5 * A + 700) := by
          calc (2 : ℝ) ≤ lX := hlX2
            _ = lX ^ (1 : ℝ) := (Real.rpow_one lX).symm
            _ ≤ lX ^ (5 * A + 700) := Real.rpow_le_rpow_of_exponent_le hlX1 (by linarith only [hA])
        linarith only [hL₀_ge_half, h2]
      exact_mod_cast this
    have hL₀_le : (L₀ : ℝ) ≤ lX ^ (5 * A + 700) := Nat.floor_le (by positivity)
    -- Apply bilinear_char_sum_reduction and split gShiftedBilinSum into separated (small + large) + boundary
    have hred := bilinear_char_sum_reduction (X := X) (M_max := M_max) (K_max := K_max) hQ α β a
    have hsplit_tot :
        ∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
          (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
            ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c),
              (1 / (gPhi c : ℝ)) *
                (if hc : c = 0 then 0 else
                  letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                  ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                      (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                    ‖gShiftedBilinSum X M_max K_max α β g h χ‖) ≤
        (∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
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
                          β (primary (h * k')) * gCharEval χ k'‖)) +
        (∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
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
                          β (primary (h * k')) * gCharEval χ k'‖)) +
        (∑ g ∈ gPrimaryBall Q, ∑ h ∈ gPrimaryBall Q,
          (1 / (gPhi (gPrimaryLcm g h) : ℝ)) *
            ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c),
              (1 / (gPhi c : ℝ)) *
                (if hc : c = 0 then 0 else
                  letI : Fintype (GaussianChar c) := fintypeGaussianChar hc
                  ∑ χ ∈ (Finset.univ : Finset (GaussianChar c)).filter
                      (fun χ => gIsPrimitive χ ∧ IsEvenChar χ ∧ χ ≠ 1),
                    ‖∑ z' ∈ (gPrimaryBall (X / (gnorm g * gnorm h))).filter
                        (fun z' => ((X / (gnorm g * gnorm h) : ℕ) : ℝ) / R < (gnorm z' : ℝ)),
                      gBoundaryCoeff X M_max K_max α β g h R J z' * gCharEval χ z'‖)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun h hh => ?_
      have hgp := (mem_gPrimaryBall.1 hg).1
      have hhp := (mem_gPrimaryBall.1 hh).1
      rw [← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      -- Split c ∈ (1 < gnorm c) into (≤ L₀) and (> L₀) for the separated term
      have hsep_split : ∀ (F : ZInt → ℝ),
          ∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c), F c =
            (∑ c ∈ (gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀), F c) +
            (∑ c ∈ (gPrimaryBall Q).filter (fun c => L₀ < gnorm c), F c) := by
        intro F
        have hdisj : Disjoint ((gPrimaryBall Q).filter (fun c => 1 < gnorm c ∧ gnorm c ≤ L₀))
            ((gPrimaryBall Q).filter (fun c => L₀ < gnorm c)) := by
          rw [Finset.disjoint_left]; intro c h1 h2
          have := (Finset.mem_filter.1 h1).2.2; have := (Finset.mem_filter.1 h2).2; omega
        rw [← Finset.sum_union hdisj]
        congr 1; ext c; simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hc, h1⟩
          by_cases hle : gnorm c ≤ L₀
          · exact Or.inl ⟨hc, h1, hle⟩
          · exact Or.inr ⟨hc, by omega⟩
        · rintro (⟨hc, h1, _⟩ | ⟨hc, hgt⟩)
          · exact ⟨hc, h1⟩
          · exact ⟨hc, by omega⟩
      rw [← hsep_split, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      rw [← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      split_ifs with hc
      · simp
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun χ hχ => ?_
        have hev := (Finset.mem_filter.1 hχ).2.2.1
        rw [gShiftedBilinSum_split hgp hhp hev hΔpos J (hJ_gt g h)]
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul]
    -- Apply Pieces 1, 2, 3
    have hP1 := boundary_strip_total_bound hX hQ hQX hCα hCβ hΔpos hΔ1 hα hβ J
    have hP2 := separated_large_cond_bound hX hQ hQX hL₀1 hCα hCβ hΔpos hα hβ J
    have hP3 := separated_small_cond_bound (E := 10 * A + 1400) (δ := δ) hX hQ hQX hCα hCβ hCsw hΔpos hα
      (fun T hT c hcp hgt hle χ hpr hev hne => hsw T hT c hcp hgt ((by exact_mod_cast hle : (gnorm c : ℝ) ≤ (L₀ : ℝ)).trans hL₀_le) χ hpr hev hne)
      (fun h hhp hge2 T hT c hcp hgt hle χ hpr hev hne => hmult h hhp hge2 T hT c hcp hgt ((by exact_mod_cast hle : (gnorm c : ℝ) ≤ (L₀ : ℝ)).trans hL₀_le) χ hpr hev hne) J
    -- Bound every term by a small multiple of X / lX^A!
    have hlog_pow : ∀ p : ℝ, 0 ≤ p → p ≤ 20 * A + 3000 → lX ^ p ≤ (X : ℝ) ^ (δ / 8) := fun p _ hp =>
      (Real.rpow_le_rpow_of_exponent_le hlX1 hp).trans hpoly_le
    have hX_pow_save : ∀ e : ℝ, δ / 4 ≤ e → ∀ p : ℝ, 0 ≤ p → p ≤ 20 * A + 3000 →
        (X : ℝ) ^ (1 - e) * lX ^ p ≤ (X : ℝ) / lX ^ A := by
      intro e he p hp hp_le
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hlX0 A), mul_assoc, ← Real.rpow_add hlX0]
      have h1 : lX ^ (p + A) ≤ (X : ℝ) ^ (δ / 4) := by
        have hhalf : (p + A) / 2 ≤ 20 * A + 3000 := by linarith only [hA, hp_le]
        have hle1 := hlog_pow ((p + A) / 2) (by linarith only [hp, hA]) hhalf
        have hsq : lX ^ (p + A) = (lX ^ ((p + A) / 2)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hlX0.le]; congr 1; push_cast; ring
        have hsqX : ((X : ℝ) ^ (δ / 8)) ^ 2 = (X : ℝ) ^ (δ / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; push_cast; ring
        rw [hsq, ← hsqX]
        exact pow_le_pow_left₀ (by positivity) hle1 2
      have h2 : (X : ℝ) ^ (δ / 4) ≤ (X : ℝ) ^ e := Real.rpow_le_rpow_of_exponent_le hX1 he
      calc (X : ℝ) ^ (1 - e) * lX ^ (p + A)
          ≤ (X : ℝ) ^ (1 - e) * (X : ℝ) ^ e := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
        _ = (X : ℝ) := by rw [← Real.rpow_add hXpos]; simp
    have hlogQ_le_lX : Real.log (Q : ℝ) + 1 ≤ 2 * lX := by
      have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
      have := Real.log_le_log hQpos (by exact_mod_cast hQX : (Q : ℝ) ≤ (X : ℝ))
      linarith only [this, hlX2]
    have houter : 4 * (20 * (Real.log (Q : ℝ) + 1)) ^ 2 ≤ 4 * (40 * lX) ^ 2 := by
      have hQnn : 0 ≤ Real.log (Q : ℝ) + 1 := by
        have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
        linarith only [Real.log_nonneg hQ1]
      have h1 : 20 * (Real.log (Q : ℝ) + 1) ≤ 40 * lX := by linarith only [hlogQ_le_lX]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hQnn]) h1 2) (by norm_num)
    -- Piece 1 bound × outer ≤ 10^10 * 40^80 * C_α * C_β * C_sw * X / lX^A
    have hP1_final : (4 * (40 * lX) ^ 2) * ((10 ^ 8 : ℝ) * C_α * C_β * (20 * L) ^ 74 *
        (Δ ^ (1 / 4 : ℝ) * (X : ℝ) +
          (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
          (Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) +
          (Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
          (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ))) ≤
        10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A) := by
      have hΔ14 : Δ ^ (1 / 4 : ℝ) = lX ^ (-(A + 150)) := by
        dsimp only [Δ]; rw [← Real.rpow_mul hlX0.le]; congr 1; ring
      have ht1 : lX ^ 76 * (Δ ^ (1 / 4 : ℝ) * (X : ℝ)) ≤ (X : ℝ) / lX ^ A := by
        rw [hΔ14, ← mul_assoc, ← Real.rpow_natCast lX 76, ← Real.rpow_add hlX0,
          div_eq_mul_inv (X : ℝ), ← Real.rpow_neg hlX0.le, mul_comm (X : ℝ)]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hlX1 (by push_cast; linarith only [hA])) hXpos.le
      have ht2 : lX ^ 76 * ((Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ)) ≤ (X : ℝ) / lX ^ A := by
        have hQsq : (Q : ℝ) * Real.sqrt (X : ℝ) ≤ (X : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right hQ_le (Real.sqrt_nonneg (X : ℝ))
          have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
          have hden : 1 ≤ lX ^ (5 * A + 700) := Real.one_le_rpow hlX1 (by linarith only [hA])
          calc (Q : ℝ) * Real.sqrt (X : ℝ) ≤ Real.sqrt (X : ℝ) / lX ^ (5 * A + 700) * Real.sqrt (X : ℝ) := h1
            _ = (X : ℝ) / lX ^ (5 * A + 700) := by rw [div_mul_eq_mul_div, hsq]
            _ ≤ (X : ℝ) := div_le_self hXpos.le hden
        calc lX ^ 76 * ((Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ))
            ≤ lX ^ 76 * ((X : ℝ) * Δ ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQsq (by positivity)) (pow_nonneg hlX0.le 76)
          _ = lX ^ 76 * (Δ ^ (1 / 4 : ℝ) * (X : ℝ)) := by ring
          _ ≤ (X : ℝ) / lX ^ A := ht1
      have ht3 : lX ^ 76 * ((Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) ≤ (X : ℝ) / lX ^ A := by
        have hQ54 : (Q : ℝ) ^ (5 / 4 : ℝ) ≤ (X : ℝ) ^ (5 / 8 : ℝ) / lX ^ ((5 / 4 : ℝ) * (5 * A + 700)) := by
          calc (Q : ℝ) ^ (5 / 4 : ℝ) ≤ (Real.sqrt (X : ℝ) / lX ^ (5 * A + 700)) ^ (5 / 4 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hQ_le (by norm_num)
            _ = (X : ℝ) ^ (5 / 8 : ℝ) / lX ^ ((5 / 4 : ℝ) * (5 * A + 700)) := by
                rw [Real.div_rpow (Real.sqrt_nonneg _) (by positivity), Real.sqrt_eq_rpow,
                  ← Real.rpow_mul hXpos.le, ← Real.rpow_mul hlX0.le]
                congr 2 <;> ring
        have hXprod : (X : ℝ) ^ (5 / 8 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) = (X : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
        calc lX ^ 76 * ((Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ))
            ≤ lX ^ 76 * ((X : ℝ) ^ (5 / 8 : ℝ) / lX ^ ((5 / 4 : ℝ) * (5 * A + 700)) * (X : ℝ) ^ (3 / 8 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ54 (by positivity)) (pow_nonneg hlX0.le 76)
          _ = (X : ℝ) * (lX ^ (76 : ℝ) / lX ^ ((5 / 4 : ℝ) * (5 * A + 700))) := by
              rw [← Real.rpow_natCast lX 76]; push_cast
              calc lX ^ (76 : ℝ) * ((X : ℝ) ^ (5 / 8 : ℝ) / lX ^ ((5 / 4 : ℝ) * (5 * A + 700)) * (X : ℝ) ^ (3 / 8 : ℝ))
                  = ((X : ℝ) ^ (5 / 8 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) * (lX ^ (76 : ℝ) / lX ^ ((5 / 4 : ℝ) * (5 * A + 700))) := by ring
                _ = _ := by rw [hXprod]
          _ ≤ (X : ℝ) / lX ^ A := by
              rw [← Real.rpow_sub hlX0, div_eq_mul_inv (X : ℝ), ← Real.rpow_neg hlX0.le]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlX1 (by linarith only [hA])) hXpos.le
      have ht4 : lX ^ 76 * ((Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) ≤ (X : ℝ) / lX ^ A := by
        have hQ32 : (Q : ℝ) ^ (3 / 2 : ℝ) ≤ (X : ℝ) ^ (3 / 4 : ℝ) / lX ^ ((3 / 2 : ℝ) * (5 * A + 700)) := by
          calc (Q : ℝ) ^ (3 / 2 : ℝ) ≤ (Real.sqrt (X : ℝ) / lX ^ (5 * A + 700)) ^ (3 / 2 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hQ_le (by norm_num)
            _ = (X : ℝ) ^ (3 / 4 : ℝ) / lX ^ ((3 / 2 : ℝ) * (5 * A + 700)) := by
                rw [Real.div_rpow (Real.sqrt_nonneg _) (by positivity), Real.sqrt_eq_rpow,
                  ← Real.rpow_mul hXpos.le, ← Real.rpow_mul hlX0.le]
                congr 2 <;> ring
        have hXprod : (X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) = (X : ℝ) := by
          rw [← Real.rpow_add hXpos]; norm_num
        calc lX ^ 76 * ((Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ))
            ≤ lX ^ 76 * ((X : ℝ) ^ (3 / 4 : ℝ) / lX ^ ((3 / 2 : ℝ) * (5 * A + 700)) * (X : ℝ) ^ (1 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hQ32 (by positivity)) (pow_nonneg hlX0.le 76)
          _ = (X : ℝ) * (lX ^ (76 : ℝ) / lX ^ ((3 / 2 : ℝ) * (5 * A + 700))) := by
              rw [← Real.rpow_natCast lX 76]; push_cast
              calc lX ^ (76 : ℝ) * ((X : ℝ) ^ (3 / 4 : ℝ) / lX ^ ((3 / 2 : ℝ) * (5 * A + 700)) * (X : ℝ) ^ (1 / 4 : ℝ))
                  = ((X : ℝ) ^ (3 / 4 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) * (lX ^ (76 : ℝ) / lX ^ ((3 / 2 : ℝ) * (5 * A + 700))) := by ring
                _ = _ := by rw [hXprod]
          _ ≤ (X : ℝ) / lX ^ A := by
              rw [← Real.rpow_sub hlX0, div_eq_mul_inv (X : ℝ), ← Real.rpow_neg hlX0.le]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlX1 (by linarith only [hA])) hXpos.le
      have ht5 : lX ^ 76 * (X : ℝ) ^ (7 / 8 : ℝ) ≤ (X : ℝ) / lX ^ A := by
        rw [mul_comm, ← Real.rpow_natCast lX 76, show (7 / 8 : ℝ) = 1 - (1 / 8 : ℝ) by norm_num]
        push_cast
        exact hX_pow_save (1 / 8) (by linarith only [hδ2]) 76 (by norm_num) (by linarith only [hA])
      have ht6 : lX ^ 76 * (X : ℝ) ^ (3 / 4 : ℝ) ≤ (X : ℝ) / lX ^ A := by
        rw [mul_comm, ← Real.rpow_natCast lX 76, show (3 / 4 : ℝ) = 1 - (1 / 4 : ℝ) by norm_num]
        push_cast
        exact hX_pow_save (1 / 4) (by linarith only [hδ2]) 76 (by norm_num) (by linarith only [hA])
      have hpow74 : (20 * L) ^ 74 ≤ (40 * lX) ^ 74 := pow_le_pow_left₀ (by linarith only [hlX0, hL_le] : 0 ≤ 20 * L) h20L_le 74
      have h40 : (40 : ℝ) ^ (76 : ℝ) ≤ (40 : ℝ) ^ (80 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h40_76_nn : (0 : ℝ) ≤ (40 : ℝ) ^ (76 : ℝ) := Real.rpow_nonneg (by norm_num) 76
      have h40_80_nn : (0 : ℝ) ≤ (40 : ℝ) ^ (80 : ℝ) := Real.rpow_nonneg (by norm_num) 80
      have h40_eq : (40 * lX) ^ 2 * (40 * lX) ^ 74 = (40 : ℝ) ^ (76 : ℝ) * lX ^ 76 := by
        rw [← pow_add, mul_pow, ← Real.rpow_natCast (40 : ℝ) 76]; push_cast; rfl
      have halg1 : ∀ p74 : ℝ,
          (4 * (40 * lX) ^ 2) * ((10 ^ 8 : ℝ) * C_α * C_β * p74 *
            (Δ ^ (1 / 4 : ℝ) * (X : ℝ) +
              (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
              (Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) +
              (Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
              (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ))) =
          (4 * (10 ^ 8 : ℝ) * C_α * C_β) * (((40 * lX) ^ 2 * p74) *
            (Δ ^ (1 / 4 : ℝ) * (X : ℝ) +
              (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
              (Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) +
              (Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
              (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ))) := fun _ => by ring
      have halg2 : ∀ k76 l76 : ℝ,
          (4 * (10 ^ 8 : ℝ) * C_α * C_β) * ((k76 * l76) *
            (Δ ^ (1 / 4 : ℝ) * (X : ℝ) +
              (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
              (Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) +
              (Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
              (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ))) =
          (4 * (10 ^ 8 : ℝ) * k76 * C_α * C_β) *
            (l76 * (Δ ^ (1 / 4 : ℝ) * (X : ℝ)) +
             l76 * ((Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ)) +
             l76 * ((Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
             l76 * ((Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) +
             l76 * (X : ℝ) ^ (7 / 8 : ℝ) + l76 * (X : ℝ) ^ (3 / 4 : ℝ)) := fun _ _ => by ring
      have halg3 : ∀ k76 : ℝ,
          (4 * (10 ^ 8 : ℝ) * k76 * C_α * C_β) * (6 * ((X : ℝ) / lX ^ A)) =
          (24 * (10 ^ 8 : ℝ) * k76 * C_α * C_β) * ((X : ℝ) / lX ^ A) := fun _ => by ring
      calc (4 * (40 * lX) ^ 2) * ((10 ^ 8 : ℝ) * C_α * C_β * (20 * L) ^ 74 *
            (Δ ^ (1 / 4 : ℝ) * (X : ℝ) +
              (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
              (Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) +
              (Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
              (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ)))
          ≤ (4 * (40 * lX) ^ 2) * ((10 ^ 8 : ℝ) * C_α * C_β * (40 * lX) ^ 74 *
              (Δ ^ (1 / 4 : ℝ) * (X : ℝ) +
                (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                (Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) +
                (Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
                (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hpow74 (by positivity)) (by positivity)) (by positivity)
        _ = (4 * (10 ^ 8 : ℝ) * C_α * C_β) * (((40 * lX) ^ 2 * (40 * lX) ^ 74) *
              (Δ ^ (1 / 4 : ℝ) * (X : ℝ) +
                (Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ) +
                (Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ) +
                (Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ) +
                (X : ℝ) ^ (7 / 8 : ℝ) + (X : ℝ) ^ (3 / 4 : ℝ))) := halg1 _
        _ = (4 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ (76 : ℝ) * C_α * C_β) *
              (lX ^ 76 * (Δ ^ (1 / 4 : ℝ) * (X : ℝ)) +
               lX ^ 76 * ((Q : ℝ) * Real.sqrt (X : ℝ) * Δ ^ (1 / 4 : ℝ)) +
               lX ^ 76 * ((Q : ℝ) ^ (5 / 4 : ℝ) * (X : ℝ) ^ (3 / 8 : ℝ)) +
               lX ^ 76 * ((Q : ℝ) ^ (3 / 2 : ℝ) * (X : ℝ) ^ (1 / 4 : ℝ)) +
               lX ^ 76 * (X : ℝ) ^ (7 / 8 : ℝ) + lX ^ 76 * (X : ℝ) ^ (3 / 4 : ℝ)) := by
            rw [h40_eq]; exact halg2 _ _
        _ ≤ (4 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ (76 : ℝ) * C_α * C_β) * (6 * ((X : ℝ) / lX ^ A)) :=
            mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2, ht3, ht4, ht5, ht6])
              (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h40_76_nn) hCα0.le) hCβ0.le)
        _ = (24 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ (76 : ℝ) * C_α * C_β) * ((X : ℝ) / lX ^ A) := halg3 _
        _ ≤ (10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw) * ((X : ℝ) / lX ^ A) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h1 : 24 * (10 ^ 8 : ℝ) ≤ 10 ^ 10 := by norm_num
            have h2 : 24 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ (76 : ℝ) ≤ 10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) :=
              mul_le_mul h1 h40 h40_76_nn (by norm_num)
            have h3 : 24 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ (76 : ℝ) * C_α * C_β ≤ 10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hCα0.le) hCβ0.le
            calc 24 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ (76 : ℝ) * C_α * C_β
                = (24 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ (76 : ℝ) * C_α * C_β) * 1 := (mul_one _).symm
              _ ≤ (10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β) * C_sw :=
                mul_le_mul h3 hCsw zero_le_one
                  (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h40_80_nn) hCα0.le) hCβ0.le)
    -- Piece 2 bound × outer ≤ 10^12 * 40^80 * C_α * C_β * C_sw * X / lX^A
    have hP2_final : (4 * (40 * lX) ^ 2) * ((10 ^ 8 : ℝ) * C_α * C_β * (J : ℝ) * (20 * L) ^ 10 *
        ((Q : ℝ) * Real.sqrt (X : ℝ) + Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
          Real.sqrt ((X : ℝ) * (K_max : ℝ)) + (X : ℝ) / (L₀ : ℝ))) ≤
        10 ^ 12 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A) := by
      have hpow10 : (20 * L) ^ 10 ≤ (40 * lX) ^ 10 := pow_le_pow_left₀ (by linarith only [hlX0, hL_le] : 0 ≤ 20 * L) h20L_le 10
      have hE_eq : (lX ^ (4 * A + 601)) * lX ^ 12 = lX ^ (4 * A + 613) := by
        rw [← Real.rpow_natCast lX 12, ← Real.rpow_add hlX0]; congr 1; push_cast; ring
      have ht1 : lX ^ (4 * A + 613) * ((Q : ℝ) * Real.sqrt (X : ℝ)) ≤ (X : ℝ) / lX ^ A := by
        have h1 : (Q : ℝ) * Real.sqrt (X : ℝ) ≤ (X : ℝ) / lX ^ (5 * A + 700) := by
          have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
          calc (Q : ℝ) * Real.sqrt (X : ℝ) ≤ Real.sqrt (X : ℝ) / lX ^ (5 * A + 700) * Real.sqrt (X : ℝ) :=
                mul_le_mul_of_nonneg_right hQ_le (Real.sqrt_nonneg _)
            _ = (X : ℝ) / lX ^ (5 * A + 700) := by rw [div_mul_eq_mul_div, hsq]
        calc lX ^ (4 * A + 613) * ((Q : ℝ) * Real.sqrt (X : ℝ))
            ≤ lX ^ (4 * A + 613) * ((X : ℝ) / lX ^ (5 * A + 700)) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (X : ℝ) * (lX ^ (4 * A + 613) / lX ^ (5 * A + 700)) := by ring
          _ ≤ (X : ℝ) / lX ^ A := by
              rw [← Real.rpow_sub hlX0, div_eq_mul_inv (X : ℝ), ← Real.rpow_neg hlX0.le]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlX1 (by linarith only [hA])) hXpos.le
      have ht2 : lX ^ (4 * A + 613) * Real.sqrt ((X : ℝ) * (M_max : ℝ)) ≤ (X : ℝ) / lX ^ A := by
        have hsq : Real.sqrt ((X : ℝ) * (M_max : ℝ)) ≤ (X : ℝ) ^ (1 - δ / 2) := by
          calc Real.sqrt ((X : ℝ) * (M_max : ℝ)) ≤ Real.sqrt ((X : ℝ) * (X : ℝ) ^ (1 - δ)) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hM_le hXpos.le)
            _ = (X : ℝ) ^ (1 - δ / 2) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hXpos.le (by linarith only [hδ2]),
                  ← Real.rpow_mul hXpos.le]; congr 1; ring
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right hsq (by positivity)).trans
          (hX_pow_save (δ / 2) (by linarith only [hδ]) (4 * A + 613) (by linarith only [hA]) (by linarith only [hA]))
      have ht3 : lX ^ (4 * A + 613) * Real.sqrt ((X : ℝ) * (K_max : ℝ)) ≤ (X : ℝ) / lX ^ A := by
        have hsq : Real.sqrt ((X : ℝ) * (K_max : ℝ)) ≤ (X : ℝ) ^ (1 - δ / 2) := by
          calc Real.sqrt ((X : ℝ) * (K_max : ℝ)) ≤ Real.sqrt ((X : ℝ) * (X : ℝ) ^ (1 - δ)) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hK_le hXpos.le)
            _ = (X : ℝ) ^ (1 - δ / 2) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hXpos.le (by linarith only [hδ2]),
                  ← Real.rpow_mul hXpos.le]; congr 1; ring
        rw [mul_comm]
        exact (mul_le_mul_of_nonneg_right hsq (by positivity)).trans
          (hX_pow_save (δ / 2) (by linarith only [hδ]) (4 * A + 613) (by linarith only [hA]) (by linarith only [hA]))
      have ht4 : lX ^ (4 * A + 613) * ((X : ℝ) / (L₀ : ℝ)) ≤ 2 * ((X : ℝ) / lX ^ A) := by
        have hinv : (X : ℝ) / (L₀ : ℝ) ≤ 2 * ((X : ℝ) / lX ^ (5 * A + 700)) := by
          calc (X : ℝ) / (L₀ : ℝ) ≤ (X : ℝ) / (lX ^ (5 * A + 700) / 2) :=
                div_le_div_of_nonneg_left hXpos.le (by positivity) hL₀_ge_half
            _ = 2 * ((X : ℝ) / lX ^ (5 * A + 700)) := by ring
        calc lX ^ (4 * A + 613) * ((X : ℝ) / (L₀ : ℝ))
            ≤ lX ^ (4 * A + 613) * (2 * ((X : ℝ) / lX ^ (5 * A + 700))) := mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = 2 * ((X : ℝ) * (lX ^ (4 * A + 613) / lX ^ (5 * A + 700))) := by ring
          _ ≤ 2 * ((X : ℝ) / lX ^ A) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              rw [← Real.rpow_sub hlX0, div_eq_mul_inv (X : ℝ), ← Real.rpow_neg hlX0.le]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlX1 (by linarith only [hA])) hXpos.le
      have h40 : (40 : ℝ) ^ 12 ≤ (40 : ℝ) ^ (80 : ℝ) := by
        rw [← Real.rpow_natCast (40 : ℝ) 12]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h40_80_nn : (0 : ℝ) ≤ (40 : ℝ) ^ (80 : ℝ) := Real.rpow_nonneg (by norm_num) 80
      calc (4 * (40 * lX) ^ 2) * ((10 ^ 8 : ℝ) * C_α * C_β * (J : ℝ) * (20 * L) ^ 10 *
            ((Q : ℝ) * Real.sqrt (X : ℝ) + Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
              Real.sqrt ((X : ℝ) * (K_max : ℝ)) + (X : ℝ) / (L₀ : ℝ)))
          ≤ (4 * (40 * lX) ^ 2) * ((10 ^ 8 : ℝ) * C_α * C_β * (4 * lX ^ (4 * A + 601)) * (40 * lX) ^ 10 *
              ((Q : ℝ) * Real.sqrt (X : ℝ) + Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
                Real.sqrt ((X : ℝ) * (K_max : ℝ)) + (X : ℝ) / (L₀ : ℝ))) := by gcongr
        _ = (16 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ 12 * C_α * C_β) *
              (((lX ^ (4 * A + 601)) * lX ^ 12) *
                ((Q : ℝ) * Real.sqrt (X : ℝ) + Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
                  Real.sqrt ((X : ℝ) * (K_max : ℝ)) + (X : ℝ) / (L₀ : ℝ))) := by ring
        _ = (16 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ 12 * C_α * C_β) *
              (lX ^ (4 * A + 613) * ((Q : ℝ) * Real.sqrt (X : ℝ)) +
               lX ^ (4 * A + 613) * Real.sqrt ((X : ℝ) * (M_max : ℝ)) +
               lX ^ (4 * A + 613) * Real.sqrt ((X : ℝ) * (K_max : ℝ)) +
               lX ^ (4 * A + 613) * ((X : ℝ) / (L₀ : ℝ))) := by rw [hE_eq]; ring
        _ ≤ (16 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ 12 * C_α * C_β) * (5 * ((X : ℝ) / lX ^ A)) :=
            mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2, ht3, ht4]) (by positivity)
        _ = (80 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ 12 * C_α * C_β) * ((X : ℝ) / lX ^ A) := by ring
        _ ≤ (10 ^ 12 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw) * ((X : ℝ) / lX ^ A) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h1 : 80 * (10 ^ 8 : ℝ) ≤ 10 ^ 12 := by norm_num
            have h2 : 80 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ 12 ≤ 10 ^ 12 * (40 : ℝ) ^ (80 : ℝ) :=
              mul_le_mul h1 h40 (pow_nonneg (by norm_num) 12) (by norm_num)
            have h3 : 80 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ 12 * C_α * C_β ≤ 10 ^ 12 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hCα0.le) hCβ0.le
            calc 80 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ 12 * C_α * C_β
                = (80 * (10 ^ 8 : ℝ) * (40 : ℝ) ^ 12 * C_α * C_β) * 1 := (mul_one _).symm
              _ ≤ (10 ^ 12 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β) * C_sw :=
                mul_le_mul h3 hCsw zero_le_one
                  (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h40_80_nn) hCα0.le) hCβ0.le)
    -- Piece 3 bound × outer ≤ 10^10 * 40^80 * C_α * C_β * C_sw * X / lX^A
    have hP3_final : (4 * (40 * lX) ^ 2) * (20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 8 *
        (C_sw * ((X : ℝ) / lX ^ (10 * A + 1400) + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L) +
         C_β * (M_max : ℝ))) ≤
        10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A) := by
      have hpow8 : (20 * L) ^ 8 ≤ (40 * lX) ^ 8 := pow_le_pow_left₀ (by linarith only [hlX0, hL_le] : 0 ≤ 20 * L) h20L_le 8
      have hE_eq : lX ^ (5 * A + 700) * lX ^ (4 * A + 601) * lX ^ 10 = lX ^ (9 * A + 1311) := by
        rw [← Real.rpow_add hlX0, ← Real.rpow_natCast lX 10, ← Real.rpow_add hlX0]; congr 1; push_cast; ring
      have ht1 : lX ^ (9 * A + 1311) * ((X : ℝ) / lX ^ (10 * A + 1400)) ≤ (X : ℝ) / lX ^ A := by
        calc lX ^ (9 * A + 1311) * ((X : ℝ) / lX ^ (10 * A + 1400))
            = (X : ℝ) * (lX ^ (9 * A + 1311) / lX ^ (10 * A + 1400)) := by ring
          _ ≤ (X : ℝ) / lX ^ A := by
              rw [← Real.rpow_sub hlX0, div_eq_mul_inv (X : ℝ), ← Real.rpow_neg hlX0.le]
              exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hlX1 (by linarith only [hA])) hXpos.le
      have ht2 : lX ^ (9 * A + 1311) * ((M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L) ≤ 2 * ((X : ℝ) / lX ^ A) := by
        have hM_mul : (M_max : ℝ) * (X : ℝ) ^ (δ / 2) ≤ (X : ℝ) ^ (1 - δ / 2) := by
          calc (M_max : ℝ) * (X : ℝ) ^ (δ / 2) ≤ (X : ℝ) ^ (1 - δ) * (X : ℝ) ^ (δ / 2) :=
                mul_le_mul_of_nonneg_right hM_le (by positivity)
            _ = (X : ℝ) ^ (1 - δ / 2) := by rw [← Real.rpow_add hXpos]; congr 1; ring
        have hLcomb : lX ^ (9 * A + 1311) * lX = lX ^ (9 * A + 1312) := by
          rw [← Real.rpow_add_one hlX0.ne']; congr 1; ring
        calc lX ^ (9 * A + 1311) * ((M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L)
            ≤ lX ^ (9 * A + 1311) * ((X : ℝ) ^ (1 - δ / 2) * (2 * lX)) := by gcongr
          _ = 2 * ((X : ℝ) ^ (1 - δ / 2) * (lX ^ (9 * A + 1311) * lX)) := by ring
          _ = 2 * ((X : ℝ) ^ (1 - δ / 2) * lX ^ (9 * A + 1312)) := by rw [hLcomb]
          _ ≤ 2 * ((X : ℝ) / lX ^ A) := mul_le_mul_of_nonneg_left
              (hX_pow_save (δ / 2) (by linarith only [hδ]) (9 * A + 1312) (by linarith only [hA]) (by linarith only [hA]))
              (by norm_num)
      have ht3 : lX ^ (9 * A + 1311) * (M_max : ℝ) ≤ (X : ℝ) / lX ^ A := by
        calc lX ^ (9 * A + 1311) * (M_max : ℝ)
            ≤ (X : ℝ) ^ (1 - δ) * lX ^ (9 * A + 1311) := by
              rw [mul_comm]; exact mul_le_mul_of_nonneg_right hM_le (by positivity)
          _ ≤ (X : ℝ) / lX ^ A :=
              hX_pow_save δ (by linarith only [hδ]) (9 * A + 1311) (by linarith only [hA]) (by linarith only [hA])
      have h40 : (40 : ℝ) ^ 10 ≤ (40 : ℝ) ^ (80 : ℝ) := by
        rw [← Real.rpow_natCast (40 : ℝ) 10]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      calc (4 * (40 * lX) ^ 2) * (20 * (L₀ : ℝ) * (J : ℝ) * C_α * (20 * L) ^ 8 *
              (C_sw * ((X : ℝ) / lX ^ (10 * A + 1400) + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L) + C_β * (M_max : ℝ)))
          ≤ (4 * (40 * lX) ^ 2) * (20 * lX ^ (5 * A + 700) * (4 * lX ^ (4 * A + 601)) * C_α * (40 * lX) ^ 8 *
              (C_sw * C_β * ((X : ℝ) / lX ^ (10 * A + 1400) + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L) +
               C_sw * C_β * (M_max : ℝ))) := by
            have hsw1 : C_sw ≤ C_sw * C_β := by nlinarith only [hCsw, hCβ]
            have hβ1 : C_β ≤ C_sw * C_β := by nlinarith only [hCsw, hCβ]
            gcongr
        _ = (320 * (40 : ℝ) ^ 10 * C_α * C_β * C_sw) *
              ((lX ^ (5 * A + 700) * lX ^ (4 * A + 601) * lX ^ 10) *
                ((X : ℝ) / lX ^ (10 * A + 1400) + (M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L + (M_max : ℝ))) := by ring
        _ = (320 * (40 : ℝ) ^ 10 * C_α * C_β * C_sw) *
              (lX ^ (9 * A + 1311) * ((X : ℝ) / lX ^ (10 * A + 1400)) +
               lX ^ (9 * A + 1311) * ((M_max : ℝ) * (X : ℝ) ^ (δ / 2) * L) +
               lX ^ (9 * A + 1311) * (M_max : ℝ)) := by rw [hE_eq]; ring
        _ ≤ (320 * (40 : ℝ) ^ 10 * C_α * C_β * C_sw) * (4 * ((X : ℝ) / lX ^ A)) :=
            mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2, ht3]) (by positivity)
        _ = (1280 * (40 : ℝ) ^ 10 * C_α * C_β * C_sw) * ((X : ℝ) / lX ^ A) := by ring
        _ ≤ (10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw) * ((X : ℝ) / lX ^ A) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have h1 : (1280 : ℝ) ≤ 10 ^ 10 := by norm_num
            have h2 : 1280 * (40 : ℝ) ^ 10 ≤ 10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) :=
              mul_le_mul h1 h40 (pow_nonneg (by norm_num) 10) (by norm_num)
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hCα0.le) hCβ0.le) hCsw0.le
    -- Final combination
    have hcomb : ∑ d ∈ (gPrimaryBall Q).filter (fun d => IsCoprime a d),
          ‖gBilinearCongSum X M_max K_max α β d a - gBilinearMainSum X M_max K_max α β d‖ ≤
        10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A) +
        10 ^ 12 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A) +
        10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A) := by
      refine hred.trans ((mul_le_mul houter hsplit_tot
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
          (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
            (by
              split_ifs
              · exact le_rfl
              · exact Finset.sum_nonneg fun _ _ => norm_nonneg _)))
        (by positivity)).trans ?_)
      rw [mul_add, mul_add]
      have h1 := mul_le_mul_of_nonneg_left hP3 (by positivity : (0 : ℝ) ≤ 4 * (40 * lX) ^ 2)
      have h2 := mul_le_mul_of_nonneg_left hP2 (by positivity : (0 : ℝ) ≤ 4 * (40 * lX) ^ 2)
      have h3 := mul_le_mul_of_nonneg_left hP1 (by positivity : (0 : ℝ) ≤ 4 * (40 * lX) ^ 2)
      linarith only [h1, h2, h3, hP1_final, hP2_final, hP3_final]
    refine hcomb.trans ?_
    have hcoeff : (10 ^ 10 : ℝ) * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw +
        10 ^ 12 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw +
        10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw ≤ Cbig := by
      dsimp only [Cbig]
      have hnn : 0 ≤ (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw :=
        mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) 80) hCα0.le) hCβ0.le) hCsw0.le
      nlinarith only [hnn]
    have hfactor : ∀ k : ℝ,
        10 ^ 10 * k * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A) +
          10 ^ 12 * k * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A) +
          10 ^ 10 * k * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A) =
        (10 ^ 10 * k * C_α * C_β * C_sw +
          10 ^ 12 * k * C_α * C_β * C_sw +
          10 ^ 10 * k * C_α * C_β * C_sw) * ((X : ℝ) / lX ^ A) := fun _ => by ring
    calc (10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A) +
            10 ^ 12 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A) +
            10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw * ((X : ℝ) / lX ^ A))
        = (10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw +
            10 ^ 12 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw +
            10 ^ 10 * (40 : ℝ) ^ (80 : ℝ) * C_α * C_β * C_sw) * ((X : ℝ) / lX ^ A) := hfactor _
      _ ≤ Cbig * ((X : ℝ) / lX ^ A) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ ≤ max Csmall Cbig * ((X : ℝ) / lX ^ A) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      _ = max Csmall Cbig * (X : ℝ) / lX ^ A := (mul_div_assoc _ _ _).symm

end

end Zneg2Chen