import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.HeckeSeries
import Conjectures.Goldbach.AgfRealZsqrtElevenHinzTpChenTheorem.HeckeSiegelBase

-- Adapted from AntZsqrt3HinzTotallyPositiveChenV2/HeckeSiegel.lean (hengbote, 3b82b896a, Apache-2.0).
-- The discriminant-44 version uses new arithmetic and compatible estimates.
/- Adapted from ZS3Siegel1b in AntZsqrt3RademacherMitsuiTernary at fbf7a1ce84. -/
section
namespace ZS3Mitsui

open Complex Real Filter Topology Set Finset MeasureTheory
open scoped BigOperators

noncomputable section

theorem zs3_primes_inv_sum_unbounded (B : ℝ) :
    ∃ L : ℕ, 2 ≤ L ∧ B ≤ ∑ p ∈ qRepPrimes L, (1 : ℝ) / (qnorm p : ℝ) := by
  obtain ⟨C, hC_pos, hPIT⟩ := zs3_prime_ideal_theorem 2 (by norm_num)
  have hpow_le : ∀ X : ℕ, 2 ≤ X →
      (∑ x ∈ qRepBall X, qLambda x) - (∑ p ∈ qRepPrimes X, Real.log (qnorm p : ℝ)) ≤
        480 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ) + 1) ^ 2 := by
    intro X hX
    have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hsub : qRepPrimes X ⊆ qRepBall X := fun p hp =>
      mem_qRepBall.mpr ⟨(mem_qRepPrimes.mp hp).1, (mem_qRepPrimes.mp hp).2.2⟩
    have hprim_eq : ∑ p ∈ qRepPrimes X, Real.log (qnorm p : ℝ) =
        ∑ p ∈ qRepPrimes X, qLambda p :=
      Finset.sum_congr rfl fun p hp => (qLambda_prime (mem_qRepPrimes.mp hp).2.1).symm
    rw [hprim_eq, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
    let S := (qRepBall X \ qRepPrimes X).filter (fun z => qLambda z ≠ 0)
    have hsumS : ∑ x ∈ qRepBall X \ qRepPrimes X, qLambda x = ∑ x ∈ S, qLambda x := by
      dsimp [S]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => by by_cases h : qLambda z = 0 <;> simp [h]
    rw [hsumS]
    let R : ℕ := ⌊Real.sqrt (X : ℝ)⌋₊
    let K : ℕ := Nat.log 2 X + 1
    let img : Finset ZS3 :=
      (qRepBall R).biUnion fun p => (Finset.Icc 2 K).image fun k => toRep (p ^ k)
    have hS_sub : S ⊆ img := by
      intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hz_diff, hlam⟩
      rcases Finset.mem_sdiff.mp hz_diff with ⟨hzB, hz_notp⟩
      rcases mem_qRepBall.mp hzB with ⟨hzp, hzn⟩
      have hex : ∃ (p : ZS3) (k : ℕ), IsRep p ∧ Prime p ∧ 1 ≤ k ∧ Associated (p ^ k) z := by
        by_contra hno; unfold qLambda at hlam; rw [dite_eq_right hno] at hlam; exact hlam rfl
      rcases hex with ⟨p, k, hp1, hp2, hk1, hass⟩
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk_eq : k = 1 := by omega
        subst hk_eq; rw [pow_one] at hass
        have hz_prime : Prime z := hass.prime_iff.mp hp2
        exact hz_notp (mem_qRepPrimes.mpr ⟨hzp, hz_prime, hzn⟩)
      have hgn_pow : qnorm p ^ k = qnorm z := by rw [← qnorm_pow, qnorm_eq_of_associated hass]
      have h4 : 2 ≤ qnorm p := two_le_qnorm_of_prime hp2
      have hpn_le_R : qnorm p ≤ R := by
        have hsq : qnorm p ^ 2 ≤ X := by
          calc qnorm p ^ 2 ≤ qnorm p ^ k := Nat.pow_le_pow_right (by omega) hk2
            _ = qnorm z := hgn_pow
            _ ≤ X := hzn
        have hsqR : (qnorm p : ℝ) ^ 2 ≤ (X : ℝ) := by exact_mod_cast hsq
        have hle_sqrt : (qnorm p : ℝ) ≤ Real.sqrt (X : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) hXpos.le]; exact hsqR
        exact Nat.le_floor hle_sqrt
      have hk_le_K : k ≤ K := by
        have h2k : 2 ^ k ≤ X := by
          calc 2 ^ k ≤ qnorm p ^ k := Nat.pow_le_pow_left (by omega) k
            _ = qnorm z := hgn_pow
            _ ≤ X := hzn
        have := Nat.le_log_of_pow_le (by norm_num) h2k
        dsimp [K]; omega
      have hz_eq : toRep (p ^ k) = z :=
        (toRep_eq_iff_associated.mpr hass).trans (toRep_eq_of_isRep hzp)
      exact Finset.mem_biUnion.mpr ⟨p, mem_qRepBall.mpr ⟨hp1, hpn_le_R⟩,
        Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk2, hk_le_K⟩, hz_eq⟩⟩
    have hcard_img : (img.card : ℝ) ≤ 240 * Real.sqrt (X : ℝ) * (2 * Real.log (X : ℝ) + 1) := by
      have h1 : img.card ≤ (qRepBall R).card * K := by
        calc img.card ≤ ∑ p ∈ qRepBall R, ((Finset.Icc 2 K).image fun k => toRep (p ^ k)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _p ∈ qRepBall R, (Finset.Icc 2 K).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
          _ ≤ ∑ _p ∈ qRepBall R, K := Finset.sum_le_sum fun _ _ => by simp
          _ = (qRepBall R).card * K := by simp
      have hcard_R : ((qRepBall R).card : ℝ) ≤ 240 * Real.sqrt (X : ℝ) := by
        by_cases hR0 : R = 0
        · rw [hR0, qRepBall_zero]; simp
        · calc ((qRepBall R).card : ℝ) ≤ 240 * (R : ℝ) := card_qRepBall_le_linear (Nat.pos_of_ne_zero hR0)
            _ ≤ 240 * Real.sqrt (X : ℝ) := mul_le_mul_of_nonneg_left (Nat.floor_le (Real.sqrt_nonneg _)) (by norm_num)
      have hK_le : (K : ℝ) ≤ 2 * Real.log (X : ℝ) + 1 := by
        dsimp [K]; push_cast
        have h2log : (2 : ℝ) ^ Nat.log 2 X ≤ (X : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
        have hlog := Real.log_le_log (by positivity) h2log
        rw [Real.log_pow] at hlog
        have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
          have h := Real.exp_one_lt_d9
          have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
            nlinarith only [h, hsq, Real.exp_pos (1 / 2 : ℝ)]
          have hl := Real.log_le_log (Real.exp_pos _) h2
          rwa [Real.log_exp] at hl
        nlinarith only [hlog, hlog2_ge, Nat.cast_nonneg (α := ℝ) (Nat.log 2 X)]
      have h1r : (img.card : ℝ) ≤ ((qRepBall R).card : ℝ) * (K : ℝ) := by exact_mod_cast h1
      exact h1r.trans (mul_le_mul hcard_R hK_le (Nat.cast_nonneg _) (by positivity))
    calc ∑ x ∈ S, qLambda x
        ≤ ∑ _x ∈ S, Real.log (X : ℝ) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hzB := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz).1).1
          rcases mem_qRepBall.mp hzB with ⟨hzp, hzn⟩
          have hgn_pos : (0 : ℝ) < (qnorm z : ℝ) := by exact_mod_cast (qnorm_pos_iff z).mpr hzp.ne_zero
          exact (qLambda_le_log_qnorm hzp.ne_zero).trans (Real.log_le_log hgn_pos (by exact_mod_cast hzn))
      _ = (S.card : ℝ) * Real.log (X : ℝ) := by simp
      _ ≤ (img.card : ℝ) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hS_sub) hlogX_pos.le
      _ ≤ (240 * Real.sqrt (X : ℝ) * (2 * Real.log (X : ℝ) + 1)) * Real.log (X : ℝ) :=
          mul_le_mul_of_nonneg_right hcard_img hlogX_pos.le
      _ ≤ 480 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ) + 1) ^ 2 := by
          have hnn : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
          nlinarith only [hnn, hlogX_pos]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev_log : ∀ᶠ x : ℝ in atTop,
      (Real.log x + 1) ^ 2 ≤ x ^ (1 / 4 : ℝ) ∧ C / (Real.log x) ^ 2 ≤ 1 / 16 ∧ 480 ≤ (1 / 16 : ℝ) * x ^ (1 / 4 : ℝ) := by
    have h2 : ∀ᶠ x : ℝ in atTop, C / (Real.log x) ^ 2 ≤ 1 / 16 := by
      filter_upwards [eventually_gt_atTop (Real.exp (Real.sqrt (16 * C) + 1))] with x hx
      have hlog : Real.sqrt (16 * C) + 1 < Real.log x := by
        have := Real.log_lt_log (Real.exp_pos _) hx; rwa [Real.log_exp] at this
      have hlog_pos : 0 < Real.log x := by linarith only [hlog, Real.sqrt_nonneg (16 * C)]
      have hsq : 16 * C ≤ (Real.log x) ^ 2 := by
        have h1 : Real.sqrt (16 * C) ^ 2 = 16 * C := Real.sq_sqrt (by positivity)
        have h2 : 0 ≤ Real.sqrt (16 * C) := Real.sqrt_nonneg _
        nlinarith only [h1, h2, hlog]
      rw [div_le_iff₀ (by positivity)]
      linarith only [hsq]
    have h3 : ∀ᶠ x : ℝ in atTop, 480 ≤ (1 / 16 : ℝ) * x ^ (1 / 4 : ℝ) := by
      filter_upwards [eventually_ge_atTop ((7680 : ℝ) ^ 4)] with x hx
      have h1 : (7680 : ℝ) ≤ x ^ (1 / 4 : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) hx (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rw [← Real.rpow_natCast (7680 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at this
        norm_num at this; exact this
      linarith only [h1]
    filter_upwards [OAI.LargePrimeGaps.eventually_log_rpow_le_rpow 3 (by norm_num : (0 : ℝ) < 1 / 4),
      eventually_ge_atTop (Real.exp 3), h2, h3] with x hx1 hx2 hx3 hx4
    have hlog3 : 3 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos 3) hx2; rwa [Real.log_exp] at this
    have hsq3 : (Real.log x + 1) ^ 2 ≤ (Real.log x) ^ 3 := by
      nlinarith only [hlog3]
    refine ⟨hsq3.trans (by simpa [Real.rpow_natCast] using hx1), hx3, hx4⟩
  rw [Filter.eventually_atTop] at hev_log
  obtain ⟨X₀, hX₀⟩ := hev_log
  let J₀ : ℕ := max 4 (Nat.log 2 (⌈max X₀ 2⌉₊ + 1) + 2)
  have hshell : ∀ j : ℕ, J₀ ≤ j →
      (1 / (4 * Real.log 2)) * (1 / ((j + 1 : ℕ) : ℝ)) ≤
        ∑ p ∈ qRepPrimes (2 ^ (j + 1)) \ qRepPrimes (2 ^ j), (1 : ℝ) / (qnorm p : ℝ) := by
    intro j hj
    have hj4 : 4 ≤ j := le_trans (le_max_left _ _) hj
    have h2j_ge2 : 2 ≤ 2 ^ j := by
      have : 2 ^ 1 ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have h2j1_ge2 : 2 ≤ 2 ^ (j + 1) := by omega
    have h2j_ge_X0 : X₀ ≤ ((2 ^ j : ℕ) : ℝ) := by
      have h1 : Nat.log 2 (⌈max X₀ 2⌉₊ + 1) + 1 < j := by
        have := le_trans (le_max_right _ _) hj; omega
      have h2 : ⌈max X₀ 2⌉₊ + 1 < 2 ^ j :=
        lt_of_lt_of_le (Nat.lt_pow_succ_log_self (by norm_num) _) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have h3 : (⌈max X₀ 2⌉₊ : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌈max X₀ 2⌉₊ ≤ 2 ^ j)
      exact (le_max_left X₀ 2).trans ((Nat.le_ceil _).trans h3)
    have h2j1_ge_X0 : X₀ ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by
      refine h2j_ge_X0.trans ?_
      exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (by omega : j ≤ j + 1))
    have hup : ∑ p ∈ qRepPrimes (2 ^ j), Real.log (qnorm p : ℝ) ≤ (17 / 16 : ℝ) * ((2 ^ j : ℕ) : ℝ) := by
      have hpit := (abs_le.mp (hPIT (2 ^ j) h2j_ge2)).2
      have hsub : qRepPrimes (2 ^ j) ⊆ qRepBall (2 ^ j) := fun p hp =>
        mem_qRepBall.mpr ⟨(mem_qRepPrimes.mp hp).1, (mem_qRepPrimes.mp hp).2.2⟩
      have hprim_le : ∑ p ∈ qRepPrimes (2 ^ j), Real.log (qnorm p : ℝ) ≤
          ∑ x ∈ qRepBall (2 ^ j), qLambda x := by
        have h1 : ∑ p ∈ qRepPrimes (2 ^ j), Real.log (qnorm p : ℝ) =
            ∑ p ∈ qRepPrimes (2 ^ j), qLambda p :=
          Finset.sum_congr rfl fun p hp => (qLambda_prime (mem_qRepPrimes.mp hp).2.1).symm
        rw [h1]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => qLambda_nonneg x
      have hc := (hX₀ _ h2j_ge_X0).2.1
      have hdiv : C * ((2 ^ j : ℕ) : ℝ) / (Real.log ((2 ^ j : ℕ) : ℝ)) ^ 2 ≤ (1 / 16 : ℝ) * ((2 ^ j : ℕ) : ℝ) := by
        rw [show C * ((2 ^ j : ℕ) : ℝ) / (Real.log ((2 ^ j : ℕ) : ℝ)) ^ 2 =
          (C / (Real.log ((2 ^ j : ℕ) : ℝ)) ^ 2) * ((2 ^ j : ℕ) : ℝ) by ring]
        exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
      rw [Real.rpow_two] at hpit
      linarith only [hprim_le, hpit, hdiv]
    have hlo : (7 / 8 : ℝ) * ((2 ^ (j + 1) : ℕ) : ℝ) ≤
        ∑ p ∈ qRepPrimes (2 ^ (j + 1)), Real.log (qnorm p : ℝ) := by
      have hpit := (abs_le.mp (hPIT (2 ^ (j + 1)) h2j1_ge2)).1
      rw [Real.rpow_two] at hpit
      obtain ⟨hlog_le, hc, h120⟩ := hX₀ _ h2j1_ge_X0
      have hpos : (0 : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) := by positivity
      have hdiv : C * ((2 ^ (j + 1) : ℕ) : ℝ) / (Real.log ((2 ^ (j + 1) : ℕ) : ℝ)) ^ 2 ≤
          (1 / 16 : ℝ) * ((2 ^ (j + 1) : ℕ) : ℝ) := by
        rw [show C * ((2 ^ (j + 1) : ℕ) : ℝ) / (Real.log ((2 ^ (j + 1) : ℕ) : ℝ)) ^ 2 =
          (C / (Real.log ((2 ^ (j + 1) : ℕ) : ℝ)) ^ 2) * ((2 ^ (j + 1) : ℕ) : ℝ) by ring]
        exact mul_le_mul_of_nonneg_right hc hpos.le
      have hpow := hpow_le (2 ^ (j + 1)) h2j1_ge2
      have hpow2 : 480 * Real.sqrt ((2 ^ (j + 1) : ℕ) : ℝ) * (Real.log ((2 ^ (j + 1) : ℕ) : ℝ) + 1) ^ 2 ≤
          (1 / 16 : ℝ) * ((2 ^ (j + 1) : ℕ) : ℝ) := by
        set y : ℝ := ((2 ^ (j + 1) : ℕ) : ℝ)
        have hcomb : Real.sqrt y * (y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ)) = y := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
          norm_num
        calc 480 * Real.sqrt y * (Real.log y + 1) ^ 2
            ≤ ((1 / 16 : ℝ) * y ^ (1 / 4 : ℝ)) * Real.sqrt y * y ^ (1 / 4 : ℝ) := by
              have h1 := mul_le_mul_of_nonneg_right h120 (Real.sqrt_nonneg y)
              exact mul_le_mul h1 hlog_le (sq_nonneg _) (by positivity)
          _ = (1 / 16 : ℝ) * (Real.sqrt y * (y ^ (1 / 4 : ℝ) * y ^ (1 / 4 : ℝ))) := by ring
          _ = (1 / 16 : ℝ) * y := by rw [hcomb]
      linarith only [hpit, hdiv, hpow, hpow2]
    have hsub_p : qRepPrimes (2 ^ j) ⊆ qRepPrimes (2 ^ (j + 1)) := fun p hp =>
      mem_qRepPrimes.mpr ⟨(mem_qRepPrimes.mp hp).1, (mem_qRepPrimes.mp hp).2.1,
        (mem_qRepPrimes.mp hp).2.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
    have hdiff_sum : (1 / 2 : ℝ) * ((2 ^ j : ℕ) : ℝ) ≤
        ∑ p ∈ qRepPrimes (2 ^ (j + 1)) \ qRepPrimes (2 ^ j), Real.log (qnorm p : ℝ) := by
      have hadd := Finset.sum_sdiff hsub_p (f := fun p => Real.log (qnorm p : ℝ))
      have h2j1_eq : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) := by
        rw [pow_succ]; push_cast; ring
      linarith only [hadd, hlo, hup, h2j1_eq]
    have hterm_le : ∀ p ∈ qRepPrimes (2 ^ (j + 1)) \ qRepPrimes (2 ^ j),
        Real.log (qnorm p : ℝ) ≤ (((2 ^ (j + 1) : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2)) *
          ((1 : ℝ) / (qnorm p : ℝ)) := by
      intro p hp
      have hp1 := mem_qRepPrimes.mp (Finset.mem_sdiff.mp hp).1
      have hgn_pos : (0 : ℝ) < (qnorm p : ℝ) := by exact_mod_cast (qnorm_pos_iff p).mpr hp1.1.ne_zero
      have hgn_le : (qnorm p : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) := by exact_mod_cast hp1.2.2
      have hlog_le : Real.log (qnorm p : ℝ) ≤ ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
        calc Real.log (qnorm p : ℝ) ≤ Real.log ((2 ^ (j + 1) : ℕ) : ℝ) := Real.log_le_log hgn_pos hgn_le
          _ = ((j + 1 : ℕ) : ℝ) * Real.log 2 := by rw [Nat.cast_pow, Real.log_pow]; norm_num
      have h1_le : (1 : ℝ) ≤ ((2 ^ (j + 1) : ℕ) : ℝ) / (qnorm p : ℝ) := (one_le_div hgn_pos).mpr hgn_le
      calc Real.log (qnorm p : ℝ)
          ≤ (((j + 1 : ℕ) : ℝ) * Real.log 2) * 1 := by linarith only [hlog_le]
        _ ≤ (((j + 1 : ℕ) : ℝ) * Real.log 2) * (((2 ^ (j + 1) : ℕ) : ℝ) / (qnorm p : ℝ)) :=
            mul_le_mul_of_nonneg_left h1_le (by positivity)
        _ = (((2 ^ (j + 1) : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2)) * ((1 : ℝ) / (qnorm p : ℝ)) := by ring
    have hsum_le := Finset.sum_le_sum hterm_le
    rw [← Finset.mul_sum] at hsum_le
    have hcomb := hdiff_sum.trans hsum_le
    have h2j1_eq : ((2 ^ (j + 1) : ℕ) : ℝ) = 2 * ((2 ^ j : ℕ) : ℝ) := by rw [pow_succ]; push_cast; ring
    have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
    have hden_pos : (0 : ℝ) < ((2 ^ (j + 1) : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2) := by positivity
    have hcomb' : (1 / 2 : ℝ) * ((2 ^ j : ℕ) : ℝ) /
        (((2 ^ (j + 1) : ℕ) : ℝ) * (((j + 1 : ℕ) : ℝ) * Real.log 2)) ≤
        ∑ p ∈ qRepPrimes (2 ^ (j + 1)) \ qRepPrimes (2 ^ j), (1 : ℝ) / (qnorm p : ℝ) :=
      (div_le_iff₀' hden_pos).mpr hcomb
    refine le_trans ?_ hcomb'
    rw [h2j1_eq]
    have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    field_simp [h2j_pos.ne', hj1_pos.ne', hlog2_pos.ne']
    linarith only
  have hdiv := Real.tendsto_sum_range_one_div_nat_succ_atTop
  rw [Filter.tendsto_atTop_atTop] at hdiv
  obtain ⟨N, hN⟩ := hdiv (4 * Real.log 2 * max B 0 + ∑ k ∈ Finset.range J₀, (1 : ℝ) / ((k + 1 : ℕ) : ℝ))
  let M : ℕ := max N J₀
  refine ⟨2 ^ (M + 1), by
    have : 2 ^ 1 ≤ 2 ^ (M + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega, ?_⟩
  have hsum_shells : ∑ j ∈ Finset.Ico J₀ M,
      ∑ p ∈ qRepPrimes (2 ^ (j + 1)) \ qRepPrimes (2 ^ j), (1 : ℝ) / (qnorm p : ℝ) ≤
      ∑ p ∈ qRepPrimes (2 ^ (M + 1)), (1 : ℝ) / (qnorm p : ℝ) := by
    have htele : ∀ K : ℕ, J₀ ≤ K →
        ∑ j ∈ Finset.Ico J₀ K,
          ∑ p ∈ qRepPrimes (2 ^ (j + 1)) \ qRepPrimes (2 ^ j), (1 : ℝ) / (qnorm p : ℝ) =
        (∑ p ∈ qRepPrimes (2 ^ K), (1 : ℝ) / (qnorm p : ℝ)) -
          (∑ p ∈ qRepPrimes (2 ^ J₀), (1 : ℝ) / (qnorm p : ℝ)) := by
      intro K hK
      induction K with
      | zero =>
        have h0 : J₀ = 0 := by omega
        rw [h0]; simp
      | succ k ih =>
        by_cases hjk : J₀ ≤ k
        · rw [Finset.sum_Ico_succ_top hjk, ih hjk]
          have hsub : qRepPrimes (2 ^ k) ⊆ qRepPrimes (2 ^ (k + 1)) := fun p hp =>
            mem_qRepPrimes.mpr ⟨(mem_qRepPrimes.mp hp).1, (mem_qRepPrimes.mp hp).2.1,
              (mem_qRepPrimes.mp hp).2.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
          have hs := Finset.sum_sdiff hsub (f := fun p => (1 : ℝ) / (qnorm p : ℝ))
          linarith only [hs]
        · have heq : J₀ = k + 1 := by omega
          rw [heq]; simp
    rw [htele M (le_max_right _ _)]
    have hnn : 0 ≤ ∑ p ∈ qRepPrimes (2 ^ J₀), (1 : ℝ) / (qnorm p : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hsubM : qRepPrimes (2 ^ M) ⊆ qRepPrimes (2 ^ (M + 1)) := fun p hp =>
      mem_qRepPrimes.mpr ⟨(mem_qRepPrimes.mp hp).1, (mem_qRepPrimes.mp hp).2.1,
        (mem_qRepPrimes.mp hp).2.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
    have hmono := Finset.sum_le_sum_of_subset_of_nonneg hsubM (f := fun p => (1 : ℝ) / (qnorm p : ℝ))
      fun _ _ _ => by positivity
    linarith only [hnn, hmono]
  have hharm : B ≤ ∑ j ∈ Finset.Ico J₀ M, (1 / (4 * Real.log 2)) * (1 / ((j + 1 : ℕ) : ℝ)) := by
    rw [← Finset.mul_sum]
    have hsplit : ∑ j ∈ Finset.range M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) =
        (∑ j ∈ Finset.range J₀, (1 : ℝ) / ((j + 1 : ℕ) : ℝ)) +
          ∑ j ∈ Finset.Ico J₀ M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) :=
      (Finset.sum_range_add_sum_Ico _ (le_max_right N J₀)).symm
    have hM_ge := hN M (le_max_left N J₀)
    have hM_ge' : 4 * Real.log 2 * max B 0 + ∑ k ∈ Finset.range J₀, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        ∑ j ∈ Finset.range M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hM_ge
    have hIco_ge : 4 * Real.log 2 * max B 0 ≤ ∑ j ∈ Finset.Ico J₀ M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) := by
      linarith only [hM_ge', hsplit]
    calc B ≤ max B 0 := le_max_left B 0
      _ = (1 / (4 * Real.log 2)) * (4 * Real.log 2 * max B 0) := by field_simp [hlog2_pos.ne']
      _ ≤ (1 / (4 * Real.log 2)) * ∑ j ∈ Finset.Ico J₀ M, (1 : ℝ) / ((j + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hIco_ge (by positivity)
  calc B ≤ ∑ j ∈ Finset.Ico J₀ M, (1 / (4 * Real.log 2)) * (1 / ((j + 1 : ℕ) : ℝ)) := hharm
    _ ≤ ∑ j ∈ Finset.Ico J₀ M,
          ∑ p ∈ qRepPrimes (2 ^ (j + 1)) \ qRepPrimes (2 ^ j), (1 : ℝ) / (qnorm p : ℝ) :=
        Finset.sum_le_sum fun j hj => hshell j (Finset.mem_Ico.mp hj).1
    _ ≤ ∑ p ∈ qRepPrimes (2 ^ (M + 1)), (1 : ℝ) / (qnorm p : ℝ) := hsum_shells

theorem psiChar_one_modOne {z : ZS3} (hz : z ≠ 0) : psiChar (1 : QChar 1) false 0 z = 1 := by
  rw [psiChar_one_false_zero one_ne_zero hz, if_pos isCoprime_one_right]

theorem one_add_psiChar_re_nonneg {d : ZS3} (hd : d ≠ 0) {χ : QChar d}
    (heps : qCharEval χ eta = 1) (hχ2 : χ ^ 2 = 1) (a : Bool) (z : ZS3) :
    0 ≤ (1 + psiChar χ a 0 z).re ∧ (1 + psiChar χ a 0 z).im = 0 := by
  have him := psiChar_im_zero_of_quadratic hd heps hχ2 a z
  have hn := norm_psiChar_le_one hd χ a 0 z
  have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans hn)).1
  refine ⟨?_, ?_⟩
  · rw [Complex.add_re, Complex.one_re]; linarith only [hre]
  · rw [Complex.add_im, Complex.one_im, him, add_zero]

theorem qLambdaWeighted_div_log_nonneg {c : ZS3 → ℂ}
    (hc : ∀ z : ZS3, IsRep z → 0 ≤ (c z).re ∧ (c z).im = 0) (n : ℕ) :
    0 ≤ ((∑ z ∈ qRepNormSet n, (qLambda z : ℂ) * c z) / (Real.log (n : ℝ) : ℂ)).re ∧
      ((∑ z ∈ qRepNormSet n, (qLambda z : ℂ) * c z) / (Real.log (n : ℝ) : ℂ)).im = 0 := by
  rw [div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm, Complex.re_ofReal_mul,
    Complex.im_ofReal_mul, Complex.re_sum, Complex.im_sum]
  have hterm : ∀ z ∈ qRepNormSet n,
      0 ≤ ((qLambda z : ℂ) * c z).re ∧ ((qLambda z : ℂ) * c z).im = 0 := by
    intro z hz
    obtain ⟨h1, h2⟩ := hc z (mem_qRepNormSet.mp hz).1
    rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, h2, mul_zero]
    exact ⟨mul_nonneg (qLambda_nonneg z) h1, rfl⟩
  refine ⟨mul_nonneg (inv_nonneg.mpr (Real.log_natCast_nonneg n))
    (Finset.sum_nonneg fun z hz => (hterm z hz).1), ?_⟩
  rw [Finset.sum_eq_zero fun z hz => (hterm z hz).2, mul_zero]

theorem qLogCoeff_one_add_eq {d : ZS3} (χ : QChar d) (a : Bool) (n : ℕ) :
    qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n =
      if n ≤ 1 then 0 else
        (∑ z ∈ qRepNormSet n, (qLambda z : ℂ) * (1 + psiChar χ a 0 z)) /
          (Real.log (n : ℝ) : ℂ) := by
  unfold qLogCoeff
  by_cases hn : n ≤ 1
  · simp only [if_pos hn, add_zero]
  · simp only [if_neg hn]
    rw [← add_div]
    congr 1
    unfold qPrimeCoeff
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [psiChar_one_modOne (mem_qRepNormSet.mp hz).1.ne_zero]
    ring

theorem qLogCoeff_one_add_nonneg {d : ZS3} (hd : d ≠ 0) {χ : QChar d}
    (heps : qCharEval χ eta = 1) (hχ2 : χ ^ 2 = 1) (a : Bool) (n : ℕ) :
    0 ≤ (qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n).re ∧
      (qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n).im = 0 := by
  rw [qLogCoeff_one_add_eq]
  by_cases hn : n ≤ 1
  · simp only [if_pos hn, Complex.zero_re, Complex.zero_im, le_refl, and_self]
  · simp only [if_neg hn]
    exact qLambdaWeighted_div_log_nonneg
      (fun z _ => one_add_psiChar_re_nonneg hd heps hχ2 a z) n

theorem abscissa_qLogCoeff_one_add_lt_two {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) :
    LSeries.abscissaOfAbsConv
      (fun n => qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n) < (2 : ℝ) := by
  have hle : LSeries.abscissaOfAbsConv
      (fun n => qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n) ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun s hs => ?_
    exact (LSeriesSummable_qLogCoeff one_ne_zero (1 : QChar 1) false 0 (s := s) hs).add
      (LSeriesSummable_qLogCoeff hd χ a 0 (s := s) hs)
  exact lt_of_le_of_lt hle (by exact_mod_cast (by norm_num : (1 : ℝ) < 2))

theorem qZeta_mul_qLFunction_eq_exp {d : ZS3} (hd : d ≠ 0) (χ : QChar d) (a : Bool) {s : ℂ}
    (hs : 1 < s.re) :
    qZeta s * qLFunction χ a 0 s =
      Complex.exp
        (LSeries (fun n => qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n) s) := by
  rw [← LSeries_qRepCount_eq_qZeta hs,
    show (fun n => (qRepCount n : ℂ)) = qDirCoeff (1 : QChar 1) false 0 from
      funext fun n => (qDirCoeff_one_zero_modOne n).symm,
    qLFunction_eq_LSeries hd χ a 0 hs,
    LSeries_qDirCoeff_eq_exp_qLogCoeff one_ne_zero (1 : QChar 1) false 0 hs,
    LSeries_qDirCoeff_eq_exp_qLogCoeff hd χ a 0 hs, ← Complex.exp_add]
  congr 1
  exact (LSeries_add (LSeriesSummable_qLogCoeff one_ne_zero (1 : QChar 1) false 0 hs)
    (LSeriesSummable_qLogCoeff hd χ a 0 hs)).symm

open scoped ComplexOrder in
private lemma finite_sum_le_signedTaylorCoeff_LSeries {b : ℕ → ℂ}
    (hb : ∀ n, 0 ≤ b n) (hc : LSeries.abscissaOfAbsConv b < (2 : ℝ))
    (m : ℕ) (S : Finset ℕ) (hS0 : 0 ∉ S) :
    ∑ n ∈ S, (b n).re * (Real.log (n : ℝ)) ^ m / ((m.factorial : ℝ) * (n : ℝ) ^ 2) ≤
      OAI.LargePrimeGaps.signedTaylorCoeff (LSeries b) m := by
  have hc2 : LSeries.abscissaOfAbsConv b < (2 : ℂ).re := by simpa using hc
  unfold OAI.LargePrimeGaps.signedTaylorCoeff
  rw [LSeries_iteratedDeriv m hc2]
  have hsign : (-1 : ℂ) ^ m * (m.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ m * LSeries (LSeries.logMul^[m] b) 2) =
      (((m.factorial : ℝ)⁻¹ : ℝ) : ℂ) * LSeries (LSeries.logMul^[m] b) 2 := by
    have h1 : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; simp
    calc (-1 : ℂ) ^ m * (m.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ m * LSeries (LSeries.logMul^[m] b) 2)
        = ((-1 : ℂ) ^ m * (-1 : ℂ) ^ m) * ((m.factorial : ℂ)⁻¹ * LSeries (LSeries.logMul^[m] b) 2) := by ring
      _ = (((m.factorial : ℝ)⁻¹ : ℝ) : ℂ) * LSeries (LSeries.logMul^[m] b) 2 := by rw [h1, one_mul]; push_cast; ring
  rw [hsign, Complex.re_ofReal_mul]
  have hs_log : LSeriesSummable (LSeries.logMul^[m] b) 2 := by
    apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
    rw [LSeries.abscissaOfAbsConv_logPowMul]
    exact hc2
  rw [LSeries, Complex.re_tsum hs_log]
  have hterm_re : ∀ n : ℕ, (LSeries.term (LSeries.logMul^[m] b) 2 n).re =
      if n = 0 then 0 else (b n).re * (Real.log (n : ℝ)) ^ m / (n : ℝ) ^ 2 := by
    intro n
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · simp only [LSeries.term_of_ne_zero hn, ite_eq_right hn]
      have hiter : ∀ k : ℕ, (LSeries.logMul^[k] b) n = (((Real.log (n : ℝ)) ^ k : ℝ) : ℂ) * b n := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [Function.iterate_succ_apply', LSeries.logMul, ih,
            ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
          push_cast; ring
      have hb_im : (b n).im = 0 := (Complex.nonneg_iff.1 (hb n)).2.symm
      have hb_real : b n = ((b n).re : ℂ) := Complex.ext rfl (by simp [hb_im])
      have hpow2 : (n : ℂ) ^ (2 : ℂ) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by
        rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]; push_cast; rfl
      rw [hiter m, hb_real, hpow2, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
      simp only [Complex.ofReal_re]
      ring
  have hsum_le : ∑ n ∈ S, (LSeries.term (LSeries.logMul^[m] b) 2 n).re ≤
      ∑' n : ℕ, (LSeries.term (LSeries.logMul^[m] b) 2 n).re := by
    refine (Complex.reCLM.hasSum hs_log.hasSum).summable.sum_le_tsum S fun n _ => ?_
    rw [hterm_re n]
    split_ifs with hn
    · exact le_rfl
    · have hb_re : 0 ≤ (b n).re := (Complex.nonneg_iff.1 (hb n)).1
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn)
      positivity
  calc ∑ n ∈ S, (b n).re * (Real.log (n : ℝ)) ^ m / ((m.factorial : ℝ) * (n : ℝ) ^ 2)
      = (m.factorial : ℝ)⁻¹ * ∑ n ∈ S, (LSeries.term (LSeries.logMul^[m] b) 2 n).re := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := fun h => hS0 (h ▸ hn)
        rw [hterm_re n, ite_eq_right hn0]
        field_simp
    _ ≤ (m.factorial : ℝ)⁻¹ * ∑' n : ℕ, (LSeries.term (LSeries.logMul^[m] b) 2 n).re :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)

private lemma tendsto_sum_finset {ι : Type*} [DecidableEq ι] (S : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (h : ∀ i ∈ S, Tendsto (f i) atTop (𝓝 (l i))) :
    Tendsto (fun M => ∑ i ∈ S, f i M) atTop (𝓝 (∑ i ∈ S, l i)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma quadratic_LSeries_divergence_contradiction {d : ZS3} (hd : d ≠ 0)
    {χ : QChar d} (heps : qCharEval χ eta = 1) (hχ2 : χ ^ 2 = 1) (a : Bool) (Mbound : ℝ)
    (hS_bound : ∀ S : Finset ℕ, 0 ∉ S →
      ∑ n ∈ S, (qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n).re *
        (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Mbound) :
    False := by
  let b : ℕ → ℂ := fun n => qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n
  obtain ⟨L, _hL2, hL_ge⟩ := zs3_primes_inv_sum_unbounded (2 * |Mbound| + 10)
  let S : Finset ℕ := (qRepPrimes L).image (fun p => (qnorm p) ^ 2)
  have hS0 : 0 ∉ S := by
    simp only [S, Finset.mem_image, not_exists, not_and]
    intro p hp h0
    have h4 : 2 ≤ qnorm p := two_le_qnorm_of_prime (mem_qRepPrimes.mp hp).2.1
    nlinarith only [h4, h0]
  have hlower : (1 / 2 : ℝ) * ∑ p ∈ qRepPrimes L, (1 : ℝ) / (qnorm p : ℝ) ≤
      ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Finset.mul_sum]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := qRepPrimes L) (t := S)
      (g := fun p => (qnorm p) ^ 2) (fun p hp => Finset.mem_image_of_mem _ hp)
      (f := fun p => (1 / 2 : ℝ) * ((1 : ℝ) / (qnorm p : ℝ)))
    rw [← hfib]
    refine Finset.sum_le_sum fun n hn => ?_
    rcases Finset.mem_image.mp hn with ⟨p0, hp0, rfl⟩
    have hp0_ge4 : 2 ≤ qnorm p0 := two_le_qnorm_of_prime (mem_qRepPrimes.mp hp0).2.1
    have hn_not_le1 : ¬ (qnorm p0) ^ 2 ≤ 1 := by nlinarith only [hp0_ge4]
    have hgn_pos : (0 : ℝ) < qnorm p0 := by exact_mod_cast (by omega : 0 < qnorm p0)
    have hpow_half : (((qnorm p0) ^ 2 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = (1 : ℝ) / (qnorm p0 : ℝ) := by
      rw [Nat.cast_pow, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hgn_pos.le, one_div]
    rw [hpow_half]
    have hfib_eq : ∑ p ∈ (qRepPrimes L).filter (fun p => (qnorm p) ^ 2 = (qnorm p0) ^ 2),
          (1 / 2 : ℝ) * ((1 : ℝ) / (qnorm p : ℝ)) =
        (((qRepPrimes L).filter (fun p => (qnorm p) ^ 2 = (qnorm p0) ^ 2)).card : ℝ) *
          (1 / 2 : ℝ) * ((1 : ℝ) / (qnorm p0 : ℝ)) := by
      have hcongr : ∀ p ∈ (qRepPrimes L).filter (fun p => (qnorm p) ^ 2 = (qnorm p0) ^ 2),
          (1 / 2 : ℝ) * ((1 : ℝ) / (qnorm p : ℝ)) = (1 / 2 : ℝ) * ((1 : ℝ) / (qnorm p0 : ℝ)) := by
        intro p hp
        have hsq : (qnorm p) ^ 2 = (qnorm p0) ^ 2 := (Finset.mem_filter.mp hp).2
        have heq : qnorm p = qnorm p0 := by nlinarith only [hsq]
        rw [heq]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]; ring
    rw [hfib_eq]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have hlog_pos : 0 < Real.log (qnorm p0 : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < qnorm p0))
    have hlog_sq : Real.log (((qnorm p0) ^ 2 : ℕ) : ℝ) = 2 * Real.log (qnorm p0 : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow]; norm_num
    have hb_re_eq : (b ((qnorm p0) ^ 2)).re =
        (∑ z ∈ qRepNormSet ((qnorm p0) ^ 2), qLambda z * (1 + (psiChar χ a 0 z).re)) /
          (2 * Real.log (qnorm p0 : ℝ)) := by
      have hb_eq : b ((qnorm p0) ^ 2) =
          (∑ z ∈ qRepNormSet ((qnorm p0) ^ 2), (qLambda z : ℂ) * (1 + psiChar χ a 0 z)) /
            ((Real.log (((qnorm p0) ^ 2 : ℕ) : ℝ) : ℝ) : ℂ) := by
        dsimp only [b]
        rw [qLogCoeff_one_add_eq, if_neg hn_not_le1]
      rw [hb_eq, div_eq_mul_inv, ← Complex.ofReal_inv, mul_comm,
        Complex.re_ofReal_mul, Complex.re_sum, hlog_sq, ← div_eq_inv_mul]
      congr 1
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Complex.re_ofReal_mul, Complex.add_re, Complex.one_re]
    rw [hb_re_eq, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log (qnorm p0 : ℝ))]
    let T := (qRepPrimes L).filter (fun p => (qnorm p) ^ 2 = (qnorm p0) ^ 2)
    let Timg := T.image (fun p => toRep (p ^ 2))
    have hTimg_sub : Timg ⊆ qRepNormSet ((qnorm p0) ^ 2) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨p, hp, rfl⟩
      have hpp := mem_qRepPrimes.mp (Finset.mem_filter.mp hp).1
      refine mem_qRepNormSet.mpr ⟨toRep_isRep (pow_ne_zero 2 hpp.2.1.ne_zero), ?_⟩
      rw [qnorm_toRep, qnorm_pow, (Finset.mem_filter.mp hp).2]
    have hTimg_inj : Set.InjOn (fun p => toRep (p ^ 2)) (T : Set ZS3) := by
      intro p1 hp1 p2 hp2 heq
      have hpp1 := mem_qRepPrimes.mp (Finset.mem_filter.mp hp1).1
      have hpp2 := mem_qRepPrimes.mp (Finset.mem_filter.mp hp2).1
      have hv1 : qVal (toRep (p1 ^ 2)) p1 = 2 := by
        rw [qVal_toRep (pow_ne_zero 2 hpp1.2.1.ne_zero) hpp1.2.1,
          qVal_pow hpp1.2.1.ne_zero hpp1.2.1, qVal_self_of_prime hpp1.2.1, mul_one]
      have hv2 : qVal (toRep (p2 ^ 2)) p1 = 2 := by dsimp only at heq; rw [← heq, hv1]
      by_contra hne
      rw [qVal_toRep (pow_ne_zero 2 hpp2.2.1.ne_zero) hpp1.2.1,
        qVal_pow hpp2.2.1.ne_zero hpp1.2.1,
        qVal_prime_of_ne hpp2.1 hpp2.2.1 hpp1.1 hpp1.2.1 (Ne.symm hne), mul_zero] at hv2
      omega
    have hterm_nn : ∀ z ∈ qRepNormSet ((qnorm p0) ^ 2),
        0 ≤ qLambda z * (1 + (psiChar χ a 0 z).re) := by
      intro z _
      have hre := (one_add_psiChar_re_nonneg hd heps hχ2 a z).1
      rw [Complex.add_re, Complex.one_re] at hre
      exact mul_nonneg (qLambda_nonneg z) hre
    calc (T.card : ℝ) * (1 / 2 : ℝ) * (2 * Real.log (qnorm p0 : ℝ))
        = (T.card : ℝ) * Real.log (qnorm p0 : ℝ) := by ring
      _ = ∑ _p ∈ T, Real.log (qnorm p0 : ℝ) := by simp
      _ ≤ ∑ p ∈ T, qLambda (toRep (p ^ 2)) * (1 + (psiChar χ a 0 (toRep (p ^ 2))).re) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hpp := mem_qRepPrimes.mp (Finset.mem_filter.mp hp).1
          have hsq : (qnorm p) ^ 2 = (qnorm p0) ^ 2 := (Finset.mem_filter.mp hp).2
          have hgn_eq : qnorm p = qnorm p0 := by nlinarith only [hsq]
          rw [qLambda_of_associated (toRep_associated _), qLambda_prime_pow hpp.2.1 (by norm_num),
            hgn_eq]
          have hval : 0 ≤ (psiChar χ a 0 (toRep (p ^ 2))).re := by
            have him := psiChar_im_zero_of_quadratic hd heps hχ2 a p
            rw [sq, psiChar_toRep_mul hd χ a 0 hpp.2.1.ne_zero hpp.2.1.ne_zero, Complex.mul_re,
              him, mul_zero, sub_zero]
            exact mul_self_nonneg _
          nlinarith only [hlog_pos, hval]
      _ = ∑ z ∈ Timg, qLambda z * (1 + (psiChar χ a 0 z).re) := by
          dsimp only [Timg]
          exact (Finset.sum_image (f := fun z => qLambda z * (1 + (psiChar χ a 0 z).re))
            hTimg_inj).symm
      _ ≤ ∑ z ∈ qRepNormSet ((qnorm p0) ^ 2), qLambda z * (1 + (psiChar χ a 0 z).re) :=
          Finset.sum_le_sum_of_subset_of_nonneg hTimg_sub fun z hz _ => hterm_nn z hz
  have hfinal := hlower.trans (hS_bound S hS0)
  have habs_le : Mbound ≤ |Mbound| := le_abs_self _
  linarith only [hfinal, hL_ge, habs_le]

set_option maxHeartbeats 600000 in

theorem qLFunction_ne_zero_at_one_of_quadratic {d : ZS3} (hd : d ≠ 0)
    {χ : QChar d} (hχ : χ ≠ 1) (heps : qCharEval χ eta = 1) (hχ2 : χ ^ 2 = 1) (a : Bool) :
    qLFunction χ a 0 1 ≠ 0 := by
  intro hzero
  obtain ⟨Lext, hLext_diff, hLext_eq⟩ := exists_qLFunction_analytic_pos_re hd hχ heps a
  have hLext1 : Lext 1 = 0 := by rw [hLext_eq 1 (by norm_num), hzero]
  let P : ℂ → ℂ := fun s => chi44.LFunction s * Lext s
  have hP_diff : DifferentiableOn ℂ P {s : ℂ | 0 < s.re} :=
    (DirichletCharacter.differentiable_LFunction chi44_ne_one).differentiableOn.mul hLext_diff
  have hP1 : P 1 = 0 := by simp [P, hLext1]
  let F : ℂ → ℂ := OAI.LargePrimeGaps.regularizedZetaProduct P
  have hF_diff : DifferentiableOn ℂ F {s : ℂ | 0 < s.re} :=
    OAI.LargePrimeGaps.regularizedZetaProduct_differentiableOn hP_diff
  have hF_eq : ∀ s : ℂ, 1 < s.re → F s = qZeta s * qLFunction χ a 0 s := by
    intro s hs
    have hs0 : 0 < s.re := by linarith only [hs]
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
    rw [show F s = riemannZeta s * P s - P 1 / (s - 1) from
      OAI.LargePrimeGaps.regularizedZetaProduct_eq hs0 hs1, hP1, zero_div, sub_zero]
    dsimp [P, qZeta]
    rw [hLext_eq s (by linarith only [hs])]; ring
  let b : ℕ → ℂ := fun n => qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n
  open scoped ComplexOrder in
  have hb_nn : ∀ n : ℕ, 0 ≤ b n := fun n =>
    Complex.nonneg_iff.2 ⟨(qLogCoeff_one_add_nonneg hd heps hχ2 a n).1,
      (qLogCoeff_one_add_nonneg hd heps hχ2 a n).2.symm⟩
  have hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ) :=
    abscissa_qLogCoeff_one_add_lt_two hd χ a
  have hF_exp : F =ᶠ[𝓝 (2 : ℂ)] fun s => Complex.exp (LSeries b s) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by norm_num)] with s hs
    rw [hF_eq s hs]
    exact qZeta_mul_qLFunction_eq_exp hd χ a hs
  have hG_an : AnalyticAt ℂ (LSeries b) 2 := LSeries_analyticOnNhd b 2 (by simpa using hb_absc)
  open scoped ComplexOrder in
  have hG_nn : ∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n (LSeries b) 2 :=
    fun n => LSeries.iteratedDeriv_alternating hb_nn hb_absc n
  have hexp_ge := QGold5Mitsui.signedTaylorCoeff_exp_ge hG_an hG_nn
  have hF_coeff_ge : ∀ m : ℕ,
      OAI.LargePrimeGaps.signedTaylorCoeff (LSeries b) m ≤
        OAI.LargePrimeGaps.signedTaylorCoeff F m := by
    intro m
    have heq : OAI.LargePrimeGaps.signedTaylorCoeff F m =
        OAI.LargePrimeGaps.signedTaylorCoeff (fun s => Complex.exp (LSeries b s)) m := by
      unfold OAI.LargePrimeGaps.signedTaylorCoeff
      rw [hF_exp.iteratedDeriv_eq]
    rw [heq]
    exact hexp_ge.2.2 m
  have hF_coeff_nn : ∀ m : ℕ, 0 ≤ OAI.LargePrimeGaps.signedTaylorCoeff F m := fun m =>
    (OAI.LargePrimeGaps.signedTaylorCoeff_LSeries_nonneg hb_nn hb_absc m).trans (hF_coeff_ge m)
  have hball_sub : Metric.ball (2 : ℂ) 2 ⊆ {s : ℂ | 0 < s.re} := by
    intro s hs
    have hdist : ‖s - 2‖ < 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have h := Complex.re_le_norm (2 - s)
    rw [Complex.sub_re, norm_sub_rev] at h
    simp only [Complex.re_ofNat] at h
    show 0 < s.re
    linarith only [h, hdist]
  have hhasSum := OAI.LargePrimeGaps.signedTaylorCoeff_hasSum
    (hF_diff.mono hball_sub) (z := (3 / 2 : ℝ)) (by norm_num)
  have hval_bound : ∀ M : ℕ,
      ∑ m ∈ Finset.range M, OAI.LargePrimeGaps.signedTaylorCoeff F m * (3 / 2 : ℝ) ^ m ≤
        (F ((2 - 3 / 2 : ℝ) : ℂ)).re := fun M =>
    (hhasSum.summable.sum_le_tsum _ fun m _ =>
      mul_nonneg (hF_coeff_nn m) (by positivity)).trans_eq hhasSum.tsum_eq
  have hS_bound : ∀ S : Finset ℕ, 0 ∉ S →
      ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (F ((2 - 3 / 2 : ℝ) : ℂ)).re := by
    intro S hS0
    have hstep : ∀ M : ℕ,
        ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
          (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)) ≤
          (F ((2 - 3 / 2 : ℝ) : ℂ)).re := by
      intro M
      have hswap : ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
            (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)) =
          ∑ m ∈ Finset.range M,
            (∑ n ∈ S, (b n).re * (Real.log (n : ℝ)) ^ m / ((m.factorial : ℝ) * (n : ℝ) ^ 2)) *
              (3 / 2 : ℝ) ^ m := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n hn => ?_
        have hn_pos : (0 : ℝ) < n := by
          have : n ≠ 0 := fun h => hS0 (h ▸ hn)
          exact_mod_cast Nat.pos_of_ne_zero this
        rw [mul_pow, show (n : ℝ) ^ (-2 : ℝ) = ((n : ℝ) ^ 2)⁻¹ by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
            Real.rpow_natCast]]
        ring
      rw [hswap]
      refine (Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_right
        ((finite_sum_le_signedTaylorCoeff_LSeries hb_nn hb_absc m S hS0).trans (hF_coeff_ge m))
        (by positivity)).trans (hval_bound M)
    have htend : Tendsto (fun M : ℕ => ∑ n ∈ S, (b n).re * (n : ℝ) ^ (-2 : ℝ) *
          (∑ m ∈ Finset.range M, ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ)))
        atTop (𝓝 (∑ n ∈ S, (b n).re * (n : ℝ) ^ (-(1 / 2 : ℝ)))) := by
      refine tendsto_sum_finset S fun n hn => ?_
      have hn_pos : (0 : ℝ) < n := by
        have : n ≠ 0 := fun h => hS0 (h ▸ hn)
        exact_mod_cast Nat.pos_of_ne_zero this
      have hexp_n : Tendsto (fun M : ℕ => ∑ m ∈ Finset.range M,
            ((3 / 2 : ℝ) * Real.log (n : ℝ)) ^ m / (m.factorial : ℝ))
          atTop (𝓝 (Real.exp ((3 / 2 : ℝ) * Real.log (n : ℝ)))) := by
        have hhs := NormedSpace.expSeries_div_hasSum_exp ((3 / 2 : ℝ) * Real.log (n : ℝ))
        rw [Real.exp_eq_exp_ℝ]
        exact hhs.tendsto_sum_nat
      have hmul := hexp_n.const_mul ((b n).re * (n : ℝ) ^ (-2 : ℝ))
      convert hmul using 2
      rw [mul_comm (3 / 2 : ℝ), ← Real.rpow_def_of_pos hn_pos, mul_assoc, ← Real.rpow_add hn_pos]
      congr 2; ring
    exact le_of_tendsto htend (Eventually.of_forall hstep)
  exact quadratic_LSeries_divergence_contradiction hd heps hχ2 a (F ((2 - 3 / 2 : ℝ) : ℂ)).re
    hS_bound

end

end ZS3Mitsui
end

/- Adapted from ZS3Siegel2 in AntZsqrt3RademacherMitsuiTernary at fbf7a1ce84. -/
section
namespace ZS3Mitsui

open scoped BigOperators Classical
open Complex Real MeasureTheory Filter Topology

noncomputable section

private lemma residue_polynomial_lower_5_4 {a : ℕ → ℝ} {R A Q z ε : ℝ}
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 20 * A ≤ Q)
    (hz : 1 < z) (hz1 : z ≤ 9 / 8) (hzε : 50 * (z - 1) ≤ ε)
    (hb : ∀ n, |a n| ≤ (A * Q ^ 2) / (5 / 4 : ℝ) ^ n)
    (ha0 : 1 - R ≤ a 0) (ha : ∀ n, -R ≤ a n)
    (hv : (∑' n : ℕ, a n * z ^ n) ≤ R / (z - 1)) :
    ((z - 1) / (2 * z)) * Q ^ (-ε) ≤ R := by
  have hQ0 : 0 < Q := by linarith only [hQ]
  have hlogQ : 0 < Real.log Q := Real.log_pos (by linarith only [hQ])
  have hz0 : 0 < z := by linarith only [hz]
  let N : ℕ := ⌈50 * Real.log Q⌉₊
  have hNlo : 50 * Real.log Q ≤ (N : ℝ) := Nat.le_ceil _
  have hNhi : (N : ℝ) < 50 * Real.log Q + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN1 : 1 ≤ N := by
    have : 0 < (N : ℝ) := lt_of_lt_of_le (by positivity) hNlo
    exact Nat.one_le_iff_ne_zero.2 (by exact_mod_cast this.ne')
  have hρ : 0 ≤ z / (5 / 4 : ℝ) := by positivity
  have hρ1 : z / (5 / 4 : ℝ) ≤ 9 / 10 := by linarith only [hz1]
  have hlogρ : Real.log (9 / 10 : ℝ) ≤ -(1 / 10 : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 10)
    linarith only [this]
  have hdecay : (z / (5 / 4 : ℝ)) ^ N ≤ Q ^ (-5 : ℝ) := by
    calc (z / (5 / 4 : ℝ)) ^ N
        ≤ (9 / 10 : ℝ) ^ N := pow_le_pow_left₀ hρ hρ1 N
      _ = Real.exp (Real.log (9 / 10 : ℝ) * (N : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 9 / 10)]
      _ ≤ Real.exp (-5 * Real.log Q) := by
          apply Real.exp_le_exp.2
          nlinarith only [hlogρ, hNlo, hlogQ]
      _ = Q ^ (-5 : ℝ) := by rw [Real.rpow_def_of_pos hQ0, mul_comm]
  have htail : (A * Q ^ 2) * (z / (5 / 4 : ℝ)) ^ N / (1 - z / (5 / 4 : ℝ)) ≤ 1 / 2 := by
    have hden : (1 / 10 : ℝ) ≤ 1 - z / (5 / 4 : ℝ) := by linarith only [hρ1]
    have hQ5 : Q ^ (-5 : ℝ) = (Q ^ 5)⁻¹ := by
      rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hQ0.le, Real.rpow_natCast]
    calc (A * Q ^ 2) * (z / (5 / 4 : ℝ)) ^ N / (1 - z / (5 / 4 : ℝ))
        ≤ (A * Q ^ 2) * Q ^ (-5 : ℝ) / (1 / 10 : ℝ) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hdecay (by positivity)) (by norm_num) hden
      _ = 10 * A / Q ^ 3 := by rw [hQ5]; field_simp [hQ0.ne']
      _ ≤ (Q / 2) / Q ^ 3 := div_le_div_of_nonneg_right (by linarith only [hQA]) (by positivity)
      _ ≤ 1 / 2 := by
          rw [div_le_iff₀ (pow_pos hQ0 3)]
          have : 1 ≤ Q ^ 2 := by nlinarith only [hQ]
          nlinarith only [hQ0, this]
  have hres := OAI.LargePrimeGaps.residue_lower_bound_of_taylor
    (by positivity : 0 ≤ A * Q ^ 2) (by norm_num : (0 : ℝ) < 5 / 4) hz
    (by linarith only [hz1]) hb ha0 ha hN1 hv htail
  have hzN : z ^ N ≤ z * Q ^ ε := by
    have hlogz : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hz0
    have hlogz_pos : 0 < Real.log z := Real.log_pos hz
    calc z ^ N
        = Real.exp (Real.log z * (N : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hz0]
      _ ≤ Real.exp (Real.log z * (50 * Real.log Q + 1)) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hNhi.le hlogz_pos.le)
      _ = Real.exp (Real.log z) * Real.exp (50 * Real.log z * Real.log Q) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ z * Real.exp (ε * Real.log Q) := by
          rw [Real.exp_log hz0]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hz0.le
          nlinarith only [hlogz, hzε, hlogQ]
      _ = z * Q ^ ε := by rw [Real.rpow_def_of_pos hQ0, mul_comm (Real.log Q) ε]
  have hR_nn : 0 ≤ R := by
    have : 0 < (z - 1) / 2 := by linarith only [hz]
    have : 0 < R * z ^ N := lt_of_lt_of_le this hres
    exact le_of_lt (pos_of_mul_pos_left this (pow_nonneg hz0.le N))
  have hQeps_pos : 0 < Q ^ ε := Real.rpow_pos_of_pos hQ0 ε
  rw [Real.rpow_neg hQ0.le]
  calc ((z - 1) / (2 * z)) * (Q ^ ε)⁻¹
      = ((z - 1) / 2) / (z * Q ^ ε) := by field_simp [hz0.ne', hQeps_pos.ne']
    _ ≤ (R * z ^ N) / (z * Q ^ ε) := div_le_div_of_nonneg_right hres (by positivity)
    _ ≤ (R * (z * Q ^ ε)) / (z * Q ^ ε) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzN hR_nn) (by positivity)
    _ = R := mul_div_cancel_right₀ R (by positivity)

theorem qFactorsThrough_iff_ker {d e : ZS3} (hd : d ≠ 0) (h : e ∣ d) (χ : QChar d) :
    qFactorsThrough χ e ↔
      ∀ u : (QMod d)ˣ, Units.map (qModMap h : QMod d →* QMod e) u = 1 → χ (u : QMod d) = 1 := by
  constructor
  · rintro ⟨h', ψ, rfl⟩ u hu
    rw [qChangeLevel_apply_of_isUnit h' ψ u.isUnit]
    have hmap : qModMap h' (u : QMod d) = 1 := by
      have := congrArg Units.val hu
      simpa using this
    rw [hmap, map_one]
  · intro hker
    have hsurj := qModUnitsMap_surjective hd h
    let f : (QMod d)ˣ →* (QMod e)ˣ := Units.map (qModMap h : QMod d →* QMod e)
    have hwell : ∀ u1 u2 : (QMod d)ˣ, f u1 = f u2 → χ.toUnitHom u1 = χ.toUnitHom u2 := by
      intro u1 u2 heq
      have hker' : f (u1 * u2⁻¹) = 1 := by rw [map_mul, map_inv, heq, mul_inv_cancel]
      have hval : χ ((u1 * u2⁻¹ : (QMod d)ˣ) : QMod d) = 1 := hker _ hker'
      have hu : χ.toUnitHom (u1 * u2⁻¹) = 1 := by
        apply Units.ext
        rw [MulChar.coe_toUnitHom, hval, Units.val_one]
      rw [map_mul, map_inv, mul_inv_eq_one] at hu
      exact hu
    let φ : (QMod e)ˣ →* ℂˣ :=
      { toFun := fun v => χ.toUnitHom (Classical.choose (hsurj v))
        map_one' := by
          have h1 : f (Classical.choose (hsurj 1)) = f 1 := by
            rw [Classical.choose_spec (hsurj 1), map_one]
          rw [hwell _ _ h1, map_one]
        map_mul' := fun v1 v2 => by
          have hmul : f (Classical.choose (hsurj (v1 * v2))) =
              f (Classical.choose (hsurj v1) * Classical.choose (hsurj v2)) := by
            rw [Classical.choose_spec (hsurj (v1 * v2)), map_mul,
              Classical.choose_spec (hsurj v1), Classical.choose_spec (hsurj v2)]
          rw [hwell _ _ hmul, map_mul] }
    refine ⟨h, MulChar.ofUnitHom φ, ?_⟩
    ext u
    rw [qChangeLevel_apply_of_isUnit h (MulChar.ofUnitHom φ) u.isUnit]
    have hu_eq : ((f u : (QMod e)ˣ) : QMod e) = qModMap h (u : QMod d) := rfl
    rw [← hu_eq, ← MulChar.coe_toUnitHom (MulChar.ofUnitHom φ) (f u)]
    have hφ : MulChar.toUnitHom (MulChar.ofUnitHom φ) = φ :=
      MulChar.equivToUnitHom.apply_symm_apply φ
    rw [hφ]
    change χ (u : QMod d) = ((χ.toUnitHom (Classical.choose (hsurj (f u))) : ℂˣ) : ℂ)
    rw [MulChar.coe_toUnitHom]
    have h1 : f (Classical.choose (hsurj (f u))) = f u := Classical.choose_spec (hsurj (f u))
    have h2 := congrArg Units.val (hwell _ _ h1)
    exact (by simpa [MulChar.coe_toUnitHom] using h2.symm)

theorem qProdChar_ne_one {d1 d2 : ZS3} (hp1 : IsRep d1) (hp2 : IsRep d2)
    {χ1 : QChar d1} {χ2 : QChar d2}
    (hprim1 : qIsPrimitive χ1) (hprim2 : qIsPrimitive χ2)
    (hne : d1 ≠ d2 ∨ ∃ h : d1 = d2, h ▸ χ1 ≠ χ2)
    (hχ2_sq : χ2 ^ 2 = 1) :
    let D := toRep (d1 * d2)
    let hd1D : d1 ∣ D := (toRep_associated _).dvd_iff_dvd_right.mpr (dvd_mul_right d1 d2)
    let hd2D : d2 ∣ D := (toRep_associated _).dvd_iff_dvd_right.mpr (dvd_mul_left d2 d1)
    qChangeLevel hd1D χ1 * qChangeLevel hd2D χ2 ≠ 1 := by
  intro D hd1D hd2D hprod
  have hd1 : d1 ≠ 0 := hp1.ne_zero
  have hd2 : d2 ≠ 0 := hp2.ne_zero
  have hD : D ≠ 0 := (toRep_isRep (mul_ne_zero hd1 hd2)).ne_zero
  by_cases heq : d1 = d2
  · subst heq
    rcases hne with hne_d | ⟨_, hne_c⟩
    · exact hne_d rfl
    · have h12 : qChangeLevel hd1D (χ1 * χ2) = qChangeLevel hd1D 1 := by
        rw [qChangeLevel_one, ← hprod, qChangeLevel_mul]
      have hmul1 : χ1 * χ2 = 1 := qChangeLevel_injective hD hd1D h12
      have hχeq : χ1 = χ2 := by
        calc χ1 = χ1 * (χ2 ^ 2) := by rw [hχ2_sq, mul_one]
          _ = (χ1 * χ2) * χ2 := by rw [sq, mul_assoc]
          _ = χ2 := by rw [hmul1, one_mul]
      exact hne_c hχeq
  · have hnot_both : ¬ (d1 ∣ d2) ∨ ¬ (d2 ∣ d1) := by
      by_contra h; push Not at h
      have hass : Associated d1 d2 := associated_of_dvd_dvd h.1 h.2
      exact heq ((toRep_eq_of_isRep hp1).symm.trans
        ((toRep_eq_iff_associated.mpr hass).trans (toRep_eq_of_isRep hp2)))
    have haux : ∀ (a b : ZS3) (ha : a ≠ 0) (hb : b ≠ 0)
        (ψa : QChar a) (ψb : QChar b),
        qIsPrimitive ψa → ¬ (a ∣ b) →
        (∀ z : ZS3, IsCoprime z (a * b) → qCharEval ψa z * qCharEval ψb z = 1) → False := by
      intro a b ha hb ψa ψb hprima hnab htriv
      let e : ZS3 := toRep (EuclideanDomain.gcd a b)
      have hgcd_ne : EuclideanDomain.gcd a b ≠ 0 :=
        fun h0 => ha (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      have he_prim : IsRep e := toRep_isRep hgcd_ne
      have hea : e ∣ a := (toRep_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_left a b)
      have heb : e ∣ b := (toRep_associated _).dvd_iff_dvd_left.mpr (EuclideanDomain.gcd_dvd_right a b)
      have hne_ea : e ≠ a := fun h => hnab (h ▸ heb)
      have hnot_fac : ¬ qFactorsThrough ψa e := fun hfac =>
        hne_ea (hprima.2 e ((mem_qDivisors ha).mpr ⟨he_prim, hea⟩) hfac)
      rw [qFactorsThrough_iff_ker ha hea] at hnot_fac
      push Not at hnot_fac
      rcases hnot_fac with ⟨u, hu_ker, hu_ne⟩
      rcases qModMk_surjective a (u : QMod a) with ⟨x, hx⟩
      have hx_cop_a : IsCoprime x a := isUnit_qModMk_iff.mp (hx ▸ u.isUnit)
      have hmk_e : qModMk e x = 1 := by
        have h1 : qModMap hea (u : QMod a) = 1 := by
          have := congrArg Units.val hu_ker; simpa using this
        rw [← hx, qModMap_mk] at h1; exact h1
      have he_dvd : e ∣ x - 1 := qModMk_eq_iff.mp (by rw [hmk_e, map_one])
      rcases he_dvd with ⟨t, ht⟩
      rcases (toRep_associated (EuclideanDomain.gcd a b)) with ⟨u0, hu0⟩
      have he_eq_gcd : e = EuclideanDomain.gcd a b * ((u0⁻¹ : ZS3ˣ) : ZS3) := by
        calc e = e * ((u0 : ZS3) * ((u0⁻¹ : ZS3ˣ) : ZS3)) := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
          _ = (e * (u0 : ZS3)) * ((u0⁻¹ : ZS3ˣ) : ZS3) := by ring
          _ = EuclideanDomain.gcd a b * ((u0⁻¹ : ZS3ˣ) : ZS3) := by rw [hu0]
      have hbez : EuclideanDomain.gcd a b =
          a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b :=
        EuclideanDomain.gcd_eq_gcd_ab a b
      let z0 : ZS3 :=
        1 + t * ((u0⁻¹ : ZS3ˣ) : ZS3) * (b * EuclideanDomain.gcdB a b)
      have hz0_mod_a : a ∣ z0 - x := by
        have h1 : z0 - x =
            -(t * ((u0⁻¹ : ZS3ˣ) : ZS3) * (a * EuclideanDomain.gcdA a b)) := by
          have hmul : e = (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) *
              ((u0⁻¹ : ZS3ˣ) : ZS3) := by
            rw [← hbez]; exact he_eq_gcd
          have hx_eq : x = 1 + e * t := by linear_combination ht
          dsimp [z0]; rw [hx_eq, hmul]; ring
        rw [h1]
        exact dvd_neg.mpr ⟨t * ((u0⁻¹ : ZS3ˣ) : ZS3) * EuclideanDomain.gcdA a b, by ring⟩
      have hz0_mod_b : b ∣ z0 - 1 := by
        have : z0 - 1 = b * (t * ((u0⁻¹ : ZS3ˣ) : ZS3) * EuclideanDomain.gcdB a b) := by
          dsimp [z0]; ring
        rw [this]; exact dvd_mul_right b _
      have hz0_cop_a : IsCoprime z0 a := by
        rw [← isUnit_qModMk_iff, qModMk_eq_iff.mpr hz0_mod_a, isUnit_qModMk_iff]
        exact hx_cop_a
      have hz0_cop_b : IsCoprime z0 b := by
        rw [← isUnit_qModMk_iff, qModMk_eq_iff.mpr hz0_mod_b, map_one]
        exact isUnit_one
      have hz0_cop_ab : IsCoprime z0 (a * b) := hz0_cop_a.mul_right hz0_cop_b
      have hψb_one : qCharEval ψb z0 = 1 := by
        unfold qCharEval; rw [qModMk_eq_iff.mpr hz0_mod_b, map_one, map_one]
      have hψa_eq : qCharEval ψa z0 = ψa (u : QMod a) := by
        unfold qCharEval; rw [qModMk_eq_iff.mpr hz0_mod_a, hx]
      have h1 := htriv z0 hz0_cop_ab
      rw [hψb_one, mul_one, hψa_eq] at h1
      exact hu_ne h1
    have htriv_all : ∀ z : ZS3, IsCoprime z (d1 * d2) →
        qCharEval χ1 z * qCharEval χ2 z = 1 := by
      intro z hz
      have hzD : IsCoprime z D := by
        rcases toRep_associated (d1 * d2) with ⟨u, hu⟩
        rw [← hu] at hz
        exact hz.of_mul_right_left
      have h1 := congrArg (fun f : QChar D => qCharEval f z) hprod
      have hLHS : qCharEval (qChangeLevel hd1D χ1 * qChangeLevel hd2D χ2) z =
          qCharEval χ1 z * qCharEval χ2 z := by
        change (qChangeLevel hd1D χ1 * qChangeLevel hd2D χ2) (qModMk D z) = _
        rw [MulChar.mul_apply]
        change qCharEval (qChangeLevel hd1D χ1) z * qCharEval (qChangeLevel hd2D χ2) z = _
        rw [qChangeLevel_eval_of_isCoprime hd1D χ1 hzD, qChangeLevel_eval_of_isCoprime hd2D χ2 hzD]
      have hRHS : qCharEval (1 : QChar D) z = 1 :=
        MulChar.one_apply (isUnit_qModMk_iff.mpr hzD)
      rw [hLHS, hRHS] at h1
      exact h1
    rcases hnot_both with h1 | h2
    · exact haux d1 d2 hd1 hd2 χ1 χ2 hprim1 h1 htriv_all
    · exact haux d2 d1 hd2 hd1 χ2 χ1 hprim2 h2 fun z hz => by
        rw [mul_comm]; exact htriv_all z (mul_comm d2 d1 ▸ hz)

theorem qLFunction_ne_zero_at_one_of_real {d : ZS3} (hp : IsRep d) {χ : QChar d} {a : Bool}
    (hprim : qIsPrimitive χ) (hne : χ ≠ 1 ∨ a = true) (heps : qCharEval χ eta = 1)
    (hχ2 : χ ^ 2 = 1) :
    qLFunction χ a 0 1 ≠ 0 := by
  by_cases hχ : χ = 1
  · subst hχ
    obtain rfl := eq_one_of_qIsPrimitive_one hprim
    rcases hne with h | h
    · exact absurd rfl h
    · subst h
      exact qLFunction_kappa_one_ne_zero
  · exact qLFunction_ne_zero_at_one_of_quadratic hp.ne_zero hχ heps hχ2 a

private lemma zetaL_regularized_bound {L P : ℂ → ℂ} {B : ℝ}
    (hL : Differentiable ℂ L)
    (hLb : ∀ s ∈ Metric.closedBall (2 : ℂ) (7 / 4 : ℝ), ‖L s‖ ≤ 720)
    (hP : DifferentiableOn ℂ P {s : ℂ | 1 / 2 < s.re}) (_hB : 0 ≤ B)
    (hb : ∀ s ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ), ‖P s‖ ≤ B) :
    let Q : ℂ → ℂ := fun s => L s * P s
    let H : ℂ → ℂ := OAI.LargePrimeGaps.regularizedZetaProduct Q
    DiffContOnCl ℂ H (Metric.ball 2 (5 / 4 : ℝ)) ∧
      ∀ s ∈ Metric.sphere (2 : ℂ) (5 / 4 : ℝ), ‖H s‖ ≤ 18000 * B := by
  intro Q H
  have hQ_diff : DifferentiableOn ℂ Q {s : ℂ | 1 / 2 < s.re} := hL.differentiableOn.mul hP
  have hball_sub_re : ∀ s ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ), (1 / 2 : ℝ) < s.re := by
    intro s hs
    have hdist : ‖s - 2‖ ≤ 11 / 8 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
    have h := Complex.re_le_norm (2 - s)
    rw [Complex.sub_re, norm_sub_rev] at h
    simp only [Complex.re_ofNat] at h
    linarith only [h, hdist]
  have h54_sub_118 : Metric.closedBall (2 : ℂ) (5 / 4 : ℝ) ⊆ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ) :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have h118_sub_74 : Metric.closedBall (2 : ℂ) (11 / 8 : ℝ) ⊆ Metric.closedBall (2 : ℂ) (7 / 4 : ℝ) :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hH_diff : DifferentiableOn ℂ H {s : ℂ | 1 / 2 < s.re} := by
    have hs1 : {s : ℂ | 1 / 2 < s.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 : ℂ) ∈ {z : ℂ | (1 / 2 : ℝ) < z.re} by norm_num)
    have hd := (Complex.differentiableOn_dslope hs1).2 hQ_diff
    have hz : DifferentiableOn ℂ OAI.LargePrimeGaps.zetaRegular {s : ℂ | 1 / 2 < s.re} :=
      fun s hs => by
        change 1 / 2 < s.re at hs
        exact (OAI.LargePrimeGaps.zetaRegular_differentiableAt
          (by linarith only [hs])).differentiableWithinAt
    exact (hz.mul hQ_diff).add hd
  refine ⟨?_, ?_⟩
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (5 / 4 : ℝ) ≠ 0)]
    exact hH_diff.mono fun s hs => hball_sub_re s (h54_sub_118 hs)
  · intro s hs
    have hs_cb : s ∈ Metric.closedBall (2 : ℂ) (5 / 4 : ℝ) := Metric.sphere_subset_closedBall hs
    have hs_118 : s ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ) := h54_sub_118 hs_cb
    have hs_74 : s ∈ Metric.closedBall (2 : ℂ) (7 / 4 : ℝ) := h118_sub_74 hs_118
    have hs_dist2 : ‖s - 2‖ = 5 / 4 := by simpa [Metric.mem_sphere, dist_eq_norm] using hs
    have hs_dist1 : (1 / 4 : ℝ) ≤ ‖s - 1‖ := by
      have htri := norm_add_le (s - 1) (-1 : ℂ)
      rw [show (s - 1) + (-1 : ℂ) = s - 2 by ring, norm_neg, norm_one] at htri
      linarith only [htri, hs_dist2]
    have hs1 : s ≠ 1 := fun h => by rw [h, sub_self, norm_zero] at hs_dist1; norm_num at hs_dist1
    have h1_118 : (1 : ℂ) ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ) := by
      norm_num [Metric.mem_closedBall, dist_eq_norm]
    have hchi_s : ‖L s‖ ≤ 720 := hLb s hs_74
    have hchi_1 : ‖L 1‖ ≤ 720 := hLb 1 (h118_sub_74 h1_118)
    have hQs : ‖Q s‖ ≤ 720 * B := by
      dsimp [Q]; rw [norm_mul]
      exact mul_le_mul hchi_s (hb s hs_118) (norm_nonneg _) (by norm_num)
    have hQ1 : ‖Q 1‖ ≤ 720 * B := by
      dsimp [Q]; rw [norm_mul]
      exact mul_le_mul hchi_1 (hb 1 h1_118) (norm_nonneg _) (by norm_num)
    have hzeta : ‖OAI.LargePrimeGaps.zetaRegular s‖ ≤ 17 :=
      OAI.LargePrimeGaps.zetaRegular_norm_le_seventeen hs_74
    have hdslope : ‖dslope Q 1 s‖ ≤ 5760 * B := by
      rw [dslope_of_ne Q hs1, slope_def_field, norm_div]
      calc ‖Q s - Q 1‖ / ‖s - 1‖
          ≤ (‖Q s‖ + ‖Q 1‖) / (1 / 4 : ℝ) :=
            div_le_div₀ (by positivity) (norm_sub_le _ _) (by norm_num) hs_dist1
        _ ≤ (720 * B + 720 * B) / (1 / 4 : ℝ) :=
            div_le_div_of_nonneg_right (by linarith only [hQs, hQ1]) (by norm_num)
        _ = 5760 * B := by ring
    dsimp [H, OAI.LargePrimeGaps.regularizedZetaProduct]
    calc ‖OAI.LargePrimeGaps.zetaRegular s * Q s + dslope Q 1 s‖
        ≤ ‖OAI.LargePrimeGaps.zetaRegular s‖ * ‖Q s‖ + ‖dslope Q 1 s‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ 17 * (720 * B) + 5760 * B :=
          (add_le_add (mul_le_mul hzeta hQs (norm_nonneg _) (by norm_num)) hdslope)
      _ = 18000 * B := by ring

set_option maxHeartbeats 600000 in

private lemma zetaL_master_residue_lower {L P : ℂ → ℂ} {b : ℕ → ℂ} {R0 A Q β β0 η : ℝ}
    (hL : Differentiable ℂ L)
    (hLb : ∀ s ∈ Metric.closedBall (2 : ℂ) (7 / 4 : ℝ), ‖L s‖ ≤ 720)
    (hL1 : L 1 = (R0 : ℂ))
    (hβ0_neg : ∀ x : ℝ, β0 ≤ x → x < 1 →
      (riemannZeta (x : ℂ) * L (x : ℂ)).im = 0 ∧ (riemannZeta (x : ℂ) * L (x : ℂ)).re < 0)
    (hP_diff : DifferentiableOn ℂ P {s : ℂ | 1 / 2 < s.re})
    (hP_bnd : ∀ s ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ), ‖P s‖ ≤ A * Q ^ 2)
    (hP_im : ∀ x : ℝ, 1 / 2 < x → (P (x : ℂ)).im = 0)
    (hF_exp : ∀ s : ℂ, 1 < s.re → riemannZeta s * L s * P s = Complex.exp (LSeries b s))
    (hb_nn : ∀ n : ℕ, 0 ≤ (b n).re ∧ (b n).im = 0)
    (hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ))
    (hA : 0 ≤ A) (hQ : 2 ≤ Q) (hQA : 20 * (18000 * A) ≤ Q)
    (hβ_lo : max (7 / 8 : ℝ) β0 ≤ β) (hβ_lt1 : β < 1) (hβη : 50 * (1 - β) ≤ η)
    (hPβ : 0 ≤ (P (β : ℂ)).re) :
    ((1 - β) / (2 * (2 - β))) * Q ^ (-η) ≤ R0 * (P 1).re := by
  let Qfun : ℂ → ℂ := fun s => L s * P s
  let H : ℂ → ℂ := OAI.LargePrimeGaps.regularizedZetaProduct Qfun
  let R : ℝ := R0 * (P 1).re
  have hQ1_eq : Qfun 1 = (R : ℂ) := by
    have hp_im1 : (P 1).im = 0 := by simpa using hP_im 1 (by norm_num)
    have hp : P 1 = ((P 1).re : ℂ) := Complex.ext rfl (by simp [hp_im1])
    dsimp [Qfun, R]
    rw [Complex.ofReal_mul, ← hL1, ← hp]
  have hH_bnd := zetaL_regularized_bound hL hLb hP_diff (by positivity : 0 ≤ A * Q ^ 2) hP_bnd
  have ha_bnd : ∀ n : ℕ, |OAI.LargePrimeGaps.signedTaylorCoeff H n| ≤
      ((18000 * A) * Q ^ 2) / (5 / 4 : ℝ) ^ n := by
    intro n
    have h := OAI.LargePrimeGaps.signedTaylorCoeff_norm_bound
      (by norm_num : (0 : ℝ) < 5 / 4) hH_bnd.1 hH_bnd.2 n
    simpa only [mul_assoc] using h
  open scoped ComplexOrder in
  have hb_co : ∀ n : ℕ, 0 ≤ b n := fun n => Complex.nonneg_iff.2 ⟨(hb_nn n).1, (hb_nn n).2.symm⟩
  have hG_an : AnalyticAt ℂ (LSeries b) 2 := LSeries_analyticOnNhd b 2 (by simpa using hb_absc)
  open scoped ComplexOrder in
  have hG_nn : ∀ n : ℕ, 0 ≤ (-1 : ℂ) ^ n * iteratedDeriv n (LSeries b) 2 :=
    fun n => LSeries.iteratedDeriv_alternating hb_co hb_absc n
  have hexp_ge := QGold5Mitsui.signedTaylorCoeff_exp_ge hG_an hG_nn
  have hH_ev : H =ᶠ[𝓝 (2 : ℂ)] fun s => Complex.exp (LSeries b s) - (R : ℂ) / (s - 1) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (2 : ℂ) ∈ {z : ℂ | (1 : ℝ) < z.re} by norm_num)] with s hs
    have hs0 : 0 < s.re := by linarith only [hs]
    have hs1 : s ≠ 1 := fun h => by rw [h] at hs; norm_num at hs
    rw [show H s = riemannZeta s * Qfun s - Qfun 1 / (s - 1) from
      OAI.LargePrimeGaps.regularizedZetaProduct_eq hs0 hs1, hQ1_eq]
    have hmul : riemannZeta s * Qfun s = riemannZeta s * L s * P s := by dsimp [Qfun]; ring
    rw [hmul, hF_exp s hs]
  have hP_pole_an : AnalyticAt ℂ (fun s : ℂ => (R : ℂ) / (s - 1)) 2 :=
    analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
  have ha0 : 1 - R ≤ OAI.LargePrimeGaps.signedTaylorCoeff H 0 := by
    unfold OAI.LargePrimeGaps.signedTaylorCoeff
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, iteratedDeriv_zero]
    rw [hH_ev.self_of_nhds]
    simp only [show (2 : ℂ) - 1 = 1 by norm_num, div_one, Complex.sub_re, Complex.ofReal_re]
    linarith only [hexp_ge.1.1]
  have ha_ge : ∀ n : ℕ, -R ≤ OAI.LargePrimeGaps.signedTaylorCoeff H n := by
    intro n
    have heq : OAI.LargePrimeGaps.signedTaylorCoeff H n =
        OAI.LargePrimeGaps.signedTaylorCoeff
          (fun s => Complex.exp (LSeries b s) - (R : ℂ) / (s - 1)) n := by
      unfold OAI.LargePrimeGaps.signedTaylorCoeff
      rw [hH_ev.iteratedDeriv_eq]
    have hexp_an : AnalyticAt ℂ (fun s => Complex.exp (LSeries b s)) 2 := hG_an.cexp
    rw [heq, OAI.LargePrimeGaps.signedTaylorCoeff_sub hexp_an hP_pole_an,
      OAI.LargePrimeGaps.signedTaylorCoeff_pole]
    have hnn : 0 ≤ OAI.LargePrimeGaps.signedTaylorCoeff (fun s => Complex.exp (LSeries b s)) n :=
      (OAI.LargePrimeGaps.signedTaylorCoeff_LSeries_nonneg hb_co hb_absc n).trans (hexp_ge.2.2 n)
    linarith only [hnn]
  let z : ℝ := 2 - β
  have hz1 : 1 < z := by dsimp [z]; linarith only [hβ_lt1]
  have hz98 : z ≤ 9 / 8 := by dsimp [z]; linarith only [le_max_left (7 / 8 : ℝ) β0, hβ_lo]
  have hz_sub : z - 1 = 1 - β := by dsimp [z]; ring
  have hsum := OAI.LargePrimeGaps.signedTaylorCoeff_hasSum hH_bnd.1.differentiableOn
    (z := z) (by rw [abs_of_pos (by linarith only [hz1])]; linarith only [hz98])
  have hval : ∑' n : ℕ, OAI.LargePrimeGaps.signedTaylorCoeff H n * z ^ n ≤ R / (z - 1) := by
    rw [hsum.tsum_eq, show (2 - z : ℝ) = β by dsimp [z]; ring]
    have hβ0' : 0 < (β : ℂ).re := by simp; linarith only [le_max_left (7 / 8 : ℝ) β0, hβ_lo]
    have hβ1' : (β : ℂ) ≠ 1 := by exact_mod_cast hβ_lt1.ne
    have hreg_eq : OAI.LargePrimeGaps.regularizedZetaProduct Qfun (β : ℂ) =
        riemannZeta (β : ℂ) * Qfun (β : ℂ) - Qfun 1 / ((β : ℂ) - 1) :=
      OAI.LargePrimeGaps.regularizedZetaProduct_eq hβ0' hβ1'
    change (OAI.LargePrimeGaps.regularizedZetaProduct Qfun (β : ℂ)).re ≤ R / (z - 1)
    rw [hreg_eq, hQ1_eq]
    have hqz_re := hβ0_neg β ((le_max_right (7 / 8 : ℝ) β0).trans hβ_lo) hβ_lt1
    have hprod_re : (riemannZeta (β : ℂ) * Qfun (β : ℂ)).re ≤ 0 := by
      have hmul : riemannZeta (β : ℂ) * Qfun (β : ℂ) =
          (riemannZeta (β : ℂ) * L (β : ℂ)) * P (β : ℂ) := by
        dsimp [Qfun]; ring
      rw [hmul, Complex.mul_re, hqz_re.1,
        hP_im β (by linarith only [le_max_left (7 / 8 : ℝ) β0, hβ_lo]), mul_zero, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hqz_re.2.le hPβ
    have hpole_re : ((R : ℂ) / ((β : ℂ) - 1)).re = -(R / (z - 1)) := by
      have : (R : ℂ) / ((β : ℂ) - 1) = ((-(R / (z - 1)) : ℝ) : ℂ) := by
        rw [hz_sub]; push_cast
        have hne : (β : ℂ) - 1 ≠ 0 := sub_ne_zero.2 hβ1'
        have hne' : (1 : ℂ) - (β : ℂ) ≠ 0 := by intro h; exact hne (by linear_combination -h)
        field_simp [hne, hne']; ring
      rw [this, Complex.ofReal_re]
    rw [Complex.sub_re, hpole_re]
    linarith only [hprod_re]
  have hres := residue_polynomial_lower_5_4 (ε := η) (by positivity : 0 ≤ 18000 * A) hQ hQA hz1 hz98
    (by rw [hz_sub]; exact hβη) ha_bnd ha0 ha_ge hval
  simpa only [hz_sub, z, R] using hres

private lemma qZeta_master :
    ∃ R0 β0 : ℝ, 0 < R0 ∧ β0 < 1 ∧
      ∀ (P : ℂ → ℂ) (b : ℕ → ℂ) (A Q β η : ℝ),
        DifferentiableOn ℂ P {s : ℂ | 1 / 2 < s.re} →
        (∀ s ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ), ‖P s‖ ≤ A * Q ^ 2) →
        (∀ x : ℝ, 1 / 2 < x → (P (x : ℂ)).im = 0) →
        (∀ s : ℂ, 1 < s.re → qZeta s * P s = Complex.exp (LSeries b s)) →
        (∀ n : ℕ, 0 ≤ (b n).re ∧ (b n).im = 0) →
        LSeries.abscissaOfAbsConv b < (2 : ℝ) →
        0 ≤ A → 2 ≤ Q → 20 * (18000 * A) ≤ Q →
        max (7 / 8 : ℝ) β0 ≤ β → β < 1 → 50 * (1 - β) ≤ η →
        0 ≤ (P (β : ℂ)).re →
        ((1 - β) / (2 * (2 - β))) * Q ^ (-η) ≤ R0 * (P 1).re := by
  obtain ⟨β0, _hβ0_99, hβ0_lt1, hβ0_neg⟩ := qZeta_re_neg_near_one
  obtain ⟨R0, hR0⟩ : ∃ R0 : ℝ, chi44.LFunction 1 = (R0 : ℂ) :=
    ⟨(chi44.LFunction 1).re, Complex.ext rfl chi44_LFunction_one_pos.2⟩
  have hR0_pos : 0 < R0 := by
    have h := chi44_LFunction_one_pos.1
    rw [hR0, Complex.ofReal_re] at h
    exact h
  have hL : Differentiable ℂ (fun s : ℂ => chi44.LFunction s) :=
    DirichletCharacter.differentiable_LFunction chi44_ne_one
  have hLb : ∀ s ∈ Metric.closedBall (2 : ℂ) (7 / 4 : ℝ),
      ‖(fun s : ℂ => chi44.LFunction s) s‖ ≤ 720 := by
    intro s hs
    refine (OAI.LargePrimeGaps.LFunction_norm_polynomial chi44_ne_one hs).trans_eq ?_
    norm_num
  refine ⟨R0, β0, hR0_pos, hβ0_lt1, ?_⟩
  intro P b A Q β η hP_diff hP_bnd hP_im hF_exp hb_nn hb_absc hA hQ hQA hβ_lo hβ_lt1 hβη hPβ
  exact zetaL_master_residue_lower (L := fun s : ℂ => chi44.LFunction s) hL hLb hR0
    hβ0_neg hP_diff hP_bnd hP_im hF_exp hb_nn hb_absc hA hQ hQA hβ_lo hβ_lt1 hβη hPβ

private lemma psiChar_prod_eq {d0 d D : ZS3} (hD : D ≠ 0) (hd0 : d0 ≠ 0) (hd : d ≠ 0)
    (h0 : d0 ∣ D) (h1 : d ∣ D)
    (hcop : ∀ z : ZS3, IsCoprime z d0 → IsCoprime z d → IsCoprime z D)
    {χ0 : QChar d0} {χ : QChar d}
    (heps0 : qCharEval χ0 eta = 1) (heps : qCharEval χ eta = 1)
    (heps12 : qCharEval (qChangeLevel h0 χ0 * qChangeLevel h1 χ) eta = 1)
    (a0 a : Bool) {z : ZS3} (hz : IsRep z) :
    psiChar (qChangeLevel h0 χ0 * qChangeLevel h1 χ) (xor a0 a) 0 z =
      psiChar χ0 a0 0 z * psiChar χ a 0 z := by
  have hpos := hz.emb1_pos
  by_cases hc : IsCoprime z D
  · have heval : qCharEval (qChangeLevel h0 χ0 * qChangeLevel h1 χ) z =
        qCharEval χ0 z * qCharEval χ z := by
      change (qChangeLevel h0 χ0 * qChangeLevel h1 χ) (qModMk D z) = _
      rw [MulChar.mul_apply]
      change qCharEval (qChangeLevel h0 χ0) z * qCharEval (qChangeLevel h1 χ) z = _
      rw [qChangeLevel_eval_of_isCoprime h0 χ0 hc, qChangeLevel_eval_of_isCoprime h1 χ hc]
    have hsgn : sgnPow (xor a0 a) z = sgnPow a0 z * sgnPow a z := by
      have hsq := sgnPow_sq true hz.ne_zero
      cases a0 <;> cases a
      · simp only [Bool.xor_false, sgnPow_false, mul_one]
      · simp only [Bool.false_xor, sgnPow_false, one_mul]
      · simp only [Bool.xor_false, sgnPow_false, mul_one]
      · simp only [Bool.xor_self, sgnPow_false]
        rw [← sq, hsq]
    rw [psiChar_zero_of_eta_one hD heps12 (xor a0 a) hpos,
      psiChar_zero_of_eta_one hd0 heps0 a0 hpos, psiChar_zero_of_eta_one hd heps a hpos,
      heval, hsgn]
    ring
  · rw [psiChar_eq_zero_of_not_isCoprime _ _ _ hc]
    rcases not_and_or.mp (fun h : IsCoprime z d0 ∧ IsCoprime z d => hc (hcop z h.1 h.2))
      with h | h
    · rw [psiChar_eq_zero_of_not_isCoprime χ0 a0 0 h, zero_mul]
    · rw [psiChar_eq_zero_of_not_isCoprime χ a 0 h, mul_zero]

set_option maxHeartbeats 800000 in

private lemma qLFunction_quadratic_siegel_eventual {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c Q0 : ℝ, 0 < c ∧ 2 ≤ Q0 ∧
      ∀ (d : ZS3), IsRep d → ∀ (χ : QChar d) (a : Bool),
        qIsPrimitive χ → qCharEval χ eta = 1 → (χ ≠ 1 ∨ a = true) → χ ^ 2 = 1 →
        Q0 ≤ (qnorm d : ℝ) → c * (qnorm d : ℝ) ^ (-ε) ≤ ‖qLFunction χ a 0 1‖ := by
  obtain ⟨R0, β0, hR0_pos, hβ0_lt1, hmaster⟩ := qZeta_master
  let β_cut : ℝ := max (max (7 / 8 : ℝ) β0) (1 - ε / 100)
  have hβ_cut_lt1 : β_cut < 1 := max_lt (max_lt (by norm_num) hβ0_lt1) (by linarith only [hε])
  by_cases hex : ∃ (d0 : ZS3) (_hp0 : IsRep d0) (χ0 : QChar d0) (a0 : Bool),
      qIsPrimitive χ0 ∧ qCharEval χ0 eta = 1 ∧ (χ0 ≠ 1 ∨ a0 = true) ∧ χ0 ^ 2 = 1 ∧
      ∃ β : ℝ, β_cut ≤ β ∧ β < 1 ∧ qLFunction χ0 a0 0 (β : ℂ) = 0
  ·
    rcases hex with ⟨d0, hp0, χ0, a0, hprim0, heps0, hne0, hχ0_sq, β, hβ_lo, hβ_lt1, hχ0_zero⟩
    have hd0 : d0 ≠ 0 := hp0.ne_zero
    obtain ⟨Ksp, hKsp_pos, hKsp⟩ := qLFunction_norm_small_power (ε := ε / 8)
      (by linarith only [hε]) (by linarith only [hε1])
    let A1 : ℝ := (15360 : ℝ) ^ 3 * (qnorm d0 : ℝ)
    let Q0 : ℝ := max (max (2 : ℝ) (20 * (18000 * A1))) ((qnorm d0 : ℝ) + 1)
    let Cdiv : ℝ := R0 * (‖qLFunction χ0 a0 0 1‖ + 1) * (Ksp * (81 * (qnorm d0 : ℝ)) ^ (ε / 4))
    let c : ℝ := ((1 - β) / (2 * (2 - β))) / Cdiv
    have hd0_pos : (0 : ℝ) < qnorm d0 := by exact_mod_cast (qnorm_pos_iff d0).mpr hd0
    have hCdiv_pos : 0 < Cdiv := by dsimp [Cdiv]; positivity
    have hc_pos : 0 < c := by
      have h1 : 0 < 1 - β := by linarith only [hβ_lt1]
      have h2 : 0 < 2 - β := by linarith only [hβ_lt1]
      dsimp [c]; positivity
    refine ⟨c, Q0, hc_pos, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
    intro d hp χ a hprim heps hne hχ_sq hd_ge
    have hd : d ≠ 0 := hp.ne_zero
    have hd_gt_d0 : (qnorm d0 : ℝ) < (qnorm d : ℝ) := by
      have h := (le_max_right _ _).trans hd_ge; linarith only [h]
    have hd_ne_d0 : d0 ≠ d := fun h => by rw [h] at hd_gt_d0; exact lt_irrefl _ hd_gt_d0
    have hd_ge2 : (2 : ℝ) ≤ qnorm d := ((le_max_left _ _).trans (le_max_left _ _)).trans hd_ge
    have hd_geQA : 20 * (18000 * A1) ≤ (qnorm d : ℝ) :=
      ((le_max_right _ _).trans (le_max_left _ _)).trans hd_ge
    let D : ZS3 := toRep (d0 * d)
    have hD_ne : D ≠ 0 := (toRep_isRep (mul_ne_zero hd0 hd)).ne_zero
    have hd0D : d0 ∣ D := (toRep_associated _).dvd_iff_dvd_right.mpr (dvd_mul_right d0 d)
    have hdD : d ∣ D := (toRep_associated _).dvd_iff_dvd_right.mpr (dvd_mul_left d d0)
    let ψ12 : QChar D := qChangeLevel hd0D χ0 * qChangeLevel hdD χ
    let a12 : Bool := xor a0 a
    have hψ12_ne1 : ψ12 ≠ 1 :=
      qProdChar_ne_one hp0 hp hprim0 hprim (Or.inl hd_ne_d0) hχ_sq
    have hne12 : ψ12 ≠ 1 ∨ a12 = true := Or.inl hψ12_ne1
    have hψ12_eps : qCharEval ψ12 eta = 1 := by
      change (qChangeLevel hd0D χ0 * qChangeLevel hdD χ) (qModMk D eta) = 1
      rw [MulChar.mul_apply]
      change qCharEval (qChangeLevel hd0D χ0) eta * qCharEval (qChangeLevel hdD χ) eta = 1
      rw [qChangeLevel_eval_of_isCoprime hd0D χ0 (isCoprime_eta D),
        qChangeLevel_eval_of_isCoprime hdD χ (isCoprime_eta D), heps0, heps, one_mul]
    have hψ12_sq : ψ12 ^ 2 = 1 := by
      dsimp [ψ12]; rw [mul_pow]
      have h1 : qChangeLevel hd0D χ0 ^ 2 = 1 := by
        rw [sq, ← qChangeLevel_mul, ← sq, hχ0_sq, qChangeLevel_one]
      have h2 : qChangeLevel hdD χ ^ 2 = 1 := by
        rw [sq, ← qChangeLevel_mul, ← sq, hχ_sq, qChangeLevel_one]
      rw [h1, h2, one_mul]
    have hcopD : ∀ z : ZS3, IsCoprime z d0 → IsCoprime z d → IsCoprime z D := by
      intro z h0 h1
      have hz_mul : IsCoprime z (d0 * d) := h0.mul_right h1
      rcases toRep_associated (d0 * d) with ⟨u, hu⟩
      rw [← hu] at hz_mul
      exact hz_mul.of_mul_right_left
    have hprod : ∀ z : ZS3, IsRep z →
        psiChar ψ12 a12 0 z = psiChar χ0 a0 0 z * psiChar χ a 0 z := fun z hz =>
      psiChar_prod_eq hD_ne hd0 hd hd0D hdD hcopD heps0 heps hψ12_eps a0 a hz
    have hgnD : qnorm D = qnorm d0 * qnorm d := by dsimp [D]; rw [qnorm_toRep, qnorm_mul]
    let P : ℂ → ℂ := fun s => qLFunction χ0 a0 0 s * qLFunction χ a 0 s * qLFunction ψ12 a12 0 s
    let b : ℕ → ℂ := fun n =>
      qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ0 a0 0 n + qLogCoeff χ a 0 n +
        qLogCoeff ψ12 a12 0 n
    have hP_diff : DifferentiableOn ℂ P {s : ℂ | 1 / 2 < s.re} := by
      intro s hs
      exact (((qLFunction_differentiableAt_half hd0 hne0 heps0 hs).mul
        (qLFunction_differentiableAt_half hd hne heps hs)).mul
        (qLFunction_differentiableAt_half hD_ne hne12 hψ12_eps hs)).differentiableWithinAt
    have hP_bnd : ∀ s ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ), ‖P s‖ ≤ A1 * (qnorm d : ℝ) ^ 2 := by
      intro s hs
      dsimp [P]; rw [norm_mul, norm_mul]
      have h0 := qLFunction_norm_closedBall hd0 hne0 heps0 hs
      have h1 := qLFunction_norm_closedBall hd hne heps hs
      have h2 := qLFunction_norm_closedBall hD_ne hne12 hψ12_eps hs
      rw [hgnD, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)] at h2
      have hmul : ‖qLFunction χ0 a0 0 s‖ * ‖qLFunction χ a 0 s‖ * ‖qLFunction ψ12 a12 0 s‖ ≤
          (15360 * Real.sqrt (qnorm d0 : ℝ)) * (15360 * Real.sqrt (qnorm d : ℝ)) *
            (15360 * (Real.sqrt (qnorm d0 : ℝ) * Real.sqrt (qnorm d : ℝ))) :=
        mul_le_mul (mul_le_mul h0 h1 (norm_nonneg _) (by positivity)) h2 (norm_nonneg _)
          (by positivity)
      refine hmul.trans ?_
      have hs0 : Real.sqrt (qnorm d0 : ℝ) * Real.sqrt (qnorm d0 : ℝ) = (qnorm d0 : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      have hs1 : Real.sqrt (qnorm d : ℝ) * Real.sqrt (qnorm d : ℝ) = (qnorm d : ℝ) :=
        Real.mul_self_sqrt (Nat.cast_nonneg _)
      have heq : (15360 * Real.sqrt (qnorm d0 : ℝ)) * (15360 * Real.sqrt (qnorm d : ℝ)) *
            (15360 * (Real.sqrt (qnorm d0 : ℝ) * Real.sqrt (qnorm d : ℝ))) =
          A1 * (qnorm d : ℝ) := by
        dsimp [A1]
        calc (15360 * Real.sqrt (qnorm d0 : ℝ)) * (15360 * Real.sqrt (qnorm d : ℝ)) *
              (15360 * (Real.sqrt (qnorm d0 : ℝ) * Real.sqrt (qnorm d : ℝ)))
            = 15360 ^ 3 * (Real.sqrt (qnorm d0 : ℝ) * Real.sqrt (qnorm d0 : ℝ)) *
              (Real.sqrt (qnorm d : ℝ) * Real.sqrt (qnorm d : ℝ)) := by ring
          _ = 15360 ^ 3 * (qnorm d0 : ℝ) * (qnorm d : ℝ) := by rw [hs0, hs1]
      rw [heq]
      have hA1_nn : 0 ≤ A1 := by dsimp [A1]; positivity
      exact mul_le_mul_of_nonneg_left (by nlinarith only [hd_ge2]) hA1_nn
    have hP_im : ∀ x : ℝ, 1 / 2 < x → (P (x : ℂ)).im = 0 := by
      intro x hx
      dsimp [P]
      have i0 := qLFunction_im_zero_of_quadratic hd0 hne0 heps0 hχ0_sq hx
      have i1 := qLFunction_im_zero_of_quadratic hd hne heps hχ_sq hx
      have i2 := qLFunction_im_zero_of_quadratic hD_ne hne12 hψ12_eps hψ12_sq hx
      simp [Complex.mul_im, i0, i1, i2]
    have hF_exp : ∀ s : ℂ, 1 < s.re → qZeta s * P s = Complex.exp (LSeries b s) := by
      intro s hs
      dsimp [P]
      rw [← LSeries_qRepCount_eq_qZeta hs,
        show (fun n => (qRepCount n : ℂ)) = qDirCoeff (1 : QChar 1) false 0 from
          funext fun n => (qDirCoeff_one_zero_modOne n).symm,
        qLFunction_eq_LSeries hd0 χ0 a0 0 hs, qLFunction_eq_LSeries hd χ a 0 hs,
        qLFunction_eq_LSeries hD_ne ψ12 a12 0 hs,
        LSeries_qDirCoeff_eq_exp_qLogCoeff one_ne_zero (1 : QChar 1) false 0 hs,
        LSeries_qDirCoeff_eq_exp_qLogCoeff hd0 χ0 a0 0 hs,
        LSeries_qDirCoeff_eq_exp_qLogCoeff hd χ a 0 hs,
        LSeries_qDirCoeff_eq_exp_qLogCoeff hD_ne ψ12 a12 0 hs]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      have s1 := LSeriesSummable_qLogCoeff one_ne_zero (1 : QChar 1) false 0 hs
      have s2 := LSeriesSummable_qLogCoeff hd0 χ0 a0 0 hs
      have s3 := LSeriesSummable_qLogCoeff hd χ a 0 hs
      have s4 := LSeriesSummable_qLogCoeff hD_ne ψ12 a12 0 hs
      have h12 := (LSeries_add s1 s2).symm
      have h123 := (LSeries_add (s1.add s2) s3).symm
      have h1234 := (LSeries_add ((s1.add s2).add s3) s4).symm
      rw [← add_assoc, ← add_assoc]
      calc LSeries (qLogCoeff (1 : QChar 1) false 0) s + LSeries (qLogCoeff χ0 a0 0) s +
              LSeries (qLogCoeff χ a 0) s + LSeries (qLogCoeff ψ12 a12 0) s
          = LSeries (qLogCoeff (1 : QChar 1) false 0 + qLogCoeff χ0 a0 0) s +
              LSeries (qLogCoeff χ a 0) s + LSeries (qLogCoeff ψ12 a12 0) s := by rw [h12]
        _ = LSeries (qLogCoeff (1 : QChar 1) false 0 + qLogCoeff χ0 a0 0 + qLogCoeff χ a 0) s +
              LSeries (qLogCoeff ψ12 a12 0) s := by rw [h123]
        _ = LSeries b s := h1234
    have hb_nn : ∀ n : ℕ, 0 ≤ (b n).re ∧ (b n).im = 0 := by
      intro n
      by_cases hn : n ≤ 1
      · have h0 : b n = 0 := by simp [b, qLogCoeff, hn]
        simp [h0]
      · have hb_eq : b n = (∑ z ∈ qRepNormSet n, (qLambda z : ℂ) *
            ((1 + psiChar χ0 a0 0 z) * (1 + psiChar χ a 0 z))) / (Real.log (n : ℝ) : ℂ) := by
          dsimp only [b, qLogCoeff]; simp only [ite_eq_right hn]
          rw [← add_div, ← add_div, ← add_div]
          congr 1
          unfold qPrimeCoeff
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun z hz => ?_
          have hzr := (mem_qRepNormSet.mp hz).1
          rw [psiChar_one_modOne hzr.ne_zero, hprod z hzr]
          ring
        rw [hb_eq]
        refine qLambdaWeighted_div_log_nonneg (fun z _ => ?_) n
        obtain ⟨r0, i0⟩ := one_add_psiChar_re_nonneg hd0 heps0 hχ0_sq a0 z
        obtain ⟨r1, i1⟩ := one_add_psiChar_re_nonneg hd heps hχ_sq a z
        refine ⟨?_, ?_⟩
        · rw [Complex.mul_re, i0, i1, mul_zero, sub_zero]; exact mul_nonneg r0 r1
        · rw [Complex.mul_im, i0, i1, mul_zero, zero_mul, add_zero]
    have hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ) := by
      have hle : LSeries.abscissaOfAbsConv b ≤ 1 := by
        refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun s hs => ?_
        exact (((LSeriesSummable_qLogCoeff one_ne_zero (1 : QChar 1) false 0 hs).add
          (LSeriesSummable_qLogCoeff hd0 χ0 a0 0 hs)).add
          (LSeriesSummable_qLogCoeff hd χ a 0 hs)).add
          (LSeriesSummable_qLogCoeff hD_ne ψ12 a12 0 hs)
      exact lt_of_le_of_lt hle (by exact_mod_cast (by norm_num : (1 : ℝ) < 2))
    have hPβ : 0 ≤ (P (β : ℂ)).re := by
      dsimp [P]; rw [hχ0_zero, zero_mul, zero_mul, Complex.zero_re]
    have hβ_lo' : max (7 / 8 : ℝ) β0 ≤ β := (le_max_left _ _).trans hβ_lo
    have hβε' : 50 * (1 - β) ≤ ε / 2 := by
      have : 1 - ε / 100 ≤ β := (le_max_right _ _).trans hβ_lo
      linarith only [this]
    have hres := hmaster P b A1 (qnorm d : ℝ) β (ε / 2) hP_diff hP_bnd hP_im hF_exp hb_nn hb_absc
      (by dsimp [A1]; positivity) hd_ge2 hd_geQA hβ_lo' hβ_lt1 hβε' hPβ
    have hψ12_bnd : ‖qLFunction ψ12 a12 0 1‖ ≤
        Ksp * (81 * (qnorm d0 : ℝ)) ^ (ε / 4) * (qnorm d : ℝ) ^ (ε / 2) := by
      have h1 := hKsp D hD_ne ψ12 a12 0 (Or.inl hψ12_ne1) 1 (by simp; linarith only [hε])
      rw [norm_one, show ((|(0 : ℤ)| : ℝ) + 1) ^ 2 = 1 by norm_num, mul_one,
        show (1 + 2 : ℝ) ^ 4 = 81 by norm_num, hgnD, Nat.cast_mul,
        show 2 * (ε / 8) = ε / 4 by ring,
        show (qnorm d0 : ℝ) * (qnorm d : ℝ) * 81 = (81 * (qnorm d0 : ℝ)) * (qnorm d : ℝ) by ring,
        Real.mul_rpow (by positivity) (Nat.cast_nonneg _), ← mul_assoc] at h1
      have hpow_d : (qnorm d : ℝ) ^ (ε / 4) ≤ (qnorm d : ℝ) ^ (ε / 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith only [hd_ge2]) (by linarith only [hε])
      exact h1.trans (mul_le_mul_of_nonneg_left hpow_d (by positivity))
    have hP1_le : R0 * (P 1).re ≤ Cdiv * (qnorm d : ℝ) ^ (ε / 2) * ‖qLFunction χ a 0 1‖ := by
      have hre_le : (P 1).re ≤ ‖P 1‖ := Complex.re_le_norm _
      have hP1_norm : ‖P 1‖ =
          ‖qLFunction χ0 a0 0 1‖ * ‖qLFunction χ a 0 1‖ * ‖qLFunction ψ12 a12 0 1‖ := by
        dsimp [P]; rw [norm_mul, norm_mul]
      calc R0 * (P 1).re
          ≤ R0 * (‖qLFunction χ0 a0 0 1‖ * ‖qLFunction χ a 0 1‖ * ‖qLFunction ψ12 a12 0 1‖) := by
            rw [← hP1_norm]; exact mul_le_mul_of_nonneg_left hre_le hR0_pos.le
        _ ≤ R0 * ((‖qLFunction χ0 a0 0 1‖ + 1) * ‖qLFunction χ a 0 1‖ *
              (Ksp * (81 * (qnorm d0 : ℝ)) ^ (ε / 4) * (qnorm d : ℝ) ^ (ε / 2))) := by
            refine mul_le_mul_of_nonneg_left ?_ hR0_pos.le
            refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only) (norm_nonneg _))
              hψ12_bnd (norm_nonneg _) (by positivity)
        _ = Cdiv * (qnorm d : ℝ) ^ (ε / 2) * ‖qLFunction χ a 0 1‖ := by dsimp [Cdiv]; ring
    have hnd_pos : (0 : ℝ) < qnorm d := by linarith only [hd_ge2]
    have hcomb := hres.trans hP1_le
    calc c * (qnorm d : ℝ) ^ (-ε)
        = (((1 - β) / (2 * (2 - β))) * (qnorm d : ℝ) ^ (-(ε / 2))) /
            (Cdiv * (qnorm d : ℝ) ^ (ε / 2)) := by
          have hrpow : (qnorm d : ℝ) ^ (-ε) =
              (qnorm d : ℝ) ^ (-(ε / 2)) / (qnorm d : ℝ) ^ (ε / 2) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hnd_pos.le, ← Real.rpow_add hnd_pos]
            congr 1; ring
          dsimp only [c]; rw [hrpow, div_mul_div_comm]
      _ ≤ (Cdiv * (qnorm d : ℝ) ^ (ε / 2) * ‖qLFunction χ a 0 1‖) /
            (Cdiv * (qnorm d : ℝ) ^ (ε / 2)) :=
          div_le_div_of_nonneg_right hcomb (by positivity)
      _ = ‖qLFunction χ a 0 1‖ := mul_div_cancel_left₀ _ (by positivity)
  ·
    have hex' : ∀ (d0 : ZS3), IsRep d0 → ∀ (χ0 : QChar d0) (a0 : Bool),
        qIsPrimitive χ0 → qCharEval χ0 eta = 1 → (χ0 ≠ 1 ∨ a0 = true) → χ0 ^ 2 = 1 →
        ∀ β : ℝ, β_cut ≤ β → β < 1 → qLFunction χ0 a0 0 (β : ℂ) ≠ 0 :=
      fun d0 hp0 χ0 a0 h1 h2 h3 h4 β hb1 hb2 hz =>
        hex ⟨d0, hp0, χ0, a0, h1, h2, h3, h4, β, hb1, hb2, hz⟩
    let A2 : ℝ := 15360
    let Q0 : ℝ := max (2 : ℝ) (20 * (18000 * A2))
    let c : ℝ := ((1 - β_cut) / (2 * (2 - β_cut))) / R0
    have hc_pos : 0 < c := by
      have h1 : 0 < 1 - β_cut := by linarith only [hβ_cut_lt1]
      have h2 : 0 < 2 - β_cut := by linarith only [hβ_cut_lt1]
      dsimp [c]; positivity
    refine ⟨c, Q0, hc_pos, le_max_left _ _, ?_⟩
    intro d hp χ a hprim heps hne hχ_sq hd_ge
    have hd : d ≠ 0 := hp.ne_zero
    have hd_ge2 : (2 : ℝ) ≤ qnorm d := (le_max_left _ _).trans hd_ge
    have hd_geQA : 20 * (18000 * A2) ≤ (qnorm d : ℝ) := (le_max_right _ _).trans hd_ge
    let b : ℕ → ℂ := fun n => qLogCoeff (1 : QChar 1) false 0 n + qLogCoeff χ a 0 n
    have hP_diff : DifferentiableOn ℂ (qLFunction χ a 0) {s : ℂ | 1 / 2 < s.re} :=
      fun s hs => (qLFunction_differentiableAt_half hd hne heps hs).differentiableWithinAt
    have hP_bnd : ∀ s ∈ Metric.closedBall (2 : ℂ) (11 / 8 : ℝ),
        ‖qLFunction χ a 0 s‖ ≤ A2 * (qnorm d : ℝ) ^ 2 := by
      intro s hs
      have h1 := qLFunction_norm_closedBall hd hne heps hs
      have hsq : Real.sqrt (qnorm d : ℝ) ≤ (qnorm d : ℝ) ^ 2 := by
        have hle1 : Real.sqrt (qnorm d : ℝ) ≤ (qnorm d : ℝ) := by
          rw [Real.sqrt_le_iff]; exact ⟨by linarith only [hd_ge2], by nlinarith only [hd_ge2]⟩
        nlinarith only [hle1, hd_ge2]
      dsimp [A2]; nlinarith only [h1, hsq]
    have hP_im : ∀ x : ℝ, 1 / 2 < x → (qLFunction χ a 0 (x : ℂ)).im = 0 :=
      fun x hx => qLFunction_im_zero_of_quadratic hd hne heps hχ_sq hx
    have hF_exp : ∀ s : ℂ, 1 < s.re →
        qZeta s * qLFunction χ a 0 s = Complex.exp (LSeries b s) :=
      fun s hs => qZeta_mul_qLFunction_eq_exp hd χ a hs
    have hb_nn : ∀ n : ℕ, 0 ≤ (b n).re ∧ (b n).im = 0 :=
      fun n => qLogCoeff_one_add_nonneg hd heps hχ_sq a n
    have hb_absc : LSeries.abscissaOfAbsConv b < (2 : ℝ) :=
      abscissa_qLogCoeff_one_add_lt_two hd χ a
    have hPβ : 0 ≤ (qLFunction χ a 0 (β_cut : ℂ)).re := by
      by_contra hneg
      have hneg' : (qLFunction χ a 0 (β_cut : ℂ)).re < 0 := lt_of_not_ge hneg
      have h2_pos : 0 < (qLFunction χ a 0 ((2 : ℝ) : ℂ)).re :=
        qLFunction_re_pos_of_one_lt hd a heps hχ_sq (by norm_num)
      have hcont : ContinuousOn (fun x : ℝ => (qLFunction χ a 0 (x : ℂ)).re) (Set.Icc β_cut 2) := by
        intro x hx
        have hx_half : (1 / 2 : ℝ) < x := by
          have : (7 / 8 : ℝ) ≤ β_cut := (le_max_left _ _).trans (le_max_left _ _)
          linarith only [this, hx.1]
        have hd_c : DifferentiableAt ℂ (qLFunction χ a 0) (x : ℂ) :=
          qLFunction_differentiableAt_half hd hne heps (by simpa using hx_half)
        have hcomp : ContinuousAt (fun t : ℝ => (qLFunction χ a 0 (t : ℂ)).re) x :=
          Complex.continuous_re.continuousAt.comp
            (hd_c.continuousAt.comp Complex.continuous_ofReal.continuousAt)
        exact hcomp.continuousWithinAt
      have h0_mem : (0 : ℝ) ∈ Set.Icc ((qLFunction χ a 0 (β_cut : ℂ)).re)
          ((qLFunction χ a 0 ((2 : ℝ) : ℂ)).re) := ⟨hneg'.le, h2_pos.le⟩
      obtain ⟨x0, hx0_mem, hx0_zero⟩ :=
        intermediate_value_Icc (by linarith only [hβ_cut_lt1]) hcont h0_mem
      have hx0_half : (1 / 2 : ℝ) < x0 := by
        have : (7 / 8 : ℝ) ≤ β_cut := (le_max_left _ _).trans (le_max_left _ _)
        linarith only [this, hx0_mem.1]
      have hx0_c : qLFunction χ a 0 (x0 : ℂ) = 0 :=
        Complex.ext (by simpa using hx0_zero) (by simpa using hP_im x0 hx0_half)
      rcases lt_trichotomy x0 1 with hlt | rfl | hgt
      · exact hex' d hp χ a hprim heps hne hχ_sq x0 hx0_mem.1 hlt hx0_c
      · exact qLFunction_ne_zero_at_one_of_real hp hprim hne heps hχ_sq (by simpa using hx0_c)
      · have hpos := qLFunction_re_pos_of_one_lt hd a heps hχ_sq hgt
        dsimp only at hx0_zero; rw [hx0_zero] at hpos; exact lt_irrefl 0 hpos
    have hβ_lo' : max (7 / 8 : ℝ) β0 ≤ β_cut := le_max_left _ _
    have hβε' : 50 * (1 - β_cut) ≤ ε / 2 := by
      have : 1 - ε / 100 ≤ β_cut := le_max_right _ _; linarith only [this]
    have hres := hmaster (qLFunction χ a 0) b A2 (qnorm d : ℝ) β_cut (ε / 2) hP_diff hP_bnd hP_im
      hF_exp hb_nn hb_absc (by dsimp [A2]; norm_num) hd_ge2 hd_geQA hβ_lo' hβ_cut_lt1 hβε' hPβ
    have hre_le : (qLFunction χ a 0 1).re ≤ ‖qLFunction χ a 0 1‖ := Complex.re_le_norm _
    have hpow_le : (qnorm d : ℝ) ^ (-ε) ≤ (qnorm d : ℝ) ^ (-(ε / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hd_ge2]) (by linarith only [hε])
    calc c * (qnorm d : ℝ) ^ (-ε)
        ≤ c * (qnorm d : ℝ) ^ (-(ε / 2)) := mul_le_mul_of_nonneg_left hpow_le hc_pos.le
      _ = (((1 - β_cut) / (2 * (2 - β_cut))) * (qnorm d : ℝ) ^ (-(ε / 2))) / R0 := by
          dsimp [c]; ring
      _ ≤ (R0 * (qLFunction χ a 0 1).re) / R0 := div_le_div_of_nonneg_right hres hR0_pos.le
      _ = (qLFunction χ a 0 1).re := mul_div_cancel_left₀ _ hR0_pos.ne'
      _ ≤ ‖qLFunction χ a 0 1‖ := hre_le

private lemma qLFunction_one_finite_lower_quadratic (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ZS3), IsRep d → qnorm d ≤ N →
      ∀ (χ : QChar d) (a : Bool), qIsPrimitive χ → qCharEval χ eta = 1 → (χ ≠ 1 ∨ a = true) →
        χ ^ 2 = 1 → c ≤ ‖qLFunction χ a 0 1‖ := by
  have hper_d : ∀ d ∈ qRepBall N, ∃ c : ℝ, 0 < c ∧
      ∀ (χ : QChar d) (a : Bool), qIsPrimitive χ → qCharEval χ eta = 1 → (χ ≠ 1 ∨ a = true) →
        χ ^ 2 = 1 → c ≤ ‖qLFunction χ a 0 1‖ := by
    intro d hd_mem
    have hp : IsRep d := (mem_qRepBall.mp hd_mem).1
    have hd : d ≠ 0 := hp.ne_zero
    let _ : Fintype (QChar d) := fintypeQChar hd
    let S : Finset (QChar d × Bool) :=
      Finset.univ.filter (fun q : QChar d × Bool =>
        qIsPrimitive q.1 ∧ qCharEval q.1 eta = 1 ∧ (q.1 ≠ 1 ∨ q.2 = true) ∧ q.1 ^ 2 = 1)
    obtain ⟨c, hc, hcb⟩ := OAI.LargePrimeGaps.finite_positive_lower S
      (fun q => ‖qLFunction q.1 q.2 0 1‖)
      (fun q hq => by
        rcases (Finset.mem_filter.mp hq).2 with ⟨hprim, heps, hne, hsq⟩
        exact norm_pos_iff.mpr (qLFunction_ne_zero_at_one_of_real hp hprim hne heps hsq))
    exact ⟨c, hc, fun χ a hprim heps hne hsq =>
      hcb (χ, a) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprim, heps, hne, hsq⟩)⟩
  choose cd hcd_pos hcd_le using hper_d
  obtain ⟨c, hc, hcb⟩ := OAI.LargePrimeGaps.finite_positive_lower (qRepBall N).attach
    (fun d => cd d.1 d.2) (fun d _ => hcd_pos d.1 d.2)
  refine ⟨c, hc, fun d hp hdn χ a hprim heps hne hsq => ?_⟩
  have hmem : d ∈ qRepBall N := mem_qRepBall.mpr ⟨hp, hdn⟩
  exact (hcb ⟨d, hmem⟩ (Finset.mem_attach _ _)).trans (hcd_le d hmem χ a hprim heps hne hsq)

theorem qLFunction_quadratic_siegel {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ (d : ZS3), IsRep d → ∀ (χ : QChar d) (a : Bool),
      qIsPrimitive χ → qCharEval χ eta = 1 → (χ ≠ 1 ∨ a = true) → χ ^ 2 = 1 →
        c * ((qnorm d : ℝ) + 1) ^ (-ε) ≤ ‖qLFunction χ a 0 1‖ := by
  obtain ⟨c1, Q0, hc1_pos, _hQ0_ge2, hbig⟩ := qLFunction_quadratic_siegel_eventual hε hε1
  obtain ⟨c2, hc2_pos, hsmall⟩ := qLFunction_one_finite_lower_quadratic ⌈Q0⌉₊
  refine ⟨min c1 c2, lt_min hc1_pos hc2_pos, fun d hp χ a hprim heps hne hχ_sq => ?_⟩
  have hd : d ≠ 0 := hp.ne_zero
  have hd_ge1 : (1 : ℝ) ≤ qnorm d := by exact_mod_cast (qnorm_pos_iff d).mpr hd
  by_cases hQ : Q0 ≤ (qnorm d : ℝ)
  · have hpow : ((qnorm d : ℝ) + 1) ^ (-ε) ≤ (qnorm d : ℝ) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos (by linarith only [hd_ge1]) (by linarith only)
        (by linarith only [hε])
    calc min c1 c2 * ((qnorm d : ℝ) + 1) ^ (-ε)
        ≤ c1 * ((qnorm d : ℝ) + 1) ^ (-ε) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (by positivity) _)
      _ ≤ c1 * (qnorm d : ℝ) ^ (-ε) := mul_le_mul_of_nonneg_left hpow hc1_pos.le
      _ ≤ ‖qLFunction χ a 0 1‖ := hbig d hp χ a hprim heps hne hχ_sq hQ
  · have hQ' : (qnorm d : ℝ) < Q0 := lt_of_not_ge hQ
    have hdn : qnorm d ≤ ⌈Q0⌉₊ := by
      have : (qnorm d : ℝ) ≤ (⌈Q0⌉₊ : ℝ) := hQ'.le.trans (Nat.le_ceil Q0)
      exact_mod_cast this
    have hpow : ((qnorm d : ℝ) + 1) ^ (-ε) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith only [hd_ge1]) (by linarith only [hε])
    calc min c1 c2 * ((qnorm d : ℝ) + 1) ^ (-ε)
        ≤ min c1 c2 * 1 := mul_le_mul_of_nonneg_left hpow (lt_min hc1_pos hc2_pos).le
      _ = min c1 c2 := mul_one _
      _ ≤ c2 := min_le_right _ _
      _ ≤ ‖qLFunction χ a 0 1‖ := hsmall d hp hdn χ a hprim heps hne hχ_sq

end

end ZS3Mitsui
end
