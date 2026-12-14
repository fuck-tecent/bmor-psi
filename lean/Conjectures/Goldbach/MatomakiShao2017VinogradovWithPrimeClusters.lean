import Mathlib
import Conjectures.Goldbach.PolynomialFourierTransference
import Conjectures.Goldbach.PrimeLocalCompatibleColors
import Conjectures.Goldbach.MatomakiShao2017VinogradovWithPrimeClusters.TransferenceCore
import Conjectures.Goldbach.MatomakiShao2017VinogradovWithPrimeClusters.ClusterRestriction
import Conjectures.Goldbach.MatomakiShao2017VinogradovWithPrimeClusters.ClusterWeight
import Conjectures.Goldbach.MatomakiShao2017VinogradovWithPrimeClusters.ClusterDivisorMoment
import Conjectures.Goldbach.MatomakiShao2017VinogradovWithPrimeClusters.ClusterFourier
import Conjectures.Goldbach.MatomakiShao2017VinogradovWithPrimeClusters.ClusterMajorMinor

open Finset BigOperators Real TZPS MaynardExpCluster PrimeLocalCompatibleColors MatomakiShao2017

private lemma nat_mod_eq_hmod_main (a b : ℕ) : Nat.mod a b = HMod.hMod a b := rfl

private lemma rpow_R_bounds {M : ℕ} (hM : 2 ^ 10000 ≤ M) :
    let R := Nat.floor ((M : ℝ) ^ (1 / 1000 : ℝ))
    let Reff := Nat.floor ((M : ℝ) ^ (1 / 20 : ℝ))
    R ^ 4 ≤ Reff ^ 2 ∧
    ((R ^ 4 : ℕ) : ℝ) ^ (11 / 10 : ℝ) ≤ 4 * (Reff : ℝ) ^ (1 / 10 : ℝ) := by
  intro R Reff
  have hM1n : 1 ≤ M := (Nat.one_le_pow 10000 2 (by norm_num)).trans hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1n
  have hMpos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le zero_lt_one hM1
  have hR_le : (R : ℝ) ≤ (M : ℝ) ^ (1 / 1000 : ℝ) := Nat.floor_le (by positivity)
  have hReff_1 : 1 ≤ Reff := Nat.le_floor (Real.one_le_rpow hM1 (by norm_num))
  have hReff_pos : (0 : ℝ) < (Reff : ℝ) := by exact_mod_cast hReff_1
  have hM20_le : (M : ℝ) ^ (1 / 20 : ℝ) ≤ 2 * (Reff : ℝ) := by
    have := Nat.lt_floor_add_one ((M : ℝ) ^ (1 / 20 : ℝ))
    have : (1 : ℝ) ≤ (Reff : ℝ) := by exact_mod_cast hReff_1
    linarith
  have hR4_le : ((R ^ 4 : ℕ) : ℝ) ≤ (M : ℝ) ^ (1 / 250 : ℝ) := by
    rw [Nat.cast_pow]
    calc (R : ℝ) ^ 4 ≤ ((M : ℝ) ^ (1 / 1000 : ℝ)) ^ 4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hR_le 4
      _ = (M : ℝ) ^ (1 / 250 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; norm_num
  have hR4_Reff : R ^ 4 ≤ Reff := Nat.le_floor (hR4_le.trans (Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)))
  constructor
  · exact hR4_Reff.trans (by rw [sq]; exact Nat.le_mul_self Reff)
  · have hReff_1r : (1 : ℝ) ≤ (Reff : ℝ) := by exact_mod_cast hReff_1
    calc ((R ^ 4 : ℕ) : ℝ) ^ (11 / 10 : ℝ)
        ≤ ((M : ℝ) ^ (1 / 250 : ℝ)) ^ (11 / 10 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hR4_le (by norm_num)
      _ = ((M : ℝ) ^ (1 / 20 : ℝ)) ^ (11 / 125 : ℝ) := by
          rw [← Real.rpow_mul hMpos.le, ← Real.rpow_mul hMpos.le]; norm_num
      _ ≤ (2 * (Reff : ℝ)) ^ (11 / 125 : ℝ) := Real.rpow_le_rpow (by positivity) hM20_le (by norm_num)
      _ ≤ (2 * (Reff : ℝ)) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith only [hReff_1r]) (by norm_num)
      _ = (2 : ℝ) ^ (1 / 10 : ℝ) * (Reff : ℝ) ^ (1 / 10 : ℝ) := Real.mul_rpow (by norm_num) hReff_pos.le
      _ ≤ 4 * (Reff : ℝ) ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_right
          ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 10 : ℝ) ≤ 1)).trans (by norm_num))
          (by positivity)

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.MatomakiShao2017VinogradovWithPrimeClusters : (letI := Classical.propDecidable;
∀ m : ℕ, 2 ≤ m →
  ∃ (H N₀ : ℕ),
    2 ≤ H ∧ 9 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N → N % 2 = 1 →
      ∃ p₁ ∈ Finset.Icc 2 N, ∃ p₂ ∈ Finset.Icc 2 N, ∃ p₃ ∈ Finset.Icc 2 N,
        p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
        p₁ + p₂ + p₃ = N ∧
        m ≤ (((Finset.Icc p₁ (p₁ + H)).filter (fun q : ℕ => q.Prime)).card) ∧
        m ≤ (((Finset.Icc p₂ (p₂ + H)).filter (fun q : ℕ => q.Prime)).card) ∧
        m ≤ (((Finset.Icc p₃ (p₃ + H)).filter (fun q : ℕ => q.Prime)).card)) := by
  classical
  intro m hm
  have hm1 : 1 ≤ m := by omega
  obtain ⟨M_abs, hM_abs1, hrestr⟩ := cluster_extension_29_10
  obtain ⟨ε_raw, hε_raw, htrans⟩ := ternary_transference (M₀ := M_abs) (δ₁ := 1 / 2) (η₁ := 1 / 10)
    hM_abs1 (by norm_num) (by norm_num) (by norm_num)
  set ε_dec : ℝ := min ε_raw (1 / 2)
  have hε_dec : 0 < ε_dec := lt_min hε_raw (by norm_num)
  have hε_le_half : ε_dec ≤ 1 / 2 := min_le_right _ _
  have hε_le_raw : ε_dec ≤ ε_raw := min_le_left _ _
  obtain ⟨K, D, R0, B, τ, ε, hK12, hD10, hD_K10, hD_eps, hD64, hD256, hR0_100, hBpos, hτ0, hτ1, hε0, hε960, hR_bds⟩ :=
    exists_maynard_params m hm (ε_dec / 4) (by positivity)
  have hK1 : 1 ≤ K := by omega
  set W := TZPS.primorial D
  obtain ⟨hW2, hWsq, _⟩ := primorial_props (by omega : 2 ≤ D)
  have hWpos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  have hφpos : (0 : ℝ) < (W.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (show 0 < W by omega)
  obtain ⟨M_four, hM_four⟩ := cluster_nu_fourier_decay hK12 hD10 hD_K10 hD_eps hD64 hR0_100 hBpos hτ0 hτ1 hε0 hε960 hε_dec
  obtain ⟨M_p1, hM_p1⟩ := cluster_interval_prime_lower (c_lo := 1 / 100) (c_hi := 9 / 10)
    (by norm_num) (by norm_num) (by norm_num) hK12 hD10 hD_K10 hD64 hR0_100 hBpos hτ0 hτ1 hε0 hε960
  obtain ⟨M_p3, hM_p3⟩ := cluster_interval_prime_lower (c_lo := 1 / 100) (c_hi := 9 / 50)
    (by norm_num) (by norm_num) (by norm_num) hK12 hD10 hD_K10 hD64 hR0_100 hBpos hτ0 hτ1 hε0 hε960
  obtain ⟨M_f1, hM_f1⟩ := cluster_interval_wFull_upper (c_lo := 1 / 100) (c_hi := 9 / 10)
    (by norm_num) (by norm_num) (by norm_num) hK12 hD10 hD_K10 hR0_100 hBpos hτ0 hτ1
  obtain ⟨M_f3, hM_f3⟩ := cluster_interval_wFull_upper (c_lo := 1 / 100) (c_hi := 9 / 50)
    (by norm_num) (by norm_num) (by norm_num) hK12 hD10 hD_K10 hR0_100 hBpos hτ0 hτ1
  have hK_le_D : K ≤ D := by
    have h1 : (K : ℝ) ≤ (230 * (K : ℝ)) ^ 10 := by
      have : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
      have _ := this; exact le_trans (by linarith) (le_self_pow₀ (by linarith) (by decide))
    exact_mod_cast (h1.trans (by linarith : (230 * (K : ℝ)) ^ 10 ≤ (D : ℝ)))
  set R_min := max (max R0 (W ^ 2 + 2)) 100
  set M_log := max ((3 * W) ^ 50) ((2 * R_min) ^ 1000)
  set M_min := max (max (max M_four (max M_p1 M_p3)) (max M_f1 M_f3))
    (max (max M_log (2 ^ 100000)) (max (10000 * (K + W + m + 1) ^ 8) (Nat.ceil (1 / ε_dec) + 1000)))
  refine ⟨max 2 (W * K), max 9 (W * (M_min + 10) + 3 * W), le_max_left _ _, le_max_left _ _, ?_⟩
  intro N hN hNodd
  have hNodd' : Odd N := Nat.odd_iff.mpr hNodd
  obtain ⟨b₁, b₂, b₃, hb1_1, hb1_lt, hb1_c, hb2_1, hb2_lt, hb2_c, hb3_1, hb3_lt, hb3_c, hbmod⟩ :=
    exists_odd_unit_triple hW2 hWsq hNodd'
  have hNb : 3 * W ≤ N := (Nat.le_add_left _ _).trans ((le_max_right 9 _).trans hN)
  set Nrem := N - (b₁ + b₂ + b₃)
  have hWdvd : W ∣ Nrem := (Nat.modEq_iff_dvd' (by omega)).mp hbmod
  set M := Nrem / W
  have hWM_eq : W * M = Nrem := Nat.mul_div_cancel' hWdvd
  have hM_ge : M_min ≤ M := by
    have h1 : W * (M_min + 10) + 3 * W ≤ N := (le_max_right 9 _).trans hN
    have hsub : Nrem + (b₁ + b₂ + b₃) = N := Nat.sub_add_cancel (by omega)
    have h2 : W * M_min ≤ W * M := by nlinarith only [h1, hsub, hWM_eq, hb1_lt, hb2_lt, hb3_lt, (hW2 : 2 ≤ W)]
    exact Nat.le_of_mul_le_mul_left h2 (by omega)
  have hM_poly : 10000 * (K + W + m + 1) ^ 8 ≤ M :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hM_ge))
  have h1000KW : 1000 * (K + W + m + 1) < M := by
    have hp8 : K + W + m + 1 ≤ (K + W + m + 1) ^ 8 := Nat.le_self_pow (by decide) _
    nlinarith only [hM_poly, hp8]
  haveI : NeZero M := ⟨by omega⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hW2r : (2 : ℝ) ≤ (W : ℝ) := by exact_mod_cast (hW2 : 2 ≤ W)
  have hM_log_ge : M_log ≤ M :=
    (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hM_ge))
  set R := Nat.floor ((M : ℝ) ^ (1 / 1000 : ℝ))
  have hR_ge_Rmin : R_min ≤ R := by
    refine Nat.le_floor ?_
    have h1 : (2 * (R_min : ℝ)) ^ 1000 ≤ (M : ℝ) := by
      exact_mod_cast ((le_max_right _ _).trans hM_log_ge)
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    have : (0 : ℝ) ≤ (R_min : ℝ) := Nat.cast_nonneg _
    linarith
  have hR_ge_R0 : R0 ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR_ge_Rmin)
  have hW2_le_R : W ^ 2 ≤ R := (Nat.le_add_right _ 2).trans ((le_max_right _ _).trans ((le_max_left _ _).trans hR_ge_Rmin))
  have hR2 : 2 ≤ R := le_trans (by omega : 2 ≤ 100) ((le_max_right _ _).trans hR_ge_Rmin)
  have hR_half : (M : ℝ) ^ (1 / 1000 : ℝ) / 2 ≤ (R : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((M : ℝ) ^ (1 / 1000 : ℝ))
    have hR100 : (100 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (le_trans (le_max_right _ _) hR_ge_Rmin)
    linarith
  have hlog_ratio : Real.log (3 * (W : ℝ) * (M : ℝ)) ≤ 1050 * Real.log (R : ℝ) := by
    have h3W : (3 * (W : ℝ)) ^ 50 ≤ (M : ℝ) := by
      exact_mod_cast ((le_max_left _ _).trans hM_log_ge)
    have hlog3W : Real.log (3 * (W : ℝ)) ≤ Real.log (M : ℝ) / 50 := by
      have h := Real.log_le_log (by positivity) h3W
      rw [Real.log_pow] at h; push_cast at h; linarith
    have hlogM_big : 50000 ≤ Real.log (M : ℝ) := by
      have h1 : Real.exp 50000 ≤ (M : ℝ) := by
        have he4 : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
        have h4 : Real.exp 50000 ≤ (4 : ℝ) ^ 50000 := by simpa [← Real.exp_nat_mul] using pow_le_pow_left₀ (Real.exp_pos 1).le he4 50000
        have h2 : (4 : ℝ) ^ 50000 = (2 : ℝ) ^ 100000 := by rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
        exact h4.trans (h2.le.trans (by exact_mod_cast ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hM_ge)))))
      have := Real.log_le_log (Real.exp_pos 50000) h1
      rwa [Real.log_exp] at this
    have hlogR : Real.log (M : ℝ) / 1000 - Real.log 2 ≤ Real.log (R : ℝ) := by
      have h := Real.log_le_log (by positivity) hR_half
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hMpos] at h
      linarith only [h]
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [Real.log_mul (by positivity) hMpos.ne']
    linarith only [hlog3W, hlogM_big, hlogR, hlog2]
  obtain ⟨D_ref, hD_ref_pos, hD2_bds, hQ1_Q2⟩ := hR_bds R hR_ge_R0
  set y := yMaynard W B τ R
  set lam := lambdaOfY K R W y
  have pick_slot : ∀ (b : ℕ) (hb1 : 1 ≤ b) (hbW : b < W) (hbc : Nat.Coprime b W)
      (c_hi α_tgt : ℝ),
      (c_hi = 9 / 10 ∧ α_tgt = 85 / 100 ∨ c_hi = 9 / 50 ∧ α_tgt = 15 / 100) →
      ∃ (j : Fin K) (f : ZMod M → ℝ),
        (∀ x, 0 ≤ f x ∧ f x ≤ clusterNu K D b B τ M j x) ∧
        (∀ x, 0 < f x →
          Nat.ceil ((1 / 100 : ℝ) * (M : ℝ)) ≤ x.val ∧
          x.val ≤ Nat.floor (c_hi * (M : ℝ)) ∧
          (W * (x.val + j.val) + b).Prime ∧
          m ≤ (Finset.univ.filter fun i : Fin K => j.val ≤ i.val ∧ (W * (x.val + i.val) + b).Prime).card) ∧
        α_tgt ≤ PolynomialTransfer.E f ∧
        PolynomialTransfer.E f ≤ 2 ∧
        ∑ r : ZMod M, ‖PolynomialTransfer.F f r‖ ^ (29 / 10 : ℝ) ≤ M_abs ^ (29 / 10 : ℝ) ∧
        (∀ r : ZMod M, ‖PolynomialTransfer.F (fun x => clusterNu K D b B τ M j x - 1) r‖ ≤ ε_dec) := by
    intro b hb1 hbW hbc c_hi α_tgt hcase
    set Ilo := Nat.ceil ((1 / 100 : ℝ) * (M : ℝ))
    set Ihi := Nat.floor (c_hi * (M : ℝ))
    have hc_hi_le : c_hi ≤ 9 / 10 := by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
    have hc_hi_nn : 0 ≤ c_hi := by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
    have hIhi_lt : Ihi < M := by
      have h1 : (Ihi : ℝ) ≤ (9 / 10 : ℝ) * (M : ℝ) := (Nat.floor_le (by positivity)).trans (mul_le_mul_of_nonneg_right hc_hi_le hMpos.le)
      exact_mod_cast (show (Ihi : ℝ) < (M : ℝ) by linarith)
    let isGood : ℕ → Fin K → Prop := fun x j =>
      Ilo ≤ x ∧ x ≤ Ihi ∧ (W * (x + j.val) + b).Prime ∧ R < W * (x + j.val) + b ∧
      m ≤ (Finset.univ.filter fun i : Fin K => j.val ≤ i.val ∧ (W * (x + i.val) + b).Prime).card
    let fOf : Fin K → ZMod M → ℝ := fun j x =>
      if isGood x.val j then clusterNu K D b B τ M j x else 0
    have hf_le_nu : ∀ j x, 0 ≤ fOf j x ∧ fOf j x ≤ clusterNu K D b B τ M j x := by
      intro j x
      have hnu_nn : 0 ≤ clusterNu K D b B τ M j x := by
        unfold clusterNu; dsimp only; split_ifs with hp
        · have hlog_nn : 0 ≤ Real.log ((W * (x.val + j.val) + b : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hp.1.one_le)
          have hQ2_pos : 0 < Q2 R W j lam := lt_of_lt_of_le (by linarith [hD_ref_pos, hε960, mul_pos (show 0 < 1 - ε by linarith) hD_ref_pos])
            ((mul_le_mul_of_nonneg_left (hD2_bds j).1 (by linarith)).trans (hD2_bds j).2)
          exact mul_nonneg (mul_nonneg (by positivity) hlog_nn) (div_nonneg (wExcl_nonneg _ _ _ _ _ _ _) hQ2_pos.le)
        · exact le_rfl
      dsimp [fOf]; split_ifs
      · exact ⟨hnu_nn, le_rfl⟩
      · exact ⟨le_rfl, hnu_nn⟩
    have hnu_dec : ∀ j r, ‖PolynomialTransfer.F (fun x => clusterNu K D b B τ M j x - 1) r‖ ≤ ε_dec := fun j r =>
      hM_four M (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hM_ge))) b hb1 hbW hbc j r
    have hprime_lo : ∀ j : Fin K, (c_hi - 1 / 100 - 1 / 1000) * (M : ℝ) ≤
        ((W.totient : ℝ) / (W : ℝ) / Q2 R W j lam) *
          ∑ x ∈ Finset.Icc Ilo Ihi,
            if (W * (x + j.val) + b).Prime ∧ R < W * (x + j.val) + b then
              Real.log ((W * (x + j.val) + b : ℕ) : ℝ) * wExcl K R W b lam j x
            else 0 := by
      intro j; rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hM_p1 M (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hM_ge)))) b hb1 hbW hbc j
      · exact hM_p3 M (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hM_ge)))) b hb1 hbW hbc j
    have hQ1_nn : 0 ≤ Q1 K R W lam := (hM_f1 M (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hM_ge))) b hb1 hbW hbc).1
    have hfull_hi : ∑ x ∈ Finset.Icc Ilo Ihi, wFull K R W b lam x ≤
        (c_hi - 1 / 100 + 1 / 1000) * (M : ℝ) * Q1 K R W lam + (M : ℝ) ^ (1 / 2 : ℝ) := by
      rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact (hM_f1 M (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hM_ge))) b hb1 hbW hbc).2
      · exact (hM_f3 M (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hM_ge))) b hb1 hbW hbc).2
    have hQ2_ref : ∀ j : Fin K, (1 - ε) * max 1 D_ref ≤ Q2 R W j lam := fun j =>
      (mul_le_mul_of_nonneg_left (max_le (one_le_D2_diag_yMaynard hBpos.le hτ0.le hR2 j) (hD2_bds j).1) (by linarith)).trans (hD2_bds j).2
    have havg_sum : (K : ℝ) * α_tgt ≤ ∑ j : Fin K, PolynomialTransfer.E (fOf j) := by
      have hj_eq : ∀ j : Fin K, (M : ℝ) * PolynomialTransfer.E (fOf j) ≥
          ((W.totient : ℝ) / (W : ℝ) / Q2 R W j lam) *
            (∑ x ∈ Finset.Icc Ilo Ihi,
              if (W * (x + j.val) + b).Prime ∧ R < W * (x + j.val) + b then
                Real.log ((W * (x + j.val) + b : ℕ) : ℝ) * wExcl K R W b lam j x else 0) -
          ((W.totient : ℝ) / (W : ℝ) / ((1 - ε) * max 1 D_ref)) * Real.log (3 * (W : ℝ) * (M : ℝ)) *
            ∑ x ∈ Finset.Icc Ilo Ihi,
              (if (W * (x + j.val) + b).Prime ∧ ¬ m ≤ (Finset.univ.filter fun i : Fin K => j.val ≤ i.val ∧ (W * (x + i.val) + b).Prime).card
               then (1 : ℝ) else 0) * wFull K R W b lam x := by
        intro j
        unfold PolynomialTransfer.E; rw [mul_div_cancel₀ _ hMpos.ne']
        have hsum_zmod : ∑ x : ZMod M, fOf j x = ∑ x ∈ Finset.Icc Ilo Ihi,
            if (W * (x + j.val) + b).Prime ∧ R < W * (x + j.val) + b ∧
               m ≤ (Finset.univ.filter fun i : Fin K => j.val ≤ i.val ∧ (W * (x + i.val) + b).Prime).card then
              ((W.totient : ℝ) / (W : ℝ) / Q2 R W j lam) *
                (Real.log ((W * (x + j.val) + b : ℕ) : ℝ) * wExcl K R W b lam j x)
            else 0 := by
          have hcast_f : ∑ x : ZMod M, fOf j x = ∑ x : ZMod M, fOf j (x.val : ZMod M) :=
            Finset.sum_congr rfl fun x _ => by rw [ZMod.natCast_zmod_val]
          rw [hcast_f, ← Finset.sum_image (f := fun n : ℕ => fOf j (n : ZMod M)) (g := ZMod.val) (fun a _ b _ h => ZMod.val_injective M h)]
          have hsub : Finset.Icc Ilo Ihi ⊆ (Finset.univ : Finset (ZMod M)).image ZMod.val := fun x hx =>
            Finset.mem_image.mpr ⟨(x : ZMod M), Finset.mem_univ _, ZMod.val_natCast_of_lt ((Finset.mem_Icc.mp hx).2.trans_lt hIhi_lt)⟩
          refine (Finset.sum_subset hsub (fun x hx hnx => ?_)).symm.trans ?_
          · obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hx
            have hnot : ¬ (Ilo ≤ z.val ∧ z.val ≤ Ihi) := fun h => hnx (Finset.mem_Icc.mpr h)
            rw [ZMod.natCast_zmod_val]; dsimp [fOf, isGood]; rw [if_neg fun hc => hnot ⟨hc.1, hc.2.1⟩]
          · refine Finset.sum_congr rfl fun x hx => ?_
            have hxi := Finset.mem_Icc.mp hx
            have hxv : ((x : ZMod M)).val = x := ZMod.val_natCast_of_lt (hxi.2.trans_lt hIhi_lt)
            dsimp [fOf, isGood, clusterNu]; rw [hxv]
            by_cases hc : (W * (x + j.val) + b).Prime ∧ R < W * (x + j.val) + b ∧
                m ≤ (Finset.univ.filter fun i : Fin K => j.val ≤ i.val ∧ (W * (x + i.val) + b).Prime).card
            · rw [if_pos ⟨hxi.1, hxi.2, hc⟩, if_pos ⟨hc.1, hc.2.1⟩, if_pos hc]; ring
            · rw [if_neg fun h => hc h.2.2, if_neg hc]
        rw [hsum_zmod, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_le_sum fun x hx => ?_
        have hxle : x ≤ Ihi := (Finset.mem_Icc.mp hx).2
        have hnx_le : W * (x + j.val) + b ≤ 3 * W * M := by
          have hjK := j.isLt
          have hKM : K < M := by omega
          nlinarith only [hxle, hIhi_lt, hjK, hKM, hbW, (hW2 : 2 ≤ W)]
        have hQ2_le := hQ2_ref j
        have hden_pos' : 0 < (1 - ε) * max 1 D_ref := mul_pos (by linarith only [hε960]) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
        have hcoef_le : (W.totient : ℝ) / (W : ℝ) / Q2 R W j lam ≤ (W.totient : ℝ) / (W : ℝ) / ((1 - ε) * max 1 D_ref) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos' hQ2_le
        by_cases hp : (W * (x + j.val) + b).Prime ∧ R < W * (x + j.val) + b
        · by_cases hcl : m ≤ (Finset.univ.filter fun i : Fin K => j.val ≤ i.val ∧ (W * (x + i.val) + b).Prime).card
          · simp only [hp.1, hp.2, hcl, and_self, and_false, not_true_eq_false, ↓reduceIte, zero_mul, mul_zero, sub_zero, le_rfl]
          · simp only [hp.1, hp.2, hcl, and_false, and_true, ↓reduceIte, not_false_eq_true, one_mul]
            rw [wExcl_eq_wFull_of_prime hp.1 hp.2]
            have hlog_le : Real.log ((W * (x + j.val) + b : ℕ) : ℝ) ≤ Real.log (3 * (W : ℝ) * (M : ℝ)) :=
              Real.log_le_log (by exact_mod_cast hp.1.pos) (by exact_mod_cast hnx_le)
            have hlog_nn : 0 ≤ Real.log ((W * (x + j.val) + b : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hp.1.one_le)
            have hm1' := mul_le_mul hcoef_le hlog_le hlog_nn (div_nonneg (div_nonneg hφpos.le hWpos.le) hden_pos'.le)
            have hm2' := mul_le_mul_of_nonneg_right hm1' (wFull_nonneg K R W b lam x)
            linarith only [hm2']
        · have hrhs : ¬ ((W * (x + j.val) + b).Prime ∧ R < W * (x + j.val) + b ∧
              m ≤ (Finset.univ.filter fun i : Fin K => j.val ≤ i.val ∧ (W * (x + i.val) + b).Prime).card) :=
            fun h => hp ⟨h.1, h.2.1⟩
          rw [if_neg hp, if_neg hrhs, mul_zero, zero_sub, neg_nonpos]
          have hlog3_nn : 0 ≤ Real.log (3 * (W : ℝ) * (M : ℝ)) := Real.log_nonneg (by nlinarith only [hW2r, hM1])
          have hc_nn : 0 ≤ (W.totient : ℝ) / (W : ℝ) / ((1 - ε) * max 1 D_ref) :=
            div_nonneg (div_nonneg hφpos.le hWpos.le) hden_pos'.le
          have hw_nn := wFull_nonneg K R W b lam x
          split_ifs <;> positivity
      have hsum_j := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hj_eq j
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_comm] at hsum_j
      have hpos_j : (K : ℝ) * ((c_hi - 1 / 100 - 1 / 1000) * (M : ℝ)) ≤
          ∑ j : Fin K, ((W.totient : ℝ) / (W : ℝ) / Q2 R W j lam) *
            ∑ x ∈ Finset.Icc Ilo Ihi, if (W * (x + j.val) + b).Prime ∧ R < W * (x + j.val) + b then
              Real.log ((W * (x + j.val) + b : ℕ) : ℝ) * wExcl K R W b lam j x else 0 :=
        le_trans (by simp) (Finset.sum_le_sum fun j _ => hprime_lo j)
      have hbad_x : ∑ x ∈ Finset.Icc Ilo Ihi, ∑ j : Fin K,
            (if (W * (x + j.val) + b).Prime ∧ ¬ m ≤ (Finset.univ.filter fun i : Fin K => j.val ≤ i.val ∧ (W * (x + i.val) + b).Prime).card
             then (1 : ℝ) else 0) * wFull K R W b lam x ≤
          ((m - 1 : ℕ) : ℝ) * ∑ x ∈ Finset.Icc Ilo Ihi, wFull K R W b lam x := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← Finset.sum_mul]
        refine mul_le_mul_of_nonneg_right ?_ (wFull_nonneg _ _ _ _ _ _)
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_bad_cluster_indices_le K m hm1 fun j => (W * (x + j.val) + b).Prime
      have hDref_m_pos : 0 < (1 - ε) * max 1 D_ref := mul_pos (by linarith) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
      have hQ1_bound : ((W.totient : ℝ) / (W : ℝ) / ((1 - ε) * max 1 D_ref)) * Real.log (3 * (W : ℝ) * (M : ℝ)) *
            (((m - 1 : ℕ) : ℝ) * ((c_hi - 1 / 100 + 1 / 1000) * (M : ℝ) * Q1 K R W lam)) ≤
          (1 / 100 : ℝ) * (K : ℝ) * (M : ℝ) := by
        have hstep_d : (W.totient : ℝ) / (W : ℝ) / ((1 - ε) * max 1 D_ref) ≤ (W.totient : ℝ) / (W : ℝ) / ((1 - ε) * D_ref) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos (by linarith) hD_ref_pos) (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
        have h1050 : ((m - 1 : ℕ) : ℝ) * 1050 * Real.log (R : ℝ) * Q1 K R W lam ≤
            (1 / 100 : ℝ) * (K : ℝ) * ((W : ℝ) / (W.totient : ℝ) * ((1 - ε) * D_ref)) :=
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by norm_num : (1050 : ℝ) ≤ 1100) (Nat.cast_nonneg _))
            (Real.log_nonneg (by exact_mod_cast (show 1 ≤ R by omega)))) hQ1_nn).trans hQ1_Q2
        have hchi1 : c_hi - 1 / 100 + 1 / 1000 ≤ 1 := by linarith
        have hchi0 : 0 ≤ c_hi - 1 / 100 + 1 / 1000 := by rcases hcase with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> norm_num
        have hden : 0 < (W : ℝ) / (W.totient : ℝ) * ((1 - ε) * D_ref) := mul_pos (div_pos hWpos hφpos) (mul_pos (by linarith) hD_ref_pos)
        have hdiv := (div_le_iff₀ hden).mpr h1050
        have h1eD_pos : 0 < (1 - ε) * D_ref := mul_pos (by linarith only [hε960]) hD_ref_pos
        have heq : ((W.totient : ℝ) / (W : ℝ) / ((1 - ε) * D_ref)) * (1050 * Real.log (R : ℝ)) *
              (((m - 1 : ℕ) : ℝ) * ((c_hi - 1 / 100 + 1 / 1000) * (M : ℝ) * Q1 K R W lam)) =
            (((m - 1 : ℕ) : ℝ) * 1050 * Real.log (R : ℝ) * Q1 K R W lam / ((W : ℝ) / (W.totient : ℝ) * ((1 - ε) * D_ref))) *
              ((c_hi - 1 / 100 + 1 / 1000) * (M : ℝ)) := by field_simp [hWpos.ne', hφpos.ne', h1eD_pos.ne']
        have hlog_nn3 : 0 ≤ Real.log (3 * (W : ℝ) * (M : ℝ)) := Real.log_nonneg (by nlinarith only [hW2r, hM1])
        have hm1 := mul_le_mul hstep_d hlog_ratio hlog_nn3 (div_nonneg (div_nonneg hφpos.le hWpos.le) h1eD_pos.le)
        have hm2 := mul_le_mul_of_nonneg_right hm1 (mul_nonneg (Nat.cast_nonneg (m - 1)) (mul_nonneg (mul_nonneg hchi0 hMpos.le) hQ1_nn))
        exact hm2.trans (by rw [heq]; exact mul_le_mul hdiv (mul_le_of_le_one_left hMpos.le hchi1) (by positivity) (by positivity))
      have htail_bound : ((W.totient : ℝ) / (W : ℝ) / ((1 - ε) * max 1 D_ref)) * Real.log (3 * (W : ℝ) * (M : ℝ)) *
            (((m - 1 : ℕ) : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ)) ≤ (1 / 1000 : ℝ) * (K : ℝ) * (M : ℝ) := by
        have hphi_le : (W.totient : ℝ) / (W : ℝ) ≤ 1 := (div_le_one hWpos).mpr (by exact_mod_cast Nat.totient_le W)
        have hden_ge : (1 / 2 : ℝ) ≤ (1 - ε) * max 1 D_ref := by nlinarith only [le_max_left (1 : ℝ) D_ref, hε960]
        have hc_le2 : (W.totient : ℝ) / (W : ℝ) / ((1 - ε) * max 1 D_ref) ≤ 2 := by rw [div_le_iff₀ hDref_m_pos]; linarith
        have hlog_le : Real.log (3 * (W : ℝ) * (M : ℝ)) ≤ (3 * (W : ℝ) * (M : ℝ)) ^ (1 / 4 : ℝ) * 4 := by
          have h := Real.log_le_sub_one_of_pos (show 0 < (3 * (W : ℝ) * (M : ℝ)) ^ (1 / 4 : ℝ) by positivity)
          rw [Real.log_rpow (by positivity)] at h; linarith
        have h3W4 : (3 * (W : ℝ)) ^ (1 / 4 : ℝ) ≤ (M : ℝ) ^ (1 / 8 : ℝ) := by
          have h3W : (3 * (W : ℝ)) ^ 50 ≤ (M : ℝ) := by exact_mod_cast ((le_max_left _ _).trans hM_log_ge)
          have h2 : (3 * (W : ℝ)) ^ 2 ≤ (M : ℝ) := (pow_le_pow_right₀ (by linarith only [hW2r]) (by decide : 2 ≤ 50)).trans h3W
          have h3 := Real.rpow_le_rpow (by positivity) h2 (by norm_num : (0 : ℝ) ≤ 1 / 8)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h3; norm_num at h3; exact h3
        have hlog_m : Real.log (3 * (W : ℝ) * (M : ℝ)) ≤ 4 * (M : ℝ) ^ (3 / 8 : ℝ) := by
          rw [Real.mul_rpow (by positivity) hMpos.le] at hlog_le
          have hpow : (M : ℝ) ^ (1 / 8 : ℝ) * (M : ℝ) ^ (1 / 4 : ℝ) = (M : ℝ) ^ (3 / 8 : ℝ) := by
            rw [← Real.rpow_add hMpos]; norm_num
          nlinarith only [hlog_le, hpow, mul_le_mul_of_nonneg_right h3W4 (by positivity : 0 ≤ (M : ℝ) ^ (1 / 4 : ℝ))]
        have hm1_le : 8000 * ((m - 1 : ℕ) : ℝ) ≤ (K : ℝ) * (M : ℝ) ^ (1 / 8 : ℝ) := by
          have hmK8 : 8000 * (m : ℝ) ≤ (K : ℝ) * (M : ℝ) ^ (1 / 8 : ℝ) := by
            have h8K : (8000 : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show 8000 ≤ K by omega)
            have hm_le : (m : ℝ) ≤ (M : ℝ) ^ (1 / 8 : ℝ) := by
              have hm8 : (m : ℝ) ^ 8 ≤ (M : ℝ) := by
                exact_mod_cast ((Nat.pow_le_pow_left (by omega : m ≤ K + W + m + 1) 8).trans
                  ((Nat.le_mul_of_pos_left _ (by norm_num : 0 < 10000)).trans hM_poly))
              have h := Real.rpow_le_rpow (pow_nonneg (Nat.cast_nonneg m) 8) hm8 (by norm_num : (0 : ℝ) ≤ 1 / 8)
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)] at h; norm_num at h; exact h
            exact mul_le_mul h8K hm_le (Nat.cast_nonneg _) (by positivity)
          have hm1' : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m 1
          linarith only [hmK8, hm1']
        have hmprod : (M : ℝ) ^ (3 / 8 : ℝ) * ((M : ℝ) ^ (1 / 8 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ)) = (M : ℝ) := by
          rw [← Real.rpow_add hMpos, ← Real.rpow_add hMpos]; norm_num
        have hstep1 := mul_le_mul hc_le2 hlog_m (Real.log_nonneg (by nlinarith only [hW2r, hM1])) (by norm_num)
        have hstep2 := mul_le_mul_of_nonneg_right hstep1 (by positivity : 0 ≤ ((m - 1 : ℕ) : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ))
        have hstep3 : 2 * (4 * (M : ℝ) ^ (3 / 8 : ℝ)) * (((m - 1 : ℕ) : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ)) =
            (1 / 1000 : ℝ) * (M : ℝ) ^ (3 / 8 : ℝ) * ((8000 * ((m - 1 : ℕ) : ℝ)) * (M : ℝ) ^ (1 / 2 : ℝ)) := by ring
        have hstep4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm1_le (by positivity : 0 ≤ (M : ℝ) ^ (1 / 2 : ℝ)))
          (by positivity : 0 ≤ (1 / 1000 : ℝ) * (M : ℝ) ^ (3 / 8 : ℝ))
        have hstep5 : (1 / 1000 : ℝ) * (M : ℝ) ^ (3 / 8 : ℝ) * (((K : ℝ) * (M : ℝ) ^ (1 / 8 : ℝ)) * (M : ℝ) ^ (1 / 2 : ℝ)) =
            (1 / 1000 : ℝ) * (K : ℝ) * (M : ℝ) := by
          calc _ = (1 / 1000 : ℝ) * (K : ℝ) * ((M : ℝ) ^ (3 / 8 : ℝ) * ((M : ℝ) ^ (1 / 8 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ))) := by ring
            _ = (1 / 1000 : ℝ) * (K : ℝ) * (M : ℝ) := by rw [hmprod]
        linarith only [hstep2, hstep3, hstep4, hstep5]
      have hbad_tot : ((W.totient : ℝ) / (W : ℝ) / ((1 - ε) * max 1 D_ref)) * Real.log (3 * (W : ℝ) * (M : ℝ)) *
            ∑ x ∈ Finset.Icc Ilo Ihi, ∑ j : Fin K,
              (if (W * (x + j.val) + b).Prime ∧ ¬ m ≤ (Finset.univ.filter fun i : Fin K => j.val ≤ i.val ∧ (W * (x + i.val) + b).Prime).card
               then (1 : ℝ) else 0) * wFull K R W b lam x ≤
          (1 / 100 : ℝ) * (K : ℝ) * (M : ℝ) + (1 / 1000 : ℝ) * (K : ℝ) * (M : ℝ) := by
        have hlog3_nn : 0 ≤ Real.log (3 * (W : ℝ) * (M : ℝ)) := Real.log_nonneg (by nlinarith only [hW2r, hM1])
        have h1 := mul_le_mul_of_nonneg_left (hbad_x.trans (mul_le_mul_of_nonneg_left hfull_hi (Nat.cast_nonneg _)))
          (mul_nonneg (div_nonneg (div_nonneg hφpos.le hWpos.le) hDref_m_pos.le) hlog3_nn)
        rw [mul_add, mul_add] at h1
        exact h1.trans (add_le_add hQ1_bound htail_bound)
      have hgap_c : α_tgt ≤ c_hi - 1 / 100 - 1 / 1000 - 1 / 100 - 1 / 1000 := by rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
      have hK_nn : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
      have hfin : (M : ℝ) * ((K : ℝ) * α_tgt) ≤ (M : ℝ) * ∑ j : Fin K, PolynomialTransfer.E (fOf j) := by
        have hgap_mk := mul_le_mul_of_nonneg_left hgap_c (mul_nonneg hMpos.le hK_nn)
        linarith only [hsum_j, hpos_j, hbad_tot, hgap_mk]
      exact le_of_mul_le_mul_left hfin hMpos
    have hex_j : ∃ j : Fin K, α_tgt ≤ PolynomialTransfer.E (fOf j) := by
      by_contra hall; push Not at hall
      have hlt : ∑ j : Fin K, PolynomialTransfer.E (fOf j) < (K : ℝ) * α_tgt := by
        have := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK1⟩⟩) fun j _ => hall j
        simpa using this
      linarith
    obtain ⟨j, hj⟩ := hex_j
    have hEf_le2 : PolynomialTransfer.E (fOf j) ≤ 2 := by
      have h1 := PolynomialTransfer.Emono fun x => (hf_le_nu j x).2
      have hF0 := hnu_dec j 0
      unfold PolynomialTransfer.F PolynomialTransfer.C at hF0
      have hz0 : ZMod.stdAddChar (0 : ZMod M) = 1 := AddChar.map_zero_eq_one _
      simp only [PolynomialTransfer.ch, zero_mul, neg_zero, hz0, mul_one, ← Complex.ofReal_sum, ← Complex.ofReal_natCast,
        ← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs] at hF0
      have hsub : (∑ x : ZMod M, (clusterNu K D b B τ M j x - 1)) / (M : ℝ) =
          PolynomialTransfer.E (clusterNu K D b B τ M j) - 1 := by
        unfold PolynomialTransfer.E; rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, sub_div, div_self hMpos.ne']
      rw [hsub] at hF0
      linarith only [h1, (abs_le.mp hF0).2, hε_le_half]
    obtain ⟨w, hw_bd, hw_exp⟩ := majorant_fourier_expansion hK1 hR2 hD10 hD_K10 hBpos.le hτ0.le hbc
    obtain ⟨hQ_le, hQ_crude⟩ := rpow_R_bounds ((Nat.pow_le_pow_right (by norm_num) (by decide : 10000 ≤ 100000)).trans ((le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hM_ge))))
    set D2 := D2_diag R W j y
    have hD2_pos : 0 < D2 := lt_of_lt_of_le zero_lt_one (one_le_D2_diag_yMaynard hBpos.le hτ0.le hR2 j)
    let μ : ℤ → ℝ := fun x => sieveBeta W b R (x + (j.val : ℤ)) * (wExclZ K R W b lam j x / D2)
    have hf_maj : ∀ x : ZMod M, fOf j x ≤ 4400 * μ (x.val : ℤ) := by
      intro x
      refine (hf_le_nu j x).2.trans ?_
      unfold clusterNu; dsimp only [μ]; rw [wExclZ_natCast]
      split_ifs with hp
      · have hsb : sieveBeta W b R ((x.val : ℤ) + (j.val : ℤ)) = G W R :=
          sieveBeta_eq_G_of_prime (by omega) (by exact_mod_cast hp.1) (by exact_mod_cast hp.2)
        have hG := G_lower_bound W R (by omega) hW2_le_R
        have hnx_le : W * (x.val + j.val) + b ≤ 3 * W * M := by
          have hxl := x.val_lt; have hjl := j.isLt; have hKM : K < M := by omega
          nlinarith only [hxl, hjl, hKM, hbW, (hW2 : 2 ≤ W)]
        have hlog_le : Real.log ((W * (x.val + j.val) + b : ℕ) : ℝ) ≤ 1050 * Real.log (R : ℝ) :=
          (Real.log_le_log (by exact_mod_cast hp.1.pos) (by exact_mod_cast hnx_le)).trans hlog_ratio
        have hQ2_half : D2 / 2 ≤ Q2 R W j lam := (by nlinarith only [hD2_pos, hε960] : D2 / 2 ≤ (1 - ε) * D2).trans (hD2_bds j).2
        have hcoef1 : (W.totient : ℝ) / (W : ℝ) * Real.log ((W * (x.val + j.val) + b : ℕ) : ℝ) ≤ 2100 * G W R := by
          have h1 := mul_le_mul_of_nonneg_left hlog_le (by positivity : 0 ≤ (W.totient : ℝ) / (W : ℝ))
          linarith [show (W.totient : ℝ) / (W : ℝ) * (1050 * Real.log (R : ℝ)) = 2100 * ((W.totient : ℝ) / (2 * (W : ℝ)) * Real.log (R : ℝ)) by ring]
        have hcoef2 : wExcl K R W b lam j x.val / Q2 R W j lam ≤ 2 * (wExcl K R W b lam j x.val / D2) :=
          (div_le_div_of_nonneg_left (wExcl_nonneg _ _ _ _ _ _ _) (by positivity) hQ2_half).trans_eq (by ring)
        have hG_nn : 0 ≤ G W R := by rw [← hsb]; exact sieveBeta_nonneg _ _ _ _
        rw [hsb]
        have hm := mul_le_mul hcoef1 hcoef2 (div_nonneg (wExcl_nonneg _ _ _ _ _ _ _) (by linarith only [hD2_pos, hQ2_half])) (mul_nonneg (by norm_num) hG_nn)
        have hwD_nn : 0 ≤ G W R * (wExcl K R W b lam j x.val / D2) := mul_nonneg hG_nn (div_nonneg (wExcl_nonneg _ _ _ _ _ _ _) hD2_pos.le)
        nlinarith only [hm, hwD_nn]
      · exact mul_nonneg (by norm_num) (mul_nonneg (sieveBeta_nonneg _ _ _ _) (div_nonneg (wExcl_nonneg _ _ _ _ _ _ _) hD2_pos.le))
    have hlp := hrestr W (R ^ 4) M hQ_le hQ_crude μ
      (fun x => mul_nonneg (sieveBeta_nonneg _ _ _ _) (div_nonneg (wExclZ_nonneg _ _ _ _ _ _ _) hD2_pos.le))
      w hw_bd hw_exp (fOf j) (fun x => (hf_le_nu j x).1) hf_maj
    exact ⟨j, fOf j, hf_le_nu j, fun x hx => by
      dsimp [fOf, isGood] at hx; split_ifs at hx with hg
      · exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.2⟩
      · exact absurd hx (lt_irrefl 0),
      hj, hEf_le2, hlp, hnu_dec j⟩
  obtain ⟨j₁, f₁, hf1_nu, hf1_pos, hE1_lo, hE1_hi, hlp1, hu1⟩ := pick_slot b₁ hb1_1 hb1_lt hb1_c (9 / 10) (85 / 100) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨j₂, f₂, hf2_nu, hf2_pos, hE2_lo, hE2_hi, hlp2, hu2⟩ := pick_slot b₂ hb2_1 hb2_lt hb2_c (9 / 10) (85 / 100) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨j₃, f₃, hf3_nu, hf3_pos, hE3_lo, hE3_hi, hlp3, hu3⟩ := pick_slot b₃ hb3_1 hb3_lt hb3_c (9 / 50) (15 / 100) (Or.inr ⟨rfl, rfl⟩)
  let c₁ : ZMod M := (j₁.val : ZMod M)
  let c₂ : ZMod M := (j₂.val : ZMod M)
  let c₃ : ZMod M := (j₃.val : ZMod M)
  obtain ⟨z₁, z₂, z₃, hsum0, hz1, hz2, hz3⟩ := htrans M
    (fun z => f₁ (z - c₁)) (fun z => f₂ (z - c₂)) (fun z => f₃ (z - c₃))
    (fun z => clusterNu K D b₁ B τ M j₁ (z - c₁))
    (fun z => clusterNu K D b₂ B τ M j₂ (z - c₂))
    (fun z => clusterNu K D b₃ B τ M j₃ (z - c₃))
    (fun z => hf1_nu (z - c₁)) (fun z => hf2_nu (z - c₂)) (fun z => hf3_nu (z - c₃))
    ((E_translate f₁ c₁).trans_le hE1_hi) ((E_translate f₂ c₂).trans_le hE2_hi) ((E_translate f₃ c₃).trans_le hE3_hi)
    (by rw [E_translate, E_translate]; linarith only [hE1_lo, hE2_lo]) (by rw [E_translate]; linarith only [hE3_lo])
    ((lp_F_translate f₁ c₁).trans_le hlp1) ((lp_F_translate f₂ c₂).trans_le hlp2) ((lp_F_translate f₃ c₃).trans_le hlp3)
    (fun r => ((norm_F_sub_one_translate _ c₁ r).trans_le (hu1 r)).trans hε_le_raw)
    (fun r => ((norm_F_sub_one_translate _ c₂ r).trans_le (hu2 r)).trans hε_le_raw)
    (fun r => ((norm_F_sub_one_translate _ c₃ r).trans_le (hu3 r)).trans hε_le_raw)
  set x₁ := (z₁ - c₁).val
  set x₂ := (z₂ - c₂).val
  set x₃ := (z₃ - c₃).val
  obtain ⟨hx1_lo, hx1_hi, hp1, hcl1⟩ := hf1_pos (z₁ - c₁) hz1
  obtain ⟨hx2_lo, hx2_hi, hp2, hcl2⟩ := hf2_pos (z₂ - c₂) hz2
  obtain ⟨hx3_lo, hx3_hi, hp3, hcl3⟩ := hf3_pos (z₃ - c₃) hz3
  have hx1_lt : x₁ + j₁.val < M := by
    have h1 : (x₁ : ℝ) ≤ (9 / 10 : ℝ) * (M : ℝ) := (by exact_mod_cast hx1_hi : (x₁ : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    have h2 : (j₁.val : ℝ) < (M : ℝ) / 100 := by
      have h2r : (100 : ℝ) * (j₁.val : ℝ) < (M : ℝ) := by exact_mod_cast (show 100 * j₁.val < M by have := j₁.isLt; omega)
      linarith only [h2r]
    exact_mod_cast (show (x₁ : ℝ) + (j₁.val : ℝ) < (M : ℝ) by linarith only [h1, h2])
  have hx2_lt : x₂ + j₂.val < M := by
    have h1 : (x₂ : ℝ) ≤ (9 / 10 : ℝ) * (M : ℝ) := (by exact_mod_cast hx2_hi : (x₂ : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    have h2 : (j₂.val : ℝ) < (M : ℝ) / 100 := by
      have h2r : (100 : ℝ) * (j₂.val : ℝ) < (M : ℝ) := by exact_mod_cast (show 100 * j₂.val < M by have := j₂.isLt; omega)
      linarith only [h2r]
    exact_mod_cast (show (x₂ : ℝ) + (j₂.val : ℝ) < (M : ℝ) by linarith only [h1, h2])
  have hx3_lt : x₃ + j₃.val < M := by
    have h1 : (x₃ : ℝ) ≤ (9 / 50 : ℝ) * (M : ℝ) := (by exact_mod_cast hx3_hi : (x₃ : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    have h2 : (j₃.val : ℝ) < (M : ℝ) / 100 := by
      have h2r : (100 : ℝ) * (j₃.val : ℝ) < (M : ℝ) := by exact_mod_cast (show 100 * j₃.val < M by have := j₃.isLt; omega)
      linarith only [h2r]
    exact_mod_cast (show (x₃ : ℝ) + (j₃.val : ℝ) < (M : ℝ) by linarith only [h1, h2])
  have hz_eq : z₁.val = x₁ + j₁.val ∧ z₂.val = x₂ + j₂.val ∧ z₃.val = x₃ + j₃.val := by
    refine ⟨?_, ?_, ?_⟩
    · have : z₁ = ((x₁ + j₁.val : ℕ) : ZMod M) := by push_cast; simp [x₁, c₁]
      rw [this, ZMod.val_natCast_of_lt hx1_lt]
    · have : z₂ = ((x₂ + j₂.val : ℕ) : ZMod M) := by push_cast; simp [x₂, c₂]
      rw [this, ZMod.val_natCast_of_lt hx2_lt]
    · have : z₃ = ((x₃ + j₃.val : ℕ) : ZMod M) := by push_cast; simp [x₃, c₃]
      rw [this, ZMod.val_natCast_of_lt hx3_lt]
  have hsum_pos : 0 < (x₁ + j₁.val) + (x₂ + j₂.val) + (x₃ + j₃.val) := by
    have : 1 ≤ x₁ := le_trans (Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne') hx1_lo
    omega
  have hsum_lt2 : (x₁ + j₁.val) + (x₂ + j₂.val) + (x₃ + j₃.val) < 2 * M := by
    have h1 : (x₁ : ℝ) ≤ (9 / 10 : ℝ) * (M : ℝ) := (by exact_mod_cast hx1_hi : (x₁ : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    have h2 : (x₂ : ℝ) ≤ (9 / 10 : ℝ) * (M : ℝ) := (by exact_mod_cast hx2_hi : (x₂ : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    have h3 : (x₃ : ℝ) ≤ (9 / 50 : ℝ) * (M : ℝ) := (by exact_mod_cast hx3_hi : (x₃ : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    have hj : (j₁.val : ℝ) + (j₂.val : ℝ) + (j₃.val : ℝ) < (M : ℝ) / 100 := by
      have hjr : (100 : ℝ) * ((j₁.val : ℝ) + (j₂.val : ℝ) + (j₃.val : ℝ)) < (M : ℝ) := by
        exact_mod_cast (show 100 * (j₁.val + j₂.val + j₃.val) < M by have := j₁.isLt; have := j₂.isLt; have := j₃.isLt; omega)
      linarith only [hjr]
    exact_mod_cast (show ((x₁ + j₁.val + (x₂ + j₂.val) + (x₃ + j₃.val) : ℕ) : ℝ) < 2 * (M : ℝ) by push_cast; linarith)
  have hMdvd : M ∣ (x₁ + j₁.val) + (x₂ + j₂.val) + (x₃ + j₃.val) := by
    rw [← ZMod.natCast_eq_zero_iff]
    rw [← hz_eq.1, ← hz_eq.2.1, ← hz_eq.2.2]
    push_cast; simpa using hsum0
  obtain ⟨k, hk⟩ := hMdvd
  have hk1 : k = 1 := by nlinarith only [hk, hsum_pos, hsum_lt2, show 0 < M by omega]
  have hsum_M : (x₁ + j₁.val) + (x₂ + j₂.val) + (x₃ + j₃.val) = M := by nlinarith only [hk, hk1]
  set p₁ := W * (x₁ + j₁.val) + b₁
  set p₂ := W * (x₂ + j₂.val) + b₂
  set p₃ := W * (x₃ + j₃.val) + b₃
  have hp_sum : p₁ + p₂ + p₃ = N := by
    have hsub : Nrem + (b₁ + b₂ + b₃) = N := Nat.sub_add_cancel (by omega)
    dsimp [p₁, p₂, p₃]
    have hmul : W * (x₁ + j₁.val) + W * (x₂ + j₂.val) + W * (x₃ + j₃.val) = W * M := by rw [← mul_add, ← mul_add, hsum_M]
    omega
  have hcl_lift : ∀ (x b : ℕ) (j : Fin K),
      m ≤ (Finset.univ.filter fun i : Fin K => j.val ≤ i.val ∧ (W * (x + i.val) + b).Prime).card →
      m ≤ ((Finset.Icc (W * (x + j.val) + b) (W * (x + j.val) + b + max 2 (W * K))).filter (fun q : ℕ => q.Prime)).card := by
    intro x b j hcl
    let f : Fin K → ℕ := fun i => W * (x + i.val) + b
    have hinj : Function.Injective f := fun i₁ i₂ h => Fin.ext (Nat.add_left_cancel (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_right_cancel h)))
    have hsub : (Finset.univ.filter fun i : Fin K => j.val ≤ i.val ∧ (f i).Prime).image f ⊆
        (Finset.Icc (f j) (f j + max 2 (W * K))).filter (fun q : ℕ => q.Prime) := by
      intro q hq; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hq
      have hif := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [f]; nlinarith only [hif.2.1, (hW2 : 2 ≤ W)], ?_⟩, hif.2.2⟩
      have hiK : i.val ≤ K := i.isLt.le
      have hWK : W * K ≤ max 2 (W * K) := le_max_right _ _
      dsimp [f]; nlinarith only [hif.2.1, hiK, hWK, (hW2 : 2 ≤ W)]
    exact hcl.trans ((Finset.card_image_of_injective _ hinj).symm.trans_le (Finset.card_le_card hsub))
  have hfeq : ∀ (s : Finset ℕ) (p : ℕ → Prop) (d₁ d₂ : DecidablePred p),
      @Finset.filter ℕ p d₁ s = @Finset.filter ℕ p d₂ s := fun s p d₁ d₂ => by ext q; simp
  refine ⟨p₁, Finset.mem_Icc.mpr ⟨hp1.two_le, by omega⟩,
    p₂, Finset.mem_Icc.mpr ⟨hp2.two_le, by omega⟩,
    p₃, Finset.mem_Icc.mpr ⟨hp3.two_le, by omega⟩,
    hp1, hp2, hp3, hp_sum, ?_, ?_, ?_⟩
  · rw [hfeq]; exact hcl_lift x₁ b₁ j₁ hcl1
  · rw [hfeq]; exact hcl_lift x₂ b₂ j₂ hcl2
  · rw [hfeq]; exact hcl_lift x₃ b₃ j₃ hcl3
