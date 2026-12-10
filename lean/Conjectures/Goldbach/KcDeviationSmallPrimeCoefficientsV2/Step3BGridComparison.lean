import Mathlib
import Conjectures.Goldbach.KcDeviationSmallPrimeCoefficientsV2.Step3BGridSubset

/-!
# Step 3B-2: Main Trapezoid Comparison Assembly (`step3_trapezoid_comparison_l2`)

Combines `Step3BGridSubset` (`fourier_diff_subset_le`), `Step3BElementary`, `Step3MajorGlobal`,
`Step3HighGrid`, `TranslatedGrid`, `EnergySharp`, and `ShiftCorrStrips` to prove
`step3_trapezoid_comparison_l2`.
-/

namespace KcDeviationSpcV2

open scoped BigOperators
open Finset Complex Real MeasureTheory ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle AddCircle KcDeviation KcDev.SingularWheel

noncomputable section

/-! ### 3. Main Theorem: `step3_trapezoid_comparison_l2` -/

private lemma Jglobal_sq_fourier_coeff_err_ex :
    ∃ C_rk : ℝ, 0 < C_rk ∧
      ∀ {H : ℝ} (hH : 1 ≤ H) {Q0 a1 b1 L d : ℕ},
        1 ≤ Q0 → 1 ≤ L → 0 < d → Even d →
        let JgPhi : AddCircle (1 : ℝ) → ℂ := fun x =>
          ∫ θ : AddCircle (1 : ℝ), Jglobal H Q0 (x - θ) * trapKernel H a1 b1 L θ ∂haarAddCircle
        let Lphi : ℝ := ∑ p ∈ Finset.Ioc a1 b1, if p + d ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + d) else 0
        ‖(∫ x : AddCircle (1 : ℝ), ((‖JgPhi x‖ ^ 2 : ℝ) : ℂ) * fourier (-(d : ℤ)) x ∂haarAddCircle) -
          ((Lphi * S d : ℝ) : ℂ)‖ ≤
          10 * (Q0 : ℝ) ^ 4 + Lphi * C_rk * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * (d : ℝ) ^ (1 / 64 : ℝ) :=
  ⟨256 * (2 : ℝ) ^ 65536 + 8, by generalize (65536 : ℕ) = k; positivity,
    fun {_} hH {_ _ _ _ _} hQ0 hL hd hde => Jglobal_sq_fourier_coeff_err hH hQ0 hL hd hde⟩

set_option maxHeartbeats 1600000 in
/-- Main Step 3B theorem: trapezoid-weighted `L^2` comparison between odd primes `wOdd` and the
wheel approximation `wheelWeight z B` over `NSset A B N` in the main regime `exp 4000 ≤ psi0`. -/
theorem step3_trapezoid_comparison_l2
    (hGRH : ∀ (d : ℕ) [NeZero d] (ψ : DirichletCharacter ℂ d), ψ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1 / 2) :
    ∃ (C_cmp : ℝ), 0 < C_cmp ∧
      ∀ (sgn : Bool) (A B P a1 b1 L z : ℕ) (N h : ℝ),
        0 < A → 0 < B → Odd A → Odd B → Nat.Coprime A B →
        3 ≤ N →
        (Real.log (3 * N)) ^ 2 ≤ h / (B : ℝ) →
        (A : ℝ) * h ≤ Real.sqrt N →
        let T := h / (B : ℝ)
        let psi0 := min (T / (Real.log (3 * N)) ^ 2)
          (min (Real.sqrt T / ((Real.log (3 * h)) ^ 3 * (1 + Real.log (Real.log (3 * h))) ^ 3))
               (Real.log h))
        let E := 1 / Real.log (2 + psi0)
        Real.exp 4000 ≤ psi0 →
        z = Nat.floor ((1 / 100 : ℝ) * Real.log (2 + psi0)) →
        P = Nat.floor h →
        a1 + 2 * L ≤ b1 → b1 ≤ P →
        2 ≤ L →
        h * E / (2 * (z : ℝ) ^ 2) ≤ (L : ℝ) →
        (L : ℝ) ≤ h →
        (∑ n ∈ NSset A B N,
          (Rw sgn A B P (fun p => trapWeight a1 b1 L p * (wOdd p - wheelWeight z B p)) n) ^ 2) ≤
          C_cmp * N * T ^ 2 * uAB A B * E := by
  obtain ⟨C_pair, hCpair0, hCpair⟩ := card_prime_pair_Ioc_le
  obtain ⟨C_tr, hCtr0, htr⟩ := translated_grid_l2 hGRH
  obtain ⟨C_hi, hChi0, hhi_grid⟩ := Jhigh_translated_grid_l2
  obtain ⟨C_J, hCJ0, harcE⟩ := arcModel_energy_sharp
  obtain ⟨C_rk, hCrk_pos, hJgl_sq⟩ := Jglobal_sq_fourier_coeff_err_ex
  obtain ⟨C_sub, hCsub_pos, hsub_main⟩ :
      ∃ C_sub : ℝ, 0 < C_sub ∧
        ∀ {z B P Q0 a1 b1 L : ℕ} {h psi0 Lam : ℝ},
          2 ≤ z → 0 < B → 9 ≤ h → P = Nat.floor h → b1 ≤ P →
          Real.exp 4000 ≤ psi0 → Lam = Real.log (2 + psi0) → Lam ≤ Real.log (3 * h) →
          (z : ℝ) ≤ Lam → 4 ≤ h / (B : ℝ) →
          psi0 * (Real.log (3 * h)) ^ 3 ≤ Real.sqrt (h / (B : ℝ)) →
          1 ≤ Q0 → Q0 ≤ arcQ (2 * h) →
          (2 * h) ^ (1 / 16 : ℝ) / 2 ≤ (Q0 : ℝ) → (Q0 : ℝ) ≤ (2 * h) ^ (1 / 16 : ℝ) →
          (VMod z B : ℝ) ≤ h →
          (∫ θ : AddCircle (1 : ℝ), ‖trapKernel (2 * h) a1 b1 L θ‖ ∂haarAddCircle ≤ 25 * Lam) →
          ∀ (S : Finset ℕ), S ⊆ (Finset.Icc 1 (P / B)).filter Even →
          let H := 2 * h
          let T := h / (B : ℝ)
          let FPhi : AddCircle (1 : ℝ) → ℂ := fun x =>
            ∫ θ : AddCircle (1 : ℝ), positiveFrequencySeries (mangoldtWeight H) (x - θ) * trapKernel H a1 b1 L θ ∂haarAddCircle
          let JgPhi : AddCircle (1 : ℝ) → ℂ := fun x =>
            ∫ θ : AddCircle (1 : ℝ), Jglobal H Q0 (x - θ) * trapKernel H a1 b1 L θ ∂haarAddCircle
          let WPhi : AddCircle (1 : ℝ) → ℂ := fun x =>
            ∑ p ∈ Finset.Ioc a1 b1, ((trapWeight a1 b1 L p * wheelWeight z B p : ℝ) : ℂ) * fourier (p : ℤ) x
          let g_diff : AddCircle (1 : ℝ) → ℂ := fun x =>
            (((‖FPhi x‖ ^ 2 : ℝ) : ℂ) - ((‖JgPhi x‖ ^ 2 : ℝ) : ℂ)) -
            WPhi x * starRingEnd ℂ (FPhi x - JgPhi x) -
            (FPhi x - JgPhi x) * starRingEnd ℂ (WPhi x)
          ‖∑ k ∈ S, ∫ x : AddCircle (1 : ℝ), g_diff x * fourier (-((B * k : ℕ) : ℤ)) x ∂haarAddCircle‖ ≤
            C_sub * ((B : ℝ) / (B.totient : ℝ)) * h * T / Lam ^ 2 :=
    ⟨2 * Real.sqrt (
      (52500 * C_tr * (16 * (8 : ℝ) ^ 8) +
        26250 * C_hi * (Real.sqrt 2 * 3 * (832 : ℝ) ^ 13 + 32 * (8 : ℝ) ^ 8) +
        937507500 * (3 * (32 : ℝ) ^ 9)) *
      (1875 * (400 + 2 * C_J + 1000008) + 12)),
      by positivity,
      fun hz hB hh hP hb1 hpsi hLam hLam3 hzL hT4 hpT hQ0 hQ0a hQ0l hQ0h hVb hK1 S hS =>
        fourier_diff_subset_le hCtr0 hChi0 hCJ0 htr hhi_grid harcE hz hB hh hP hb1 hpsi hLam
          hLam3 hzL hT4 hpT hQ0 hQ0a hQ0l hQ0h hVb hK1 S hS⟩
  let C_pt : ℝ := 4 * C_pair * Real.exp 2 + 128
  let C_err : ℝ :=
    (128 * 3 * (16 : ℝ) ^ 4 + 280 * 3 * (16 : ℝ) ^ 4 + 12) +
    (30 * 32 * 2 + C_rk * Real.sqrt 2 * 3 * (128 : ℝ) ^ 2)
  let C_off : ℝ :=
    2 * C_pt * Real.exp 90 + 12 * Real.exp 90 + 16000 * Real.exp 90 +
    4 * C_sub + C_err
  let C_cmp : ℝ := 128000 + 8 * C_pair * Real.exp 2 * C_off
  refine ⟨C_cmp, by positivity, ?_⟩
  intro sgn A B P a1 b1 L z N h hA hB hAodd hBodd hcopAB hN hT_log hAh
  intro T psi0 E hpsi0_ge hz_eq hP h2L hb1_le hL2 hL_lo hL_hi
  -- Basic parameter estimates
  have hBR : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hAR : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hBtot : (0 : ℝ) < (B.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hB
  have hAtot : (0 : ℝ) < (A.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hA
  have hN0 : 0 < N := by linarith
  have hA_rat_ge1 : (1 : ℝ) ≤ (A : ℝ) / (A.totient : ℝ) :=
    (one_le_div hAtot).mpr (by exact_mod_cast Nat.totient_le A)
  have hB_rat_ge1 : (1 : ℝ) ≤ (B : ℝ) / (B.totient : ℝ) :=
    (one_le_div hBtot).mpr (by exact_mod_cast Nat.totient_le B)
  have hu_eq : uAB A B = ((A : ℝ) / (A.totient : ℝ)) * ((B : ℝ) / (B.totient : ℝ)) := by
    unfold uAB; rw [Nat.cast_mul, Nat.totient_mul hcopAB, Nat.cast_mul]; ring
  have hlog3N_ge2 : 2 ≤ Real.log (3 * N) := by
    have h9 : Real.exp 2 ≤ 3 * N := by
      have h1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    have := Real.log_le_log (Real.exp_pos 2) h9; rwa [Real.log_exp] at this
  have hpsi0_le_T : psi0 ≤ T / (Real.log (3 * N)) ^ 2 := min_le_left _ _
  have hpsi0_le_sqrtT : psi0 ≤ Real.sqrt T / ((Real.log (3 * h)) ^ 3 * (1 + Real.log (Real.log (3 * h))) ^ 3) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hpsi0_le_logh : psi0 ≤ Real.log h := (min_le_right _ _).trans (min_le_right _ _)
  have hpsi0_pos : 0 < psi0 := lt_of_lt_of_le (Real.exp_pos 4000) hpsi0_ge
  have hpsi0_ge1000 : 1000 ≤ psi0 := by
    have := Real.add_one_le_exp (4000 : ℝ); linarith
  have hT_ge_4psi0 : 4 * psi0 ≤ T := by
    have h1 : psi0 * (Real.log (3 * N)) ^ 2 ≤ T := (le_div_iff₀ (by positivity)).mp hpsi0_le_T
    have h2 : (4 : ℝ) ≤ (Real.log (3 * N)) ^ 2 := by nlinarith [sq_nonneg (Real.log (3 * N) - 2)]
    nlinarith
  have hT_ge4 : 4 ≤ T := by linarith
  have hT_pos : 0 < T := by linarith
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hh_ge_T : T ≤ h := by
    have h1 : T * (B : ℝ) = h := div_mul_cancel₀ h hBR.ne'
    nlinarith
  have hh_ge9 : 9 ≤ h := by linarith
  have hB_le_h : (B : ℝ) ≤ h := (one_le_div hBR).mp (by linarith : 1 ≤ T)
  have hB_le_sqrtN : (B : ℝ) ≤ Real.sqrt N := by
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    nlinarith [mul_le_mul_of_nonneg_left hB_le_h hAR.le]
  have hP_le_h : (P : ℝ) ≤ h := hP ▸ Nat.floor_le (by linarith)
  have hAP : (A : ℝ) * (P : ℝ) ≤ Real.sqrt N :=
    (mul_le_mul_of_nonneg_left hP_le_h hAR.le).trans hAh
  -- Lam, z, E bounds
  set Lam := Real.log (2 + psi0)
  have hLam_ge4000 : 4000 ≤ Lam := by
    have h1 : Real.exp 4000 ≤ 2 + psi0 := by linarith
    have h2 := Real.log_le_log (Real.exp_pos 4000) h1; rwa [Real.log_exp] at h2
  have hLam_pos : 0 < Lam := by linarith
  have hE_eq : E = 1 / Lam := rfl
  have hE_pos : 0 < E := by dsimp only [E]; positivity
  have hz_ge40 : 40 ≤ z := by
    rw [hz_eq]; exact Nat.le_floor (by linarith)
  have hz8 : 8 ≤ z := by omega
  have hz2 : 2 ≤ z := by omega
  have hz_le_Lam100 : (z : ℝ) ≤ Lam / 100 := by
    rw [hz_eq]; exact (Nat.floor_le (by linarith)).trans (by linarith)
  have hz_le_Lam : (z : ℝ) ≤ Lam := by linarith
  have hz_ge_Lam200 : Lam / 200 ≤ (z : ℝ) := by
    have hgt : (1 / 100 : ℝ) * Lam - 1 < (z : ℝ) := by rw [hz_eq]; exact Nat.sub_one_lt_floor _
    linarith
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
  have hinv_z : 1 / (z : ℝ) ≤ 200 * E := by
    rw [hE_eq, div_le_iff₀ hz_pos]
    have : 200 * (1 / Lam) * (z : ℝ) = (z : ℝ) / (Lam / 200) := by ring
    rw [this]; exact (one_le_div (by positivity)).mpr hz_ge_Lam200
  have hlog3h_ge3 : 3 ≤ Real.log (3 * h) := by
    have h1 : Real.exp 3 ≤ 3 * h := by
      have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      have he3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
      have : Real.exp 3 ≤ 27 := by nlinarith [Real.exp_pos 1]
      linarith
    have := Real.log_le_log (Real.exp_pos 3) h1; rwa [Real.log_exp] at this
  have hloglog_nn : 0 ≤ Real.log (Real.log (3 * h)) := Real.log_nonneg (by linarith)
  have hpsi0_T : psi0 * (Real.log (3 * h)) ^ 3 ≤ Real.sqrt T := by
    have h1 : (1 : ℝ) ≤ (1 + Real.log (Real.log (3 * h))) ^ 3 := one_le_pow₀ (by linarith only [hloglog_nn])
    have hden : 0 < (Real.log (3 * h)) ^ 3 * (1 + Real.log (Real.log (3 * h))) ^ 3 := by positivity
    have h2 := (le_div_iff₀ hden).mp hpsi0_le_sqrtT
    nlinarith only [h2, mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ psi0 * (Real.log (3 * h)) ^ 3)]
  have hLam_le_log3h : Lam ≤ Real.log (3 * h) := by
    have hlogh_le_h : Real.log h ≤ h := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    exact Real.log_le_log (by linarith) (by linarith)
  -- H, Q0, VMod bounds
  set H := 2 * h
  have hH3 : 3 ≤ H := by dsimp only [H]; linarith
  have hH1 : 1 ≤ H := by linarith
  have hH0 : 0 < H := by linarith
  have hH_ge_exp : Real.exp 4000 ≤ H := by dsimp only [H]; linarith
  have hVb_rpow : (VMod z B : ℝ) ≤ (2 + psi0) ^ (1 / 50 : ℝ) := by
    have h1 : (VMod z B : ℝ) ≤ (4 : ℝ) ^ z := by exact_mod_cast VMod_le_four_pow z B
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1 : ℝ)
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    calc (VMod z B : ℝ) ≤ (4 : ℝ) ^ z := h1
      _ ≤ (Real.exp 2) ^ z := pow_le_pow_left₀ (by norm_num) h4 z
      _ = Real.exp (2 * (z : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ Real.exp ((1 / 50 : ℝ) * Lam) := Real.exp_le_exp.mpr (by linarith)
      _ = (2 + psi0) ^ (1 / 50 : ℝ) := by
          rw [Real.rpow_def_of_pos (by linarith : 0 < 2 + psi0)]; dsimp only [Lam]; ring_nf
  have hVb3_le_psi0 : (VMod z B : ℝ) ^ 3 ≤ psi0 := by
    have h1 : (VMod z B : ℝ) ^ 3 ≤ (2 + psi0) ^ (3 / 50 : ℝ) := by
      calc (VMod z B : ℝ) ^ 3 ≤ ((2 + psi0) ^ (1 / 50 : ℝ)) ^ (3 : ℕ) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hVb_rpow 3
        _ = (2 + psi0) ^ (3 / 50 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
    have h2 : (2 + psi0) ^ (3 / 50 : ℝ) ≤ (2 * psi0) ^ (1 / 2 : ℝ) := by
      calc (2 + psi0) ^ (3 / 50 : ℝ) ≤ (2 * psi0) ^ (3 / 50 : ℝ) :=
            Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        _ ≤ (2 * psi0) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h3 : (2 * psi0) ^ (1 / 2 : ℝ) ≤ psi0 := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left hpsi0_pos.le]; nlinarith
    exact h1.trans (h2.trans h3)
  have hVb_le_h : (VMod z B : ℝ) ≤ h := by
    have h1 : (VMod z B : ℝ) ≤ (VMod z B : ℝ) ^ 3 := by
      have hge1 : (1 : ℝ) ≤ (VMod z B : ℝ) := by exact_mod_cast VMod_pos z B
      nlinarith [sq_nonneg ((VMod z B : ℝ) - 1)]
    exact h1.trans (hVb3_le_psi0.trans (by linarith))
  let Q0 : ℕ := Nat.floor (H ^ (1 / 16 : ℝ))
  have hH16_ge4 : 4 ≤ H ^ (1 / 16 : ℝ) := by
    have h1 : Real.exp 250 ≤ H ^ (1 / 16 : ℝ) := by
      calc Real.exp 250 = (Real.exp 4000) ^ (1 / 16 : ℝ) := by rw [← Real.exp_mul]; norm_num
        _ ≤ H ^ (1 / 16 : ℝ) := Real.rpow_le_rpow (Real.exp_pos _).le hH_ge_exp (by norm_num)
    have h2 := Real.add_one_le_exp (250 : ℝ)
    linarith
  have hQ0_pos : 1 ≤ Q0 := Nat.le_floor (by linarith)
  have hQ0_hi : (Q0 : ℝ) ≤ H ^ (1 / 16 : ℝ) := Nat.floor_le (Real.rpow_nonneg hH0.le _)
  have hQ0_lo : H ^ (1 / 16 : ℝ) / 2 ≤ (Q0 : ℝ) := by
    have hgt : H ^ (1 / 16 : ℝ) - 1 < (Q0 : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hQ0_le_arcQ : Q0 ≤ arcQ H := by
    have h1 : (Q0 : ℝ) ≤ (arcQ H : ℝ) := by
      have h2 := sqrt_div_two_le_arcQ hH3
      have h3 : H ^ (1 / 16 : ℝ) ≤ Real.sqrt (H / 3) / 2 := by
        rw [Real.sqrt_eq_rpow]
        have h4 : (4 : ℝ) * H ^ (1 / 16 : ℝ) ≤ H ^ (1 / 2 : ℝ) := by
          have h5 : (4 : ℝ) ≤ H ^ (7 / 16 : ℝ) := by
            have ha : H ^ (1 / 16 : ℝ) ≤ H ^ (7 / 16 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
            linarith
          calc (4 : ℝ) * H ^ (1 / 16 : ℝ) ≤ H ^ (7 / 16 : ℝ) * H ^ (1 / 16 : ℝ) :=
                mul_le_mul_of_nonneg_right h5 (Real.rpow_nonneg hH0.le _)
            _ = H ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hH0]; norm_num
        have h3sqrt : (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
        have hdiv : (H / 3) ^ (1 / 2 : ℝ) = H ^ (1 / 2 : ℝ) / (3 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.div_rpow hH0.le (by norm_num) _
        rw [hdiv]
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
        have hge : H ^ (1 / 2 : ℝ) / 2 ≤ H ^ (1 / 2 : ℝ) / (3 : ℝ) ^ (1 / 2 : ℝ) :=
          div_le_div_of_nonneg_left (Real.rpow_nonneg hH0.le _) h3pos h3sqrt
        linarith
      exact hQ0_hi.trans (h3.trans h2)
    exact_mod_cast h1
  have hVb_le_Q0 : VMod z B ≤ Q0 := by
    have h1 : (VMod z B : ℝ) ≤ (Q0 : ℝ) := by
      have h2p_le_H : 2 + psi0 ≤ H := by dsimp only [H]; linarith
      have hpow_le : (2 + psi0) ^ (1 / 50 : ℝ) ≤ H ^ (1 / 16 : ℝ) / 2 := by
        have hgap : (2 : ℝ) ≤ (2 + psi0) ^ (17 / 400 : ℝ) := by
          have ha : Real.exp 170 ≤ (2 + psi0) ^ (17 / 400 : ℝ) := by
            calc Real.exp 170 = (Real.exp 4000) ^ (17 / 400 : ℝ) := by rw [← Real.exp_mul]; norm_num
              _ ≤ (2 + psi0) ^ (17 / 400 : ℝ) :=
                Real.rpow_le_rpow (Real.exp_pos _).le (by linarith) (by norm_num)
          linarith [Real.add_one_le_exp (170 : ℝ)]
        have hmul : 2 * (2 + psi0) ^ (1 / 50 : ℝ) ≤ (2 + psi0) ^ (1 / 16 : ℝ) := by
          calc 2 * (2 + psi0) ^ (1 / 50 : ℝ)
              ≤ (2 + psi0) ^ (17 / 400 : ℝ) * (2 + psi0) ^ (1 / 50 : ℝ) :=
                mul_le_mul_of_nonneg_right hgap (Real.rpow_nonneg (by linarith) _)
            _ = (2 + psi0) ^ (1 / 16 : ℝ) := by rw [← Real.rpow_add (by linarith)]; norm_num
        have hH16 : (2 + psi0) ^ (1 / 16 : ℝ) ≤ H ^ (1 / 16 : ℝ) :=
          Real.rpow_le_rpow (by linarith) h2p_le_H (by norm_num)
        linarith
      exact hVb_rpow.trans (hpow_le.trans hQ0_lo)
    exact_mod_cast h1
  -- Kernel L1 norm bound ≤ 25 * Lam
  have hK1 : ∫ θ : AddCircle (1 : ℝ), ‖trapKernel H a1 b1 L θ‖ ∂haarAddCircle ≤ 25 * Lam := by
    have hbH : (b1 : ℝ) ≤ H := (by exact_mod_cast hb1_le : (b1 : ℝ) ≤ (P : ℝ)).trans (by dsimp only [H]; linarith)
    have h1 := trapKernel_L1_le hH1 hL2 h2L hbH
    have hHL : H / (L : ℝ) ≤ Lam ^ 3 := by
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      rw [div_le_iff₀ hL_pos]
      have h2 : H ≤ Lam ^ 3 * (h * E / (2 * (z : ℝ) ^ 2)) := by
        rw [hE_eq]
        have h3 : Lam ^ 3 * (h * (1 / Lam) / (2 * (z : ℝ) ^ 2)) = h * (Lam ^ 2 / (2 * (z : ℝ) ^ 2)) := by
          field_simp [hLam_pos.ne', hz_pos.ne']
        rw [h3]
        have h4 : (2 : ℝ) ≤ Lam ^ 2 / (2 * (z : ℝ) ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have hzsq := pow_le_pow_left₀ hz_pos.le hz_le_Lam100 2
          nlinarith only [hzsq]
        have hmul := mul_le_mul_of_nonneg_left h4 (by linarith only [hh_ge9] : 0 ≤ h)
        dsimp only [H]; linarith only [hmul]
      exact h2.trans (mul_le_mul_of_nonneg_left hL_lo (by positivity))
    have hlog_HL : Real.log (H / (L : ℝ)) ≤ 3 * Real.log Lam := by
      have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
      have := Real.log_le_log (div_pos hH0 hL_pos) hHL
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hlogLam_le : Real.log Lam ≤ Lam := (Real.log_le_sub_one_of_pos hLam_pos).trans (by linarith)
    linarith
  -- Step A: Apply sum_NS_Rw_sq_le_even_shifts
  let f : ℕ → ℝ := fun p => trapWeight a1 b1 L p * (wOdd p - wheelWeight z B p)
  have hf_odd : ∀ p, Even p → f p = 0 := fun p hp => by
    dsimp only [f]
    rw [wOdd_even_eq_zero hp, wheelWeight_even_eq_zero hz2 hBodd hp, sub_zero, mul_zero]
  have hmain := sum_NS_Rw_sq_le_even_shifts (sgn := sgn) hA hB hBodd hcopAB hN hAP hf_odd
  set Qmax : ℕ := Nat.floor (3 * N / (B : ℝ)) + 1
  -- Term 1: Diagonal bound
  have hdiag_le :
      (∑ p ∈ (Finset.Icc 0 P).filter (fun p => Nat.Coprime p B), (f p) ^ 2) *
        (∑ q ∈ Finset.Icc 1 Qmax, (wPrime q) ^ 2) ≤
      128000 * N * T ^ 2 * uAB A B * E := by
    have hd1 := diag_f_sum_le (a1 := a1) (b1 := b1) (L := L) hz2 hB hh_ge9 hP hB_le_h
    have hd2 := sum_q_wPrime_sq_le hB hN hB_le_sqrtN
    have hd1_nn : 0 ≤ ∑ p ∈ (Finset.Icc 0 P).filter (fun p => Nat.Coprime p B), (f p) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hd2_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 Qmax, (wPrime q) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hlog3N_le_sqrtT : Real.log (3 * N) ≤ Real.sqrt T := by
      rw [Real.le_sqrt (by linarith) hT_pos.le]; exact hT_log
    have hprod_log : (Real.log (3 * h) + (z : ℝ) ^ 2) * Real.log (3 * N) * Lam ≤ 2 * T := by
      have h1 : (Real.log (3 * h) + (z : ℝ) ^ 2) * Lam ≤ 2 * (Real.log (3 * h)) ^ 3 := by
        have hz2_le : (z : ℝ) ^ 2 ≤ (Real.log (3 * h)) ^ 2 :=
          pow_le_pow_left₀ hz_pos.le (hz_le_Lam.trans hLam_le_log3h) 2
        have hlog1_le : Real.log (3 * h) ≤ (Real.log (3 * h)) ^ 2 := by nlinarith only [hlog3h_ge3]
        calc (Real.log (3 * h) + (z : ℝ) ^ 2) * Lam
            ≤ (2 * (Real.log (3 * h)) ^ 2) * Real.log (3 * h) :=
              mul_le_mul (by linarith only [hz2_le, hlog1_le]) hLam_le_log3h hLam_pos.le (by positivity)
          _ = 2 * (Real.log (3 * h)) ^ 3 := by ring
      have hlog3_le_sqrtT : (Real.log (3 * h)) ^ 3 ≤ Real.sqrt T := by
        have h3pos : 0 < (Real.log (3 * h)) ^ 3 := pow_pos (by linarith only [hlog3h_ge3]) 3
        have : (Real.log (3 * h)) ^ 3 ≤ psi0 * (Real.log (3 * h)) ^ 3 := by nlinarith only [hpsi0_ge1000, h3pos]
        exact this.trans hpsi0_T
      calc (Real.log (3 * h) + (z : ℝ) ^ 2) * Real.log (3 * N) * Lam
          = ((Real.log (3 * h) + (z : ℝ) ^ 2) * Lam) * Real.log (3 * N) := by ring
        _ ≤ (2 * (Real.log (3 * h)) ^ 3) * Real.sqrt T :=
            mul_le_mul h1 hlog3N_le_sqrtT (by linarith) (by positivity)
        _ ≤ (2 * Real.sqrt T) * Real.sqrt T :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg T)
        _ = 2 * T := by rw [mul_assoc, Real.mul_self_sqrt hT_pos.le]
    have hfrac : (Real.log (3 * h) + (z : ℝ) ^ 2) * Real.log (3 * N) ≤ 2 * T * E := by
      rw [hE_eq, show 2 * T * (1 / Lam) = (2 * T) / Lam by ring, le_div_iff₀ hLam_pos]
      exact hprod_log
    have hBrat_le_u : (B : ℝ) / (B.totient : ℝ) ≤ uAB A B := by
      rw [hu_eq]; nlinarith only [hA_rat_ge1, hB_rat_ge1]
    have hu_pos : 0 < uAB A B := uAB_pos hA hB
    calc (∑ p ∈ (Finset.Icc 0 P).filter (fun p => Nat.Coprime p B), (f p) ^ 2) *
          (∑ q ∈ Finset.Icc 1 Qmax, (wPrime q) ^ 2)
        ≤ (64 * ((B : ℝ) / (B.totient : ℝ)) * h * (Real.log (3 * h) + (z : ℝ) ^ 2)) *
          (1000 * (N / (B : ℝ)) * Real.log (3 * N)) := mul_le_mul hd1 hd2 hd2_nn (by positivity)
      _ = 64000 * N * T * ((B : ℝ) / (B.totient : ℝ)) * ((Real.log (3 * h) + (z : ℝ) ^ 2) * Real.log (3 * N)) := by
          dsimp only [T]; ring
      _ ≤ 64000 * N * T * uAB A B * (2 * T * E) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hBrat_le_u (by positivity)) hfrac (by positivity) (by positivity)
      _ = 128000 * N * T ^ 2 * uAB A B * E := by ring
  -- Term 2: Off-diagonal reduction to ∑_{k ∈ E_even} singular(k) * |P_sum(k)|
  let E_even := (Finset.Icc 1 (P / B)).filter Even
  let P_sum : ℕ → ℝ := fun k =>
    ∑ p ∈ (Finset.Icc 0 (P - B * k)).filter (fun p => Nat.Coprime p B), f p * f (p + B * k)
  have hoff_red :
      (∑ k ∈ E_even, P_sum k * (∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k))) ≤
      4 * C_pair * Real.exp 2 * (N / (B : ℝ)) * ((A : ℝ) / (A.totient : ℝ)) *
        ∑ k ∈ E_even, CentralSelberg.singular k * |P_sum k| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hkI, hkeven⟩ := Finset.mem_filter.mp hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkI).1
    have h2k : 2 ∣ k := even_iff_two_dvd.mp hkeven
    have hQ_nn : 0 ≤ ∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k) :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (wPrime_nonneg _) (wPrime_nonneg _)
    have hQ_le := sum_q_wPrime_shift_le hCpair0 hCpair hA hB hN hB_le_sqrtN hk1 h2k
    calc P_sum k * (∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k))
        ≤ |P_sum k| * (∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hQ_nn
      _ ≤ |P_sum k| * (4 * C_pair * Real.exp 2 * (N / (B : ℝ)) * ((A : ℝ) / (A.totient : ℝ)) *
            CentralSelberg.singular k) := mul_le_mul_of_nonneg_left hQ_le (abs_nonneg _)
      _ = 4 * C_pair * Real.exp 2 * (N / (B : ℝ)) * ((A : ℝ) / (A.totient : ℝ)) *
            (CentralSelberg.singular k * |P_sum k|) := by ring
  -- Split E_even into E_high (singular > Lam) and E_low (singular ≤ Lam)
  let E_high := E_even.filter (fun k => Lam < CentralSelberg.singular k)
  let E_low := E_even.filter (fun k => CentralSelberg.singular k ≤ Lam)
  have hE_split :
      (∑ k ∈ E_even, CentralSelberg.singular k * |P_sum k|) =
      (∑ k ∈ E_high, CentralSelberg.singular k * |P_sum k|) +
      (∑ k ∈ E_low, CentralSelberg.singular k * |P_sum k|) := by
    have := (Finset.sum_filter_add_sum_filter_not E_even (fun k => Lam < CentralSelberg.singular k)
      (fun k => CentralSelberg.singular k * |P_sum k|)).symm
    rw [this]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k; simp only [E_low, Finset.mem_filter, not_lt]
  have hK_le_T : ((P / B : ℕ) : ℝ) ≤ T := by
    dsimp only [T]; rw [le_div_iff₀ hBR]
    exact (by exact_mod_cast Nat.div_mul_le_self P B : ((P / B : ℕ) : ℝ) * (B : ℝ) ≤ (P : ℝ)).trans hP_le_h
  have hBtot_Vb3 : ((B : ℝ) / (B.totient : ℝ)) * (VMod z B : ℝ) ^ 3 * Lam ^ 2 ≤ 2 * T := by
    have hB_log : (B : ℝ) / (B.totient : ℝ) ≤ 2 * Real.log (3 * h) :=
      totient_ratio_le_two_log hB (by linarith) hB_le_h
    have hLam2 : Lam ^ 2 ≤ (Real.log (3 * h)) ^ 2 := pow_le_pow_left₀ hLam_pos.le hLam_le_log3h 2
    have hsqrtT_le_T : Real.sqrt T ≤ T := by
      have h1 : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr (by linarith only [hT_ge4])
      nlinarith only [h1, Real.mul_self_sqrt hT_pos.le]
    calc ((B : ℝ) / (B.totient : ℝ)) * (VMod z B : ℝ) ^ 3 * Lam ^ 2
        ≤ (2 * Real.log (3 * h)) * psi0 * (Real.log (3 * h)) ^ 2 :=
          mul_le_mul (mul_le_mul hB_log hVb3_le_psi0 (by positivity) (by positivity)) hLam2
            (sq_nonneg Lam) (by positivity)
      _ = 2 * (psi0 * (Real.log (3 * h)) ^ 3) := by ring
      _ ≤ 2 * Real.sqrt T := by linarith
      _ ≤ 2 * T := by linarith
  -- Part B1: High-singular tail bound
  have hB1_le :
      (∑ k ∈ E_high, CentralSelberg.singular k * |P_sum k|) ≤
      (2 * C_pt * Real.exp 90 + 12 * Real.exp 90) * ((B : ℝ) / (B.totient : ℝ)) * h * T * E := by
    have hterm (k : ℕ) (hk : k ∈ E_high) :
        CentralSelberg.singular k * |P_sum k| ≤
        2 * C_pt * ((B : ℝ) / (B.totient : ℝ)) * h * (CentralSelberg.singular k) ^ 4 / Lam +
        6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (VMod z B : ℝ) ^ 3 * CentralSelberg.singular k := by
      obtain ⟨hkE, hgt⟩ := Finset.mem_filter.mp hk
      obtain ⟨hkI, hkeven⟩ := Finset.mem_filter.mp hkE
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkI).1
      have hpt := P_sum_pointwise_le (a1 := a1) hCpair0 hCpair hz2 hB hBodd (by omega : 1 ≤ L) hh_ge9 hP hb1_le hk1 hkeven
      have hsing_nn : 0 ≤ CentralSelberg.singular k := by linarith [CentralSelberg.singular_one_le k]
      have h1 : (CentralSelberg.singular k) ^ 2 ≤ (CentralSelberg.singular k) ^ 4 / Lam := by
        rw [le_div_iff₀ hLam_pos]
        have hLam_lt : Lam ≤ (CentralSelberg.singular k) ^ 2 := by nlinarith only [hgt, hLam_ge4000]
        nlinarith only [hLam_lt, sq_nonneg (CentralSelberg.singular k)]
      have h2 : CentralSelberg.singular k * (z : ℝ) ^ 2 ≤ (CentralSelberg.singular k) ^ 4 / Lam := by
        rw [le_div_iff₀ hLam_pos]
        have hz2_le : (z : ℝ) ^ 2 ≤ Lam ^ 2 := pow_le_pow_left₀ hz_pos.le hz_le_Lam 2
        have h3 : Lam ^ 3 ≤ (CentralSelberg.singular k) ^ 3 := pow_le_pow_left₀ hLam_pos.le hgt.le 3
        calc CentralSelberg.singular k * (z : ℝ) ^ 2 * Lam
            ≤ CentralSelberg.singular k * Lam ^ 2 * Lam :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz2_le hsing_nn) hLam_pos.le
          _ = CentralSelberg.singular k * Lam ^ 3 := by ring
          _ ≤ CentralSelberg.singular k * (CentralSelberg.singular k) ^ 3 :=
              mul_le_mul_of_nonneg_left h3 hsing_nn
          _ = (CentralSelberg.singular k) ^ 4 := by ring
      have hmul := mul_le_mul_of_nonneg_left hpt hsing_nn
      dsimp only [C_pt]
      calc CentralSelberg.singular k * |P_sum k|
          ≤ CentralSelberg.singular k *
              ((4 * C_pair * Real.exp 2 + 128) * ((B : ℝ) / (B.totient : ℝ)) * h *
                (CentralSelberg.singular k + (z : ℝ) ^ 2) +
               6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (VMod z B : ℝ) ^ 3) := hmul
        _ = (4 * C_pair * Real.exp 2 + 128) * ((B : ℝ) / (B.totient : ℝ)) * h *
              ((CentralSelberg.singular k) ^ 2 + CentralSelberg.singular k * (z : ℝ) ^ 2) +
            6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (VMod z B : ℝ) ^ 3 * CentralSelberg.singular k := by ring
        _ ≤ (4 * C_pair * Real.exp 2 + 128) * ((B : ℝ) / (B.totient : ℝ)) * h *
              (2 * ((CentralSelberg.singular k) ^ 4 / Lam)) +
            6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (VMod z B : ℝ) ^ 3 * CentralSelberg.singular k := by
            refine add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) le_rfl
        _ = 2 * (4 * C_pair * Real.exp 2 + 128) * ((B : ℝ) / (B.totient : ℝ)) * h *
              (CentralSelberg.singular k) ^ 4 / Lam +
            6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (VMod z B : ℝ) ^ 3 * CentralSelberg.singular k := by ring
    have hsub_hi : E_high ⊆ Finset.Icc 1 (P / B) :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hsum4 : ∑ k ∈ E_high, (CentralSelberg.singular k) ^ 4 ≤ Real.exp 90 * T := by
      calc ∑ k ∈ E_high, (CentralSelberg.singular k) ^ 4
          ≤ ∑ k ∈ Finset.Icc 1 (P / B), (CentralSelberg.singular k) ^ 4 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_hi (fun _ _ _ => by positivity)
        _ ≤ Real.exp 90 * ((P / B : ℕ) : ℝ) := sum_Icc_singular_pow_four_le (P / B)
        _ ≤ Real.exp 90 * T := mul_le_mul_of_nonneg_left hK_le_T (Real.exp_pos _).le
    have hsum1 : ∑ k ∈ E_high, CentralSelberg.singular k ≤ Real.exp 90 * T := by
      calc ∑ k ∈ E_high, CentralSelberg.singular k
          ≤ ∑ k ∈ Finset.Icc 1 (P / B), CentralSelberg.singular k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_hi (fun k _ _ => by linarith [CentralSelberg.singular_one_le k])
        _ ≤ Real.exp 90 * ((P / B : ℕ) : ℝ) := sum_Icc_singular_le (P / B)
        _ ≤ Real.exp 90 * T := mul_le_mul_of_nonneg_left hK_le_T (Real.exp_pos _).le
    have hVb_term : 6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (VMod z B : ℝ) ^ 3 * (Real.exp 90 * T) ≤
        12 * Real.exp 90 * ((B : ℝ) / (B.totient : ℝ)) * h * T * E := by
      have h1 : ((B : ℝ) / (B.totient : ℝ)) * (VMod z B : ℝ) ^ 3 ≤ 2 * T * E := by
        rw [hE_eq, show 2 * T * (1 / Lam) = 2 * T / Lam by ring, le_div_iff₀ hLam_pos]
        have hLam1 : 1 ≤ Lam := by linarith only [hLam_ge4000]
        have hnn : 0 ≤ ((B : ℝ) / (B.totient : ℝ)) * (VMod z B : ℝ) ^ 3 * Lam := by positivity
        nlinarith only [hBtot_Vb3, hLam1, hnn]
      have hBT : (B : ℝ) * T = h := mul_div_cancel₀ h hBR.ne'
      calc 6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (VMod z B : ℝ) ^ 3 * (Real.exp 90 * T)
          = 6 * Real.exp 90 * ((B : ℝ) / (B.totient : ℝ)) * ((B : ℝ) * T) *
              (((B : ℝ) / (B.totient : ℝ)) * (VMod z B : ℝ) ^ 3) := by ring
        _ ≤ 6 * Real.exp 90 * ((B : ℝ) / (B.totient : ℝ)) * h * (2 * T * E) := by
            rw [hBT]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 12 * Real.exp 90 * ((B : ℝ) / (B.totient : ℝ)) * h * T * E := by ring
    calc ∑ k ∈ E_high, CentralSelberg.singular k * |P_sum k|
        ≤ ∑ k ∈ E_high, (2 * C_pt * ((B : ℝ) / (B.totient : ℝ)) * h * (CentralSelberg.singular k) ^ 4 / Lam +
            6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (VMod z B : ℝ) ^ 3 * CentralSelberg.singular k) :=
          Finset.sum_le_sum hterm
      _ = (2 * C_pt * ((B : ℝ) / (B.totient : ℝ)) * h / Lam) * (∑ k ∈ E_high, (CentralSelberg.singular k) ^ 4) +
          6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (VMod z B : ℝ) ^ 3 *
            (∑ k ∈ E_high, CentralSelberg.singular k) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ (2 * C_pt * ((B : ℝ) / (B.totient : ℝ)) * h / Lam) * (Real.exp 90 * T) +
          6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (VMod z B : ℝ) ^ 3 * (Real.exp 90 * T) :=
          (add_le_add) (mul_le_mul_of_nonneg_left hsum4 (by positivity))
            (mul_le_mul_of_nonneg_left hsum1 (by positivity))
      _ ≤ 2 * C_pt * Real.exp 90 * ((B : ℝ) / (B.totient : ℝ)) * h * T * E +
          12 * Real.exp 90 * ((B : ℝ) / (B.totient : ℝ)) * h * T * E := by
          refine add_le_add ?_ hVb_term
          rw [hE_eq]; apply le_of_eq; ring
      _ = (2 * C_pt * Real.exp 90 + 12 * Real.exp 90) * ((B : ℝ) / (B.totient : ℝ)) * h * T * E := by ring
  -- Part B2: Low-singular sum
  let Lphi : ℕ → ℝ := fun k =>
    ∑ p ∈ Finset.Ioc a1 b1, if p + B * k ≤ b1 then trapWeight a1 b1 L p * trapWeight a1 b1 L (p + B * k) else 0
  let Main : ℕ → ℝ := fun k =>
    Lphi k * (S (B * k) - ((B : ℝ) / (B.totient : ℝ)) * Sq (VMod z B) (B * k))
  have hLphi_bd (k : ℕ) : 0 ≤ Lphi k ∧ Lphi k ≤ h := by
    refine ⟨Finset.sum_nonneg fun p _ => by
      split_ifs
      · exact mul_nonneg (trapWeight_nonneg _ _ _ _) (trapWeight_nonneg _ _ _ _)
      · exact le_rfl, ?_⟩
    calc Lphi k ≤ ∑ _p ∈ Finset.Ioc a1 b1, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
          split_ifs
          · exact (mul_le_mul (trapWeight_le_one _ _ _ _) (trapWeight_le_one _ _ _ _)
              (trapWeight_nonneg _ _ _ _) zero_le_one).trans (by norm_num)
          · exact zero_le_one
      _ = ((Finset.Ioc a1 b1).card : ℝ) := by simp
      _ ≤ (b1 : ℝ) := by rw [Nat.card_Ioc]; exact_mod_cast Nat.sub_le b1 a1
      _ ≤ h := (by exact_mod_cast hb1_le : (b1 : ℝ) ≤ (P : ℝ)).trans hP_le_h
  have hB2_split :
      (∑ k ∈ E_low, CentralSelberg.singular k * |P_sum k|) ≤
      (∑ k ∈ E_low, CentralSelberg.singular k * |Main k|) +
      Lam * ∑ k ∈ E_low, |P_sum k - Main k| := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hleLam : CentralSelberg.singular k ≤ Lam := (Finset.mem_filter.mp hk).2
    have hsing_nn : 0 ≤ CentralSelberg.singular k := by linarith [CentralSelberg.singular_one_le k]
    have htri : |P_sum k| ≤ |Main k| + |P_sum k - Main k| := by
      have : P_sum k = Main k + (P_sum k - Main k) := by ring
      conv_lhs => rw [this]
      exact abs_add_le _ _
    calc CentralSelberg.singular k * |P_sum k|
        ≤ CentralSelberg.singular k * (|Main k| + |P_sum k - Main k|) :=
          mul_le_mul_of_nonneg_left htri hsing_nn
      _ = CentralSelberg.singular k * |Main k| + CentralSelberg.singular k * |P_sum k - Main k| := by ring
      _ ≤ CentralSelberg.singular k * |Main k| + Lam * |P_sum k - Main k| :=
          (add_le_add) le_rfl (mul_le_mul_of_nonneg_right hleLam (abs_nonneg _))
  -- B2a: Singular-series truncation main term
  have hB2a_le :
      (∑ k ∈ E_low, CentralSelberg.singular k * |Main k|) ≤
      16000 * Real.exp 90 * ((B : ℝ) / (B.totient : ℝ)) * h * T * E := by
    have hsub_lo : E_low ⊆ Finset.Icc 1 (P / B) :=
      (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hterm (k : ℕ) (hk : k ∈ E_low) :
        CentralSelberg.singular k * |Main k| ≤
        2 * ((B : ℝ) / (B.totient : ℝ)) * h *
          (4 * ((CentralSelberg.singular k) ^ 2 * sigmaZ z k) +
           (8 / (z : ℝ)) * (CentralSelberg.singular k) ^ 2) := by
      obtain ⟨hkE, _⟩ := Finset.mem_filter.mp hk
      obtain ⟨hkI, hkeven⟩ := Finset.mem_filter.mp hkE
      have hk_pos : 0 < k := by have := (Finset.mem_Icc.mp hkI).1; omega
      have hsing_nn : 0 ≤ CentralSelberg.singular k := by linarith [CentralSelberg.singular_one_le k]
      have habs := abs_S_Bk_sub_Btot_Sq_le hz8 hB hBodd hk_pos hkeven
      have hMain_le : |Main k| ≤ h * (2 * ((B : ℝ) / (B.totient : ℝ)) * CentralSelberg.singular k *
          (4 * sigmaZ z k + 8 / (z : ℝ))) := by
        dsimp only [Main]
        rw [abs_mul, abs_of_nonneg (hLphi_bd k).1]
        exact mul_le_mul (hLphi_bd k).2 habs (abs_nonneg _) (by linarith)
      have hmul := mul_le_mul_of_nonneg_left hMain_le hsing_nn
      linarith [show CentralSelberg.singular k * (h * (2 * ((B : ℝ) / (B.totient : ℝ)) *
          CentralSelberg.singular k * (4 * sigmaZ z k + 8 / (z : ℝ)))) =
        2 * ((B : ℝ) / (B.totient : ℝ)) * h *
          (4 * ((CentralSelberg.singular k) ^ 2 * sigmaZ z k) +
           (8 / (z : ℝ)) * (CentralSelberg.singular k) ^ 2) by ring]
    have hs1 : ∑ k ∈ E_low, (CentralSelberg.singular k) ^ 2 * sigmaZ z k ≤ 8 * Real.exp 90 * T / (z : ℝ) := by
      have hsigma_nn (k : ℕ) : 0 ≤ sigmaZ z k := by
        unfold sigmaZ; exact Finset.sum_nonneg fun _ _ => by positivity
      calc ∑ k ∈ E_low, (CentralSelberg.singular k) ^ 2 * sigmaZ z k
          ≤ ∑ k ∈ Finset.Icc 1 (P / B), (CentralSelberg.singular k) ^ 2 * sigmaZ z k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_lo (fun k _ _ => mul_nonneg (sq_nonneg _) (hsigma_nn k))
        _ ≤ 8 * Real.exp 90 * ((P / B : ℕ) : ℝ) / (z : ℝ) := sum_Icc_singular_sq_mul_sigmaZ_le hz8 (P / B)
        _ ≤ 8 * Real.exp 90 * T / (z : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le_T (by positivity)) hz_pos.le
    have hs2 : ∑ k ∈ E_low, (CentralSelberg.singular k) ^ 2 ≤ Real.exp 90 * T := by
      calc ∑ k ∈ E_low, (CentralSelberg.singular k) ^ 2
          ≤ ∑ k ∈ Finset.Icc 1 (P / B), (CentralSelberg.singular k) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_lo (fun _ _ _ => sq_nonneg _)
        _ ≤ Real.exp 90 * ((P / B : ℕ) : ℝ) := sum_Icc_singular_sq_le (P / B)
        _ ≤ Real.exp 90 * T := mul_le_mul_of_nonneg_left hK_le_T (Real.exp_pos _).le
    calc ∑ k ∈ E_low, CentralSelberg.singular k * |Main k|
        ≤ ∑ k ∈ E_low, 2 * ((B : ℝ) / (B.totient : ℝ)) * h *
            (4 * ((CentralSelberg.singular k) ^ 2 * sigmaZ z k) +
             (8 / (z : ℝ)) * (CentralSelberg.singular k) ^ 2) := Finset.sum_le_sum hterm
      _ = 2 * ((B : ℝ) / (B.totient : ℝ)) * h *
            (4 * (∑ k ∈ E_low, (CentralSelberg.singular k) ^ 2 * sigmaZ z k) +
             (8 / (z : ℝ)) * (∑ k ∈ E_low, (CentralSelberg.singular k) ^ 2)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * ((B : ℝ) / (B.totient : ℝ)) * h *
            (4 * (8 * Real.exp 90 * T / (z : ℝ)) + (8 / (z : ℝ)) * (Real.exp 90 * T)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hs1 (by norm_num))
              (mul_le_mul_of_nonneg_left hs2 (by positivity))) (by positivity)
      _ = 80 * Real.exp 90 * ((B : ℝ) / (B.totient : ℝ)) * h * T * (1 / (z : ℝ)) := by ring
      _ ≤ 80 * Real.exp 90 * ((B : ℝ) / (B.totient : ℝ)) * h * T * (200 * E) :=
          mul_le_mul_of_nonneg_left hinv_z (by positivity)
      _ = 16000 * Real.exp 90 * ((B : ℝ) / (B.totient : ℝ)) * h * T * E := by ring
  -- B2b: Fourier difference sum Lam * ∑_{k ∈ E_low} |P_sum k - Main k|
  let FPhi : AddCircle (1 : ℝ) → ℂ := fun x =>
    ∫ θ : AddCircle (1 : ℝ), positiveFrequencySeries (mangoldtWeight H) (x - θ) * trapKernel H a1 b1 L θ ∂haarAddCircle
  let JgPhi : AddCircle (1 : ℝ) → ℂ := fun x =>
    ∫ θ : AddCircle (1 : ℝ), Jglobal H Q0 (x - θ) * trapKernel H a1 b1 L θ ∂haarAddCircle
  let WPhi : AddCircle (1 : ℝ) → ℂ := fun x =>
    ∑ p ∈ Finset.Ioc a1 b1, ((trapWeight a1 b1 L p * wheelWeight z B p : ℝ) : ℂ) * fourier (p : ℤ) x
  let g_diff : AddCircle (1 : ℝ) → ℂ := fun x =>
    (((‖FPhi x‖ ^ 2 : ℝ) : ℂ) - ((‖JgPhi x‖ ^ 2 : ℝ) : ℂ)) -
    WPhi x * starRingEnd ℂ (FPhi x - JgPhi x) -
    (FPhi x - JgPhi x) * starRingEnd ℂ (WPhi x)
  let I_diff : ℕ → ℂ := fun k =>
    ∫ x : AddCircle (1 : ℝ), g_diff x * fourier (-((B * k : ℕ) : ℤ)) x ∂haarAddCircle
  -- Continuity of FPhi, JgPhi, WPhi for integral linearity
  have hFPhi_cont : Continuous FPhi := by
    have hEq : FPhi = fun x : AddCircle (1 : ℝ) =>
        ∑ p ∈ Finset.Ioc a1 b1, ((vonMangoldt p * trapWeight a1 b1 L p : ℝ) : ℂ) * fourier (p : ℤ) x :=
      funext (conv_mangoldt_trapKernel hH1 a1 b1 L)
    rw [hEq]; exact continuous_finset_sum_circle _ fun p _ => continuous_const.mul (fourier (p : ℤ)).continuous
  have hJgPhi_cont : Continuous JgPhi := by
    have hEq : JgPhi = fun x : AddCircle (1 : ℝ) =>
        ∑ p ∈ Finset.Ioc a1 b1, ((trapWeight a1 b1 L p : ℝ) : ℂ) * cQ0 Q0 p * fourier (p : ℤ) x :=
      funext (Jglobal_conv_trapKernel hH1 Q0 a1 b1 L)
    rw [hEq]; exact continuous_finset_sum_circle _ fun p _ => continuous_const.mul (fourier (p : ℤ)).continuous
  have hWPhi_cont : Continuous WPhi :=
    continuous_finset_sum_circle _ fun p _ => continuous_const.mul (fourier (p : ℤ)).continuous
  -- Pointwise error bound on ‖((P_sum k - Main k : ℝ) : ℂ) - I_diff k‖ ≤ C_err * (B/φ(B)) * h / Lam^2
  have hpt_err (k : ℕ) (hk : k ∈ E_low) :
      ‖((P_sum k - Main k : ℝ) : ℂ) - I_diff k‖ ≤
      C_err * ((B : ℝ) / (B.totient : ℝ)) * h / Lam ^ 2 := by
    obtain ⟨hkE, _⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkI, hkeven⟩ := Finset.mem_filter.mp hkE
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hkI).1
    have hd_pos : 0 < B * k := Nat.mul_pos hB hk1
    have hd_even : Even (B * k) := Even.mul_left hkeven B
    have he1 := P_sum_to_fourier_err hH1 hB (by omega : 1 ≤ L) hb1_le hk1 (z := z) (a1 := a1)
    have he2 := hJgl_sq hH1 (a1 := a1) (b1 := b1) (L := L) hQ0_pos (by omega : 1 ≤ L) hd_pos hd_even
    have he3 := Jglobal_wheel_fourier_coeff_err hH1 (z := z) (a1 := a1) (b1 := b1) (L := L) (d := B * k) hB hQ0_pos hVb_le_Q0 (by omega : 1 ≤ L)
    set e_d : AddCircle (1 : ℝ) → ℂ := fun x => fourier (-((B * k : ℕ) : ℤ)) x
    have he_cont : Continuous e_d := (fourier (-((B * k : ℕ) : ℤ))).continuous
    have hintA : Integrable (fun x : AddCircle (1 : ℝ) =>
        (((‖FPhi x‖ ^ 2 : ℝ) : ℂ) - WPhi x * starRingEnd ℂ (FPhi x) - FPhi x * starRingEnd ℂ (WPhi x)) * e_d x) haarAddCircle :=
      ((((Complex.continuous_ofReal.comp (hFPhi_cont.norm.pow 2)).sub
        (hWPhi_cont.mul (Complex.continuous_conj.comp hFPhi_cont))).sub
        (hFPhi_cont.mul (Complex.continuous_conj.comp hWPhi_cont))).mul he_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintB : Integrable (fun x : AddCircle (1 : ℝ) => ((‖JgPhi x‖ ^ 2 : ℝ) : ℂ) * e_d x) haarAddCircle :=
      ((Complex.continuous_ofReal.comp (hJgPhi_cont.norm.pow 2)).mul he_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintC : Integrable (fun x : AddCircle (1 : ℝ) => (WPhi x * starRingEnd ℂ (JgPhi x)) * e_d x) haarAddCircle :=
      ((hWPhi_cont.mul (Complex.continuous_conj.comp hJgPhi_cont)).mul he_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintD : Integrable (fun x : AddCircle (1 : ℝ) => (JgPhi x * starRingEnd ℂ (WPhi x)) * e_d x) haarAddCircle :=
      ((hJgPhi_cont.mul (Complex.continuous_conj.comp hWPhi_cont)).mul he_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hintAB : Integrable (fun x : AddCircle (1 : ℝ) =>
        (((‖FPhi x‖ ^ 2 : ℝ) : ℂ) - WPhi x * starRingEnd ℂ (FPhi x) - FPhi x * starRingEnd ℂ (WPhi x)) * e_d x -
        ((‖JgPhi x‖ ^ 2 : ℝ) : ℂ) * e_d x) haarAddCircle := hintA.sub hintB
    have hintABC : Integrable (fun x : AddCircle (1 : ℝ) =>
        ((((‖FPhi x‖ ^ 2 : ℝ) : ℂ) - WPhi x * starRingEnd ℂ (FPhi x) - FPhi x * starRingEnd ℂ (WPhi x)) * e_d x -
        ((‖JgPhi x‖ ^ 2 : ℝ) : ℂ) * e_d x) + (WPhi x * starRingEnd ℂ (JgPhi x)) * e_d x) haarAddCircle :=
      hintAB.add hintC
    have hI_eq :
        I_diff k =
        (∫ x : AddCircle (1 : ℝ), (((‖FPhi x‖ ^ 2 : ℝ) : ℂ) - WPhi x * starRingEnd ℂ (FPhi x) - FPhi x * starRingEnd ℂ (WPhi x)) * e_d x ∂haarAddCircle) -
        (∫ x : AddCircle (1 : ℝ), ((‖JgPhi x‖ ^ 2 : ℝ) : ℂ) * e_d x ∂haarAddCircle) +
        (∫ x : AddCircle (1 : ℝ), (WPhi x * starRingEnd ℂ (JgPhi x)) * e_d x ∂haarAddCircle) +
        (∫ x : AddCircle (1 : ℝ), (JgPhi x * starRingEnd ℂ (WPhi x)) * e_d x ∂haarAddCircle) := by
      rw [← MeasureTheory.integral_sub hintA hintB,
        ← MeasureTheory.integral_add hintAB hintC,
        ← MeasureTheory.integral_add hintABC hintD]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp only [g_diff, e_d]
      rw [map_sub]; ring
    set I1 := ∫ x : AddCircle (1 : ℝ), (((‖FPhi x‖ ^ 2 : ℝ) : ℂ) - WPhi x * starRingEnd ℂ (FPhi x) - FPhi x * starRingEnd ℂ (WPhi x)) * e_d x ∂haarAddCircle
    set I2 := ∫ x : AddCircle (1 : ℝ), ((‖JgPhi x‖ ^ 2 : ℝ) : ℂ) * e_d x ∂haarAddCircle
    set I3 := ∫ x : AddCircle (1 : ℝ), (WPhi x * starRingEnd ℂ (JgPhi x)) * e_d x ∂haarAddCircle
    set I4 := ∫ x : AddCircle (1 : ℝ), (JgPhi x * starRingEnd ℂ (WPhi x)) * e_d x ∂haarAddCircle
    have hcancel :
        ((P_sum k - Main k : ℝ) : ℂ) - I_diff k =
        (((P_sum k : ℝ) : ℂ) - (I1 + ((Lphi k * ((B : ℝ) / (B.totient : ℝ)) * Sq (VMod z B) (B * k) : ℝ) : ℂ))) +
        (I2 - ((Lphi k * S (B * k) : ℝ) : ℂ)) -
        (I3 - ((Lphi k * ((B : ℝ) / (B.totient : ℝ)) * Sq (VMod z B) (B * k) : ℝ) : ℂ)) -
        (I4 - ((Lphi k * ((B : ℝ) / (B.totient : ℝ)) * Sq (VMod z B) (B * k) : ℝ) : ℂ)) := by
      rw [hI_eq]; dsimp only [Main]; push_cast; ring
    have htri : ‖((P_sum k - Main k : ℝ) : ℂ) - I_diff k‖ ≤
        ‖((P_sum k : ℝ) : ℂ) - (I1 + ((Lphi k * ((B : ℝ) / (B.totient : ℝ)) * Sq (VMod z B) (B * k) : ℝ) : ℂ))‖ +
        ‖I2 - ((Lphi k * S (B * k) : ℝ) : ℂ)‖ +
        ‖I3 - ((Lphi k * ((B : ℝ) / (B.totient : ℝ)) * Sq (VMod z B) (B * k) : ℝ) : ℂ)‖ +
        ‖I4 - ((Lphi k * ((B : ℝ) / (B.totient : ℝ)) * Sq (VMod z B) (B * k) : ℝ) : ℂ)‖ := by
      rw [hcancel]
      calc ‖_‖ ≤ ‖_‖ + ‖I4 - _‖ := norm_sub_le _ _
        _ ≤ ‖_‖ + ‖I3 - _‖ + ‖I4 - _‖ := add_le_add (norm_sub_le _ _) le_rfl
        _ ≤ _ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
    -- Bound each piece of Err1 + Err2 + Err3a + Err3b against C * (B/φ(B)) * h / Lam^2
    have hb1_le_h : (b1 : ℝ) ≤ h := (by exact_mod_cast hb1_le : (b1 : ℝ) ≤ (P : ℝ)).trans hP_le_h
    have hlog3b : Real.log (3 * (b1 : ℝ) + 3) ≤ 2 * Real.log (3 * h) := by
      have h1 : 3 * (b1 : ℝ) + 3 ≤ (3 * h) ^ 2 := by nlinarith only [hb1_le_h, hh_ge9]
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow, Nat.cast_ofNat] at h2
    have hlog3h4 : (Real.log (3 * h)) ^ 4 ≤ 3 * (16 : ℝ) ^ 4 * Real.sqrt h := by
      have h1 := log_le_rpow_div (c := 1 / 16) (x := 3 * h) (by norm_num) (by linarith)
      have h2 : Real.log (3 * h) ≤ 16 * (3 * h) ^ (1 / 16 : ℝ) := by linarith
      have hpow := pow_le_pow_left₀ (by linarith : 0 ≤ Real.log (3 * h)) h2 4
      rw [mul_pow, ← Real.rpow_natCast ((3 * h) ^ (1 / 16 : ℝ)), ← Real.rpow_mul (by linarith),
        show (1 / 16 : ℝ) * ((4 : ℕ) : ℝ) = 1 / 4 by norm_num] at hpow
      have h3r : (3 * h) ^ (1 / 4 : ℝ) = (3 : ℝ) ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ) :=
        Real.mul_rpow (by norm_num) (by linarith)
      have h3le : (3 : ℝ) ^ (1 / 4 : ℝ) ≤ 3 := by
        calc (3 : ℝ) ^ (1 / 4 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 3 := Real.rpow_one 3
      have hhle : h ^ (1 / 4 : ℝ) ≤ Real.sqrt h := by
        rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [h3r] at hpow
      calc (Real.log (3 * h)) ^ 4
          ≤ (16 : ℝ) ^ 4 * ((3 : ℝ) ^ (1 / 4 : ℝ) * h ^ (1 / 4 : ℝ)) := hpow
        _ ≤ (16 : ℝ) ^ 4 * (3 * Real.sqrt h) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h3le hhle (Real.rpow_nonneg (by linarith : 0 ≤ h) _) (by norm_num)) (by positivity)
        _ = 3 * (16 : ℝ) ^ 4 * Real.sqrt h := by ring
    have hsqrt_b1 : 16 * Real.sqrt (b1 : ℝ) + 1 ≤ 17 * Real.sqrt h := by
      have h1 : Real.sqrt (b1 : ℝ) ≤ Real.sqrt h := Real.sqrt_le_sqrt hb1_le_h
      have h2 : 1 ≤ Real.sqrt h := Real.one_le_sqrt.mpr (by linarith)
      linarith
    have hwc_le : wheelCoeff z B ≤ ((B : ℝ) / (B.totient : ℝ)) * Real.log (3 * h) := by
      unfold wheelCoeff
      exact mul_le_mul_of_nonneg_left ((VMod_div_totient_le hz2).trans (hz_le_Lam.trans hLam_le_log3h)) (by positivity)
    have hLam2_le_log2 : Lam ^ 2 ≤ (Real.log (3 * h)) ^ 2 := pow_le_pow_left₀ hLam_pos.le hLam_le_log3h 2
    have hErr1_le :
        2 * (16 * Real.sqrt (b1 : ℝ) + 1) * (Real.log (3 * (b1 : ℝ) + 3)) ^ 2 +
        2 * (16 * Real.sqrt (b1 : ℝ) + 1) * Real.log (3 * (b1 : ℝ) + 3) * wheelCoeff z B +
        2 * Real.log (B : ℝ) * wheelCoeff z B +
        6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (VMod z B : ℝ) ^ 3 ≤
        (128 * 3 * (16 : ℝ) ^ 4 + 280 * 3 * (16 : ℝ) ^ 4 + 12) * ((B : ℝ) / (B.totient : ℝ)) * h / Lam ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hLam_pos)]
      have hlog3b_nn : 0 ≤ Real.log (3 * (b1 : ℝ) + 3) :=
        Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) b1])
      have hp2 : 2 * (16 * Real.sqrt (b1 : ℝ) + 1) * Real.log (3 * (b1 : ℝ) + 3) * wheelCoeff z B * Lam ^ 2 ≤
          204 * 3 * (16 : ℝ) ^ 4 * ((B : ℝ) / (B.totient : ℝ)) * h := by
        have hwc_nn : 0 ≤ wheelCoeff z B := by unfold wheelCoeff; positivity
        calc 2 * (16 * Real.sqrt (b1 : ℝ) + 1) * Real.log (3 * (b1 : ℝ) + 3) * wheelCoeff z B * Lam ^ 2
            ≤ 2 * (17 * Real.sqrt h) * (2 * Real.log (3 * h)) *
                (((B : ℝ) / (B.totient : ℝ)) * Real.log (3 * h)) * (Real.log (3 * h)) ^ 2 := by
              refine mul_le_mul
                (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_b1 (by norm_num)) hlog3b hlog3b_nn (by positivity))
                  hwc_le hwc_nn (by positivity))
                hLam2_le_log2 (sq_nonneg _) (by positivity)
          _ = 68 * ((B : ℝ) / (B.totient : ℝ)) * Real.sqrt h * (Real.log (3 * h)) ^ 4 := by ring
          _ ≤ 68 * ((B : ℝ) / (B.totient : ℝ)) * Real.sqrt h * (3 * (16 : ℝ) ^ 4 * Real.sqrt h) :=
              mul_le_mul_of_nonneg_left hlog3h4 (by positivity)
          _ = 68 * 3 * (16 : ℝ) ^ 4 * ((B : ℝ) / (B.totient : ℝ)) * h := by
              have hsh : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt (by linarith only [hh_ge9])
              linear_combination 68 * 3 * (16 : ℝ) ^ 4 * ((B : ℝ) / (B.totient : ℝ)) * hsh
          _ ≤ 204 * 3 * (16 : ℝ) ^ 4 * ((B : ℝ) / (B.totient : ℝ)) * h := by
              have hu : 0 ≤ 3 * (16 : ℝ) ^ 4 * ((B : ℝ) / (B.totient : ℝ)) * h := by positivity
              linarith only [hu]
      have hp3 : 2 * Real.log (B : ℝ) * wheelCoeff z B * Lam ^ 2 ≤
          2 * 3 * (16 : ℝ) ^ 4 * ((B : ℝ) / (B.totient : ℝ)) * h := by
        have hlogB_nn : 0 ≤ Real.log (B : ℝ) := Real.log_nonneg hB1
        have hlogB_le : Real.log (B : ℝ) ≤ Real.log (3 * h) :=
          Real.log_le_log hBR (by linarith only [hB_le_h, hh_ge9])
        have hwc_nn : 0 ≤ wheelCoeff z B := by unfold wheelCoeff; positivity
        have hsqh_le_h : Real.sqrt h ≤ h := by
          have h1 : 1 ≤ Real.sqrt h := Real.one_le_sqrt.mpr (by linarith only [hh_ge9])
          nlinarith only [h1, Real.mul_self_sqrt (by linarith only [hh_ge9] : 0 ≤ h)]
        calc 2 * Real.log (B : ℝ) * wheelCoeff z B * Lam ^ 2
            ≤ 2 * Real.log (3 * h) * (((B : ℝ) / (B.totient : ℝ)) * Real.log (3 * h)) * (Real.log (3 * h)) ^ 2 := by
              refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hlogB_le (by norm_num)) hwc_le hwc_nn (by positivity))
                hLam2_le_log2 (sq_nonneg _) (by positivity)
          _ = 2 * ((B : ℝ) / (B.totient : ℝ)) * (Real.log (3 * h)) ^ 4 := by ring
          _ ≤ 2 * ((B : ℝ) / (B.totient : ℝ)) * (3 * (16 : ℝ) ^ 4 * Real.sqrt h) :=
              mul_le_mul_of_nonneg_left hlog3h4 (by positivity)
          _ ≤ 2 * ((B : ℝ) / (B.totient : ℝ)) * (3 * (16 : ℝ) ^ 4 * h) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqh_le_h (by positivity)) (by positivity)
          _ = 2 * 3 * (16 : ℝ) ^ 4 * ((B : ℝ) / (B.totient : ℝ)) * h := by ring
      have hp4 : 6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (VMod z B : ℝ) ^ 3 * Lam ^ 2 ≤
          12 * ((B : ℝ) / (B.totient : ℝ)) * h := by
        have hBT : (B : ℝ) * T = h := mul_div_cancel₀ h hBR.ne'
        calc 6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (VMod z B : ℝ) ^ 3 * Lam ^ 2
            = 6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) *
                (((B : ℝ) / (B.totient : ℝ)) * (VMod z B : ℝ) ^ 3 * Lam ^ 2) := by ring
          _ ≤ 6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) * (2 * T) :=
              mul_le_mul_of_nonneg_left hBtot_Vb3 (by positivity)
          _ = 12 * ((B : ℝ) / (B.totient : ℝ)) * ((B : ℝ) * T) := by ring
          _ = 12 * ((B : ℝ) / (B.totient : ℝ)) * h := by rw [hBT]
      -- Note 136 + 204 + 2 = 342 ≤ 128 + 280 = 408!
      have hpos_unit : 0 ≤ 3 * (16 : ℝ) ^ 4 * ((B : ℝ) / (B.totient : ℝ)) * h := by positivity
      have hp1_fix : 2 * (16 * Real.sqrt (b1 : ℝ) + 1) * (Real.log (3 * (b1 : ℝ) + 3)) ^ 2 * Lam ^ 2 ≤
          136 * 3 * (16 : ℝ) ^ 4 * ((B : ℝ) / (B.totient : ℝ)) * h := by
        have hsqb : (Real.log (3 * (b1 : ℝ) + 3)) ^ 2 ≤ 4 * (Real.log (3 * h)) ^ 2 := by
          have h1 := pow_le_pow_left₀ hlog3b_nn hlog3b 2
          linarith only [h1, show (2 * Real.log (3 * h)) ^ 2 = 4 * (Real.log (3 * h)) ^ 2 by ring]
        calc 2 * (16 * Real.sqrt (b1 : ℝ) + 1) * (Real.log (3 * (b1 : ℝ) + 3)) ^ 2 * Lam ^ 2
            ≤ 2 * (17 * Real.sqrt h) * (4 * (Real.log (3 * h)) ^ 2) * (Real.log (3 * h)) ^ 2 := by
              refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_b1 (by norm_num)) hsqb (sq_nonneg _) (by positivity))
                hLam2_le_log2 (sq_nonneg _) (by positivity)
          _ = 136 * Real.sqrt h * (Real.log (3 * h)) ^ 4 := by ring
          _ ≤ 136 * Real.sqrt h * (3 * (16 : ℝ) ^ 4 * Real.sqrt h) :=
              mul_le_mul_of_nonneg_left hlog3h4 (by positivity)
          _ = 136 * 3 * (16 : ℝ) ^ 4 * h := by
              have hsh : Real.sqrt h * Real.sqrt h = h := Real.mul_self_sqrt (by linarith only [hh_ge9])
              linear_combination 136 * 3 * (16 : ℝ) ^ 4 * hsh
          _ ≤ 136 * 3 * (16 : ℝ) ^ 4 * ((B : ℝ) / (B.totient : ℝ)) * h := by
              have hnn : 0 ≤ 136 * 3 * (16 : ℝ) ^ 4 * h := by positivity
              nlinarith only [hB_rat_ge1, hnn]
      linarith only [hp1_fix, hp2, hp3, hp4, hpos_unit]
    have hQ04_le : (Q0 : ℝ) ^ 4 * Lam ^ 2 ≤ 32 * 2 * h := by
      have h1 : (Q0 : ℝ) ^ 4 ≤ H ^ (1 / 4 : ℝ) := by
        calc (Q0 : ℝ) ^ 4 ≤ (H ^ (1 / 16 : ℝ)) ^ (4 : ℕ) :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hQ0_hi 4
          _ = H ^ (1 / 4 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le]; norm_num
      have h2 : Lam ^ 2 ≤ 32 * H ^ (3 / 4 : ℝ) := by
        have hLam_le3H : Lam ≤ Real.log (3 * H) := hLam_le_log3h.trans (Real.log_le_log (by linarith) (by dsimp only [H]; linarith))
        have ha := log_le_rpow_div (c := 1 / 4) (x := 3 * H) (by norm_num) (by linarith)
        have hb : Real.log (3 * H) ≤ 4 * (3 * H) ^ (1 / 4 : ℝ) := by linarith
        have hc := pow_le_pow_left₀ hLam_pos.le (hLam_le3H.trans hb) 2
        rw [mul_pow, ← Real.rpow_natCast ((3 * H) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by linarith),
          show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num] at hc
        have h3r : (3 * H) ^ (1 / 2 : ℝ) = (3 : ℝ) ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ) :=
          Real.mul_rpow (by norm_num) hH0.le
        have h3le : (3 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_le_left (by norm_num)]; norm_num
        have hHle : H ^ (1 / 2 : ℝ) ≤ H ^ (3 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hH1 (by norm_num)
        rw [h3r] at hc
        calc Lam ^ 2 ≤ (4 : ℝ) ^ 2 * ((3 : ℝ) ^ (1 / 2 : ℝ) * H ^ (1 / 2 : ℝ)) := hc
          _ ≤ (4 : ℝ) ^ 2 * (2 * H ^ (3 / 4 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul h3le hHle (Real.rpow_nonneg hH0.le _) (by norm_num)) (by positivity)
          _ = 32 * H ^ (3 / 4 : ℝ) := by ring
      calc (Q0 : ℝ) ^ 4 * Lam ^ 2 ≤ H ^ (1 / 4 : ℝ) * (32 * H ^ (3 / 4 : ℝ)) :=
            mul_le_mul h1 h2 (sq_nonneg _) (Real.rpow_nonneg hH0.le _)
        _ = 32 * (H ^ (1 / 4 : ℝ) * H ^ (3 / 4 : ℝ)) := by ring
        _ = 32 * H := by rw [← Real.rpow_add hH0]; norm_num
        _ = 32 * 2 * h := by dsimp only [H]; ring
    have hErr2_rank :
        Lphi k * C_rk * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * ((B * k : ℕ) : ℝ) ^ (1 / 64 : ℝ) * Lam ^ 2 ≤
        C_rk * Real.sqrt 2 * 3 * (128 : ℝ) ^ 2 * ((B : ℝ) / (B.totient : ℝ)) * h := by
      have hd_le_H : ((B * k : ℕ) : ℝ) ≤ H := by
        have hkP : k ≤ P / B := (Finset.mem_Icc.mp hkI).2
        have hBkP : B * k ≤ P := (Nat.mul_le_mul_left B hkP).trans (Nat.mul_div_le P B)
        exact (by exact_mod_cast hBkP : ((B * k : ℕ) : ℝ) ≤ (P : ℝ)).trans (by dsimp only [H]; linarith)
      have hd164 : ((B * k : ℕ) : ℝ) ^ (1 / 64 : ℝ) ≤ H ^ (1 / 64 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hd_le_H (by norm_num)
      have hQneg : (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.sqrt 2 * H ^ (-(1 / 32 : ℝ)) := by
        have h1 : (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (H ^ (1 / 16 : ℝ) / 2) ^ (-(1 / 2 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hQ0_lo (by norm_num)
        have h2 : (H ^ (1 / 16 : ℝ) / 2) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 * H ^ (-(1 / 32 : ℝ)) := by
          rw [Real.div_rpow (Real.rpow_nonneg hH0.le _) (by norm_num), ← Real.rpow_mul hH0.le]
          have h2inv : ((2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ = Real.sqrt 2 := by
            rw [Real.rpow_neg (by norm_num), inv_inv, ← Real.sqrt_eq_rpow]
          rw [div_eq_mul_inv, h2inv]; ring_nf
        exact h1.trans h2.le
      have hLam2_H64 : Lam ^ 2 ≤ 3 * (128 : ℝ) ^ 2 * H ^ (1 / 64 : ℝ) := by
        have hLam_le3H : Lam ≤ Real.log (3 * H) := hLam_le_log3h.trans (Real.log_le_log (by linarith) (by dsimp only [H]; linarith))
        have ha := log_le_rpow_div (c := 1 / 128) (x := 3 * H) (by norm_num) (by linarith)
        have hb : Real.log (3 * H) ≤ 128 * (3 * H) ^ (1 / 128 : ℝ) := by linarith
        have hc := pow_le_pow_left₀ hLam_pos.le (hLam_le3H.trans hb) 2
        rw [mul_pow, ← Real.rpow_natCast ((3 * H) ^ (1 / 128 : ℝ)), ← Real.rpow_mul (by linarith),
          show (1 / 128 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 64 by norm_num] at hc
        have h3r : (3 * H) ^ (1 / 64 : ℝ) = (3 : ℝ) ^ (1 / 64 : ℝ) * H ^ (1 / 64 : ℝ) :=
          Real.mul_rpow (by norm_num) hH0.le
        have h3le : (3 : ℝ) ^ (1 / 64 : ℝ) ≤ 3 := by
          calc (3 : ℝ) ^ (1 / 64 : ℝ) ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 3 := Real.rpow_one 3
        rw [h3r] at hc
        calc Lam ^ 2 ≤ (128 : ℝ) ^ 2 * ((3 : ℝ) ^ (1 / 64 : ℝ) * H ^ (1 / 64 : ℝ)) := hc
          _ ≤ (128 : ℝ) ^ 2 * (3 * H ^ (1 / 64 : ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3le (Real.rpow_nonneg hH0.le _)) (by positivity)
          _ = 3 * (128 : ℝ) ^ 2 * H ^ (1 / 64 : ℝ) := by ring
      have hcomb : (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * ((B * k : ℕ) : ℝ) ^ (1 / 64 : ℝ) * Lam ^ 2 ≤
          Real.sqrt 2 * 3 * (128 : ℝ) ^ 2 := by
        calc (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * ((B * k : ℕ) : ℝ) ^ (1 / 64 : ℝ) * Lam ^ 2
            ≤ (Real.sqrt 2 * H ^ (-(1 / 32 : ℝ))) * H ^ (1 / 64 : ℝ) * (3 * (128 : ℝ) ^ 2 * H ^ (1 / 64 : ℝ)) :=
              mul_le_mul (mul_le_mul hQneg hd164 (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity))
                hLam2_H64 (sq_nonneg _) (by positivity)
          _ = Real.sqrt 2 * 3 * (128 : ℝ) ^ 2 * (H ^ (-(1 / 32 : ℝ)) * H ^ (1 / 64 : ℝ) * H ^ (1 / 64 : ℝ)) := by ring
          _ = Real.sqrt 2 * 3 * (128 : ℝ) ^ 2 := by
              rw [← Real.rpow_add hH0, ← Real.rpow_add hH0]; norm_num
      have hLphi_le : Lphi k ≤ ((B : ℝ) / (B.totient : ℝ)) * h := by
        have h1 := (hLphi_bd k).2; nlinarith only [h1, hB_rat_ge1, hh_ge9]
      calc Lphi k * C_rk * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * ((B * k : ℕ) : ℝ) ^ (1 / 64 : ℝ) * Lam ^ 2
          = Lphi k * C_rk * ((Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * ((B * k : ℕ) : ℝ) ^ (1 / 64 : ℝ) * Lam ^ 2) := by ring
        _ ≤ (((B : ℝ) / (B.totient : ℝ)) * h) * C_rk * (Real.sqrt 2 * 3 * (128 : ℝ) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hLphi_le hCrk_pos.le) hcomb (by positivity) (by positivity)
        _ = C_rk * Real.sqrt 2 * 3 * (128 : ℝ) ^ 2 * ((B : ℝ) / (B.totient : ℝ)) * h := by ring
    have hErr23_le :
        (10 * (Q0 : ℝ) ^ 4 + Lphi k * C_rk * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * ((B * k : ℕ) : ℝ) ^ (1 / 64 : ℝ)) +
        ((B : ℝ) / (B.totient : ℝ)) * (10 * (Q0 : ℝ) ^ 4) +
        ((B : ℝ) / (B.totient : ℝ)) * (10 * (Q0 : ℝ) ^ 4) ≤
        (30 * 32 * 2 + C_rk * Real.sqrt 2 * 3 * (128 : ℝ) ^ 2) *
          ((B : ℝ) / (B.totient : ℝ)) * h / Lam ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hLam_pos)]
      have hQ04_rat : (10 * (Q0 : ℝ) ^ 4 + ((B : ℝ) / (B.totient : ℝ)) * (10 * (Q0 : ℝ) ^ 4) +
          ((B : ℝ) / (B.totient : ℝ)) * (10 * (Q0 : ℝ) ^ 4)) * Lam ^ 2 ≤
          30 * 32 * 2 * ((B : ℝ) / (B.totient : ℝ)) * h := by
        have h1 : 10 * (Q0 : ℝ) ^ 4 ≤ ((B : ℝ) / (B.totient : ℝ)) * (10 * (Q0 : ℝ) ^ 4) := by
          have hnn : 0 ≤ 10 * (Q0 : ℝ) ^ 4 := by positivity
          nlinarith only [hB_rat_ge1, hnn]
        calc (10 * (Q0 : ℝ) ^ 4 + ((B : ℝ) / (B.totient : ℝ)) * (10 * (Q0 : ℝ) ^ 4) +
              ((B : ℝ) / (B.totient : ℝ)) * (10 * (Q0 : ℝ) ^ 4)) * Lam ^ 2
            ≤ (30 * ((B : ℝ) / (B.totient : ℝ)) * (Q0 : ℝ) ^ 4) * Lam ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Lam)
          _ = 30 * ((B : ℝ) / (B.totient : ℝ)) * ((Q0 : ℝ) ^ 4 * Lam ^ 2) := by ring
          _ ≤ 30 * ((B : ℝ) / (B.totient : ℝ)) * (32 * 2 * h) :=
              mul_le_mul_of_nonneg_left hQ04_le (by positivity)
          _ = 30 * 32 * 2 * ((B : ℝ) / (B.totient : ℝ)) * h := by ring
      calc ((10 * (Q0 : ℝ) ^ 4 + Lphi k * C_rk * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * ((B * k : ℕ) : ℝ) ^ (1 / 64 : ℝ)) +
            ((B : ℝ) / (B.totient : ℝ)) * (10 * (Q0 : ℝ) ^ 4) +
            ((B : ℝ) / (B.totient : ℝ)) * (10 * (Q0 : ℝ) ^ 4)) * Lam ^ 2
          = (10 * (Q0 : ℝ) ^ 4 + ((B : ℝ) / (B.totient : ℝ)) * (10 * (Q0 : ℝ) ^ 4) +
              ((B : ℝ) / (B.totient : ℝ)) * (10 * (Q0 : ℝ) ^ 4)) * Lam ^ 2 +
            Lphi k * C_rk * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * ((B * k : ℕ) : ℝ) ^ (1 / 64 : ℝ) * Lam ^ 2 := by ring
        _ ≤ 30 * 32 * 2 * ((B : ℝ) / (B.totient : ℝ)) * h +
            C_rk * Real.sqrt 2 * 3 * (128 : ℝ) ^ 2 * ((B : ℝ) / (B.totient : ℝ)) * h :=
            (add_le_add) hQ04_rat hErr2_rank
        _ = (30 * 32 * 2 + C_rk * Real.sqrt 2 * 3 * (128 : ℝ) ^ 2) *
              ((B : ℝ) / (B.totient : ℝ)) * h := by ring
    have hsum_err : ‖((P_sum k - Main k : ℝ) : ℂ) - I_diff k‖ ≤
        (2 * (16 * Real.sqrt (b1 : ℝ) + 1) * (Real.log (3 * (b1 : ℝ) + 3)) ^ 2 +
          2 * (16 * Real.sqrt (b1 : ℝ) + 1) * Real.log (3 * (b1 : ℝ) + 3) * wheelCoeff z B +
          2 * Real.log (B : ℝ) * wheelCoeff z B +
          6 * (B : ℝ) * ((B : ℝ) / (B.totient : ℝ)) ^ 2 * (VMod z B : ℝ) ^ 3) +
        ((10 * (Q0 : ℝ) ^ 4 + Lphi k * C_rk * (Q0 : ℝ) ^ (-(1 / 2 : ℝ)) * ((B * k : ℕ) : ℝ) ^ (1 / 64 : ℝ)) +
         ((B : ℝ) / (B.totient : ℝ)) * (10 * (Q0 : ℝ) ^ 4) +
         ((B : ℝ) / (B.totient : ℝ)) * (10 * (Q0 : ℝ) ^ 4)) := by
      calc ‖((P_sum k - Main k : ℝ) : ℂ) - I_diff k‖
          ≤ _ := htri.trans (add_le_add (add_le_add (add_le_add he1 he2) he3.1) he3.2)
        _ = _ := by ring
    calc ‖((P_sum k - Main k : ℝ) : ℂ) - I_diff k‖
        ≤ _ := hsum_err.trans (add_le_add hErr1_le hErr23_le)
      _ = C_err * ((B : ℝ) / (B.totient : ℝ)) * h / Lam ^ 2 := by dsimp only [C_err]; ring
  -- Split ∑_{k ∈ E_low} ‖I_diff k‖ via Re ≥ 0, Re < 0, Im ≥ 0, Im < 0
  have hI_diff_sum :
      ∑ k ∈ E_low, ‖I_diff k‖ ≤
      4 * C_sub * ((B : ℝ) / (B.totient : ℝ)) * h * T / Lam ^ 2 := by
    let S_rp := E_low.filter (fun k => 0 ≤ (I_diff k).re)
    let S_rn := E_low.filter (fun k => ¬ 0 ≤ (I_diff k).re)
    let S_ip := E_low.filter (fun k => 0 ≤ (I_diff k).im)
    let S_in := E_low.filter (fun k => ¬ 0 ≤ (I_diff k).im)
    have hsub_bd (S : Finset ℕ) (hS : S ⊆ E_even) :
        ‖∑ k ∈ S, I_diff k‖ ≤ C_sub * ((B : ℝ) / (B.totient : ℝ)) * h * T / Lam ^ 2 :=
      hsub_main hz2 hB hh_ge9 hP hb1_le hpsi0_ge rfl hLam_le_log3h hz_le_Lam hT_ge4 hpsi0_T
        hQ0_pos hQ0_le_arcQ hQ0_lo hQ0_hi hVb_le_h hK1 S hS
    have hre_sum : ∑ k ∈ E_low, |(I_diff k).re| ≤ ‖∑ k ∈ S_rp, I_diff k‖ + ‖∑ k ∈ S_rn, I_diff k‖ := by
      rw [← Finset.sum_filter_add_sum_filter_not E_low (fun k => 0 ≤ (I_diff k).re)]
      have hp : ∑ k ∈ S_rp, |(I_diff k).re| = (∑ k ∈ S_rp, I_diff k).re := by
        rw [Complex.re_sum]
        exact Finset.sum_congr rfl fun k hk => abs_of_nonneg (Finset.mem_filter.mp hk).2
      have hn : ∑ k ∈ S_rn, |(I_diff k).re| = -(∑ k ∈ S_rn, I_diff k).re := by
        rw [Complex.re_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k hk => abs_of_neg (not_le.mp (Finset.mem_filter.mp hk).2)
      rw [hp, hn]
      exact add_le_add ((le_abs_self _).trans (Complex.abs_re_le_norm _))
        ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
    have him_sum : ∑ k ∈ E_low, |(I_diff k).im| ≤ ‖∑ k ∈ S_ip, I_diff k‖ + ‖∑ k ∈ S_in, I_diff k‖ := by
      rw [← Finset.sum_filter_add_sum_filter_not E_low (fun k => 0 ≤ (I_diff k).im)]
      have hp : ∑ k ∈ S_ip, |(I_diff k).im| = (∑ k ∈ S_ip, I_diff k).im := by
        rw [Complex.im_sum]
        exact Finset.sum_congr rfl fun k hk => abs_of_nonneg (Finset.mem_filter.mp hk).2
      have hn : ∑ k ∈ S_in, |(I_diff k).im| = -(∑ k ∈ S_in, I_diff k).im := by
        rw [Complex.im_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k hk => abs_of_neg (not_le.mp (Finset.mem_filter.mp hk).2)
      rw [hp, hn]
      exact add_le_add ((le_abs_self _).trans (Complex.abs_im_le_norm _))
        ((neg_le_abs _).trans (Complex.abs_im_le_norm _))
    have hnorm_le (w : ℂ) : ‖w‖ ≤ |w.re| + |w.im| := by
      have h1 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have h2 : w.re ^ 2 + w.im ^ 2 ≤ (|w.re| + |w.im|) ^ 2 := by
        nlinarith only [sq_abs w.re, sq_abs w.im, mul_nonneg (abs_nonneg w.re) (abs_nonneg w.im)]
      have h3 := Real.sqrt_le_sqrt (h1.le.trans h2)
      rwa [Real.sqrt_sq (norm_nonneg w), Real.sqrt_sq (add_nonneg (abs_nonneg _) (abs_nonneg _))] at h3
    calc ∑ k ∈ E_low, ‖I_diff k‖
        ≤ ∑ k ∈ E_low, (|(I_diff k).re| + |(I_diff k).im|) := Finset.sum_le_sum fun k _ => hnorm_le (I_diff k)
      _ = (∑ k ∈ E_low, |(I_diff k).re|) + (∑ k ∈ E_low, |(I_diff k).im|) := Finset.sum_add_distrib
      _ ≤ (‖∑ k ∈ S_rp, I_diff k‖ + ‖∑ k ∈ S_rn, I_diff k‖) +
          (‖∑ k ∈ S_ip, I_diff k‖ + ‖∑ k ∈ S_in, I_diff k‖) := add_le_add hre_sum him_sum
      _ ≤ 4 * (C_sub * ((B : ℝ) / (B.totient : ℝ)) * h * T / Lam ^ 2) := by
          have h1 := hsub_bd S_rp ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
          have h2 := hsub_bd S_rn ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
          have h3 := hsub_bd S_ip ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
          have h4 := hsub_bd S_in ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
          linarith
      _ = 4 * C_sub * ((B : ℝ) / (B.totient : ℝ)) * h * T / Lam ^ 2 := by ring
  -- Combine B2b
  have hB2b_le :
      Lam * ∑ k ∈ E_low, |P_sum k - Main k| ≤
      (4 * C_sub + C_err) * ((B : ℝ) / (B.totient : ℝ)) * h * T * E := by
    have hElow_card : (E_low.card : ℝ) ≤ T := by
      have h1 : E_low.card ≤ P / B := by
        calc E_low.card ≤ (Finset.Icc 1 (P / B)).card :=
              Finset.card_le_card ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
          _ = P / B := by rw [Nat.card_Icc]; exact Nat.add_sub_cancel (P / B) 1
      exact (by exact_mod_cast h1 : (E_low.card : ℝ) ≤ ((P / B : ℕ) : ℝ)).trans hK_le_T
    have hsum_abs : ∑ k ∈ E_low, |P_sum k - Main k| ≤
        (4 * C_sub + C_err) * ((B : ℝ) / (B.totient : ℝ)) * h * T / Lam ^ 2 := by
      calc ∑ k ∈ E_low, |P_sum k - Main k|
          = ∑ k ∈ E_low, ‖((P_sum k - Main k : ℝ) : ℂ)‖ := by
              refine Finset.sum_congr rfl fun k _ => ?_; rw [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ∑ k ∈ E_low, (‖I_diff k‖ + ‖((P_sum k - Main k : ℝ) : ℂ) - I_diff k‖) :=
            Finset.sum_le_sum fun k _ => by
              have : ((P_sum k - Main k : ℝ) : ℂ) = I_diff k + (((P_sum k - Main k : ℝ) : ℂ) - I_diff k) := by ring
              conv_lhs => rw [this]
              exact norm_add_le _ _
        _ = (∑ k ∈ E_low, ‖I_diff k‖) + ∑ k ∈ E_low, ‖((P_sum k - Main k : ℝ) : ℂ) - I_diff k‖ :=
            Finset.sum_add_distrib
        _ ≤ 4 * C_sub * ((B : ℝ) / (B.totient : ℝ)) * h * T / Lam ^ 2 +
            (E_low.card : ℝ) * (C_err * ((B : ℝ) / (B.totient : ℝ)) * h / Lam ^ 2) := by
            refine add_le_add hI_diff_sum ?_
            calc ∑ k ∈ E_low, ‖((P_sum k - Main k : ℝ) : ℂ) - I_diff k‖
                ≤ ∑ _k ∈ E_low, (C_err * ((B : ℝ) / (B.totient : ℝ)) * h / Lam ^ 2) := Finset.sum_le_sum hpt_err
              _ = (E_low.card : ℝ) * (C_err * ((B : ℝ) / (B.totient : ℝ)) * h / Lam ^ 2) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * C_sub * ((B : ℝ) / (B.totient : ℝ)) * h * T / Lam ^ 2 +
            T * (C_err * ((B : ℝ) / (B.totient : ℝ)) * h / Lam ^ 2) :=
            (add_le_add) le_rfl (mul_le_mul_of_nonneg_right hElow_card (by positivity))
        _ = (4 * C_sub + C_err) * ((B : ℝ) / (B.totient : ℝ)) * h * T / Lam ^ 2 := by ring
    calc Lam * ∑ k ∈ E_low, |P_sum k - Main k|
        ≤ Lam * ((4 * C_sub + C_err) * ((B : ℝ) / (B.totient : ℝ)) * h * T / Lam ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_abs hLam_pos.le
      _ = (4 * C_sub + C_err) * ((B : ℝ) / (B.totient : ℝ)) * h * T * E := by
          rw [hE_eq]; field_simp [hLam_pos.ne']
  -- Assemble all parts!
  have hoff_total :
      ∑ k ∈ E_even, CentralSelberg.singular k * |P_sum k| ≤
      C_off * ((B : ℝ) / (B.totient : ℝ)) * h * T * E := by
    calc ∑ k ∈ E_even, CentralSelberg.singular k * |P_sum k|
        = (∑ k ∈ E_high, CentralSelberg.singular k * |P_sum k|) +
          (∑ k ∈ E_low, CentralSelberg.singular k * |P_sum k|) := hE_split
      _ ≤ (2 * C_pt * Real.exp 90 + 12 * Real.exp 90) * ((B : ℝ) / (B.totient : ℝ)) * h * T * E +
          (16000 * Real.exp 90 * ((B : ℝ) / (B.totient : ℝ)) * h * T * E +
           (4 * C_sub + C_err) * ((B : ℝ) / (B.totient : ℝ)) * h * T * E) :=
          (add_le_add) hB1_le (hB2_split.trans (add_le_add hB2a_le hB2b_le))
      _ = C_off * ((B : ℝ) / (B.totient : ℝ)) * h * T * E := by dsimp only [C_off]; ring
  have hoff_full :
      2 * ∑ k ∈ E_even, P_sum k * (∑ q ∈ Finset.Icc 1 (Qmax - A * k), wPrime q * wPrime (q + A * k)) ≤
      8 * C_pair * Real.exp 2 * C_off * N * T ^ 2 * uAB A B * E := by
    have h1 := mul_le_mul_of_nonneg_left hoff_red (by norm_num : (0 : ℝ) ≤ 2)
    have h2 : 2 * (4 * C_pair * Real.exp 2 * (N / (B : ℝ)) * ((A : ℝ) / (A.totient : ℝ)) *
        ∑ k ∈ E_even, CentralSelberg.singular k * |P_sum k|) ≤
        2 * (4 * C_pair * Real.exp 2 * (N / (B : ℝ)) * ((A : ℝ) / (A.totient : ℝ)) *
        (C_off * ((B : ℝ) / (B.totient : ℝ)) * h * T * E)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hoff_total (by positivity)) (by norm_num)
    have h3 : 2 * (4 * C_pair * Real.exp 2 * (N / (B : ℝ)) * ((A : ℝ) / (A.totient : ℝ)) *
        (C_off * ((B : ℝ) / (B.totient : ℝ)) * h * T * E)) =
        8 * C_pair * Real.exp 2 * C_off * N * T ^ 2 * uAB A B * E := by
      rw [hu_eq]; dsimp only [T]; ring
    exact h1.trans (h2.trans h3.le)
  calc ∑ n ∈ NSset A B N, (Rw sgn A B P f n) ^ 2
      ≤ _ := hmain.trans (add_le_add hdiag_le hoff_full)
    _ = C_cmp * N * T ^ 2 * uAB A B * E := by dsimp only [C_cmp]; ring

end
end KcDeviationSpcV2
