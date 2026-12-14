import Conjectures.Goldbach.Maynard2019PrimesMissingDecimalDigit.DecimalTypeIISmoothF10

namespace Maynard2019PrimesMissingDecimalDigit

open scoped BigOperators

section SmoothMajorSingleFreq

private lemma smooth_single_partA {k z₁ N₀ q b D : ℕ}
    (hk : 10 ≤ k) (hq : 1 ≤ q) (hsm : coprime10Part q = 1)
    (hD_pos : 1 ≤ D) (hD_lt_z₁ : D < z₁) (hN₀_pos : 1 ≤ N₀)
    {h : ℤ}
    (hD_le_rpow : (D : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20))
    (hD2_le_rpow : (D : ℝ) ^ 2 ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 10))
    (hG_le : selbergG 10 D ≤ (D : ℝ))
    (hinvG : 1 / selbergG 10 D ≤ 50000 / (k : ℝ))
    (hqR_le : (q : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 100))
    (hHR_le : ((max 1 h.natAbs : ℕ) : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 100))
    (hh_le_rpow : (h.natAbs : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 100))
    (hN₀_lo : ((10 ^ k : ℕ) : ℝ) ^ ((35 : ℝ) / 100) ≤ (N₀ : ℝ))
    (hN₀_hi : (N₀ : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((45 : ℝ) / 100))
    (hk_big : 100000 * (k : ℝ) ^ 4 ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20))
    (I_N : Finset ℕ) (U : ℕ → ℕ)
    (hI_N : ∀ n ∈ I_N, n ∈ Finset.Ico N₀ (2 * N₀) ∧ ∀ p : ℕ, p.Prime → p ∣ n → z₁ ≤ p)
    (hU : ∀ n ∈ I_N, U n ≤ 10 ^ k / N₀)
    {n₁ : ℕ} (hn₁ : n₁ ∈ I_N) :
    ∑ n₂ ∈ I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q]),
      ‖∑ m ∈ Finset.Icc 1 (min (U n₁) (U n₂)),
          (selbergMajorant D m : ℂ) * e (-((((b : ℝ) / (q : ℝ) + (h : ℝ) / ((10 ^ k : ℕ) : ℝ))) * (m : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ))))‖ ≤
    (3 * (10 : ℝ) ^ 11) * ((Nat.log 2 (2 * max 1 h.natAbs) + 3 : ℕ) : ℝ) *
      (((10 ^ k : ℕ) : ℝ) / ((k : ℝ) ^ 2 * ((q * max 1 h.natAbs : ℕ) : ℝ))) := by
  set X_nat : ℕ := 10 ^ k
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  set G : ℝ := selbergG 10 D
  set H : ℕ := max 1 h.natAbs
  set θ : ℝ := (b : ℝ) / (q : ℝ) + (h : ℝ) / X
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hX_nat_pos : 1 ≤ X_nat := Nat.one_le_pow k 10 (by norm_num)
  have hN₀R_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀_pos
  have hH_pos : 1 ≤ H := le_max_left 1 _
  have hG_pos : 0 < G := selbergG_pos hD_pos
  have hh_le_step : (h.natAbs : ℝ) ≤ X ^ ((1 : ℝ) / 100) := hh_le_rpow
  have htermA : ∀ n₂ ∈ I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q]),
      ‖∑ m ∈ Finset.Icc 1 (min (U n₁) (U n₂)),
          (selbergMajorant D m : ℂ) * e (-(θ * (m : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ))))‖ ≤
      (1 / G) * dirichletKernelBound (X_nat / N₀) ((h : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / X) +
        (D : ℝ) ^ 2 * (1 + 2 * Real.pi * (H : ℝ)) := by
    intro n₂ hn₂
    rcases Finset.mem_filter.mp hn₂ with ⟨hn₂I, hmod⟩
    have hdvd_q : (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) := Int.ModEq.dvd (by exact_mod_cast hmod)
    rcases hdvd_q with ⟨t, ht⟩
    -- e(-(θ * m * (n₁ - n₂))) = e(-((h * (n₁ - n₂) / X) * m)) because b/q * (n₁ - n₂) ∈ ℤ!
    set α' : ℝ := (h : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / X
    have heq_sum : ∑ m ∈ Finset.Icc 1 (min (U n₁) (U n₂)),
          (selbergMajorant D m : ℂ) * e (-(θ * (m : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)))) =
        ∑ m ∈ Finset.Icc 1 (min (U n₁) (U n₂)),
          (selbergMajorant D m : ℂ) * e (-α' * (m : ℝ)) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      congr 1
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have htR : (n₁ : ℝ) - (n₂ : ℝ) = (q : ℝ) * (t : ℝ) := by
        have := congrArg (fun z : ℤ => (z : ℝ)) ht; push_cast at this; exact this
      have harg : -(θ * (m : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ))) = -α' * (m : ℝ) + ((-(b : ℤ) * (m : ℤ) * t : ℤ) : ℝ) := by
        dsimp [θ, α']; rw [htR]; push_cast; field_simp [hqpos.ne']; ring
      rw [harg, e_add_int]
    rw [heq_sum]
    have habel := selbergMajorant_exp_sum_le hD_pos (min (U n₁) (U n₂)) α'
    refine habel.trans ?_
    have hker_le : ‖∑ m ∈ Finset.Icc 1 (min (U n₁) (U n₂)), e (-α' * (m : ℝ))‖ ≤
        dirichletKernelBound (X_nat / N₀) α' := by
      by_cases hU1 : 1 ≤ min (U n₁) (U n₂)
      · have hrew : ∑ m ∈ Finset.Icc 1 (min (U n₁) (U n₂)), e (-α' * (m : ℝ)) =
            ∑ m ∈ Finset.Icc 1 (min (U n₁) (U n₂)), e ((m : ℝ) * (-α')) :=
          Finset.sum_congr rfl fun m _ => by congr 1; ring
        rw [hrew]
        have hk1 := norm_sum_e_Icc_le_kernel hU1 (-α')
        rw [Nat.sub_add_cancel hU1] at hk1
        refine hk1.trans ?_
        have hmin_le : min (U n₁) (U n₂) ≤ X_nat / N₀ := (min_le_left _ _).trans (hU n₁ hn₁)
        unfold dirichletKernelBound
        rw [distInt_neg]
        split_ifs
        · exact_mod_cast hmin_le
        · exact min_le_min (by exact_mod_cast hmin_le) le_rfl
      · have h0 : min (U n₁) (U n₂) = 0 := by omega
        rw [h0, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, norm_zero]
        exact dirichletKernelBound_nonneg _ _
    have hαU : |α'| * ((min (U n₁) (U n₂) : ℕ) : ℝ) ≤ (H : ℝ) := by
      have h1 := (hI_N n₁ hn₁).1; have h2 := (hI_N n₂ hn₂I).1
      rcases Finset.mem_Ico.mp h1 with ⟨h1lo, h1hi⟩
      rcases Finset.mem_Ico.mp h2 with ⟨h2lo, h2hi⟩
      have hd_le : |(n₁ : ℝ) - (n₂ : ℝ)| ≤ (N₀ : ℝ) := by
        have h1a : (N₀ : ℝ) ≤ (n₁ : ℝ) := by exact_mod_cast h1lo
        have h1b : (n₁ : ℝ) ≤ 2 * (N₀ : ℝ) := by exact_mod_cast h1hi.le
        have h2a : (N₀ : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast h2lo
        have h2b : (n₂ : ℝ) ≤ 2 * (N₀ : ℝ) := by exact_mod_cast h2hi.le
        rw [abs_le]; constructor <;> linarith
      have hU_le : ((min (U n₁) (U n₂) : ℕ) : ℝ) ≤ X / (N₀ : ℝ) := by
        have hmin : min (U n₁) (U n₂) ≤ X_nat / N₀ := (min_le_left _ _).trans (hU n₁ hn₁)
        have h1' : ((min (U n₁) (U n₂) : ℕ) : ℝ) ≤ ((X_nat / N₀ : ℕ) : ℝ) := by exact_mod_cast hmin
        refine h1'.trans ?_
        rw [le_div_iff₀ hN₀R_pos]; dsimp [X]; exact_mod_cast Nat.div_mul_le_self X_nat N₀
      have hh_abs : |(h : ℝ)| ≤ (H : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast le_max_right 1 h.natAbs
      dsimp [α']
      rw [abs_div, abs_mul, abs_of_pos hXpos]
      calc |(h : ℝ)| * |(n₁ : ℝ) - (n₂ : ℝ)| / X * ((min (U n₁) (U n₂) : ℕ) : ℝ)
          ≤ ((H : ℝ) * (N₀ : ℝ) / X) * (X / (N₀ : ℝ)) :=
            mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul hh_abs hd_le (abs_nonneg _) (by positivity)) hXpos.le)
              hU_le (Nat.cast_nonneg _) (by positivity)
        _ = (H : ℝ) := by field_simp [hXpos.ne', hN₀R_pos.ne']
    have hpart1 : (1 / G) * ‖∑ m ∈ Finset.Icc 1 (min (U n₁) (U n₂)), e (-α' * (m : ℝ))‖ ≤
        (1 / G) * dirichletKernelBound (X_nat / N₀) α' :=
      mul_le_mul_of_nonneg_left hker_le (by positivity)
    have hpart2 : (D : ℝ) ^ 2 * (1 + 2 * Real.pi * |α'| * ((min (U n₁) (U n₂) : ℕ) : ℝ)) ≤
        (D : ℝ) ^ 2 * (1 + 2 * Real.pi * (H : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have hpi : 0 < 2 * Real.pi := by positivity
      have : 2 * Real.pi * (|α'| * ((min (U n₁) (U n₂) : ℕ) : ℝ)) ≤ 2 * Real.pi * (H : ℝ) :=
        mul_le_mul_of_nonneg_left hαU hpi.le
      linarith
    linarith
  have hh_small : 2 * (h.natAbs : ℝ) * (N₀ : ℝ) ≤ X / 2 := by
    have h1 : (h.natAbs : ℝ) ≤ X ^ ((1 : ℝ) / 100) := hh_le_step
    have h2 : 2 * (h.natAbs : ℝ) * (N₀ : ℝ) ≤ 2 * X ^ ((1 : ℝ) / 100) * X ^ ((45 : ℝ) / 100) :=
      mul_le_mul (mul_le_mul_of_nonneg_left h1 (by norm_num)) hN₀_hi (Nat.cast_nonneg _) (by positivity)
    refine h2.trans ?_
    rw [mul_assoc, ← Real.rpow_add hXpos]
    have hX10 : (4 : ℝ) ≤ X ^ ((54 : ℝ) / 100) := by
      have : (4 : ℝ) ≤ X ^ ((1 : ℝ) / 20) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
        nlinarith only [hk_big, hk1]
      exact this.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
    have hmul := mul_le_mul_of_nonneg_right hX10 (Real.rpow_nonneg hXpos.le ((1 : ℝ) / 100 + 45 / 100))
    rw [← Real.rpow_add hXpos] at hmul
    have hpow1 : X ^ ((54 : ℝ) / 100 + ((1 : ℝ) / 100 + 45 / 100)) = X := by
      rw [show (54 : ℝ) / 100 + ((1 : ℝ) / 100 + 45 / 100) = 1 by norm_num, Real.rpow_one]
    rw [hpow1] at hmul
    linarith only [hmul]
  have hD2_le : (D : ℝ) ^ 2 ≤ (N₀ : ℝ) / (2 * ((q * H : ℕ) : ℝ) * G) := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : (D : ℝ) ^ 2 * (2 * ((q * H : ℕ) : ℝ) * G) ≤
        X ^ ((1 : ℝ) / 10) * (2 * (X ^ ((1 : ℝ) / 100) * X ^ ((1 : ℝ) / 100)) * X ^ ((1 : ℝ) / 20)) := by
      refine mul_le_mul hD2_le_rpow ?_ (by positivity) (by positivity)
      refine mul_le_mul ?_ (hG_le.trans hD_le_rpow) hG_pos.le (by positivity)
      push_cast; exact mul_le_mul_of_nonneg_left (mul_le_mul hqR_le hHR_le (by positivity) (by positivity)) (by norm_num)
    refine h1.trans ?_
    have hX2 : (2 : ℝ) ≤ X ^ ((1 : ℝ) / 20) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
      nlinarith only [hk_big, hk1]
    have hpow : 2 * (X ^ ((1 : ℝ) / 100) * X ^ ((1 : ℝ) / 100)) * X ^ ((1 : ℝ) / 20) ≤
        X ^ ((1 : ℝ) / 20) * (X ^ ((1 : ℝ) / 100) * X ^ ((1 : ℝ) / 100)) * X ^ ((1 : ℝ) / 20) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hX2 (by positivity)) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hXpos.le ((1 : ℝ) / 10))
    refine h2.trans ?_
    have hcomb : X ^ ((1 : ℝ) / 10) * (X ^ ((1 : ℝ) / 20) * (X ^ ((1 : ℝ) / 100) * X ^ ((1 : ℝ) / 100)) * X ^ ((1 : ℝ) / 20)) =
        X ^ ((22 : ℝ) / 100) := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
      congr 1; norm_num
    rw [hcomb]
    exact (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans hN₀_lo
  have hdiv_sum := smooth_major_inner_div_le hD_pos hD_lt_z₁ hq hsm hN₀_pos hX_nat_pos
    hh_small I_N hI_N hG_pos hD2_le n₁ hn₁
  -- Main term from hdiv_sum: (1/G) * 64 * (log2(2H)+3) * X / (q*H*G) ≤ 2*10^11 * (log2(2H)+3) * X / (k^2 * q * H)
  have hMain : (1 / G) * ∑ n₂ ∈ I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q]),
        dirichletKernelBound (X_nat / N₀) ((h : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / X) ≤
      (2 * (10 : ℝ) ^ 11) * ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * (X / ((k : ℝ) ^ 2 * ((q * H : ℕ) : ℝ))) := by
    calc (1 / G) * ∑ n₂ ∈ I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q]),
          dirichletKernelBound (X_nat / N₀) ((h : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / X)
        ≤ (1 / G) * (64 * ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * (X / (((q * H : ℕ) : ℝ) * G))) :=
          mul_le_mul_of_nonneg_left hdiv_sum (by positivity)
      _ = 64 * ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * (X / ((q * H : ℕ) : ℝ)) * (1 / G) ^ 2 := by ring
      _ ≤ 64 * ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * (X / ((q * H : ℕ) : ℝ)) * (50000 / (k : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinvG 2) (by positivity)
      _ = 160000000000 * ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * (X / ((k : ℝ) ^ 2 * ((q * H : ℕ) : ℝ))) := by ring
      _ ≤ (2 * (10 : ℝ) ^ 11) * ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * (X / ((k : ℝ) ^ 2 * ((q * H : ℕ) : ℝ))) := by
          have hnn : 0 ≤ ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * (X / ((k : ℝ) ^ 2 * ((q * H : ℕ) : ℝ))) := by positivity
          nlinarith only [hnn]
  -- Error term from D^2 * (1 + 2π H) summed over ≤ N₀ elements: ≤ N₀ * D^2 * (8 * H) ≤ X^(0.56) ≪ X / (k^2 * q * H)
  have hErr : ((I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q])).card : ℝ) * ((D : ℝ) ^ 2 * (1 + 2 * Real.pi * (H : ℝ))) ≤
      (10 : ℝ) ^ 6 * ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * (X / ((k : ℝ) ^ 2 * ((q * H : ℕ) : ℝ))) := by
    have hcard_le_N₀ : ((I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q])).card : ℝ) ≤ (N₀ : ℝ) := by
      have hsub : I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q]) ⊆ Finset.Ico N₀ (2 * N₀) :=
        fun n hn => (hI_N n (Finset.mem_filter.mp hn).1).1
      have hc : (I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q])).card ≤ N₀ := by
        calc (I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q])).card ≤ (Finset.Ico N₀ (2 * N₀)).card := Finset.card_le_card hsub
          _ = N₀ := by rw [Nat.card_Ico]; omega
      exact_mod_cast hc
    have hpi8 : 1 + 2 * Real.pi * (H : ℝ) ≤ 8 * (H : ℝ) := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have hH1 : (1 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_pos
      nlinarith only [hpi, hH1]
    have h1 : ((I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q])).card : ℝ) * ((D : ℝ) ^ 2 * (1 + 2 * Real.pi * (H : ℝ))) ≤
        8 * X ^ ((56 : ℝ) / 100) := by
      calc ((I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q])).card : ℝ) * ((D : ℝ) ^ 2 * (1 + 2 * Real.pi * (H : ℝ)))
          ≤ (N₀ : ℝ) * ((D : ℝ) ^ 2 * (8 * (H : ℝ))) :=
            mul_le_mul hcard_le_N₀ (mul_le_mul_of_nonneg_left hpi8 (sq_nonneg _)) (by positivity) (by positivity)
        _ ≤ X ^ ((45 : ℝ) / 100) * (X ^ ((1 : ℝ) / 10) * (8 * X ^ ((1 : ℝ) / 100))) :=
            mul_le_mul hN₀_hi (mul_le_mul hD2_le_rpow (mul_le_mul_of_nonneg_left hHR_le (by norm_num)) (by positivity) (by positivity))
              (by positivity) (by positivity)
        _ = 8 * (X ^ ((45 : ℝ) / 100) * X ^ ((1 : ℝ) / 10) * X ^ ((1 : ℝ) / 100)) := by ring
        _ = 8 * X ^ ((56 : ℝ) / 100) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 2; norm_num
    refine h1.trans ?_
    have hge3 : (1 : ℝ) ≤ ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ Nat.log 2 (2 * H) + 3 by omega)
    have hX_dom : 8 * X ^ ((56 : ℝ) / 100) ≤ (10 : ℝ) ^ 6 * (X / ((k : ℝ) ^ 2 * ((q * H : ℕ) : ℝ))) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have hk2 : (k : ℝ) ^ 2 ≤ X ^ ((1 : ℝ) / 20) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
        nlinarith only [hk_big, hk1]
      have hprod : 8 * X ^ ((56 : ℝ) / 100) * ((k : ℝ) ^ 2 * ((q * H : ℕ) : ℝ)) ≤
          8 * X ^ ((56 : ℝ) / 100) * (X ^ ((1 : ℝ) / 20) * (X ^ ((1 : ℝ) / 100) * X ^ ((1 : ℝ) / 100))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        push_cast; exact mul_le_mul hk2 (mul_le_mul hqR_le hHR_le (by positivity) (by positivity)) (by positivity) (by positivity)
      refine hprod.trans ?_
      have hcomb : X ^ ((56 : ℝ) / 100) * (X ^ ((1 : ℝ) / 20) * (X ^ ((1 : ℝ) / 100) * X ^ ((1 : ℝ) / 100))) =
          X ^ ((63 : ℝ) / 100) := by
        rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; norm_num
      rw [mul_assoc, hcomb]
      have hleX : X ^ ((63 : ℝ) / 100) ≤ X := by
        calc X ^ ((63 : ℝ) / 100) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
          _ = X := Real.rpow_one X
      linarith
    have hnn : 0 ≤ (10 : ℝ) ^ 6 * (X / ((k : ℝ) ^ 2 * ((q * H : ℕ) : ℝ))) := by positivity
    nlinarith only [hX_dom, hge3, hnn]
  calc ∑ n₂ ∈ I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q]),
          ‖∑ m ∈ Finset.Icc 1 (min (U n₁) (U n₂)),
            (selbergMajorant D m : ℂ) * e (-(θ * (m : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ))))‖
      ≤ ∑ n₂ ∈ I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q]),
          ((1 / G) * dirichletKernelBound (X_nat / N₀) ((h : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / X) +
            (D : ℝ) ^ 2 * (1 + 2 * Real.pi * (H : ℝ))) := Finset.sum_le_sum htermA
    _ = (1 / G) * (∑ n₂ ∈ I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q]),
          dirichletKernelBound (X_nat / N₀) ((h : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / X)) +
        ((I_N.filter (fun n₂ => n₂ ≡ n₁ [MOD q])).card : ℝ) * ((D : ℝ) ^ 2 * (1 + 2 * Real.pi * (H : ℝ))) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 * (10 : ℝ) ^ 11) * ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * (X / ((k : ℝ) ^ 2 * ((q * H : ℕ) : ℝ))) := by
        have hnn : 0 ≤ ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * (X / ((k : ℝ) ^ 2 * ((q * H : ℕ) : ℝ))) := by positivity
        linarith only [hMain, hErr, hnn]

private lemma smooth_single_partB {k z₁ N₀ q b D : ℕ}
    (hk : 10 ≤ k) (hq : 1 ≤ q) (hsm : coprime10Part q = 1) (hcop_bq : Nat.Coprime b q)
    (hD_pos : 1 ≤ D) (hN₀_pos : 1 ≤ N₀)
    {h : ℤ}
    (hD2_le_rpow : (D : ℝ) ^ 2 ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 10))
    (hqR_le : (q : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 100))
    (hHR_le : ((max 1 h.natAbs : ℕ) : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 100))
    (hN₀_lo : ((10 ^ k : ℕ) : ℝ) ^ ((35 : ℝ) / 100) ≤ (N₀ : ℝ))
    (hN₀_hi : (N₀ : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((45 : ℝ) / 100))
    (hk_big : 100000 * (k : ℝ) ^ 4 ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 20))
    (I_N : Finset ℕ) (U : ℕ → ℕ)
    (hI_N : ∀ n ∈ I_N, n ∈ Finset.Ico N₀ (2 * N₀) ∧ ∀ p : ℕ, p.Prime → p ∣ n → z₁ ≤ p)
    {n₁ : ℕ} (hn₁ : n₁ ∈ I_N) :
    ∑ n₂ ∈ I_N.filter (fun n₂ => ¬ n₂ ≡ n₁ [MOD q]),
      ‖∑ m ∈ Finset.Icc 1 (min (U n₁) (U n₂)),
          (selbergMajorant D m : ℂ) * e (-((((b : ℝ) / (q : ℝ) + (h : ℝ) / ((10 ^ k : ℕ) : ℝ))) * (m : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ))))‖ ≤
    (5 * (10 : ℝ) ^ 6) * ((Nat.log 2 (2 * max 1 h.natAbs) + 3 : ℕ) : ℝ) *
      (((10 ^ k : ℕ) : ℝ) / ((k : ℝ) ^ 2 * ((q * max 1 h.natAbs : ℕ) : ℝ))) := by
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  set H : ℕ := max 1 h.natAbs
  set θ : ℝ := (b : ℝ) / (q : ℝ) + (h : ℝ) / X
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have htermB : ∀ n₂ ∈ I_N.filter (fun n₂ => ¬ n₂ ≡ n₁ [MOD q]),
      ‖∑ m ∈ Finset.Icc 1 (min (U n₁) (U n₂)),
          (selbergMajorant D m : ℂ) * e (-(θ * (m : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ))))‖ ≤
      ∑ d₁ ∈ selbergSet 10 D, ∑ d₂ ∈ selbergSet 10 D,
        (1 : ℝ) / distInt (((Nat.lcm d₁ d₂ * b : ℕ) : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (q : ℝ)) := by
    intro n₂ hn₂
    rcases Finset.mem_filter.mp hn₂ with ⟨hn₂I, hnmod⟩
    have hndvd : ¬ ((q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ))) := by
      intro hdvd
      have hmeq : (n₂ : ℤ) ≡ (n₁ : ℤ) [ZMOD (q : ℤ)] := Int.modEq_iff_dvd.mpr hdvd
      exact hnmod (Int.natCast_modEq_iff.mp hmeq)
    have hsmall : (D : ℝ) ^ 2 * |(h : ℝ)| * |(((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)| / X ≤ 1 / (4 * (q : ℝ)) := by
      rw [div_le_div_iff₀ hXpos (by positivity)]
      have hh_abs : |(h : ℝ)| ≤ X ^ ((1 : ℝ) / 100) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact (by exact_mod_cast le_max_right 1 h.natAbs : (h.natAbs : ℝ) ≤ (H : ℝ)).trans hHR_le
      have hd_abs : |(((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)| ≤ (N₀ : ℝ) := by
        have h1 := Finset.mem_Ico.mp (hI_N n₁ hn₁).1
        have h2 := Finset.mem_Ico.mp (hI_N n₂ hn₂I).1
        have : Int.natAbs ((n₁ : ℤ) - (n₂ : ℤ)) ≤ N₀ := by omega
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact_mod_cast this
      have h1 : (D : ℝ) ^ 2 * |(h : ℝ)| * |(((n₁ : ℤ) - (n₂ : ℤ) : ℤ) : ℝ)| * (4 * (q : ℝ)) ≤
          4 * (X ^ ((1 : ℝ) / 10) * X ^ ((1 : ℝ) / 100) * X ^ ((45 : ℝ) / 100) * X ^ ((1 : ℝ) / 100)) := by
        have hm := mul_le_mul (mul_le_mul (mul_le_mul hD2_le_rpow hh_abs (abs_nonneg _) (by positivity))
          (hd_abs.trans hN₀_hi) (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left hqR_le (by norm_num : (0 : ℝ) ≤ 4))
          (by positivity) (by positivity)
        linarith
      refine h1.trans ?_
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
      have h4 : (4 : ℝ) ≤ X ^ ((1 : ℝ) / 20) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
        nlinarith only [hk_big, hk1]
      have h2 : 4 * X ^ ((1 : ℝ) / 10 + 1 / 100 + 45 / 100 + 1 / 100) ≤
          X ^ ((1 : ℝ) / 20) * X ^ ((1 : ℝ) / 10 + 1 / 100 + 45 / 100 + 1 / 100) :=
        mul_le_mul_of_nonneg_right h4 (by positivity)
      rw [← Real.rpow_add hXpos] at h2
      have h3 : X ^ ((1 : ℝ) / 20 + ((1 : ℝ) / 10 + 1 / 100 + 45 / 100 + 1 / 100)) ≤ X := by
        calc X ^ ((1 : ℝ) / 20 + ((1 : ℝ) / 10 + 1 / 100 + 45 / 100 + 1 / 100)) ≤ X ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
          _ = X := Real.rpow_one X
      linarith
    have hnd := selbergMajorant_exp_nondiv_le hD_pos hq hsm hcop_bq (min (U n₁) (U n₂)) hXpos hndvd hsmall
    simpa [θ, Int.cast_sub] using hnd
  -- Swap sum over n₂ inside sum over d₁, d₂ ∈ selbergSet 10 D, and group n₂ by residue r = (n₁ + q - n₂ % q) % q ∈ Ico 1 q
  have hswap :
      ∑ n₂ ∈ I_N.filter (fun n₂ => ¬ n₂ ≡ n₁ [MOD q]),
        ∑ d₁ ∈ selbergSet 10 D, ∑ d₂ ∈ selbergSet 10 D,
          (1 : ℝ) / distInt (((Nat.lcm d₁ d₂ * b : ℕ) : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (q : ℝ)) ≤
      (D : ℝ) ^ 2 * ((3 * (N₀ : ℝ) / (q : ℝ)) * (4 * (q : ℝ) * ((Nat.log 2 q + 2 : ℕ) : ℝ))) := by
    rw [Finset.sum_comm]
    have hcomm2 : ∀ d₁ ∈ selbergSet 10 D,
        ∑ n₂ ∈ I_N.filter (fun n₂ => ¬ n₂ ≡ n₁ [MOD q]), ∑ d₂ ∈ selbergSet 10 D,
          (1 : ℝ) / distInt (((Nat.lcm d₁ d₂ * b : ℕ) : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (q : ℝ)) =
        ∑ d₂ ∈ selbergSet 10 D, ∑ n₂ ∈ I_N.filter (fun n₂ => ¬ n₂ ≡ n₁ [MOD q]),
          (1 : ℝ) / distInt (((Nat.lcm d₁ d₂ * b : ℕ) : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (q : ℝ)) :=
      fun _ _ => Finset.sum_comm
    rw [Finset.sum_congr rfl hcomm2]
    have hpair : ∀ d₁ ∈ selbergSet 10 D, ∀ d₂ ∈ selbergSet 10 D,
        ∑ n₂ ∈ I_N.filter (fun n₂ => ¬ n₂ ≡ n₁ [MOD q]),
          (1 : ℝ) / distInt (((Nat.lcm d₁ d₂ * b : ℕ) : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (q : ℝ)) ≤
        (3 * (N₀ : ℝ) / (q : ℝ)) * (4 * (q : ℝ) * ((Nat.log 2 q + 2 : ℕ) : ℝ)) := by
      intro d₁ hd₁ d₂ hd₂
      set ℓ : ℕ := Nat.lcm d₁ d₂
      have hd₁' := mem_selbergSet.mp hd₁; have hd₂' := mem_selbergSet.mp hd₂
      have hℓ_cop10 : Nat.Coprime ℓ 10 :=
        (hd₁'.2.2.2.mul_left hd₂'.2.2.2).coprime_dvd_left (Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁))
      have hℓb_copq : Nat.Coprime (ℓ * b) q := (coprime_of_coprime_ten_of_smooth10 hq hsm hℓ_cop10).mul_left hcop_bq
      -- Fiber by r = ((n₁ % q) + q - (n₂ % q)) % q ∈ Ico 1 q
      let res : ℕ → ℕ := fun n₂ => (n₁ % q + q - n₂ % q) % q
      have hmaps : ∀ n₂ ∈ I_N.filter (fun n₂ => ¬ n₂ ≡ n₁ [MOD q]), res n₂ ∈ Finset.Ico 1 q := by
        intro n₂ hn₂
        have hnmod := (Finset.mem_filter.mp hn₂).2
        change ¬ n₂ % q = n₁ % q at hnmod
        have hlt1 : n₁ % q < q := Nat.mod_lt n₁ (by omega)
        have hlt2 : n₂ % q < q := Nat.mod_lt n₂ (by omega)
        refine Finset.mem_Ico.mpr ⟨?_, Nat.mod_lt _ (by omega)⟩
        dsimp [res]
        by_cases hle : n₂ % q ≤ n₁ % q
        · have : (n₁ % q + q - n₂ % q) % q = n₁ % q - n₂ % q := by
            rw [show n₁ % q + q - n₂ % q = q + (n₁ % q - n₂ % q) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
          omega
        · have : (n₁ % q + q - n₂ % q) % q = n₁ % q + q - n₂ % q := Nat.mod_eq_of_lt (by omega)
          omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfib_bd : ∀ r ∈ Finset.Ico 1 q,
          ∑ n₂ ∈ (I_N.filter (fun n₂ => ¬ n₂ ≡ n₁ [MOD q])).filter (fun n₂ => res n₂ = r),
            (1 : ℝ) / distInt (((ℓ * b : ℕ) : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (q : ℝ)) ≤
          (3 * (N₀ : ℝ) / (q : ℝ)) * ((1 : ℝ) / distInt (((ℓ * b * r : ℕ) : ℝ) / (q : ℝ))) := by
        intro r hr
        have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
        have hpt : ∀ n₂ ∈ (I_N.filter (fun n₂ => ¬ n₂ ≡ n₁ [MOD q])).filter (fun n₂ => res n₂ = r),
            distInt (((ℓ * b : ℕ) : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (q : ℝ)) =
            distInt (((ℓ * b * r : ℕ) : ℝ) / (q : ℝ)) := by
          intro n₂ hn₂
          have hres : res n₂ = r := (Finset.mem_filter.mp hn₂).2
          have hmodZ : (q : ℤ) ∣ (((n₁ : ℤ) - (n₂ : ℤ)) - (r : ℤ)) := by
            have hr_eq : (r : ℤ) % (q : ℤ) = ((n₁ : ℤ) - (n₂ : ℤ)) % (q : ℤ) := by
              rw [← hres]; dsimp [res]
              have hlt2 : n₂ % q < q := Nat.mod_lt n₂ (by omega)
              have hlt1 : n₁ % q < q := Nat.mod_lt n₁ (by omega)
              rw [Int.emod_emod, Int.ofNat_sub (by omega), Int.natCast_add,
                Int.natCast_emod, Int.natCast_emod]
              have h2 : ((n₁ % q : ℤ) + (q : ℤ) - (n₂ % q : ℤ)) % (q : ℤ) =
                  ((n₁ % q : ℤ) - (n₂ % q : ℤ)) % (q : ℤ) := by
                rw [show (n₁ % q : ℤ) + (q : ℤ) - (n₂ % q : ℤ) = ((n₁ % q : ℤ) - (n₂ % q : ℤ)) + (q : ℤ) by ring,
                  Int.add_emod_right]
              rw [h2, ← Int.sub_emod]
            exact Int.ModEq.dvd hr_eq
          rcases hmodZ with ⟨t, ht⟩
          have htR : (n₁ : ℝ) - (n₂ : ℝ) = (r : ℝ) + (q : ℝ) * (t : ℝ) := by
            have := congrArg (fun z : ℤ => (z : ℝ)) ht; push_cast at this; linarith
          have harg : ((ℓ * b : ℕ) : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (q : ℝ) =
              ((ℓ * b * r : ℕ) : ℝ) / (q : ℝ) + (((ℓ * b : ℕ) : ℤ) * t : ℤ) := by
            rw [htR]; push_cast; field_simp [hqpos.ne']
          rw [harg, distInt_add_int]
        rw [Finset.sum_congr rfl fun n₂ hn₂ => by rw [hpt n₂ hn₂], Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg (by norm_num) (distInt_nonneg _))
        -- Count of n₂ ∈ Ico N₀ (2*N₀) with res n₂ = r is ≤ 3 * N₀ / q
        set target : ℕ := (n₁ % q + q - r) % q
        have hsub : (I_N.filter (fun n₂ => ¬ n₂ ≡ n₁ [MOD q])).filter (fun n₂ => res n₂ = r) ⊆
            (Finset.Icc N₀ (2 * N₀)).filter (fun n₂ => n₂ ≡ target [MOD q]) := by
          intro n₂ hn₂
          rcases Finset.mem_filter.mp hn₂ with ⟨hn₂f, hres⟩
          have hIco := Finset.mem_Ico.mp (hI_N n₂ (Finset.mem_filter.mp hn₂f).1).1
          refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hIco.1, hIco.2.le⟩, ?_⟩
          change n₂ % q = target % q
          rw [show target % q = target by exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))]
          have hrlt : r < q := (Finset.mem_Ico.mp hr).2
          have h1lt : n₁ % q < q := Nat.mod_lt n₁ (by omega)
          have h2lt : n₂ % q < q := Nat.mod_lt n₂ (by omega)
          dsimp [res] at hres; dsimp [target]
          have hmod_n2 : (n₁ % q + q - r) % q = n₂ % q := by
            by_cases hle : n₂ % q ≤ n₁ % q
            · have hr_eq : r = n₁ % q - n₂ % q := by
                rw [← hres, show n₁ % q + q - n₂ % q = q + (n₁ % q - n₂ % q) by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
              rw [hr_eq, show n₁ % q + q - (n₁ % q - n₂ % q) = q + n₂ % q by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt h2lt]
            · have hr_eq : r = n₁ % q + q - n₂ % q := by
                rw [← hres, Nat.mod_eq_of_lt (by omega)]
              rw [hr_eq, show n₁ % q + q - (n₁ % q + q - n₂ % q) = n₂ % q by omega,
                Nat.mod_eq_of_lt h2lt]
          exact hmod_n2.symm
        have hcard_le : (((I_N.filter (fun n₂ => ¬ n₂ ≡ n₁ [MOD q])).filter (fun n₂ => res n₂ = r)).card : ℝ) ≤
            (((Finset.Icc N₀ (2 * N₀)).filter (fun n₂ => n₂ ≡ target [MOD q])).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have happ := (abs_le.mp (card_Icc_modEq_approx hq (show N₀ ≤ 2 * N₀ by omega) target)).2
        have hlen : ((2 * N₀ - N₀ + 1 : ℕ) : ℝ) ≤ 2 * (N₀ : ℝ) := by
          have hnat : 2 * N₀ - N₀ + 1 ≤ 2 * N₀ := by omega
          exact_mod_cast hnat
        have hq_le_N₀ : (q : ℝ) ≤ (N₀ : ℝ) :=
          hqR_le.trans ((Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans hN₀_lo)
        have h1_le : (1 : ℝ) ≤ (N₀ : ℝ) / (q : ℝ) := (one_le_div hqpos).mpr hq_le_N₀
        have hdiv : ((2 * N₀ - N₀ + 1 : ℕ) : ℝ) / (q : ℝ) ≤ 2 * (N₀ : ℝ) / (q : ℝ) :=
          div_le_div_of_nonneg_right hlen hqpos.le
        have h3 : 2 * (N₀ : ℝ) / (q : ℝ) + (N₀ : ℝ) / (q : ℝ) = 3 * (N₀ : ℝ) / (q : ℝ) := by ring
        linarith only [hcard_le, happ, h1_le, hdiv, h3]
      calc ∑ r ∈ Finset.Ico 1 q,
            ∑ n₂ ∈ (I_N.filter (fun n₂ => ¬ n₂ ≡ n₁ [MOD q])).filter (fun n₂ => res n₂ = r),
              (1 : ℝ) / distInt (((ℓ * b : ℕ) : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (q : ℝ))
          ≤ ∑ r ∈ Finset.Ico 1 q, (3 * (N₀ : ℝ) / (q : ℝ)) * ((1 : ℝ) / distInt (((ℓ * b * r : ℕ) : ℝ) / (q : ℝ))) :=
            Finset.sum_le_sum hfib_bd
        _ = (3 * (N₀ : ℝ) / (q : ℝ)) * ∑ r ∈ Finset.Ico 1 q, (1 : ℝ) / distInt (((ℓ * b * r : ℕ) : ℝ) / (q : ℝ)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (3 * (N₀ : ℝ) / (q : ℝ)) * (4 * (q : ℝ) * ((Nat.log 2 q + 2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_distInt_coprime_le hq hℓb_copq) (by positivity)
    have hScard : ((selbergSet 10 D).card : ℝ) ≤ (D : ℝ) := by
      have hsub : selbergSet 10 D ⊆ Finset.Icc 1 D := Finset.filter_subset _ _
      have hc : (selbergSet 10 D).card ≤ D := by
        calc (selbergSet 10 D).card ≤ (Finset.Icc 1 D).card := Finset.card_le_card hsub
          _ = D := by rw [Nat.card_Icc]; omega
      exact_mod_cast hc
    calc ∑ d₁ ∈ selbergSet 10 D, ∑ d₂ ∈ selbergSet 10 D,
          ∑ n₂ ∈ I_N.filter (fun n₂ => ¬ n₂ ≡ n₁ [MOD q]),
            (1 : ℝ) / distInt (((Nat.lcm d₁ d₂ * b : ℕ) : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)) / (q : ℝ))
        ≤ ∑ _d₁ ∈ selbergSet 10 D, ∑ _d₂ ∈ selbergSet 10 D,
            ((3 * (N₀ : ℝ) / (q : ℝ)) * (4 * (q : ℝ) * ((Nat.log 2 q + 2 : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => hpair d₁ hd₁ d₂ hd₂
      _ = ((selbergSet 10 D).card : ℝ) ^ 2 * ((3 * (N₀ : ℝ) / (q : ℝ)) * (4 * (q : ℝ) * ((Nat.log 2 q + 2 : ℕ) : ℝ))) := by
          simp [Finset.sum_const, sq, mul_assoc]
      _ ≤ (D : ℝ) ^ 2 * ((3 * (N₀ : ℝ) / (q : ℝ)) * (4 * (q : ℝ) * ((Nat.log 2 q + 2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hScard 2) (by positivity)
  have hB_dom : (D : ℝ) ^ 2 * ((3 * (N₀ : ℝ) / (q : ℝ)) * (4 * (q : ℝ) * ((Nat.log 2 q + 2 : ℕ) : ℝ))) ≤
      (5 * (10 : ℝ) ^ 6) * ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * (X / ((k : ℝ) ^ 2 * ((q * H : ℕ) : ℝ))) := by
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hsimp : (D : ℝ) ^ 2 * ((3 * (N₀ : ℝ) / (q : ℝ)) * (4 * (q : ℝ) * ((Nat.log 2 q + 2 : ℕ) : ℝ))) =
        12 * (D : ℝ) ^ 2 * (N₀ : ℝ) * ((Nat.log 2 q + 2 : ℕ) : ℝ) := by field_simp [hqpos.ne']; ring
    rw [hsimp]
    have hlogq : ((Nat.log 2 q + 2 : ℕ) : ℝ) ≤ 2 * (q : ℝ) + 2 := by
      have : Nat.log 2 q ≤ q := Nat.log_le_self 2 q
      have hR : (Nat.log 2 q : ℝ) ≤ (q : ℝ) := by exact_mod_cast this
      push_cast; linarith
    have h1 : 12 * (D : ℝ) ^ 2 * (N₀ : ℝ) * ((Nat.log 2 q + 2 : ℕ) : ℝ) ≤ 48 * X ^ ((56 : ℝ) / 100) := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hlogq2 : ((Nat.log 2 q + 2 : ℕ) : ℝ) ≤ 4 * X ^ ((1 : ℝ) / 100) := by linarith
      calc 12 * (D : ℝ) ^ 2 * (N₀ : ℝ) * ((Nat.log 2 q + 2 : ℕ) : ℝ)
          ≤ 12 * X ^ ((1 : ℝ) / 10) * X ^ ((45 : ℝ) / 100) * (4 * X ^ ((1 : ℝ) / 100)) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hD2_le_rpow (by norm_num)) hN₀_hi (Nat.cast_nonneg _) (by positivity))
              hlogq2 (Nat.cast_nonneg _) (by positivity)
        _ = 48 * (X ^ ((1 : ℝ) / 10) * X ^ ((45 : ℝ) / 100) * X ^ ((1 : ℝ) / 100)) := by ring
        _ = 48 * X ^ ((56 : ℝ) / 100) := by
            rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 2; norm_num
    refine h1.trans ?_
    have hge1 : (1 : ℝ) ≤ ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ Nat.log 2 (2 * H) + 3 by omega)
    have hX_dom : 48 * X ^ ((56 : ℝ) / 100) ≤ (5 * (10 : ℝ) ^ 6) * (X / ((k : ℝ) ^ 2 * ((q * H : ℕ) : ℝ))) := by
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      have hk2 : (k : ℝ) ^ 2 ≤ X ^ ((1 : ℝ) / 20) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
        nlinarith only [hk_big, hk1]
      have hprod : 48 * X ^ ((56 : ℝ) / 100) * ((k : ℝ) ^ 2 * ((q * H : ℕ) : ℝ)) ≤
          48 * X ^ ((56 : ℝ) / 100) * (X ^ ((1 : ℝ) / 20) * (X ^ ((1 : ℝ) / 100) * X ^ ((1 : ℝ) / 100))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        push_cast; exact mul_le_mul hk2 (mul_le_mul hqR_le hHR_le (by positivity) (by positivity)) (by positivity) (by positivity)
      refine hprod.trans ?_
      have hcomb : X ^ ((56 : ℝ) / 100) * (X ^ ((1 : ℝ) / 20) * (X ^ ((1 : ℝ) / 100) * X ^ ((1 : ℝ) / 100))) =
          X ^ ((63 : ℝ) / 100) := by
        rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; congr 1; norm_num
      rw [mul_assoc, hcomb]
      have hleX : X ^ ((63 : ℝ) / 100) ≤ X := by
        calc X ^ ((63 : ℝ) / 100) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
          _ = X := Real.rpow_one X
      linarith
    have hnn : 0 ≤ (5 * (10 : ℝ) ^ 6) * (X / ((k : ℝ) ^ 2 * ((q * H : ℕ) : ℝ))) := by positivity
    nlinarith only [hX_dom, hge1, hnn]
  exact ((Finset.sum_le_sum htermB).trans hswap).trans hB_dom

/-- **Single-frequency smooth major-arc bound via Selberg-weighted Cauchy-Schwarz + Abel summation**. -/
theorem smooth_major_single_freq_le {k z₁ N₀ q b Q_maj : ℕ}
    (hk : 10 ≤ k) (hq : 1 ≤ q) (hq_le : q ≤ Q_maj) (hsm : coprime10Part q = 1)
    (hcop_bq : Nat.Coprime b q) {h : ℤ} (hh_le : h.natAbs ≤ Q_maj)
    (hQ_le : (Q_maj : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 100))
    (hz₁ : ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 2500) ≤ (z₁ : ℝ))
    (hN₀_lo : ((10 ^ k : ℕ) : ℝ) ^ ((35 : ℝ) / 100) ≤ (N₀ : ℝ))
    (hN₀_hi : (N₀ : ℝ) ≤ ((10 ^ k : ℕ) : ℝ) ^ ((45 : ℝ) / 100))
    (hk_big_small : 100000 * (k : ℝ) ^ 4 ≤ ((10 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 10000))
    (I_M I_N : Finset ℕ) (U : ℕ → ℕ) (α β : ℕ → ℂ)
    (hI_M : ∀ m ∈ I_M, m ∈ Finset.Icc 1 (10 ^ k / N₀) ∧ ∀ p : ℕ, p.Prime → p ∣ m → z₁ ≤ p)
    (hI_N : ∀ n ∈ I_N, n ∈ Finset.Ico N₀ (2 * N₀) ∧ ∀ p : ℕ, p.Prime → p ∣ n → z₁ ≤ p)
    (hU : ∀ n ∈ I_N, U n ≤ 10 ^ k / N₀)
    (hα : ∀ m ∈ I_M, ‖α m‖ ≤ 1) (hβ : ∀ n ∈ I_N, ‖β n‖ ≤ 1) :
    ‖∑ m ∈ I_M, ∑ n ∈ I_N,
        if m ≤ U n then
          α m * β n * e (-(((b : ℝ) / (q : ℝ) + (h : ℝ) / ((10 ^ k : ℕ) : ℝ)) * ((m * n : ℕ) : ℝ)))
        else 0‖ ≤
      (10 : ℝ) ^ 11 * Real.sqrt ((Nat.log 2 (2 * max 1 h.natAbs) + 3 : ℕ) : ℝ) *
        ((10 ^ k : ℕ) : ℝ) / ((k : ℝ) ^ 2 * Real.sqrt ((q * max 1 h.natAbs : ℕ) : ℝ)) := by
  classical
  set X_nat : ℕ := 10 ^ k
  set X : ℝ := ((10 ^ k : ℕ) : ℝ)
  set D : ℕ := Nat.floor (X ^ ((1 : ℝ) / 5000))
  set G : ℝ := selbergG 10 D
  set H : ℕ := max 1 h.natAbs
  set θ : ℝ := (b : ℝ) / (q : ℝ) + (h : ℝ) / X
  have hXpos : 0 < X := by dsimp [X]; positivity
  have hX1 : 1 ≤ X := by dsimp [X]; exact_mod_cast Nat.one_le_pow k 10 (by norm_num)
  have hX_nat_pos : 1 ≤ X_nat := Nat.one_le_pow k 10 (by norm_num)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hH_pos : 1 ≤ H := le_max_left 1 _
  have hN₀_pos : 1 ≤ N₀ := by
    have : (1 : ℝ) ≤ (N₀ : ℝ) := (Real.one_le_rpow hX1 (by norm_num)).trans hN₀_lo
    exact_mod_cast this
  have hN₀R_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀_pos
  have hk_big : 100000 * (k : ℝ) ^ 4 ≤ X ^ ((1 : ℝ) / 20) :=
    hk_big_small.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  have hD_le_5000 : (D : ℝ) ≤ X ^ ((1 : ℝ) / 5000) := Nat.floor_le (by positivity)
  have hD_le_rpow : (D : ℝ) ≤ X ^ ((1 : ℝ) / 20) :=
    hD_le_5000.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  have hX5000_ge : (100000 : ℝ) ≤ X ^ ((1 : ℝ) / 5000) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
    have h1 : (100000 : ℝ) ≤ X ^ ((1 : ℝ) / 10000) := by nlinarith only [hk_big_small, hk1]
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
  have hD_ge_half : X ^ ((1 : ℝ) / 5000) / 2 ≤ (D : ℝ) := by
    linarith [Nat.lt_floor_add_one (X ^ ((1 : ℝ) / 5000))]
  have hD_ge10 : 10 ≤ D := by
    have : (10 : ℝ) ≤ (D : ℝ) := by linarith
    exact_mod_cast this
  have hD_pos : 1 ≤ D := by omega
  have hD_lt_z₁ : D < z₁ := by
    have h1 : (D : ℝ) < (z₁ : ℝ) := by
      refine hD_le_5000.trans_lt (lt_of_lt_of_le ?_ hz₁)
      have hX_gt1 : 1 < X := by
        dsimp [X]; exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 10 ^ 10) (Nat.pow_le_pow_right (by norm_num) hk))
      exact Real.rpow_lt_rpow_of_exponent_lt hX_gt1 (by norm_num)
    exact_mod_cast h1
  -- Lower bound G = selbergG 10 D ≥ k / 50000 (so 1 / G ≤ 50000 / k)
  have hG_ge : (k : ℝ) / 50000 ≤ G := by
    have hlog := selbergG_ge_log (q := 10) (D := D) (by norm_num) hD_ge10
    refine le_trans ?_ hlog
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    have hD10 : X ^ ((1 : ℝ) / 10000) ≤ (D : ℝ) / 10 := by
      have hX10k_ge20 : (20 : ℝ) ≤ X ^ ((1 : ℝ) / 10000) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
        nlinarith only [hk_big_small, hk1]
      have hmul : 20 * X ^ ((1 : ℝ) / 10000) ≤ X ^ ((1 : ℝ) / 5000) := by
        have heq : X ^ ((1 : ℝ) / 5000) = X ^ ((1 : ℝ) / 10000) * X ^ ((1 : ℝ) / 10000) := by
          rw [← Real.rpow_add hXpos]; congr 1; norm_num
        rw [heq]; exact mul_le_mul_of_nonneg_right hX10k_ge20 (by positivity)
      linarith
    have hlog_ge : ((1 : ℝ) / 10000) * ((k : ℝ) * Real.log 10) ≤ Real.log ((D : ℝ) / 10) := by
      calc ((1 : ℝ) / 10000) * ((k : ℝ) * Real.log 10)
          = Real.log (X ^ ((1 : ℝ) / 10000)) := by
            rw [Real.log_rpow hXpos]; dsimp [X]; rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
        _ ≤ Real.log ((D : ℝ) / 10) := Real.log_le_log (by positivity) hD10
    have hlog10_ge2 : (2 : ℝ) ≤ Real.log 10 := by
      have h1 : Real.exp 2 ≤ 10 := by
        have he3 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
        calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          _ ≤ 3 * 3 := mul_le_mul he3 he3 (Real.exp_pos 1).le (by norm_num)
          _ ≤ 10 := by norm_num
      have := Real.log_le_log (Real.exp_pos 2) h1
      rwa [Real.log_exp] at this
    nlinarith only [hlog_ge, hlog10_ge2, hk_pos]
  have hG_pos : 0 < G := selbergG_pos hD_pos
  have hinvG : 1 / G ≤ 50000 / (k : ℝ) := by
    rw [div_le_div_iff₀ hG_pos hk_pos]; linarith
  have hG_le : G ≤ (D : ℝ) := by
    unfold G selbergG
    calc ∑ r ∈ selbergSet 10 D, (1 : ℝ) / (Nat.totient r : ℝ)
        ≤ ∑ _r ∈ selbergSet 10 D, (1 : ℝ) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr1 := (mem_selbergSet.mp hr).1
          rw [div_le_one (by exact_mod_cast Nat.totient_pos.mpr (by omega))]
          exact_mod_cast Nat.totient_pos.mpr (by omega)
      _ = ((selbergSet 10 D).card : ℝ) := by simp
      _ ≤ (D : ℝ) := by
          have hsub : selbergSet 10 D ⊆ Finset.Icc 1 D := Finset.filter_subset _ _
          have hcard : (selbergSet 10 D).card ≤ D := by
            calc (selbergSet 10 D).card ≤ (Finset.Icc 1 D).card := Finset.card_le_card hsub
              _ = D := by rw [Nat.card_Icc]; omega
          exact_mod_cast hcard
  have hD2_le_rpow : (D : ℝ) ^ 2 ≤ X ^ ((1 : ℝ) / 10) := by
    calc (D : ℝ) ^ 2 ≤ (X ^ ((1 : ℝ) / 20)) ^ (2 : ℕ) := pow_le_pow_left₀ (Nat.cast_nonneg D) hD_le_rpow 2
      _ = X ^ ((1 : ℝ) / 10) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
  have hqR_le : (q : ℝ) ≤ X ^ ((1 : ℝ) / 100) := le_trans (by exact_mod_cast hq_le) hQ_le
  have hHR_le : (H : ℝ) ≤ X ^ ((1 : ℝ) / 100) := by
    dsimp [H]
    rcases le_total 1 h.natAbs with h1 | h1
    · rw [max_eq_right h1]; exact le_trans (by exact_mod_cast hh_le) hQ_le
    · rw [max_eq_left h1]; exact Real.one_le_rpow hX1 (by norm_num)
  -- Bound #I_M ≤ 100000 * X / (N₀ * k) and #I_N ≤ 150000 * N₀ / k
  have hIM_card : (I_M.card : ℝ) ≤ 100000 * X / ((N₀ : ℝ) * (k : ℝ)) := by
    by_cases h1 : 1 ≤ X_nat / N₀
    · have hc := card_rough_Icc_le hD_pos hD_lt_z₁ h1 I_M hI_M
      have hlen : ((X_nat / N₀ - 1 + 1 : ℕ) : ℝ) ≤ X / (N₀ : ℝ) := by
        rw [Nat.sub_add_cancel h1, le_div_iff₀ hN₀R_pos]
        dsimp [X]; exact_mod_cast Nat.div_mul_le_self X_nat N₀
      have hD2_small : (D : ℝ) ^ 2 ≤ 50000 * X / ((N₀ : ℝ) * (k : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have h1' : (D : ℝ) ^ 2 * ((N₀ : ℝ) * (k : ℝ)) ≤ X ^ ((1 : ℝ) / 10) * (X ^ ((45 : ℝ) / 100) * X ^ ((1 : ℝ) / 20)) := by
          refine mul_le_mul hD2_le_rpow (mul_le_mul hN₀_hi ?_ hk_pos.le (by positivity)) (by positivity) (by positivity)
          have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
          nlinarith only [hk_big, hk1, hk_pos]
        refine h1'.trans ?_
        rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
        have hleX : X ^ ((1 : ℝ) / 10 + ((45 : ℝ) / 100 + 1 / 20)) ≤ X := by
          calc X ^ ((1 : ℝ) / 10 + ((45 : ℝ) / 100 + 1 / 20)) ≤ X ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)
            _ = X := Real.rpow_one X
        linarith
      have hmain : ((X_nat / N₀ - 1 + 1 : ℕ) : ℝ) / G ≤ 50000 * X / ((N₀ : ℝ) * (k : ℝ)) := by
        calc ((X_nat / N₀ - 1 + 1 : ℕ) : ℝ) / G ≤ (X / (N₀ : ℝ)) * (1 / G) := by
              rw [mul_one_div]; exact div_le_div_of_nonneg_right hlen hG_pos.le
          _ ≤ (X / (N₀ : ℝ)) * (50000 / (k : ℝ)) := mul_le_mul_of_nonneg_left hinvG (by positivity)
          _ = 50000 * X / ((N₀ : ℝ) * (k : ℝ)) := by ring
      change (I_M.card : ℝ) ≤ ((X_nat / N₀ - 1 + 1 : ℕ) : ℝ) / G + (D : ℝ) ^ 2 at hc
      have h100k : 50000 * X / ((N₀ : ℝ) * (k : ℝ)) + 50000 * X / ((N₀ : ℝ) * (k : ℝ)) = 100000 * X / ((N₀ : ℝ) * (k : ℝ)) := by ring
      linarith only [hc, hmain, hD2_small, h100k]
    · have hemp : I_M = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro m hm
        have := Finset.mem_Icc.mp (hI_M m hm).1; omega
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
  have hIN_card : (I_N.card : ℝ) ≤ 150000 * (N₀ : ℝ) / (k : ℝ) := by
    have hc := card_rough_Icc_le hD_pos hD_lt_z₁ (show N₀ ≤ 2 * N₀ by omega) I_N
      (fun n hn => ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp (hI_N n hn).1).1,
        (Finset.mem_Ico.mp (hI_N n hn).1).2.le⟩, (hI_N n hn).2⟩)
    have hlen : ((2 * N₀ - N₀ + 1 : ℕ) : ℝ) ≤ 2 * (N₀ : ℝ) := by
      have hnat : 2 * N₀ - N₀ + 1 ≤ 2 * N₀ := by omega
      exact_mod_cast hnat
    have hmain : ((2 * N₀ - N₀ + 1 : ℕ) : ℝ) / G ≤ 100000 * (N₀ : ℝ) / (k : ℝ) := by
      calc ((2 * N₀ - N₀ + 1 : ℕ) : ℝ) / G ≤ (2 * (N₀ : ℝ)) * (1 / G) := by
            rw [mul_one_div]; exact div_le_div_of_nonneg_right hlen hG_pos.le
        _ ≤ (2 * (N₀ : ℝ)) * (50000 / (k : ℝ)) := mul_le_mul_of_nonneg_left hinvG (by positivity)
        _ = 100000 * (N₀ : ℝ) / (k : ℝ) := by ring
    have hD2_small : (D : ℝ) ^ 2 ≤ 50000 * (N₀ : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      have hk_le : (k : ℝ) ≤ X ^ ((1 : ℝ) / 20) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ k by omega))
        nlinarith only [hk_big, hk1, hk_pos]
      have h1 : (D : ℝ) ^ 2 * (k : ℝ) ≤ X ^ ((1 : ℝ) / 10) * X ^ ((1 : ℝ) / 20) :=
        mul_le_mul hD2_le_rpow hk_le hk_pos.le (by positivity)
      rw [← Real.rpow_add hXpos] at h1
      have h2 : X ^ ((1 : ℝ) / 10 + 1 / 20) ≤ (N₀ : ℝ) :=
        (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num)).trans hN₀_lo
      linarith
    change (I_N.card : ℝ) ≤ ((2 * N₀ - N₀ + 1 : ℕ) : ℝ) / G + (D : ℝ) ^ 2 at hc
    have h150k : 100000 * (N₀ : ℝ) / (k : ℝ) + 50000 * (N₀ : ℝ) / (k : ℝ) = 150000 * (N₀ : ℝ) / (k : ℝ) := by ring
    linarith only [hc, hmain, hD2_small, h150k]
  -- Weighted Cauchy-Schwarz on m ∈ I_M with selbergMajorant D m (= 1 on I_M, ≥ 0 on Icc 1 (X_nat / N₀))
  let inner : ℕ → ℂ := fun m =>
    ∑ n ∈ I_N, if m ≤ U n then β n * e (-(θ * ((m * n : ℕ) : ℝ))) else 0
  have hCS :
      ‖∑ m ∈ I_M, ∑ n ∈ I_N, if m ≤ U n then α m * β n * e (-(θ * ((m * n : ℕ) : ℝ))) else 0‖ ^ 2 ≤
      (I_M.card : ℝ) * ∑ m ∈ Finset.Icc 1 (X_nat / N₀), selbergMajorant D m * ‖inner m‖ ^ 2 := by
    have hpull : ∑ m ∈ I_M, ∑ n ∈ I_N, (if m ≤ U n then α m * β n * e (-(θ * ((m * n : ℕ) : ℝ))) else 0) =
        ∑ m ∈ I_M, α m * inner m := by
      refine Finset.sum_congr rfl fun m _ => ?_
      dsimp [inner]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
    rw [hpull]
    have h1 : ‖∑ m ∈ I_M, α m * inner m‖ ≤ ∑ m ∈ I_M, ‖inner m‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
      rw [norm_mul]
      exact (mul_le_mul_of_nonneg_right (hα m hm) (norm_nonneg _)).trans_eq (one_mul _)
    have h2 : (∑ m ∈ I_M, ‖inner m‖) ^ 2 ≤ (I_M.card : ℝ) * ∑ m ∈ I_M, ‖inner m‖ ^ 2 := by
      simpa using sq_sum_le_card_mul_sum_sq (s := I_M) (f := fun m => ‖inner m‖)
    have h3 : ∑ m ∈ I_M, ‖inner m‖ ^ 2 ≤
        ∑ m ∈ Finset.Icc 1 (X_nat / N₀), selbergMajorant D m * ‖inner m‖ ^ 2 := by
      have hsub : I_M ⊆ Finset.Icc 1 (X_nat / N₀) := fun m hm => (hI_M m hm).1
      calc ∑ m ∈ I_M, ‖inner m‖ ^ 2
          = ∑ m ∈ I_M, selbergMajorant D m * ‖inner m‖ ^ 2 :=
            Finset.sum_congr rfl fun m hm => by rw [selbergMajorant_eq_one_of_rough hD_pos hD_lt_z₁ (hI_M m hm).2, one_mul]
        _ ≤ ∑ m ∈ Finset.Icc 1 (X_nat / N₀), selbergMajorant D m * ‖inner m‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => mul_nonneg (selbergMajorant_nonneg D m) (sq_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (h2.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)))
  -- Expand ∑ m ∈ Icc 1 (X_nat / N₀), ν_D(m) * ‖inner m‖^2 into double sum over n₁, n₂ ∈ I_N
  have hexpand_sq :
      ∑ m ∈ Finset.Icc 1 (X_nat / N₀), selbergMajorant D m * ‖inner m‖ ^ 2 ≤
      ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
        ‖∑ m ∈ Finset.Icc 1 (min (U n₁) (U n₂)),
            (selbergMajorant D m : ℂ) * e (-(θ * (m : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ))))‖ := by
    have hC : ((∑ m ∈ Finset.Icc 1 (X_nat / N₀), selbergMajorant D m * ‖inner m‖ ^ 2 : ℝ) : ℂ) =
        ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
          β n₁ * starRingEnd ℂ (β n₂) *
            ∑ m ∈ Finset.Icc 1 (min (U n₁) (U n₂)),
              (selbergMajorant D m : ℂ) * e (-(θ * (m : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)))) := by
      push_cast
      have hterm : ∀ m ∈ Finset.Icc 1 (X_nat / N₀),
          (selbergMajorant D m : ℂ) * ((‖inner m‖ : ℂ) ^ 2) =
          ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
            if m ≤ min (U n₁) (U n₂) then
              β n₁ * starRingEnd ℂ (β n₂) * ((selbergMajorant D m : ℂ) * e (-(θ * (m : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)))))
            else 0 := by
        intro m _
        rw [show ((‖inner m‖ : ℂ) ^ 2) = inner m * starRingEnd ℂ (inner m) by
          rw [mul_comm, Complex.conj_mul', sq]]
        dsimp [inner]
        rw [map_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n₂ _ => ?_
        by_cases h1 : m ≤ U n₁ <;> by_cases h2 : m ≤ U n₂
        · have hmin : m ≤ min (U n₁) (U n₂) := le_min h1 h2
          simp only [h1, h2, hmin, ↓reduceIte, map_mul]
          have hconj_e : starRingEnd ℂ (e (-(θ * ((m * n₂ : ℕ) : ℝ)))) = e (θ * ((m * n₂ : ℕ) : ℝ)) := by
            unfold e; rw [← Complex.exp_conj]; congr 1; simp [Complex.conj_I, map_ofNat]
          rw [hconj_e]
          have he_mul : e (-(θ * ((m * n₁ : ℕ) : ℝ))) * e (θ * ((m * n₂ : ℕ) : ℝ)) =
              e (-(θ * (m : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)))) := by
            rw [← e_add]; congr 1; push_cast; ring
          calc (selbergMajorant D m : ℂ) * (β n₁ * e (-(θ * ((m * n₁ : ℕ) : ℝ))) *
                (starRingEnd ℂ (β n₂) * e (θ * ((m * n₂ : ℕ) : ℝ))))
              = β n₁ * starRingEnd ℂ (β n₂) *
                ((selbergMajorant D m : ℂ) * (e (-(θ * ((m * n₁ : ℕ) : ℝ))) * e (θ * ((m * n₂ : ℕ) : ℝ)))) := by ring
            _ = β n₁ * starRingEnd ℂ (β n₂) *
                ((selbergMajorant D m : ℂ) * e (-(θ * (m : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ))))) := by rw [he_mul]
        · have hmin : ¬ m ≤ min (U n₁) (U n₂) := fun hm => h2 (hm.trans (min_le_right _ _))
          simp [h1, h2, hmin]
        · have hmin : ¬ m ≤ min (U n₁) (U n₂) := fun hm => h1 (hm.trans (min_le_left _ _))
          simp [h1, h2, hmin]
        · have hmin : ¬ m ≤ min (U n₁) (U n₂) := fun hm => h1 (hm.trans (min_le_left _ _))
          simp [h1, h2, hmin]
      calc ∑ m ∈ Finset.Icc 1 (X_nat / N₀), (selbergMajorant D m : ℂ) * (‖inner m‖ : ℂ) ^ 2
          = ∑ m ∈ Finset.Icc 1 (X_nat / N₀), ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
              if m ≤ min (U n₁) (U n₂) then
                β n₁ * starRingEnd ℂ (β n₂) * ((selbergMajorant D m : ℂ) * e (-(θ * (m : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)))))
              else 0 := Finset.sum_congr rfl hterm
        _ = ∑ n₁ ∈ I_N, ∑ m ∈ Finset.Icc 1 (X_nat / N₀), ∑ n₂ ∈ I_N,
              if m ≤ min (U n₁) (U n₂) then
                β n₁ * starRingEnd ℂ (β n₂) * ((selbergMajorant D m : ℂ) * e (-(θ * (m : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)))))
              else 0 := Finset.sum_comm
        _ = ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N, ∑ m ∈ Finset.Icc 1 (X_nat / N₀),
              if m ≤ min (U n₁) (U n₂) then
                β n₁ * starRingEnd ℂ (β n₂) * ((selbergMajorant D m : ℂ) * e (-(θ * (m : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)))))
              else 0 := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
              β n₁ * starRingEnd ℂ (β n₂) *
                ∑ m ∈ Finset.Icc 1 (min (U n₁) (U n₂)),
                  (selbergMajorant D m : ℂ) * e (-(θ * (m : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ)))) := by
            refine Finset.sum_congr rfl fun n₁ hn₁ => Finset.sum_congr rfl fun n₂ hn₂ => ?_
            rw [← Finset.sum_filter, ← Finset.mul_sum]
            congr 1; congr 1
            have hmin_le : min (U n₁) (U n₂) ≤ X_nat / N₀ := (min_le_left _ _).trans (hU n₁ hn₁)
            ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    have hnn : 0 ≤ ∑ m ∈ Finset.Icc 1 (X_nat / N₀), selbergMajorant D m * ‖inner m‖ ^ 2 :=
      Finset.sum_nonneg fun m _ => mul_nonneg (selbergMajorant_nonneg D m) (sq_nonneg _)
    calc ∑ m ∈ Finset.Icc 1 (X_nat / N₀), selbergMajorant D m * ‖inner m‖ ^ 2
        = ‖((∑ m ∈ Finset.Icc 1 (X_nat / N₀), selbergMajorant D m * ‖inner m‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      _ = ‖∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
            β n₁ * starRingEnd ℂ (β n₂) *
              ∑ m ∈ Finset.Icc 1 (min (U n₁) (U n₂)),
                (selbergMajorant D m : ℂ) * e (-(θ * (m : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ))))‖ := by rw [hC]
      _ ≤ ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
            ‖β n₁ * starRingEnd ℂ (β n₂) *
              ∑ m ∈ Finset.Icc 1 (min (U n₁) (U n₂)),
                (selbergMajorant D m : ℂ) * e (-(θ * (m : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ))))‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
            ‖∑ m ∈ Finset.Icc 1 (min (U n₁) (U n₂)),
              (selbergMajorant D m : ℂ) * e (-(θ * (m : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ))))‖ := by
          refine Finset.sum_le_sum fun n₁ hn₁ => Finset.sum_le_sum fun n₂ hn₂ => ?_
          rw [norm_mul, norm_mul, RCLike.norm_conj]
          have h12 : ‖β n₁‖ * ‖β n₂‖ ≤ 1 :=
            (mul_le_mul (hβ n₁ hn₁) (hβ n₂ hn₂) (norm_nonneg _) (by norm_num)).trans_eq (one_mul 1)
          exact (mul_le_mul_of_nonneg_right h12 (norm_nonneg _)).trans_eq (one_mul _)
  -- Bound the inner n₂-sum for each fixed n₁ ∈ I_N by splitting into n₂ ≡ n₁ [MOD q] and n₂ ≢ n₁ [MOD q]
  have hinner_n₁ : ∀ n₁ ∈ I_N,
      ∑ n₂ ∈ I_N, ‖∑ m ∈ Finset.Icc 1 (min (U n₁) (U n₂)),
          (selbergMajorant D m : ℂ) * e (-(θ * (m : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ))))‖ ≤
        (4 * (10 : ℝ) ^ 11) * ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * (X / ((k : ℝ) ^ 2 * ((q * H : ℕ) : ℝ))) := by
    intro n₁ hn₁
    rw [← Finset.sum_filter_add_sum_filter_not I_N (fun n₂ => n₂ ≡ n₁ [MOD q])]
    -- Part A: n₂ ≡ n₁ [MOD q] via selbergMajorant_exp_sum_le + smooth_major_inner_div_le
    have hPartA := smooth_single_partA (b := b) hk hq hsm hD_pos hD_lt_z₁ hN₀_pos
      hD_le_rpow hD2_le_rpow hG_le hinvG hqR_le hHR_le (le_trans (by exact_mod_cast hh_le) hQ_le)
      hN₀_lo hN₀_hi hk_big I_N U hI_N hU hn₁
    have hPartB := smooth_single_partB hk hq hsm hcop_bq hD_pos hN₀_pos
      hD2_le_rpow hqR_le hHR_le hN₀_lo hN₀_hi hk_big I_N U hI_N hn₁
    have hnn : 0 ≤ ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * (X / ((k : ℝ) ^ 2 * ((q * H : ℕ) : ℝ))) := by positivity
    linarith only [hPartA, hPartB, hnn]
  -- Combine Cauchy-Schwarz + #I_M + #I_N + hinner_n₁ and take square root!
  have hsq_final :
      ‖∑ m ∈ I_M, ∑ n ∈ I_N,
          if m ≤ U n then α m * β n * e (-(θ * ((m * n : ℕ) : ℝ))) else 0‖ ^ 2 ≤
      ((10 : ℝ) ^ 11 * Real.sqrt ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) *
        X / ((k : ℝ) ^ 2 * Real.sqrt ((q * H : ℕ) : ℝ))) ^ 2 := by
    have hdbl : ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
          ‖∑ m ∈ Finset.Icc 1 (min (U n₁) (U n₂)),
            (selbergMajorant D m : ℂ) * e (-(θ * (m : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ))))‖ ≤
        (I_N.card : ℝ) * ((4 * (10 : ℝ) ^ 11) * ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * (X / ((k : ℝ) ^ 2 * ((q * H : ℕ) : ℝ)))) := by
      calc ∑ n₁ ∈ I_N, ∑ n₂ ∈ I_N,
            ‖∑ m ∈ Finset.Icc 1 (min (U n₁) (U n₂)),
              (selbergMajorant D m : ℂ) * e (-(θ * (m : ℝ) * ((n₁ : ℝ) - (n₂ : ℝ))))‖
          ≤ ∑ _n₁ ∈ I_N, ((4 * (10 : ℝ) ^ 11) * ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * (X / ((k : ℝ) ^ 2 * ((q * H : ℕ) : ℝ)))) :=
            Finset.sum_le_sum hinner_n₁
        _ = (I_N.card : ℝ) * ((4 * (10 : ℝ) ^ 11) * ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * (X / ((k : ℝ) ^ 2 * ((q * H : ℕ) : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hmul : (I_M.card : ℝ) * (I_N.card : ℝ) ≤ (15 * (10 : ℝ) ^ 9) * X / (k : ℝ) ^ 2 := by
      calc (I_M.card : ℝ) * (I_N.card : ℝ)
          ≤ (100000 * X / ((N₀ : ℝ) * (k : ℝ))) * (150000 * (N₀ : ℝ) / (k : ℝ)) :=
            mul_le_mul hIM_card hIN_card (Nat.cast_nonneg _) (by positivity)
        _ = (15 * (10 : ℝ) ^ 9) * X / (k : ℝ) ^ 2 := by field_simp [hN₀R_pos.ne', hk_pos.ne']; ring
    have hstep := hCS.trans (mul_le_mul_of_nonneg_left (hexpand_sq.trans hdbl) (Nat.cast_nonneg _))
    refine hstep.trans ?_
    have hrew_rhs : ((10 : ℝ) ^ 11 * Real.sqrt ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) *
          X / ((k : ℝ) ^ 2 * Real.sqrt ((q * H : ℕ) : ℝ))) ^ 2 =
        (10 : ℝ) ^ 22 * ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * X ^ 2 / ((k : ℝ) ^ 4 * ((q * H : ℕ) : ℝ)) := by
      rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
      ring
    rw [hrew_rhs]
    calc (I_M.card : ℝ) * ((I_N.card : ℝ) *
            ((4 * (10 : ℝ) ^ 11) * ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * (X / ((k : ℝ) ^ 2 * ((q * H : ℕ) : ℝ)))))
        = ((I_M.card : ℝ) * (I_N.card : ℝ)) *
            ((4 * (10 : ℝ) ^ 11) * ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * (X / ((k : ℝ) ^ 2 * ((q * H : ℕ) : ℝ)))) := by ring
      _ ≤ ((15 * (10 : ℝ) ^ 9) * X / (k : ℝ) ^ 2) *
            ((4 * (10 : ℝ) ^ 11) * ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * (X / ((k : ℝ) ^ 2 * ((q * H : ℕ) : ℝ)))) :=
          mul_le_mul_of_nonneg_right hmul (by positivity)
      _ = (6 * (10 : ℝ) ^ 21) * ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * X ^ 2 / ((k : ℝ) ^ 4 * ((q * H : ℕ) : ℝ)) := by ring
      _ ≤ (10 : ℝ) ^ 22 * ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * X ^ 2 / ((k : ℝ) ^ 4 * ((q * H : ℕ) : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have hnn : 0 ≤ ((Nat.log 2 (2 * H) + 3 : ℕ) : ℝ) * X ^ 2 := by positivity
          nlinarith only [hnn]
  have hsqrt := Real.sqrt_le_sqrt hsq_final
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at hsqrt

end SmoothMajorSingleFreq


end Maynard2019PrimesMissingDecimalDigit
