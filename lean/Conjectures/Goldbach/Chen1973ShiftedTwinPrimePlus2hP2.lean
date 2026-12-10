import Mathlib
import Conjectures.Goldbach.Chen1973BinaryGoldbachPrimePlusP2.Remainder
import Conjectures.Goldbach.Chen1973ShiftedTwinPrimePlus2hP2.TwinCore
import Conjectures.Goldbach.Chen1973ShiftedTwinPrimePlus2hP2.TwinSieveDirect
import Conjectures.Goldbach.Chen1973ShiftedTwinPrimePlus2hP2.TwinSieveEval

open scoped BigOperators
open ChenCore ChenTwin2h

theorem Conjectures.Goldbach.Chen1973ShiftedTwinPrimePlus2hP2 : (letI := Classical.propDecidable;
∃ c_tw : ℝ, 0 < c_tw ∧
  ∀ h : ℕ, 1 ≤ h →
    ∃ X₀ : ℝ, 4 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        c_tw *
          (∏ r ∈ (Finset.Icc 3 (2 * h)).filter (fun r : ℕ => r.Prime ∧ (r ∣ h)),
            (((r : ℝ) - 1) / ((r : ℝ) - 2))) *
          X / ((Real.log X) ^ 2) ≤
          ((((Finset.Icc 2 ⌊X⌋₊).filter
              (fun p : ℕ =>
                p.Prime ∧
                ((p + 2 * h).Prime ∨
                 ∃ (q₁ q₂ : ℕ), q₁.Prime ∧ q₂.Prime ∧ q₁ * q₂ = p + 2 * h))).card : ℝ))) := by
  obtain ⟨N₂, hN₂4, hSwitch⟩ := twin_switched_sieve_upper_bound (1 / 200) (by norm_num)
  obtain ⟨N₃, hN₃65, hNonSq⟩ := twin_nonSquarefree_rough_small (1 / 200) (by norm_num)
  obtain ⟨C_tot, hCtot, N_bv, hNbv4, hRemSum⟩ :=
    ChenModOne.total_rem_sum_bound (C₁ := 35) (C₂ := 1) (by norm_num) zero_lt_one
  have hmargin : (41 / 1000 : ℝ) ≤ BjsBridge.realDirectIntegral - BjsBridge.realSwitchIntegral :=
    CoarseAnalyticBridge.real_margin_ge
  let N_log : ℕ := ⌈Real.exp (max 20 C_tot)⌉₊
  refine ⟨ChenCore.twinConst / 300,
    div_pos (lt_of_lt_of_le (by norm_num) ChenCore.twinConst_ge_half) (by norm_num), ?_⟩
  intro h hh
  obtain ⟨N₁, hN₁2h, hDirect⟩ := twin_direct_sieve_lower_bound h (1 / 200) (by norm_num)
  let N_min : ℕ := max (max N₁ N₂) (max (max N₃ N_bv) (max N_log (4 * h)))
  refine ⟨max 4 (3 * (N_min : ℝ)), le_max_left _ _, ?_⟩
  intro X hX
  have hX4 : 4 ≤ X := (le_max_left _ _).trans hX
  have hX_min : 3 * (N_min : ℝ) ≤ X := (le_max_right _ _).trans hX
  have hNmin_4h : 4 * h ≤ N_min :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hNmin_65 : 65536 ≤ N_min :=
    hN₃65.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
  have hflX_ge : 3 * N_min ≤ ⌊X⌋₊ := Nat.le_floor (by exact_mod_cast hX_min)
  have h2h_pos : 0 < 2 * h := by omega
  set q : ℕ := ⌊X⌋₊ / (2 * h) with hq_def
  have hq_ge2 : 2 ≤ q := by
    rw [hq_def, Nat.le_div_iff_mul_le h2h_pos]
    omega
  set k : ℕ := Nat.log 2 q with hk_def
  set N : ℕ := 2 * h * 2 ^ k with hN_def
  have hS : SamePrimes2h N h := samePrimes2h_mul_two_pow h k
  have hN_le_flX : N ≤ ⌊X⌋₊ := by
    have hpow : 2 ^ k ≤ q := Nat.pow_log_le_self 2 (by omega)
    calc N = 2 * h * 2 ^ k := rfl
      _ ≤ 2 * h * q := Nat.mul_le_mul_left (2 * h) hpow
      _ ≤ ⌊X⌋₊ := Nat.mul_div_le ⌊X⌋₊ (2 * h)
  have hflX_lt_2N : ⌊X⌋₊ < 2 * N := by
    have hpow_lt : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    have hq1 : q + 1 ≤ 2 ^ (k + 1) := hpow_lt
    have hdiv_lt : ⌊X⌋₊ < 2 * h * (q + 1) := by
      have h0 : 2 * h * q + ⌊X⌋₊ % (2 * h) = ⌊X⌋₊ := Nat.div_add_mod ⌊X⌋₊ (2 * h)
      have h1 := Nat.mod_lt ⌊X⌋₊ h2h_pos
      rw [mul_add, mul_one]; omega
    have hmul_le : 2 * h * (q + 1) ≤ 2 * N := by
      calc 2 * h * (q + 1) ≤ 2 * h * 2 ^ (k + 1) := Nat.mul_le_mul_left (2 * h) hq1
        _ = 2 * N := by rw [hN_def, pow_succ]; ring
    omega
  have hN_pos : 1 ≤ N := Nat.mul_pos h2h_pos (Nat.pow_pos (by norm_num))
  have hX_lt_3N : X ≤ 3 * (N : ℝ) := by
    have h1 : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
    have h2 : (⌊X⌋₊ : ℝ) + 1 ≤ 2 * (N : ℝ) := by exact_mod_cast hflX_lt_2N
    have h3 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_pos
    linarith
  have hN_ge_min : N_min ≤ N := by
    have h1 : 3 * (N_min : ℝ) ≤ 3 * (N : ℝ) := hX_min.trans hX_lt_3N
    have h2 : (N_min : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast h2
  have hN₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN_ge_min
  have hN₂ : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN_ge_min
  have hN₃ : N₃ ≤ N := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN_ge_min
  have hN_bv : N_bv ≤ N := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))).trans hN_ge_min
  have hN_log : N_log ≤ N := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hN_ge_min
  have h2hN : 2 * h + 4 ≤ N := hN₁2h.trans hN₁
  have hN_posR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  have hN_le_X : (N : ℝ) ≤ X :=
    (by exact_mod_cast hN_le_flX : (N : ℝ) ≤ (⌊X⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
  have hlog : max 20 C_tot ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp (max 20 C_tot)]
    exact Real.log_le_log (Real.exp_pos _) ((Nat.le_ceil _).trans (by exact_mod_cast hN_log))
  have hlog20 : 20 ≤ Real.log (N : ℝ) := (le_max_left 20 C_tot).trans hlog
  have hlog_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlogX_ge : Real.log (N : ℝ) ≤ Real.log X := Real.log_le_log hN_posR hN_le_X
  have hlogX_pos : 0 < Real.log X := lt_of_lt_of_le hlog_pos hlogX_ge
  let R := fun d => (35 : ℝ) * SieveDirect.directRemError N d + 1 * SieveEval.switchRemError N d
  have hrem : R 1 ≤ C_tot * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 := by
    refine le_trans ?_ (hRemSum N hN_bv)
    refine Finset.single_le_sum (f := R) (fun d _ => ?_) ?_
    · exact add_nonneg (mul_nonneg (by norm_num) (SieveDirect.directRemError_nonneg N d))
        (mul_nonneg zero_le_one (SieveEval.switchRemError_nonneg N d))
    · refine Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor ?_⟩
      simpa using Real.one_le_rpow (by exact_mod_cast hN_pos : (1 : ℝ) ≤ (N : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 30)
  have hRle : R 1 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 4 := by
    refine hrem.trans ?_
    have h5 : C_tot ≤ (Real.log (N : ℝ)) ^ 5 :=
      ((le_max_right 20 C_tot).trans hlog).trans (le_self_pow₀ (by linarith) (by norm_num))
    calc C_tot * (N : ℝ) / (Real.log (N : ℝ)) ^ 9
        ≤ (Real.log (N : ℝ)) ^ 5 * (N : ℝ) / (Real.log (N : ℝ)) ^ 9 := by gcongr
      _ = (N : ℝ) / (Real.log (N : ℝ)) ^ 4 := by field_simp [hlog_pos.ne']
  have hpw := twin_pointwise_chen_weight_ineq h2hN
  have hdir := hDirect N hN₁ hS
  have hsw := hSwitch N h hN₂ h2hN hS
  have hnsq := hNonSq N h hN₃ h2hN
  have hms_pos : 0 < mainScale N 1 := SieveDirect.mainScale_pos (by omega) le_rfl
  have hRem_le_ms : (N : ℝ) / (Real.log (N : ℝ)) ^ 4 ≤ (6 / 1000 : ℝ) * mainScale N 1 := by
    have hlogsq : (400 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith only [hlog20]
    have hstep1 : (N : ℝ) / (Real.log (N : ℝ)) ^ 4 ≤ (1 / 400 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
      have hrew : (N : ℝ) / (Real.log (N : ℝ)) ^ 4 =
          ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) * ((Real.log (N : ℝ)) ^ 2)⁻¹ := by
        field_simp [hlog_pos.ne']
      rw [hrew, mul_comm]
      exact mul_le_mul_of_nonneg_right (by rw [one_div]; exact inv_anti₀ (by norm_num) hlogsq) (by positivity)
    have hms_div := SieveDirect.mainScale_ge_div (N := N) (d := 1) (by omega) le_rfl
    simp only [Nat.cast_one, one_mul] at hms_div
    have hms_div' : (1 / 2 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ≤ mainScale N 1 := by
      have hmul_div : (1 / 2 : ℝ) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 =
          (1 / 2 : ℝ) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring
      linarith only [hms_div, hmul_div]
    have hnn : 0 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by positivity
    linarith only [hstep1, hms_div', hnn]
  have hgood_ge : (1 / 100 : ℝ) * mainScale N 1 ≤ (twinGoodCount N h : ℝ) := by
    have hR1 : R 1 = 35 * SieveDirect.directRemError N 1 + SieveEval.switchRemError N 1 := by dsimp [R]; ring
    have hcoef_ge : (26 / 1000 : ℝ) * mainScale N 1 ≤
        (BjsBridge.realDirectIntegral - BjsBridge.realSwitchIntegral - 3 / 200) * mainScale N 1 :=
      mul_le_mul_of_nonneg_right (by linarith only [hmargin]) hms_pos.le
    linarith only [hpw, hdir, hsw, hnsq, hRle, hRem_le_ms, hR1, hcoef_ge]
  have hcard_le : (twinGoodCount N h : ℝ) ≤
      (((@Finset.filter ℕ (fun p : ℕ =>
          p.Prime ∧ ((p + 2 * h).Prime ∨ ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ * q₂ = p + 2 * h))
          (fun _ => Classical.propDecidable _) (Finset.Icc 2 ⌊X⌋₊)).card : ℝ)) := by
    unfold twinGoodCount
    have hsub : ∀ {inst₁ inst₂ : DecidablePred (fun p : ℕ =>
        p.Prime ∧ ((p + 2 * h).Prime ∨ ∃ q₁ q₂ : ℕ, q₁.Prime ∧ q₂.Prime ∧ q₁ * q₂ = p + 2 * h))},
        (@Finset.filter ℕ _ inst₁ (Finset.Icc 2 (N - 2 * h - 1))).card ≤
        (@Finset.filter ℕ _ inst₂ (Finset.Icc 2 ⌊X⌋₊)).card := by
      intro inst₁ inst₂
      refine Finset.card_le_card fun p hp => ?_
      rcases (@Finset.mem_filter ℕ _ inst₁ _ p).mp hp with ⟨hIcc, hpP, hP2⟩
      have hI := Finset.mem_Icc.mp hIcc
      exact (@Finset.mem_filter ℕ _ inst₂ _ p).mpr
        ⟨Finset.mem_Icc.mpr ⟨hI.1, by omega⟩, hpP, hP2⟩
    exact_mod_cast hsub
  have hprod_eq :
      @Finset.filter ℕ (fun r : ℕ => r.Prime ∧ r ∣ h)
        (fun _ => Classical.propDecidable _) (Finset.Icc 3 (2 * h)) =
      N.primeFactors.filter (2 < ·) := by
    rw [hS.odd_primeFactors_eq hN_pos hh]
    ext r; simp
  have hprod_pos : 0 < ∏ r ∈ N.primeFactors.filter (2 < ·), (((r : ℝ) - 1) / ((r : ℝ) - 2)) := by
    refine Finset.prod_pos fun r hr => ?_
    have hr2 : 2 < r := (Finset.mem_filter.mp hr).2
    have hr2R : (2 : ℝ) < (r : ℝ) := by exact_mod_cast hr2
    exact div_pos (by linarith) (by linarith)
  have hscale_cmp : (ChenCore.twinConst / 300) *
        (∏ r ∈ N.primeFactors.filter (2 < ·), (((r : ℝ) - 1) / ((r : ℝ) - 2))) *
        X / (Real.log X) ^ 2 ≤ (1 / 100 : ℝ) * mainScale N 1 := by
    simp only [mainScale, singularFactor, mul_one, Nat.totient_one, Nat.cast_one, one_mul]
    have hX_over : X / (Real.log X) ^ 2 ≤ 3 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      have hsq : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log X) ^ 2 :=
        pow_le_pow_left₀ hlog_pos.le hlogX_ge 2
      exact div_le_div₀ (by linarith) hX_lt_3N (sq_pos_of_pos hlog_pos) hsq
    have hfac_nn : 0 ≤ ChenCore.twinConst *
        (∏ r ∈ N.primeFactors.filter (2 < ·), (((r : ℝ) - 1) / ((r : ℝ) - 2))) :=
      mul_nonneg ChenCore.twinConst_pos.le hprod_pos.le
    calc (ChenCore.twinConst / 300) *
            (∏ r ∈ N.primeFactors.filter (2 < ·), (((r : ℝ) - 1) / ((r : ℝ) - 2))) *
            X / (Real.log X) ^ 2
        = (1 / 300 : ℝ) * (ChenCore.twinConst *
            (∏ r ∈ N.primeFactors.filter (2 < ·), (((r : ℝ) - 1) / ((r : ℝ) - 2)))) *
            (X / (Real.log X) ^ 2) := by ring
      _ ≤ (1 / 300 : ℝ) * (ChenCore.twinConst *
            (∏ r ∈ N.primeFactors.filter (2 < ·), (((r : ℝ) - 1) / ((r : ℝ) - 2)))) *
            (3 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by
            exact mul_le_mul_of_nonneg_left hX_over (by positivity)
      _ = (1 / 100 : ℝ) * (ChenCore.twinConst *
            (∏ r ∈ N.primeFactors.filter (2 < ·), (((r : ℝ) - 1) / ((r : ℝ) - 2))) *
            (N : ℝ) / (Real.log (N : ℝ)) ^ 2) := by ring
  rw [hprod_eq]
  exact hscale_cmp.trans (hgood_ge.trans hcard_le)
