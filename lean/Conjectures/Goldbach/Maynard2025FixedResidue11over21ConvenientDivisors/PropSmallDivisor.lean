import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PropSmallDivisorPart1
open scoped BigOperators Classical
open Real
namespace Conjectures.Goldbach.Maynard11over21
section PropSmallDivisor
theorem propSmallDivisor_proved : PropSmallDivisorHyp := by
  intro a ha ε A B₀ c₁ c₂ C_SW hε hε_le hA hB₀ hc₁ hc₁₂
  have hc₂ : 0 < c₂ := by linarith only [hc₁, hc₁₂]
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr ha
  obtain ⟨C_tail, hCtail, htail⟩ :=
    rough_moduli_bilinear_tail a ha ((10 : ℝ) / 21) A B₀ c₂ (by norm_num) hA hB₀ hc₂
  have hCN : 1 ≤ 2 / ε := by rw [le_div_iff₀ hε]; linarith only [hε_le]
  obtain ⟨C_exp, C_disp, hCdisp, hgd⟩ :=
    general_dispersion a (ε / 100) (A + 4) (max B₀ 2) (2 / ε) C_SW
      (by positivity) (by positivity) (le_trans hB₀ (le_max_left _ _)) hCN
  obtain ⟨C_sd, hCsd, hsd⟩ := small_divisor_exponential (η := ε / 50) (by positivity)
  obtain ⟨C_l, hCl, hτ_l'⟩ := divisors_rpow_le_rpow (B := 1) (ε := ε / 100) zero_le_one (by positivity)
  have hτ_l : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_l * (n : ℝ) ^ (ε / 100) := fun n hn => by
    simpa using hτ_l' n hn
  obtain ⟨C_a, hCa, hτ_a⟩ :=
    divisors_rpow_le_rpow (B := B₀) (ε := ε / 100) (by linarith only [hB₀]) (by positivity)

  set E_dn : ℝ := (C_exp : ℝ) + 1
  have hEdn_pos : 0 < E_dn := by positivity
  set C_dn : ℝ := 2 * (E_dn / (ε / 4)) ^ E_dn
  have hCdn_pos : 0 < C_dn := by positivity
  set C_M : ℝ := (2 / c₁) * (E_dn / ((11 : ℝ) / 24)) ^ E_dn
  have hCM_pos : 0 < C_M := by positivity
  set E_fin : ℝ := (2 ^ (2 * ⌈max B₀ 2⌉₊) : ℝ) + (A + 4)
  have hEfin_pos : 0 < E_fin := by positivity
  set K_fin : ℝ := C_disp * c₂ *
    Real.sqrt ((max 1 (C_l * 4 ^ (ε / 100))) ^ 4 * (max 1 (C_a * 2 ^ (ε / 100))) ^ 2 *
      C_sd * (a.natAbs : ℝ) ^ (1 + ε / 50) *
      (Real.sqrt (80 / c₁) + (524288 / c₁ ^ 4) ^ ((1 : ℝ) / 4) + 320 / c₁ ^ 2))
  have hKfin_pos : 0 < K_fin := by
    have hKl : 0 < max 1 (C_l * 4 ^ (ε / 100)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hKa : 0 < max 1 (C_a * 2 ^ (ε / 100)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have ha_pos : (0 : ℝ) < (a.natAbs : ℝ) := by linarith only [ha1]
    have hsum_pos : 0 < Real.sqrt (80 / c₁) + (524288 / c₁ ^ 4) ^ ((1 : ℝ) / 4) + 320 / c₁ ^ 2 := by positivity
    positivity
  set C_fin : ℝ := K_fin * (E_fin / (ε / 2)) ^ E_fin
  have hCfin_pos : 0 < C_fin := by positivity
  set X1 : ℝ := max 16 ((10 : ℝ) ^ (1 / (ε / 100)))
  set X2 : ℝ := max 1 ((16 : ℝ) ^ (1 / ε))
  set X3 : ℝ := max 1 (c₂ ^ (1 / ε))
  set X4 : ℝ := max 16 (Real.exp (Real.exp (1 / (ε / 10))))
  set X5 : ℝ := (2 * (a.natAbs : ℝ) + 1) / c₁
  set X6 : ℝ := max 1 ((16 : ℝ) ^ (1 / ((10 : ℝ) / 21)))
  set X7 : ℝ := (2 : ℝ) ^ 8
  set X8 : ℝ := max 1 (C_dn ^ (1 / (ε / 4)))
  set X9 : ℝ := max 1 (C_M ^ (1 / ((11 : ℝ) / 24)))
  set X10 : ℝ := max 1 ((16 / c₁) ^ (1 / ((1 : ℝ) / 4)))
  set X11 : ℝ := max 1 (C_fin ^ (1 / (ε / 2)))
  set X₀ : ℝ := max (max (max (max X1 X2) (max X3 X4)) (max (max X5 X6) (max X7 X8))) (max (max X9 X10) X11)
  have hX₀_ge_X1 : X1 ≤ X₀ := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hX₀_ge_X2 : X2 ≤ X₀ := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hX₀_ge_X3 : X3 ≤ X₀ := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hX₀_ge_X4 : X4 ≤ X₀ := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  have hX₀_ge_X5 : X5 ≤ X₀ := (le_max_left _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hX₀_ge_X6 : X6 ≤ X₀ := (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hX₀_ge_X7 : X7 ≤ X₀ := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hX₀_ge_X8 : X8 ≤ X₀ := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)))
  have hX₀_ge_X9 : X9 ≤ X₀ := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hX₀_ge_X10 : X10 ≤ X₀ := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hX₀_ge_X11 : X11 ≤ X₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hX₀_ge16 : 16 ≤ X₀ := (le_max_left _ _).trans hX₀_ge_X1
  obtain ⟨C_small, hCsmall, hsmall⟩ := bilinearDisc_small_x_bound hX₀_ge16 hA hB₀ hc₂
  set C : ℝ := max C_small (C_tail + 256 * (C_disp * c₂ + 1))
  have hC_pos : 0 < C := lt_of_lt_of_le hCsmall (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro x N M Q₁ Q₂ hx hQ₁ hQ₂ hN hM hN_lb hQQ_lo hQQ_hi hNM_lo hNM_hi hcond1 hcond2 α β hα hβ hα_r hsw
  have hx_pos : 0 < x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_gt1]
  by_cases hx_le : x ≤ X₀
  · have hQQ_x : Q₁ * Q₂ ≤ x :=
      hQQ_hi.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (11 : ℝ) / 21 ≤ 1)).trans_eq (Real.rpow_one x))
    have hsm := hsmall a x N M Q₁ Q₂ α β hx hx_le hQ₁ hQ₂ (by linarith only [hN]) hM hQQ_x hNM_hi hα hβ
    refine hsm.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hx_pos.le) (Real.rpow_nonneg hlogx_pos.le _))
  push Not at hx_le

  have hx_10 : (10 : ℝ) ≤ x ^ (ε / 100) :=
    h5PropSmallDivisor_const_le_rpow_of_ge (by norm_num) (by positivity)
      (max_le (by linarith only [hx]) ((le_max_right _ _).trans (hX₀_ge_X1.trans hx_le.le)))
  have hx_16 : (16 : ℝ) ≤ x ^ ε :=
    h5PropSmallDivisor_const_le_rpow_of_ge (by norm_num) hε (hX₀_ge_X2.trans hx_le.le)
  have hx_c2 : c₂ ≤ x ^ ε :=
    h5PropSmallDivisor_const_le_rpow_of_ge hc₂ hε (hX₀_ge_X3.trans hx_le.le)
  have hx_y0 : y0Param x ≤ x ^ (ε / 10) :=
    h5PropSmallDivisor_y0Param_le_rpow (by positivity) (hX₀_ge_X4.trans hx_le.le)
  have hx_a : 2 * (a.natAbs : ℝ) < c₁ * x := by
    have h1 : (2 * (a.natAbs : ℝ) + 1) / c₁ < x := lt_of_le_of_lt hX₀_ge_X5 hx_le
    have h2 : 2 * (a.natAbs : ℝ) + 1 < x * c₁ := (div_lt_iff₀ hc₁).mp h1
    linarith only [h2]
  have hx_Q1 : (16 : ℝ) ≤ x ^ ((10 : ℝ) / 21) :=
    h5PropSmallDivisor_const_le_rpow_of_ge (by norm_num) (by norm_num) (hX₀_ge_X6.trans hx_le.le)
  have hx_N : (2 : ℝ) ^ 15 ≤ x ^ 2 := by
    have h1 : (2 : ℝ) ^ 8 ≤ x := hX₀_ge_X7.trans hx_le.le
    have h2 : ((2 : ℝ) ^ 8) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
    linarith only [h2, show ((2 : ℝ) ^ 8) ^ 2 = (2 : ℝ) ^ 16 by norm_num,
      show (2 : ℝ) ^ 15 ≤ (2 : ℝ) ^ 16 by norm_num]
  have hlog_Cexp_le : (Real.log x) ^ C_exp ≤ (Real.log x) ^ E_dn := by
    rw [← Real.rpow_natCast (Real.log x) C_exp]
    exact Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (by dsimp only [E_dn]; linarith)
  have hx_DN : 2 * (Real.log x) ^ C_exp ≤ x ^ (ε / 2) := by
    have h1 := h5PropSmallDivisor_log_rpow_le_const_rpow hEdn_pos (by positivity : (0 : ℝ) < ε / 4) x hx1
    have h2 : C_dn ≤ x ^ (ε / 4) := h5PropSmallDivisor_const_le_rpow_of_ge hCdn_pos (by positivity) (hX₀_ge_X8.trans hx_le.le)
    have h3 : 2 * (Real.log x) ^ C_exp ≤ C_dn * x ^ (ε / 4) := by
      have hm := mul_le_mul_of_nonneg_left (hlog_Cexp_le.trans h1) (by norm_num : (0 : ℝ) ≤ 2)
      linarith only [hm, show 2 * ((E_dn / (ε / 4)) ^ E_dn * x ^ (ε / 4)) = C_dn * x ^ (ε / 4) by dsimp only [C_dn]; ring]
    have h4 : C_dn * x ^ (ε / 4) ≤ x ^ (ε / 4) * x ^ (ε / 4) :=
      mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx_pos.le _)
    have h5 : x ^ (ε / 4) * x ^ (ε / 4) = x ^ (ε / 2) := by rw [← Real.rpow_add hx_pos]; congr 1; ring
    exact h3.trans (h4.trans_eq h5)
  have hx_M : (Real.log x) ^ C_exp ≤ (c₁ / 2) * x ^ ((11 : ℝ) / 12) := by
    have h1 := h5PropSmallDivisor_log_rpow_le_const_rpow hEdn_pos (by norm_num : (0 : ℝ) < (11 : ℝ) / 24) x hx1
    have h2 : C_M ≤ x ^ ((11 : ℝ) / 24) := h5PropSmallDivisor_const_le_rpow_of_ge hCM_pos (by norm_num) (hX₀_ge_X9.trans hx_le.le)
    have h3 : (2 / c₁) * (Real.log x) ^ C_exp ≤ C_M * x ^ ((11 : ℝ) / 24) := by
      have hm := mul_le_mul_of_nonneg_left (hlog_Cexp_le.trans h1) (show (0 : ℝ) ≤ 2 / c₁ by positivity)
      refine hm.trans_eq ?_; dsimp only [C_M]; ring
    have h4 : C_M * x ^ ((11 : ℝ) / 24) ≤ x ^ ((11 : ℝ) / 12) := by
      have hm := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx_pos.le ((11 : ℝ) / 24))
      rw [← Real.rpow_add hx_pos] at hm
      exact hm.trans_eq (by congr 1; norm_num)
    have h5 := mul_le_mul_of_nonneg_left (h3.trans h4) (show (0 : ℝ) ≤ c₁ / 2 by positivity)
    refine le_trans (le_of_eq ?_) h5
    field_simp [hc₁.ne']
  have hx_H1 : (8 / c₁) * x ^ (-((1 : ℝ) / 3) + ε / 100) < 1 := by
    have h16 : 16 / c₁ ≤ x ^ ((1 : ℝ) / 4) :=
      h5PropSmallDivisor_const_le_rpow_of_ge (by positivity) (by norm_num : (0 : ℝ) < (1 : ℝ) / 4) (hX₀_ge_X10.trans hx_le.le)
    have h8 : 8 / c₁ < x ^ ((1 : ℝ) / 4) := by
      have hc8 : (0 : ℝ) < 8 / c₁ := by positivity
      linarith only [h16, hc8, show (16 : ℝ) / c₁ = 2 * (8 / c₁) by ring]
    have hexp : x ^ (-((1 : ℝ) / 3) + ε / 100) ≤ x ^ (-((1 : ℝ) / 4)) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε_le])
    have hm := mul_lt_mul_of_pos_right h8 (Real.rpow_pos_of_pos hx_pos (-((1 : ℝ) / 4)))
    rw [← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero] at hm
    exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_lt hm
  have hx_fin : C_disp * c₂ * (Real.log x) ^ (2 ^ (2 * ⌈max B₀ 2⌉₊)) * (Real.log x) ^ (A + 4) *
      Real.sqrt ((max 1 (C_l * 4 ^ (ε / 100))) ^ 4 * (max 1 (C_a * 2 ^ (ε / 100))) ^ 2 *
        C_sd * (a.natAbs : ℝ) ^ (1 + ε / 50) *
        (Real.sqrt (80 / c₁) + (524288 / c₁ ^ 4) ^ ((1 : ℝ) / 4) + 320 / c₁ ^ 2)) ≤ x ^ ε := by
    have h1 := h5PropSmallDivisor_log_rpow_le_const_rpow hEfin_pos (by positivity : (0 : ℝ) < ε / 2) x hx1
    have h2 : C_fin ≤ x ^ (ε / 2) := h5PropSmallDivisor_const_le_rpow_of_ge hCfin_pos (by positivity) (hX₀_ge_X11.trans hx_le.le)
    have hlog_comb : (Real.log x) ^ (2 ^ (2 * ⌈max B₀ 2⌉₊)) * (Real.log x) ^ (A + 4) = (Real.log x) ^ E_fin := by
      dsimp only [E_fin]
      rw [← Real.rpow_natCast (Real.log x) (2 ^ (2 * ⌈max B₀ 2⌉₊)), ← Real.rpow_add hlogx_pos]
      congr 1; push_cast; rfl
    have hlhs_eq : C_disp * c₂ * (Real.log x) ^ (2 ^ (2 * ⌈max B₀ 2⌉₊)) * (Real.log x) ^ (A + 4) *
        Real.sqrt ((max 1 (C_l * 4 ^ (ε / 100))) ^ 4 * (max 1 (C_a * 2 ^ (ε / 100))) ^ 2 *
          C_sd * (a.natAbs : ℝ) ^ (1 + ε / 50) *
          (Real.sqrt (80 / c₁) + (524288 / c₁ ^ 4) ^ ((1 : ℝ) / 4) + 320 / c₁ ^ 2)) =
        K_fin * (Real.log x) ^ E_fin := by
      rw [← hlog_comb]; dsimp only [K_fin]; ring
    rw [hlhs_eq]
    have h3 : K_fin * (Real.log x) ^ E_fin ≤ C_fin * x ^ (ε / 2) := by
      have hm := mul_le_mul_of_nonneg_left h1 hKfin_pos.le
      refine hm.trans_eq ?_; dsimp only [C_fin]; ring
    have h4 : C_fin * x ^ (ε / 2) ≤ x ^ (ε / 2) * x ^ (ε / 2) :=
      mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx_pos.le _)
    have h5 : x ^ (ε / 2) * x ^ (ε / 2) = x ^ ε := by rw [← Real.rpow_add hx_pos]; congr 1; ring
    exact h3.trans (h4.trans_eq h5)

  set Qset₁ := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
  set Qset₂ := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)
  have hsplit :
      (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂, ‖bilinearDisc a (q₁ * q₂) M N α β‖) =
      (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
        if y0Param x ≤ (smoothPart (z0Param x) q₁ : ℝ) ∨ y0Param x ≤ (smoothPart (z0Param x) q₂ : ℝ)
        then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) +
      (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
        if (smoothPart (z0Param x) q₁ : ℝ) < y0Param x ∧ (smoothPart (z0Param x) q₂ : ℝ) < y0Param x
        then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro q₁ _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro q₂ _
    by_cases hcond : y0Param x ≤ (smoothPart (z0Param x) q₁ : ℝ) ∨ y0Param x ≤ (smoothPart (z0Param x) q₂ : ℝ)
    · have hnot : ¬ ((smoothPart (z0Param x) q₁ : ℝ) < y0Param x ∧ (smoothPart (z0Param x) q₂ : ℝ) < y0Param x) := by
        intro h
        rcases hcond with h1 | h2
        · linarith only [h.1, h1]
        · linarith only [h.2, h2]
      rw [ite_eq_left hcond, ite_eq_right hnot, add_zero]
    · have hlt : (smoothPart (z0Param x) q₁ : ℝ) < y0Param x ∧ (smoothPart (z0Param x) q₂ : ℝ) < y0Param x := by
        push Not at hcond; exact hcond
      rw [ite_eq_right hcond, ite_eq_left hlt, zero_add]
  have htail_bd :
      (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
        if y0Param x ≤ (smoothPart (z0Param x) q₁ : ℝ) ∨ y0Param x ≤ (smoothPart (z0Param x) q₂ : ℝ)
        then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
      C_tail * x / (Real.log x) ^ A := by
    have hQQ_10 : Q₁ * Q₂ ≤ x ^ (1 - (10 : ℝ) / 21) := by
      have heq : (1 : ℝ) - 10 / 21 = 11 / 21 := by norm_num
      rw [heq]; exact hQQ_hi
    exact htail x N M Q₁ Q₂ hx hQ₁ hQ₂ (by linarith only [hN]) hM hNM_hi hQQ_10 α β hα hβ

  set K_rng : Finset ℕ := Finset.range (⌊2 * Real.log x⌋₊ + 2)
  set B_set : Finset Bool := Finset.univ
  have hmain_cover := h5PropSmallDivisor_sd_main_shell_cover (a := a) (M := M) (N := N) hx hQ₁ hQ₂ α β
  dsimp only at hmain_cover

  have hper_shell : ∀ k₁ ∈ K_rng, ∀ k₂ ∈ K_rng,
      ∀ bD ∈ B_set, ∀ bU ∈ B_set, ∀ bV ∈ B_set, ∀ bR ∈ B_set,
        (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂, h5PropSmallDivisor_sdShellTerm a x M N Q₁ Q₂ α β k₁ k₂ bD bU bV bR q₁ q₂) ≤
          (C_disp * c₂ + 1) * x / (Real.log x) ^ (A + 4) := by
    intro k₁ _ k₂ _ bD _ bU _ bV _ bR _
    unfold h5PropSmallDivisor_sdShellTerm
    dsimp only
    by_cases hok : (1 : ℝ) / 2 ≤ h5PropSmallDivisor_shellD1 k₁ ∧ (1 : ℝ) / 2 ≤ h5PropSmallDivisor_shellD1 k₂ ∧
        h5PropSmallDivisor_shellD1 k₁ < y0Param x ∧ h5PropSmallDivisor_shellD1 k₂ < y0Param x ∧
        (1 : ℝ) / 2 ≤ h5PropSmallDivisor_shellD (h5PropSmallDivisor_shellD1 k₁) (h5PropSmallDivisor_shellD1 k₂) bD ∧
        (1 : ℝ) / 2 ≤ h5PropSmallDivisor_shellU Q₁ (h5PropSmallDivisor_shellD1 k₁) bU ∧
        (1 : ℝ) / 2 ≤ h5PropSmallDivisor_shellV Q₂ (h5PropSmallDivisor_shellD1 k₂) bV ∧
        (1 : ℝ) / 2 ≤ h5PropSmallDivisor_shellR (h5PropSmallDivisor_shellU Q₁ (h5PropSmallDivisor_shellD1 k₁) bU) (h5PropSmallDivisor_shellV Q₂ (h5PropSmallDivisor_shellD1 k₂) bV) bR
    · simp only [hok]
      obtain ⟨hD₁_ge, hD₂_ge, hD₁_y, hD₂_y, hD_ge, hU_ge, hV_ge, hR_ge⟩ := hok
      have hD_lo : h5PropSmallDivisor_shellD1 k₁ * h5PropSmallDivisor_shellD1 k₂ ≤ h5PropSmallDivisor_shellD (h5PropSmallDivisor_shellD1 k₁) (h5PropSmallDivisor_shellD1 k₂) bD := by
        cases bD <;> simp only [h5PropSmallDivisor_shellD, Bool.false_eq_true, ↓reduceIte] <;> [exact le_rfl; nlinarith only [hD₁_ge, hD₂_ge]]
      have hD_hi : h5PropSmallDivisor_shellD (h5PropSmallDivisor_shellD1 k₁) (h5PropSmallDivisor_shellD1 k₂) bD ≤ 2 * h5PropSmallDivisor_shellD1 k₁ * h5PropSmallDivisor_shellD1 k₂ := by
        cases bD <;> simp only [h5PropSmallDivisor_shellD, Bool.false_eq_true, ↓reduceIte] <;> [nlinarith only [hD₁_ge, hD₂_ge]; exact le_rfl]
      have hU_hi : h5PropSmallDivisor_shellU Q₁ (h5PropSmallDivisor_shellD1 k₁) bU ≤ Q₁ / h5PropSmallDivisor_shellD1 k₁ := by
        cases bU <;> simp only [h5PropSmallDivisor_shellU, Bool.false_eq_true, ↓reduceIte]
        · have hpos : 0 < h5PropSmallDivisor_shellD1 k₁ := by linarith only [hD₁_ge]
          rw [div_le_div_iff₀ (by positivity) hpos]; nlinarith only [hQ₁, hpos]
        · exact le_rfl
      have hV_hi : h5PropSmallDivisor_shellV Q₂ (h5PropSmallDivisor_shellD1 k₂) bV ≤ Q₂ / h5PropSmallDivisor_shellD1 k₂ := by
        cases bV <;> simp only [h5PropSmallDivisor_shellV, Bool.false_eq_true, ↓reduceIte]
        · have hpos : 0 < h5PropSmallDivisor_shellD1 k₂ := by linarith only [hD₂_ge]
          rw [div_le_div_iff₀ (by positivity) hpos]; nlinarith only [hQ₂, hpos]
        · exact le_rfl
      have hR_lo : h5PropSmallDivisor_shellU Q₁ (h5PropSmallDivisor_shellD1 k₁) bU * h5PropSmallDivisor_shellV Q₂ (h5PropSmallDivisor_shellD1 k₂) bV ≤
          h5PropSmallDivisor_shellR (h5PropSmallDivisor_shellU Q₁ (h5PropSmallDivisor_shellD1 k₁) bU) (h5PropSmallDivisor_shellV Q₂ (h5PropSmallDivisor_shellD1 k₂) bV) bR := by
        cases bR <;> simp only [h5PropSmallDivisor_shellR, Bool.false_eq_true, ↓reduceIte] <;> [exact le_rfl; nlinarith only [hU_ge, hV_ge]]
      have hR_hi : h5PropSmallDivisor_shellR (h5PropSmallDivisor_shellU Q₁ (h5PropSmallDivisor_shellD1 k₁) bU) (h5PropSmallDivisor_shellV Q₂ (h5PropSmallDivisor_shellD1 k₂) bV) bR ≤
          2 * h5PropSmallDivisor_shellU Q₁ (h5PropSmallDivisor_shellD1 k₁) bU * h5PropSmallDivisor_shellV Q₂ (h5PropSmallDivisor_shellD1 k₂) bV := by
        cases bR <;> simp only [h5PropSmallDivisor_shellR, Bool.false_eq_true, ↓reduceIte] <;> [nlinarith only [hU_ge, hV_ge]; exact le_rfl]
      exact h5PropSmallDivisor_small_divisor_single_shell ha hε hε_le hB₀ hc₁ hc₁₂ hCdisp hCsd hCl hCa hgd (hsd a ha) hτ_l hτ_a
        hx hQ₁ hQ₂ hN hM hN_lb hQQ_lo hQQ_hi hNM_lo hNM_hi hcond1 hcond2
        hD₁_ge hD₂_ge hD₁_y hD₂_y hD_ge hD_lo hD_hi hU_ge hU_hi hV_ge hV_hi hR_ge hR_lo hR_hi
        hx_10 hx_16 hx_c2 hx_y0 hx_a hx_Q1 hx_N hx_DN hx_M hx_H1 hx_fin hα hβ hα_r hsw
    · simp only [hok, ite_false, Finset.sum_const_zero]
      positivity
  have hmain_bd :
      (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
        if (smoothPart (z0Param x) q₁ : ℝ) < y0Param x ∧ (smoothPart (z0Param x) q₂ : ℝ) < y0Param x
        then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
      256 * (C_disp * c₂ + 1) * x / (Real.log x) ^ A := by
    have hsum_le :
        (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
          if (smoothPart (z0Param x) q₁ : ℝ) < y0Param x ∧ (smoothPart (z0Param x) q₂ : ℝ) < y0Param x
          then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
        ((K_rng.card : ℝ) ^ 2 * 16) * ((C_disp * c₂ + 1) * x / (Real.log x) ^ (A + 4)) := by
      refine hmain_cover.trans ?_
      have h1 := Finset.sum_le_sum fun k₁ hk₁ => Finset.sum_le_sum fun k₂ hk₂ =>
        Finset.sum_le_sum fun bD hbD => Finset.sum_le_sum fun bU hbU =>
          Finset.sum_le_sum fun bV hbV => Finset.sum_le_sum fun bR hbR =>
            hper_shell k₁ hk₁ k₂ hk₂ bD hbD bU hbU bV hbV bR hbR
      refine h1.trans_eq ?_
      simp only [Finset.sum_const, nsmul_eq_mul, B_set, Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat]
      ring
    have hKcard : (K_rng.card : ℝ) ≤ 4 * Real.log x := by
      dsimp only [K_rng]
      rw [Finset.card_range, Nat.cast_add, Nat.cast_ofNat]
      have hfl : (⌊2 * Real.log x⌋₊ : ℝ) ≤ 2 * Real.log x := Nat.floor_le (by positivity)
      linarith only [hfl, hlogx_gt1]
    have hcnt : (K_rng.card : ℝ) ^ 2 * 16 ≤ 256 * (Real.log x) ^ 2 := by
      have hsq : (K_rng.card : ℝ) ^ 2 ≤ (4 * Real.log x) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hKcard 2
      linarith only [hsq, show (4 * Real.log x) ^ 2 * 16 = 256 * (Real.log x) ^ 2 by ring]
    have hlog_div : (Real.log x) ^ 2 / (Real.log x) ^ (A + 4) ≤ 1 / (Real.log x) ^ A := by
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _) (Real.rpow_pos_of_pos hlogx_pos _), one_mul]
      rw [← Real.rpow_natCast (Real.log x) 2, ← Real.rpow_add hlogx_pos]
      exact Real.rpow_le_rpow_of_exponent_le hlogx_gt1.le (by push_cast; linarith)
    refine hsum_le.trans ?_
    have hm1 := mul_le_mul_of_nonneg_right hcnt (show (0 : ℝ) ≤ (C_disp * c₂ + 1) * x / (Real.log x) ^ (A + 4) by positivity)
    refine hm1.trans ?_
    have hre : 256 * (Real.log x) ^ 2 * ((C_disp * c₂ + 1) * x / (Real.log x) ^ (A + 4)) =
        (256 * (C_disp * c₂ + 1) * x) * ((Real.log x) ^ 2 / (Real.log x) ^ (A + 4)) := by ring
    rw [hre]
    exact (mul_le_mul_of_nonneg_left hlog_div (by positivity)).trans_eq (by ring)
  rw [hsplit]
  have htot := add_le_add htail_bd hmain_bd
  have hC_ge : C_tail + 256 * (C_disp * c₂ + 1) ≤ C := le_max_right _ _
  have hsum_eq : C_tail * x / (Real.log x) ^ A + 256 * (C_disp * c₂ + 1) * x / (Real.log x) ^ A =
      (C_tail + 256 * (C_disp * c₂ + 1)) * x / (Real.log x) ^ A := by ring
  exact htot.trans (hsum_eq.trans_le (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC_ge hx_pos.le) (Real.rpow_nonneg hlogx_pos.le _)))

end PropSmallDivisor

end Conjectures.Goldbach.Maynard11over21
