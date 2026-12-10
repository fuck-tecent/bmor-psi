import Mathlib
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.FinalTotal
import Conjectures.Goldbach.GouRatiosLegendreChebyshev.FinalA

namespace GouLegendre

open Complex MeasureTheory

noncomputable section

/-- The half-line integral of the second difference, for one configuration. -/
theorem fs_half_line (hRH : RiemannHypothesis) {e ω CB H₀ CF : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (hω : 0 < ω) (hω2 : ω ≤ 1 / 2) (hCB : 0 ≤ CB)
    (hB : BlockHyp (1 / 2 + e / 100) ω CB H₀ (e / 4))
    (hF : ∀ t : ℝ, ‖Zl (((1 / 2 + e / 100 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ CF * (1 + |t|) ^ (e / 8))
    {n : ℕ} (hn : 16 ≤ n) (hnH : H₀ ≤ (n : ℝ) ^ (2 / 5 : ℝ)) {a₁ b₁ : ℝ}
    (ha : (n : ℝ) ^ 2 / 2 ≤ a₁) (hab : a₁ ≤ b₁) (hba : b₁ - a₁ ≤ 4 * n)
    (hb : b₁ + (n : ℝ) ^ (1 - ω / 3) ≤ 2 * (n : ℝ) ^ 2) :
    ‖∫ t in Set.Ioi (0 : ℝ), d2E (1 / 2 + e / 100) a₁ b₁ ((n : ℝ) ^ (1 - ω / 3)) t‖ ≤
      (n : ℝ) ^ (1 - ω / 3) *
        (48 * CF + 16 / e * (2 * Real.sqrt (10 * CB) + 8 * Real.sqrt (2 * CB)) + 64 * CF) *
        (n : ℝ) ^ (1 - ω / 3 + e / 2) := by
  have hn1 : 1 ≤ n := by omega
  set N : ℝ := (n : ℝ) with hNdef
  have hN16 : (16 : ℝ) ≤ N := by
    rw [hNdef]
    exact_mod_cast hn
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hd : (1 / 2 : ℝ) < 1 / 2 + e / 100 := by linarith
  have hd1 : (1 / 2 + e / 100 : ℝ) < 1 := by linarith
  set Θ : ℝ := N ^ (1 - ω / 3) with hΘdef
  have hΘ0 : 0 < Θ := Real.rpow_pos_of_pos hN0 _
  have ha0 : 0 < a₁ := lt_of_lt_of_le (by positivity) ha
  have hCF : 0 ≤ CF := by
    have h0 := hF 0
    have h1 : (0 : ℝ) ≤ CF * (1 + |(0 : ℝ)|) ^ (e / 8) := le_trans (norm_nonneg _) h0
    simpa using h1
  obtain ⟨hTJ, hT₀lo, hT₀hi⟩ := fs_T0 hn1
  set J : ℕ := Nat.log 2 n with hJdef
  set T₀ : ℝ := N ^ (7 / 5 : ℝ) / 2 ^ J with hT₀def
  have hp25 : (1 : ℝ) ≤ N ^ (2 / 5 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hT₀1 : 1 ≤ T₀ := le_trans hp25 hT₀lo
  have hT₀0 : 0 ≤ T₀ := by linarith
  set f : ℝ → ℂ := d2E (1 / 2 + e / 100) a₁ b₁ Θ with hf
  have hInt : Integrable f := d2E_integrable hRH hd hd1 ha0 hab hΘ0
  have hCont : Continuous f := d2E_continuous hRH hd hd1 ha0 hab hΘ0
  have hTs : (1 : ℝ) ≤ N ^ (7 / 5 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  -- decomposition
  have hsplit1 : (∫ t in Set.Ioi (0 : ℝ), f t) =
      (∫ t in (0 : ℝ)..(T₀ * 2 ^ J), f t) + ∫ t in Set.Ioi (T₀ * 2 ^ J), f t :=
    (intervalIntegral.integral_interval_add_Ioi hInt.integrableOn hInt.integrableOn).symm
  have hsplit2 : (∫ t in (0 : ℝ)..(T₀ * 2 ^ J), f t) =
      (∫ t in (0 : ℝ)..T₀, f t) + ∫ t in T₀..(T₀ * 2 ^ J), f t :=
    (intervalIntegral.integral_add_adjacent_intervals (hCont.intervalIntegrable _ _)
      (hCont.intervalIntegrable _ _)).symm
  -- the three pieces
  have hsmall : ‖∫ t in (0 : ℝ)..T₀, f t‖ ≤ Θ * (48 * CF) * N ^ (1 - ω / 3 + e / 2) := by
    refine (d2E_small_range hRH hd hd1 ha0 hab hΘ0 (by positivity) hF hT₀0).trans ?_
    exact fa_small hN1 he0 he1 hω2 hCF hT₀0 hT₀hi hΘ0.le ha (by linarith) hba
  have hblocks : ‖∫ t in T₀..(T₀ * 2 ^ J), f t‖ ≤
      Θ * (16 / e * (2 * Real.sqrt (10 * CB) + 8 * Real.sqrt (2 * CB))) *
        N ^ (1 - ω / 3 + e / 2) := by
    have h1 := fs_sum_blocks hRH he0 he1 hω hω2 hCB hB hN16 (hnH.trans hT₀lo) hT₀1 hTJ ha hab
      hba hb
    refine h1.trans ?_
    have hJ : (J : ℝ) ≤ 16 / e * N ^ (e / 8) :=
      fa_J hn1 he0 (Nat.pow_log_le_self 2 (by omega))
    have hc0 : 0 ≤ 2 * Real.sqrt (10 * CB) + 8 * Real.sqrt (2 * CB) := by positivity
    have hpow : N ^ (e / 8) * N ^ (1 - ω / 3 + e / 4) ≤ N ^ (1 - ω / 3 + e / 2) := by
      apply rpow_mul_le_of_add_le hN1
      linarith
    have hx0 : 0 ≤ Θ * (2 * Real.sqrt (10 * CB) + 8 * Real.sqrt (2 * CB)) *
        N ^ (1 - ω / 3 + e / 4) := by positivity
    calc (J : ℝ) * (Θ * (2 * Real.sqrt (10 * CB) + 8 * Real.sqrt (2 * CB)) *
          N ^ (1 - ω / 3 + e / 4))
        ≤ (16 / e * N ^ (e / 8)) * (Θ * (2 * Real.sqrt (10 * CB) + 8 * Real.sqrt (2 * CB)) *
          N ^ (1 - ω / 3 + e / 4)) := mul_le_mul_of_nonneg_right hJ hx0
      _ = Θ * (16 / e * (2 * Real.sqrt (10 * CB) + 8 * Real.sqrt (2 * CB))) *
          (N ^ (e / 8) * N ^ (1 - ω / 3 + e / 4)) := by ring
      _ ≤ Θ * (16 / e * (2 * Real.sqrt (10 * CB) + 8 * Real.sqrt (2 * CB))) *
          N ^ (1 - ω / 3 + e / 2) := mul_le_mul_of_nonneg_left hpow (by positivity)
  have htail : ‖∫ t in Set.Ioi (T₀ * 2 ^ J), f t‖ ≤ Θ * (64 * CF) * N ^ (1 - ω / 3 + e / 2) := by
    rw [hTJ]
    refine (d2E_tail hRH hd hd1 ha0 hab hΘ0 (by positivity) (by linarith) hF hTs).trans ?_
    exact fa_tail hN1 he0 he1 hω hω2 hCF (by linarith) hb
  rw [hsplit1, hsplit2]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  have : Θ * (48 * CF + 16 / e * (2 * Real.sqrt (10 * CB) + 8 * Real.sqrt (2 * CB)) + 64 * CF) *
      N ^ (1 - ω / 3 + e / 2) =
      Θ * (48 * CF) * N ^ (1 - ω / 3 + e / 2) +
      Θ * (16 / e * (2 * Real.sqrt (10 * CB) + 8 * Real.sqrt (2 * CB))) *
        N ^ (1 - ω / 3 + e / 2) +
      Θ * (64 * CF) * N ^ (1 - ω / 3 + e / 2) := by ring
  rw [this]
  exact add_le_add (add_le_add hsmall hblocks) htail

/-- Deviation of the second difference of `psi1` from its main term, for one configuration. -/
theorem fs_config (hRH : RiemannHypothesis) {e ω CB H₀ CF : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (hω : 0 < ω) (hω2 : ω ≤ 1 / 2) (hCB : 0 ≤ CB)
    (hB : BlockHyp (1 / 2 + e / 100) ω CB H₀ (e / 4))
    (hF : ∀ t : ℝ, ‖Zl (((1 / 2 + e / 100 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ CF * (1 + |t|) ^ (e / 8))
    {n : ℕ} (hn : 16 ≤ n) (hnH : H₀ ≤ (n : ℝ) ^ (2 / 5 : ℝ)) {a₁ b₁ : ℝ}
    (ha : (n : ℝ) ^ 2 / 2 ≤ a₁) (ha1 : 1 ≤ a₁) (hab : a₁ ≤ b₁) (hba : b₁ - a₁ ≤ 4 * n)
    (hb : b₁ + (n : ℝ) ^ (1 - ω / 3) ≤ 2 * (n : ℝ) ^ 2) :
    |D2psi a₁ b₁ ((n : ℝ) ^ (1 - ω / 3)) - (n : ℝ) ^ (1 - ω / 3) * (b₁ - a₁)| ≤
      (n : ℝ) ^ (1 - ω / 3) *
        (80 + 2 * (48 * CF + 16 / e * (2 * Real.sqrt (10 * CB) + 8 * Real.sqrt (2 * CB)) +
          64 * CF)) * (n : ℝ) ^ (1 - ω / 3 + e / 2) := by
  set N : ℝ := (n : ℝ) with hNdef
  have hN16 : (16 : ℝ) ≤ N := by
    rw [hNdef]
    exact_mod_cast hn
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : 0 < N := by linarith
  have hd : (1 / 2 : ℝ) < 1 / 2 + e / 100 := by linarith
  have hd1 : (1 / 2 + e / 100 : ℝ) < 1 := by linarith
  set Θ : ℝ := N ^ (1 - ω / 3) with hΘdef
  have hΘ0 : 0 < Θ := Real.rpow_pos_of_pos hN0 _
  have ha0 : 0 < a₁ := by linarith
  set K : ℝ := 48 * CF + 16 / e * (2 * Real.sqrt (10 * CB) + 8 * Real.sqrt (2 * CB)) + 64 * CF
    with hK
  have hhalf := fs_half_line hRH he0 he1 hω hω2 hCB hB hF hn hnH ha hab hba hb
  have hsymm := d2E_symm hRH hd hd1 ha0 hab hΘ0
  have hfull : ‖∫ t : ℝ, d2E (1 / 2 + e / 100) a₁ b₁ Θ t‖ ≤
      2 * (Θ * K * N ^ (1 - ω / 3 + e / 2)) := by
    refine hsymm.trans ?_
    exact mul_le_mul_of_nonneg_left hhalf (by norm_num)
  have hT₁ : (1 : ℝ) ≤ N ^ (3 / 4 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hJ : ‖D2J (1 / 2 + e / 100) a₁ b₁ Θ‖ ≤ Θ * 80 * N ^ (1 - ω / 3 + e / 2) := by
    refine (D2J_bound hd hd1 ha0 hab hΘ0 hT₁).trans ?_
    exact fa_D2J hN1 he0 he1 hω hω2 ha (by linarith) hba (by linarith) hb
  have hform := D2psi_formula hRH hd hd1 ha1 hab hΘ0
  have hdiff : ((D2psi a₁ b₁ Θ - Θ * (b₁ - a₁) : ℝ) : ℂ) =
      -D2J (1 / 2 + e / 100) a₁ b₁ Θ -
        (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, d2E (1 / 2 + e / 100) a₁ b₁ Θ t := by
    push_cast
    rw [hform]
    push_cast
    ring
  have hnorm : |D2psi a₁ b₁ Θ - Θ * (b₁ - a₁)| =
      ‖((D2psi a₁ b₁ Θ - Θ * (b₁ - a₁) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, hdiff]
  have hpi : ‖(1 / (2 * Real.pi : ℂ))‖ ≤ 1 := by
    have h1 : (1 / (2 * Real.pi : ℂ)) = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [div_le_one (by positivity)]
    have := Real.pi_gt_three
    linarith
  have hγ : 0 ≤ Θ * K * N ^ (1 - ω / 3 + e / 2) :=
    le_trans (norm_nonneg _) hhalf
  calc ‖-D2J (1 / 2 + e / 100) a₁ b₁ Θ -
        (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, d2E (1 / 2 + e / 100) a₁ b₁ Θ t‖
      ≤ ‖D2J (1 / 2 + e / 100) a₁ b₁ Θ‖ +
        ‖(1 / (2 * Real.pi : ℂ))‖ * ‖∫ t : ℝ, d2E (1 / 2 + e / 100) a₁ b₁ Θ t‖ := by
        refine (norm_sub_le _ _).trans ?_
        rw [norm_neg, norm_mul]
    _ ≤ Θ * 80 * N ^ (1 - ω / 3 + e / 2) + 1 * (2 * (Θ * K * N ^ (1 - ω / 3 + e / 2))) := by
        apply add_le_add hJ
        exact mul_le_mul hpi hfull (norm_nonneg _) (by norm_num)
    _ = Θ * (80 + 2 * K) * N ^ (1 - ω / 3 + e / 2) := by ring

end

end GouLegendre
