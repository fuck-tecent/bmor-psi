import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionCleanDiagFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersion2DPoissonFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionS2PoissonSumFI

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

/-!
# Friedlander-Iwaniec 1998: Off-Diagonal S2 Dispersion Main Error Bound

Proves the pinned asymptotic error bound `bonf_offdiag_S2_main_error_bound` for the off-diagonal
`S2` dispersion sum by aggregating the non-asymptotic fixed-`Q_bad` bound
`subPairS2_offdiag_fixed_Qbad_bound` over all Bonferroni subsets `S ∈ bonfSubsets (P0Clean x) (rBonf x)`
and all bad-prime sets `B_set ∈ bonfSubsets (P0Clean x) (3 * rBonf x)`.
-/

/-! ### Section 1: Elementary Asymptotic Dominance Helpers -/

private lemma s2_log_pow_le_rpow {α : ℝ} (hα : 0 < α) (A : ℕ) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → (Real.log x) ^ A ≤ x ^ α := by
  by_cases hA : A = 0
  · subst hA
    refine ⟨16, le_rfl, fun x hx => ?_⟩
    rw [pow_zero]
    exact Real.one_le_rpow (by linarith) hα.le
  · have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA
    let β : ℝ := α / (2 * (A : ℝ))
    have hβ_pos : 0 < β := by positivity
    let C : ℝ := (1 / β) ^ A
    have hC_pos : 0 < C := by positivity
    let X₀ : ℝ := max 16 (C ^ (2 / α))
    refine ⟨X₀, le_max_left _ _, fun x hx => ?_⟩
    have hx16 : (16 : ℝ) ≤ x := (le_max_left _ _).trans hx
    have hx_pos : 0 < x := by linarith
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hlog_le : Real.log x ≤ (1 / β) * x ^ β := by
      have hexp : β * Real.log x ≤ Real.exp (β * Real.log x) := by
        linarith [Real.add_one_le_exp (β * Real.log x)]
      have hrp : Real.exp (β * Real.log x) = x ^ β := by
        rw [Real.rpow_def_of_pos hx_pos, mul_comm]
      rw [hrp] at hexp
      have hdiv := (le_div_iff₀' hβ_pos).mpr hexp
      simpa [div_eq_mul_inv, mul_comm, one_div] using hdiv
    have hpow : (Real.log x) ^ A ≤ C * x ^ (α / 2) := by
      calc (Real.log x) ^ A ≤ ((1 / β) * x ^ β) ^ A := pow_le_pow_left₀ hlog_nn hlog_le A
        _ = C * (x ^ β) ^ A := by rw [mul_pow]
        _ = C * x ^ (α / 2) := by
            rw [← Real.rpow_natCast (x ^ β) A, ← Real.rpow_mul hx_pos.le]
            congr 2; dsimp only [β]; field_simp [hA_pos.ne']
    have hC_le : C ≤ x ^ (α / 2) := by
      have hxC : C ^ (2 / α) ≤ x := (le_max_right _ _).trans hx
      have h1 : (C ^ (2 / α)) ^ (α / 2) ≤ x ^ (α / 2) :=
        Real.rpow_le_rpow (by positivity) hxC (by positivity)
      rw [← Real.rpow_mul hC_pos.le] at h1
      have hexp : (2 / α) * (α / 2) = 1 := by field_simp [hα.ne']
      rwa [hexp, Real.rpow_one] at h1
    calc (Real.log x) ^ A ≤ C * x ^ (α / 2) := hpow
      _ ≤ x ^ (α / 2) * x ^ (α / 2) := mul_le_mul_of_nonneg_right hC_le (by positivity)
      _ = x ^ α := by rw [← Real.rpow_add hx_pos]; congr 1; ring

private lemma s2_const_mul_log_pow_le_rpow {C α : ℝ} (hC : 0 < C) (hα : 0 < α) (A : ℕ) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → C * (Real.log x) ^ A ≤ x ^ α := by
  obtain ⟨X₁, hX1, hlog⟩ := s2_log_pow_le_rpow (α := α / 2) (by positivity) A
  refine ⟨max X₁ (C ^ (2 / α)), hX1.trans (le_max_left _ _), fun x hx => ?_⟩
  have hx1 : X₁ ≤ x := (le_max_left _ _).trans hx
  have hx_pos : 0 < x := by linarith
  have hC_le : C ≤ x ^ (α / 2) := by
    have hxC : C ^ (2 / α) ≤ x := (le_max_right _ _).trans hx
    have h1 : (C ^ (2 / α)) ^ (α / 2) ≤ x ^ (α / 2) :=
      Real.rpow_le_rpow (by positivity) hxC (by positivity)
    rw [← Real.rpow_mul hC.le] at h1
    have hexp : (2 / α) * (α / 2) = 1 := by field_simp [hα.ne']
    rwa [hexp, Real.rpow_one] at h1
  calc C * (Real.log x) ^ A ≤ x ^ (α / 2) * x ^ (α / 2) :=
        mul_le_mul hC_le (hlog x hx1) (pow_nonneg (Real.log_nonneg (by linarith)) A) (by positivity)
    _ = x ^ α := by rw [← Real.rpow_add hx_pos]; congr 1; ring

private lemma s2_bonf_factor_le_rpow {α : ℝ} (hα : 0 < α) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x →
      ((rBonf x + 1 : ℕ) : ℝ) * ((3 * rBonf x + 1 : ℕ) : ℝ) *
        ((P0Clean x : ℝ) ^ (40 * rBonf x)) ≤ x ^ α := by
  obtain ⟨X₁, hX1, hpoly⟩ := s2_const_mul_log_pow_le_rpow (C := 2 * 10 ^ 5) (α := α / 2)
    (by norm_num) (by positivity) 2
  let M_log : ℝ := (16 * 808000 / (α / 2)) ^ 2 + 1
  let X₀ : ℝ := max X₁ (max (Real.exp (Real.exp 1)) (Real.exp M_log))
  refine ⟨X₀, hX1.trans (le_max_left _ _), fun x hx => ?_⟩
  have hx1 : X₁ ≤ x := (le_max_left _ _).trans hx
  have hxee : Real.exp (Real.exp 1) ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hxeM : Real.exp M_log ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxee
  have hlogx_ge_e : Real.exp 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hxee
    rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hlogx_ge_e
  have hlogx_ge1 : (1 : ℝ) ≤ Real.log x := by
    have : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have hll_ge1 : (1 : ℝ) ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos 1) hlogx_ge_e
    rwa [Real.log_exp] at this
  have hll_le_l : Real.log (Real.log x) ≤ Real.log x :=
    (Real.log_le_sub_one_of_pos hlogx_pos).trans (by linarith)
  have hr_le : (rBonf x : ℝ) ≤ 202 * Real.log (Real.log x) := by
    unfold rBonf
    have hceil : (⌈100 * Real.log (Real.log x)⌉₊ : ℝ) ≤ 100 * Real.log (Real.log x) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    push_cast
    linarith
  have hpart1 : ((rBonf x + 1 : ℕ) : ℝ) * ((3 * rBonf x + 1 : ℕ) : ℝ) ≤ x ^ (α / 2) := by
    have h1 : ((rBonf x + 1 : ℕ) : ℝ) ≤ 203 * Real.log x := by push_cast; linarith
    have h2 : ((3 * rBonf x + 1 : ℕ) : ℝ) ≤ 607 * Real.log x := by push_cast; linarith
    calc ((rBonf x + 1 : ℕ) : ℝ) * ((3 * rBonf x + 1 : ℕ) : ℝ)
        ≤ (203 * Real.log x) * (607 * Real.log x) := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ (2 * 10 ^ 5) * (Real.log x) ^ 2 := by
          have hnn : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _
          have hconst : (203 * 607 : ℝ) ≤ 2 * 10 ^ 5 := by norm_num
          have hmul := mul_le_mul_of_nonneg_right hconst hnn
          have hL : (203 * Real.log x) * (607 * Real.log x) = (203 * 607 : ℝ) * (Real.log x) ^ 2 := by ring
          rw [hL]; exact hmul
      _ ≤ x ^ (α / 2) := hpoly x hx1
  have hpart2 : (P0Clean x : ℝ) ^ (40 * rBonf x) ≤ x ^ (α / 2) := by
    have hP0_le : (P0Clean x : ℝ) ≤ (Real.log x) ^ 100 := by
      unfold P0Clean
      calc (⌊((Real.log x) ^ 10) ^ 10⌋₊ : ℝ) ≤ ((Real.log x) ^ 10) ^ 10 := Nat.floor_le (by positivity)
        _ = (Real.log x) ^ 100 := by rw [← pow_mul]
    have hpow_le : (P0Clean x : ℝ) ^ (40 * rBonf x) ≤
        Real.exp ((4000 * (rBonf x : ℝ)) * Real.log (Real.log x)) := by
      calc (P0Clean x : ℝ) ^ (40 * rBonf x)
          ≤ ((Real.log x) ^ 100) ^ (40 * rBonf x) := pow_le_pow_left₀ (Nat.cast_nonneg _) hP0_le _
        _ = (Real.log x) ^ (4000 * rBonf x) := by rw [← pow_mul]; congr 1; ring
        _ = Real.exp (((4000 * rBonf x : ℕ) : ℝ) * Real.log (Real.log x)) := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlogx_pos, mul_comm]
        _ = Real.exp ((4000 * (rBonf x : ℝ)) * Real.log (Real.log x)) := by push_cast; rfl
    have hll_rpow : Real.log (Real.log x) ≤ 4 * (Real.log x) ^ ((1 : ℝ) / 4) := by
      have hexp : ((1 : ℝ) / 4) * Real.log (Real.log x) ≤ Real.exp (((1 : ℝ) / 4) * Real.log (Real.log x)) := by
        linarith [Real.add_one_le_exp (((1 : ℝ) / 4) * Real.log (Real.log x))]
      have hrp : Real.exp (((1 : ℝ) / 4) * Real.log (Real.log x)) = (Real.log x) ^ ((1 : ℝ) / 4) := by
        rw [Real.rpow_def_of_pos hlogx_pos, mul_comm]
      rw [hrp] at hexp
      linarith
    have hll_sq : (Real.log (Real.log x)) ^ 2 ≤ 16 * Real.sqrt (Real.log x) := by
      calc (Real.log (Real.log x)) ^ 2 ≤ (4 * (Real.log x) ^ ((1 : ℝ) / 4)) ^ 2 :=
            pow_le_pow_left₀ (by linarith) hll_rpow 2
        _ = 16 * ((Real.log x) ^ ((1 : ℝ) / 4)) ^ 2 := by ring
        _ = 16 * Real.sqrt (Real.log x) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hlogx_pos.le]; norm_num
    have hsqrt_le : 16 * 808000 / (α / 2) ≤ Real.sqrt (Real.log x) := by
      have hlogx_geM : M_log ≤ Real.log x := by
        have := Real.log_le_log (Real.exp_pos _) hxeM
        rwa [Real.log_exp] at this
      have hsq : (16 * 808000 / (α / 2)) ^ 2 ≤ Real.log x := by dsimp only [M_log] at hlogx_geM; linarith
      calc 16 * 808000 / (α / 2) = Real.sqrt ((16 * 808000 / (α / 2)) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ Real.sqrt (Real.log x) := Real.sqrt_le_sqrt hsq
    have hexp_le : (4000 * (rBonf x : ℝ)) * Real.log (Real.log x) ≤ (α / 2) * Real.log x := by
      have h1 : (4000 * (rBonf x : ℝ)) * Real.log (Real.log x) ≤ 808000 * (Real.log (Real.log x)) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hr_le (show 0 ≤ Real.log (Real.log x) by linarith)
        have hrew : 4000 * (202 * Real.log (Real.log x) * Real.log (Real.log x)) =
            808000 * (Real.log (Real.log x)) ^ 2 := by ring
        linarith
      have h2 : 808000 * (Real.log (Real.log x)) ^ 2 ≤ (16 * 808000) * Real.sqrt (Real.log x) := by
        have hmul := mul_le_mul_of_nonneg_left hll_sq (by norm_num : (0 : ℝ) ≤ 808000)
        linarith
      have h3 : (16 * 808000) * Real.sqrt (Real.log x) ≤ (α / 2) * Real.log x := by
        have hmul := mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg (Real.log x))
        rw [Real.mul_self_sqrt hlogx_pos.le] at hmul
        have hmul2 := mul_le_mul_of_nonneg_left hmul (show 0 < α / 2 by positivity).le
        have hcancel : (α / 2) * (16 * 808000 / (α / 2) * Real.sqrt (Real.log x)) =
            (16 * 808000) * Real.sqrt (Real.log x) := by field_simp [(show α / 2 ≠ 0 by positivity)]
        linarith
      linarith
    calc (P0Clean x : ℝ) ^ (40 * rBonf x)
        ≤ Real.exp ((4000 * (rBonf x : ℝ)) * Real.log (Real.log x)) := hpow_le
      _ ≤ Real.exp ((α / 2) * Real.log x) := Real.exp_le_exp.mpr hexp_le
      _ = x ^ (α / 2) := by rw [Real.rpow_def_of_pos hx_pos, mul_comm]
  calc ((rBonf x + 1 : ℕ) : ℝ) * ((3 * rBonf x + 1 : ℕ) : ℝ) * ((P0Clean x : ℝ) ^ (40 * rBonf x))
      ≤ x ^ (α / 2) * x ^ (α / 2) := mul_le_mul hpart1 hpart2 (by positivity) (by positivity)
    _ = x ^ α := by rw [← Real.rpow_add hx_pos]; congr 1; ring

private lemma s2_four_pow_cutoff_pow16_le_rpow {α : ℝ} (hα : 0 < α) :
    ∃ X₀ : ℝ, 16 ≤ X₀ ∧ ∀ x : ℝ, X₀ ≤ x → ∀ k : ℕ, k ≤ twoAdicCutoffK x →
      ((4 ^ k : ℝ) ^ 16) ≤ x ^ α := by
  obtain ⟨X₁, hX1, hlog⟩ := s2_const_mul_log_pow_le_rpow (C := (4 : ℝ) ^ 16) (α := α)
    (by positivity) hα 768
  refine ⟨max X₁ (Real.exp (Real.exp 1)), hX1.trans (le_max_left _ _), fun x hx k hk => ?_⟩
  have hx1 : X₁ ≤ x := (le_max_left _ _).trans hx
  have hxee : Real.exp (Real.exp 1) ≤ x := (le_max_right _ _).trans hx
  have hlogx_ge_e : Real.exp 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos _) hxee
    rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hlogx_ge_e
  have hll_nn : 0 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos 1) hlogx_ge_e
    rw [Real.log_exp] at this; linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_le : (k : ℝ) ≤ 24 * Real.log (Real.log x) / Real.log 2 + 1 := by
    have hk1 : (k : ℝ) ≤ (twoAdicCutoffK x : ℝ) := by exact_mod_cast hk
    have hceil : (twoAdicCutoffK x : ℝ) ≤ 24 * Real.log (Real.log x) / Real.log 2 + 1 := by
      unfold twoAdicCutoffK
      exact (Nat.ceil_lt_add_one (by positivity)).le
    linarith
  have h4k_le : (4 ^ k : ℝ) ≤ 4 * (Real.log x) ^ 48 := by
    have h4eq : (4 ^ k : ℝ) = Real.exp ((2 * (k : ℝ)) * Real.log 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← Real.rpow_natCast,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      push_cast; congr 1; ring
    have hexp_le : (2 * (k : ℝ)) * Real.log 2 ≤ 48 * Real.log (Real.log x) + 2 * Real.log 2 := by
      have hmul := mul_le_mul_of_nonneg_right hk_le hlog2_pos.le
      have hcancel : (24 * Real.log (Real.log x) / Real.log 2 + 1) * Real.log 2 =
          24 * Real.log (Real.log x) + Real.log 2 := by field_simp [hlog2_pos.ne']
      linarith
    calc (4 ^ k : ℝ) = Real.exp ((2 * (k : ℝ)) * Real.log 2) := h4eq
      _ ≤ Real.exp (48 * Real.log (Real.log x) + 2 * Real.log 2) := Real.exp_le_exp.mpr hexp_le
      _ = Real.exp (48 * Real.log (Real.log x)) * Real.exp (2 * Real.log 2) := Real.exp_add _ _
      _ = (Real.log x) ^ 48 * 4 := by
          have h1 : Real.exp (48 * Real.log (Real.log x)) = (Real.log x) ^ 48 := by
            rw [← Real.rpow_natCast, Real.rpow_def_of_pos hlogx_pos, mul_comm]; push_cast; rfl
          have h2 : Real.exp (2 * Real.log 2) = 4 := by
            calc Real.exp (2 * Real.log 2) = Real.exp (Real.log 2 + Real.log 2) := by congr 1; ring
              _ = Real.exp (Real.log 2) * Real.exp (Real.log 2) := Real.exp_add _ _
              _ = 2 * 2 := by rw [Real.exp_log (by norm_num)]
              _ = 4 := by norm_num
          rw [h1, h2]
      _ = 4 * (Real.log x) ^ 48 := by ring
  calc (4 ^ k : ℝ) ^ 16 ≤ (4 * (Real.log x) ^ 48) ^ 16 := pow_le_pow_left₀ (by positivity) h4k_le 16
    _ = (4 : ℝ) ^ 16 * (Real.log x) ^ 768 := by rw [mul_pow, ← pow_mul]
    _ ≤ x ^ α := hlog x hx1

/-! ### Section 2: Main Pinned Theorem `bonf_offdiag_S2_main_error_bound` -/

set_option maxHeartbeats 800000 in
theorem bonf_offdiag_S2_main_error_bound :
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 40 →
      ∃ X_S2 : ℝ, 16 ≤ X_S2 ∧
        ∀ x : ℝ, X_S2 ≤ x →
          ∀ (D₀ D₁ M₀ M₁ k : ℕ) (α : ℕ → ℝ),
            ⌊x ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ D₀ →
            D₀ ≤ D₁ → D₁ ≤ 2 * D₀ → D₁ ≤ ⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ →
            1 ≤ M₀ → M₀ ≤ M₁ → M₁ ≤ 2 * M₀ →
            D₁ * M₁ ≤ ⌊x⌋₊ →
            x / (2 * (Real.log x) ^ 8) ≤ (D₀ : ℝ) * (M₀ : ℝ) →
            k ≤ twoAdicCutoffK x →
            (∀ d, |α d| ≤ 1) →
            (∀ d, α d ≠ 0 → d.primeFactors.card ≤ rBonf x) →
            |∑ zz ∈ (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter
                (fun zz => (⌊x ^ ((1 : ℝ) / 4 - δ / 2)⌋₊ : ℤ) < |gCross zz.1 zz.2| ∧
                           0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im),
              α zz.1.norm.toNat * α zz.2.norm.toNat *
                (bonfPairS2 (P0Clean x) (rBonf x) k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2 -
                 bonfMainS2 (P0Clean x) (rBonf x) k (1 / (Real.log x) ^ 44) M₀ M₁ zz.1 zz.2)| ≤
            (1 / 8 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) := by
  classical
  intro δ hδ_pos hδ_le
  let ε : ℝ := δ / 400
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 / 4 := by dsimp only [ε]; linarith
  obtain ⟨C_tot, hCtot_pos, hQbad_bd⟩ := subPairS2_offdiag_fixed_Qbad_bound (ε := ε) hε_pos hε_le
  -- Choose asymptotic thresholds so all parameter conditions and power savings hold for `x ≥ X_S2`
  obtain ⟨X_bonf, hX_bonf, hbonf_bd⟩ := s2_bonf_factor_le_rpow (α := δ / 400) (by positivity)
  obtain ⟨X_4k, hX_4k, h4k_bd⟩ := s2_four_pow_cutoff_pow16_le_rpow (α := δ / 400) (by positivity)
  obtain ⟨X_η, hX_η, hη_dom⟩ := s2_const_mul_log_pow_le_rpow (C := 4) (α := δ / 40) (by norm_num) (by positivity) 44
  obtain ⟨X_M0, hX_M0, hM0_dom⟩ := s2_const_mul_log_pow_le_rpow (C := 8) (α := 1 / 2 + δ) (by norm_num) (by positivity) 8
  obtain ⟨X_main, hX_main, hmain_dom⟩ := s2_const_mul_log_pow_le_rpow
    (C := 20 * 8 * 576 * C_tot) (α := 9 * δ / 800) (by positivity) (by positivity) 6078
  let X_base : ℝ := max (Real.exp (Real.exp 1)) (max (2 ^ (1 / δ)) (Real.exp 4))
  let X_S2 : ℝ := max (max (max X_bonf X_4k) (max X_η X_M0)) (max X_main X_base)
  have hX_S2_ge16 : 16 ≤ X_S2 :=
    hX_bonf.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨X_S2, hX_S2_ge16, fun x hx D₀ D₁ M₀ M₁ k α hD₀_lo hD₀₁ hD₁2 hD₁_hi hM₀_1 hM₀₁ hM₁2 hDM_hi hDM_lo hk_le hα_bd hα_pf => ?_⟩
  have hx_bonf : X_bonf ≤ x := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hx
  have hx_4k : X_4k ≤ x := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hx
  have hx_η : X_η ≤ x := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hx
  have hx_M0 : X_M0 ≤ x := ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))).trans hx
  have hx_main : X_main ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx_base : X_base ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hx_ee : Real.exp (Real.exp 1) ≤ x := (le_max_left _ _).trans hx_base
  have hx_2d : (2 : ℝ) ^ (1 / δ) ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx_base
  have hx_e4 : Real.exp 4 ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx_base
  have hx16 : (16 : ℝ) ≤ x := hX_S2_ge16.trans hx
  have hx_pos : 0 < x := by linarith
  have hx_ge1 : (1 : ℝ) ≤ x := by linarith
  have hlogx_ge4 : (4 : ℝ) ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 4) hx_e4
    rwa [Real.log_exp] at this
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogx_ge1 : (1 : ℝ) ≤ Real.log x := by linarith
  have hP0_ge1 : 1 ≤ P0Clean x := by
    unfold P0Clean
    refine Nat.le_floor ?_
    have h1 : (1 : ℝ) ≤ (Real.log x) ^ 10 := one_le_pow₀ hlogx_ge1
    exact_mod_cast one_le_pow₀ h1
  have h2_le_xd : (2 : ℝ) ≤ x ^ δ := by
    have h1 : ((2 : ℝ) ^ (1 / δ)) ^ δ ≤ x ^ δ := Real.rpow_le_rpow (by positivity) hx_2d hδ_pos.le
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have hexp : (1 / δ) * δ = 1 := by field_simp [hδ_pos.ne']
    rwa [hexp, Real.rpow_one] at h1
  -- Establish all range hypotheses for `subPairS2_offdiag_fixed_Qbad_bound`
  have hD₀_1 : 1 ≤ D₀ := by
    have h1 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 4 + δ) := Real.one_le_rpow hx_ge1 (by positivity)
    exact (Nat.le_floor h1).trans hD₀_lo
  have hD₁_1 : 1 ≤ D₁ := hD₀_1.trans hD₀₁
  have hD₁_le_x : (D₁ : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ) :=
    (by exact_mod_cast hD₁_hi : (D₁ : ℝ) ≤ (⌊x ^ ((1 : ℝ) / 2 - δ)⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  have hD₀R : (0 : ℝ) < (D₀ : ℝ) := by exact_mod_cast hD₀_1
  have hD₁R : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁_1
  have hM₀_4 : 4 ≤ M₀ := by
    have hD0_le_x : (D₀ : ℝ) ≤ x ^ ((1 : ℝ) / 2 - δ) :=
      (by exact_mod_cast hD₀₁ : (D₀ : ℝ) ≤ (D₁ : ℝ)).trans hD₁_le_x
    have hM0_R : (4 : ℝ) ≤ (M₀ : ℝ) := by
      have hmul1 : x / (2 * (Real.log x) ^ 8) ≤ x ^ ((1 : ℝ) / 2 - δ) * (M₀ : ℝ) :=
        hDM_lo.trans (mul_le_mul_of_nonneg_right hD0_le_x (Nat.cast_nonneg _))
      have hdom := hM0_dom x hx_M0
      have hpow_eq : x ^ ((1 : ℝ) / 2 - δ) * x ^ ((1 : ℝ) / 2 + δ) = x := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have h4_le : 4 * x ^ ((1 : ℝ) / 2 - δ) ≤ x / (2 * (Real.log x) ^ 8) := by
        rw [le_div_iff₀ (by positivity)]
        calc 4 * x ^ ((1 : ℝ) / 2 - δ) * (2 * (Real.log x) ^ 8)
            = x ^ ((1 : ℝ) / 2 - δ) * (8 * (Real.log x) ^ 8) := by ring
          _ ≤ x ^ ((1 : ℝ) / 2 - δ) * x ^ ((1 : ℝ) / 2 + δ) :=
              mul_le_mul_of_nonneg_left hdom (by positivity)
          _ = x := hpow_eq
      have hle2 : 4 * x ^ ((1 : ℝ) / 2 - δ) ≤ (M₀ : ℝ) * x ^ ((1 : ℝ) / 2 - δ) := by linarith
      exact le_of_mul_le_mul_right hle2 (by positivity)
    exact_mod_cast hM0_R
  have hM₁_1 : 1 ≤ M₁ := (by omega : 1 ≤ M₀).trans hM₀₁
  have hM₁R : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast hM₁_1
  have hDM_le_x : (D₁ : ℝ) * (M₁ : ℝ) ≤ x := by
    have h1 : ((D₁ * M₁ : ℕ) : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hDM_hi
    have h2 : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx_pos.le
    push_cast at h1; linarith
  set δ_ang : ℝ := 1 / (Real.log x) ^ 44
  set η : ℝ := x ^ (-(δ / 40))
  set E_star : ℕ := ⌊Real.sqrt x / (D₁ : ℝ)⌋₊
  have hδ_ang_pos : 0 < δ_ang := by positivity
  have hδ_ang_4 : δ_ang ≤ 1 / 4 := by
    dsimp only [δ_ang]
    refine div_le_div_of_nonneg_left zero_le_one (by norm_num) ?_
    have h4 : (4 : ℝ) ≤ (Real.log x) ^ 1 := by rw [pow_one]; exact hlogx_ge4
    exact h4.trans (pow_le_pow_right₀ hlogx_ge1 (by omega))
  have hη_pos : 0 < η := by positivity
  have hη_4 : η ≤ δ_ang / 4 := by
    dsimp only [η, δ_ang]
    rw [Real.rpow_neg hx_pos.le]
    have h1 := hη_dom x hx_η
    have h2 : (x ^ (δ / 40))⁻¹ = 1 / x ^ (δ / 40) := inv_eq_one_div _
    have h3 : (1 / (Real.log x) ^ 44) / 4 = 1 / (4 * (Real.log x) ^ 44) := by ring
    rw [h2, h3]
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) h1
  -- Bounds on `E_star = ⌊√x / D₁⌋₊`: `2 ≤ √x / D₁`, so `1 ≤ E_star` and `√x / (2 D₁) ≤ E_star ≤ √x / D₁`!
  have hsqx_div_D1_ge2 : (2 : ℝ) ≤ Real.sqrt x / (D₁ : ℝ) := by
    rw [le_div_iff₀ hD₁R]
    have hsq : Real.sqrt x = x ^ ((1 : ℝ) / 2 - δ) * x ^ δ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; congr 1; ring
    rw [hsq]
    exact mul_le_mul h2_le_xd hD₁_le_x hD₁R.le (by positivity) |>.trans_eq (mul_comm _ _)
  have hE_star_1 : 1 ≤ E_star := by
    have h2 : 2 ≤ E_star := Nat.le_floor hsqx_div_D1_ge2
    omega
  have hEsR_pos : (0 : ℝ) < (E_star : ℝ) := by exact_mod_cast hE_star_1
  have hEs_ub : (E_star : ℝ) ≤ Real.sqrt x / (D₁ : ℝ) := Nat.floor_le (by positivity)
  have hEs_lb : Real.sqrt x / (2 * (D₁ : ℝ)) ≤ (E_star : ℝ) := by
    have hlt := Nat.lt_floor_add_one (Real.sqrt x / (D₁ : ℝ))
    have h1 : (E_star : ℝ) + 1 ≤ 2 * (E_star : ℝ) := by
      have : (1 : ℝ) ≤ (E_star : ℝ) := by exact_mod_cast hE_star_1
      linarith
    have h2 : Real.sqrt x / (D₁ : ℝ) ≤ 2 * (E_star : ℝ) := by linarith
    have : Real.sqrt x / (2 * (D₁ : ℝ)) = (Real.sqrt x / (D₁ : ℝ)) / 2 := by ring
    linarith
  -- Step 1: Drop inactive pairs where `α zz.1.norm.toNat = 0 ∨ α zz.2.norm.toNat = 0`, then expand over `S ∈ bonfSubsets`!
  let OffPos : Finset (GaussianInt × GaussianInt) :=
    (gBoxAll D₀ D₁ ×ˢ gBoxAll D₀ D₁).filter
      (fun zz => (⌊x ^ ((1 : ℝ) / 4 - δ / 2)⌋₊ : ℤ) < |gCross zz.1 zz.2| ∧
                 0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im)
  let OffAct : Finset (GaussianInt × GaussianInt) :=
    OffPos.filter (fun zz => α zz.1.norm.toNat ≠ 0 ∧ α zz.2.norm.toNat ≠ 0)
  have hdrop : (∑ zz ∈ OffPos, α zz.1.norm.toNat * α zz.2.norm.toNat *
        (bonfPairS2 (P0Clean x) (rBonf x) k δ_ang M₀ M₁ zz.1 zz.2 -
         bonfMainS2 (P0Clean x) (rBonf x) k δ_ang M₀ M₁ zz.1 zz.2)) =
      ∑ zz ∈ OffAct, α zz.1.norm.toNat * α zz.2.norm.toNat *
        (bonfPairS2 (P0Clean x) (rBonf x) k δ_ang M₀ M₁ zz.1 zz.2 -
         bonfMainS2 (P0Clean x) (rBonf x) k δ_ang M₀ M₁ zz.1 zz.2) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun zz hzz hnot => ?_
    simp only [OffAct, Finset.mem_filter, hzz, true_and, not_and_or, not_not] at hnot
    rcases hnot with h0 | h0 <;> simp [h0]
  change |∑ zz ∈ OffPos, α zz.1.norm.toNat * α zz.2.norm.toNat *
      (bonfPairS2 (P0Clean x) (rBonf x) k δ_ang M₀ M₁ zz.1 zz.2 -
       bonfMainS2 (P0Clean x) (rBonf x) k δ_ang M₀ M₁ zz.1 zz.2)| ≤ _
  rw [hdrop]
  -- Expand `bonfPairS2 - bonfMainS2` as `∑ S ∈ bonfSubsets (P0Clean x) (rBonf x), (-1)^S.card * (subPairS2 - subMainS2)`!
  have hexp_S : (∑ zz ∈ OffAct, α zz.1.norm.toNat * α zz.2.norm.toNat *
        (bonfPairS2 (P0Clean x) (rBonf x) k δ_ang M₀ M₁ zz.1 zz.2 -
         bonfMainS2 (P0Clean x) (rBonf x) k δ_ang M₀ M₁ zz.1 zz.2)) =
      ∑ S ∈ bonfSubsets (P0Clean x) (rBonf x), (-1 : ℝ) ^ S.card *
        ∑ zz ∈ OffAct, α zz.1.norm.toNat * α zz.2.norm.toNat *
          (subPairS2 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2 -
           subMainS2 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2) := by
    have hpt : ∀ zz ∈ OffAct,
        α zz.1.norm.toNat * α zz.2.norm.toNat *
          (bonfPairS2 (P0Clean x) (rBonf x) k δ_ang M₀ M₁ zz.1 zz.2 -
           bonfMainS2 (P0Clean x) (rBonf x) k δ_ang M₀ M₁ zz.1 zz.2) =
        ∑ S ∈ bonfSubsets (P0Clean x) (rBonf x),
          (-1 : ℝ) ^ S.card * (α zz.1.norm.toNat * α zz.2.norm.toNat *
            (subPairS2 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2 -
             subMainS2 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2)) := by
      intro zz _
      rw [bonfPairS2_eq_sum_subPairS2]
      unfold bonfMainS2
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ => by ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => by rw [← Finset.mul_sum]
  rw [hexp_S]
  -- Step 2: For each `S ∈ bonfSubsets (P0Clean x) (rBonf x)`, partition `OffAct` by `B_set ∈ bonfSubsets (P0Clean x) (3 * rBonf x)`!
  let badOf (S : Finset ℕ) (zz : GaussianInt × GaussianInt) : Finset ℕ :=
    S ∪ ((zz.1.norm.natAbs * zz.2.norm.natAbs).primeFactors.filter (fun p => Odd p ∧ p ≤ P0Clean x))
  let Bracket : ℝ :=
    (η / δ_ang) * (D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) +
    (1 / (η ^ 8 * δ_ang ^ 137)) *
      ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) +
        (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ)))) +
    (1 / δ_ang) * ((D₁ : ℝ) ^ 2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (E_star : ℝ)) +
    (((D₁ : ℝ) * (M₁ : ℝ)) ^ ε) *
      (((D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ)) +
       ((M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ) ^ 3))
  have hBracket_nn : 0 ≤ Bracket := by
    dsimp only [Bracket]
    have hlog_nn : 0 ≤ Real.log ((E_star : ℝ) + 2) := Real.log_nonneg (by linarith)
    positivity
  have hper_S : ∀ S ∈ bonfSubsets (P0Clean x) (rBonf x),
      |∑ zz ∈ OffAct, α zz.1.norm.toNat * α zz.2.norm.toNat *
        (subPairS2 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2 -
         subMainS2 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2)| ≤
      ((bonfSubsets (P0Clean x) (3 * rBonf x)).card : ℝ) *
        (C_tot * ((4 ^ k : ℝ) ^ 16 * ((P0Clean x : ℝ) ^ (3 * rBonf x)) ^ 12 * ((D₁ : ℝ) ^ ε) ^ 7) * Bracket) := by
    intro S hS_mem
    rcases Finset.mem_biUnion.mp hS_mem with ⟨jS, hjS, hSp⟩
    rcases Finset.mem_powersetCard.mp hSp with ⟨hS_sub, hS_card⟩
    have hjS_le : jS ≤ rBonf x := Nat.lt_succ_iff.mp (Finset.mem_range.mp hjS)
    have hS_prop : ∀ p ∈ S, p.Prime ∧ Odd p ∧ p ≤ P0Clean x := by
      intro p hp
      have hm := hS_sub hp
      rcases Finset.mem_filter.mp hm with ⟨hIcc, hpr⟩
      rcases Finset.mem_Icc.mp hIcc with ⟨h3, hle⟩
      exact ⟨hpr, hpr.odd_of_ne_two (by omega), hle⟩
    have hbad_mem : ∀ zz ∈ OffAct, badOf S zz ∈ bonfSubsets (P0Clean x) (3 * rBonf x) := by
      intro zz hzz
      rcases Finset.mem_filter.mp hzz with ⟨_, hα1, hα2⟩
      have hpf1 : zz.1.norm.natAbs.primeFactors.card ≤ rBonf x := by
        have hnn : 0 ≤ zz.1.norm := gnorm_nonneg zz.1
        have heq : zz.1.norm.natAbs = zz.1.norm.toNat := by omega
        rw [heq]; exact hα_pf _ hα1
      have hpf2 : zz.2.norm.natAbs.primeFactors.card ≤ rBonf x := by
        have hnn : 0 ≤ zz.2.norm := gnorm_nonneg zz.2
        have heq : zz.2.norm.natAbs = zz.2.norm.toNat := by omega
        rw [heq]; exact hα_pf _ hα2
      have hsub_odd : badOf S zz ⊆ oddPrimesLe (P0Clean x) := by
        intro p hp
        rcases Finset.mem_union.mp hp with hpS | hpF
        · exact hS_sub hpS
        · rcases Finset.mem_filter.mp hpF with ⟨hpf, hodd, hle⟩
          have hpr : p.Prime := Nat.prime_of_mem_primeFactors hpf
          have h3 : 3 ≤ p := by
            have h2 := hpr.two_le
            have hne2 : p ≠ 2 := fun h2' => by rw [h2'] at hodd; exact (by decide : ¬ Odd 2) hodd
            omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h3, hle⟩, hpr⟩
      have hcard_le : (badOf S zz).card ≤ 3 * rBonf x := by
        have h1 : (badOf S zz).card ≤ S.card + ((zz.1.norm.natAbs * zz.2.norm.natAbs).primeFactors.filter _).card :=
          Finset.card_union_le _ _
        have h2 : ((zz.1.norm.natAbs * zz.2.norm.natAbs).primeFactors.filter (fun p => Odd p ∧ p ≤ P0Clean x)).card ≤
            (zz.1.norm.natAbs * zz.2.norm.natAbs).primeFactors.card := Finset.card_filter_le _ _
        have h3 : (zz.1.norm.natAbs * zz.2.norm.natAbs).primeFactors.card ≤
            zz.1.norm.natAbs.primeFactors.card + zz.2.norm.natAbs.primeFactors.card := by
          have hsub_pf : (zz.1.norm.natAbs * zz.2.norm.natAbs).primeFactors ⊆
              zz.1.norm.natAbs.primeFactors ∪ zz.2.norm.natAbs.primeFactors := by
            intro p hp
            rw [Nat.mem_primeFactors] at hp
            rcases hp.1.dvd_mul.mp hp.2.1 with h | h
            · exact Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hp.1, h, fun h0 => hp.2.2 (by simp [h0])⟩)
            · exact Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hp.1, h, fun h0 => hp.2.2 (by simp [h0])⟩)
          exact (Finset.card_le_card hsub_pf).trans (Finset.card_union_le _ _)
        omega
      refine Finset.mem_biUnion.mpr ⟨(badOf S zz).card, Finset.mem_range.mpr (by omega),
        Finset.mem_powersetCard.mpr ⟨hsub_odd, rfl⟩⟩
    -- Partition `OffAct` by `B_set = badOf S zz`!
    have hpart : (∑ zz ∈ OffAct, α zz.1.norm.toNat * α zz.2.norm.toNat *
          (subPairS2 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2 -
           subMainS2 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2)) =
        ∑ B_set ∈ bonfSubsets (P0Clean x) (3 * rBonf x),
          ∑ zz ∈ OffAct.filter (fun zz => badOf S zz = B_set),
            α zz.1.norm.toNat * α zz.2.norm.toNat *
              (subPairS2 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2 -
               subMainS2 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext zz; simp only [Finset.mem_biUnion, Finset.mem_filter]
        exact ⟨fun hzz => ⟨badOf S zz, hbad_mem zz hzz, hzz, rfl⟩, fun ⟨_, _, hzz, _⟩ => hzz⟩
      · intro B₁ _ B₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]
        intro zz h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    calc |∑ B_set ∈ bonfSubsets (P0Clean x) (3 * rBonf x), _|
        ≤ ∑ B_set ∈ bonfSubsets (P0Clean x) (3 * rBonf x),
            |∑ zz ∈ OffAct.filter (fun zz => badOf S zz = B_set),
              α zz.1.norm.toNat * α zz.2.norm.toNat *
                (subPairS2 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2 -
                 subMainS2 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _B_set ∈ bonfSubsets (P0Clean x) (3 * rBonf x),
            (C_tot * ((4 ^ k : ℝ) ^ 16 * ((P0Clean x : ℝ) ^ (3 * rBonf x)) ^ 12 * ((D₁ : ℝ) ^ ε) ^ 7) * Bracket) := by
          refine Finset.sum_le_sum fun B_set hB_mem => ?_
          let Q_bad : ℕ := ∏ p ∈ B_set, p
          have hQ_pos : 1 ≤ Q_bad := by
            refine Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
            rcases Finset.mem_biUnion.mp hB_mem with ⟨_, _, hBp⟩
            have hpr := (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hBp).1 hp)).2
            exact hpr.ne_zero
          have hQ_le : Q_bad ≤ (P0Clean x) ^ (3 * rBonf x) := prod_le_of_mem_bonfSubsets hP0_ge1 hB_mem
          have hOffQ_ok : ∀ zz ∈ OffAct.filter (fun zz => badOf S zz = B_set),
              zz.1 ∈ gBoxAll D₀ D₁ ∧ zz.2 ∈ gBoxAll D₀ D₁ ∧
              gCross zz.1 zz.2 ≠ 0 ∧ 0 < zz.1.re * zz.2.re + zz.1.im * zz.2.im ∧
              (∏ p ∈ S ∪ ((zz.1.norm.natAbs * zz.2.norm.natAbs).primeFactors.filter
                (fun p => Odd p ∧ p ≤ P0Clean x)), p) = Q_bad := by
            intro zz hzz
            rcases Finset.mem_filter.mp hzz with ⟨hzzA, hBeq⟩
            rcases Finset.mem_filter.mp hzzA with ⟨hzzP, _⟩
            rcases Finset.mem_filter.mp hzzP with ⟨hprod, hΔgt, hdot⟩
            rcases Finset.mem_product.mp hprod with ⟨hz1, hz2⟩
            have hΔne : gCross zz.1 zz.2 ≠ 0 := by
              intro h0; rw [h0, abs_zero] at hΔgt; omega
            refine ⟨hz1, hz2, hΔne, hdot, ?_⟩
            change (∏ p ∈ badOf S zz, p) = Q_bad
            rw [hBeq]
          have hbd := hQbad_bd (P₀ := P0Clean x) (k := k) (Q_bad := Q_bad) (E_star := E_star)
            hD₀_1 hD₀₁ hD₁2 hM₀_4 hM₀₁ hM₁2 hQ_pos hE_star_1 hδ_ang_pos hδ_ang_4 hη_pos hη_4
            hS_prop hα_bd (OffAct.filter (fun zz => badOf S zz = B_set)) hOffQ_ok
          dsimp only at hbd
          have hQ_leR : (Q_bad : ℝ) ≤ (P0Clean x : ℝ) ^ (3 * rBonf x) := by exact_mod_cast hQ_le
          refine hbd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCtot_pos.le) hBracket_nn)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_leR 12) (by positivity)) (by positivity)
      _ = ((bonfSubsets (P0Clean x) (3 * rBonf x)).card : ℝ) *
            (C_tot * ((4 ^ k : ℝ) ^ 16 * ((P0Clean x : ℝ) ^ (3 * rBonf x)) ^ 12 * ((D₁ : ℝ) ^ ε) ^ 7) * Bracket) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  -- Step 3: Sum `hper_S` over `S ∈ bonfSubsets (P0Clean x) (rBonf x)`!
  have htotal_step : |∑ S ∈ bonfSubsets (P0Clean x) (rBonf x), (-1 : ℝ) ^ S.card *
        ∑ zz ∈ OffAct, α zz.1.norm.toNat * α zz.2.norm.toNat *
          (subPairS2 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2 -
           subMainS2 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2)| ≤
      (C_tot * x ^ (11 * δ / 800)) * Bracket := by
    have hpref_bd : ((bonfSubsets (P0Clean x) (rBonf x)).card : ℝ) *
        ((bonfSubsets (P0Clean x) (3 * rBonf x)).card : ℝ) *
        (C_tot * ((4 ^ k : ℝ) ^ 16 * ((P0Clean x : ℝ) ^ (3 * rBonf x)) ^ 12 * ((D₁ : ℝ) ^ ε) ^ 7)) ≤
        C_tot * x ^ (11 * δ / 800) := by
      have hc1 : ((bonfSubsets (P0Clean x) (rBonf x)).card : ℝ) ≤
          ((rBonf x + 1 : ℕ) : ℝ) * (P0Clean x : ℝ) ^ (rBonf x) := by
        exact_mod_cast card_bonfSubsets_le (r := rBonf x) hP0_ge1
      have hc2 : ((bonfSubsets (P0Clean x) (3 * rBonf x)).card : ℝ) ≤
          ((3 * rBonf x + 1 : ℕ) : ℝ) * (P0Clean x : ℝ) ^ (3 * rBonf x) := by
        exact_mod_cast card_bonfSubsets_le (r := 3 * rBonf x) hP0_ge1
      have hbonf_comb : ((bonfSubsets (P0Clean x) (rBonf x)).card : ℝ) *
          ((bonfSubsets (P0Clean x) (3 * rBonf x)).card : ℝ) *
          ((P0Clean x : ℝ) ^ (3 * rBonf x)) ^ 12 ≤ x ^ (δ / 400) := by
        calc ((bonfSubsets (P0Clean x) (rBonf x)).card : ℝ) *
              ((bonfSubsets (P0Clean x) (3 * rBonf x)).card : ℝ) *
              ((P0Clean x : ℝ) ^ (3 * rBonf x)) ^ 12
            ≤ (((rBonf x + 1 : ℕ) : ℝ) * (P0Clean x : ℝ) ^ (rBonf x)) *
              (((3 * rBonf x + 1 : ℕ) : ℝ) * (P0Clean x : ℝ) ^ (3 * rBonf x)) *
              ((P0Clean x : ℝ) ^ (3 * rBonf x)) ^ 12 :=
                mul_le_mul_of_nonneg_right (mul_le_mul hc1 hc2 (Nat.cast_nonneg _) (by positivity)) (by positivity)
          _ = ((rBonf x + 1 : ℕ) : ℝ) * ((3 * rBonf x + 1 : ℕ) : ℝ) *
                ((P0Clean x : ℝ) ^ (40 * rBonf x)) := by
              rw [← pow_mul, mul_assoc, mul_assoc]
              have hpow40 : (P0Clean x : ℝ) ^ (rBonf x) *
                  ((P0Clean x : ℝ) ^ (3 * rBonf x) * (P0Clean x : ℝ) ^ (3 * rBonf x * 12)) =
                  (P0Clean x : ℝ) ^ (40 * rBonf x) := by
                rw [← pow_add, ← pow_add]; congr 1; ring
              calc _ = ((rBonf x + 1 : ℕ) : ℝ) * ((3 * rBonf x + 1 : ℕ) : ℝ) *
                    ((P0Clean x : ℝ) ^ (rBonf x) * ((P0Clean x : ℝ) ^ (3 * rBonf x) * (P0Clean x : ℝ) ^ (3 * rBonf x * 12))) := by ring
                _ = _ := by rw [hpow40]
          _ ≤ x ^ (δ / 400) := hbonf_bd x hx_bonf
      have h4k_le := h4k_bd x hx_4k k hk_le
      have hTdiv_le : ((D₁ : ℝ) ^ ε) ^ 7 ≤ x ^ (7 * δ / 800) := by
        have hD1_half : (D₁ : ℝ) ≤ x ^ ((1 : ℝ) / 2) :=
          hD₁_le_x.trans (Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith))
        calc ((D₁ : ℝ) ^ ε) ^ 7 ≤ ((x ^ ((1 : ℝ) / 2)) ^ ε) ^ 7 :=
              pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow hD₁R.le hD1_half hε_pos.le) 7
          _ = x ^ (7 * δ / 800) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le, ← Real.rpow_mul hx_pos.le]
              congr 1; dsimp only [ε]; push_cast; ring
      have hprod_rp : x ^ (δ / 400) * x ^ (δ / 400) * x ^ (7 * δ / 800) = x ^ (11 * δ / 800) := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; congr 1; ring
      calc ((bonfSubsets (P0Clean x) (rBonf x)).card : ℝ) *
            ((bonfSubsets (P0Clean x) (3 * rBonf x)).card : ℝ) *
            (C_tot * ((4 ^ k : ℝ) ^ 16 * ((P0Clean x : ℝ) ^ (3 * rBonf x)) ^ 12 * ((D₁ : ℝ) ^ ε) ^ 7))
          = C_tot * ((((bonfSubsets (P0Clean x) (rBonf x)).card : ℝ) *
              ((bonfSubsets (P0Clean x) (3 * rBonf x)).card : ℝ) *
              ((P0Clean x : ℝ) ^ (3 * rBonf x)) ^ 12) * ((4 ^ k : ℝ) ^ 16) * ((D₁ : ℝ) ^ ε) ^ 7) := by ring
        _ ≤ C_tot * (x ^ (δ / 400) * x ^ (δ / 400) * x ^ (7 * δ / 800)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul hbonf_comb h4k_le (by positivity) (by positivity)) hTdiv_le (by positivity) (by positivity))
              hCtot_pos.le
        _ = C_tot * x ^ (11 * δ / 800) := by rw [hprod_rp]
    calc |∑ S ∈ bonfSubsets (P0Clean x) (rBonf x), (-1 : ℝ) ^ S.card * _|
        ≤ ∑ S ∈ bonfSubsets (P0Clean x) (rBonf x),
            |(-1 : ℝ) ^ S.card * ∑ zz ∈ OffAct, α zz.1.norm.toNat * α zz.2.norm.toNat *
              (subPairS2 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2 -
               subMainS2 (P0Clean x) k δ_ang M₀ M₁ S zz.1 zz.2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _S ∈ bonfSubsets (P0Clean x) (rBonf x),
            (((bonfSubsets (P0Clean x) (3 * rBonf x)).card : ℝ) *
              (C_tot * ((4 ^ k : ℝ) ^ 16 * ((P0Clean x : ℝ) ^ (3 * rBonf x)) ^ 12 * ((D₁ : ℝ) ^ ε) ^ 7) * Bracket)) := by
          refine Finset.sum_le_sum fun S hS => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hper_S S hS
      _ = (((bonfSubsets (P0Clean x) (rBonf x)).card : ℝ) *
            ((bonfSubsets (P0Clean x) (3 * rBonf x)).card : ℝ) *
            (C_tot * ((4 ^ k : ℝ) ^ 16 * ((P0Clean x : ℝ) ^ (3 * rBonf x)) ^ 12 * ((D₁ : ℝ) ^ ε) ^ 7))) * Bracket := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (C_tot * x ^ (11 * δ / 800)) * Bracket := mul_le_mul_of_nonneg_right hpref_bd hBracket_nn
  -- Step 4: Bound each of the 4 terms inside `Bracket` cleanly in terms of `(D₁ : ℝ) * Real.sqrt x`!
  have hD1_sq_le : (D₁ : ℝ) ^ 2 ≤ x ^ (-δ) * ((D₁ : ℝ) * Real.sqrt x) := by
    have h1 : x ^ ((1 : ℝ) / 2 - δ) = x ^ (-δ) * Real.sqrt x := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx_pos]; congr 1; ring
    calc (D₁ : ℝ) ^ 2 = (D₁ : ℝ) * (D₁ : ℝ) := sq _
      _ ≤ (D₁ : ℝ) * x ^ ((1 : ℝ) / 2 - δ) := mul_le_mul_of_nonneg_left hD₁_le_x hD₁R.le
      _ = x ^ (-δ) * ((D₁ : ℝ) * Real.sqrt x) := by rw [h1]; ring
  have hlogpow_mono : ∀ a b : ℕ, a ≤ b → (Real.log x) ^ a ≤ (Real.log x) ^ b :=
    fun _ _ hab => pow_le_pow_right₀ hlogx_ge1 hab
  have hBracket_bd : Bracket ≤ 20 * (Real.log x) ^ 6036 * x ^ (-(δ / 40)) * ((D₁ : ℝ) * Real.sqrt x) := by
    dsimp only [Bracket]
    have hT1 : (η / δ_ang) * (D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) ≤
        (Real.log x) ^ 6036 * x ^ (-(δ / 40)) * ((D₁ : ℝ) * Real.sqrt x) := by
      have h1 : η / δ_ang = (Real.log x) ^ 44 * x ^ (-(δ / 40)) := by
        dsimp only [η, δ_ang]; rw [div_div_eq_mul_div, div_one, mul_comm]
      have h2 : Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) ≤ Real.sqrt x := Real.sqrt_le_sqrt hDM_le_x
      calc (η / δ_ang) * (D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ))
          = (Real.log x) ^ 44 * x ^ (-(δ / 40)) * ((D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ))) := by rw [h1]; ring
        _ ≤ (Real.log x) ^ 6036 * x ^ (-(δ / 40)) * ((D₁ : ℝ) * Real.sqrt x) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_right (hlogpow_mono 44 6036 (by omega)) (by positivity))
              (mul_le_mul_of_nonneg_left h2 hD₁R.le) (by positivity) (by positivity)
    have hT2 : (1 / (η ^ 8 * δ_ang ^ 137)) *
          ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) + (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ)))) ≤
        4 * (Real.log x) ^ 6036 * x ^ (-(δ / 40)) * ((D₁ : ℝ) * Real.sqrt x) := by
      have h1 : 1 / (η ^ 8 * δ_ang ^ 137) = (Real.log x) ^ 6028 * x ^ (δ / 5) := by
        dsimp only [η, δ_ang]
        have hη8 : (x ^ (-(δ / 40))) ^ 8 = x ^ (-(δ / 5)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; norm_num; ring
        rw [hη8, one_div_pow, Real.rpow_neg hx_pos.le, ← pow_mul]
        have hne1 : x ^ (δ / 5) ≠ 0 := (Real.rpow_pos_of_pos hx_pos _).ne'
        have hne2 : (Real.log x) ^ (44 * 137) ≠ 0 := pow_ne_zero _ hlogx_pos.ne'
        rw [show (44 * 137 : ℕ) = 6028 by norm_num] at hne2 ⊢
        field_simp [hne1, hne2]
      have hlogE : Real.log ((E_star : ℝ) + 2) + 1 ≤ 2 * (Real.log x) ^ 8 := by
        have hE_le_x : (E_star : ℝ) + 2 ≤ x ^ 2 := by
          have hx_sq : x ≤ x ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hx_pos.le hx_ge1
          have hsq_le : Real.sqrt x ≤ x := by
            calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt hx_sq
              _ = x := Real.sqrt_sq hx_pos.le
          have hE_le_sq : (E_star : ℝ) ≤ Real.sqrt x :=
            hEs_ub.trans (div_le_self (Real.sqrt_nonneg _) (by exact_mod_cast hD₁_1))
          have hx2_ge : x + 2 ≤ x ^ 2 := by
            have h16x : 16 * x ≤ x * x := mul_le_mul_of_nonneg_right hx16 hx_pos.le
            rw [sq]; linarith
          linarith
        have hlog_le : Real.log ((E_star : ℝ) + 2) ≤ 2 * Real.log x := by
          calc Real.log ((E_star : ℝ) + 2) ≤ Real.log (x ^ 2) := Real.log_le_log (by positivity) hE_le_x
            _ = 2 * Real.log x := by rw [Real.log_pow]; norm_num
        have h5 : 2 * Real.log x + 1 ≤ 3 * Real.log x := by linarith
        have h6 : 3 * Real.log x ≤ 2 * (Real.log x) ^ 8 := by
          have hsq4 : 4 * Real.log x ≤ (Real.log x) ^ 2 := by
            rw [sq]; exact mul_le_mul_of_nonneg_right hlogx_ge4 hlogx_pos.le
          have h28 : (Real.log x) ^ 2 ≤ (Real.log x) ^ 8 := hlogpow_mono 2 8 (by omega)
          linarith
        linarith
      have hE2_DM : (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ)) ≤ 2 * (Real.log x) ^ 8 := by
        have hE2_le : (E_star : ℝ) ^ 2 ≤ x / (D₁ : ℝ) ^ 2 := by
          calc (E_star : ℝ) ^ 2 ≤ (Real.sqrt x / (D₁ : ℝ)) ^ 2 := pow_le_pow_left₀ hEsR_pos.le hEs_ub 2
            _ = x / (D₁ : ℝ) ^ 2 := by rw [div_pow, Real.sq_sqrt hx_pos.le]
        have hDM_ge : x / (2 * (Real.log x) ^ 8) ≤ (D₁ : ℝ) * (M₁ : ℝ) :=
          hDM_lo.trans (mul_le_mul (by exact_mod_cast hD₀₁) (by exact_mod_cast hM₀₁) (Nat.cast_nonneg _) hD₁R.le)
        calc (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ))
            ≤ (x / (D₁ : ℝ) ^ 2) * ((D₁ : ℝ) / (M₁ : ℝ)) := mul_le_mul_of_nonneg_right hE2_le (by positivity)
          _ = x / ((D₁ : ℝ) * (M₁ : ℝ)) := by field_simp [hD₁R.ne', hM₁R.ne']
          _ ≤ x / (x / (2 * (Real.log x) ^ 8)) :=
              div_le_div_of_nonneg_left hx_pos.le (by positivity) hDM_ge
          _ = 2 * (Real.log x) ^ 8 := by field_simp [hx_pos.ne']
      have hxp : x ^ (δ / 5) * x ^ (-δ) ≤ x ^ (-(δ / 40)) := by
        rw [← Real.rpow_add hx_pos]
        exact Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
      calc (1 / (η ^ 8 * δ_ang ^ 137)) *
            ((D₁ : ℝ) ^ 2 * ((Real.log ((E_star : ℝ) + 2) + 1) + (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ))))
          ≤ ((Real.log x) ^ 6028 * x ^ (δ / 5)) *
            ((x ^ (-δ) * ((D₁ : ℝ) * Real.sqrt x)) * (4 * (Real.log x) ^ 8)) := by
              rw [h1]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul hD1_sq_le (by linarith) (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (E_star : ℝ) + 2 by linarith), show 0 ≤ (E_star : ℝ) ^ 2 * ((D₁ : ℝ) / (M₁ : ℝ)) by positivity]) (by positivity))
                (by positivity)
        _ = 4 * ((Real.log x) ^ 6028 * (Real.log x) ^ 8) * (x ^ (δ / 5) * x ^ (-δ)) * ((D₁ : ℝ) * Real.sqrt x) := by ring
        _ = 4 * (Real.log x) ^ 6036 * (x ^ (δ / 5) * x ^ (-δ)) * ((D₁ : ℝ) * Real.sqrt x) := by rw [← pow_add]
        _ ≤ 4 * (Real.log x) ^ 6036 * x ^ (-(δ / 40)) * ((D₁ : ℝ) * Real.sqrt x) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxp (by positivity)) (by positivity)
    have hT3 : (1 / δ_ang) * ((D₁ : ℝ) ^ 2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (E_star : ℝ)) ≤
        4 * (Real.log x) ^ 6036 * x ^ (-(δ / 40)) * ((D₁ : ℝ) * Real.sqrt x) := by
      have h1 : 1 / δ_ang = (Real.log x) ^ 44 := by dsimp only [δ_ang]; rw [one_div_one_div]
      have hsq_M0 : (D₁ : ℝ) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) ≤ 2 * Real.sqrt x := by
        have hD12R : (D₁ : ℝ) ≤ 2 * (D₀ : ℝ) := by exact_mod_cast hD₁2
        have hsq : ((D₁ : ℝ) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) ^ 2 ≤ (2 * Real.sqrt x) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hx_pos.le,
              mul_div_assoc', div_le_iff₀ hD₀R]
          calc (D₁ : ℝ) ^ 2 * (M₁ : ℝ) = (D₁ : ℝ) * ((D₁ : ℝ) * (M₁ : ℝ)) := by ring
            _ ≤ (2 * (D₀ : ℝ)) * x := mul_le_mul hD12R hDM_le_x (by positivity) (by positivity)
            _ ≤ 2 ^ 2 * x * (D₀ : ℝ) := by
                have hnn : 0 ≤ (D₀ : ℝ) * x := mul_nonneg hD₀R.le hx_pos.le
                have h1 : (2 * (D₀ : ℝ)) * x = 2 * ((D₀ : ℝ) * x) := by ring
                have h2 : 2 ^ 2 * x * (D₀ : ℝ) = 4 * ((D₀ : ℝ) * x) := by ring
                linarith
        calc (D₁ : ℝ) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))
            = Real.sqrt (((D₁ : ℝ) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) ^ 2) := (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt ((2 * Real.sqrt x) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = 2 * Real.sqrt x := Real.sqrt_sq (by positivity)
      have hratio : (D₁ : ℝ) ^ 2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (E_star : ℝ) ≤ 4 * (D₁ : ℝ) ^ 2 := by
        calc (D₁ : ℝ) ^ 2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (E_star : ℝ)
            = (D₁ : ℝ) * ((D₁ : ℝ) * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ))) / (E_star : ℝ) := by ring
          _ ≤ (D₁ : ℝ) * (2 * Real.sqrt x) / (Real.sqrt x / (2 * (D₁ : ℝ))) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsq_M0 hD₁R.le) (by positivity) hEs_lb
          _ = 4 * (D₁ : ℝ) ^ 2 := by
              have hsqne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
              field_simp [hsqne, hD₁R.ne']; ring
      have hxp : x ^ (-δ) ≤ x ^ (-(δ / 40)) := Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
      calc (1 / δ_ang) * ((D₁ : ℝ) ^ 2 * Real.sqrt ((M₁ : ℝ) / (D₀ : ℝ)) / (E_star : ℝ))
          ≤ (Real.log x) ^ 44 * (4 * (x ^ (-δ) * ((D₁ : ℝ) * Real.sqrt x))) := by
              rw [h1]; exact mul_le_mul_of_nonneg_left (hratio.trans (mul_le_mul_of_nonneg_left hD1_sq_le (by norm_num))) (by positivity)
        _ = 4 * (Real.log x) ^ 44 * x ^ (-δ) * ((D₁ : ℝ) * Real.sqrt x) := by ring
        _ ≤ 4 * (Real.log x) ^ 6036 * x ^ (-(δ / 40)) * ((D₁ : ℝ) * Real.sqrt x) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left (hlogpow_mono 44 6036 (by omega)) (by norm_num))
                hxp (by positivity) (by positivity))
              (by positivity)
    have hT4 : (((D₁ : ℝ) * (M₁ : ℝ)) ^ ε) *
          (((D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ)) +
           ((M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ) ^ 3)) ≤
        10 * (Real.log x) ^ 6036 * x ^ (-(δ / 40)) * ((D₁ : ℝ) * Real.sqrt x) := by
      have hsqDM : Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) ≤ Real.sqrt x := Real.sqrt_le_sqrt hDM_le_x
      have hsqne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
      have hp1 : (D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ) ≤ 2 * (D₁ : ℝ) ^ 2 := by
        calc (D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ)
            ≤ (D₁ : ℝ) * Real.sqrt x / (Real.sqrt x / (2 * (D₁ : ℝ))) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsqDM hD₁R.le) (by positivity) hEs_lb
          _ = 2 * (D₁ : ℝ) ^ 2 := by field_simp [hsqne, hD₁R.ne']
      have hp2 : (M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ) ^ 3 ≤ 8 * (D₁ : ℝ) ^ 2 := by
        have hM1_le : (M₁ : ℝ) ≤ x / (D₁ : ℝ) := (le_div_iff₀ hD₁R).mpr (by linarith)
        have hE3_lb : (Real.sqrt x / (2 * (D₁ : ℝ))) ^ 3 ≤ (E_star : ℝ) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hEs_lb 3
        calc (M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ) ^ 3
            ≤ (x / (D₁ : ℝ)) * Real.sqrt x / (Real.sqrt x / (2 * (D₁ : ℝ))) ^ 3 :=
              div_le_div₀ (by positivity) (mul_le_mul hM1_le hsqDM (Real.sqrt_nonneg _) (by positivity)) (by positivity) hE3_lb
          _ = 8 * (D₁ : ℝ) ^ 2 := by
              rw [div_pow, mul_pow]
              have hsq3 : Real.sqrt x ^ 3 = x * Real.sqrt x := by
                rw [pow_succ, Real.sq_sqrt hx_pos.le]
              rw [hsq3]
              field_simp [hx_pos.ne', hsqne, hD₁R.ne']; norm_num
      have hDM_e : ((D₁ : ℝ) * (M₁ : ℝ)) ^ ε ≤ x ^ ε := Real.rpow_le_rpow (by positivity) hDM_le_x hε_pos.le
      have hxp : x ^ ε * x ^ (-δ) ≤ x ^ (-(δ / 40)) := by
        rw [← Real.rpow_add hx_pos]
        exact Real.rpow_le_rpow_of_exponent_le hx_ge1 (by dsimp only [ε]; linarith)
      have h1log : (1 : ℝ) ≤ (Real.log x) ^ 6036 := one_le_pow₀ hlogx_ge1
      calc (((D₁ : ℝ) * (M₁ : ℝ)) ^ ε) *
            (((D₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ)) +
             ((M₁ : ℝ) * Real.sqrt ((D₁ : ℝ) * (M₁ : ℝ)) / (E_star : ℝ) ^ 3))
          ≤ x ^ ε * (10 * (x ^ (-δ) * ((D₁ : ℝ) * Real.sqrt x))) :=
              mul_le_mul hDM_e (by linarith [hp1, hp2, hD1_sq_le]) (by positivity) (by positivity)
        _ = 10 * 1 * (x ^ ε * x ^ (-δ)) * ((D₁ : ℝ) * Real.sqrt x) := by ring
        _ ≤ 10 * (Real.log x) ^ 6036 * x ^ (-(δ / 40)) * ((D₁ : ℝ) * Real.sqrt x) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (mul_le_mul_of_nonneg_left h1log (by norm_num)) hxp (by positivity) (by positivity))
              (by positivity)
    have hnn_ref : 0 ≤ (Real.log x) ^ 6036 * x ^ (-(δ / 40)) * ((D₁ : ℝ) * Real.sqrt x) := by positivity
    linarith
  -- Step 5: Combine `htotal_step`, `hBracket_bd`, and `hmain_dom`!
  have hsave : C_tot * x ^ (11 * δ / 800) * (20 * (Real.log x) ^ 6036 * x ^ (-(δ / 40))) ≤
      1 / (8 * 576 * (Real.log x) ^ 42) := by
    have hxp : x ^ (11 * δ / 800) * x ^ (-(δ / 40)) = 1 / x ^ (9 * δ / 800) := by
      rw [← Real.rpow_add hx_pos, show (11 * δ / 800 + -(δ / 40) : ℝ) = -(9 * δ / 800) by ring,
          Real.rpow_neg hx_pos.le, inv_eq_one_div]
    have hdom := hmain_dom x hx_main
    have hLHS : C_tot * x ^ (11 * δ / 800) * (20 * (Real.log x) ^ 6036 * x ^ (-(δ / 40))) =
        (20 * C_tot * (Real.log x) ^ 6036) / x ^ (9 * δ / 800) := by
      calc C_tot * x ^ (11 * δ / 800) * (20 * (Real.log x) ^ 6036 * x ^ (-(δ / 40)))
          = (20 * C_tot * (Real.log x) ^ 6036) * (x ^ (11 * δ / 800) * x ^ (-(δ / 40))) := by ring
        _ = (20 * C_tot * (Real.log x) ^ 6036) * (1 / x ^ (9 * δ / 800)) := by rw [hxp]
        _ = (20 * C_tot * (Real.log x) ^ 6036) / x ^ (9 * δ / 800) := by ring
    rw [hLHS, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc 20 * C_tot * (Real.log x) ^ 6036 * (8 * 576 * (Real.log x) ^ 42)
        = (20 * 8 * 576 * C_tot) * ((Real.log x) ^ 6036 * (Real.log x) ^ 42) := by ring
      _ = (20 * 8 * 576 * C_tot) * (Real.log x) ^ 6078 := by rw [← pow_add]
      _ ≤ x ^ (9 * δ / 800) := hdom
  calc |∑ S ∈ bonfSubsets (P0Clean x) (rBonf x), (-1 : ℝ) ^ S.card * _|
      ≤ (C_tot * x ^ (11 * δ / 800)) * Bracket := htotal_step
    _ ≤ (C_tot * x ^ (11 * δ / 800)) * (20 * (Real.log x) ^ 6036 * x ^ (-(δ / 40)) * ((D₁ : ℝ) * Real.sqrt x)) :=
        mul_le_mul_of_nonneg_left hBracket_bd (by positivity)
    _ = (C_tot * x ^ (11 * δ / 800) * (20 * (Real.log x) ^ 6036 * x ^ (-(δ / 40)))) * ((D₁ : ℝ) * Real.sqrt x) := by ring
    _ ≤ (1 / (8 * 576 * (Real.log x) ^ 42)) * ((D₁ : ℝ) * Real.sqrt x) :=
        mul_le_mul_of_nonneg_right hsave (by positivity)
    _ = (1 / 8 : ℝ) * ((D₁ : ℝ) * Real.sqrt x / (576 * (Real.log x) ^ 42)) := by ring

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
