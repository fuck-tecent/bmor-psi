import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIEstimate
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIExtendedDyadicFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIExtendedFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIExtendedSingleKEFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.JacobiBilinearCancellation

/-!
# Full L1 Extended Type I Assembly Beyond `x^(1/2)`

Assembles the dyadic block bound `sum_dyadic_block_typeI_le` and the unconditional extended L1
Type I level-of-distribution theorem `fiCongCount_typeI_extended` up to `D = x^(251/500)`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

set_option maxHeartbeats 600000 in
theorem sum_dyadic_block_typeI_le :
    ∃ C_dy : ℝ, 0 < C_dy ∧
      ∀ x : ℝ, Real.exp 2000 ≤ x →
        ∀ (D₁ : ℕ) (S : Finset ℕ),
          ⌊x ^ ((247 : ℝ) / 500)⌋₊ ≤ D₁ →
          D₁ ≤ ⌊x ^ ((251 : ℝ) / 500)⌋₊ →
          (∀ d ∈ S, D₁ < d ∧ d ≤ 2 * D₁ ∧ Squarefree d ∧ Odd d) →
          (∑ d ∈ S, |fiCongCount x d - fiLocalDensity d * fiMainScale x|) ≤
            C_dy * x ^ ((1491 : ℝ) / 2000) := by
  obtain ⟨C_div, hCdiv_pos, hdiv⟩ := divisor_card_le_rpow (ε := (1 : ℝ) / 2000) (by norm_num)
  obtain ⟨C_lk, hClk_pos, hlk⟩ := sum_large_k_fiScaledCongCount_le
  obtain ⟨C_ke, hCke_pos, hke⟩ := sum_dyadic_single_ke_le
  refine ⟨400000000 * (C_div + C_div ^ 2 + C_lk + C_ke + 1), by positivity,
    fun x hx D₁ S hD₁_lo hD₁_hi hS => ?_⟩
  have hexp2000 : (2000 : ℝ) < Real.exp 2000 := by
    have := Real.add_one_le_exp (2000 : ℝ); linarith
  have hx16 : 16 ≤ x := by linarith
  have hx4 : 4 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  have hlogx_ge : 2000 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 2000) hx
    rwa [Real.log_exp] at this
  have hlogx_le : Real.log x + 2 ≤ 4002 * x ^ ((1 : ℝ) / 2000) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 2000))
    rw [Real.log_rpow hx_pos] at h1
    have h2 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 2000) := Real.one_le_rpow hx1 (by norm_num)
    linarith
  have hx_pow_ge : ∀ α : ℝ, 0 < α → Real.exp (2000 * α) ≤ x ^ α := by
    intro α hα
    rw [Real.rpow_def_of_pos hx_pos]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hexp4_ge : (50 : ℝ) ≤ Real.exp 4 := by
    have hexp1_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he2 : (7.29 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
    have h4 : Real.exp 4 = (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [h4]; nlinarith
  -- Cutoffs K₀ = ⌊x^(3/500)⌋₊, E₀ = ⌊x^(4/500)⌋₊, B_all = ⌊x^(1/4)⌋₊
  set K₀ : ℕ := ⌊x ^ ((3 : ℝ) / 500)⌋₊
  set E₀ : ℕ := ⌊x ^ ((4 : ℝ) / 500)⌋₊
  set B_all : ℕ := ⌊Real.sqrt (Real.sqrt x)⌋₊
  have hK₀_ge50 : (50 : ℝ) ≤ x ^ ((3 : ℝ) / 500) :=
    le_trans hexp4_ge (le_trans (Real.exp_le_exp.mpr (by norm_num)) (hx_pow_ge ((3 : ℝ) / 500) (by norm_num)))
  have hE₀_ge50 : (50 : ℝ) ≤ x ^ ((4 : ℝ) / 500) :=
    le_trans hexp4_ge (le_trans (Real.exp_le_exp.mpr (by norm_num)) (hx_pow_ge ((4 : ℝ) / 500) (by norm_num)))
  have hK₀_1 : 1 ≤ K₀ := Nat.le_floor (by linarith)
  have hE₀_1 : 1 ≤ E₀ := Nat.le_floor (by linarith)
  have hK₀_lb : (1 / 2 : ℝ) * x ^ ((3 : ℝ) / 500) ≤ (K₀ : ℝ) := by
    have hlt : x ^ ((3 : ℝ) / 500) < (K₀ : ℝ) + 1 := Nat.lt_floor_add_one _; linarith
  have hE₀_lb : (1 / 2 : ℝ) * x ^ ((4 : ℝ) / 500) ≤ (E₀ : ℝ) := by
    have hlt : x ^ ((4 : ℝ) / 500) < (E₀ : ℝ) + 1 := Nat.lt_floor_add_one _; linarith
  have hK₀_ub : (K₀ : ℝ) ≤ x ^ ((3 : ℝ) / 500) := Nat.floor_le (by positivity)
  have hE₀_ub : (E₀ : ℝ) ≤ x ^ ((4 : ℝ) / 500) := Nat.floor_le (by positivity)
  have hK₀_le_Ball : K₀ ≤ B_all := by
    have hsqrt4_x : Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; norm_num
    rw [show B_all = ⌊x ^ ((1 : ℝ) / 4)⌋₊ by dsimp only [B_all]; rw [hsqrt4_x]]
    exact Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
  have hD₁_ub : (D₁ : ℝ) ≤ x ^ ((251 : ℝ) / 500) :=
    le_trans (by exact_mod_cast hD₁_hi) (Nat.floor_le (by positivity))
  -- Pointwise decomposition of fiCongCount x d - fiLocalDensity d * fiMainScale x for each d ∈ S!
  let C_main (d : ℕ) : ℝ :=
    ((rho d : ℝ) / (2 * (d : ℝ))) * ((Nat.totient d : ℝ) / (d : ℝ)) * fiIntegral * x ^ ((3 : ℝ) / 4)
  have hCmain_le : ∀ d ∈ S, 0 ≤ C_main d ∧ C_main d ≤ ((rho d : ℝ) / (2 * (d : ℝ))) * x ^ ((3 : ℝ) / 4) := by
    intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by have := (hS d hd).1; exact_mod_cast (by omega : 0 < d)
    have hphi : (Nat.totient d : ℝ) / (d : ℝ) ≤ 1 :=
      (div_le_one hd_pos).mpr (by exact_mod_cast Nat.totient_le d)
    have hfi : 0 ≤ fiIntegral ∧ fiIntegral ≤ 1 := ⟨le_of_lt fiIntegral_pos, by
      unfold fiIntegral
      have h1 : ∫ t in (0 : ℝ)..1, fiKernel t ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
        refine intervalIntegral.integral_mono_on (by norm_num) (fiKernel_intervalIntegrable 0 1)
          intervalIntegrable_const (fun t ht => ?_)
        unfold fiKernel
        calc Real.sqrt (1 - t ^ 4) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by nlinarith [pow_nonneg ht.1 4])
          _ = 1 := Real.sqrt_one
      rw [intervalIntegral.integral_const, smul_eq_mul] at h1; linarith⟩
    constructor
    · dsimp only [C_main]; have hfi_nn : 0 ≤ fiIntegral := hfi.1; positivity
    · dsimp only [C_main]
      have h1 : ((Nat.totient d : ℝ) / (d : ℝ)) * fiIntegral ≤ 1 := by nlinarith
      have h2 : 0 ≤ ((rho d : ℝ) / (2 * (d : ℝ))) * x ^ ((3 : ℝ) / 4) := by positivity
      calc ((rho d : ℝ) / (2 * (d : ℝ))) * ((Nat.totient d : ℝ) / (d : ℝ)) * fiIntegral * x ^ ((3 : ℝ) / 4)
          = (((rho d : ℝ) / (2 * (d : ℝ))) * x ^ ((3 : ℝ) / 4)) * (((Nat.totient d : ℝ) / (d : ℝ)) * fiIntegral) := by ring
        _ ≤ (((rho d : ℝ) / (2 * (d : ℝ))) * x ^ ((3 : ℝ) / 4)) * 1 := mul_le_mul_of_nonneg_left h1 h2
        _ = ((rho d : ℝ) / (2 * (d : ℝ))) * x ^ ((3 : ℝ) / 4) := mul_one _
  -- Decompose for each d ∈ S into:
  -- (I) Large k > K₀: ∑_{k ∈ Icc (K₀ + 1) B_all, Odd k ∧ Coprime k d} fiScaledCongCount x d k
  -- (II) Mobius tail k > K₀: C_main d * (2 / K₀)
  -- (III) Area approx k ≤ K₀: ∑_{k ≤ K₀} (rho d / (2 d)) * tau(d) * √x / k
  -- (IV) Small k ≤ K₀ congruence error: ∑_{k ≤ K₀, Odd k ∧ Coprime k d} |(fiScaledCongCount x d k : ℝ) - (rho d / (2 d)) * fiScaledCoprimeAreaSum x d k|
  have hpointwise_decomp : ∀ d ∈ S,
      |fiCongCount x d - fiLocalDensity d * fiMainScale x| ≤
        (∑ k ∈ (Finset.Icc (K₀ + 1) B_all).filter (fun k => Odd k ∧ Nat.Coprime k d),
          (fiScaledCongCount x d k : ℝ)) +
        (((rho d : ℝ) / (d : ℝ)) * x ^ ((3 : ℝ) / 4) / (K₀ : ℝ)) +
        (((rho d : ℝ) * (d.divisors.card : ℝ) / (2 * (d : ℝ))) * Real.sqrt x * (Real.log x + 2)) +
        (∑ k ∈ (Finset.Icc 1 K₀).filter (fun k => Odd k ∧ Nat.Coprime k d),
          |(fiScaledCongCount x d k : ℝ) - ((rho d : ℝ) / (2 * (d : ℝ))) * fiScaledCoprimeAreaSum x d k|) := by
    intro d hd
    rcases hS d hd with ⟨hd_gt, hd_ub, hd_sqf, hd_odd⟩
    rw [fiCongCount_eq_sum_moebius hx1]
    set L_d : ℝ := (8 / Real.pi ^ 2) * ∏ p ∈ d.primeFactors, (1 - (1 : ℝ) / (p : ℝ) ^ 2)⁻¹
    have hmain_id : fiLocalDensity d * fiMainScale x = C_main d * L_d := by
      rw [fiLocalDensity_eq_rho_mul_phi_inv hd_sqf hd_odd]
      unfold fiMainScale; dsimp only [C_main, L_d]; ring
    -- Split Icc 1 B_all into Icc 1 K₀ ∪ Icc (K₀ + 1) B_all
    have hdisj : Disjoint ((Finset.Icc 1 K₀).filter (fun k => Odd k ∧ Nat.Coprime k d))
        ((Finset.Icc (K₀ + 1) B_all).filter (fun k => Odd k ∧ Nat.Coprime k d)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
    have hunion : (Finset.Icc 1 B_all).filter (fun k => Odd k ∧ Nat.Coprime k d) =
        (Finset.Icc 1 K₀).filter (fun k => Odd k ∧ Nat.Coprime k d) ∪
        (Finset.Icc (K₀ + 1) B_all).filter (fun k => Odd k ∧ Nat.Coprime k d) := by
      ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hc⟩
        by_cases hk : k ≤ K₀
        · left; exact ⟨⟨h1, hk⟩, hc⟩
        · right; exact ⟨⟨by omega, h2⟩, hc⟩
      · rintro (⟨⟨h1, h2⟩, hc⟩ | ⟨⟨h1, h2⟩, hc⟩)
        · exact ⟨⟨h1, le_trans h2 hK₀_le_Ball⟩, hc⟩
        · exact ⟨⟨by omega, h2⟩, hc⟩
    rw [hunion, Finset.sum_union hdisj, hmain_id]
    set K_sm := (Finset.Icc 1 K₀).filter (fun k => Odd k ∧ Nat.Coprime k d)
    set K_lg := (Finset.Icc (K₀ + 1) B_all).filter (fun k => Odd k ∧ Nat.Coprime k d)
    set S_mu := ∑ k ∈ K_sm, (ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2
    have halg :
        ((∑ k ∈ K_sm, (ArithmeticFunction.moebius k : ℝ) * (fiScaledCongCount x d k : ℝ)) +
         (∑ k ∈ K_lg, (ArithmeticFunction.moebius k : ℝ) * (fiScaledCongCount x d k : ℝ))) -
        C_main d * L_d =
        (∑ k ∈ K_lg, (ArithmeticFunction.moebius k : ℝ) * (fiScaledCongCount x d k : ℝ)) +
        C_main d * (S_mu - L_d) +
        (∑ k ∈ K_sm, (ArithmeticFunction.moebius k : ℝ) *
          (((rho d : ℝ) / (2 * (d : ℝ))) *
            (fiScaledCoprimeAreaSum x d k -
              ((Nat.totient d : ℝ) / (d : ℝ)) * (1 / (k : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4)))) +
        (∑ k ∈ K_sm, (ArithmeticFunction.moebius k : ℝ) *
          ((fiScaledCongCount x d k : ℝ) - ((rho d : ℝ) / (2 * (d : ℝ))) * fiScaledCoprimeAreaSum x d k)) := by
      dsimp only [S_mu, C_main]
      rw [mul_sub, Finset.mul_sum]
      have h1 : (∑ k ∈ K_sm, (ArithmeticFunction.moebius k : ℝ) * (fiScaledCongCount x d k : ℝ)) -
          (∑ k ∈ K_sm, (((rho d : ℝ) / (2 * (d : ℝ))) * ((Nat.totient d : ℝ) / (d : ℝ)) * fiIntegral * x ^ ((3 : ℝ) / 4)) *
            ((ArithmeticFunction.moebius k : ℝ) / (k : ℝ) ^ 2)) =
          (∑ k ∈ K_sm, (ArithmeticFunction.moebius k : ℝ) *
            (((rho d : ℝ) / (2 * (d : ℝ))) *
              (fiScaledCoprimeAreaSum x d k -
                ((Nat.totient d : ℝ) / (d : ℝ)) * (1 / (k : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4)))) +
          (∑ k ∈ K_sm, (ArithmeticFunction.moebius k : ℝ) *
            ((fiScaledCongCount x d k : ℝ) - ((rho d : ℝ) / (2 * (d : ℝ))) * fiScaledCoprimeAreaSum x d k)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k _; ring
      linarith
    rw [halg]
    have htri1 := abs_add_le
      ((∑ k ∈ K_lg, (ArithmeticFunction.moebius k : ℝ) * (fiScaledCongCount x d k : ℝ)) +
        C_main d * (S_mu - L_d) +
        (∑ k ∈ K_sm, (ArithmeticFunction.moebius k : ℝ) *
          (((rho d : ℝ) / (2 * (d : ℝ))) *
            (fiScaledCoprimeAreaSum x d k -
              ((Nat.totient d : ℝ) / (d : ℝ)) * (1 / (k : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4)))))
      (∑ k ∈ K_sm, (ArithmeticFunction.moebius k : ℝ) *
        ((fiScaledCongCount x d k : ℝ) - ((rho d : ℝ) / (2 * (d : ℝ))) * fiScaledCoprimeAreaSum x d k))
    have htri2 := abs_add_le
      ((∑ k ∈ K_lg, (ArithmeticFunction.moebius k : ℝ) * (fiScaledCongCount x d k : ℝ)) +
        C_main d * (S_mu - L_d))
      (∑ k ∈ K_sm, (ArithmeticFunction.moebius k : ℝ) *
        (((rho d : ℝ) / (2 * (d : ℝ))) *
          (fiScaledCoprimeAreaSum x d k -
            ((Nat.totient d : ℝ) / (d : ℝ)) * (1 / (k : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4))))
    have htri3 := abs_add_le
      (∑ k ∈ K_lg, (ArithmeticFunction.moebius k : ℝ) * (fiScaledCongCount x d k : ℝ))
      (C_main d * (S_mu - L_d))
    -- Bound each of the 4 pieces!
    have hb1 : |∑ k ∈ K_lg, (ArithmeticFunction.moebius k : ℝ) * (fiScaledCongCount x d k : ℝ)| ≤
        ∑ k ∈ K_lg, (fiScaledCongCount x d k : ℝ) := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul, mul_comm, abs_of_nonneg (Nat.cast_nonneg (fiScaledCongCount x d k))]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (abs_moebius_le_one k)
    have hb2 : |C_main d * (S_mu - L_d)| ≤ ((rho d : ℝ) / (d : ℝ)) * x ^ ((3 : ℝ) / 4) / (K₀ : ℝ) := by
      rw [abs_mul, abs_of_nonneg (hCmain_le d hd).1]
      have htail := abs_sum_odd_coprime_moebius_div_sq_sub_le hd_sqf hd_odd K₀ hK₀_1
      calc C_main d * |S_mu - L_d|
          ≤ (((rho d : ℝ) / (2 * (d : ℝ))) * x ^ ((3 : ℝ) / 4)) * (2 / (K₀ : ℝ)) :=
            mul_le_mul (hCmain_le d hd).2 htail (abs_nonneg _) (by positivity)
        _ = ((rho d : ℝ) / (d : ℝ)) * x ^ ((3 : ℝ) / 4) / (K₀ : ℝ) := by ring
    have hb3 : |∑ k ∈ K_sm, (ArithmeticFunction.moebius k : ℝ) *
          (((rho d : ℝ) / (2 * (d : ℝ))) *
            (fiScaledCoprimeAreaSum x d k -
              ((Nat.totient d : ℝ) / (d : ℝ)) * (1 / (k : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4)))| ≤
        ((rho d : ℝ) * (d.divisors.card : ℝ) / (2 * (d : ℝ))) * Real.sqrt x * (Real.log x + 2) := by
      calc _ ≤ ∑ k ∈ K_sm,
              (((rho d : ℝ) * (d.divisors.card : ℝ) / (2 * (d : ℝ))) * Real.sqrt x) * ((1 : ℝ) / (k : ℝ)) := by
            refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k hk => ?_)
            rcases Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1 with ⟨hk1, _⟩
            rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (rho d : ℝ) / (2 * (d : ℝ)))]
            have harea := abs_fiScaledCoprimeAreaSum_sub_le hx1 hd_sqf hk1
            have hm1 := mul_le_of_le_one_left (by positivity) (abs_moebius_le_one k)
            have hm2 := mul_le_mul_of_nonneg_left harea (by positivity : (0 : ℝ) ≤ (rho d : ℝ) / (2 * (d : ℝ)))
            have hrew : ((rho d : ℝ) / (2 * (d : ℝ))) * ((d.divisors.card : ℝ) * (Real.sqrt x / (k : ℝ))) =
                (((rho d : ℝ) * (d.divisors.card : ℝ) / (2 * (d : ℝ))) * Real.sqrt x) * ((1 : ℝ) / (k : ℝ)) := by ring
            linarith [mul_le_mul_of_nonneg_right (abs_moebius_le_one k)
              (by positivity : (0 : ℝ) ≤ ((rho d : ℝ) / (2 * (d : ℝ))) *
                |fiScaledCoprimeAreaSum x d k - ((Nat.totient d : ℝ) / (d : ℝ)) * (1 / (k : ℝ) ^ 2) * fiIntegral * x ^ ((3 : ℝ) / 4)|)]
        _ ≤ ∑ k ∈ Finset.Icc 1 K₀,
              (((rho d : ℝ) * (d.divisors.card : ℝ) / (2 * (d : ℝ))) * Real.sqrt x) * ((1 : ℝ) / (k : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ = (((rho d : ℝ) * (d.divisors.card : ℝ) / (2 * (d : ℝ))) * Real.sqrt x) *
              (∑ k ∈ Finset.Icc 1 K₀, (1 : ℝ) / (k : ℝ)) := by rw [← Finset.mul_sum]
        _ ≤ (((rho d : ℝ) * (d.divisors.card : ℝ) / (2 * (d : ℝ))) * Real.sqrt x) * (Real.log x + 2) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hh := sum_Icc_one_div_le_log_add_one K₀ hK₀_1
            have hlogK : Real.log (K₀ : ℝ) ≤ Real.log x :=
              Real.log_le_log (by exact_mod_cast hK₀_1)
                (le_trans hK₀_ub (le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3 : ℝ) / 500 ≤ 1))
                  (by rw [Real.rpow_one])))
            linarith
    have hb4 : |∑ k ∈ K_sm, (ArithmeticFunction.moebius k : ℝ) *
          ((fiScaledCongCount x d k : ℝ) - ((rho d : ℝ) / (2 * (d : ℝ))) * fiScaledCoprimeAreaSum x d k)| ≤
        ∑ k ∈ K_sm,
          |(fiScaledCongCount x d k : ℝ) - ((rho d : ℝ) / (2 * (d : ℝ))) * fiScaledCoprimeAreaSum x d k| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (abs_moebius_le_one k)
    linarith
  -- Now sum each of the 4 pieces over d ∈ S!
  have hS1 : ∀ d ∈ S, 1 ≤ d := fun d hd => by have := (hS d hd).1; omega
  -- Piece (I): Large k > K₀
  have hPiece1 : (∑ d ∈ S, ∑ k ∈ (Finset.Icc (K₀ + 1) B_all).filter (fun k => Odd k ∧ Nat.Coprime k d),
      (fiScaledCongCount x d k : ℝ)) ≤ 2 * C_lk * x ^ ((1491 : ℝ) / 2000) := by
    refine le_trans (hlk x hx16 S K₀ hK₀_1 hS1) ?_
    have hK_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast hK₀_1
    have hdiv : x ^ ((3 : ℝ) / 4 + (1 : ℝ) / 2000) / (K₀ : ℝ) ≤ 2 * x ^ ((1491 : ℝ) / 2000) := by
      rw [div_le_iff₀ hK_pos]
      calc x ^ ((3 : ℝ) / 4 + (1 : ℝ) / 2000)
          = x ^ ((1489 : ℝ) / 2000) * x ^ ((3 : ℝ) / 500) := by
            rw [← Real.rpow_add hx_pos]; norm_num
        _ ≤ x ^ ((1491 : ℝ) / 2000) * x ^ ((3 : ℝ) / 500) :=
            mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by positivity)
        _ = (2 * x ^ ((1491 : ℝ) / 2000)) * ((1 / 2 : ℝ) * x ^ ((3 : ℝ) / 500)) := by ring
        _ ≤ (2 * x ^ ((1491 : ℝ) / 2000)) * (K₀ : ℝ) :=
            mul_le_mul_of_nonneg_left hK₀_lb (by positivity)
    calc C_lk * (x ^ ((3 : ℝ) / 4 + (1 : ℝ) / 2000) / (K₀ : ℝ))
        ≤ C_lk * (2 * x ^ ((1491 : ℝ) / 2000)) := mul_le_mul_of_nonneg_left hdiv hClk_pos.le
      _ = 2 * C_lk * x ^ ((1491 : ℝ) / 2000) := by ring
  -- Helper bound: ∑_{d ∈ S} rho d ≤ 8004 * x^(1005/2000) and ∑_{d ∈ S} rho d / d ≤ 16008 * x^(1/2000)!
  have hD₁_lb : (1 / 2 : ℝ) * x ^ ((247 : ℝ) / 500) ≤ (D₁ : ℝ) := by
    have hD₁_ge50 : (50 : ℝ) ≤ x ^ ((247 : ℝ) / 500) :=
      le_trans hexp4_ge (le_trans (Real.exp_le_exp.mpr (by norm_num)) (hx_pow_ge ((247 : ℝ) / 500) (by norm_num)))
    have hlt := Nat.lt_floor_add_one (x ^ ((247 : ℝ) / 500))
    have hle : (⌊x ^ ((247 : ℝ) / 500)⌋₊ : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD₁_lo
    linarith
  have hD₁_pos : (0 : ℝ) < (D₁ : ℝ) := lt_of_lt_of_le (by positivity) hD₁_lb
  have hD₁_1 : 1 ≤ D₁ := by
    have hD₁_ge50 : (50 : ℝ) ≤ x ^ ((247 : ℝ) / 500) :=
      le_trans hexp4_ge (le_trans (Real.exp_le_exp.mpr (by norm_num)) (hx_pow_ge ((247 : ℝ) / 500) (by norm_num)))
    exact le_trans (Nat.le_floor (by linarith : (1 : ℝ) ≤ x ^ ((247 : ℝ) / 500))) hD₁_lo
  have hsum_rho_S : (∑ d ∈ S, (rho d : ℝ)) ≤ 2 * (D₁ : ℝ) * (Real.log x + 2) := by
    have hS_sub : ∀ d ∈ S, d ∈ Finset.Icc 1 (2 * D₁) ∧ Squarefree d ∧ Odd d := by
      intro d hd; rcases hS d hd with ⟨h1, h2, h3, h4⟩
      exact ⟨Finset.mem_Icc.mpr ⟨by omega, h2⟩, h3, h4⟩
    have h1 := sum_rho_odd_sqf_le (D := 2 * D₁) (by omega) hS_sub
    have h2D_le : ((2 * D₁ : ℕ) : ℝ) ≤ 2 * x := by
      push_cast
      have : x ^ ((251 : ℝ) / 500) ≤ x := by
        calc x ^ ((251 : ℝ) / 500) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
          _ = x := Real.rpow_one x
      linarith
    have hlog2D : Real.log ((2 * D₁ : ℕ) : ℝ) + 1 ≤ Real.log x + 2 := by
      have hlog2 : Real.log 2 ≤ 1 := by
        have hexp1_gt : (2 : ℝ) ≤ Real.exp 1 := le_of_lt (lt_trans (by norm_num) Real.exp_one_gt_d9)
        have h := Real.log_le_log (by norm_num) hexp1_gt
        rwa [Real.log_exp] at h
      have hl := Real.log_le_log (by positivity) h2D_le
      rw [Real.log_mul (by norm_num) hx_pos.ne'] at hl
      linarith
    push_cast at h1 hlog2D
    exact le_trans h1 (mul_le_mul_of_nonneg_left hlog2D (by positivity))
  have hsum_rho_div_d : (∑ d ∈ S, (rho d : ℝ) / (d : ℝ)) ≤ 8004 * x ^ ((1 : ℝ) / 2000) := by
    calc (∑ d ∈ S, (rho d : ℝ) / (d : ℝ))
        ≤ ∑ d ∈ S, (rho d : ℝ) / (D₁ : ℝ) := by
          apply Finset.sum_le_sum; intro d hd
          have hd_gt : (D₁ : ℝ) ≤ (d : ℝ) := by have := (hS d hd).1; exact_mod_cast (by omega : D₁ ≤ d)
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hD₁_pos hd_gt
      _ = (∑ d ∈ S, (rho d : ℝ)) / (D₁ : ℝ) := (Finset.sum_div _ _ _).symm
      _ ≤ (2 * (D₁ : ℝ) * (Real.log x + 2)) / (D₁ : ℝ) :=
          div_le_div_of_nonneg_right hsum_rho_S hD₁_pos.le
      _ = 2 * (Real.log x + 2) := by field_simp [hD₁_pos.ne']
      _ ≤ 8004 * x ^ ((1 : ℝ) / 2000) := by linarith
  -- Piece (II): Mobius tail ∑_{d ∈ S} (rho d / d) * x^(3/4) / K₀ ≤ 16008 * x^(1491/2000)
  have hPiece2 : (∑ d ∈ S, ((rho d : ℝ) / (d : ℝ)) * x ^ ((3 : ℝ) / 4) / (K₀ : ℝ)) ≤
      16008 * x ^ ((1491 : ℝ) / 2000) := by
    have heq : (∑ d ∈ S, ((rho d : ℝ) / (d : ℝ)) * x ^ ((3 : ℝ) / 4) / (K₀ : ℝ)) =
        (∑ d ∈ S, (rho d : ℝ) / (d : ℝ)) * (x ^ ((3 : ℝ) / 4) / (K₀ : ℝ)) := by
      rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro _ _; ring
    rw [heq]
    have hK_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast hK₀_1
    have hdiv : x ^ ((3 : ℝ) / 4) / (K₀ : ℝ) ≤ 2 * x ^ ((1488 : ℝ) / 2000) := by
      rw [div_le_iff₀ hK_pos]
      calc x ^ ((3 : ℝ) / 4) = (2 * x ^ ((1488 : ℝ) / 2000)) * ((1 / 2 : ℝ) * x ^ ((3 : ℝ) / 500)) := by
            have : x ^ ((1488 : ℝ) / 2000) * x ^ ((3 : ℝ) / 500) = x ^ ((3 : ℝ) / 4) := by
              rw [← Real.rpow_add hx_pos]; norm_num
            linarith
        _ ≤ (2 * x ^ ((1488 : ℝ) / 2000)) * (K₀ : ℝ) :=
            mul_le_mul_of_nonneg_left hK₀_lb (by positivity)
    calc (∑ d ∈ S, (rho d : ℝ) / (d : ℝ)) * (x ^ ((3 : ℝ) / 4) / (K₀ : ℝ))
        ≤ (8004 * x ^ ((1 : ℝ) / 2000)) * (2 * x ^ ((1488 : ℝ) / 2000)) :=
          mul_le_mul hsum_rho_div_d hdiv (by positivity) (by positivity)
      _ = 16008 * (x ^ ((1 : ℝ) / 2000) * x ^ ((1488 : ℝ) / 2000)) := by ring
      _ = 16008 * x ^ ((1489 : ℝ) / 2000) := by rw [← Real.rpow_add hx_pos]; norm_num
      _ ≤ 16008 * x ^ ((1491 : ℝ) / 2000) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by norm_num)
  -- Piece (III): Area approx ∑_{d ∈ S} (rho d * tau d / (2 d)) * √x * (log x + 2) ≤ 40000000 * C_div * x^(1491/2000)
  have hPiece3 : (∑ d ∈ S, ((rho d : ℝ) * (d.divisors.card : ℝ) / (2 * (d : ℝ))) * Real.sqrt x * (Real.log x + 2)) ≤
      40000000 * C_div * x ^ ((1491 : ℝ) / 2000) := by
    have htau_S : ∀ d ∈ S, (d.divisors.card : ℝ) ≤ 2 * C_div * x ^ ((1 : ℝ) / 2000) := by
      intro d hd
      have hd1 : 1 ≤ d := hS1 d hd
      have hd_le : (d : ℝ) ≤ 2 * x := by
        have h1 : (d : ℝ) ≤ 2 * (D₁ : ℝ) := by exact_mod_cast (hS d hd).2.1
        have h2 : x ^ ((251 : ℝ) / 500) ≤ x := by
          calc x ^ ((251 : ℝ) / 500) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
            _ = x := Real.rpow_one x
        linarith
      calc (d.divisors.card : ℝ) ≤ C_div * (d : ℝ) ^ ((1 : ℝ) / 2000) := hdiv d hd1
        _ ≤ C_div * (2 * x) ^ ((1 : ℝ) / 2000) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hd_le (by norm_num)) hCdiv_pos.le
        _ = C_div * ((2 : ℝ) ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000)) := by
            rw [Real.mul_rpow (by norm_num) hx_pos.le]
        _ ≤ 2 * C_div * x ^ ((1 : ℝ) / 2000) := by
            have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 2000) ≤ 2 := by
              calc (2 : ℝ) ^ ((1 : ℝ) / 2000) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2
            have hcx : 0 ≤ C_div * x ^ ((1 : ℝ) / 2000) := by positivity
            nlinarith
    calc (∑ d ∈ S, ((rho d : ℝ) * (d.divisors.card : ℝ) / (2 * (d : ℝ))) * Real.sqrt x * (Real.log x + 2))
        ≤ ∑ d ∈ S, ((rho d : ℝ) / (d : ℝ)) * (C_div * x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2) * (4002 * x ^ ((1 : ℝ) / 2000))) := by
          apply Finset.sum_le_sum; intro d hd
          rw [Real.sqrt_eq_rpow]
          have h1 := htau_S d hd
          have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hS1 d hd
          have h2 : (rho d : ℝ) * (d.divisors.card : ℝ) / (2 * (d : ℝ)) ≤
              ((rho d : ℝ) / (d : ℝ)) * (C_div * x ^ ((1 : ℝ) / 2000)) := by
            have h3 : (d.divisors.card : ℝ) / 2 ≤ C_div * x ^ ((1 : ℝ) / 2000) := by linarith
            calc (rho d : ℝ) * (d.divisors.card : ℝ) / (2 * (d : ℝ))
                = ((rho d : ℝ) / (d : ℝ)) * ((d.divisors.card : ℝ) / 2) := by ring
              _ ≤ ((rho d : ℝ) / (d : ℝ)) * (C_div * x ^ ((1 : ℝ) / 2000)) :=
                  mul_le_mul_of_nonneg_left h3 (by positivity)
          have hnn_log : 0 ≤ Real.log x + 2 := by linarith
          have hmul1 := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx_pos.le ((1 : ℝ) / 2))
          have hmul2 := mul_le_mul hmul1 hlogx_le hnn_log (by positivity)
          linarith [show ((rho d : ℝ) / (d : ℝ)) * (C_div * x ^ ((1 : ℝ) / 2000)) * x ^ ((1 : ℝ) / 2) * (4002 * x ^ ((1 : ℝ) / 2000)) =
            ((rho d : ℝ) / (d : ℝ)) * (C_div * x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2) * (4002 * x ^ ((1 : ℝ) / 2000))) by ring]
      _ = (∑ d ∈ S, (rho d : ℝ) / (d : ℝ)) * (4002 * C_div * (x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2000))) := by
          rw [← Finset.sum_mul]; congr 1; ring
      _ ≤ (8004 * x ^ ((1 : ℝ) / 2000)) * (4002 * C_div * (x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2000))) :=
          mul_le_mul_of_nonneg_right hsum_rho_div_d (by positivity)
      _ = 32032008 * C_div * (x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2000)) := by ring
      _ = 32032008 * C_div * x ^ ((1003 : ℝ) / 2000) := by
          rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
      _ ≤ 40000000 * C_div * x ^ ((1491 : ℝ) / 2000) := by
          have hle : x ^ ((1003 : ℝ) / 2000) ≤ x ^ ((1491 : ℝ) / 2000) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
          have hnn : 0 ≤ x ^ ((1491 : ℝ) / 2000) := by positivity
          nlinarith
  -- Piece (IV): Small k ≤ K₀ congruence error via fiScaledCongCount_sub_area_eq_mobius, splitting e ≤ E₀ vs e > E₀!
  have hPiece4 : (∑ d ∈ S, ∑ k ∈ (Finset.Icc 1 K₀).filter (fun k => Odd k ∧ Nat.Coprime k d),
      |(fiScaledCongCount x d k : ℝ) - ((rho d : ℝ) / (2 * (d : ℝ))) * fiScaledCoprimeAreaSum x d k|) ≤
      (300000000 * C_div + 33000000 * C_ke) * x ^ ((1491 : ℝ) / 2000) := by
    let innerB (k e d : ℕ) : ℝ :=
      |∑ b' ∈ Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ)⌋₊,
        (rootCongCount (1 - (e * b') % 2) (k * (e * b') ^ 2) d
            ⌊Real.sqrt (x - ((k * (e * b') : ℕ) : ℝ) ^ 4) / (k : ℝ)⌋₊ -
          ((rho d : ℝ) / (2 * (d : ℝ))) *
            (Real.sqrt (x - ((k * (e * b') : ℕ) : ℝ) ^ 4) / (k : ℝ)))|
    have hpt4 : ∀ d ∈ S, ∀ k ∈ (Finset.Icc 1 K₀).filter (fun k => Odd k ∧ Nat.Coprime k d),
        |(fiScaledCongCount x d k : ℝ) - ((rho d : ℝ) / (2 * (d : ℝ))) * fiScaledCoprimeAreaSum x d k| ≤
          (∑ e ∈ d.divisors.filter (fun e => e ≤ E₀), innerB k e d) +
          (∑ e ∈ d.divisors.filter (fun e => E₀ < e), innerB k e d) := by
      intro d hd k hk
      rcases hS d hd with ⟨_, _, hd_sqf, hd_odd⟩
      rcases Finset.mem_filter.mp hk with ⟨hk_icc, _, hk_cop⟩
      rw [fiScaledCongCount_sub_area_eq_mobius hx1 hd_sqf hd_odd (Finset.mem_Icc.mp hk_icc).1 hk_cop]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine le_trans (Finset.sum_le_sum (g := fun e => innerB k e d) fun e _ => ?_) ?_
      · rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_moebius_le_one e)
      · have hsp := (Finset.sum_filter_add_sum_filter_not d.divisors (fun e => e ≤ E₀) (fun e => innerB k e d)).symm
        have hnot : d.divisors.filter (fun e => ¬ e ≤ E₀) = d.divisors.filter (fun e => E₀ < e) := by
          apply Finset.filter_congr; intro e _; exact not_le
        rw [hnot] at hsp
        exact le_of_eq hsp
    -- Subpiece (IV.a): Small e ≤ E₀: drop Coprime k d and e | d, note every e | d is Odd (since d is Odd!), swap sums to ∑_{k ≤ K₀, Odd k} ∑_{e ≤ E₀, Odd e} ∑_{d ∈ S} innerB k e d!
    have hIVa : (∑ d ∈ S, ∑ k ∈ (Finset.Icc 1 K₀).filter (fun k => Odd k ∧ Nat.Coprime k d),
          ∑ e ∈ d.divisors.filter (fun e => e ≤ E₀), innerB k e d) ≤
        33000000 * C_ke * x ^ ((1491 : ℝ) / 2000) := by
      set K_odd := (Finset.Icc 1 K₀).filter Odd
      set E_odd := (Finset.Icc 1 E₀).filter Odd
      have hsub_ke : ∀ d ∈ S,
          (∑ k ∈ (Finset.Icc 1 K₀).filter (fun k => Odd k ∧ Nat.Coprime k d),
            ∑ e ∈ d.divisors.filter (fun e => e ≤ E₀), innerB k e d) ≤
          ∑ k ∈ K_odd, ∑ e ∈ E_odd, innerB k e d := by
        intro d hd
        have hd_odd : Odd d := (hS d hd).2.2.2
        have hd_pos : 0 < d := hS1 d hd
        calc _ ≤ ∑ k ∈ K_odd, ∑ e ∈ d.divisors.filter (fun e => e ≤ E₀), innerB k e d := by
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
              intro k hk; simp only [K_odd, Finset.mem_filter] at hk ⊢; exact ⟨hk.1, hk.2.1⟩
          _ ≤ ∑ k ∈ K_odd, ∑ e ∈ E_odd, innerB k e d := by
              apply Finset.sum_le_sum; intro k _
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _)
              intro e he
              simp only [E_odd, Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors] at he ⊢
              have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos he.1.1 hd_pos
              have he_odd : Odd e := by
                rcases he.1.1 with ⟨q, hq⟩
                exact (Nat.odd_mul.mp (by rw [← hq]; exact hd_odd)).1
              exact ⟨⟨he1, he.2⟩, he_odd⟩
      calc _ ≤ ∑ d ∈ S, ∑ k ∈ K_odd, ∑ e ∈ E_odd, innerB k e d := Finset.sum_le_sum hsub_ke
        _ = ∑ k ∈ K_odd, ∑ e ∈ E_odd, ∑ d ∈ S, innerB k e d := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro k _
              exact Finset.sum_comm
        _ ≤ ∑ k ∈ K_odd, ∑ e ∈ E_odd,
              (C_ke * (x ^ ((1486 : ℝ) / 2000) / ((k : ℝ) * (e : ℝ)) + x ^ ((1462 : ℝ) / 2000))) := by
              apply Finset.sum_le_sum; intro k hk
              apply Finset.sum_le_sum; intro e he
              rcases Finset.mem_filter.mp hk with ⟨hk_icc, hk_odd⟩
              rcases Finset.mem_Icc.mp hk_icc with ⟨hk1, hk_ub⟩
              rcases Finset.mem_filter.mp he with ⟨he_icc, he_odd⟩
              rcases Finset.mem_Icc.mp he_icc with ⟨he1, he_ub⟩
              exact hke x hx D₁ S hD₁_lo hD₁_hi hS k e hk1 hk_ub hk_odd he1 he_ub he_odd
        _ ≤ ∑ k ∈ Finset.Icc 1 K₀, ∑ e ∈ Finset.Icc 1 E₀,
              (C_ke * (x ^ ((1486 : ℝ) / 2000) / ((k : ℝ) * (e : ℝ)) + x ^ ((1462 : ℝ) / 2000))) := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity) |>.trans ?_
              apply Finset.sum_le_sum; intro k _
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ ≤ 33000000 * C_ke * x ^ ((1491 : ℝ) / 2000) := by
              have hharmK : ∑ k ∈ Finset.Icc 1 K₀, (1 : ℝ) / (k : ℝ) ≤ 4002 * x ^ ((1 : ℝ) / 2000) := by
                have hh := sum_Icc_one_div_le_log_add_one K₀ hK₀_1
                have hlogK : Real.log (K₀ : ℝ) ≤ Real.log x :=
                  Real.log_le_log (by exact_mod_cast hK₀_1)
                    (le_trans hK₀_ub (le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3 : ℝ) / 500 ≤ 1))
                      (by rw [Real.rpow_one])))
                linarith
              have hharmE : ∑ e ∈ Finset.Icc 1 E₀, (1 : ℝ) / (e : ℝ) ≤ 4002 * x ^ ((1 : ℝ) / 2000) := by
                have hh := sum_Icc_one_div_le_log_add_one E₀ hE₀_1
                have hlogE : Real.log (E₀ : ℝ) ≤ Real.log x :=
                  Real.log_le_log (by exact_mod_cast hE₀_1)
                    (le_trans hE₀_ub (le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (4 : ℝ) / 500 ≤ 1))
                      (by rw [Real.rpow_one])))
                linarith
              have hexpand_gen : ∀ (K₁ E₁ : ℕ), 1 ≤ K₁ → 1 ≤ E₁ →
                  (∑ k ∈ Finset.Icc 1 K₁, ∑ e ∈ Finset.Icc 1 E₁,
                    (C_ke * (x ^ ((1486 : ℝ) / 2000) / ((k : ℝ) * (e : ℝ)) + x ^ ((1462 : ℝ) / 2000)))) =
                  C_ke * x ^ ((1486 : ℝ) / 2000) * (∑ k ∈ Finset.Icc 1 K₁, (1 : ℝ) / (k : ℝ)) *
                    (∑ e ∈ Finset.Icc 1 E₁, (1 : ℝ) / (e : ℝ)) +
                  C_ke * (K₁ : ℝ) * (E₁ : ℝ) * x ^ ((1462 : ℝ) / 2000) := by
                intro K₁ E₁ hK₁ hE₁
                have h1 : ∀ k ∈ Finset.Icc 1 K₁,
                    (∑ e ∈ Finset.Icc 1 E₁,
                      (C_ke * (x ^ ((1486 : ℝ) / 2000) / ((k : ℝ) * (e : ℝ)) + x ^ ((1462 : ℝ) / 2000)))) =
                    (C_ke * x ^ ((1486 : ℝ) / 2000) * ((1 : ℝ) / (k : ℝ))) *
                      (∑ e ∈ Finset.Icc 1 E₁, (1 : ℝ) / (e : ℝ)) +
                    C_ke * (E₁ : ℝ) * x ^ ((1462 : ℝ) / 2000) := by
                  intro k _
                  have hcE : ((Finset.Icc 1 E₁).card : ℝ) = (E₁ : ℝ) := by
                    rw [Nat.card_Icc]; exact_mod_cast (show E₁ + 1 - 1 = E₁ by omega)
                  trans (∑ e ∈ Finset.Icc 1 E₁,
                    ((C_ke * x ^ ((1486 : ℝ) / 2000) * ((1 : ℝ) / (k : ℝ))) * ((1 : ℝ) / (e : ℝ)) +
                     C_ke * x ^ ((1462 : ℝ) / 2000)))
                  · apply Finset.sum_congr rfl; intro e _; ring
                  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, hcE]; ring
                rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
                  Finset.sum_const, nsmul_eq_mul]
                have hcK : ((Finset.Icc 1 K₁).card : ℝ) = (K₁ : ℝ) := by
                  rw [Nat.card_Icc]; exact_mod_cast (show K₁ + 1 - 1 = K₁ by omega)
                rw [hcK]; ring
              rw [hexpand_gen K₀ E₀ hK₀_1 hE₀_1]
              have h1 : C_ke * x ^ ((1486 : ℝ) / 2000) * (∑ k ∈ Finset.Icc 1 K₀, (1 : ℝ) / (k : ℝ)) *
                  (∑ e ∈ Finset.Icc 1 E₀, (1 : ℝ) / (e : ℝ)) ≤
                  16016004 * C_ke * x ^ ((1488 : ℝ) / 2000) := by
                have hnnK : 0 ≤ ∑ k ∈ Finset.Icc 1 K₀, (1 : ℝ) / (k : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
                have hnnE : 0 ≤ ∑ e ∈ Finset.Icc 1 E₀, (1 : ℝ) / (e : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
                calc C_ke * x ^ ((1486 : ℝ) / 2000) * (∑ k ∈ Finset.Icc 1 K₀, (1 : ℝ) / (k : ℝ)) *
                      (∑ e ∈ Finset.Icc 1 E₀, (1 : ℝ) / (e : ℝ))
                    ≤ C_ke * x ^ ((1486 : ℝ) / 2000) * (4002 * x ^ ((1 : ℝ) / 2000)) * (4002 * x ^ ((1 : ℝ) / 2000)) := by gcongr
                  _ = 16016004 * C_ke * (x ^ ((1486 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000)) := by ring
                  _ = 16016004 * C_ke * x ^ ((1488 : ℝ) / 2000) := by
                      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
              have h2 : C_ke * (K₀ : ℝ) * (E₀ : ℝ) * x ^ ((1462 : ℝ) / 2000) ≤
                  C_ke * x ^ ((1490 : ℝ) / 2000) := by
                calc C_ke * (K₀ : ℝ) * (E₀ : ℝ) * x ^ ((1462 : ℝ) / 2000)
                    ≤ C_ke * x ^ ((3 : ℝ) / 500) * x ^ ((4 : ℝ) / 500) * x ^ ((1462 : ℝ) / 2000) := by gcongr
                  _ = C_ke * (x ^ ((3 : ℝ) / 500) * x ^ ((4 : ℝ) / 500) * x ^ ((1462 : ℝ) / 2000)) := by ring
                  _ = C_ke * x ^ ((1490 : ℝ) / 2000) := by
                      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
              have hle1 : x ^ ((1488 : ℝ) / 2000) ≤ x ^ ((1491 : ℝ) / 2000) :=
                Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
              have hle2 : x ^ ((1490 : ℝ) / 2000) ≤ x ^ ((1491 : ℝ) / 2000) :=
                Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
              have hnn : 0 ≤ C_ke * x ^ ((1491 : ℝ) / 2000) := by positivity
              nlinarith
    -- Subpiece (IV.b): Large e > E₀: for each b' ≤ ⌊x^(1/4) / (k * e)⌋₊, term ≤ 2 * rho d, so innerB k e d ≤ (x^(1/4) / (k * E₀)) * (2 * rho d)!
    have hIVb : (∑ d ∈ S, ∑ k ∈ (Finset.Icc 1 K₀).filter (fun k => Odd k ∧ Nat.Coprime k d),
          ∑ e ∈ d.divisors.filter (fun e => E₀ < e), innerB k e d) ≤
        300000000 * C_div * x ^ ((1491 : ℝ) / 2000) := by
      have htau_S : ∀ d ∈ S, (d.divisors.card : ℝ) ≤ 2 * C_div * x ^ ((1 : ℝ) / 2000) := by
        intro d hd
        have hd1 : 1 ≤ d := hS1 d hd
        have hd_le : (d : ℝ) ≤ 2 * x := by
          have h1 : (d : ℝ) ≤ 2 * (D₁ : ℝ) := by exact_mod_cast (hS d hd).2.1
          have h2 : x ^ ((251 : ℝ) / 500) ≤ x := by
            calc x ^ ((251 : ℝ) / 500) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
              _ = x := Real.rpow_one x
          linarith
        calc (d.divisors.card : ℝ) ≤ C_div * (d : ℝ) ^ ((1 : ℝ) / 2000) := hdiv d hd1
          _ ≤ C_div * (2 * x) ^ ((1 : ℝ) / 2000) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hd_le (by norm_num)) hCdiv_pos.le
          _ = C_div * ((2 : ℝ) ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000)) := by
              rw [Real.mul_rpow (by norm_num) hx_pos.le]
          _ ≤ 2 * C_div * x ^ ((1 : ℝ) / 2000) := by
              have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 2000) ≤ 2 := by
                calc (2 : ℝ) ^ ((1 : ℝ) / 2000) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  _ = 2 := Real.rpow_one 2
              have hcx : 0 ≤ C_div * x ^ ((1 : ℝ) / 2000) := by positivity
              nlinarith
      have hinner_triv : ∀ d ∈ S, ∀ k ∈ Finset.Icc 1 K₀, ∀ e ∈ d.divisors.filter (fun e => E₀ < e),
          innerB k e d ≤ (2 * (rho d : ℝ) * (x ^ ((1 : ℝ) / 4) / (E₀ : ℝ))) * ((1 : ℝ) / (k : ℝ)) := by
        intro d hd k hk e he
        have hd1 : 1 ≤ d := hS1 d hd
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have he_gt : (E₀ : ℝ) ≤ (e : ℝ) := by
          have := (Finset.mem_filter.mp he).2
          exact_mod_cast (by omega : E₀ ≤ e)
        have hE_pos : (0 : ℝ) < (E₀ : ℝ) := by exact_mod_cast hE₀_1
        dsimp only [innerB]
        calc |∑ b' ∈ Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ)⌋₊, _|
            ≤ ∑ b' ∈ Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ)⌋₊,
                |rootCongCount (1 - (e * b') % 2) (k * (e * b') ^ 2) d
                    ⌊Real.sqrt (x - ((k * (e * b') : ℕ) : ℝ) ^ 4) / (k : ℝ)⌋₊ -
                  ((rho d : ℝ) / (2 * (d : ℝ))) *
                    (Real.sqrt (x - ((k * (e * b') : ℕ) : ℝ) ^ 4) / (k : ℝ))| :=
                Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _b' ∈ Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ)⌋₊, (2 * (rho d : ℝ)) := by
                apply Finset.sum_le_sum; intro b' _
                exact abs_rootCongCount_sub_main_le hd1 _ _ (by positivity)
          _ = ((Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ)⌋₊).card : ℝ) * (2 * (rho d : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (x ^ ((1 : ℝ) / 4) / ((k : ℝ) * (E₀ : ℝ))) * (2 * (rho d : ℝ)) := by
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                have hc : (Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ)⌋₊).card ≤
                    ⌊Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ)⌋₊ := by rw [Nat.card_Icc]; omega
                have hcR : ((Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ)⌋₊).card : ℝ) ≤
                    Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ) :=
                  le_trans (by exact_mod_cast hc) (Nat.floor_le (by positivity))
                have hsqrt4_x : Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
                  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; norm_num
                have hcR2 : ((Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ)⌋₊).card : ℝ) ≤
                    x ^ ((1 : ℝ) / 4) / ((k : ℝ) * (e : ℝ)) := by
                  calc ((Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ)⌋₊).card : ℝ)
                      ≤ Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ) := hcR
                    _ = x ^ ((1 : ℝ) / 4) / ((k : ℝ) * (e : ℝ)) := by rw [hsqrt4_x]; push_cast; rfl
                have hke : (k : ℝ) * (E₀ : ℝ) ≤ (k : ℝ) * (e : ℝ) := mul_le_mul_of_nonneg_left he_gt hk_pos.le
                have hdiv : x ^ ((1 : ℝ) / 4) / ((k : ℝ) * (e : ℝ)) ≤ x ^ ((1 : ℝ) / 4) / ((k : ℝ) * (E₀ : ℝ)) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hke
                exact le_trans hcR2 hdiv
          _ = (2 * (rho d : ℝ) * (x ^ ((1 : ℝ) / 4) / (E₀ : ℝ))) * ((1 : ℝ) / (k : ℝ)) := by ring
      have hharmK : ∑ k ∈ Finset.Icc 1 K₀, (1 : ℝ) / (k : ℝ) ≤ 4002 * x ^ ((1 : ℝ) / 2000) := by
        have hh := sum_Icc_one_div_le_log_add_one K₀ hK₀_1
        have hlogK : Real.log (K₀ : ℝ) ≤ Real.log x :=
          Real.log_le_log (by exact_mod_cast hK₀_1)
            (le_trans hK₀_ub (le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3 : ℝ) / 500 ≤ 1))
              (by rw [Real.rpow_one])))
        linarith
      have hdivE : x ^ ((1 : ℝ) / 4) / (E₀ : ℝ) ≤ 2 * x ^ ((484 : ℝ) / 2000) := by
        have hE_pos : (0 : ℝ) < (E₀ : ℝ) := by exact_mod_cast hE₀_1
        rw [div_le_iff₀ hE_pos]
        calc x ^ ((1 : ℝ) / 4) = (2 * x ^ ((484 : ℝ) / 2000)) * ((1 / 2 : ℝ) * x ^ ((4 : ℝ) / 500)) := by
              have : x ^ ((484 : ℝ) / 2000) * x ^ ((4 : ℝ) / 500) = x ^ ((1 : ℝ) / 4) := by
                rw [← Real.rpow_add hx_pos]; norm_num
              linarith
          _ ≤ (2 * x ^ ((484 : ℝ) / 2000)) * (E₀ : ℝ) := mul_le_mul_of_nonneg_left hE₀_lb (by positivity)
      calc (∑ d ∈ S, ∑ k ∈ (Finset.Icc 1 K₀).filter (fun k => Odd k ∧ Nat.Coprime k d),
              ∑ e ∈ d.divisors.filter (fun e => E₀ < e), innerB k e d)
          ≤ ∑ d ∈ S, ∑ k ∈ Finset.Icc 1 K₀,
              (d.divisors.card : ℝ) * ((2 * (rho d : ℝ) * (x ^ ((1 : ℝ) / 4) / (E₀ : ℝ))) * ((1 : ℝ) / (k : ℝ))) := by
              apply Finset.sum_le_sum; intro d hd
              refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)) ?_
              apply Finset.sum_le_sum; intro k hk
              calc ∑ e ∈ d.divisors.filter (fun e => E₀ < e), innerB k e d
                  ≤ ∑ _e ∈ d.divisors.filter (fun e => E₀ < e),
                      ((2 * (rho d : ℝ) * (x ^ ((1 : ℝ) / 4) / (E₀ : ℝ))) * ((1 : ℝ) / (k : ℝ))) :=
                      Finset.sum_le_sum (fun e he => hinner_triv d hd k hk e he)
                _ = ((d.divisors.filter (fun e => E₀ < e)).card : ℝ) *
                      ((2 * (rho d : ℝ) * (x ^ ((1 : ℝ) / 4) / (E₀ : ℝ))) * ((1 : ℝ) / (k : ℝ))) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (d.divisors.card : ℝ) *
                      ((2 * (rho d : ℝ) * (x ^ ((1 : ℝ) / 4) / (E₀ : ℝ))) * ((1 : ℝ) / (k : ℝ))) :=
                      mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) (by positivity)
        _ ≤ ∑ d ∈ S, (rho d : ℝ) * (32016 * C_div * x ^ ((486 : ℝ) / 2000)) := by
              apply Finset.sum_le_sum; intro d hd
              rw [← Finset.mul_sum, ← Finset.mul_sum]
              have h1 := htau_S d hd
              have hrho_nn : (0 : ℝ) ≤ (rho d : ℝ) := Nat.cast_nonneg _
              have hnnK : 0 ≤ ∑ k ∈ Finset.Icc 1 K₀, (1 : ℝ) / (k : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
              calc (d.divisors.card : ℝ) * ((2 * (rho d : ℝ) * (x ^ ((1 : ℝ) / 4) / (E₀ : ℝ))) *
                      (∑ k ∈ Finset.Icc 1 K₀, (1 : ℝ) / (k : ℝ)))
                  ≤ (2 * C_div * x ^ ((1 : ℝ) / 2000)) * ((2 * (rho d : ℝ) * (2 * x ^ ((484 : ℝ) / 2000))) *
                      (4002 * x ^ ((1 : ℝ) / 2000))) := by gcongr
                _ = (rho d : ℝ) * (32016 * C_div * (x ^ ((1 : ℝ) / 2000) * x ^ ((484 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000))) := by ring
                _ = (rho d : ℝ) * (32016 * C_div * x ^ ((486 : ℝ) / 2000)) := by
                    rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
        _ = (∑ d ∈ S, (rho d : ℝ)) * (32016 * C_div * x ^ ((486 : ℝ) / 2000)) := (Finset.sum_mul _ _ _).symm
        _ ≤ (8004 * x ^ ((1005 : ℝ) / 2000)) * (32016 * C_div * x ^ ((486 : ℝ) / 2000)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              calc (∑ d ∈ S, (rho d : ℝ)) ≤ 2 * (D₁ : ℝ) * (Real.log x + 2) := hsum_rho_S
                _ ≤ 2 * x ^ ((251 : ℝ) / 500) * (4002 * x ^ ((1 : ℝ) / 2000)) := by
                      have hnn : 0 ≤ Real.log x + 2 := by linarith
                      gcongr
                _ = 8004 * (x ^ ((251 : ℝ) / 500) * x ^ ((1 : ℝ) / 2000)) := by ring
                _ = 8004 * x ^ ((1005 : ℝ) / 2000) := by rw [← Real.rpow_add hx_pos]; norm_num
        _ = 256256064 * C_div * (x ^ ((1005 : ℝ) / 2000) * x ^ ((486 : ℝ) / 2000)) := by ring
        _ = 256256064 * C_div * x ^ ((1491 : ℝ) / 2000) := by rw [← Real.rpow_add hx_pos]; norm_num
        _ ≤ 300000000 * C_div * x ^ ((1491 : ℝ) / 2000) := by
              have : 0 ≤ C_div * x ^ ((1491 : ℝ) / 2000) := by positivity
              linarith
    calc (∑ d ∈ S, ∑ k ∈ (Finset.Icc 1 K₀).filter (fun k => Odd k ∧ Nat.Coprime k d),
            |(fiScaledCongCount x d k : ℝ) - ((rho d : ℝ) / (2 * (d : ℝ))) * fiScaledCoprimeAreaSum x d k|)
        ≤ ∑ d ∈ S, ∑ k ∈ (Finset.Icc 1 K₀).filter (fun k => Odd k ∧ Nat.Coprime k d),
            ((∑ e ∈ d.divisors.filter (fun e => e ≤ E₀), innerB k e d) +
             (∑ e ∈ d.divisors.filter (fun e => E₀ < e), innerB k e d)) :=
            Finset.sum_le_sum (fun d hd => Finset.sum_le_sum (fun k hk => hpt4 d hd k hk))
      _ = (∑ d ∈ S, ∑ k ∈ (Finset.Icc 1 K₀).filter (fun k => Odd k ∧ Nat.Coprime k d),
            ∑ e ∈ d.divisors.filter (fun e => e ≤ E₀), innerB k e d) +
          (∑ d ∈ S, ∑ k ∈ (Finset.Icc 1 K₀).filter (fun k => Odd k ∧ Nat.Coprime k d),
            ∑ e ∈ d.divisors.filter (fun e => E₀ < e), innerB k e d) := by
            simp_rw [Finset.sum_add_distrib]
      _ ≤ (300000000 * C_div + 33000000 * C_ke) * x ^ ((1491 : ℝ) / 2000) := by linarith
  calc (∑ d ∈ S, |fiCongCount x d - fiLocalDensity d * fiMainScale x|)
      ≤ ∑ d ∈ S,
          ((∑ k ∈ (Finset.Icc (K₀ + 1) B_all).filter (fun k => Odd k ∧ Nat.Coprime k d),
              (fiScaledCongCount x d k : ℝ)) +
           (((rho d : ℝ) / (d : ℝ)) * x ^ ((3 : ℝ) / 4) / (K₀ : ℝ)) +
           (((rho d : ℝ) * (d.divisors.card : ℝ) / (2 * (d : ℝ))) * Real.sqrt x * (Real.log x + 2)) +
           (∑ k ∈ (Finset.Icc 1 K₀).filter (fun k => Odd k ∧ Nat.Coprime k d),
              |(fiScaledCongCount x d k : ℝ) - ((rho d : ℝ) / (2 * (d : ℝ))) * fiScaledCoprimeAreaSum x d k|)) :=
          Finset.sum_le_sum hpointwise_decomp
    _ = (∑ d ∈ S, ∑ k ∈ (Finset.Icc (K₀ + 1) B_all).filter (fun k => Odd k ∧ Nat.Coprime k d),
            (fiScaledCongCount x d k : ℝ)) +
        (∑ d ∈ S, ((rho d : ℝ) / (d : ℝ)) * x ^ ((3 : ℝ) / 4) / (K₀ : ℝ)) +
        (∑ d ∈ S, ((rho d : ℝ) * (d.divisors.card : ℝ) / (2 * (d : ℝ))) * Real.sqrt x * (Real.log x + 2)) +
        (∑ d ∈ S, ∑ k ∈ (Finset.Icc 1 K₀).filter (fun k => Odd k ∧ Nat.Coprime k d),
            |(fiScaledCongCount x d k : ℝ) - ((rho d : ℝ) / (2 * (d : ℝ))) * fiScaledCoprimeAreaSum x d k|) := by
          simp_rw [Finset.sum_add_distrib]
    _ ≤ 400000000 * (C_div + C_div ^ 2 + C_lk + C_ke + 1) * x ^ ((1491 : ℝ) / 2000) := by
          have hx_nn : 0 ≤ x ^ ((1491 : ℝ) / 2000) := by positivity
          have hc2 : 0 ≤ C_div ^ 2 := sq_nonneg C_div
          nlinarith [hPiece1, hPiece2, hPiece3, hPiece4, hCdiv_pos, hClk_pos, hCke_pos]

/-! ### Section 3: Main Extended L1 Type I Theorem Beyond `x^(1/2)` -/

/-- Extended L1 Type I Level-of-Distribution for `fiOddRep` up to `D = x^(251/500) = x^(0.502) > x^(1/2)`:
There exist constants `C_ext > 0` and `X_ext ≥ 16` such that for all `x ≥ X_ext` and any
finite set `S` of odd squarefree moduli `d ≤ ⌊x^(251/500)⌋₊`:
`∑_{d ∈ S} |fiCongCount x d - fiLocalDensity d * fiMainScale x| ≤ C_ext * x^(373/500)`.
(Notice `373 / 500 = 0.746 = 3/4 - 1/250`, giving an explicit power saving of `x^(1/250)` over `x^(3/4)`
at level `D = x^(1/2 + 1/500)`!) -/
theorem fiCongCount_typeI_extended :
    ∃ C_ext X_ext : ℝ, 0 < C_ext ∧ 16 ≤ X_ext ∧
      ∀ x : ℝ, X_ext ≤ x →
        ∀ S : Finset ℕ,
          (∀ d ∈ S, d ∈ Finset.Icc 1 ⌊x ^ ((251 : ℝ) / 500)⌋₊ ∧ Squarefree d ∧ Odd d) →
          (∑ d ∈ S, |fiCongCount x d - fiLocalDensity d * fiMainScale x|) ≤
            C_ext * x ^ ((373 : ℝ) / 500) := by
  obtain ⟨C_sm, hCsm_pos, hsm⟩ := sum_small_moduli_typeI_le
  obtain ⟨C_dy, hCdy_pos, hdy⟩ := sum_dyadic_block_typeI_le
  refine ⟨C_sm + 10000 * C_dy, Real.exp 2000, by positivity, ?_, fun x hx S hS => ?_⟩
  · have := Real.add_one_le_exp (2000 : ℝ); linarith
  have hexp2000 : (2000 : ℝ) < Real.exp 2000 := by
    have := Real.add_one_le_exp (2000 : ℝ); linarith
  have hx16 : 16 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  set D_lo : ℕ := ⌊x ^ ((247 : ℝ) / 500)⌋₊
  set D_hi : ℕ := ⌊x ^ ((251 : ℝ) / 500)⌋₊
  have hDlo_1 : 1 ≤ D_lo := Nat.le_floor (Real.one_le_rpow hx1 (by norm_num))
  -- Split S into S_sm (d ≤ D_lo) and S_lg (D_lo < d ≤ D_hi)
  set S_sm := S.filter (fun d => d ≤ D_lo)
  set S_lg := S.filter (fun d => D_lo < d)
  have hsplit_S : (∑ d ∈ S, |fiCongCount x d - fiLocalDensity d * fiMainScale x|) =
      (∑ d ∈ S_sm, |fiCongCount x d - fiLocalDensity d * fiMainScale x|) +
      (∑ d ∈ S_lg, |fiCongCount x d - fiLocalDensity d * fiMainScale x|) := by
    have h1 := (Finset.sum_filter_add_sum_filter_not S (fun d => d ≤ D_lo)
      (fun d => |fiCongCount x d - fiLocalDensity d * fiMainScale x|)).symm
    have hnot : S.filter (fun d => ¬ d ≤ D_lo) = S_lg := by
      ext d; simp only [S_lg, Finset.mem_filter]
      constructor <;> intro h <;> exact ⟨h.1, by have := h.2; omega⟩
    rw [hnot] at h1; exact h1
  rw [hsplit_S]
  have hsm_bound : (∑ d ∈ S_sm, |fiCongCount x d - fiLocalDensity d * fiMainScale x|) ≤
      C_sm * x ^ ((373 : ℝ) / 500) := by
    apply hsm x hx16 S_sm
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdS, hd_le⟩
    rcases hS d hdS with ⟨hd_icc, hd_sqf, hd_odd⟩
    exact ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd_icc).1, hd_le⟩, hd_sqf, hd_odd⟩
  -- Cover S_lg by dyadic blocks S_j := S_lg.filter (fun d => D_lo * 2^j < d ∧ d ≤ D_lo * 2^(j + 1)) for j ∈ range J
  set J : ℕ := Nat.log 2 D_hi + 1
  have hpow_gt : D_hi < D_lo * 2 ^ J := by
    have h1 : D_hi < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) D_hi
    calc D_hi < 2 ^ J := h1
      _ = 1 * 2 ^ J := (one_mul _).symm
      _ ≤ D_lo * 2 ^ J := Nat.mul_le_mul_right _ hDlo_1
  let S_blk (j : ℕ) : Finset ℕ :=
    S_lg.filter (fun d => D_lo * 2 ^ j < d ∧ d ≤ D_lo * 2 ^ (j + 1) ∧ D_lo * 2 ^ j ≤ D_hi)
  have hcover_lg : S_lg ⊆ (Finset.range J).biUnion S_blk := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hdS, hd_gt⟩
    have hd_le_hi : d ≤ D_hi := (Finset.mem_Icc.mp (hS d hdS).1).2
    set q : ℕ := (d - 1) / D_lo
    have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le hDlo_1).mpr (by omega)
    set j : ℕ := Nat.log 2 q
    have hj_lb : 2 ^ j ≤ q := Nat.pow_log_le_self 2 (by omega)
    have hj_ub : q < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
    have hlo_j : D_lo * 2 ^ j < d := by
      have hmul : 2 ^ j * D_lo ≤ d - 1 := (Nat.le_div_iff_mul_le hDlo_1).mp hj_lb
      rw [mul_comm] at hmul; omega
    have hhi_j : d ≤ D_lo * 2 ^ (j + 1) := by
      have h1 : ¬ (2 ^ (j + 1) ≤ (d - 1) / D_lo) := not_le.mpr hj_ub
      rw [Nat.le_div_iff_mul_le hDlo_1, mul_comm] at h1; omega
    have hj_lt_J : j < J := by
      by_contra hge
      push Not at hge
      have hpow_le : 2 ^ J ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hge
      have : D_lo * 2 ^ J ≤ D_lo * 2 ^ j := Nat.mul_le_mul_left D_lo hpow_le
      omega
    rw [Finset.mem_biUnion]
    refine ⟨j, Finset.mem_range.mpr hj_lt_J, ?_⟩
    simp only [S_blk, Finset.mem_filter]
    exact ⟨hd, hlo_j, hhi_j, by omega⟩
  have hbiU_le : ∀ m : ℕ,
      (∑ d ∈ (Finset.range m).biUnion S_blk, |fiCongCount x d - fiLocalDensity d * fiMainScale x|) ≤
      ∑ j ∈ Finset.range m, ∑ d ∈ S_blk j, |fiCongCount x d - fiLocalDensity d * fiMainScale x| := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      have hnm : m ∉ Finset.range m := by simp
      rw [Finset.range_add_one, Finset.biUnion_insert, Finset.sum_insert hnm]
      have hun : (∑ d ∈ S_blk m ∪ (Finset.range m).biUnion S_blk,
          |fiCongCount x d - fiLocalDensity d * fiMainScale x|) ≤
          (∑ d ∈ S_blk m, |fiCongCount x d - fiLocalDensity d * fiMainScale x|) +
          (∑ d ∈ (Finset.range m).biUnion S_blk, |fiCongCount x d - fiLocalDensity d * fiMainScale x|) := by
        rw [← Finset.sum_union_inter]
        have : 0 ≤ ∑ d ∈ S_blk m ∩ (Finset.range m).biUnion S_blk,
            |fiCongCount x d - fiLocalDensity d * fiMainScale x| :=
          Finset.sum_nonneg (fun _ _ => abs_nonneg _)
        linarith
      linarith
  have hlg_bound : (∑ d ∈ S_lg, |fiCongCount x d - fiLocalDensity d * fiMainScale x|) ≤
      10000 * C_dy * x ^ ((373 : ℝ) / 500) := by
    calc (∑ d ∈ S_lg, |fiCongCount x d - fiLocalDensity d * fiMainScale x|)
        ≤ ∑ d ∈ (Finset.range J).biUnion S_blk,
            |fiCongCount x d - fiLocalDensity d * fiMainScale x| :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover_lg (fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ j ∈ Finset.range J, ∑ d ∈ S_blk j,
            |fiCongCount x d - fiLocalDensity d * fiMainScale x| :=
            hbiU_le J
      _ ≤ ∑ _j ∈ Finset.range J, (C_dy * x ^ ((1491 : ℝ) / 2000)) := by
            apply Finset.sum_le_sum; intro j _
            by_cases hemp : S_blk j = ∅
            · rw [hemp, Finset.sum_empty]; positivity
            · rcases Finset.nonempty_iff_ne_empty.mpr hemp with ⟨d₀, hd₀⟩
              have hd₀_hi : D_lo * 2 ^ j ≤ D_hi := (Finset.mem_filter.mp hd₀).2.2.2
              have hlo_j : D_lo ≤ D_lo * 2 ^ j :=
                Nat.le_mul_of_pos_right D_lo (Nat.pow_pos (by norm_num))
              apply hdy x hx (D_lo * 2 ^ j) (S_blk j) hlo_j hd₀_hi
              intro d hd
              rcases Finset.mem_filter.mp hd with ⟨hd_lg, h1, h2, _⟩
              rcases hS d (Finset.mem_filter.mp hd_lg).1 with ⟨_, hsqf, hodd⟩
              exact ⟨h1, by simpa [pow_succ, mul_assoc, mul_comm 2] using h2, hsqf, hodd⟩
      _ = (J : ℝ) * (C_dy * x ^ ((1491 : ℝ) / 2000)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (10000 * x ^ ((1 : ℝ) / 2000)) * (C_dy * x ^ ((1491 : ℝ) / 2000)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            have h2pow_le : (2 : ℝ) ^ (Nat.log 2 D_hi) ≤ x := by
              by_cases hDhi0 : D_hi = 0
              · rw [hDhi0]; simp; linarith
              · have h1 : 2 ^ (Nat.log 2 D_hi) ≤ D_hi := Nat.pow_log_le_self 2 hDhi0
                have h2 : (D_hi : ℝ) ≤ x := by
                  calc (D_hi : ℝ) ≤ x ^ ((251 : ℝ) / 500) := Nat.floor_le (by positivity)
                    _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
                    _ = x := Real.rpow_one x
                exact le_trans (by exact_mod_cast h1) h2
            have hlogJ : (Nat.log 2 D_hi : ℝ) * Real.log 2 ≤ Real.log x := by
              have h := Real.log_le_log (by positivity) h2pow_le
              rwa [Real.log_pow] at h
            have hlog2_lb : (1 / 2 : ℝ) ≤ Real.log 2 := by
              have he4 : Real.exp 1 ≤ 4 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
              have hehalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
                have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
                  rw [sq, ← Real.exp_add]; norm_num
                nlinarith [Real.exp_pos (1 / 2 : ℝ)]
              have h := Real.log_le_log (Real.exp_pos _) hehalf
              rwa [Real.log_exp] at h
            have hJ_le_log : (J : ℝ) ≤ 2 * Real.log x + 1 := by
              dsimp only [J]; push_cast
              have hm := mul_le_mul_of_nonneg_left hlog2_lb (Nat.cast_nonneg (Nat.log 2 D_hi))
              linarith
            have hlog_le : Real.log x + 1 ≤ 4000 * x ^ ((1 : ℝ) / 2000) := by
              have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 2000))
              rw [Real.log_rpow hx_pos] at h1
              have h2 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 2000) := Real.one_le_rpow hx1 (by norm_num)
              linarith
            have h1_le : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 2000) := Real.one_le_rpow hx1 (by norm_num)
            linarith
      _ = 10000 * C_dy * (x ^ ((1 : ℝ) / 2000) * x ^ ((1491 : ℝ) / 2000)) := by ring
      _ = 10000 * C_dy * x ^ ((373 : ℝ) / 500) := by rw [← Real.rpow_add hx_pos]; norm_num
  linarith [hsm_bound, hlg_bound]

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
