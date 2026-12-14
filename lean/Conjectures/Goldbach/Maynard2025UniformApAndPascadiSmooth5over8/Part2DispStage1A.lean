import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2Smooth
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part2Factor

/-!
`Part2DispStage1A`: Core Stage-1 analytical tools for Part 2:
1. `norm_fourier_le_of_Icc`: uniform `(1 + |ξ|)^{-N}` Fourier decay for `C^∞` compactly-supported bumps.
2. `tsum_int_nonzero_inv_sq_le` and `tsum_nonzero_div_decay_bound`: elementary decay sums over `ℤ \ {0}`.
3. `poisson_coprime_sum_bound`: smooth coprime integer count `∑_{(m, q) = 1} dispPhi(m / M)` with
   error `O(τ(q))` (gives `S₃ = M₀ + O(...)`).
4. `totient_ratio_eq_sum_sqf` and `totient_ratio_trunc_bound`: exact identity
   `q / φ(q) = ∑_{e ∣ q, Squarefree e} 1 / φ(e)` and truncation tail `≤ τ(q) * (q / φ(q)) / E₀`.
5. `s2_osc_1d_weil_bound`: uniform 1D incomplete Kloosterman Weil bound via
   `poisson_kloosterman_shifted` + `norm_kloostermanSum_le_weil` (gives `S₂ - M₀ = O(K^(5/2)/Q)`).
-/

namespace MaynardPascadi.Part2Stage1A

open Finset Filter MeasureTheory Set Real
open scoped ContDiff SchwartzMap FourierTransform BigOperators Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi
open MaynardPascadi.Smooth

noncomputable section

/-! ### 1. Uniform `(1 + |ξ|)^{-N}` Fourier decay for smooth functions on `[a, b]` -/

theorem iteratedDeriv_eq_zero_of_not_mem_Icc {a b : ℝ} {f : ℝ → ℂ}
    (hsupp : ∀ v ∉ Set.Icc a b, f v = 0) (n : ℕ) (v : ℝ) (hv : v ∉ Set.Icc a b) :
    iteratedDeriv n f v = 0 := by
  have hopen : IsOpen (Set.Icc a b)ᶜ := isClosed_Icc.isOpen_compl
  have hev : f =ᶠ[nhds v] (fun _ => (0 : ℂ)) :=
    Filter.eventually_of_mem (hopen.mem_nhds hv) fun w hw => hsupp w hw
  rw [hev.iteratedDeriv_eq n]
  simp

theorem integrable_iteratedDeriv_of_Icc {a b : ℝ} {f : ℝ → ℂ}
    (hsm : ContDiff ℝ (⊤ : ℕ∞) f) (hsupp : ∀ v ∉ Set.Icc a b, f v = 0) (n : ℕ) :
    Integrable (iteratedDeriv n f) := by
  have hcont : Continuous (iteratedDeriv n f) := hsm.continuous_iteratedDeriv n (by simp)
  have hcomp : HasCompactSupport (iteratedDeriv n f) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun v hv => by
      by_contra hn; exact hv (iteratedDeriv_eq_zero_of_not_mem_Icc hsupp n v hn)
  exact hcont.integrable_of_hasCompactSupport hcomp

theorem fourier_iteratedDeriv_eq {a b : ℝ} {f : ℝ → ℂ}
    (hsm : ContDiff ℝ (⊤ : ℕ∞) f) (hsupp : ∀ v ∉ Set.Icc a b, f v = 0) (n : ℕ) (ξ : ℝ) :
    𝓕 (iteratedDeriv n f) ξ = (2 * ↑Real.pi * Complex.I * (ξ : ℂ)) ^ n * 𝓕 f ξ := by
  induction n with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hi1 : Integrable (iteratedDeriv n f) := integrable_iteratedDeriv_of_Icc hsm hsupp n
    have hi2 : Integrable (deriv (iteratedDeriv n f)) := by
      simpa only [← iteratedDeriv_succ] using integrable_iteratedDeriv_of_Icc hsm hsupp (n + 1)
    have hdiff : Differentiable ℝ (iteratedDeriv n f) :=
      hsm.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
    rw [Real.fourier_deriv hi1 hdiff hi2]
    dsimp only
    rw [ih, smul_eq_mul, pow_succ]
    ring

theorem norm_fourier_le_of_Icc {a b M0 MN : ℝ} {f : ℝ → ℂ} {N : ℕ}
    (hab : a ≤ b) (hM0_nn : 0 ≤ M0) (hMN_nn : 0 ≤ MN)
    (hsm : ContDiff ℝ (⊤ : ℕ∞) f) (hsupp : ∀ v ∉ Set.Icc a b, f v = 0)
    (h0 : ∀ v : ℝ, ‖f v‖ ≤ M0) (hN : ∀ v : ℝ, ‖iteratedDeriv N f v‖ ≤ MN) (ξ : ℝ) :
    ‖𝓕 f ξ‖ ≤ 2 ^ N * (b - a) * (M0 + MN) / (1 + |ξ|) ^ N := by
  have hint_bd : ∀ (n : ℕ) (M : ℝ), 0 ≤ M → (∀ v, ‖iteratedDeriv n f v‖ ≤ M) →
      ‖𝓕 (iteratedDeriv n f) ξ‖ ≤ (b - a) * M := by
    intro n M hM hbd
    have h1 := VectorFourier.norm_fourierIntegral_le_integral_norm
      Real.fourierChar volume (innerₗ ℝ) (iteratedDeriv n f) ξ
    change ‖𝓕 (iteratedDeriv n f) ξ‖ ≤ ∫ v : ℝ, ‖iteratedDeriv n f v‖ at h1
    have hsplit : (∫ v : ℝ, ‖iteratedDeriv n f v‖) = ∫ v in Set.Icc a b, ‖iteratedDeriv n f v‖ := by
      symm
      refine setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_
      rw [iteratedDeriv_eq_zero_of_not_mem_Icc hsupp n v hv, norm_zero]
    have hvol : volume.real (Set.Icc a b) = b - a := by
      rw [Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    have h2 : ∫ v in Set.Icc a b, ‖iteratedDeriv n f v‖ ≤ (b - a) * M := by
      have hi : IntegrableOn (fun v => ‖iteratedDeriv n f v‖) (Set.Icc a b) volume :=
        (integrable_iteratedDeriv_of_Icc hsm hsupp n).norm.integrableOn
      have hconst : IntegrableOn (fun _ : ℝ => M) (Set.Icc a b) volume :=
        integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top.ne)
      calc ∫ v in Set.Icc a b, ‖iteratedDeriv n f v‖
          ≤ ∫ _v in Set.Icc a b, M := setIntegral_mono_on hi hconst measurableSet_Icc (fun v _ => hbd v)
        _ = (b - a) * M := by rw [setIntegral_const, smul_eq_mul, hvol]
    exact h1.trans (hsplit ▸ h2)
  have hF0 : ‖𝓕 f ξ‖ ≤ (b - a) * M0 := by
    simpa only [iteratedDeriv_zero] using hint_bd 0 M0 hM0_nn (by simpa only [iteratedDeriv_zero] using h0)
  have hFN : |ξ| ^ N * ‖𝓕 f ξ‖ ≤ (b - a) * MN := by
    have h := hint_bd N MN hMN_nn hN
    rw [fourier_iteratedDeriv_eq hsm hsupp N ξ, norm_mul, norm_pow] at h
    have hnorm_fac : ‖(2 : ℂ) * ↑Real.pi * Complex.I * (ξ : ℂ)‖ = 2 * Real.pi * |ξ| := by
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one, abs_of_pos Real.pi_pos]
    rw [hnorm_fac] at h
    have hge : |ξ| ≤ 2 * Real.pi * |ξ| :=
      le_mul_of_one_le_left (abs_nonneg ξ) (by linarith [Real.pi_gt_three])
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg ξ) hge N) (norm_nonneg _)).trans h
  have hpow : (1 + |ξ|) ^ N ≤ 2 ^ N * (1 + |ξ| ^ N) := by
    by_cases hle : |ξ| ≤ 1
    · calc (1 + |ξ|) ^ N ≤ (2 : ℝ) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = 2 ^ N * 1 := (mul_one _).symm
        _ ≤ 2 ^ N * (1 + |ξ| ^ N) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
    · push Not at hle
      calc (1 + |ξ|) ^ N ≤ (2 * |ξ|) ^ N := pow_le_pow_left₀ (by positivity) (by linarith) N
        _ = 2 ^ N * |ξ| ^ N := mul_pow 2 |ξ| N
        _ ≤ 2 ^ N * (1 + |ξ| ^ N) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  calc ‖𝓕 f ξ‖ * (1 + |ξ|) ^ N
      ≤ ‖𝓕 f ξ‖ * (2 ^ N * (1 + |ξ| ^ N)) := mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
    _ = 2 ^ N * (‖𝓕 f ξ‖ + |ξ| ^ N * ‖𝓕 f ξ‖) := by ring
    _ ≤ 2 ^ N * ((b - a) * M0 + (b - a) * MN) := by
        exact mul_le_mul_of_nonneg_left (add_le_add hF0 hFN) (by positivity)
    _ = 2 ^ N * (b - a) * (M0 + MN) := by ring

/-! ### 2. Elementary decay sums over `ℤ \ {0}` -/

/-- `∑'_{n ≥ 1} 1 / (1 + α * n)^2 ≤ 4 / α` for ALL `α > 0`. -/
theorem tsum_nat_pos_inv_sq_le {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ => if 1 ≤ n then 1 / (1 + α * (n : ℝ)) ^ 2 else 0) ∧
    (∑' n : ℕ, if 1 ≤ n then 1 / (1 + α * (n : ℝ)) ^ 2 else 0) ≤ 4 / α := by
  have hsum_n2 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) := by
    have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    have hrew : (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) = (fun n : ℕ => ((n : ℝ) ^ (2 : ℝ))⁻¹) := by
      funext n; rw [← Real.rpow_natCast]; norm_num
    rw [hrew]; exact h
  have hsumm : Summable (fun n : ℕ => if 1 ≤ n then 1 / (1 + α * (n : ℝ)) ^ 2 else 0) := by
    refine (hsum_n2.mul_left (α⁻¹ ^ 2)).of_nonneg_of_le (fun _ => by split_ifs <;> positivity) fun n => ?_
    by_cases hn : 1 ≤ n
    · rw [ite_eq_left hn]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      calc 1 / (1 + α * (n : ℝ)) ^ 2 ≤ 1 / (α * (n : ℝ)) ^ 2 :=
            div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        _ = α⁻¹ ^ 2 * ((n : ℝ) ^ (2 : ℕ))⁻¹ := by rw [mul_pow, one_div, mul_inv, ← inv_pow]
    · rw [ite_eq_right hn]; positivity
  refine ⟨hsumm, ?_⟩
  -- Bound finite sums `∑_{n = 1}^N 1 / (1 + α n)^2 ≤ 4 / α` by splitting at `K = ⌊1 / α⌋₊`:
  -- for `n ≤ K`: `≤ 1` (at most `1 / α` terms); for `n ≥ K + 1`: `1 / (1 + α n)^2 ≤ 1 / (α^2 n^2)`!
  refine Real.tsum_le_of_sum_range_le (fun _ => by split_ifs <;> positivity) fun N => ?_
  have hfin : ∑ n ∈ Finset.range N, (if 1 ≤ n then 1 / (1 + α * (n : ℝ)) ^ 2 else 0) ≤
      ∑ n ∈ Finset.Icc 1 N, (1 / (1 + α * (n : ℝ)) ^ 2) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
    intro n hn
    obtain ⟨hnR, hn1⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_Icc.mpr ⟨hn1, (Finset.mem_range.mp hnR).le⟩
  refine hfin.trans ?_
  by_cases hα1 : 1 ≤ α
  · calc ∑ n ∈ Finset.Icc 1 N, (1 / (1 + α * (n : ℝ)) ^ 2)
        ≤ ∑ n ∈ Finset.Icc 1 N, (1 / (α * (n : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
          refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
          have h1 : α * (n : ℝ) ^ 2 ≤ α ^ 2 * (n : ℝ) ^ 2 := by
            have : α ≤ α ^ 2 := by nlinarith
            exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
          have h2 : α ^ 2 * (n : ℝ) ^ 2 ≤ (1 + α * (n : ℝ)) ^ 2 := by
            nlinarith [mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) n)]
          linarith
      _ = (1 / α) * ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      _ ≤ (1 / α) * 2 := by gcongr; exact sum_inv_sq_Icc_le N
      _ = 2 / α := by ring
      _ ≤ 4 / α := by gcongr; norm_num
  · push Not at hα1
    set K : ℕ := ⌊1 / α⌋₊
    have hK_pos : 1 ≤ K := Nat.le_floor ((one_le_div hα).mpr hα1.le)
    have hK_le : (K : ℝ) ≤ 1 / α := Nat.floor_le (by positivity)
    have hK_ge : 1 / (2 * α) ≤ (K : ℝ) := by
      have h1 : 1 / α < (K : ℝ) + 1 := Nat.lt_floor_add_one (1 / α)
      have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_pos
      have h2 : 1 / (2 * α) = (1 / α) / 2 := by ring
      linarith
    have hsplit : Finset.Icc 1 N ⊆ Finset.Icc 1 K ∪ Finset.Icc (K + 1) N := fun n hn => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
      by_cases hle : n ≤ K
      · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨h1, hle⟩)
      · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsplit (fun _ _ _ => by positivity)).trans ?_
    have hdisj : Disjoint (Finset.Icc 1 K) (Finset.Icc (K + 1) N) := Finset.disjoint_left.mpr fun n h1 h2 => by
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
    rw [Finset.sum_union hdisj]
    have hpart1 : ∑ n ∈ Finset.Icc 1 K, (1 / (1 + α * (n : ℝ)) ^ 2) ≤ 1 / α := by
      calc ∑ n ∈ Finset.Icc 1 K, (1 / (1 + α * (n : ℝ)) ^ 2)
          ≤ ∑ _n ∈ Finset.Icc 1 K, (1 : ℝ) := Finset.sum_le_sum fun n _ =>
            (div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith [mul_nonneg hα.le (Nat.cast_nonneg (α := ℝ) n)]))
        _ = (K : ℝ) := by rw [Finset.sum_const, Nat.card_Icc]; simp
        _ ≤ 1 / α := hK_le
    have hpart2 : ∑ n ∈ Finset.Icc (K + 1) N, (1 / (1 + α * (n : ℝ)) ^ 2) ≤ 2 / α := by
      -- Telescope `1 / n^2 ≤ 1 / (n - 1) - 1 / n` for `n ≥ K + 1 ≥ 2`!
      have htele : ∀ M : ℕ, ∑ n ∈ Finset.Icc (K + 1) (K + M), (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) =
          1 / (K : ℝ) - 1 / ((K + M : ℕ) : ℝ) := by
        intro M
        induction M with
        | zero => simp
        | succ m ih =>
          have hsub : Finset.Icc (K + 1) (K + (m + 1)) = insert (K + m + 1) (Finset.Icc (K + 1) (K + m)) := by
            ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsub, Finset.sum_insert (by simp), ih]
          have hsm : K + m + 1 - 1 = K + m := by omega
          rw [hsm]; push_cast; ring
      have h1 : ∑ n ∈ Finset.Icc (K + 1) N, (1 / (1 + α * (n : ℝ)) ^ 2) ≤
          (1 / α ^ 2) * ∑ n ∈ Finset.Icc (K + 1) N, (1 / ((n : ℝ) ^ 2)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn => ?_
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by have := (Finset.mem_Icc.mp hn).1; omega)
        calc 1 / (1 + α * (n : ℝ)) ^ 2 ≤ 1 / (α * (n : ℝ)) ^ 2 :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
          _ = (1 / α ^ 2) * (1 / (n : ℝ) ^ 2) := by ring
      have h2 : ∑ n ∈ Finset.Icc (K + 1) N, (1 / ((n : ℝ) ^ 2)) ≤ 1 / (K : ℝ) := by
        by_cases hKN : K + 1 ≤ N
        · have hstep : ∑ n ∈ Finset.Icc (K + 1) N, (1 / ((n : ℝ) ^ 2)) ≤
              ∑ n ∈ Finset.Icc (K + 1) N, (1 / ((n - 1 : ℕ) : ℝ) - 1 / (n : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
            have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ n)
            rw [hcast]
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
            have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
            have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
            have hdiff : 1 / ((n : ℝ) - 1) - 1 / (n : ℝ) = 1 / (((n : ℝ) - 1) * (n : ℝ)) := by
              field_simp [hn1_pos.ne', hn_pos.ne']; ring
            rw [hdiff]
            refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
            nlinarith
          refine hstep.trans ?_
          have hNeq : N = K + (N - K) := by omega
          conv_lhs => rw [hNeq]
          rw [htele (N - K)]
          linarith [show (0 : ℝ) ≤ 1 / ((K + (N - K) : ℕ) : ℝ) by positivity]
        · rw [Finset.Icc_eq_empty hKN, Finset.sum_empty]; positivity
      have hKinv : 1 / (K : ℝ) ≤ 2 * α := by
        rw [div_le_iff₀ (by exact_mod_cast hK_pos)]
        have := (div_le_iff₀ (by positivity : 0 < 2 * α)).mp hK_ge
        linarith
      calc ∑ n ∈ Finset.Icc (K + 1) N, (1 / (1 + α * (n : ℝ)) ^ 2)
          ≤ (1 / α ^ 2) * (1 / (K : ℝ)) := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ ≤ (1 / α ^ 2) * (2 * α) := by gcongr
        _ = 2 / α := by field_simp [hα.ne']
    have hpos_inv : 0 < 1 / α := by positivity
    have h4 : 1 / α + 2 / α ≤ 4 / α := by linarith [show 1 / α + 2 / α = 3 * (1 / α) by ring, show 4 / α = 4 * (1 / α) by ring]
    linarith [add_le_add hpart1 hpart2]

/-- Symmetric `ℤ \ {0}` decay sum: `∑'_{h ≠ 0} 1 / (1 + α * |h|)^2 ≤ 8 / α` for ALL `α > 0`. -/
theorem tsum_int_nonzero_inv_sq_le {α : ℝ} (hα : 0 < α) :
    Summable (fun h : ℤ => if h ≠ 0 then 1 / (1 + α * |(h : ℝ)|) ^ 2 else 0) ∧
    (∑' h : ℤ, if h ≠ 0 then 1 / (1 + α * |(h : ℝ)|) ^ 2 else 0) ≤ 8 / α := by
  obtain ⟨hs_nat, hbd_nat⟩ := tsum_nat_pos_inv_sq_le hα
  let g : ℤ → ℝ := fun h => if h ≠ 0 then 1 / (1 + α * |(h : ℝ)|) ^ 2 else 0
  have h1 : ∀ n : ℕ, g (n : ℤ) = if 1 ≤ n then 1 / (1 + α * (n : ℝ)) ^ 2 else 0 := fun n => by
    dsimp only [g]
    by_cases hn : n = 0
    · simp [hn]
    · have h1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      rw [ite_eq_left (Int.natCast_ne_zero.mpr hn), ite_eq_left h1]
      simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have hneg : ∀ n : ℕ, g (-(n : ℤ)) = if 1 ≤ n then 1 / (1 + α * (n : ℝ)) ^ 2 else 0 := fun n => by
    dsimp only [g]
    by_cases hn : n = 0
    · simp [hn]
    · rw [ite_eq_left (by omega : (-(n : ℤ)) ≠ 0), ite_eq_left (by omega : (1 : ℕ) ≤ n),
        Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  have hsumm : Summable g := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hs_nat.congr fun n => (h1 n).symm, hs_nat.congr fun n => (hneg n).symm⟩
  refine ⟨hsumm, ?_⟩
  change (∑' h : ℤ, g h) ≤ 8 / α
  rw [tsum_int_eq_zero_add_tsum_pnat hsumm]
  have h0 : g 0 = 0 := by dsimp only [g]; simp
  rw [h0, zero_add]
  have hpnat : ∀ n : ℕ+, g (n : ℤ) = if 1 ≤ (n : ℕ) then 1 / (1 + α * ((n : ℕ) : ℝ)) ^ 2 else 0 :=
    fun n => h1 (n : ℕ)
  have hnpnat : ∀ n : ℕ+, g (-(n : ℤ)) = if 1 ≤ (n : ℕ) then 1 / (1 + α * ((n : ℕ) : ℝ)) ^ 2 else 0 :=
    fun n => hneg (n : ℕ)
  have hpeq : (∑' n : ℕ+, if 1 ≤ (n : ℕ) then 1 / (1 + α * ((n : ℕ) : ℝ)) ^ 2 else 0) =
      ∑' n : ℕ, if 1 ≤ n then 1 / (1 + α * (n : ℝ)) ^ 2 else 0 := by
    have hstep := hs_nat.tsum_eq_zero_add
    have hz : (if 1 ≤ (0 : ℕ) then 1 / (1 + α * ((0 : ℕ) : ℝ)) ^ 2 else 0) = 0 := by simp
    rw [hz, zero_add] at hstep
    rw [hstep]
    exact (Equiv.tsum_eq Equiv.pnatEquivNat.symm
      (fun n : ℕ+ => if 1 ≤ (n : ℕ) then 1 / (1 + α * ((n : ℕ) : ℝ)) ^ 2 else 0)).symm
  rw [tsum_congr hpnat, tsum_congr hnpnat, hpeq]
  exact (add_le_add hbd_nat hbd_nat).trans (le_of_eq (by ring))

/-- Divisor-weighted `ℤ \ {0}` decay sum:
`∑'_{h ≠ 0} (1 / (1 + α |h|)^2) * (∑_{d ∣ |h|, d ∣ q} d) ≤ (8 / α) * τ(q)`! -/
theorem tsum_nonzero_div_inv_sq_le {q : ℕ} (hq : 1 ≤ q) {α : ℝ} (hα : 0 < α) :
    Summable (fun h : ℤ => if h ≠ 0 then
        (1 / (1 + α * |(h : ℝ)|) ^ 2) * (∑ d ∈ h.natAbs.divisors, if d ∣ q then (d : ℝ) else 0) else 0) ∧
    (∑' h : ℤ, if h ≠ 0 then
        (1 / (1 + α * |(h : ℝ)|) ^ 2) * (∑ d ∈ h.natAbs.divisors, if d ∣ q then (d : ℝ) else 0) else 0) ≤
      8 * (q.divisors.card : ℝ) / α := by
  have hsum_d (d : ℕ) (hd : d ∈ q.divisors) :
      Summable (fun h : ℤ => if h ≠ 0 ∧ (d ∣ h.natAbs) then (d : ℝ) * (1 / (1 + α * |(h : ℝ)|) ^ 2) else 0) ∧
      (∑' h : ℤ, if h ≠ 0 ∧ (d ∣ h.natAbs) then (d : ℝ) * (1 / (1 + α * |(h : ℝ)|) ^ 2) else 0) ≤ 8 / α := by
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    obtain ⟨hs_k, hbd_k⟩ := tsum_int_nonzero_inv_sq_le (mul_pos hα hd_rpos)
    have hrew : ∀ h : ℤ, (if h ≠ 0 ∧ d ∣ h.natAbs then (d : ℝ) * (1 / (1 + α * |(h : ℝ)|) ^ 2) else 0) =
        if ∃ k : ℤ, (d : ℤ) * k = h then
          (if h / (d : ℤ) ≠ 0 then (d : ℝ) * (1 / (1 + (α * (d : ℝ)) * |((h / (d : ℤ) : ℤ) : ℝ)|) ^ 2) else 0)
        else 0 := fun h => by
      by_cases hdv : d ∣ h.natAbs
      · have hdvZ : (d : ℤ) ∣ h := Int.natCast_dvd.mpr hdv
        obtain ⟨k, rfl⟩ := hdvZ
        have hex : ∃ k' : ℤ, (d : ℤ) * k' = (d : ℤ) * k := ⟨k, rfl⟩
        rw [ite_eq_left hex, Int.mul_ediv_cancel_left k (by omega : (d : ℤ) ≠ 0)]
        have hne_iff : ((d : ℤ) * k ≠ 0 ∧ d ∣ ((d : ℤ) * k).natAbs) ↔ k ≠ 0 := by
          constructor
          · rintro ⟨h1, _⟩ hk0; exact h1 (by simp [hk0])
          · intro hk; exact ⟨mul_ne_zero (by omega) hk, hdv⟩
        by_cases hk : k ≠ 0
        · rw [ite_eq_left (hne_iff.mpr hk), ite_eq_left hk]
          congr 2; push_cast; rw [abs_mul, abs_of_pos hd_rpos]; ring
        · rw [ite_eq_right (mt hne_iff.mp hk), ite_eq_right hk]
      · have hno : ¬ ∃ k : ℤ, (d : ℤ) * k = h := fun ⟨k, hk⟩ => hdv (Int.natCast_dvd.mp ⟨k, hk.symm⟩)
        rw [ite_eq_right hno, ite_eq_right (fun h' => hdv h'.2)]
    -- Map `k ↦ (d : ℤ) * k` is injective on `ℤ`
    have hinj : Function.Injective (fun k : ℤ => (d : ℤ) * k) := mul_right_injective₀ (by omega)
    have hcomp : (fun k : ℤ => if (d : ℤ) * k ≠ 0 ∧ d ∣ ((d : ℤ) * k).natAbs then
          (d : ℝ) * (1 / (1 + α * |(((d : ℤ) * k : ℤ) : ℝ)|) ^ 2) else 0) =
        fun k : ℤ => (d : ℝ) * (if k ≠ 0 then 1 / (1 + (α * (d : ℝ)) * |(k : ℝ)|) ^ 2 else 0) := by
      funext k
      by_cases hk : k ≠ 0
      · have h1 : (d : ℤ) * k ≠ 0 := mul_ne_zero (by omega) hk
        have h2 : d ∣ ((d : ℤ) * k).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_right _ _
        rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left hk]
        congr 2; push_cast; rw [abs_mul, abs_of_pos hd_rpos]; ring
      · rw [ite_eq_right (fun h' => hk (by
          intro hk0; exact h'.1 (by simp [hk0]))), ite_eq_right hk, mul_zero]
    have hsupp : ∀ h : ℤ, h ∉ Set.range (fun k : ℤ => (d : ℤ) * k) →
        (if h ≠ 0 ∧ d ∣ h.natAbs then (d : ℝ) * (1 / (1 + α * |(h : ℝ)|) ^ 2) else 0) = 0 := fun h hno => by
      have hnd : ¬ d ∣ h.natAbs := fun hdv => by
        obtain ⟨k, hk⟩ := Int.natCast_dvd.mpr hdv
        exact hno ⟨k, hk.symm⟩
      exact ite_eq_right (fun h' => hnd h'.2)
    have hsumm_d : Summable (fun h : ℤ => if h ≠ 0 ∧ d ∣ h.natAbs then (d : ℝ) * (1 / (1 + α * |(h : ℝ)|) ^ 2) else 0) := by
      have hcomp_s : Summable ((fun h : ℤ => if h ≠ 0 ∧ d ∣ h.natAbs then (d : ℝ) * (1 / (1 + α * |(h : ℝ)|) ^ 2) else 0) ∘
          (fun k : ℤ => (d : ℤ) * k)) := by
        show Summable (fun k : ℤ => if (d : ℤ) * k ≠ 0 ∧ d ∣ ((d : ℤ) * k).natAbs then
          (d : ℝ) * (1 / (1 + α * |(((d : ℤ) * k : ℤ) : ℝ)|) ^ 2) else 0)
        rw [hcomp]; exact hs_k.mul_left (d : ℝ)
      exact (Function.Injective.summable_iff hinj hsupp).mp hcomp_s
    refine ⟨hsumm_d, ?_⟩
    have htsum_eq :
        (∑' h : ℤ, if h ≠ 0 ∧ d ∣ h.natAbs then (d : ℝ) * (1 / (1 + α * |(h : ℝ)|) ^ 2) else 0) =
        ∑' k : ℤ, (d : ℝ) * (if k ≠ 0 then 1 / (1 + (α * (d : ℝ)) * |(k : ℝ)|) ^ 2 else 0) := by
      rw [← hcomp]
      refine tsum_eq_tsum_of_ne_zero_bij (fun k => (d : ℤ) * k.1)
        (fun k₁ k₂ h => Subtype.ext (hinj h))
        (fun h hh => ?_)
        (fun _ => rfl)
      have hmem : h ∈ Set.range (fun k : ℤ => (d : ℤ) * k) := by
        by_contra hno
        exact hh (hsupp h hno)
      obtain ⟨k, hk⟩ := hmem
      refine ⟨⟨k, ?_⟩, hk⟩
      rw [Function.mem_support]
      dsimp only at hk
      rwa [hk]
    rw [htsum_eq, tsum_mul_left]
    calc (d : ℝ) * ∑' k : ℤ, (if k ≠ 0 then 1 / (1 + (α * (d : ℝ)) * |(k : ℝ)|) ^ 2 else 0)
        ≤ (d : ℝ) * (8 / (α * (d : ℝ))) := mul_le_mul_of_nonneg_left hbd_k hd_rpos.le
      _ = 8 / α := by field_simp [hα.ne', hd_rpos.ne']
  -- Pointwise identity: `∑_{d ∈ h.natAbs.divisors} (if d ∣ q then d else 0) = ∑_{d ∈ q.divisors} (if d ∣ h.natAbs then d else 0)`
  have hpt (h : ℤ) :
      (if h ≠ 0 then (1 / (1 + α * |(h : ℝ)|) ^ 2) * (∑ d ∈ h.natAbs.divisors, if d ∣ q then (d : ℝ) else 0) else 0) =
      ∑ d ∈ q.divisors, if h ≠ 0 ∧ d ∣ h.natAbs then (d : ℝ) * (1 / (1 + α * |(h : ℝ)|) ^ 2) else 0 := by
    by_cases hh : h ≠ 0
    · rw [ite_eq_left hh, Finset.mul_sum]
      have hswap : (∑ d ∈ h.natAbs.divisors, if d ∣ q then (d : ℝ) else 0) =
          ∑ d ∈ q.divisors, if d ∣ h.natAbs then (d : ℝ) else 0 := by
        rw [← Finset.sum_filter, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext d; simp only [Finset.mem_filter, Nat.mem_divisors]
        have hha : h.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hh
        have hq0 : q ≠ 0 := by omega
        tauto
      rw [← Finset.mul_sum, hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by
        by_cases hd : d ∣ h.natAbs
        · rw [ite_eq_left hd, ite_eq_left ⟨hh, hd⟩, mul_comm]
        · rw [ite_eq_right hd, ite_eq_right (fun h' => hd h'.2), mul_zero]
    · rw [ite_eq_right hh]
      symm; refine Finset.sum_eq_zero fun d _ => ite_eq_right (fun h' => hh h'.1)
  simp_rw [hpt]
  refine ⟨summable_sum (fun d hd => (hsum_d d hd).1), ?_⟩
  rw [Summable.tsum_finsetSum (fun d hd => (hsum_d d hd).1)]
  calc ∑ d ∈ q.divisors, ∑' h : ℤ, (if h ≠ 0 ∧ d ∣ h.natAbs then (d : ℝ) * (1 / (1 + α * |(h : ℝ)|) ^ 2) else 0)
      ≤ ∑ _d ∈ q.divisors, (8 / α) := Finset.sum_le_sum fun d hd => (hsum_d d hd).2
    _ = (q.divisors.card : ℝ) * (8 / α) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = 8 * (q.divisors.card : ℝ) / α := by ring

/-! ### 3. Smooth coprime integer count via Poisson (`S₃ = M₀ + O(...)`) -/

/-- Smooth coprime count: for `M > 0`, `q ≥ 1`, `R_M ≥ ⌈3 * M⌉₊`:
`‖(∑ m ∈ Icc 1 R_M, if m.Coprime q then dispPhi(m/M) else 0) - (M * φ(q) / q) * 𝓕 dispPhiS 0‖ ≤ C * τ(q)`. -/
theorem poisson_coprime_sum_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {M : ℝ} {q R_M : ℕ}, 0 < M → 1 ≤ q → ⌈3 * M⌉₊ ≤ R_M →
        ‖(∑ m ∈ Finset.Icc 1 R_M, if Nat.Coprime m q then ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
          (((M * (Nat.totient q : ℝ) / (q : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0‖ ≤
          C * (q.divisors.card : ℝ) := by
  obtain ⟨Cf, hCf, hdec⟩ := schwartz_fourier_decay dispPhiS 2
  refine ⟨8 * Cf, by positivity, ?_⟩
  intro M q R_M hM hq hRM
  let : NeZero q := ⟨by omega⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  -- Rewrite `∑_{m, m ⊥ q} dispPhi(m/M) = ∑ x : (ZMod q)ˣ, ∑_{m ≡ x (q)} dispPhiS(m/M)`!
  have hLHS :
      (∑ m ∈ Finset.Icc 1 R_M, if Nat.Coprime m q then ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) =
      ∑ x : (ZMod q)ˣ, ZMod.stdAddChar ((0 : ZMod q) * (↑x⁻¹ : ZMod q)) *
        (∑ m ∈ (Finset.Icc 1 R_M).filter (fun m : ℕ => (m : ZMod q) = (1 : ℕ) * (x : ZMod q)),
          dispPhiS ((m : ℝ) / M)) := by
    simp only [zero_mul, one_mul, Nat.cast_one, dispPhiS_apply]
    have h0 : ZMod.stdAddChar (0 : ZMod q) = 1 := AddChar.map_zero_eq_one _
    simp only [h0, one_mul]
    rw [← Finset.sum_filter]
    symm
    have hfib := Finset.sum_fiberwise_of_maps_to
      (s := (Finset.Icc 1 R_M).filter (fun m : ℕ => Nat.Coprime m q))
      (t := (Finset.univ : Finset (ZMod q)ˣ))
      (g := fun m : ℕ => if h : Nat.Coprime m q then ZMod.unitOfCoprime m h else 1)
      (f := fun m : ℕ => ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ))
      (fun _ _ => Finset.mem_univ _)
    rw [← hfib]
    refine Finset.sum_congr rfl fun x _ => ?_
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext m; simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hmI, hmx⟩
      have hcop : Nat.Coprime m q := (ZMod.isUnit_iff_coprime m q).mp (hmx ▸ x.isUnit)
      refine ⟨⟨hmI, hcop⟩, ?_⟩
      rw [dite_eq_left hcop]
      ext; simpa [ZMod.unitOfCoprime] using hmx
    · rintro ⟨⟨hmI, hcop⟩, hgx⟩
      rw [dite_eq_left hcop] at hgx
      refine ⟨hmI, ?_⟩
      rw [← hgx]; simp [ZMod.unitOfCoprime]
  rw [hLHS, poisson_kloosterman_shifted dispPhiS
    (fun x hx => by rw [dispPhiS_apply, dispPhi_eq_zero_of_not_mem hx, Complex.ofReal_zero])
    hM hq hRM 1 0]
  -- Separate `h = 0` from `h ≠ 0`!
  have hα : 0 < M / (q : ℝ) := div_pos hM hqpos
  obtain ⟨hs_div, hbd_div⟩ := tsum_nonzero_div_inv_sq_le hq hα
  have hpt_bd : ∀ h : ℤ,
      ‖if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) *
          kloostermanSum q (h : ZMod q) 0 else 0‖ ≤
      Cf * (if h ≠ 0 then (1 / (1 + (M / (q : ℝ)) * |(h : ℝ)|) ^ 2) *
          (∑ d ∈ h.natAbs.divisors, if d ∣ q then (d : ℝ) else 0) else 0) := fun h => by
    by_cases hh : h ≠ 0
    · rw [ite_eq_left hh, ite_eq_left hh, norm_mul]
      have harg : |(h : ℝ) * M / (q : ℝ)| = (M / (q : ℝ)) * |(h : ℝ)| := by
        rw [show (h : ℝ) * M / (q : ℝ) = (M / (q : ℝ)) * (h : ℝ) by ring, abs_mul, abs_of_pos hα]
      have h1 : ‖𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ))‖ ≤ Cf / (1 + (M / (q : ℝ)) * |(h : ℝ)|) ^ 2 :=
        (hdec ((h : ℝ) * M / (q : ℝ))).trans_eq (by rw [harg])
      calc ‖𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ))‖ * ‖kloostermanSum q (h : ZMod q) 0‖
          ≤ (Cf / (1 + (M / (q : ℝ)) * |(h : ℝ)|) ^ 2) *
              (∑ d ∈ h.natAbs.divisors, if d ∣ q then (d : ℝ) else 0) :=
            mul_le_mul h1 (norm_kloostermanSum_right_zero_le hh) (norm_nonneg _) (by positivity)
        _ = Cf * ((1 / (1 + (M / (q : ℝ)) * |(h : ℝ)|) ^ 2) *
              (∑ d ∈ h.natAbs.divisors, if d ∣ q then (d : ℝ) else 0)) := by ring
    · rw [ite_eq_right hh, ite_eq_right hh, norm_zero, mul_zero]
  have hsum_nz : Summable (fun h : ℤ => if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) *
      kloostermanSum q (h : ZMod q) 0 else 0) :=
    Summable.of_norm_bounded (hs_div.mul_left Cf) hpt_bd
  have hsumm_all : Summable (fun h : ℤ => 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) *
      kloostermanSum q (((1 : ℕ) : ZMod q) * (h : ZMod q)) 0) := by
    have hfin_eq : (fun h : ℤ => 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) *
          kloostermanSum q (((1 : ℕ) : ZMod q) * (h : ZMod q)) 0) =
        fun h : ℤ => (if h = 0 then 𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum q 0 0 else 0) +
          (if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) *
            kloostermanSum q (h : ZMod q) 0 else 0) := by
      funext h; by_cases hh : h = 0
      · subst hh; simp
      · rw [ite_eq_right hh, ite_eq_left hh, zero_add, Nat.cast_one, one_mul]
    rw [hfin_eq]
    exact (hasSum_ite_eq (0 : ℤ) _).summable.add hsum_nz
  have hzero_term :
      (((M / (q : ℝ)) : ℝ) : ℂ) * (𝓕 (dispPhiS : ℝ → ℂ) (((0 : ℤ) : ℝ) * M / (q : ℝ)) *
        kloostermanSum q (((1 : ℕ) : ZMod q) * ((0 : ℤ) : ZMod q)) 0) =
      (((M * (Nat.totient q : ℝ) / (q : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 := by
    simp only [Int.cast_zero, zero_mul, zero_div, mul_zero, kloostermanSum_zero_zero]
    push_cast; ring
  have hsub :
      (((M / (q : ℝ)) : ℝ) : ℂ) *
          (∑' h : ℤ, 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) *
            kloostermanSum q (((1 : ℕ) : ZMod q) * (h : ZMod q)) 0) -
        (((M * (Nat.totient q : ℝ) / (q : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 =
      (((M / (q : ℝ)) : ℝ) : ℂ) *
        ∑' h : ℤ, if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) *
            kloostermanSum q (h : ZMod q) 0 else 0 := by
    rw [← hzero_term, ← mul_sub]
    congr 1
    have hts := hsumm_all.tsum_eq_add_tsum_ite (0 : ℤ)
    have htail : (∑' h : ℤ, if h = 0 then 0 else 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) *
          kloostermanSum q (((1 : ℕ) : ZMod q) * (h : ZMod q)) 0) =
        ∑' h : ℤ, if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) *
          kloostermanSum q (h : ZMod q) 0 else 0 := by
      refine tsum_congr fun h => ?_
      by_cases hh : h = 0
      · subst hh; simp
      · rw [ite_eq_right hh, ite_eq_left hh, Nat.cast_one, one_mul]
    rw [htail] at hts
    rw [hts]; ring
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα]
  have htsum_bd :
      ‖∑' h : ℤ, if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) *
          kloostermanSum q (h : ZMod q) 0 else 0‖ ≤
      Cf * (8 * (q.divisors.card : ℝ) / (M / (q : ℝ))) := by
    have hnorm_s : Summable (fun h : ℤ => ‖if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) *
        kloostermanSum q (h : ZMod q) 0 else 0‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt_bd (hs_div.mul_left Cf)
    refine (norm_tsum_le_tsum_norm hnorm_s).trans ?_
    have hle := Summable.tsum_le_tsum hpt_bd hnorm_s (hs_div.mul_left Cf)
    rw [tsum_mul_left] at hle
    exact hle.trans (mul_le_mul_of_nonneg_left hbd_div hCf.le)
  calc (M / (q : ℝ)) * ‖∑' h : ℤ, if h ≠ 0 then 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (q : ℝ)) *
          kloostermanSum q (h : ZMod q) 0 else 0‖
      ≤ (M / (q : ℝ)) * (Cf * (8 * (q.divisors.card : ℝ) / (M / (q : ℝ)))) :=
        mul_le_mul_of_nonneg_left htsum_bd hα.le
    _ = 8 * Cf * (q.divisors.card : ℝ) := by field_simp [hα.ne']

/-! ### 4. Exact identity `q / φ(q) = ∑_{e ∣ q, Squarefree e} 1 / φ(e)` and truncation -/

/-- For every `q ≥ 1`, `(q : ℝ) / φ(q) = ∑_{e ∣ q, Squarefree e} 1 / φ(e)`. -/
theorem totient_ratio_eq_sum_sqf {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) / (Nat.totient q : ℝ) =
      ∑ e ∈ q.divisors.filter Squarefree, (1 / (Nat.totient e : ℝ)) := by
  have hq0 : q ≠ 0 := by omega
  -- Rewrite LHS via `Nat.totient_eq_mul_prod_factors`: `q / φ(q) = ∏_{p ∈ q.primeFactors} (1 + 1 / (p - 1))`
  have hprod : (q : ℝ) / (Nat.totient q : ℝ) =
      ∏ p ∈ q.primeFactors, (1 + 1 / ((p - 1 : ℕ) : ℝ)) := by
    have hφ := Nat.totient_eq_mul_prod_factors q
    have hφ_pos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
    have hrat : ((Nat.totient q : ℚ) : ℝ) = (Nat.totient q : ℝ) := by simp
    have hprod_rat : (Nat.totient q : ℝ) =
        (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - ((p : ℝ))⁻¹) := by
      have hcast := congrArg (Rat.cast (K := ℝ)) hφ
      simpa [Rat.cast_prod, Rat.cast_sub, Rat.cast_inv, Rat.cast_natCast] using hcast
    rw [hprod_rat, div_mul_eq_div_div, div_self hq_pos.ne', one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p - 1 by omega)
    have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ p)
    rw [hcast]
    field_simp [hp_pos.ne', (by linarith : (p : ℝ) - 1 ≠ 0)]
    ring
  rw [hprod, Finset.prod_one_add]
  have hprime_prod : ∀ {s : Finset ℕ} {p : ℕ}, p.Prime → p ∣ ∏ r ∈ s, r → ∃ r ∈ s, p ∣ r := by
    intro s p hp hdvd
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty] at hdvd
      exact absurd (Nat.le_of_dvd Nat.zero_lt_one hdvd) (by have := hp.two_le; omega)
    | @insert a t ha ih =>
      rw [Finset.prod_insert ha] at hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact ⟨a, Finset.mem_insert_self a t, h1⟩
      · obtain ⟨r, hr, hrd⟩ := ih h2
        exact ⟨r, Finset.mem_insert_of_mem hr, hrd⟩
  -- Bijection `s ⊆ q.primeFactors ↦ ∏ p ∈ s, p` onto `q.divisors.filter Squarefree`!
  refine Finset.sum_bij (fun s _ => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
  · intro s hs
    have hs_sub : s ⊆ q.primeFactors := Finset.mem_powerset.mp hs
    have hdvd : (∏ p ∈ s, p) ∣ q :=
      (Finset.prod_dvd_prod_of_subset _ _ _ hs_sub).trans (Nat.prod_primeFactors_dvd q)
    have hsqf : Squarefree (∏ p ∈ s, p) := by
      rw [Nat.squarefree_iff_prime_squarefree]
      intro p hp hpp
      have hmul : p * p ∣ ∏ r ∈ s, r := by simpa [sq] using hpp
      by_cases hpm : p ∈ s
      · rw [← Finset.mul_prod_erase _ _ hpm] at hmul
        have hd2 : p ∣ ∏ r ∈ s.erase p, r := (Nat.mul_dvd_mul_iff_left hp.pos).mp hmul
        obtain ⟨r, hrm, hpr⟩ := hprime_prod hp hd2
        have hrp := Nat.prime_of_mem_primeFactors (hs_sub (Finset.mem_erase.mp hrm).2)
        exact (Finset.mem_erase.mp hrm).1 ((Nat.prime_dvd_prime_iff_eq hp hrp).mp hpr).symm
      · have hd1 : p ∣ ∏ r ∈ s, r := (dvd_mul_right p p).trans hmul
        obtain ⟨r, hrm, hpr⟩ := hprime_prod hp hd1
        have hrp := Nat.prime_of_mem_primeFactors (hs_sub hrm)
        exact hpm (((Nat.prime_dvd_prime_iff_eq hp hrp).mp hpr) ▸ hrm)
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hq0⟩, hsqf⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    have h1 := Finset.mem_powerset.mp hs₁
    have h2 := Finset.mem_powerset.mp hs₂
    ext p
    have hiff : ∀ s, s ⊆ q.primeFactors → (p ∈ s ↔ p.Prime ∧ p ∣ ∏ r ∈ s, r) := fun s hs => by
      constructor
      · intro hp; exact ⟨Nat.prime_of_mem_primeFactors (hs hp), Finset.dvd_prod_of_mem _ hp⟩
      · rintro ⟨hp, hdvd⟩
        obtain ⟨r, hr, hpr⟩ := hprime_prod hp hdvd
        have hrp := Nat.prime_of_mem_primeFactors (hs hr)
        exact ((Nat.prime_dvd_prime_iff_eq hp hrp).mp hpr) ▸ hr
    rw [hiff s₁ h1, hiff s₂ h2, heq]
  · intro e he
    obtain ⟨hed, hsqf⟩ := Finset.mem_filter.mp he
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hed
    have he0 : e ≠ 0 := ne_zero_of_dvd_ne_zero hq0 hdvd
    refine ⟨e.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hdvd hq0), ?_⟩
    exact Nat.prod_primeFactors_of_squarefree hsqf
  · intro s hs
    have hs_sub : s ⊆ q.primeFactors := Finset.mem_powerset.mp hs
    have htot : Nat.totient (∏ p ∈ s, p) = ∏ p ∈ s, (p - 1) := by
      clear hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        have ha_p : a.Prime := Nat.prime_of_mem_primeFactors (hs_sub (Finset.mem_insert_self a t))
        have hcop : a.Coprime (∏ p ∈ t, p) := by
          refine Nat.coprime_prod_right_iff.mpr fun r hr => ?_
          have hr_p := Nat.prime_of_mem_primeFactors (hs_sub (Finset.mem_insert_of_mem hr))
          exact (Nat.coprime_primes ha_p hr_p).mpr (fun h => ha (h ▸ hr))
        rw [Finset.prod_insert ha, Nat.totient_mul hcop, Nat.totient_prime ha_p,
          ih (fun r hr => hs_sub (Finset.mem_insert_of_mem hr)), Finset.prod_insert ha]
    rw [htot, Nat.cast_prod, one_div, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun p _ => one_div _

/-- Monotonicity of `e / φ(e)` under divisibility: if `e ∣ q` (`q ≥ 1`), then `e / φ(e) ≤ q / φ(q)`. -/
theorem div_totient_mono_of_dvd {e q : ℕ} (hq : 1 ≤ q) (hdvd : e ∣ q) :
    (e : ℝ) / (Nat.totient e : ℝ) ≤ (q : ℝ) / (Nat.totient q : ℝ) := by
  have he : 1 ≤ e := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (by omega) hdvd)
  rw [totient_ratio_eq_sum_sqf he, totient_ratio_eq_sum_sqf hq]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  intro d hd
  obtain ⟨hd_e, hsqf⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd_e).1.trans hdvd, by omega⟩, hsqf⟩

/-- Truncation tail of `q / φ(q) = ∑_{e ∣ q, Squarefree e} 1 / φ(e)` at `E₀ ≥ 1`:
`≤ τ(q) * (q / φ(q)) / E₀`! -/
theorem totient_ratio_trunc_bound {q E₀ : ℕ} (hq : 1 ≤ q) (hE₀ : 1 ≤ E₀) :
    (∑ e ∈ q.divisors.filter (fun e => Squarefree e ∧ E₀ < e), (1 / (Nat.totient e : ℝ))) ≤
      (q.divisors.card : ℝ) * ((q : ℝ) / (Nat.totient q : ℝ)) / (E₀ : ℝ) := by
  have hEpos : (0 : ℝ) < (E₀ : ℝ) := Nat.cast_pos.mpr hE₀
  calc ∑ e ∈ q.divisors.filter (fun e => Squarefree e ∧ E₀ < e), (1 / (Nat.totient e : ℝ))
      ≤ ∑ _e ∈ q.divisors.filter (fun e => Squarefree e ∧ E₀ < e),
          (((q : ℝ) / (Nat.totient q : ℝ)) / (E₀ : ℝ)) := by
        refine Finset.sum_le_sum fun e he => ?_
        obtain ⟨hed, _, hgt⟩ := Finset.mem_filter.mp he
        have he_dvd : e ∣ q := (Nat.mem_divisors.mp hed).1
        have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hed)
        have hmono := div_totient_mono_of_dvd hq he_dvd
        have h1 : 1 / (Nat.totient e : ℝ) = ((e : ℝ) / (Nat.totient e : ℝ)) / (e : ℝ) := by
          field_simp [he_pos.ne']
        rw [h1]
        have hle : (E₀ : ℝ) ≤ (e : ℝ) := by exact_mod_cast hgt.le
        exact (div_le_div_of_nonneg_right hmono he_pos.le).trans
          (div_le_div_of_nonneg_left (by positivity) hEpos hle)
    _ = ((q.divisors.filter (fun e => Squarefree e ∧ E₀ < e)).card : ℝ) *
          (((q : ℝ) / (Nat.totient q : ℝ)) / (E₀ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q.divisors.card : ℝ) * (((q : ℝ) / (Nat.totient q : ℝ)) / (E₀ : ℝ)) := by
        have hc : (q.divisors.filter (fun e => Squarefree e ∧ E₀ < e)).card ≤ q.divisors.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        gcongr
    _ = (q.divisors.card : ℝ) * ((q : ℝ) / (Nat.totient q : ℝ)) / (E₀ : ℝ) := by ring

/-! ### 5. Uniform 1D incomplete Kloosterman Weil bound for `S₂ - M₀` -/

/-- Smooth weight `s2Bump α β u = u^(-2) * dispPhi u * 𝓕 dispPhiS (α / u) * e(β / u)`
(set to `0` for `u ≤ 0`), supported in `[1/2, 5/2]`. -/
def s2Weight (α β u : ℝ) : ℂ :=
  if u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) then
    ((u⁻¹ ^ 2 * dispPhi u : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) (α / u) * crossCuspExp (β / u)
  else 0

theorem s2Weight_eq_zero_of_not_mem (α β : ℝ) {u : ℝ} (hu : u ∉ Set.Icc (1 / 2 : ℝ) (5 / 2)) :
    s2Weight α β u = 0 := by
  unfold s2Weight; rw [ite_eq_right hu]

private theorem s2Weight_iteratedDeriv2_le {K0 D α β : ℝ} {g0 : ℝ → ℂ}
    (hK0 : 0 < K0) (hD_pos : 0 < D) (hβ : |β| ≤ 1)
    (hg0_def : ∀ u : ℝ, g0 u = if u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) then ((u⁻¹ ^ 2 * dispPhi u : ℝ) : ℂ) else 0)
    (hg0_sm : ContDiff ℝ (⊤ : ℕ∞) g0)
    (hK0_bd : ∀ k ≤ 2, ∀ x : ℝ, ‖iteratedDeriv k g0 x‖ ≤ K0)
    (hF_bd : ∀ k ≤ 2, ∀ u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2),
      ‖iteratedDeriv k (𝓕 (dispPhiS : ℝ → ℂ)) (α / u)‖ ≤ 729 * D / (1 + |α|) ^ 6)
    (u : ℝ) :
    ‖iteratedDeriv 2 (s2Weight α β) u‖ ≤
      (1000000 * K0 * D * (2 * Real.pi + 1) ^ 2) / (1 + |α|) ^ 4 := by
  set A : ℝ := 1 + |α|
  set M_fac : ℝ := 1000000 * K0 * D * (2 * Real.pi + 1) ^ 2
  have hA1 : 1 ≤ A := by dsimp only [A]; linarith [abs_nonneg α]
  have hApos : 0 < A := by linarith
  by_cases hm : u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
  · have hu_pos : 0 < u := by linarith [hm.1]
    have hu_ge : 1 / 2 ≤ u := hm.1
    have hF_sm : ContDiff ℝ (⊤ : ℕ∞) (𝓕 (dispPhiS : ℝ → ℂ)) := by
      have heq : 𝓕 (dispPhiS : ℝ → ℂ) = ((𝓕 dispPhiS : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := by
        funext t; rw [SchwartzMap.fourier_coe]
      rw [heq]; exact (𝓕 dispPhiS).smooth (⊤ : ℕ∞)
    let F : ℝ → ℂ := 𝓕 (dispPhiS : ℝ → ℂ)
    let h1 : ℝ → ℂ := fun t => F (α / t)
    let h2 : ℝ → ℂ := fun t => crossCuspExp (β / t)
    have hev : s2Weight α β =ᶠ[nhds u] fun t => g0 t * (h1 t * h2 t) := by
      filter_upwards [Ioi_mem_nhds (by linarith : (1 / 4 : ℝ) < u)] with t _
      unfold s2Weight; rw [hg0_def t]; dsimp only [h1, h2, F]
      by_cases hmt : t ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
      · rw [ite_eq_left hmt, ite_eq_left hmt, mul_assoc]
      · rw [ite_eq_right hmt, ite_eq_right hmt, zero_mul]
    rw [hev.iteratedDeriv_eq 2]
    have hh1_sm : ContDiffAt ℝ 2 h1 u :=
      (hF_sm.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).comp u (contDiffAt_const.div contDiffAt_id hu_pos.ne')
    have hh2_sm : ContDiffAt ℝ 2 h2 u := by
      have hd : ContDiffAt ℝ 2 (fun t : ℝ => β / t) u := contDiffAt_const.div contDiffAt_id hu_pos.ne'
      unfold h2 crossCuspExp
      exact (contDiffAt_const.mul ((Complex.ofRealCLM.contDiff.contDiffAt.of_le le_top).comp u hd)).cexp
    have hdiv_d1 : ∀ (c t : ℝ), 0 < t → HasDerivAt (fun s : ℝ => c / s) (-c / t ^ 2) t := fun c t ht => by
      have h1 := ((hasDerivAt_id t).inv ht.ne').const_mul c
      have hfun : (fun y : ℝ => c * id⁻¹ y) = fun s => c / s := funext fun s => by
        change c * s⁻¹ = c / s; exact (div_eq_mul_inv c s).symm
      rw [hfun] at h1
      refine h1.congr_deriv ?_; simp only [id_eq]; field_simp [ht.ne']
    have hh1_d1 : ∀ t : ℝ, 0 < t → HasDerivAt h1 (((-α / t ^ 2 : ℝ) : ℂ) * deriv F (α / t)) t := fun t ht => by
      have hdF : HasDerivAt F (deriv F (α / t)) (α / t) :=
        (hF_sm.differentiable (by simp) (α / t)).hasDerivAt
      have hc := hdF.scomp t (hdiv_d1 α t ht)
      simpa only [Function.comp_def, Complex.real_smul] using hc
    have hh1_d1_eq : deriv h1 u = ((-α / u ^ 2 : ℝ) : ℂ) * deriv F (α / u) := (hh1_d1 u hu_pos).deriv
    have hh1_d2_eq : deriv (deriv h1) u =
        ((2 * α / u ^ 3 : ℝ) : ℂ) * deriv F (α / u) +
        ((α ^ 2 / u ^ 4 : ℝ) : ℂ) * deriv (deriv F) (α / u) := by
      have hev1 : deriv h1 =ᶠ[nhds u] fun t => ((-α / t ^ 2 : ℝ) : ℂ) * deriv F (α / t) := by
        filter_upwards [Ioi_mem_nhds hu_pos] with t ht
        exact (hh1_d1 t (Set.mem_Ioi.mp ht)).deriv
      rw [hev1.deriv_eq]
      have hd_a : HasDerivAt (fun t : ℝ => ((-α / t ^ 2 : ℝ) : ℂ)) ((2 * α / u ^ 3 : ℝ) : ℂ) u := by
        have hdR : HasDerivAt (fun t : ℝ => -α / t ^ 2) (2 * α / u ^ 3) u := by
          have h1 := (((hasDerivAt_id u).pow 2).inv (pow_ne_zero 2 hu_pos.ne')).const_mul (-α)
          have hfun : (fun y : ℝ => -α * (id ^ 2)⁻¹ y) = fun t => -α / t ^ 2 := funext fun t => by
            change -α * (t ^ 2)⁻¹ = -α / t ^ 2; exact (div_eq_mul_inv (-α) (t ^ 2)).symm
          rw [hfun] at h1
          refine h1.congr_deriv ?_
          simp only [id_eq, Pi.pow_apply]; field_simp [hu_pos.ne']; ring
        exact hdR.ofReal_comp
      have hd_b : HasDerivAt (fun t : ℝ => deriv F (α / t)) (((-α / u ^ 2 : ℝ) : ℂ) * deriv (deriv F) (α / u)) u := by
        have hdF1_diff : DifferentiableAt ℝ (iteratedDeriv 1 F) (α / u) :=
          hF_sm.differentiable_iteratedDeriv 1 (by simp) (α / u)
        rw [iteratedDeriv_one] at hdF1_diff
        have hc := hdF1_diff.hasDerivAt.scomp u (hdiv_d1 α u hu_pos)
        simpa only [Function.comp_def, Complex.real_smul] using hc
      have hmul_d := (hd_a.mul hd_b).deriv
      change deriv (fun t => ((-α / t ^ 2 : ℝ) : ℂ) * deriv F (α / t)) u = _ at hmul_d
      rw [hmul_d]
      push_cast; ring
    let cβ : ℂ := 2 * ↑Real.pi * Complex.I * (β : ℂ)
    have hh2_d1 : ∀ t : ℝ, 0 < t → HasDerivAt h2 (cβ * ((-1 / t ^ 2 : ℝ) : ℂ) * h2 t) t := fun t ht => by
      have hdR : HasDerivAt (fun s : ℝ => β / s) (-β / t ^ 2) t := hdiv_d1 β t ht
      have hdC : HasDerivAt (fun s : ℝ => 2 * ↑Real.pi * Complex.I * ((β / s : ℝ) : ℂ))
          (cβ * ((-1 / t ^ 2 : ℝ) : ℂ)) t := by
        have h1 := hdR.ofReal_comp.const_mul (2 * ↑Real.pi * Complex.I)
        refine h1.congr_deriv ?_
        dsimp only [cβ]; push_cast; ring
      have h2e := hdC.cexp
      refine h2e.congr_deriv ?_
      dsimp only [h2, crossCuspExp]; ring
    have hh2_d1_eq : deriv h2 u = cβ * ((-1 / u ^ 2 : ℝ) : ℂ) * h2 u := (hh2_d1 u hu_pos).deriv
    have hh2_d2_eq : deriv (deriv h2) u =
        (cβ * ((2 / u ^ 3 : ℝ) : ℂ) + cβ ^ 2 * ((1 / u ^ 4 : ℝ) : ℂ)) * h2 u := by
      have hev2 : deriv h2 =ᶠ[nhds u] fun t => cβ * ((-1 / t ^ 2 : ℝ) : ℂ) * h2 t := by
        filter_upwards [Ioi_mem_nhds hu_pos] with t ht
        exact (hh2_d1 t (Set.mem_Ioi.mp ht)).deriv
      rw [hev2.deriv_eq]
      have hd_a : HasDerivAt (fun t : ℝ => cβ * ((-1 / t ^ 2 : ℝ) : ℂ)) (cβ * ((2 / u ^ 3 : ℝ) : ℂ)) u := by
        have hdR : HasDerivAt (fun t : ℝ => -1 / t ^ 2) (2 / u ^ 3) u := by
          have h1 := (((hasDerivAt_id u).pow 2).inv (pow_ne_zero 2 hu_pos.ne')).const_mul (-1 : ℝ)
          have hfun : (fun y : ℝ => (-1 : ℝ) * (id ^ 2)⁻¹ y) = fun t => -1 / t ^ 2 := funext fun t => by
            change (-1 : ℝ) * (t ^ 2)⁻¹ = -1 / t ^ 2; exact (div_eq_mul_inv (-1 : ℝ) (t ^ 2)).symm
          rw [hfun] at h1
          refine h1.congr_deriv ?_; simp only [id_eq, Pi.pow_apply]; field_simp [hu_pos.ne']; ring
        exact hdR.ofReal_comp.const_mul cβ
      have hmul_d := (hd_a.mul (hh2_d1 u hu_pos)).deriv
      change deriv (fun t => cβ * ((-1 / t ^ 2 : ℝ) : ℂ) * h2 t) u = _ at hmul_d
      rw [hmul_d]
      push_cast; ring
    have hcβ_le : ‖cβ‖ ≤ 2 * Real.pi := by
      dsimp only [cβ]
      simp only [norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_I, mul_one, abs_of_pos Real.pi_pos]
      calc 2 * Real.pi * |β| ≤ 2 * Real.pi * 1 := mul_le_mul_of_nonneg_left hβ (by positivity)
        _ = 2 * Real.pi := mul_one _
    have hu2_le : 1 / u ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hu3_le : 1 / u ^ 3 ≤ 8 := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 / 8 : ℝ) ≤ u ^ 3 := by
        calc (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ 3 := by norm_num
          _ ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu_ge 3
      linarith
    have hu4_le : 1 / u ^ 4 ≤ 16 := by
      rw [div_le_iff₀ (by positivity)]
      have : (1 / 16 : ℝ) ≤ u ^ 4 := by
        calc (1 / 16 : ℝ) = (1 / 2 : ℝ) ^ 4 := by norm_num
          _ ≤ u ^ 4 := pow_le_pow_left₀ (by norm_num) hu_ge 4
      linarith
    have hα_le_A : |α| ≤ A := by dsimp only [A]; linarith
    have hh1_0 : ‖h1 u‖ ≤ 729 * D / A ^ 4 := by
      have h0 : ‖h1 u‖ ≤ 729 * D / A ^ 6 := by simpa only [h1, F, iteratedDeriv_zero] using hF_bd 0 (by decide) u hm
      exact h0.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hA1 (by decide)))
    have hh1_1 : ‖deriv h1 u‖ ≤ 2916 * D / A ^ 4 := by
      rw [hh1_d1_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos (by positivity : 0 < u ^ 2)]
      have hdF1 : ‖deriv F (α / u)‖ ≤ 729 * D / A ^ 6 := by
        simpa only [F, iteratedDeriv_one] using hF_bd 1 (by decide) u hm
      have h1 : |α| / u ^ 2 ≤ 4 * A := by
        calc |α| / u ^ 2 = |α| * (1 / u ^ 2) := by ring
          _ ≤ A * 4 := mul_le_mul hα_le_A hu2_le (by positivity) hApos.le
          _ = 4 * A := by ring
      calc (|α| / u ^ 2) * ‖deriv F (α / u)‖ ≤ (4 * A) * (729 * D / A ^ 6) :=
            mul_le_mul h1 hdF1 (norm_nonneg _) (by positivity)
        _ = 2916 * D / A ^ 5 := by field_simp [hApos.ne']; ring
        _ ≤ 2916 * D / A ^ 4 := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hA1 (by decide))
    have hh1_2 : ‖deriv (deriv h1) u‖ ≤ 24000 * D / A ^ 4 := by
      rw [hh1_d2_eq]
      have hdF1 : ‖deriv F (α / u)‖ ≤ 729 * D / A ^ 6 := by
        simpa only [F, iteratedDeriv_one] using hF_bd 1 (by decide) u hm
      have hdF2 : ‖deriv (deriv F) (α / u)‖ ≤ 729 * D / A ^ 6 := by
        have h2 := hF_bd 2 (by decide) u hm
        rwa [iteratedDeriv_succ, iteratedDeriv_one] at h2
      have ht1 : ‖((2 * α / u ^ 3 : ℝ) : ℂ) * deriv F (α / u)‖ ≤ 11664 * D / A ^ 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2),
          abs_of_pos (by positivity : 0 < u ^ 3)]
        have h1 : 2 * |α| / u ^ 3 ≤ 16 * A := by
          calc 2 * |α| / u ^ 3 = 2 * |α| * (1 / u ^ 3) := by ring
            _ ≤ 2 * A * 8 := mul_le_mul (mul_le_mul_of_nonneg_left hα_le_A (by norm_num)) hu3_le (by positivity) (by positivity)
            _ = 16 * A := by ring
        calc (2 * |α| / u ^ 3) * ‖deriv F (α / u)‖ ≤ (16 * A) * (729 * D / A ^ 6) :=
              mul_le_mul h1 hdF1 (norm_nonneg _) (by positivity)
          _ = 11664 * D / A ^ 5 := by field_simp [hApos.ne']; ring
          _ ≤ 11664 * D / A ^ 4 := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ hA1 (by decide))
      have ht2 : ‖((α ^ 2 / u ^ 4 : ℝ) : ℂ) * deriv (deriv F) (α / u)‖ ≤ 11664 * D / A ^ 4 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg α),
          abs_of_pos (by positivity : 0 < u ^ 4)]
        have h1 : α ^ 2 / u ^ 4 ≤ 16 * A ^ 2 := by
          have hsq : α ^ 2 ≤ A ^ 2 := by
            rw [← sq_abs α]; exact pow_le_pow_left₀ (abs_nonneg α) hα_le_A 2
          calc α ^ 2 / u ^ 4 = α ^ 2 * (1 / u ^ 4) := by ring
            _ ≤ A ^ 2 * 16 := mul_le_mul hsq hu4_le (by positivity) (by positivity)
            _ = 16 * A ^ 2 := by ring
        calc (α ^ 2 / u ^ 4) * ‖deriv (deriv F) (α / u)‖ ≤ (16 * A ^ 2) * (729 * D / A ^ 6) :=
              mul_le_mul h1 hdF2 (norm_nonneg _) (by positivity)
          _ = 11664 * D / A ^ 4 := by field_simp [hApos.ne']; ring
      refine (norm_add_le _ _).trans ?_
      have hadd := add_le_add ht1 ht2
      exact hadd.trans (by
        calc 11664 * D / A ^ 4 + 11664 * D / A ^ 4 = 23328 * (D / A ^ 4) := by ring
          _ ≤ 24000 * (D / A ^ 4) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 24000 * D / A ^ 4 := by ring)
    have hh2_0 : ‖h2 u‖ ≤ 1 := by dsimp only [h2]; rw [crossCuspExp_norm]
    have hh2_1 : ‖deriv h2 u‖ ≤ 4 * (2 * Real.pi + 1) := by
      rw [hh2_d1_eq, norm_mul, norm_mul, crossCuspExp_norm, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_neg, abs_one, abs_of_pos (by positivity : 0 < u ^ 2)]
      have h1 : ‖cβ‖ ≤ 2 * Real.pi + 1 := by linarith
      calc ‖cβ‖ * (1 / u ^ 2) ≤ (2 * Real.pi + 1) * 4 := mul_le_mul h1 hu2_le (by positivity) (by positivity)
        _ = 4 * (2 * Real.pi + 1) := by ring
    have hh2_2 : ‖deriv (deriv h2) u‖ ≤ 32 * (2 * Real.pi + 1) ^ 2 := by
      rw [hh2_d2_eq, norm_mul, crossCuspExp_norm, mul_one]
      have ht1 : ‖cβ * ((2 / u ^ 3 : ℝ) : ℂ)‖ ≤ 16 * (2 * Real.pi + 1) ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 2 / u ^ 3)]
        have h1 : ‖cβ‖ ≤ (2 * Real.pi + 1) ^ 2 := by nlinarith [hcβ_le, Real.pi_pos]
        have h2 : 2 / u ^ 3 ≤ 16 := by
          calc 2 / u ^ 3 = 2 * (1 / u ^ 3) := by ring
            _ ≤ 2 * 8 := by linarith [hu3_le]
            _ = 16 := by norm_num
        calc ‖cβ‖ * (2 / u ^ 3) ≤ (2 * Real.pi + 1) ^ 2 * 16 := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = 16 * (2 * Real.pi + 1) ^ 2 := by ring
      have ht2 : ‖cβ ^ 2 * ((1 / u ^ 4 : ℝ) : ℂ)‖ ≤ 16 * (2 * Real.pi + 1) ^ 2 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / u ^ 4)]
        have h1 : ‖cβ‖ ^ 2 ≤ (2 * Real.pi + 1) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
        calc ‖cβ‖ ^ 2 * (1 / u ^ 4) ≤ (2 * Real.pi + 1) ^ 2 * 16 := mul_le_mul h1 hu4_le (by positivity) (by positivity)
          _ = 16 * (2 * Real.pi + 1) ^ 2 := by ring
      exact (norm_add_le _ _).trans (by linarith)
    have hd_prod :
        iteratedDeriv 2 (fun t => g0 t * (h1 t * h2 t)) u =
        iteratedDeriv 2 g0 u * (h1 u * h2 u) +
        2 * deriv g0 u * (deriv h1 u * h2 u + h1 u * deriv h2 u) +
        g0 u * (deriv (deriv h1) u * h2 u + 2 * deriv h1 u * deriv h2 u + h1 u * deriv (deriv h2) u) := by
      have h12_sm : ContDiffAt ℝ 2 (fun t => h1 t * h2 t) u := hh1_sm.mul hh2_sm
      have hg0_at : ContDiffAt ℝ 2 g0 u := hg0_sm.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      have hd_h12 : deriv (fun t => h1 t * h2 t) u = deriv h1 u * h2 u + h1 u * deriv h2 u :=
        deriv_mul (hh1_sm.differentiableAt (by decide)) (hh2_sm.differentiableAt (by decide))
      have hd2_h12 : iteratedDeriv 2 (fun t => h1 t * h2 t) u =
          deriv (deriv h1) u * h2 u + 2 * deriv h1 u * deriv h2 u + h1 u * deriv (deriv h2) u := by
        have hL := iteratedDeriv_mul hh1_sm hh2_sm
        change iteratedDeriv 2 (fun t => h1 t * h2 t) u = _ at hL
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat,
          Nat.sub_zero, Nat.sub_self, show (2 - 1 : ℕ) = 1 by decide,
          iteratedDeriv_zero, iteratedDeriv_one] at hL
        have h2h1 : iteratedDeriv 2 h1 u = deriv (deriv h1) u := by rw [iteratedDeriv_succ, iteratedDeriv_one]
        have h2h2 : iteratedDeriv 2 h2 u = deriv (deriv h2) u := by rw [iteratedDeriv_succ, iteratedDeriv_one]
        rw [hL, h2h1, h2h2]; ring
      have hL2 := iteratedDeriv_mul hg0_at h12_sm
      change iteratedDeriv 2 (fun t => g0 t * (h1 t * h2 t)) u = _ at hL2
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one, Nat.cast_ofNat,
        Nat.sub_zero, Nat.sub_self, show (2 - 1 : ℕ) = 1 by decide,
        iteratedDeriv_zero, iteratedDeriv_one] at hL2
      rw [hL2, hd_h12, hd2_h12]; ring
    rw [hd_prod]
    have hg0_0 : ‖g0 u‖ ≤ K0 := by simpa only [iteratedDeriv_zero] using hK0_bd 0 (by decide) u
    have hg0_1 : ‖deriv g0 u‖ ≤ K0 := by simpa only [iteratedDeriv_one] using hK0_bd 1 (by decide) u
    have hg0_2 : ‖iteratedDeriv 2 g0 u‖ ≤ K0 := hK0_bd 2 (by decide) u
    set P : ℝ := 2 * Real.pi + 1
    have hP1 : 1 ≤ P := by dsimp only [P]; linarith [Real.pi_pos]
    have hP12 : P ≤ P ^ 2 := by nlinarith
    have hP1_sq : 1 ≤ P ^ 2 := by nlinarith
    have hP_pos : 0 < P := by linarith
    have hB_nn : 0 ≤ D / A ^ 4 := by positivity
    have hb1 : ‖iteratedDeriv 2 g0 u * (h1 u * h2 u)‖ ≤ 729 * K0 * D * P ^ 2 / A ^ 4 := by
      rw [norm_mul, norm_mul]
      calc ‖iteratedDeriv 2 g0 u‖ * (‖h1 u‖ * ‖h2 u‖)
          ≤ K0 * (729 * D / A ^ 4 * 1) :=
            mul_le_mul hg0_2 (mul_le_mul hh1_0 hh2_0 (norm_nonneg _) (by positivity)) (by positivity) hK0.le
        _ = (729 * K0 * D / A ^ 4) * 1 := by ring
        _ ≤ (729 * K0 * D / A ^ 4) * P ^ 2 := mul_le_mul_of_nonneg_left hP1_sq (by positivity)
        _ = 729 * K0 * D * P ^ 2 / A ^ 4 := by ring
    have hb2 : ‖2 * deriv g0 u * (deriv h1 u * h2 u + h1 u * deriv h2 u)‖ ≤
        12000 * K0 * D * P ^ 2 / A ^ 4 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat]
      have hmid : ‖deriv h1 u * h2 u + h1 u * deriv h2 u‖ ≤ 5832 * D * P ^ 2 / A ^ 4 := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have ha : ‖deriv h1 u‖ * ‖h2 u‖ ≤ 2916 * D * P ^ 2 / A ^ 4 := by
          calc ‖deriv h1 u‖ * ‖h2 u‖ ≤ (2916 * D / A ^ 4) * 1 :=
                mul_le_mul hh1_1 hh2_0 (norm_nonneg _) (by positivity)
            _ ≤ (2916 * D / A ^ 4) * P ^ 2 := mul_le_mul_of_nonneg_left hP1_sq (by positivity)
            _ = 2916 * D * P ^ 2 / A ^ 4 := by ring
        have hb : ‖h1 u‖ * ‖deriv h2 u‖ ≤ 2916 * D * P ^ 2 / A ^ 4 := by
          calc ‖h1 u‖ * ‖deriv h2 u‖ ≤ (729 * D / A ^ 4) * (4 * P) :=
                mul_le_mul hh1_0 hh2_1 (norm_nonneg _) (by positivity)
            _ = (2916 * D / A ^ 4) * P := by ring
            _ ≤ (2916 * D / A ^ 4) * P ^ 2 := mul_le_mul_of_nonneg_left hP12 (by positivity)
            _ = 2916 * D * P ^ 2 / A ^ 4 := by ring
        exact (add_le_add ha hb).trans (le_of_eq (by ring))
      calc 2 * ‖deriv g0 u‖ * ‖deriv h1 u * h2 u + h1 u * deriv h2 u‖
          ≤ 2 * K0 * (5832 * D * P ^ 2 / A ^ 4) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hg0_1 (by norm_num)) hmid (norm_nonneg _) (by positivity)
        _ = 11664 * (K0 * D * P ^ 2 / A ^ 4) := by ring
        _ ≤ 12000 * (K0 * D * P ^ 2 / A ^ 4) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = 12000 * K0 * D * P ^ 2 / A ^ 4 := by ring
    have hb3 : ‖g0 u * (deriv (deriv h1) u * h2 u + 2 * deriv h1 u * deriv h2 u + h1 u * deriv (deriv h2) u)‖ ≤
        80000 * K0 * D * P ^ 2 / A ^ 4 := by
      rw [norm_mul]
      have hmid : ‖deriv (deriv h1) u * h2 u + 2 * deriv h1 u * deriv h2 u + h1 u * deriv (deriv h2) u‖ ≤
          80000 * D * P ^ 2 / A ^ 4 := by
        refine (norm_add_le _ _).trans ?_
        refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
        rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
        have ha : ‖deriv (deriv h1) u‖ * ‖h2 u‖ ≤ 24000 * D * P ^ 2 / A ^ 4 := by
          calc ‖deriv (deriv h1) u‖ * ‖h2 u‖ ≤ (24000 * D / A ^ 4) * 1 :=
                mul_le_mul hh1_2 hh2_0 (norm_nonneg _) (by positivity)
            _ ≤ (24000 * D / A ^ 4) * P ^ 2 := mul_le_mul_of_nonneg_left hP1_sq (by positivity)
            _ = 24000 * D * P ^ 2 / A ^ 4 := by ring
        have hb : 2 * ‖deriv h1 u‖ * ‖deriv h2 u‖ ≤ 24000 * D * P ^ 2 / A ^ 4 := by
          calc 2 * ‖deriv h1 u‖ * ‖deriv h2 u‖ ≤ 2 * (2916 * D / A ^ 4) * (4 * P) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hh1_1 (by norm_num)) hh2_1 (norm_nonneg _) (by positivity)
            _ = 23328 * (D / A ^ 4) * P := by ring
            _ ≤ 24000 * (D / A ^ 4) * P ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) hB_nn) hP12 hP_pos.le (by positivity)
            _ = 24000 * D * P ^ 2 / A ^ 4 := by ring
        have hc : ‖h1 u‖ * ‖deriv (deriv h2) u‖ ≤ 24000 * D * P ^ 2 / A ^ 4 := by
          calc ‖h1 u‖ * ‖deriv (deriv h2) u‖ ≤ (729 * D / A ^ 4) * (32 * P ^ 2) :=
                mul_le_mul hh1_0 hh2_2 (norm_nonneg _) (by positivity)
            _ = 23328 * (D * P ^ 2 / A ^ 4) := by ring
            _ ≤ 24000 * (D * P ^ 2 / A ^ 4) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = 24000 * D * P ^ 2 / A ^ 4 := by ring
        have h3 := add_le_add (add_le_add ha hb) hc
        exact h3.trans (by
          calc 24000 * D * P ^ 2 / A ^ 4 + 24000 * D * P ^ 2 / A ^ 4 + 24000 * D * P ^ 2 / A ^ 4
              = 72000 * (D * P ^ 2 / A ^ 4) := by ring
            _ ≤ 80000 * (D * P ^ 2 / A ^ 4) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
            _ = 80000 * D * P ^ 2 / A ^ 4 := by ring)
      calc ‖g0 u‖ * ‖deriv (deriv h1) u * h2 u + 2 * deriv h1 u * deriv h2 u + h1 u * deriv (deriv h2) u‖
          ≤ K0 * (80000 * D * P ^ 2 / A ^ 4) := mul_le_mul hg0_0 hmid (norm_nonneg _) hK0.le
        _ = 80000 * K0 * D * P ^ 2 / A ^ 4 := by ring
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    have htot : (729 + 12000 + 80000) * K0 * D * P ^ 2 / A ^ 4 ≤ M_fac / A ^ 4 := by
      dsimp only [M_fac, P]
      have h1 : (729 + 12000 + 80000 : ℝ) ≤ 1000000 := by norm_num
      calc (729 + 12000 + 80000) * K0 * D * (2 * Real.pi + 1) ^ 2 / A ^ 4
          = (729 + 12000 + 80000) * (K0 * D * (2 * Real.pi + 1) ^ 2 / A ^ 4) := by ring
        _ ≤ 1000000 * (K0 * D * (2 * Real.pi + 1) ^ 2 / A ^ 4) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 1000000 * K0 * D * (2 * Real.pi + 1) ^ 2 / A ^ 4 := by ring
    have h3 := add_le_add (add_le_add hb1 hb2) hb3
    exact h3.trans (by
      have hsum_eq : 729 * K0 * D * P ^ 2 / A ^ 4 + 12000 * K0 * D * P ^ 2 / A ^ 4 +
          80000 * K0 * D * P ^ 2 / A ^ 4 = (729 + 12000 + 80000) * K0 * D * P ^ 2 / A ^ 4 := by ring
      rw [hsum_eq]; exact htot)
  · rw [iteratedDeriv_eq_zero_of_not_mem_Icc (fun v hv => s2Weight_eq_zero_of_not_mem α β hv) 2 u hm,
      norm_zero]
    positivity

/-- Smoothness + uniform `C^2` bound + uniform `(1 + |α|)^{-4} * (1 + |ξ|)^{-2}` Fourier decay of
`s2Weight α β` for all `α ∈ ℝ` and `|β| ≤ 1`. -/
theorem s2Weight_schwartz_and_fourier :
    ∃ C : ℝ, 0 < C ∧
      ∀ (α β : ℝ), |β| ≤ 1 →
        ∃ f : 𝓢(ℝ, ℂ),
          (∀ u : ℝ, (f : ℝ → ℂ) u = s2Weight α β u) ∧
          (∀ u : ℝ, u ∉ Set.Icc (1 / 2 : ℝ) (5 / 2) → f u = 0) ∧
          (∀ ξ : ℝ, ‖𝓕 (f : ℝ → ℂ) ξ‖ ≤ C / ((1 + |α|) ^ 4 * (1 + |ξ|) ^ 2)) := by
  -- Use `dispPhi_contDiff`, `schwartz_fourier_deriv_decay dispPhiS k 6` for `k = 0, 1, 2`!
  obtain ⟨D0, hD0, hd0⟩ := schwartz_fourier_deriv_decay dispPhiS 0 6
  obtain ⟨D1, hD1, hd1⟩ := schwartz_fourier_deriv_decay dispPhiS 1 6
  obtain ⟨D2, hD2, hd2⟩ := schwartz_fourier_deriv_decay dispPhiS 2 6
  -- Smooth base factor `g0 u = u^(-2) * dispPhi u` (smooth on all ℝ since `dispPhi = 0` near `0`)
  let g0 : ℝ → ℂ := fun u => if u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2) then ((u⁻¹ ^ 2 * dispPhi u : ℝ) : ℂ) else 0
  have hg0_eq : ∀ u : ℝ, g0 u = ((if 0 < u then u⁻¹ ^ 2 else 0 : ℝ) : ℂ) * (dispPhi u : ℂ) := fun u => by
    dsimp only [g0]
    by_cases hm : u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
    · rw [ite_eq_left hm, ite_eq_left (by linarith [hm.1] : 0 < u)]; push_cast; rfl
    · rw [ite_eq_right hm, dispPhi_eq_zero_of_not_mem hm, Complex.ofReal_zero, mul_zero]
  have hg0_sm : ContDiff ℝ (⊤ : ℕ∞) g0 := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : 1 / 4 < u
    · have hev : g0 =ᶠ[nhds u] fun t => (((t⁻¹ ^ 2 : ℝ) : ℂ) * (dispPhi t : ℂ)) := by
        filter_upwards [Ioi_mem_nhds hu] with t ht
        rw [hg0_eq t, ite_eq_left (by linarith [Set.mem_Ioi.mp ht] : 0 < t)]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => t⁻¹ ^ 2) u :=
        (contDiffAt_id.inv (show u ≠ 0 by linarith)).pow 2
      exact (Complex.ofRealCLM.contDiff.contDiffAt.comp u hinv).mul
        (Complex.ofRealCLM.contDiff.contDiffAt.comp u dispPhi_contDiff.contDiffAt)
    · have hlt : u < 1 / 2 := by linarith
      have hev : g0 =ᶠ[nhds u] fun _ => (0 : ℂ) := by
        filter_upwards [Iio_mem_nhds hlt] with t ht
        dsimp only [g0]; rw [ite_eq_right (fun hm => by linarith [hm.1, Set.mem_Iio.mp ht])]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hg0_comp : HasCompactSupport g0 :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun u hu => by
      by_contra hn; exact hu (by dsimp only [g0]; rw [ite_eq_right hn])
  let g0S : 𝓢(ℝ, ℂ) := hg0_comp.toSchwartzMap hg0_sm
  obtain ⟨K0, hK0, hK0_bd⟩ := exists_schwartz_Ck_bound g0S 2
  have hg0S_eq : (g0S : ℝ → ℂ) = g0 := rfl
  rw [hg0S_eq] at hK0_bd
  set D : ℝ := max D0 (max D1 D2)
  have hD_pos : 0 < D := lt_of_lt_of_le hD0 (le_max_left _ _)
  -- Compute explicit uniform `C^0` and `C^2` bounds for `s2Weight α β` on `[1/2, 5/2]`
  -- Let `A = 1 + |α|`. On `u ∈ [1/2, 5/2]`, `1 + |α/u| ≥ (1 + |α|) / 3 = A / 3`,
  -- so `1 / (1 + |α/u|)^6 ≤ 729 / A^6`!
  set M_fac : ℝ := 1000000 * K0 * D * (2 * Real.pi + 1) ^ 2
  refine ⟨4 * 2 * (M_fac + M_fac), by dsimp only [M_fac]; positivity, ?_⟩
  intro α β hβ
  have hsm_w : ContDiff ℝ (⊤ : ℕ∞) (s2Weight α β) := by
    rw [contDiff_iff_contDiffAt]
    intro u
    by_cases hu : 1 / 4 < u
    · have hev : s2Weight α β =ᶠ[nhds u]
          fun t => g0 t * 𝓕 (dispPhiS : ℝ → ℂ) (α / t) * crossCuspExp (β / t) := by
        filter_upwards [Ioi_mem_nhds hu] with t _
        unfold s2Weight; dsimp only [g0]
        by_cases hm : t ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
        · rw [ite_eq_left hm, ite_eq_left hm]
        · rw [ite_eq_right hm, ite_eq_right hm, zero_mul, zero_mul]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hdiv_α : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => α / t) u :=
        contDiffAt_const.div contDiffAt_id (by linarith)
      have hdiv_β : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => β / t) u :=
        contDiffAt_const.div contDiffAt_id (by linarith)
      have hF_sm : ContDiff ℝ (⊤ : ℕ∞) (𝓕 (dispPhiS : ℝ → ℂ)) := by
        have heq : 𝓕 (dispPhiS : ℝ → ℂ) = ((𝓕 dispPhiS : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := by
          funext t; rw [SchwartzMap.fourier_coe]
        rw [heq]; exact (𝓕 dispPhiS).smooth (⊤ : ℕ∞)
      have hexp_sm : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ => crossCuspExp (β / t)) u := by
        unfold crossCuspExp
        exact (contDiffAt_const.mul (Complex.ofRealCLM.contDiff.contDiffAt.comp u hdiv_β)).cexp
      exact (hg0_sm.contDiffAt.mul (hF_sm.contDiffAt.comp u hdiv_α)).mul hexp_sm
    · have hlt : u < 1 / 2 := by linarith
      have hev : s2Weight α β =ᶠ[nhds u] fun _ => (0 : ℂ) := by
        filter_upwards [Iio_mem_nhds hlt] with t ht
        exact s2Weight_eq_zero_of_not_mem α β (fun hm => by linarith [hm.1, Set.mem_Iio.mp ht])
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hcomp_w : HasCompactSupport (s2Weight α β) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun u hu => by
      by_contra hn; exact hu (s2Weight_eq_zero_of_not_mem α β hn)
  let fS : 𝓢(ℝ, ℂ) := hcomp_w.toSchwartzMap hsm_w
  refine ⟨fS, fun _ => rfl, fun u hu => s2Weight_eq_zero_of_not_mem α β hu, ?_⟩
  -- Bound `‖s2Weight α β u‖` and `‖iteratedDeriv 2 (s2Weight α β) u‖` by `M_fac / (1 + |α|)^4`!
  set A : ℝ := 1 + |α|
  have hA1 : 1 ≤ A := by dsimp only [A]; linarith [abs_nonneg α]
  have hApos : 0 < A := by linarith
  have hF_bd : ∀ (k : ℕ), k ≤ 2 → ∀ u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2),
      ‖iteratedDeriv k (𝓕 (dispPhiS : ℝ → ℂ)) (α / u)‖ ≤ 729 * D / A ^ 6 := by
    intro k hk u hu
    have hu_pos : 0 < u := by linarith [hu.1]
    have hdenom : A / 3 ≤ 1 + |α / u| := by
      rw [abs_div, abs_of_pos hu_pos]
      have h1 : |α| / 3 ≤ |α| / u := div_le_div_of_nonneg_left (abs_nonneg α) hu_pos (by linarith [hu.2])
      dsimp only [A]; linarith
    have hinv6 : 1 / (1 + |α / u|) ^ 6 ≤ 729 / A ^ 6 := by
      have h1 : (A / 3) ^ 6 ≤ (1 + |α / u|) ^ 6 := pow_le_pow_left₀ (by positivity) hdenom 6
      have h2 : 1 / (1 + |α / u|) ^ 6 ≤ 1 / (A / 3) ^ 6 :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) h1
      have h3 : 1 / (A / 3) ^ 6 = 729 / A ^ 6 := by ring
      linarith
    have hdk : ‖iteratedDeriv k (𝓕 (dispPhiS : ℝ → ℂ)) (α / u)‖ ≤ D / (1 + |α / u|) ^ 6 := by
      interval_cases k
      · exact (hd0 (α / u)).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
      · exact (hd1 (α / u)).trans (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity))
      · exact (hd2 (α / u)).trans (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity))
    calc ‖iteratedDeriv k (𝓕 (dispPhiS : ℝ → ℂ)) (α / u)‖
        ≤ D * (1 / (1 + |α / u|) ^ 6) := by simpa [div_eq_mul_inv] using hdk
      _ ≤ D * (729 / A ^ 6) := mul_le_mul_of_nonneg_left hinv6 hD_pos.le
      _ = 729 * D / A ^ 6 := by ring
  -- Helper `C^0` bound
  have hM0 : ∀ u : ℝ, ‖s2Weight α β u‖ ≤ M_fac / A ^ 4 := by
    intro u
    by_cases hm : u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2)
    · have hval : s2Weight α β u = g0 u * 𝓕 (dispPhiS : ℝ → ℂ) (α / u) * crossCuspExp (β / u) := by
        unfold s2Weight; dsimp only [g0]; rw [ite_eq_left hm, ite_eq_left hm]
      rw [hval, norm_mul, norm_mul, crossCuspExp_norm, mul_one]
      have hg : ‖g0 u‖ ≤ K0 := by simpa only [iteratedDeriv_zero] using hK0_bd 0 (by decide) u
      have hF : ‖𝓕 (dispPhiS : ℝ → ℂ) (α / u)‖ ≤ 729 * D / A ^ 6 := by
        simpa only [iteratedDeriv_zero] using hF_bd 0 (by decide) u hm
      have hA46 : A ^ 4 ≤ A ^ 6 := pow_le_pow_right₀ hA1 (by decide)
      have hpi1 : (1 : ℝ) ≤ (2 * Real.pi + 1) ^ 2 := one_le_pow₀ (by linarith [Real.pi_pos])
      calc ‖g0 u‖ * ‖𝓕 (dispPhiS : ℝ → ℂ) (α / u)‖
          ≤ K0 * (729 * D / A ^ 6) := mul_le_mul hg hF (norm_nonneg _) hK0.le
        _ ≤ K0 * (729 * D / A ^ 4) := by gcongr
        _ = 729 * K0 * D * 1 / A ^ 4 := by ring
        _ ≤ 1000000 * K0 * D * (2 * Real.pi + 1) ^ 2 / A ^ 4 := by gcongr; norm_num
    · rw [s2Weight_eq_zero_of_not_mem α β hm, norm_zero]; positivity
  -- Helper `C^2` bound via `s2Weight_iteratedDeriv2_le`
  have hM2 : ∀ u : ℝ, ‖iteratedDeriv 2 (s2Weight α β) u‖ ≤ M_fac / A ^ 4 := fun u =>
    s2Weight_iteratedDeriv2_le hK0 hD_pos hβ (fun _ => rfl) hg0_sm hK0_bd hF_bd u
  -- Apply `norm_fourier_le_of_Icc` with `N = 2`, `[a, b] = [1/2, 5/2]` (`b - a = 2`)!
  intro ξ
  have hMA_nn : 0 ≤ M_fac / A ^ 4 := div_nonneg (by dsimp only [M_fac]; positivity) (pow_nonneg hApos.le 4)
  have hbd := norm_fourier_le_of_Icc (a := 1 / 2) (b := 5 / 2) (N := 2) (by norm_num)
    hMA_nn hMA_nn hsm_w (fun v hv => s2Weight_eq_zero_of_not_mem α β hv) hM0 hM2 ξ
  refine hbd.trans (le_of_eq ?_)
  dsimp only [A]
  rw [← add_div, ← mul_div_assoc, div_div]
  congr 1; ring

/-- Uniform 1D incomplete Kloosterman Weil bound for `S₂ - M₀`:
for `P > 0`, `k₁ ≥ 1`, `L ≥ 1` with `L.Coprime k₁`, `E ≠ 0`, `|β| ≤ 1`, `R_P ≥ ⌈3 * P⌉₊`:
`‖∑_{x : (ZMod k₁)ˣ} e(E * L⁻¹ * x⁻¹ / k₁) * ∑_{q' ∈ [1, R_P], q' ≡ x (k₁)} s2Weight α β (q'/P)‖ ≤
  (C / (1 + |α|)^4) * ((P / k₁) * ∑_{d ∣ |E|, d ∣ k₁} d + τ(k₁) * √(gcd(|E|, k₁)) * √k₁)`. -/
theorem s2_osc_1d_weil_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {α β P : ℝ} {k₁ L R_P : ℕ} [NeZero k₁] {E : ℤ},
        |β| ≤ 1 → 0 < P → 1 ≤ k₁ → (hL : L.Coprime k₁) → E ≠ 0 → ⌈3 * P⌉₊ ≤ R_P →
        ‖∑ x : (ZMod k₁)ˣ,
            ZMod.stdAddChar (((↑(ZMod.unitOfCoprime L hL)⁻¹ : ZMod k₁) * (E : ZMod k₁)) * (↑x⁻¹ : ZMod k₁)) *
              (∑ q' ∈ (Finset.Icc 1 R_P).filter (fun q' : ℕ => (q' : ZMod k₁) = (x : ZMod k₁)),
                s2Weight α β ((q' : ℝ) / P))‖ ≤
          (C / (1 + |α|) ^ 4) *
            ((P / (k₁ : ℝ)) * (∑ d ∈ E.natAbs.divisors, if d ∣ k₁ then (d : ℝ) else 0) +
              (k₁.divisors.card : ℝ) * Real.sqrt (E.natAbs.gcd k₁ : ℝ) * Real.sqrt (k₁ : ℝ)) := by
  obtain ⟨Cw, hCw, hW⟩ := s2Weight_schwartz_and_fourier
  refine ⟨8 * Cw, by positivity, ?_⟩
  intro α β P k₁ L R_P _ E hβ hP hk1 hL hE hRP
  obtain ⟨f, hf_eq, hf_supp, hf_dec⟩ := hW α β hβ
  have hk1_pos : (0 : ℝ) < (k₁ : ℝ) := Nat.cast_pos.mpr hk1
  have hγ : 0 < P / (k₁ : ℝ) := div_pos hP hk1_pos
  set B : ZMod k₁ := (↑(ZMod.unitOfCoprime L hL)⁻¹ : ZMod k₁) * (E : ZMod k₁)
  have hLHS :
      (∑ x : (ZMod k₁)ˣ, ZMod.stdAddChar (B * (↑x⁻¹ : ZMod k₁)) *
          (∑ q' ∈ (Finset.Icc 1 R_P).filter (fun q' : ℕ => (q' : ZMod k₁) = (x : ZMod k₁)),
            s2Weight α β ((q' : ℝ) / P))) =
      (((P / (k₁ : ℝ)) : ℝ) : ℂ) *
        ∑' m : ℤ, 𝓕 (f : ℝ → ℂ) ((m : ℝ) * P / (k₁ : ℝ)) *
          kloostermanSum k₁ (m : ZMod k₁) B := by
    have h1 := poisson_kloosterman_shifted f hf_supp hP hk1 hRP 1 B
    simp only [Nat.cast_one, one_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun x _ => congrArg _ (Finset.sum_congr rfl fun q' _ => (hf_eq _).symm)
  rw [hLHS, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hγ]
  -- Bound the `m = 0` mode by Ramanujan and `m ≠ 0` modes by `norm_kloostermanSum_le_weil`!
  set A : ℝ := 1 + |α|
  have hApos : 0 < A := by dsimp only [A]; linarith [abs_nonneg α]
  have hB_gcd : B.val.gcd k₁ ≤ E.natAbs.gcd k₁ := by
    -- Since `L` is coprime to `k₁`, `d ∣ B.val` and `d ∣ k₁` implies `d ∣ E.natAbs`!
    set d := B.val.gcd k₁
    have hd_B : d ∣ B.val := Nat.gcd_dvd_left _ _
    have hd_k1 : d ∣ k₁ := Nat.gcd_dvd_right _ _
    have hd_Z : (d : ℤ) ∣ E := by
      -- `B = L⁻¹ * E` in `ZMod k₁`, so `L * B = E` in `ZMod k₁`, hence `d ∣ (L * B.val - E)`!
      have hLB : (L : ZMod k₁) * B = (E : ZMod k₁) := by
        dsimp only [B]
        rw [← mul_assoc]
        have hu : (L : ZMod k₁) * (↑(ZMod.unitOfCoprime L hL)⁻¹ : ZMod k₁) = 1 := by
          exact_mod_cast Units.mul_inv (ZMod.unitOfCoprime L hL)
        rw [hu, one_mul]
      have hmod : ((L * B.val : ℕ) : ℤ) ≡ E [ZMOD (k₁ : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        push_cast; rw [ZMod.natCast_zmod_val]; exact hLB
      have hdvd_sub : (d : ℤ) ∣ ((L * B.val : ℕ) : ℤ) - E :=
        (Int.natCast_dvd_natCast.mpr hd_k1).trans (Int.modEq_iff_dvd.mp hmod.symm)
      have hdvd_LB : (d : ℤ) ∣ ((L * B.val : ℕ) : ℤ) :=
        Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right hd_B L)
      have := dvd_sub hdvd_LB hdvd_sub
      simpa using this
    have hd_E : d ∣ E.natAbs := Int.natCast_dvd.mp hd_Z
    exact Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hk1) (Nat.dvd_gcd hd_E hd_k1)
  have hweil_m : ∀ m : ℤ, ‖kloostermanSum k₁ (m : ZMod k₁) B‖ ≤
      (k₁.divisors.card : ℝ) * Real.sqrt (E.natAbs.gcd k₁ : ℝ) * Real.sqrt (k₁ : ℝ) := fun m => by
    refine (norm_kloostermanSum_le_weil (m : ZMod k₁) B).trans ?_
    have hgcd_le : (((m : ZMod k₁).val.gcd B.val).gcd k₁ : ℝ) ≤ (E.natAbs.gcd k₁ : ℝ) := by
      exact_mod_cast (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ hk1)
        (Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)) (Nat.gcd_dvd_right _ _))).trans hB_gcd
    gcongr
  set W_weil : ℝ := (k₁.divisors.card : ℝ) * Real.sqrt (E.natAbs.gcd k₁ : ℝ) * Real.sqrt (k₁ : ℝ)
  have hW_nn : 0 ≤ W_weil := by dsimp only [W_weil]; positivity
  obtain ⟨hs_nz, hbd_nz⟩ := tsum_int_nonzero_inv_sq_le hγ
  have hsumm_nz : Summable (fun m : ℤ => if m ≠ 0 then 𝓕 (f : ℝ → ℂ) ((m : ℝ) * P / (k₁ : ℝ)) *
      kloostermanSum k₁ (m : ZMod k₁) B else 0) := by
    refine Summable.of_norm_bounded (hs_nz.mul_left ((Cw / A ^ 4) * W_weil)) fun m => ?_
    by_cases hm : m ≠ 0
    · rw [ite_eq_left hm, ite_eq_left hm, norm_mul]
      have harg : |(m : ℝ) * P / (k₁ : ℝ)| = (P / (k₁ : ℝ)) * |(m : ℝ)| := by
        rw [show (m : ℝ) * P / (k₁ : ℝ) = (P / (k₁ : ℝ)) * (m : ℝ) by ring, abs_mul, abs_of_pos hγ]
      have h1 : ‖𝓕 (f : ℝ → ℂ) ((m : ℝ) * P / (k₁ : ℝ))‖ ≤ Cw / (A ^ 4 * (1 + (P / (k₁ : ℝ)) * |(m : ℝ)|) ^ 2) :=
        (hf_dec ((m : ℝ) * P / (k₁ : ℝ))).trans_eq (by dsimp only [A]; rw [harg])
      calc ‖𝓕 (f : ℝ → ℂ) ((m : ℝ) * P / (k₁ : ℝ))‖ * ‖kloostermanSum k₁ (m : ZMod k₁) B‖
          ≤ (Cw / (A ^ 4 * (1 + (P / (k₁ : ℝ)) * |(m : ℝ)|) ^ 2)) * W_weil :=
            mul_le_mul h1 (hweil_m m) (norm_nonneg _) (by positivity)
        _ = (Cw / A ^ 4) * W_weil * (1 / (1 + (P / (k₁ : ℝ)) * |(m : ℝ)|) ^ 2) := by
            have hA4 : A ^ 4 ≠ 0 := by positivity
            have hD2 : (1 + (P / (k₁ : ℝ)) * |(m : ℝ)|) ^ 2 ≠ 0 := by positivity
            field_simp [hA4, hD2]
    · rw [ite_eq_right hm, ite_eq_right hm, norm_zero, mul_zero]
  have hsplit_0 :
      (∑' m : ℤ, 𝓕 (f : ℝ → ℂ) ((m : ℝ) * P / (k₁ : ℝ)) * kloostermanSum k₁ (m : ZMod k₁) B) =
      𝓕 (f : ℝ → ℂ) 0 * kloostermanSum k₁ 0 B +
      ∑' m : ℤ, if m ≠ 0 then 𝓕 (f : ℝ → ℂ) ((m : ℝ) * P / (k₁ : ℝ)) * kloostermanSum k₁ (m : ZMod k₁) B else 0 := by
    have hsum_all : Summable (fun m : ℤ => 𝓕 (f : ℝ → ℂ) ((m : ℝ) * P / (k₁ : ℝ)) *
        kloostermanSum k₁ (m : ZMod k₁) B) := by
      have h0 := (hasSum_ite_eq (0 : ℤ) (𝓕 (f : ℝ → ℂ) 0 * kloostermanSum k₁ 0 B)).summable
      refine (h0.add hsumm_nz).congr fun m => ?_
      by_cases hm : m = 0
      · subst hm; simp
      · rw [ite_eq_right hm, ite_eq_left hm, zero_add]
    have hsp := hsum_all.tsum_eq_add_tsum_ite (0 : ℤ)
    simp only [Int.cast_zero, zero_mul, zero_div] at hsp
    rw [hsp]; congr 1
    refine tsum_congr fun m => ?_
    by_cases hm : m = 0
    · simp [hm]
    · rw [ite_eq_right hm, ite_eq_left hm]
  rw [hsplit_0]
  have h0_bd : ‖𝓕 (f : ℝ → ℂ) 0 * kloostermanSum k₁ 0 B‖ ≤
      (Cw / A ^ 4) * (∑ d ∈ E.natAbs.divisors, if d ∣ k₁ then (d : ℝ) else 0) := by
    rw [norm_mul]
    have hf0 : ‖𝓕 (f : ℝ → ℂ) 0‖ ≤ Cw / A ^ 4 := by
      simpa [abs_zero] using hf_dec 0
    have hram : ‖kloostermanSum k₁ 0 B‖ ≤ ∑ d ∈ E.natAbs.divisors, if d ∣ k₁ then (d : ℝ) else 0 :=
      norm_kloostermanSum_zero_unit_le hL hE
    exact mul_le_mul hf0 hram (norm_nonneg _) (by positivity)
  have hnz_bd :
      ‖∑' m : ℤ, if m ≠ 0 then 𝓕 (f : ℝ → ℂ) ((m : ℝ) * P / (k₁ : ℝ)) * kloostermanSum k₁ (m : ZMod k₁) B else 0‖ ≤
      (8 * Cw / A ^ 4) * W_weil / (P / (k₁ : ℝ)) := by
    refine (norm_tsum_le_tsum_norm hsumm_nz.norm).trans ?_
    have hle : (∑' m : ℤ, ‖if m ≠ 0 then 𝓕 (f : ℝ → ℂ) ((m : ℝ) * P / (k₁ : ℝ)) * kloostermanSum k₁ (m : ZMod k₁) B else 0‖) ≤
        ∑' m : ℤ, ((Cw / A ^ 4) * W_weil) * (if m ≠ 0 then 1 / (1 + (P / (k₁ : ℝ)) * |(m : ℝ)|) ^ 2 else 0) := by
      refine Summable.tsum_le_tsum (fun m => ?_) hsumm_nz.norm (hs_nz.mul_left _)
      by_cases hm : m ≠ 0
      · rw [ite_eq_left hm, ite_eq_left hm, norm_mul]
        have harg : |(m : ℝ) * P / (k₁ : ℝ)| = (P / (k₁ : ℝ)) * |(m : ℝ)| := by
          rw [show (m : ℝ) * P / (k₁ : ℝ) = (P / (k₁ : ℝ)) * (m : ℝ) by ring, abs_mul, abs_of_pos hγ]
        have h1 : ‖𝓕 (f : ℝ → ℂ) ((m : ℝ) * P / (k₁ : ℝ))‖ ≤ Cw / (A ^ 4 * (1 + (P / (k₁ : ℝ)) * |(m : ℝ)|) ^ 2) :=
          (hf_dec ((m : ℝ) * P / (k₁ : ℝ))).trans_eq (by dsimp only [A]; rw [harg])
        calc ‖𝓕 (f : ℝ → ℂ) ((m : ℝ) * P / (k₁ : ℝ))‖ * ‖kloostermanSum k₁ (m : ZMod k₁) B‖
            ≤ (Cw / (A ^ 4 * (1 + (P / (k₁ : ℝ)) * |(m : ℝ)|) ^ 2)) * W_weil :=
              mul_le_mul h1 (hweil_m m) (norm_nonneg _) (by positivity)
          _ = (Cw / A ^ 4) * W_weil * (1 / (1 + (P / (k₁ : ℝ)) * |(m : ℝ)|) ^ 2) := by
            have hA4 : A ^ 4 ≠ 0 := by positivity
            have hD2 : (1 + (P / (k₁ : ℝ)) * |(m : ℝ)|) ^ 2 ≠ 0 := by positivity
            field_simp [hA4, hD2]
      · rw [ite_eq_right hm, ite_eq_right hm, norm_zero, mul_zero]
    rw [tsum_mul_left] at hle
    calc _ ≤ ((Cw / A ^ 4) * W_weil) * (8 / (P / (k₁ : ℝ))) :=
          hle.trans (mul_le_mul_of_nonneg_left hbd_nz (by positivity))
      _ = (8 * Cw / A ^ 4) * W_weil / (P / (k₁ : ℝ)) := by ring
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hγ.le).trans ?_
  calc (P / (k₁ : ℝ)) * (‖𝓕 (f : ℝ → ℂ) 0 * kloostermanSum k₁ 0 B‖ +
          ‖∑' m : ℤ, if m ≠ 0 then 𝓕 (f : ℝ → ℂ) ((m : ℝ) * P / (k₁ : ℝ)) * kloostermanSum k₁ (m : ZMod k₁) B else 0‖)
      ≤ (P / (k₁ : ℝ)) * ((Cw / A ^ 4) * (∑ d ∈ E.natAbs.divisors, if d ∣ k₁ then (d : ℝ) else 0) +
          (8 * Cw / A ^ 4) * W_weil / (P / (k₁ : ℝ))) := by
        exact mul_le_mul_of_nonneg_left (add_le_add h0_bd hnz_bd) hγ.le
    _ = (Cw / A ^ 4) * ((P / (k₁ : ℝ)) * (∑ d ∈ E.natAbs.divisors, if d ∣ k₁ then (d : ℝ) else 0)) +
        (8 * Cw / A ^ 4) * W_weil := by field_simp [hγ.ne']
    _ ≤ (8 * Cw / A ^ 4) * ((P / (k₁ : ℝ)) * (∑ d ∈ E.natAbs.divisors, if d ∣ k₁ then (d : ℝ) else 0)) +
        (8 * Cw / A ^ 4) * W_weil := by
        have hsum_nn : 0 ≤ (P / (k₁ : ℝ)) * (∑ d ∈ E.natAbs.divisors, if d ∣ k₁ then (d : ℝ) else 0) :=
          mul_nonneg hγ.le (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
        have h1 : Cw / A ^ 4 ≤ 8 * Cw / A ^ 4 := by gcongr; linarith
        exact add_le_add (mul_le_mul_of_nonneg_right h1 hsum_nn) le_rfl
    _ = (8 * Cw / (1 + |α|) ^ 4) *
          ((P / (k₁ : ℝ)) * (∑ d ∈ E.natAbs.divisors, if d ∣ k₁ then (d : ℝ) else 0) + W_weil) := by
        dsimp only [A]; ring

end
end MaynardPascadi.Part2Stage1A
