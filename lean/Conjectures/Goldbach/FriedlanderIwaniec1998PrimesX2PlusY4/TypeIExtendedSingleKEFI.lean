import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIEstimate
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIExtendedDyadicFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIExtendedFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.JacobiBilinearCancellation

/-!
# Full L1 Extended Type I Assembly Beyond `x^(1/2)`

Establishes the unconditional L1 Type I congruence error bound for `fiOddRep` up to
`D = x^(251/500) = x^(0.502) > x^(1/2)`:
`∑_{d ≤ x^(251/500), Squarefree d, Odd d} |fiCongCount x d - fiLocalDensity d * fiMainScale x|
  ≤ C_ext * x^(373/500)`.

Parameter budget on `D_lo = x^(247/500)` (`0.494`) to `D_hi = x^(251/500)` (`0.502`):
- Outer Mobius cutoff `K₀ = ⌊x^(3/500)⌋₊` (`0.006`): tail `k > K₀` bounded via divisor counting
  by `O(x^(3/4 + ε) / K₀) = O(x^(0.744 + ε))`.
- Inner `gcd(b, d) = 1` Mobius cutoff `E₀ = ⌊x^(4/500)⌋₊` (`0.008`): tail `e > E₀` bounded via
  `abs_rootCongCount_sub_main_le` by `O(D_hi * x^(1/4 + ε) / E₀) = O(x^(0.744 + ε))`.
- Box smoothing `L = ⌊x^(243/500)⌋₊` (`0.486`) and Fourier cutoff `H = ⌊x^(14/500)⌋₊` (`0.028`):
  - Top cap `b' > B_cut`: `O(K₀^2 * L^2 * x^(-3/4) * D_hi * x^ε) = O(x^(0.736 + ε))`.
  - Smoothing boundary: `O(L * x^(1/4 + ε)) = O(x^(0.736 + ε))`.
  - Fourier tail (`|h| > H`): `O(x^(3/4 + ε) * (D_hi / L)^3 / H^2) = O(x^(0.742 + ε))`.
  - Short Fourier Large Sieve (`1 ≤ |h| ≤ H`): `O(x^(0.718 + ε))`.
All terms are bounded by `O(x^(373/500))` (`0.746 < 0.75`).
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators

/-! ### Section 1: Small-Moduli L1 Bound (`d ≤ x^(247/500)`) and Large-`k` Divisor Tail -/

/-- Small-moduli L1 Type I bound (`d ≤ D_lo ≤ x^(247/500)`) directly from `TypeIEstimate`. -/
theorem sum_small_moduli_typeI_le :
    ∃ C_sm : ℝ, 0 < C_sm ∧
      ∀ x : ℝ, 16 ≤ x →
        ∀ S_sm : Finset ℕ,
          (∀ d ∈ S_sm, d ∈ Finset.Icc 1 ⌊x ^ ((247 : ℝ) / 500)⌋₊ ∧ Squarefree d ∧ Odd d) →
          (∑ d ∈ S_sm, |fiCongCount x d - fiLocalDensity d * fiMainScale x|) ≤
            C_sm * x ^ ((373 : ℝ) / 500) := by
  obtain ⟨C_div, hCdiv_pos, hdiv⟩ := divisor_card_le_rpow (ε := (1 : ℝ) / 2000) (by norm_num)
  refine ⟨48000000 * (C_div + C_div ^ 2 + 1), by positivity, fun x hx16 S_sm hS => ?_⟩
  have hx4 : 4 ≤ x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  set D_lo : ℕ := ⌊x ^ ((247 : ℝ) / 500)⌋₊
  have hD_le : (D_lo : ℝ) ≤ x ^ ((247 : ℝ) / 500) := Nat.floor_le (by positivity)
  have hD1 : 1 ≤ D_lo := Nat.le_floor (Real.one_le_rpow hx1 (by norm_num))
  have hlog_le : Real.log x + 1 ≤ 4000 * x ^ ((1 : ℝ) / 2000) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos ((1 : ℝ) / 2000))
    rw [Real.log_rpow hx_pos] at h1
    have h2 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 2000) := Real.one_le_rpow hx1 (by norm_num)
    linarith
  have hpt : ∀ d ∈ S_sm,
      |fiCongCount x d - fiLocalDensity d * fiMainScale x| ≤
        8000 * C_div * x ^ ((502 : ℝ) / 2000) +
        12000 * C_div ^ 2 * x ^ ((1003 : ℝ) / 2000) * (1 / (d : ℝ)) := by
    intro d hd
    rcases hS d hd with ⟨hd_icc, hd_sqf, hd_odd⟩
    rcases Finset.mem_Icc.mp hd_icc with ⟨hd1, hd_ub⟩
    have hd_rle : (d : ℝ) ≤ x := by
      calc (d : ℝ) ≤ (D_lo : ℝ) := by exact_mod_cast hd_ub
        _ ≤ x ^ ((247 : ℝ) / 500) := hD_le
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        _ = x := Real.rpow_one x
    have htau : (d.divisors.card : ℝ) ≤ C_div * x ^ ((1 : ℝ) / 2000) := by
      calc (d.divisors.card : ℝ) ≤ C_div * (d : ℝ) ^ ((1 : ℝ) / 2000) := hdiv d hd1
        _ ≤ C_div * x ^ ((1 : ℝ) / 2000) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hd_rle (by norm_num)) hCdiv_pos.le
    have hrho : (rho d : ℝ) ≤ C_div * x ^ ((1 : ℝ) / 2000) :=
      le_trans (by exact_mod_cast rho_le_card_divisors hd_sqf hd_odd) htau
    have htypeI := abs_fiCongCount_sub_main_le hx4 hd_sqf hd_odd
    have hsqrt_x : Real.sqrt x = x ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
    have hsqrt4_x : Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; norm_num
    rw [hsqrt4_x, hsqrt_x] at htypeI
    have ht1 : 2 * (rho d : ℝ) * x ^ ((1 : ℝ) / 4) * (Real.log x + 1) ≤
        8000 * C_div * x ^ ((502 : ℝ) / 2000) := by
      calc 2 * (rho d : ℝ) * x ^ ((1 : ℝ) / 4) * (Real.log x + 1)
          ≤ 2 * (C_div * x ^ ((1 : ℝ) / 2000)) * x ^ ((1 : ℝ) / 4) * (4000 * x ^ ((1 : ℝ) / 2000)) := by
            have hlog_nn : 0 ≤ Real.log x + 1 := by linarith [Real.log_nonneg hx1]
            gcongr
        _ = 8000 * C_div * (x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2000)) := by ring
        _ = 8000 * C_div * x ^ ((502 : ℝ) / 2000) := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
    have hrho_tau : (rho d : ℝ) * (d.divisors.card : ℝ) ≤ C_div ^ 2 * x ^ ((2 : ℝ) / 2000) := by
      calc (rho d : ℝ) * (d.divisors.card : ℝ)
          ≤ (C_div * x ^ ((1 : ℝ) / 2000)) * (C_div * x ^ ((1 : ℝ) / 2000)) :=
            mul_le_mul hrho htau (Nat.cast_nonneg _) (by positivity)
        _ = C_div ^ 2 * (x ^ ((1 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000)) := by ring
        _ = C_div ^ 2 * x ^ ((2 : ℝ) / 2000) := by rw [← Real.rpow_add hx_pos]; norm_num
    have ht2 : 3 * ((rho d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ)) * x ^ ((1 : ℝ) / 2) * (Real.log x + 1) ≤
        12000 * C_div ^ 2 * x ^ ((1003 : ℝ) / 2000) * (1 / (d : ℝ)) := by
      calc 3 * ((rho d : ℝ) * (d.divisors.card : ℝ) / (d : ℝ)) * x ^ ((1 : ℝ) / 2) * (Real.log x + 1)
          ≤ 3 * (C_div ^ 2 * x ^ ((2 : ℝ) / 2000) / (d : ℝ)) * x ^ ((1 : ℝ) / 2) * (4000 * x ^ ((1 : ℝ) / 2000)) := by
            have hlog_nn : 0 ≤ Real.log x + 1 := by linarith [Real.log_nonneg hx1]
            gcongr
        _ = 12000 * C_div ^ 2 * (x ^ ((2 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 2000)) * (1 / (d : ℝ)) := by ring
        _ = 12000 * C_div ^ 2 * x ^ ((1003 : ℝ) / 2000) * (1 / (d : ℝ)) := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
    linarith [htypeI, ht1, ht2]
  have hsub : S_sm ⊆ Finset.Icc 1 D_lo := fun d hd => (hS d hd).1
  have hcard : (S_sm.card : ℝ) ≤ x ^ ((247 : ℝ) / 500) := by
    have hc : S_sm.card ≤ D_lo := by
      have := Finset.card_le_card hsub; rw [Nat.card_Icc] at this; omega
    exact le_trans (by exact_mod_cast hc) hD_le
  have hharm : ∑ d ∈ S_sm, (1 : ℝ) / (d : ℝ) ≤ 4000 * x ^ ((1 : ℝ) / 2000) := by
    have h1 : ∑ d ∈ S_sm, (1 : ℝ) / (d : ℝ) ≤ ∑ d ∈ Finset.Icc 1 D_lo, (1 : ℝ) / (d : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 := sum_Icc_one_div_le_log_add_one D_lo hD1
    have hlogD : Real.log (D_lo : ℝ) ≤ Real.log x :=
      Real.log_le_log (by exact_mod_cast hD1)
        (le_trans hD_le (le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (247 : ℝ) / 500 ≤ 1))
          (by rw [Real.rpow_one])))
    linarith
  calc (∑ d ∈ S_sm, |fiCongCount x d - fiLocalDensity d * fiMainScale x|)
      ≤ ∑ d ∈ S_sm, (8000 * C_div * x ^ ((502 : ℝ) / 2000) +
          12000 * C_div ^ 2 * x ^ ((1003 : ℝ) / 2000) * (1 / (d : ℝ))) := Finset.sum_le_sum hpt
    _ = (S_sm.card : ℝ) * (8000 * C_div * x ^ ((502 : ℝ) / 2000)) +
        (12000 * C_div ^ 2 * x ^ ((1003 : ℝ) / 2000)) * (∑ d ∈ S_sm, (1 : ℝ) / (d : ℝ)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ x ^ ((247 : ℝ) / 500) * (8000 * C_div * x ^ ((502 : ℝ) / 2000)) +
        (12000 * C_div ^ 2 * x ^ ((1003 : ℝ) / 2000)) * (4000 * x ^ ((1 : ℝ) / 2000)) := by gcongr
    _ = 8000 * C_div * (x ^ ((247 : ℝ) / 500) * x ^ ((502 : ℝ) / 2000)) +
        48000000 * C_div ^ 2 * (x ^ ((1003 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2000)) := by ring
    _ = 8000 * C_div * x ^ ((1490 : ℝ) / 2000) + 48000000 * C_div ^ 2 * x ^ ((1004 : ℝ) / 2000) := by
        rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
    _ ≤ 48000000 * (C_div + C_div ^ 2 + 1) * x ^ ((373 : ℝ) / 500) := by
        have h1 : x ^ ((1490 : ℝ) / 2000) ≤ x ^ ((373 : ℝ) / 500) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        have h2 : x ^ ((1004 : ℝ) / 2000) ≤ x ^ ((373 : ℝ) / 500) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        have hnn : 0 ≤ x ^ ((373 : ℝ) / 500) := by positivity
        have hC2 : 0 ≤ C_div ^ 2 := sq_nonneg C_div
        nlinarith

/-- Large-`k` divisor-counting bound: for any `S ⊆ Icc 1 D_max` (`1 ≤ D_max`), `K₀ ≥ 1`, and `x ≥ 16`:
`∑_{d ∈ S} ∑_{k ∈ Icc (K₀ + 1) ⌊x^(1/4)⌋₊, Odd k ∧ Coprime k d} (fiScaledCongCount x d k : ℝ)`
is bounded by `C_div * x^(3/4 + 1/2000) * (2 / K₀)`. -/
theorem sum_large_k_fiScaledCongCount_le :
    ∃ C_lk : ℝ, 0 < C_lk ∧
      ∀ x : ℝ, 16 ≤ x →
        ∀ (S : Finset ℕ) (K₀ : ℕ), 1 ≤ K₀ → (∀ d ∈ S, 1 ≤ d) →
          (∑ d ∈ S, ∑ k ∈ (Finset.Icc (K₀ + 1) ⌊Real.sqrt (Real.sqrt x)⌋₊).filter
              (fun k => Odd k ∧ Nat.Coprime k d),
            (fiScaledCongCount x d k : ℝ)) ≤
          C_lk * (x ^ ((3 : ℝ) / 4 + (1 : ℝ) / 2000) / (K₀ : ℝ)) := by
  obtain ⟨C_div, hCdiv_pos, hdiv⟩ := divisor_card_le_rpow (ε := (1 : ℝ) / 2000) (by norm_num)
  refine ⟨4 * C_div, by positivity, fun x hx16 S K₀ hK₀ hS1 => ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hx_pos : 0 < x := by linarith
  set B_all : ℕ := ⌊Real.sqrt (Real.sqrt x)⌋₊
  -- Swap sums so k ∈ Icc (K₀ + 1) B_all is outside and d ∈ S is inside!
  have hswap : (∑ d ∈ S, ∑ k ∈ (Finset.Icc (K₀ + 1) B_all).filter (fun k => Odd k ∧ Nat.Coprime k d),
        (fiScaledCongCount x d k : ℝ)) ≤
      ∑ k ∈ Finset.Icc (K₀ + 1) B_all,
        ∑ d ∈ S, (fiScaledCongCount x d k : ℝ) := by
    calc _ ≤ ∑ d ∈ S, ∑ k ∈ Finset.Icc (K₀ + 1) B_all, (fiScaledCongCount x d k : ℝ) := by
          apply Finset.sum_le_sum; intro d _
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.cast_nonneg _)
      _ = ∑ k ∈ Finset.Icc (K₀ + 1) B_all, ∑ d ∈ S, (fiScaledCongCount x d k : ℝ) := Finset.sum_comm
  refine le_trans hswap ?_
  -- For a fixed k ≥ 1, unfold fiScaledCongCount and countParityCong:
  -- For each b ∈ Icc 1 ⌊x^(1/4)/k⌋₊ and a ∈ Icc 1 ⌊√x/k⌋₊, d | (a^2 + (k*b^2)^2) implies d ∈ (a^2 + k^2*b^4).divisors!
  have hk_bound : ∀ k ∈ Finset.Icc (K₀ + 1) B_all,
      (∑ d ∈ S, (fiScaledCongCount x d k : ℝ)) ≤
        C_div * x ^ ((3 : ℝ) / 4 + (1 : ℝ) / 2000) * (1 / ((k : ℝ) ^ 2)) := by
    intro k hk
    rcases Finset.mem_Icc.mp hk with ⟨hk_lo, _⟩
    have hk1 : 1 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    set Bk : ℕ := ⌊Real.sqrt (Real.sqrt x) / (k : ℝ)⌋₊
    set Ak : ℕ := ⌊Real.sqrt x / (k : ℝ)⌋₊
    have hstep1 : ∀ d ∈ S,
        fiScaledCongCount x d k ≤
          ∑ b ∈ Finset.Icc 1 Bk, ∑ a ∈ Finset.Icc 1 Ak,
            if d ∣ a ^ 2 + (k * b ^ 2) ^ 2 then 1 else 0 := by
      intro d _
      unfold fiScaledCongCount countParityCong
      calc ∑ b ∈ (Finset.Icc 1 Bk).filter (fun b => Nat.Coprime b d), _
          ≤ ∑ b ∈ Finset.Icc 1 Bk,
              ((Finset.Icc 1 ⌊Real.sqrt (x - ((k * b : ℕ) : ℝ) ^ 4) / (k : ℝ)⌋₊).filter
                (fun a => a % 2 = (1 - b % 2) % 2 ∧ d ∣ a ^ 2 + (k * b ^ 2) ^ 2)).card :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        _ ≤ ∑ b ∈ Finset.Icc 1 Bk, ∑ a ∈ Finset.Icc 1 Ak,
              if d ∣ a ^ 2 + (k * b ^ 2) ^ 2 then 1 else 0 := by
              apply Finset.sum_le_sum; intro b _
              rw [← Finset.card_filter]
              apply Finset.card_le_card
              intro a ha
              simp only [Finset.mem_filter, Finset.mem_Icc] at ha ⊢
              have hsub_le : x - ((k * b : ℕ) : ℝ) ^ 4 ≤ x := by
                linarith [pow_nonneg (Nat.cast_nonneg (k * b) : (0 : ℝ) ≤ ((k * b : ℕ) : ℝ)) 4]
              have hfl_le : ⌊Real.sqrt (x - ((k * b : ℕ) : ℝ) ^ 4) / (k : ℝ)⌋₊ ≤ Ak :=
                Nat.floor_mono (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hsub_le) hk_pos.le)
              exact ⟨⟨ha.1.1, le_trans ha.1.2 hfl_le⟩, ha.2.2⟩
    have hsum_nat : ∑ d ∈ S, fiScaledCongCount x d k ≤
        ∑ b ∈ Finset.Icc 1 Bk, ∑ a ∈ Finset.Icc 1 Ak, (a ^ 2 + (k * b ^ 2) ^ 2).divisors.card := by
      calc ∑ d ∈ S, fiScaledCongCount x d k
          ≤ ∑ d ∈ S, ∑ b ∈ Finset.Icc 1 Bk, ∑ a ∈ Finset.Icc 1 Ak,
              if d ∣ a ^ 2 + (k * b ^ 2) ^ 2 then 1 else 0 := Finset.sum_le_sum hstep1
        _ = ∑ b ∈ Finset.Icc 1 Bk, ∑ a ∈ Finset.Icc 1 Ak,
              ∑ d ∈ S, if d ∣ a ^ 2 + (k * b ^ 2) ^ 2 then 1 else 0 := by
              rw [Finset.sum_comm]
              apply Finset.sum_congr rfl; intro b _
              exact Finset.sum_comm
        _ ≤ ∑ b ∈ Finset.Icc 1 Bk, ∑ a ∈ Finset.Icc 1 Ak, (a ^ 2 + (k * b ^ 2) ^ 2).divisors.card := by
              apply Finset.sum_le_sum; intro b hb
              apply Finset.sum_le_sum; intro a ha
              rcases Finset.mem_Icc.mp ha with ⟨ha1, _⟩
              rw [← Finset.card_filter]
              apply Finset.card_le_card
              intro d hd
              simp only [Finset.mem_filter, Nat.mem_divisors] at hd ⊢
              exact ⟨hd.2, by nlinarith⟩
    calc (∑ d ∈ S, (fiScaledCongCount x d k : ℝ))
        = ((∑ d ∈ S, fiScaledCongCount x d k : ℕ) : ℝ) := (Nat.cast_sum _ _).symm
      _ ≤ ∑ b ∈ Finset.Icc 1 Bk, ∑ a ∈ Finset.Icc 1 Ak,
            ((a ^ 2 + (k * b ^ 2) ^ 2).divisors.card : ℝ) := by
            exact_mod_cast hsum_nat
      _ ≤ ∑ _b ∈ Finset.Icc 1 Bk, ∑ _a ∈ Finset.Icc 1 Ak,
            (C_div * x ^ ((1 : ℝ) / 2000)) := by
            apply Finset.sum_le_sum; intro b hb
            apply Finset.sum_le_sum; intro a ha
            rcases Finset.mem_Icc.mp hb with ⟨hb1, hb_ub⟩
            rcases Finset.mem_Icc.mp ha with ⟨ha1, ha_ub⟩
            have hm1 : 1 ≤ a ^ 2 + (k * b ^ 2) ^ 2 := by nlinarith
            have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
            have ha_le : (a : ℝ) ≤ Real.sqrt x / (k : ℝ) :=
              le_trans (by exact_mod_cast ha_ub) (Nat.floor_le (by positivity))
            have hb_le : (b : ℝ) ≤ Real.sqrt (Real.sqrt x) / (k : ℝ) :=
              le_trans (by exact_mod_cast hb_ub) (Nat.floor_le (by positivity))
            have hka_sq : (a : ℝ) ^ 2 ≤ x / 4 := by
              have h1 : (a : ℝ) ^ 2 ≤ (Real.sqrt x / (k : ℝ)) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) ha_le 2
              rw [div_pow, Real.sq_sqrt hx_pos.le] at h1
              have h2 : x / ((k : ℝ) ^ 2) ≤ x / 4 :=
                div_le_div_of_nonneg_left hx_pos.le (by norm_num) (by nlinarith)
              linarith
            have hkb_sq : ((k : ℝ) * (b : ℝ) ^ 2) ^ 2 ≤ x / 4 := by
              have hkb : (k : ℝ) * (b : ℝ) ≤ Real.sqrt (Real.sqrt x) :=
                (le_div_iff₀' hk_pos).mp hb_le
              have hkb4 : ((k : ℝ) * (b : ℝ)) ^ 4 ≤ x := by
                have h1 : ((k : ℝ) * (b : ℝ)) ^ 2 ≤ Real.sqrt x := by
                  have := pow_le_pow_left₀ (by positivity) hkb 2
                  rwa [Real.sq_sqrt (Real.sqrt_nonneg x)] at this
                have h2 := pow_le_pow_left₀ (by positivity) h1 2
                rw [Real.sq_sqrt hx_pos.le] at h2
                linarith [show (((k : ℝ) * (b : ℝ)) ^ 2) ^ 2 = ((k : ℝ) * (b : ℝ)) ^ 4 by ring]
              have hcast : ((k : ℝ) * (b : ℝ) ^ 2) ^ 2 = (((k : ℝ) * (b : ℝ)) ^ 4) / ((k : ℝ) ^ 2) := by
                field_simp [hk_pos.ne']
              rw [hcast]
              calc (((k : ℝ) * (b : ℝ)) ^ 4) / ((k : ℝ) ^ 2)
                  ≤ x / ((k : ℝ) ^ 2) := div_le_div_of_nonneg_right hkb4 (by positivity)
                _ ≤ x / 4 := div_le_div_of_nonneg_left hx_pos.le (by norm_num) (by nlinarith)
            have hm_le_x : ((a ^ 2 + (k * b ^ 2) ^ 2 : ℕ) : ℝ) ≤ x := by
              push_cast; linarith
            calc ((a ^ 2 + (k * b ^ 2) ^ 2).divisors.card : ℝ)
                ≤ C_div * ((a ^ 2 + (k * b ^ 2) ^ 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 2000) := hdiv _ hm1
              _ ≤ C_div * x ^ ((1 : ℝ) / 2000) :=
                  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le_x (by norm_num)) hCdiv_pos.le
      _ = ((Finset.Icc 1 Bk).card : ℝ) * (((Finset.Icc 1 Ak).card : ℝ) * (C_div * x ^ ((1 : ℝ) / 2000))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.sqrt (Real.sqrt x) / (k : ℝ)) * ((Real.sqrt x / (k : ℝ)) * (C_div * x ^ ((1 : ℝ) / 2000))) := by
            have hBk_card : ((Finset.Icc 1 Bk).card : ℝ) ≤ Real.sqrt (Real.sqrt x) / (k : ℝ) := by
              have hc : (Finset.Icc 1 Bk).card ≤ Bk := by rw [Nat.card_Icc]; omega
              exact le_trans (by exact_mod_cast hc) (Nat.floor_le (by positivity))
            have hAk_card : ((Finset.Icc 1 Ak).card : ℝ) ≤ Real.sqrt x / (k : ℝ) := by
              have hc : (Finset.Icc 1 Ak).card ≤ Ak := by rw [Nat.card_Icc]; omega
              exact le_trans (by exact_mod_cast hc) (Nat.floor_le (by positivity))
            gcongr
      _ = C_div * x ^ ((3 : ℝ) / 4 + (1 : ℝ) / 2000) * (1 / ((k : ℝ) ^ 2)) := by
            have hprod : Real.sqrt (Real.sqrt x) * Real.sqrt x * x ^ ((1 : ℝ) / 2000) =
                x ^ ((3 : ℝ) / 4 + (1 : ℝ) / 2000) := by
              rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le,
                ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
              norm_num
            calc (Real.sqrt (Real.sqrt x) / (k : ℝ)) * ((Real.sqrt x / (k : ℝ)) * (C_div * x ^ ((1 : ℝ) / 2000)))
                = C_div * (Real.sqrt (Real.sqrt x) * Real.sqrt x * x ^ ((1 : ℝ) / 2000)) * (1 / ((k : ℝ) ^ 2)) := by ring
              _ = C_div * x ^ ((3 : ℝ) / 4 + (1 : ℝ) / 2000) * (1 / ((k : ℝ) ^ 2)) := by rw [hprod]
  -- Sum 1 / k^2 over k ∈ Icc (K₀ + 1) B_all: bounded by 1 / K₀!
  have hsum_inv_sq : (∑ k ∈ Finset.Icc (K₀ + 1) B_all, (1 : ℝ) / ((k : ℝ) ^ 2)) ≤ 1 / (K₀ : ℝ) := by
    have hterm : ∀ k ∈ Finset.Icc (K₀ + 1) B_all,
        (1 : ℝ) / ((k : ℝ) ^ 2) ≤ (1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ) := by
      intro k hk
      rcases Finset.mem_Icc.mp hk with ⟨hk_lo, _⟩
      have hk1 : 1 ≤ k - 1 := by omega
      have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := Nat.cast_sub (by omega)
      have hp1 : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hk1
      have hp2 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      rw [div_sub_div (1 : ℝ) (1 : ℝ) hp1.ne' hp2.ne', div_le_div_iff₀ (by positivity) (by positivity), hsub]
      nlinarith
    have htele : ∀ n : ℕ,
        (∑ k ∈ Finset.Icc (K₀ + 1) (K₀ + n),
          ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ))) =
        if n = 0 then 0 else (1 : ℝ) / (K₀ : ℝ) - (1 : ℝ) / ((K₀ + n : ℕ) : ℝ) := by
      intro n; induction n with
      | zero =>
        simp only [add_zero, ↓reduceIte]
        rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
      | succ m ih =>
        have hsp : Finset.Icc (K₀ + 1) (K₀ + (m + 1)) =
            insert (K₀ + m + 1) (Finset.Icc (K₀ + 1) (K₀ + m)) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsp, Finset.sum_insert (by simp), ih]
        have hsub : K₀ + m + 1 - 1 = K₀ + m := by omega
        have hadd : K₀ + (m + 1) = K₀ + m + 1 := by omega
        rw [hsub, hadd]
        by_cases hm0 : m = 0
        · subst hm0; simp
        · simp only [hm0, Nat.succ_ne_zero, ↓reduceIte]; ring
    by_cases hemp : B_all < K₀ + 1
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
    · push Not at hemp
      set n : ℕ := B_all - K₀
      have hB_eq : B_all = K₀ + n := by omega
      calc (∑ k ∈ Finset.Icc (K₀ + 1) B_all, (1 : ℝ) / ((k : ℝ) ^ 2))
          ≤ ∑ k ∈ Finset.Icc (K₀ + 1) B_all,
              ((1 : ℝ) / ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / (k : ℝ)) := Finset.sum_le_sum hterm
        _ = if n = 0 then 0 else (1 : ℝ) / (K₀ : ℝ) - (1 : ℝ) / ((K₀ + n : ℕ) : ℝ) := by
              rw [hB_eq, htele n]
        _ ≤ 1 / (K₀ : ℝ) := by
              split_ifs
              · positivity
              · have : (0 : ℝ) ≤ (1 : ℝ) / ((K₀ + n : ℕ) : ℝ) := by positivity
                linarith
  calc (∑ k ∈ Finset.Icc (K₀ + 1) B_all, ∑ d ∈ S, (fiScaledCongCount x d k : ℝ))
      ≤ ∑ k ∈ Finset.Icc (K₀ + 1) B_all,
          (C_div * x ^ ((3 : ℝ) / 4 + (1 : ℝ) / 2000) * (1 / ((k : ℝ) ^ 2))) :=
          Finset.sum_le_sum hk_bound
    _ = (C_div * x ^ ((3 : ℝ) / 4 + (1 : ℝ) / 2000)) *
          (∑ k ∈ Finset.Icc (K₀ + 1) B_all, (1 : ℝ) / ((k : ℝ) ^ 2)) := by rw [← Finset.mul_sum]
    _ ≤ (C_div * x ^ ((3 : ℝ) / 4 + (1 : ℝ) / 2000)) * (1 / (K₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_inv_sq (by positivity)
    _ ≤ 4 * C_div * (x ^ ((3 : ℝ) / 4 + (1 : ℝ) / 2000) / (K₀ : ℝ)) := by
          have hnn : 0 ≤ C_div * (x ^ ((3 : ℝ) / 4 + (1 : ℝ) / 2000) / (K₀ : ℝ)) := by positivity
          have hrew : (C_div * x ^ ((3 : ℝ) / 4 + (1 : ℝ) / 2000)) * (1 / (K₀ : ℝ)) =
              C_div * (x ^ ((3 : ℝ) / 4 + (1 : ℝ) / 2000) / (K₀ : ℝ)) := by ring
          linarith

/-! ### Section 2: Inner `gcd(b, d) = 1` Mobius Inversion and Dyadic Large-Moduli Bound -/

/-- Exact Mobius expansion of `(fiScaledCongCount x d k : ℝ) - (rho d / (2 d)) * fiScaledCoprimeAreaSum x d k`
when `d` is odd squarefree and `Nat.Coprime k d`:
equals `∑ e ∈ d.divisors, μ(e) * ∑ b' ∈ Icc 1 ⌊x^(1/4) / (k * e)⌋₊,
  (rootCongCount (1 - (e * b') % 2) (k * (e * b')^2) d ⌊y(e * b')⌋₊ - (rho d / (2 d)) * y(e * b'))`
where `y(b) = √(x - (k * b)^4) / k`. -/
lemma fiScaledCongCount_sub_area_eq_mobius {x : ℝ} (_hx : 1 ≤ x) {d k : ℕ}
    (hd : Squarefree d) (hodd : Odd d) (hk : 1 ≤ k) (hcop_kd : Nat.Coprime k d) :
    (fiScaledCongCount x d k : ℝ) - ((rho d : ℝ) / (2 * (d : ℝ))) * fiScaledCoprimeAreaSum x d k =
      ∑ e ∈ d.divisors, (ArithmeticFunction.moebius e : ℝ) *
        ∑ b' ∈ Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ)⌋₊,
          (rootCongCount (1 - (e * b') % 2) (k * (e * b') ^ 2) d
              ⌊Real.sqrt (x - ((k * (e * b') : ℕ) : ℝ) ^ 4) / (k : ℝ)⌋₊ -
            ((rho d : ℝ) / (2 * (d : ℝ))) *
              (Real.sqrt (x - ((k * (e * b') : ℕ) : ℝ) ^ 4) / (k : ℝ))) := by
  have hd_pos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set B : ℕ := ⌊Real.sqrt (Real.sqrt x) / (k : ℝ)⌋₊
  let g (b : ℕ) : ℝ :=
    rootCongCount (1 - b % 2) (k * b ^ 2) d ⌊Real.sqrt (x - ((k * b : ℕ) : ℝ) ^ 4) / (k : ℝ)⌋₊ -
      ((rho d : ℝ) / (2 * (d : ℝ))) * (Real.sqrt (x - ((k * b : ℕ) : ℝ) ^ 4) / (k : ℝ))
  have hlhs : (fiScaledCongCount x d k : ℝ) -
      ((rho d : ℝ) / (2 * (d : ℝ))) * fiScaledCoprimeAreaSum x d k =
      ∑ b ∈ (Finset.Icc 1 B).filter (fun b => Nat.Coprime b d), g b := by
    unfold fiScaledCongCount fiScaledCoprimeAreaSum
    rw [Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro b hb
    have hcop_b : Nat.Coprime b d := (Finset.mem_filter.mp hb).2
    have hcop_c : Nat.Coprime (k * b ^ 2) d := hcop_kd.mul_left (hcop_b.pow_left 2)
    rw [countParityCong_eq_rootCongCount hd_pos hodd hcop_c]
  rw [hlhs, Finset.sum_filter]
  have hmob : ∀ b ∈ Finset.Icc 1 B,
      (if Nat.Coprime b d then g b else 0) =
        ∑ e ∈ d.divisors, if e ∣ b then (ArithmeticFunction.moebius e : ℝ) * g b else 0 := by
    intro b _
    have hset : d.divisors.filter (fun e => e ∣ b) = (Nat.gcd b d).divisors := by
      ext e; simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hed, hd0⟩, heb⟩
        exact ⟨Nat.dvd_gcd heb hed, Nat.ne_of_gt (Nat.gcd_pos_of_pos_right b (Nat.pos_of_ne_zero hd0))⟩
      · rintro ⟨heg, _⟩
        exact ⟨⟨dvd_trans heg (Nat.gcd_dvd_right b d), hd.ne_zero⟩,
          dvd_trans heg (Nat.gcd_dvd_left b d)⟩
    rw [← Finset.sum_filter, hset, ← Finset.sum_mul, sum_moebius_divisors_real (Nat.gcd b d)]
    by_cases hcop : Nat.Coprime b d <;> simp [hcop]
  rw [Finset.sum_congr rfl hmob, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e he
  have hed : e ∣ d := (Nat.mem_divisors.mp he).1
  have he_pos : 0 < e := Nat.pos_of_dvd_of_pos hed hd_pos
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun b _ => b / e) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_Icc] at hb ⊢
    rcases hb.2 with ⟨b', rfl⟩
    rw [Nat.mul_div_cancel_left b' he_pos]
    have hb'1 : 1 ≤ b' := by
      by_contra h; have : b' = 0 := by omega
      rw [this, mul_zero] at hb; omega
    refine ⟨hb'1, Nat.le_floor ?_⟩
    have hke_pos : (0 : ℝ) < ((k * e : ℕ) : ℝ) := by
      have : 0 < k * e := Nat.mul_pos (by omega) he_pos
      exact_mod_cast this
    rw [le_div_iff₀ hke_pos]
    have h1 : ((e * b' : ℕ) : ℝ) ≤ Real.sqrt (Real.sqrt x) / (k : ℝ) :=
      le_trans (Nat.cast_le.mpr hb.1.2) (Nat.floor_le (by positivity))
    have h2 := (le_div_iff₀ hk_pos).mp h1
    push_cast at h2 ⊢; linarith
  · intro b₁ hb₁ b₂ hb₂ heq
    simp only [Finset.mem_filter] at hb₁ hb₂
    rcases hb₁.2 with ⟨q₁, rfl⟩; rcases hb₂.2 with ⟨q₂, rfl⟩
    rw [Nat.mul_div_cancel_left _ he_pos, Nat.mul_div_cancel_left _ he_pos] at heq
    rw [heq]
  · intro b' hb'
    simp only [Finset.mem_Icc] at hb'
    refine ⟨e * b', ?_, Nat.mul_div_cancel_left b' he_pos⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.mul_pos he_pos (by omega), Nat.le_floor ?_⟩, ⟨b', rfl⟩⟩
    rw [le_div_iff₀ hk_pos]
    have hke_pos : (0 : ℝ) < ((k * e : ℕ) : ℝ) := by
      have : 0 < k * e := Nat.mul_pos (by omega) he_pos
      exact_mod_cast this
    have h1 : (b' : ℝ) ≤ Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ) :=
      le_trans (Nat.cast_le.mpr hb'.2) (Nat.floor_le (by positivity))
    have h2 := (le_div_iff₀ hke_pos).mp h1
    push_cast at h2 ⊢; linarith
  · intro b hb
    simp only [Finset.mem_filter] at hb
    rw [Nat.mul_div_cancel' hb.2]

private lemma dyadic_smoothed_three_terms_le
    {x Y_max : ℝ} {D₁ L H P_card B_cut k e : ℕ}
    (hx1 : 1 ≤ x) (hx_pos : 0 < x)
    (hD₁_pos_nat : 1 ≤ D₁) (hk1 : 1 ≤ k) (he1 : 1 ≤ e) (hL1 : 1 ≤ L) (hH1 : 1 ≤ H)
    (hL_lb : (1 / 2 : ℝ) * x ^ ((243 : ℝ) / 500) ≤ (L : ℝ))
    (hH_ub : (H : ℝ) ≤ x ^ ((14 : ℝ) / 500))
    (hH_lb : (1 / 2 : ℝ) * x ^ ((14 : ℝ) / 500) ≤ (H : ℝ))
    (hD₁_ub : (D₁ : ℝ) ≤ x ^ ((251 : ℝ) / 500))
    (hD₁_lb : (1 / 2 : ℝ) * x ^ ((247 : ℝ) / 500) ≤ (D₁ : ℝ))
    (hY_nn : 0 ≤ Y_max)
    (hYmax_ub : Y_max ≤ 9 * x ^ ((1 : ℝ) / 2))
    (hL_ub : (L : ℝ) ≤ x ^ ((243 : ℝ) / 500))
    (hBcut_ub : (B_cut : ℝ) ≤ x ^ ((1 : ℝ) / 4) / ((k : ℝ) * (e : ℝ)))
    (hP_over_D₁ : (P_card : ℝ) / (D₁ : ℝ) ≤ 8004 * x ^ ((1 : ℝ) / 2000))
    (hP_le_rpow : (P_card : ℝ) ≤ 32016 * x ^ ((1005 : ℝ) / 2000)) :
    (((6 * (L : ℝ) + 1) * (B_cut : ℝ)) / (D₁ : ℝ)) * (P_card : ℝ) +
    ((2 * Y_max * (B_cut : ℝ)) / (D₁ : ℝ)) *
      ((((D₁ : ℝ) / (L : ℝ)) ^ 3) / ((H : ℝ) ^ 2)) * (P_card : ℝ) +
    ((2 * (H : ℝ)) / (D₁ : ℝ)) *
      (2 * Y_max + 12 * Real.pi * (((H * (k * e ^ 2) * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ))) *
      (Real.sqrt (P_card : ℝ) *
        Real.sqrt (4 * (4 * (((H * (k * e ^ 2)) * B_cut ^ 2 : ℕ) : ℝ) +
          4 * ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 + 4) * (B_cut : ℝ))) ≤
    4000000000 * (x ^ ((1486 : ℝ) / 2000) / ((k : ℝ) * (e : ℝ)) + x ^ ((1462 : ℝ) / 2000)) := by
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have he_rpos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he1
  have hD_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁_pos_nat
  have hTermA : (((6 * (L : ℝ) + 1) * (B_cut : ℝ)) / (D₁ : ℝ)) * (P_card : ℝ) ≤
      56028 * (x ^ ((1486 : ℝ) / 2000) / ((k : ℝ) * (e : ℝ))) := by
    have h7L : 6 * (L : ℝ) + 1 ≤ 7 * x ^ ((243 : ℝ) / 500) := by
      have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      linarith
    have hm1 : (6 * (L : ℝ) + 1) * (B_cut : ℝ) ≤
        (7 * x ^ ((243 : ℝ) / 500)) * (x ^ ((1 : ℝ) / 4) / ((k : ℝ) * (e : ℝ))) :=
      mul_le_mul h7L hBcut_ub (Nat.cast_nonneg _) (by positivity)
    have hm2 : (6 * (L : ℝ) + 1) * (B_cut : ℝ) * ((P_card : ℝ) / (D₁ : ℝ)) ≤
        ((7 * x ^ ((243 : ℝ) / 500)) * (x ^ ((1 : ℝ) / 4) / ((k : ℝ) * (e : ℝ)))) *
          (8004 * x ^ ((1 : ℝ) / 2000)) :=
      mul_le_mul hm1 hP_over_D₁ (by positivity) (by positivity)
    calc (((6 * (L : ℝ) + 1) * (B_cut : ℝ)) / (D₁ : ℝ)) * (P_card : ℝ)
        = (6 * (L : ℝ) + 1) * (B_cut : ℝ) * ((P_card : ℝ) / (D₁ : ℝ)) := by ring
      _ ≤ ((7 * x ^ ((243 : ℝ) / 500)) * (x ^ ((1 : ℝ) / 4) / ((k : ℝ) * (e : ℝ)))) *
            (8004 * x ^ ((1 : ℝ) / 2000)) := hm2
      _ = 56028 * ((x ^ ((243 : ℝ) / 500) * x ^ ((1 : ℝ) / 4) * x ^ ((1 : ℝ) / 2000)) / ((k : ℝ) * (e : ℝ))) := by ring
      _ = 56028 * (x ^ ((1473 : ℝ) / 2000) / ((k : ℝ) * (e : ℝ))) := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
      _ ≤ 56028 * (x ^ ((1486 : ℝ) / 2000) / ((k : ℝ) * (e : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by positivity)
  have hTermB : ((2 * Y_max * (B_cut : ℝ)) / (D₁ : ℝ)) *
      ((((D₁ : ℝ) / (L : ℝ)) ^ 3) / ((H : ℝ) ^ 2)) * (P_card : ℝ) ≤
      4610304 * (x ^ ((1486 : ℝ) / 2000) / ((k : ℝ) * (e : ℝ))) := by
    have hDL : (D₁ : ℝ) / (L : ℝ) ≤ 2 * x ^ ((8 : ℝ) / 500) := by
      have hL_posR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
      rw [div_le_iff₀ hL_posR]
      calc (D₁ : ℝ) ≤ x ^ ((251 : ℝ) / 500) := hD₁_ub
        _ = 2 * x ^ ((8 : ℝ) / 500) * ((1 / 2 : ℝ) * x ^ ((243 : ℝ) / 500)) := by
            have : x ^ ((8 : ℝ) / 500) * x ^ ((243 : ℝ) / 500) = x ^ ((251 : ℝ) / 500) := by
              rw [← Real.rpow_add hx_pos]; norm_num
            linarith
        _ ≤ 2 * x ^ ((8 : ℝ) / 500) * (L : ℝ) :=
            mul_le_mul_of_nonneg_left hL_lb (by positivity)
    have hDL3 : ((D₁ : ℝ) / (L : ℝ)) ^ 3 ≤ 8 * x ^ ((24 : ℝ) / 500) := by
      calc ((D₁ : ℝ) / (L : ℝ)) ^ 3 ≤ (2 * x ^ ((8 : ℝ) / 500)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hDL 3
        _ = 8 * (x ^ ((8 : ℝ) / 500)) ^ 3 := by ring
        _ = 8 * x ^ ((24 : ℝ) / 500) := by
            congr 1; rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
    have hH2_inv : 1 / ((H : ℝ) ^ 2) ≤ 4 * x ^ (-(28 : ℝ) / 500) := by
      have hH_posR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH1
      rw [div_le_iff₀ (sq_pos_of_pos hH_posR)]
      have h1 : (1 / 4 : ℝ) * x ^ ((28 : ℝ) / 500) ≤ (H : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity) hH_lb 2
        have heq : ((1 / 2 : ℝ) * x ^ ((14 : ℝ) / 500)) ^ 2 = (1 / 4 : ℝ) * x ^ ((28 : ℝ) / 500) := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ ((14 : ℝ) / 500)) 2, ← Real.rpow_mul hx_pos.le]; norm_num
        linarith
      calc (1 : ℝ) = (4 * x ^ (-(28 : ℝ) / 500)) * ((1 / 4 : ℝ) * x ^ ((28 : ℝ) / 500)) := by
            have : x ^ (-(28 : ℝ) / 500) * x ^ ((28 : ℝ) / 500) = 1 := by
              rw [← Real.rpow_add hx_pos]; norm_num
            linarith
        _ ≤ (4 * x ^ (-(28 : ℝ) / 500)) * (H : ℝ) ^ 2 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hp12 : (2 * Y_max) * (B_cut : ℝ) ≤
        (18 * x ^ ((1 : ℝ) / 2)) * (x ^ ((1 : ℝ) / 4) / ((k : ℝ) * (e : ℝ))) :=
      mul_le_mul (by linarith) hBcut_ub (Nat.cast_nonneg _) (by positivity)
    have hp34 : (((D₁ : ℝ) / (L : ℝ)) ^ 3) * (1 / ((H : ℝ) ^ 2)) ≤
        (8 * x ^ ((24 : ℝ) / 500)) * (4 * x ^ (-(28 : ℝ) / 500)) :=
      mul_le_mul hDL3 hH2_inv (by positivity) (by positivity)
    have hp1234 := mul_le_mul hp12 hp34 (by positivity) (by positivity)
    have hp_all := mul_le_mul hp1234 hP_over_D₁ (by positivity) (by positivity)
    calc ((2 * Y_max * (B_cut : ℝ)) / (D₁ : ℝ)) * ((((D₁ : ℝ) / (L : ℝ)) ^ 3) / ((H : ℝ) ^ 2)) * (P_card : ℝ)
        = (((2 * Y_max) * (B_cut : ℝ)) * ((((D₁ : ℝ) / (L : ℝ)) ^ 3) * (1 / ((H : ℝ) ^ 2)))) *
            ((P_card : ℝ) / (D₁ : ℝ)) := by ring
      _ ≤ (((18 * x ^ ((1 : ℝ) / 2)) * (x ^ ((1 : ℝ) / 4) / ((k : ℝ) * (e : ℝ)))) *
            ((8 * x ^ ((24 : ℝ) / 500)) * (4 * x ^ (-(28 : ℝ) / 500)))) *
            (8004 * x ^ ((1 : ℝ) / 2000)) := hp_all
      _ = 4610304 * ((x ^ ((1 : ℝ) / 2) * x ^ ((1 : ℝ) / 4) * x ^ ((24 : ℝ) / 500) *
            x ^ (-(28 : ℝ) / 500) * x ^ ((1 : ℝ) / 2000)) / ((k : ℝ) * (e : ℝ))) := by ring
      _ = 4610304 * (x ^ ((1485 : ℝ) / 2000) / ((k : ℝ) * (e : ℝ))) := by
            rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
            norm_num
      _ ≤ 4610304 * (x ^ ((1486 : ℝ) / 2000) / ((k : ℝ) * (e : ℝ))) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact div_le_div_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)) (by positivity)
  have hTermC : ((2 * (H : ℝ)) / (D₁ : ℝ)) *
      (2 * Y_max + 12 * Real.pi * (((H * (k * e ^ 2) * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ))) *
      (Real.sqrt (P_card : ℝ) *
        Real.sqrt (4 * (4 * (((H * (k * e ^ 2)) * B_cut ^ 2 : ℕ) : ℝ) +
          4 * ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 + 4) * (B_cut : ℝ))) ≤
      3000000000 * x ^ ((1462 : ℝ) / 2000) := by
    have hke2B2 : (((k * e ^ 2) * B_cut ^ 2 : ℕ) : ℝ) ≤ x ^ ((1 : ℝ) / 2) := by
      have h1 : (k : ℝ) * (e : ℝ) * (B_cut : ℝ) ≤ x ^ ((1 : ℝ) / 4) :=
        (le_div_iff₀' (by positivity : (0 : ℝ) < (k : ℝ) * (e : ℝ))).mp hBcut_ub
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      have hx12 : (x ^ ((1 : ℝ) / 4)) ^ 2 = x ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
      rw [hx12] at hsq
      have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hcast : (((k * e ^ 2) * B_cut ^ 2 : ℕ) : ℝ) * (k : ℝ) = ((k : ℝ) * (e : ℝ) * (B_cut : ℝ)) ^ 2 := by
        push_cast; ring
      have hm := mul_le_mul_of_nonneg_left hk1R (Nat.cast_nonneg ((k * e ^ 2) * B_cut ^ 2))
      linarith
    have hHke2B2 : ((H * (k * e ^ 2) * B_cut ^ 2 : ℕ) : ℝ) ≤ x ^ ((1056 : ℝ) / 2000) := by
      have hc : ((H * (k * e ^ 2) * B_cut ^ 2 : ℕ) : ℝ) = (H : ℝ) * (((k * e ^ 2) * B_cut ^ 2 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hc]
      calc (H : ℝ) * (((k * e ^ 2) * B_cut ^ 2 : ℕ) : ℝ)
          ≤ x ^ ((14 : ℝ) / 500) * x ^ ((1 : ℝ) / 2) :=
            mul_le_mul hH_ub hke2B2 (Nat.cast_nonneg _) (by positivity)
        _ = x ^ ((1056 : ℝ) / 2000) := by rw [← Real.rpow_add hx_pos]; norm_num
    have hHD₁ : (2 * (H : ℝ)) / (D₁ : ℝ) ≤ 4 * x ^ (-(932 : ℝ) / 2000) := by
      rw [div_le_iff₀ hD_pos]
      calc 2 * (H : ℝ) ≤ 2 * x ^ ((14 : ℝ) / 500) := by linarith
        _ = (4 * x ^ (-(932 : ℝ) / 2000)) * ((1 / 2 : ℝ) * x ^ ((247 : ℝ) / 500)) := by
            have : x ^ (-(932 : ℝ) / 2000) * x ^ ((247 : ℝ) / 500) = x ^ ((14 : ℝ) / 500) := by
              rw [← Real.rpow_add hx_pos]; norm_num
            linarith
        _ ≤ (4 * x ^ (-(932 : ℝ) / 2000)) * (D₁ : ℝ) :=
            mul_le_mul_of_nonneg_left hD₁_lb (by positivity)
    have hbr1 : 2 * Y_max + 12 * Real.pi * (((H * (k * e ^ 2) * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ)) ≤
        900 * x ^ ((1068 : ℝ) / 2000) := by
      have hpi4 : Real.pi ≤ 4 := le_of_lt Real.pi_lt_four
      have h1 : 2 * Y_max ≤ 18 * x ^ ((1068 : ℝ) / 2000) := by
        have : x ^ ((1 : ℝ) / 2) ≤ x ^ ((1068 : ℝ) / 2000) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        linarith
      have hdiv : ((H * (k * e ^ 2) * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ) ≤
          18 * x ^ ((1068 : ℝ) / 2000) := by
        rw [div_le_iff₀ hD_pos]
        calc ((H * (k * e ^ 2) * B_cut ^ 2 : ℕ) : ℝ) * Y_max
            ≤ x ^ ((1056 : ℝ) / 2000) * (9 * x ^ ((1 : ℝ) / 2)) :=
              mul_le_mul hHke2B2 hYmax_ub hY_nn (by positivity)
          _ = (18 * x ^ ((1068 : ℝ) / 2000)) * ((1 / 2 : ℝ) * x ^ ((247 : ℝ) / 500)) := by
              have : x ^ ((1056 : ℝ) / 2000) * x ^ ((1 : ℝ) / 2) =
                  x ^ ((1068 : ℝ) / 2000) * x ^ ((247 : ℝ) / 500) := by
                rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
              linarith
          _ ≤ (18 * x ^ ((1068 : ℝ) / 2000)) * (D₁ : ℝ) :=
              mul_le_mul_of_nonneg_left hD₁_lb (by positivity)
      have hnn_div : 0 ≤ ((H * (k * e ^ 2) * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ) := by positivity
      have hm : 12 * Real.pi * (((H * (k * e ^ 2) * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ)) ≤
          (12 * 4) * (18 * x ^ ((1068 : ℝ) / 2000)) :=
        mul_le_mul (by linarith) hdiv hnn_div (by norm_num)
      have hpow_nn : 0 ≤ x ^ ((1068 : ℝ) / 2000) := by positivity
      linarith
    have hsqrtP : Real.sqrt (P_card : ℝ) ≤ 200 * x ^ ((503 : ℝ) / 2000) := by
      have hp1 : (P_card : ℝ) ≤ (200 * x ^ ((503 : ℝ) / 2000)) ^ 2 := by
        have hsq : (200 * x ^ ((503 : ℝ) / 2000)) ^ 2 = 40000 * x ^ ((1006 : ℝ) / 2000) := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ ((503 : ℝ) / 2000)) 2, ← Real.rpow_mul hx_pos.le]; norm_num
        rw [hsq]
        have hle : x ^ ((1005 : ℝ) / 2000) ≤ x ^ ((1006 : ℝ) / 2000) :=
          Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
        have hpow_nn : 0 ≤ x ^ ((1006 : ℝ) / 2000) := by positivity
        linarith
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hp1⟩
    have hsqrtLS : Real.sqrt (4 * (4 * (((H * (k * e ^ 2)) * B_cut ^ 2 : ℕ) : ℝ) +
        4 * ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 + 4) * (B_cut : ℝ)) ≤
        25 * x ^ ((778 : ℝ) / 2000) := by
      have hQ2 : ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 ≤ 25 * x ^ ((1056 : ℝ) / 2000) := by
        have hs_le : (Nat.sqrt (2 * D₁) : ℝ) ^ 2 ≤ 2 * (D₁ : ℝ) := by
          have : Nat.sqrt (2 * D₁) ^ 2 ≤ 2 * D₁ := by simpa [sq] using Nat.sqrt_le (2 * D₁)
          exact_mod_cast this
        have h1 : ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 ≤ 16 * (D₁ : ℝ) + 8 := by
          push_cast
          have hsq_nn := sq_nonneg (2 * (Nat.sqrt (2 * D₁) : ℝ) - 2)
          have hstep : (2 * (Nat.sqrt (2 * D₁) : ℝ) + 2) ^ 2 ≤ 8 * (Nat.sqrt (2 * D₁) : ℝ) ^ 2 + 8 := by
            linarith
          linarith
        have h2 : (D₁ : ℝ) ≤ x ^ ((1056 : ℝ) / 2000) :=
          le_trans hD₁_ub (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
        have h3 : (1 : ℝ) ≤ x ^ ((1056 : ℝ) / 2000) := Real.one_le_rpow hx1 (by norm_num)
        linarith
      have hB_le : (B_cut : ℝ) ≤ x ^ ((1 : ℝ) / 4) := by
        have hke1 : (1 : ℝ) ≤ (k : ℝ) * (e : ℝ) := by
          have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have he1R : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
          have hm := mul_le_mul hk1R he1R zero_le_one (by positivity)
          linarith
        exact le_trans hBcut_ub (div_le_self (by positivity) hke1)
      have h1_le : (1 : ℝ) ≤ x ^ ((1056 : ℝ) / 2000) := Real.one_le_rpow hx1 (by norm_num)
      have hinside : 4 * (4 * (((H * (k * e ^ 2)) * B_cut ^ 2 : ℕ) : ℝ) +
          4 * ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 + 4) * (B_cut : ℝ) ≤
          (25 * x ^ ((778 : ℝ) / 2000)) ^ 2 := by
        have hbr : 4 * (4 * (((H * (k * e ^ 2)) * B_cut ^ 2 : ℕ) : ℝ) +
            4 * ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 + 4) ≤ 625 * x ^ ((1056 : ℝ) / 2000) := by
          linarith
        calc 4 * (4 * (((H * (k * e ^ 2)) * B_cut ^ 2 : ℕ) : ℝ) +
                4 * ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 + 4) * (B_cut : ℝ)
            ≤ (625 * x ^ ((1056 : ℝ) / 2000)) * x ^ ((1 : ℝ) / 4) :=
              mul_le_mul hbr hB_le (Nat.cast_nonneg _) (by positivity)
          _ = 625 * (x ^ ((1056 : ℝ) / 2000) * x ^ ((1 : ℝ) / 4)) := by ring
          _ = 625 * x ^ ((1556 : ℝ) / 2000) := by rw [← Real.rpow_add hx_pos]; norm_num
          _ = (25 * x ^ ((778 : ℝ) / 2000)) ^ 2 := by
              rw [mul_pow, ← Real.rpow_natCast (x ^ ((778 : ℝ) / 2000)) 2, ← Real.rpow_mul hx_pos.le]; norm_num
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hinside⟩
    have hmul1 : ((2 * (H : ℝ)) / (D₁ : ℝ)) *
        (2 * Y_max + 12 * Real.pi * (((H * (k * e ^ 2) * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ))) ≤
        (4 * x ^ (-(932 : ℝ) / 2000)) * (900 * x ^ ((1068 : ℝ) / 2000)) :=
      mul_le_mul hHD₁ hbr1 (by positivity) (by positivity)
    have hmul2 : Real.sqrt (P_card : ℝ) *
        Real.sqrt (4 * (4 * (((H * (k * e ^ 2)) * B_cut ^ 2 : ℕ) : ℝ) +
          4 * ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 + 4) * (B_cut : ℝ)) ≤
        (200 * x ^ ((503 : ℝ) / 2000)) * (25 * x ^ ((778 : ℝ) / 2000)) :=
      mul_le_mul hsqrtP hsqrtLS (Real.sqrt_nonneg _) (by positivity)
    calc ((2 * (H : ℝ)) / (D₁ : ℝ)) *
          (2 * Y_max + 12 * Real.pi * (((H * (k * e ^ 2) * B_cut ^ 2 : ℕ) : ℝ) * Y_max / (D₁ : ℝ))) *
          (Real.sqrt (P_card : ℝ) *
            Real.sqrt (4 * (4 * (((H * (k * e ^ 2)) * B_cut ^ 2 : ℕ) : ℝ) +
              4 * ((2 * Nat.sqrt (2 * D₁) + 2 : ℕ) : ℝ) ^ 2 + 4) * (B_cut : ℝ)))
        ≤ ((4 * x ^ (-(932 : ℝ) / 2000)) * (900 * x ^ ((1068 : ℝ) / 2000))) *
          ((200 * x ^ ((503 : ℝ) / 2000)) * (25 * x ^ ((778 : ℝ) / 2000))) :=
          mul_le_mul hmul1 hmul2 (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by positivity)
      _ = 18000000 * (x ^ (-(932 : ℝ) / 2000) * x ^ ((1068 : ℝ) / 2000) *
            x ^ ((503 : ℝ) / 2000) * x ^ ((778 : ℝ) / 2000)) := by ring
      _ = 18000000 * x ^ ((1417 : ℝ) / 2000) := by
          rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
      _ ≤ 3000000000 * x ^ ((1462 : ℝ) / 2000) := by
          have hle : x ^ ((1417 : ℝ) / 2000) ≤ x ^ ((1462 : ℝ) / 2000) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
          have hnn : 0 ≤ x ^ ((1462 : ℝ) / 2000) := by positivity
          linarith
  have hnn1 : 0 ≤ x ^ ((1486 : ℝ) / 2000) / ((k : ℝ) * (e : ℝ)) := by positivity
  have hnn2 : 0 ≤ x ^ ((1462 : ℝ) / 2000) := by positivity
  linarith [hTermA, hTermB, hTermC]

set_option maxHeartbeats 600000 in
/-- Single-`(k, e)` dyadic L1 bound over `S ⊆ Icc (D₁ + 1) (2 * D₁)` (`Squarefree ∧ Odd`)
for `1 ≤ k ≤ ⌊x^(3/500)⌋₊` (`Odd k`), `1 ≤ e ≤ ⌊x^(4/500)⌋₊` (`Odd e`),
`⌊x^(247/500)⌋₊ ≤ D₁`, `D₁ ≤ ⌊x^(251/500)⌋₊`. -/
theorem sum_dyadic_single_ke_le :
    ∃ C_ke : ℝ, 0 < C_ke ∧
      ∀ x : ℝ, Real.exp 2000 ≤ x →
        ∀ (D₁ : ℕ) (S : Finset ℕ),
          ⌊x ^ ((247 : ℝ) / 500)⌋₊ ≤ D₁ →
          D₁ ≤ ⌊x ^ ((251 : ℝ) / 500)⌋₊ →
          (∀ d ∈ S, D₁ < d ∧ d ≤ 2 * D₁ ∧ Squarefree d ∧ Odd d) →
          ∀ (k e : ℕ),
            1 ≤ k → k ≤ ⌊x ^ ((3 : ℝ) / 500)⌋₊ → Odd k →
            1 ≤ e → e ≤ ⌊x ^ ((4 : ℝ) / 500)⌋₊ → Odd e →
            (∑ d ∈ S,
              |∑ b' ∈ Finset.Icc 1 ⌊Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ)⌋₊,
                (rootCongCount (1 - (e * b') % 2) (k * (e * b') ^ 2) d
                    ⌊Real.sqrt (x - ((k * (e * b') : ℕ) : ℝ) ^ 4) / (k : ℝ)⌋₊ -
                  ((rho d : ℝ) / (2 * (d : ℝ))) *
                    (Real.sqrt (x - ((k * (e * b') : ℕ) : ℝ) ^ 4) / (k : ℝ)))|) ≤
            C_ke * (x ^ ((1486 : ℝ) / 2000) / ((k : ℝ) * (e : ℝ)) + x ^ ((1462 : ℝ) / 2000)) := by
  refine ⟨10000000000, by norm_num, fun x hx D₁ S hD₁_lo hD₁_hi hS k e hk1 hk_ub hk_odd he1 he_ub he_odd => ?_⟩
  have hexp2000 : (2000 : ℝ) < Real.exp 2000 := by
    have := Real.add_one_le_exp (2000 : ℝ); linarith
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
  -- Basic lower bounds on powers of x from log x ≥ 2000 (e.g. x^(1/500) ≥ exp 4 > 54, x^(1/250) ≥ exp 8 > 2900!)
  have hx_pow_ge : ∀ α : ℝ, 0 < α → Real.exp (2000 * α) ≤ x ^ α := by
    intro α hα
    rw [Real.rpow_def_of_pos hx_pos]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hexp1_gt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hexp4_ge : (50 : ℝ) ≤ Real.exp 4 := by
    have he2 : (7.29 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
    have h4 : Real.exp 4 = (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) := by
      rw [← Real.exp_add, ← Real.exp_add]; norm_num
    rw [h4]; nlinarith
  have hexp8_ge : (2500 : ℝ) ≤ Real.exp 8 := by
    have h8 : Real.exp 8 = Real.exp 4 * Real.exp 4 := by rw [← Real.exp_add]; norm_num
    nlinarith
  -- Parameters L = ⌊x^(243/500)⌋₊, H = ⌊x^(14/500)⌋₊
  set L : ℕ := ⌊x ^ ((243 : ℝ) / 500)⌋₊
  set H : ℕ := ⌊x ^ ((14 : ℝ) / 500)⌋₊
  have hL_ub : (L : ℝ) ≤ x ^ ((243 : ℝ) / 500) := Nat.floor_le (by positivity)
  have hH_ub : (H : ℝ) ≤ x ^ ((14 : ℝ) / 500) := Nat.floor_le (by positivity)
  have hL_ge50 : (50 : ℝ) ≤ x ^ ((243 : ℝ) / 500) := by
    have h1 := hx_pow_ge ((243 : ℝ) / 500) (by norm_num)
    have h2 : Real.exp 4 ≤ Real.exp (2000 * ((243 : ℝ) / 500)) := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hL1 : 1 ≤ L := Nat.le_floor (by linarith)
  have hL_lb : (1 / 2 : ℝ) * x ^ ((243 : ℝ) / 500) ≤ (L : ℝ) := by
    have hlt : x ^ ((243 : ℝ) / 500) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hH_ge50 : (50 : ℝ) ≤ x ^ ((14 : ℝ) / 500) := by
    have h1 := hx_pow_ge ((14 : ℝ) / 500) (by norm_num)
    have h2 : Real.exp 4 ≤ Real.exp (2000 * ((14 : ℝ) / 500)) := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hH1 : 1 ≤ H := Nat.le_floor (by linarith)
  have hH_lb : (1 / 2 : ℝ) * x ^ ((14 : ℝ) / 500) ≤ (H : ℝ) := by
    have hlt : x ^ ((14 : ℝ) / 500) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hD₁_ge50 : (50 : ℝ) ≤ x ^ ((247 : ℝ) / 500) := by
    have h1 := hx_pow_ge ((247 : ℝ) / 500) (by norm_num)
    have h2 : Real.exp 4 ≤ Real.exp (2000 * ((247 : ℝ) / 500)) := Real.exp_le_exp.mpr (by norm_num)
    linarith
  have hD₁_4 : 4 ≤ D₁ := le_trans (Nat.le_floor (by linarith : (4 : ℝ) ≤ x ^ ((247 : ℝ) / 500))) hD₁_lo
  have hD₁_lb : (1 / 2 : ℝ) * x ^ ((247 : ℝ) / 500) ≤ (D₁ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (x ^ ((247 : ℝ) / 500))
    have hle : (⌊x ^ ((247 : ℝ) / 500)⌋₊ : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hD₁_lo
    linarith
  have hD₁_ub : (D₁ : ℝ) ≤ x ^ ((251 : ℝ) / 500) :=
    le_trans (by exact_mod_cast hD₁_hi) (Nat.floor_le (by positivity))
  have hH_le_D₁ : H ≤ D₁ := by
    have : H ≤ ⌊x ^ ((247 : ℝ) / 500)⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
    exact le_trans this hD₁_lo
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have he_rpos : (0 : ℝ) < (e : ℝ) := by exact_mod_cast (by omega : 0 < e)
  have hk_rub : (k : ℝ) ≤ x ^ ((3 : ℝ) / 500) :=
    le_trans (by exact_mod_cast hk_ub) (Nat.floor_le (by positivity))
  have he_rub : (e : ℝ) ≤ x ^ ((4 : ℝ) / 500) :=
    le_trans (by exact_mod_cast he_ub) (Nat.floor_le (by positivity))
  -- Root count bound: P.card = ∑_{d ∈ S} rho d ≤ 4 * D₁ * (log x + 2) ≤ 16008 * x^(1005/2000)
  set P := S.sigma (fun d => roots d)
  have hP_card_eq : (P.card : ℝ) = ∑ d ∈ S, (rho d : ℝ) := by
    dsimp only [P]; rw [Finset.card_sigma, Nat.cast_sum]
    apply Finset.sum_congr rfl; intro d _; rfl
  have hP_le_D₁ : (P.card : ℝ) ≤ 2 * (D₁ : ℝ) * (Real.log x + 2) := by
    rw [hP_card_eq]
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
        have : (2 : ℝ) ≤ Real.exp 1 := by linarith
        have h := Real.log_le_log (by norm_num) this
        rwa [Real.log_exp] at h
      have hl := Real.log_le_log (by positivity) h2D_le
      rw [Real.log_mul (by norm_num) hx_pos.ne'] at hl
      linarith
    push_cast at h1 hlog2D
    exact le_trans h1 (mul_le_mul_of_nonneg_left hlog2D (by positivity))
  have hP_le_rpow : (P.card : ℝ) ≤ 32016 * x ^ ((1005 : ℝ) / 2000) := by
    calc (P.card : ℝ) ≤ 2 * (D₁ : ℝ) * (Real.log x + 2) := hP_le_D₁
      _ ≤ 2 * x ^ ((251 : ℝ) / 500) * (4002 * x ^ ((1 : ℝ) / 2000)) := by
            have hnn : 0 ≤ Real.log x + 2 := by linarith
            gcongr
      _ = 8004 * (x ^ ((251 : ℝ) / 500) * x ^ ((1 : ℝ) / 2000)) := by ring
      _ = 8004 * x ^ ((1005 : ℝ) / 2000) := by rw [← Real.rpow_add hx_pos]; norm_num
      _ ≤ 32016 * x ^ ((1005 : ℝ) / 2000) := by
            have : 0 ≤ x ^ ((1005 : ℝ) / 2000) := by positivity
            linarith
  -- Cutoff δ = 49 * k^2 * L^2 / x ≤ 49 * x^(-8/500) ≤ 49 / 2500 < 1/4!
  set δ : ℝ := 49 * (k : ℝ) ^ 2 * (L : ℝ) ^ 2 / x
  have hδ_nn : 0 ≤ δ := by positivity
  have hkL_sq : (k : ℝ) ^ 2 * (L : ℝ) ^ 2 ≤ x ^ ((492 : ℝ) / 500) := by
    have hkL : (k : ℝ) * (L : ℝ) ≤ x ^ ((246 : ℝ) / 500) := by
      calc (k : ℝ) * (L : ℝ) ≤ x ^ ((3 : ℝ) / 500) * x ^ ((243 : ℝ) / 500) :=
            mul_le_mul hk_rub hL_ub (Nat.cast_nonneg _) (by positivity)
        _ = x ^ ((246 : ℝ) / 500) := by rw [← Real.rpow_add hx_pos]; norm_num
    calc (k : ℝ) ^ 2 * (L : ℝ) ^ 2 = ((k : ℝ) * (L : ℝ)) ^ 2 := by ring
      _ ≤ (x ^ ((246 : ℝ) / 500)) ^ 2 := pow_le_pow_left₀ (by positivity) hkL 2
      _ = x ^ ((492 : ℝ) / 500) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; norm_num
  have hδ_ub : δ ≤ 49 * x ^ (-(8 : ℝ) / 500) := by
    dsimp only [δ]
    calc 49 * (k : ℝ) ^ 2 * (L : ℝ) ^ 2 / x
        ≤ 49 * x ^ ((492 : ℝ) / 500) / x := by
          have : 49 * (k : ℝ) ^ 2 * (L : ℝ) ^ 2 ≤ 49 * x ^ ((492 : ℝ) / 500) := by linarith
          exact div_le_div_of_nonneg_right this hx_pos.le
      _ = 49 * (x ^ ((492 : ℝ) / 500) * x ^ (-(1 : ℝ))) := by
          rw [Real.rpow_neg_one]; ring
      _ = 49 * x ^ (-(8 : ℝ) / 500) := by rw [← Real.rpow_add hx_pos]; norm_num
  have hδ_lt_half : δ ≤ 1 / 2 := by
    have hexp_le : Real.exp 8 ≤ Real.exp (2000 * ((8 : ℝ) / 500)) :=
      Real.exp_le_exp.mpr (by norm_num)
    have h1 : (2500 : ℝ) ≤ x ^ ((8 : ℝ) / 500) :=
      le_trans hexp8_ge (le_trans hexp_le (hx_pow_ge ((8 : ℝ) / 500) (by norm_num)))
    have h2 : x ^ (-(8 : ℝ) / 500) ≤ 1 / 2500 := by
      rw [show -(8 : ℝ) / 500 = -((8 : ℝ) / 500) by ring, Real.rpow_neg hx_pos.le, ← one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) h1
    linarith
  set B_max : ℕ := ⌊Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ)⌋₊
  set B_cut : ℕ := ⌊(1 - δ) * Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ)⌋₊
  have hBcut_le : B_cut ≤ B_max := by
    apply Nat.floor_mono
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    nlinarith [Real.sqrt_nonneg (Real.sqrt x)]
  let y (b' : ℕ) : ℝ := Real.sqrt (x - ((k * (e * b') : ℕ) : ℝ) ^ 4) / (k : ℝ)
  set Y₀ : ℝ := Real.sqrt x / (k : ℝ)
  -- Split Icc 1 B_max into Icc 1 B_cut and Icc (B_cut + 1) B_max
  have hsplit_b : ∀ d ∈ S,
      |∑ b' ∈ Finset.Icc 1 B_max,
          (rootCongCount (1 - (e * b') % 2) (k * (e * b') ^ 2) d ⌊y b'⌋₊ -
            ((rho d : ℝ) / (2 * (d : ℝ))) * y b')| ≤
        |∑ b' ∈ (Finset.Icc 1 B_cut).filter (fun b' => b' % 2 = 0 % 2),
            (rootCongCount (1 - (e * 0) % 2) (k * (e * b') ^ 2) d ⌊y b'⌋₊ -
              ((rho d : ℝ) / (2 * (d : ℝ))) * y b')| +
        |∑ b' ∈ (Finset.Icc 1 B_cut).filter (fun b' => b' % 2 = 1 % 2),
            (rootCongCount (1 - (e * 1) % 2) (k * (e * b') ^ 2) d ⌊y b'⌋₊ -
              ((rho d : ℝ) / (2 * (d : ℝ))) * y b')| +
        ((B_max - B_cut : ℕ) : ℝ) * (2 * (rho d : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := by have := (hS d hd).1; omega
    have hdisj : Disjoint (Finset.Icc 1 B_cut) (Finset.Icc (B_cut + 1) B_max) := by
      rw [Finset.disjoint_left]; intro b' h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    have hunion : Finset.Icc 1 B_max = Finset.Icc 1 B_cut ∪ Finset.Icc (B_cut + 1) B_max := by
      ext b'; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    rw [hunion, Finset.sum_union hdisj]
    refine le_trans (abs_add_le _ _) ?_
    apply add_le_add
    · -- Split Icc 1 B_cut into even and odd b'
      have hp_split := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 B_cut)
        (fun b' => b' % 2 = 0)
        (fun b' => rootCongCount (1 - (e * b') % 2) (k * (e * b') ^ 2) d ⌊y b'⌋₊ -
          ((rho d : ℝ) / (2 * (d : ℝ))) * y b')).symm
      rw [hp_split]
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · apply le_of_eq; congr 1
        refine Finset.sum_congr rfl (fun b' hb' => ?_)
        have hb0 : b' % 2 = 0 := (Finset.mem_filter.mp hb').2
        have heb0 : (e * b') % 2 = (e * 0) % 2 := by rw [Nat.mul_mod, hb0, mul_zero]; rfl
        rw [heb0]
      · apply le_of_eq; congr 1
        have hset1 : (Finset.Icc 1 B_cut).filter (fun b' => ¬ b' % 2 = 0) =
            (Finset.Icc 1 B_cut).filter (fun b' => b' % 2 = 1 % 2) := by
          apply Finset.filter_congr; intro b' _; omega
        refine Finset.sum_congr hset1 (fun b' hb' => ?_)
        have hb1 : b' % 2 = 1 := by have := (Finset.mem_filter.mp hb').2; omega
        have heb1 : (e * b') % 2 = (e * 1) % 2 := by rw [Nat.mul_mod, hb1]; omega
        rw [heb1]
    · -- Cap B_cut + 1 ≤ b' ≤ B_max: each term ≤ 2 * rho d via abs_rootCongCount_sub_main_le!
      calc |∑ b' ∈ Finset.Icc (B_cut + 1) B_max, _|
          ≤ ∑ b' ∈ Finset.Icc (B_cut + 1) B_max,
              |rootCongCount (1 - (e * b') % 2) (k * (e * b') ^ 2) d ⌊y b'⌋₊ -
                ((rho d : ℝ) / (2 * (d : ℝ))) * y b'| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _b' ∈ Finset.Icc (B_cut + 1) B_max, (2 * (rho d : ℝ)) := by
              apply Finset.sum_le_sum; intro b' _
              exact abs_rootCongCount_sub_main_le hd1 _ _ (by dsimp only [y]; positivity)
        _ = ((Finset.Icc (B_cut + 1) B_max).card : ℝ) * (2 * (rho d : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((B_max - B_cut : ℕ) : ℝ) * (2 * (rho d : ℝ)) := by
              congr 1; rw [Nat.card_Icc]
              exact_mod_cast (show B_max + 1 - (B_cut + 1) = B_max - B_cut by omega)
  -- Bound the cap length (B_max - B_cut : ℝ) ≤ 49 * x^(456/2000) + 2 ≤ 51 * x^(456/2000)
  have hcap_len : ((B_max - B_cut : ℕ) : ℝ) ≤ 51 * x ^ ((456 : ℝ) / 2000) := by
    have hke_pos : (0 : ℝ) < ((k * e : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk1 he1
    have hBmax_ub : (B_max : ℝ) ≤ Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ) :=
      Nat.floor_le (by positivity)
    have hBcut_lb : (1 - δ) * Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ) - 1 ≤ (B_cut : ℝ) := by
      have := Nat.lt_floor_add_one ((1 - δ) * Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ))
      linarith
    have hdiff1 : ((B_max - B_cut : ℕ) : ℝ) ≤
        δ * Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hBcut_le]
      have : Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ) -
          ((1 - δ) * Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ) - 1) =
          δ * Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ) + 1 := by ring
      linarith
    have hsqrt4_x : Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; norm_num
    have hmain_cap : δ * Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ) ≤ 49 * x ^ ((456 : ℝ) / 2000) := by
      rw [hsqrt4_x]
      dsimp only [δ]
      push_cast
      have he_ge1 : (1 : ℝ) ≤ (e : ℝ) := by exact_mod_cast he1
      have h1 : (49 * (k : ℝ) ^ 2 * (L : ℝ) ^ 2 / x) * x ^ ((1 : ℝ) / 4) / ((k : ℝ) * (e : ℝ)) =
          (49 * (k : ℝ) * (L : ℝ) ^ 2 * x ^ ((1 : ℝ) / 4) / x) / (e : ℝ) := by
        field_simp [hk_rpos.ne', he_rpos.ne', hx_pos.ne']
      rw [h1]
      calc (49 * (k : ℝ) * (L : ℝ) ^ 2 * x ^ ((1 : ℝ) / 4) / x) / (e : ℝ)
          ≤ 49 * (k : ℝ) * (L : ℝ) ^ 2 * x ^ ((1 : ℝ) / 4) / x :=
            div_le_self (by positivity) he_ge1
        _ ≤ 49 * x ^ ((3 : ℝ) / 500) * (x ^ ((243 : ℝ) / 500)) ^ 2 * x ^ ((1 : ℝ) / 4) / x := by
            gcongr
        _ = 49 * (x ^ ((3 : ℝ) / 500) * (x ^ ((243 : ℝ) / 500)) ^ 2 * x ^ ((1 : ℝ) / 4) * x ^ (-(1 : ℝ))) := by
            rw [Real.rpow_neg_one]; ring
        _ = 49 * x ^ ((456 : ℝ) / 2000) := by
            rw [← Real.rpow_natCast (x ^ ((243 : ℝ) / 500)) 2, ← Real.rpow_mul hx_pos.le,
              ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
            norm_num
    have h1_le : (1 : ℝ) ≤ 2 * x ^ ((456 : ℝ) / 2000) := by
      have : (1 : ℝ) ≤ x ^ ((456 : ℝ) / 2000) := Real.one_le_rpow hx1 (by norm_num)
      linarith
    linarith
  -- Now bound the two parity sums on Icc 1 B_cut: if B_cut = 0 they are 0; if 1 ≤ B_cut apply sum_dyadic_smoothed_rootCong_le!
  have hparity_bound : ∀ p_b : ℕ,
      (∑ d ∈ S,
        |∑ b' ∈ (Finset.Icc 1 B_cut).filter (fun b' => b' % 2 = p_b % 2),
          (rootCongCount (1 - (e * p_b) % 2) (k * (e * b') ^ 2) d ⌊y b'⌋₊ -
            ((rho d : ℝ) / (2 * (d : ℝ))) * y b')|) ≤
      4000000000 * (x ^ ((1486 : ℝ) / 2000) / ((k : ℝ) * (e : ℝ)) + x ^ ((1462 : ℝ) / 2000)) := by
    intro p_b
    by_cases hB0 : B_cut = 0
    · rw [hB0]
      have hemp : (Finset.Icc 1 0).filter (fun b' => b' % 2 = p_b % 2) = ∅ :=
        Finset.filter_eq_empty_iff.mpr (fun b' hb' => by simp only [Finset.mem_Icc] at hb'; omega)
      rw [hemp]; simp only [Finset.sum_empty, abs_zero, Finset.sum_const_zero]
      positivity
    · have hB1 : 1 ≤ B_cut := Nat.one_le_iff_ne_zero.mpr hB0
      -- Check hypotheses of sum_dyadic_smoothed_rootCong_le: hy_mono and hy_range!
      have hy_mono : ∀ b' ∈ Finset.Icc 1 (B_cut - 1), y (b' + 1) ≤ y b' := by
        intro b' _
        dsimp only [y]
        apply div_le_div_of_nonneg_right _ hk_rpos.le
        apply Real.sqrt_le_sqrt
        have hle_nat : k * (e * b') ≤ k * (e * (b' + 1)) :=
          Nat.mul_le_mul_left k (Nat.mul_le_mul_left e (Nat.le_succ b'))
        have hpow : ((k * (e * b') : ℕ) : ℝ) ^ 4 ≤ ((k * (e * (b' + 1)) : ℕ) : ℝ) ^ 4 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hle_nat) 4
        linarith
      have hy_range : ∀ b' ∈ Finset.Icc 1 B_cut, 6 * L + 1 ≤ ⌊y b'⌋₊ ∧ y b' ≤ Y₀ := by
        intro b' hb'
        rcases Finset.mem_Icc.mp hb' with ⟨_, hb'_ub⟩
        constructor
        · refine Nat.le_floor ?_
          -- Need (6 * L + 1 : ℝ) ≤ y b', which follows from 7 * (L : ℝ) ≤ y b' since L ≥ 1!
          have h7L : ((6 * L + 1 : ℕ) : ℝ) ≤ 7 * (L : ℝ) := by
            have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
            push_cast; linarith
          refine le_trans h7L ?_
          dsimp only [y]
          rw [le_div_iff₀ hk_rpos]
          -- Need 7 * L * k ≤ √(x - (k * e * b')^4), i.e. (7 * L * k)^2 ≤ x - (k * e * b')^4
          have hkeb : ((k * (e * b') : ℕ) : ℝ) ≤ (1 - δ) * Real.sqrt (Real.sqrt x) := by
            have hke_pos : (0 : ℝ) < ((k * e : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hk1 he1
            have h1m_nn : 0 ≤ 1 - δ := by linarith
            have h1 : (b' : ℝ) ≤ (1 - δ) * Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ) :=
              le_trans (by exact_mod_cast hb'_ub) (Nat.floor_le (by positivity))
            have h2 := (le_div_iff₀' hke_pos).mp h1
            push_cast at h2 ⊢
            have heq : (k : ℝ) * ((e : ℝ) * (b' : ℝ)) = (b' : ℝ) * ((k : ℝ) * (e : ℝ)) := by ring
            linarith
          have h1mδ_pow : (1 - δ) ^ 4 ≤ 1 - δ := by
            have hu : 0 ≤ 1 - δ := by linarith
            have hv : 1 - δ ≤ 1 := by linarith
            have h2 : (1 - δ) * (1 - δ) ≤ 1 - δ := mul_le_of_le_one_left hu hv
            have h3 : (1 - δ) * ((1 - δ) * (1 - δ)) ≤ 1 - δ :=
              le_trans (mul_le_of_le_one_left (mul_nonneg hu hu) hv) h2
            calc (1 - δ) ^ 4 = (1 - δ) * ((1 - δ) * ((1 - δ) * (1 - δ))) := by ring
              _ ≤ 1 - δ := le_trans (mul_le_of_le_one_left (mul_nonneg hu (mul_nonneg hu hu)) hv) h3
          have hkeb4 : ((k * (e * b') : ℕ) : ℝ) ^ 4 ≤ (1 - δ) * x := by
            have h1 := pow_le_pow_left₀ (Nat.cast_nonneg _) hkeb 4
            have hrx4 : (Real.sqrt (Real.sqrt x)) ^ 4 = x := by
              have hs2 : (Real.sqrt (Real.sqrt x)) ^ 2 = Real.sqrt x := Real.sq_sqrt (Real.sqrt_nonneg x)
              calc (Real.sqrt (Real.sqrt x)) ^ 4 = ((Real.sqrt (Real.sqrt x)) ^ 2) ^ 2 := by ring
                _ = (Real.sqrt x) ^ 2 := by rw [hs2]
                _ = x := Real.sq_sqrt hx_pos.le
            rw [mul_pow, hrx4] at h1
            exact le_trans h1 (mul_le_mul_of_nonneg_right h1mδ_pow hx_pos.le)
          have hrem_ge : (7 * (L : ℝ) * (k : ℝ)) ^ 2 ≤ x - ((k * (e * b') : ℕ) : ℝ) ^ 4 := by
            have hdel : δ * x = (7 * (L : ℝ) * (k : ℝ)) ^ 2 := by
              dsimp only [δ]; field_simp [hx_pos.ne']; ring
            linarith
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 7 * (L : ℝ) * (k : ℝ))]
          exact Real.sqrt_le_sqrt hrem_ge
        · dsimp only [y, Y₀]
          apply div_le_div_of_nonneg_right _ hk_rpos.le
          apply Real.sqrt_le_sqrt
          linarith [pow_nonneg (Nat.cast_nonneg (k * (e * b')) : (0 : ℝ) ≤ ((k * (e * b') : ℕ) : ℝ)) 4]
      have hS_weak : ∀ d ∈ S, D₁ < d ∧ d ≤ 2 * D₁ ∧ Odd d := fun d hd =>
        ⟨(hS d hd).1, (hS d hd).2.1, (hS d hd).2.2.2⟩
      have hsm := sum_dyadic_smoothed_rootCong_le hD₁_4 hS_weak hk1 hk_odd he1 he_odd
        hL1 hH1 hH_le_D₁ hB1 p_b y Y₀ (by dsimp only [Y₀]; positivity) hy_mono hy_range
      dsimp only at hsm
      refine le_trans hsm ?_
      have hsqrt_x : Real.sqrt x = x ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow x
      have hsqrt4_x : Real.sqrt (Real.sqrt x) = x ^ ((1 : ℝ) / 4) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx_pos.le]; norm_num
      have hYmax_ub : Y₀ + 6 * (L : ℝ) + 2 ≤ 9 * x ^ ((1 : ℝ) / 2) := by
        dsimp only [Y₀]
        rw [hsqrt_x]
        have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        have h1 : x ^ ((1 : ℝ) / 2) / (k : ℝ) ≤ x ^ ((1 : ℝ) / 2) := div_le_self (by positivity) hk1R
        have h2 : (L : ℝ) ≤ x ^ ((1 : ℝ) / 2) :=
          le_trans hL_ub (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num))
        have h3 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 2) := Real.one_le_rpow hx1 (by norm_num)
        linarith
      have hBcut_ub : (B_cut : ℝ) ≤ x ^ ((1 : ℝ) / 4) / ((k : ℝ) * (e : ℝ)) := by
        have h1 : (B_cut : ℝ) ≤ (B_max : ℝ) := by exact_mod_cast hBcut_le
        have h2 : (B_max : ℝ) ≤ Real.sqrt (Real.sqrt x) / ((k * e : ℕ) : ℝ) := Nat.floor_le (by positivity)
        rw [hsqrt4_x] at h2; push_cast at h2; linarith
      have hP_over_D₁ : (P.card : ℝ) / (D₁ : ℝ) ≤ 8004 * x ^ ((1 : ℝ) / 2000) := by
        have hD_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast (by omega : 0 < D₁)
        rw [div_le_iff₀ hD_pos]
        calc (P.card : ℝ) ≤ 2 * (D₁ : ℝ) * (Real.log x + 2) := hP_le_D₁
          _ ≤ 2 * (D₁ : ℝ) * (4002 * x ^ ((1 : ℝ) / 2000)) :=
              mul_le_mul_of_nonneg_left hlogx_le (by positivity)
          _ = 8004 * x ^ ((1 : ℝ) / 2000) * (D₁ : ℝ) := by ring
      exact dyadic_smoothed_three_terms_le hx1 hx_pos (by omega : 1 ≤ D₁) hk1 he1 hL1 hH1
        hL_lb hH_ub hH_lb hD₁_ub hD₁_lb (by dsimp only [Y₀]; positivity) hYmax_ub hL_ub hBcut_ub
        hP_over_D₁ hP_le_rpow
  -- Combine even parity (p_b = 0), odd parity (p_b = 1), and cap!
  have hcap_sum : ∑ d ∈ S, ((B_max - B_cut : ℕ) : ℝ) * (2 * (rho d : ℝ)) ≤
      4000000 * x ^ ((1462 : ℝ) / 2000) := by
    rw [← Finset.mul_sum]
    have hsum_rho : ∑ d ∈ S, (2 * (rho d : ℝ)) = 2 * (P.card : ℝ) := by
      rw [← Finset.mul_sum, hP_card_eq]
    rw [hsum_rho]
    calc ((B_max - B_cut : ℕ) : ℝ) * (2 * (P.card : ℝ))
        ≤ (51 * x ^ ((456 : ℝ) / 2000)) * (2 * (32016 * x ^ ((1005 : ℝ) / 2000))) :=
          mul_le_mul hcap_len (by linarith) (by positivity) (by positivity)
      _ = 3265632 * (x ^ ((456 : ℝ) / 2000) * x ^ ((1005 : ℝ) / 2000)) := by ring
      _ = 3265632 * x ^ ((1461 : ℝ) / 2000) := by rw [← Real.rpow_add hx_pos]; norm_num
      _ ≤ 4000000 * x ^ ((1462 : ℝ) / 2000) := by
          have hle : x ^ ((1461 : ℝ) / 2000) ≤ x ^ ((1462 : ℝ) / 2000) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
          have hnn : 0 ≤ x ^ ((1462 : ℝ) / 2000) := by positivity
          linarith
  calc (∑ d ∈ S, _)
      ≤ ∑ d ∈ S,
          (|∑ b' ∈ (Finset.Icc 1 B_cut).filter (fun b' => b' % 2 = 0 % 2),
              (rootCongCount (1 - (e * 0) % 2) (k * (e * b') ^ 2) d ⌊y b'⌋₊ -
                ((rho d : ℝ) / (2 * (d : ℝ))) * y b')| +
           |∑ b' ∈ (Finset.Icc 1 B_cut).filter (fun b' => b' % 2 = 1 % 2),
              (rootCongCount (1 - (e * 1) % 2) (k * (e * b') ^ 2) d ⌊y b'⌋₊ -
                ((rho d : ℝ) / (2 * (d : ℝ))) * y b')| +
           ((B_max - B_cut : ℕ) : ℝ) * (2 * (rho d : ℝ))) := Finset.sum_le_sum hsplit_b
    _ = (∑ d ∈ S, |∑ b' ∈ (Finset.Icc 1 B_cut).filter (fun b' => b' % 2 = 0 % 2), _|) +
        (∑ d ∈ S, |∑ b' ∈ (Finset.Icc 1 B_cut).filter (fun b' => b' % 2 = 1 % 2), _|) +
        (∑ d ∈ S, ((B_max - B_cut : ℕ) : ℝ) * (2 * (rho d : ℝ))) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    _ ≤ 10000000000 * (x ^ ((1486 : ℝ) / 2000) / ((k : ℝ) * (e : ℝ)) + x ^ ((1462 : ℝ) / 2000)) := by
          have hp0 := hparity_bound 0
          have hp1 := hparity_bound 1
          have hnn1 : 0 ≤ x ^ ((1486 : ℝ) / 2000) / ((k : ℝ) * (e : ℝ)) := by positivity
          have hnn2 : 0 ≤ x ^ ((1462 : ℝ) / 2000) := by positivity
          have hsum123 := add_le_add (add_le_add hp0 hp1) hcap_sum
          linarith only [hsum123, hnn1, hnn2]


end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
