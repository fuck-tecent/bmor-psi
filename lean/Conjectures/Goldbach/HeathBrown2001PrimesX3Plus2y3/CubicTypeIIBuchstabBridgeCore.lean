import Mathlib
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIIDyadicInterface
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicHarmanBuchstabTree
import Conjectures.Goldbach.HeathBrown2001PrimesX3Plus2y3.CubicTypeIILift

/-!
# Core Helpers for the Buchstab-to-Dyadic Type II Bridge

Provides reusable analytic, combinatorial, and sieve-excision building blocks for
`CubicTypeIIBuchstabBridge.typeII_topSlice_of_dyadic`:
1. Asymptotic threshold helpers (`o(N^2 / log N)` decay, `zStar D < z₀`, `(log X)^4 ≤ X^c`).
2. Divisor multiplicity, low-slice (`n ≤ V_lo`) excision, and non-squarefree (`q^2 ∣ n`, `q > L`)
   excision on both `a`-side and `b`-side.
3. Uniform `S_A0` harmonic bound (`≤ 3^s * exp 48 * (2 / α)^48`), dyadic slice partition,
   power-interval prime harmonic & pair-collision `buchstabW6` bounds, `MultiBrun` strip wrapper,
   and exact `primeProdSet 2` inclusion-exclusion for Band B2.
-/

namespace HeathBrown2001

open Filter Topology Complex BigOperators Finset
open scoped Classical

noncomputable section

/-! ## Section 1: Asymptotic Threshold Helpers -/

lemma bridge_eventually_rpow_le_div_log (C : ℝ) {η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      C * (N : ℝ) ^ (2 - η) ≤ ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
  set M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hlim := tendsto_log_add_one_pow_div_rpow_zero hη 1
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hlim) (ε / M) (div_pos hε hM_pos)
  refine ⟨max N₁ 16, le_max_right _ _, fun N hN => ?_⟩
  have hN_ge1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlt := hN₁ N hN_ge1
  rw [Real.dist_eq, sub_zero, pow_one, abs_of_nonneg (by positivity)] at hlt
  have h1 : Real.log (N : ℝ) / (N : ℝ) ^ η ≤ ε / M :=
    le_trans (div_le_div_of_nonneg_right (by linarith) (Real.rpow_nonneg hNpos.le η)) hlt.le
  have h2 : M * (Real.log (N : ℝ) / (N : ℝ) ^ η) ≤ ε := by
    have hmul := mul_le_mul_of_nonneg_left h1 hM_pos.le
    rwa [mul_div_cancel₀ _ hM_pos.ne'] at hmul
  have hpow : (N : ℝ) ^ (2 - η) = (N : ℝ) ^ (2 : ℕ) / (N : ℝ) ^ η := by
    rw [Real.rpow_sub hNpos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc C * (N : ℝ) ^ (2 - η)
      ≤ M * (N : ℝ) ^ (2 - η) := mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
    _ = (M * (Real.log (N : ℝ) / (N : ℝ) ^ η)) * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) := by
        rw [hpow]; field_simp [hNpos.ne', hlog_pos.ne']
    _ ≤ ε * (((N : ℝ) ^ 2) / Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by ring

lemma bridge_eventually_log_add_one_sq_div_log_sq_le (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let L : ℝ := Real.log (N : ℝ)
      C * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 2) ≤ ε * ((N : ℝ) ^ 2) / L := by
  set M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hlim : Tendsto (fun u : ℝ => (Real.log u + 1) ^ 2 / u) atTop (nhds 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have h2 : Tendsto (fun u : ℝ => Real.log u / u) atTop (nhds 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hsum : Tendsto (fun u : ℝ => (Real.log u) ^ 2 / (1 * u + 0) + 2 * (Real.log u / u) + 1 / u)
        atTop (nhds (0 + 2 * 0 + 0)) := (h1.add (h2.const_mul 2)).add (tendsto_const_nhds.div_atTop tendsto_id)
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
    have hupos : 0 < u := by linarith
    field_simp [hupos.ne']; ring
  obtain ⟨u₀, hu₀⟩ := (Metric.tendsto_atTop.mp hlim) (ε / M) (div_pos hε hM_pos)
  refine ⟨max (⌈Real.exp (max u₀ 4)⌉₊ + 1) 16, le_max_right _ _, fun N hN => ?_⟩
  intro L
  have hL_ge : max u₀ 4 ≤ L := by
    have h1 : Real.exp (max u₀ 4) ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) hN))
    have h := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h
  have hL4 : 4 ≤ L := le_trans (le_max_right _ _) hL_ge
  have hLpos : 0 < L := by linarith
  have hlt := hu₀ L (le_trans (le_max_left _ _) hL_ge)
  have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  have hMmul : M * ((Real.log L + 1) ^ 2 / L) ≤ ε := by
    have h := mul_le_mul_of_nonneg_left hlt.le hM_pos.le; rwa [mul_div_cancel₀ _ hM_pos.ne'] at h
  calc C * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 2)
      ≤ M * ((N : ℝ) ^ 2 * (Real.log L + 1) ^ 2 / L ^ 2) := mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
    _ = (M * ((Real.log L + 1) ^ 2 / L)) * (((N : ℝ) ^ 2) / L) := by field_simp [hLpos.ne']
    _ ≤ ε * (((N : ℝ) ^ 2) / L) := mul_le_mul_of_nonneg_right hMmul (by positivity)
    _ = ε * ((N : ℝ) ^ 2) / L := by ring

lemma bridge_eventually_div_log_rpow_le (C : ℝ) {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      C * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ p) ≤ ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by
  set M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hη : 0 < p - 1 := by linarith
  set u₀ : ℝ := max ((M / ε) ^ (1 / (p - 1))) 2
  refine ⟨max (⌈Real.exp u₀⌉₊ + 1) 16, le_max_right _ _, fun N hN => ?_⟩
  have hL_ge : u₀ ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp u₀ ≤ (N : ℝ) :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) hN))
    have h := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h
  have hLpos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le (by positivity) (le_trans (le_max_right _ _) hL_ge)
  have hpow_ge : M / ε ≤ (Real.log (N : ℝ)) ^ (p - 1) := by
    calc M / ε = ((M / ε) ^ (1 / (p - 1))) ^ (p - 1) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hη.ne', Real.rpow_one]
      _ ≤ (Real.log (N : ℝ)) ^ (p - 1) := Real.rpow_le_rpow (by positivity) (le_trans (le_max_left _ _) hL_ge) hη.le
  have hLsplit : (Real.log (N : ℝ)) ^ p = (Real.log (N : ℝ)) ^ (p - 1) * Real.log (N : ℝ) := by
    conv_lhs => rw [show p = (p - 1) + 1 by ring]
    rw [Real.rpow_add hLpos, Real.rpow_one]
  have hM_le : M ≤ ε * (Real.log (N : ℝ)) ^ (p - 1) := by
    have h := mul_le_mul_of_nonneg_left hpow_ge hε.le; rwa [mul_div_cancel₀ _ hε.ne'] at h
  calc C * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ p)
      ≤ M * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ p) := mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)
    _ ≤ (ε * (Real.log (N : ℝ)) ^ (p - 1)) * ((N : ℝ) ^ 2 / ((Real.log (N : ℝ)) ^ (p - 1) * Real.log (N : ℝ))) := by
        rw [← hLsplit]; exact mul_le_mul_of_nonneg_right hM_le (by positivity)
    _ = ε * ((N : ℝ) ^ 2) / Real.log (N : ℝ) := by field_simp [(Real.rpow_pos_of_pos hLpos (p - 1)).ne', hLpos.ne']

lemma bridge_eventually_log_four_le_rpow {c : ℝ} (hc : 0 < c) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      let X_R : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
      (Real.log X_R) ^ (4 : ℕ) ≤ X_R ^ c := by
  have hlim : Tendsto (fun u : ℝ => u ^ (4 : ℕ) / Real.exp (c * u)) atTop (nhds 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp
      (Filter.Tendsto.const_mul_atTop hc tendsto_id)
    have h2 := h1.const_mul ((1 / c) ^ 4)
    rw [mul_zero] at h2
    refine h2.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u _
    dsimp only [Function.comp, id]
    rw [← mul_assoc, ← mul_pow, show (1 / c) * (c * u) = u by field_simp [hc.ne'],
      Real.exp_neg, ← div_eq_mul_inv]
  obtain ⟨u₀, hu₀⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
  set N₀ : ℕ := max (⌈Real.exp (max u₀ 4)⌉₊ + 1) 16
  refine ⟨N₀, le_max_right _ _, fun N hN => ?_⟩
  intro X_R
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hX_ge_N : (N : ℝ) ≤ X_R := by
    dsimp only [X_R]; exact_mod_cast (show N ≤ 3 * N ^ 3 by
      have : 1 ≤ N ^ 2 := one_le_pow₀ (by omega); nlinarith)
  have hXpos : 0 < X_R := lt_of_lt_of_le hNpos hX_ge_N
  have hlogX_ge : max u₀ 4 ≤ Real.log X_R := by
    have h1 : Real.exp (max u₀ 4) ≤ (N : ℝ) := by
      have hc := Nat.le_ceil (Real.exp (max u₀ 4))
      have h2 : ⌈Real.exp (max u₀ 4)⌉₊ ≤ N := le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) hN)
      exact le_trans hc (by exact_mod_cast h2)
    have h := Real.log_le_log (Real.exp_pos _) (le_trans h1 hX_ge_N)
    rwa [Real.log_exp] at h
  have hlt := hu₀ (Real.log X_R) (le_trans (le_max_left _ _) hlogX_ge)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  have hle : (Real.log X_R) ^ (4 : ℕ) ≤ Real.exp (c * Real.log X_R) :=
    ((div_lt_iff₀ (Real.exp_pos _)).mp hlt).le.trans (by linarith [Real.exp_pos (c * Real.log X_R)])
  rwa [Real.rpow_def_of_pos hXpos, mul_comm]

lemma bridge_eventually_zStar_lt_z0 {α : ℝ} (hα0 : 0 < α) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ {D : ℝ}, 1 ≤ D → D ≤ ((3 * N ^ 3 : ℕ) : ℝ) →
        zStar D < ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ := by
  have hlim : Tendsto (fun u : ℝ => u ^ ((1 : ℝ) / 4) / u) atTop (nhds 0) := by
    have h1 : Tendsto (fun u : ℝ => (1 : ℝ) / u ^ ((3 : ℝ) / 4)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 4))
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with u hu
    have hupos : 0 < u := by linarith
    have hmul : u ^ ((1 : ℝ) / 4) * u ^ ((3 : ℝ) / 4) = u := by
      rw [← Real.rpow_add hupos]; norm_num
    rw [div_eq_div_iff (Real.rpow_pos_of_pos hupos _).ne' hupos.ne', one_mul]
    linarith [hmul]
  obtain ⟨u₀, hu₀⟩ := (Metric.tendsto_atTop.mp hlim) (α / 2) (by positivity)
  set u₁ : ℝ := max (max u₀ (4 / α)) 4
  set N₀ : ℕ := max (⌈Real.exp u₁⌉₊ + 1) 16
  refine ⟨N₀, le_max_right _ _, fun N hN D hD1 hDX => ?_⟩
  set X_R : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hX_ge_N : (N : ℝ) ≤ X_R := by
    dsimp only [X_R]; exact_mod_cast (show N ≤ 3 * N ^ 3 by
      have : 1 ≤ N ^ 2 := one_le_pow₀ (by omega); nlinarith)
  have hXpos : 0 < X_R := lt_of_lt_of_le hNpos hX_ge_N
  have hlogX_ge : u₁ ≤ Real.log X_R := by
    have h1 : Real.exp u₁ ≤ (N : ℝ) := by
      have hc := Nat.le_ceil (Real.exp u₁)
      have h2 : ⌈Real.exp u₁⌉₊ ≤ N := le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) hN)
      exact le_trans hc (by exact_mod_cast h2)
    have h := Real.log_le_log (Real.exp_pos _) (le_trans h1 hX_ge_N)
    rwa [Real.log_exp] at h
  have hlogX_pos : 0 < Real.log X_R := lt_of_lt_of_le (by positivity) (le_trans (le_max_right _ _) hlogX_ge)
  have hlt := hu₀ (Real.log X_R) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hlogX_ge))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  have h14_le : (Real.log X_R) ^ ((1 : ℝ) / 4) ≤ (α / 2) * Real.log X_R :=
    ((div_lt_iff₀ hlogX_pos).mp hlt).le
  have hexp_le : Real.exp ((Real.log X_R) ^ ((1 : ℝ) / 4)) ≤ X_R ^ (α / 2) := by
    rw [Real.rpow_def_of_pos hXpos, mul_comm]
    exact Real.exp_le_exp.mpr h14_le
  have hX_half_ge : (2 : ℝ) ≤ X_R ^ (α / 2) := by
    have hlog_ge2 : 2 ≤ (α / 2) * Real.log X_R := by
      have h4 : 4 / α ≤ Real.log X_R := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hlogX_ge)
      have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ α / 2)
      have heq : (α / 2) * (4 / α) = 2 := by field_simp [hα0.ne']; ring
      linarith
    calc (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      _ ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ Real.exp (Real.log X_R * (α / 2)) := Real.exp_le_exp.mpr (by linarith)
      _ = X_R ^ (α / 2) := (Real.rpow_def_of_pos hXpos (α / 2)).symm
  have hgap : X_R ^ (α / 2) + 2 ≤ X_R ^ α := by
    have hprod : X_R ^ (α / 2) * X_R ^ (α / 2) = X_R ^ α := by
      rw [← Real.rpow_add hXpos]; congr 1; ring
    nlinarith
  have hzStar_le : (zStar D : ℝ) ≤ Real.exp ((Real.log X_R) ^ ((1 : ℝ) / 4)) := by
    unfold zStar
    refine le_trans (Nat.floor_le (Real.exp_pos _).le) (Real.exp_le_exp.mpr ?_)
    exact Real.rpow_le_rpow (Real.log_nonneg hD1) (Real.log_le_log (by linarith) hDX) (by norm_num)
  have hfl : X_R ^ α - 1 < (⌊X_R ^ α⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (X_R ^ α)]
  exact_mod_cast (show (zStar D : ℝ) < (⌊X_R ^ α⌋₊ : ℝ) by linarith)

/-! ## Section 2: Multiplicity, Low-Slice Excision & Non-Squarefree Excision -/

lemma card_divisors_primeProdSet_z0_le {N z₀ r : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hN3 : 3 ≤ N) (hz₀_lo : (N : ℝ) ^ (2 * α) ≤ (z₀ : ℝ))
    {Dsub : Finset ℕ} (hDsub : Dsub ⊆ primeProdSet r z₀ (3 * N ^ 3))
    {n : ℕ} (hn : n ∈ Finset.Icc 1 (3 * N ^ 3)) :
    ((Dsub.filter (fun d => d ∣ n)).card : ℝ) ≤ ((2 ^ ⌊2 / α⌋₊ : ℕ) : ℝ) := by
  have ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  set Sn := n.primeFactors.filter (fun p => z₀ ≤ p)
  have hSn_card : Sn.card ≤ ⌊2 / α⌋₊ := by
    have hSn_pr : ∀ p ∈ Sn, p.Prime := fun p hp =>
      Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hprod_dvd : (∏ p ∈ Sn, p) ∣ n :=
      Finset.prod_primes_dvd n (fun p hp => (hSn_pr p hp).prime) fun p hp =>
        Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    have hz_pow : z₀ ^ Sn.card ≤ n := by
      calc z₀ ^ Sn.card = ∏ _p ∈ Sn, z₀ := (Finset.prod_const z₀).symm
        _ ≤ ∏ p ∈ Sn, p := Finset.prod_le_prod fun p hp => (Finset.mem_filter.mp hp).2
        _ ≤ n := Nat.le_of_dvd hn1 hprod_dvd
    have hn_le_N4 : (n : ℝ) ≤ (N : ℝ) ^ (4 : ℝ) := by
      calc (n : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) := by exact_mod_cast hnX
        _ ≤ (N : ℝ) ^ (4 : ℝ) := by
            push_cast
            rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
            nlinarith [pow_nonneg hNpos.le 3]
    have hrpow_le : (N : ℝ) ^ (2 * α * (Sn.card : ℝ)) ≤ (N : ℝ) ^ (4 : ℝ) := by
      calc (N : ℝ) ^ (2 * α * (Sn.card : ℝ))
          = ((N : ℝ) ^ (2 * α)) ^ Sn.card := by rw [Real.rpow_mul hNpos.le, Real.rpow_natCast]
        _ ≤ (z₀ : ℝ) ^ Sn.card := pow_le_pow_left₀ (by positivity) hz₀_lo Sn.card
        _ ≤ (n : ℝ) := by exact_mod_cast hz_pow
        _ ≤ (N : ℝ) ^ (4 : ℝ) := hn_le_N4
    have hN_gt1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (show 1 < N by omega)
    have hexp_le : 2 * α * (Sn.card : ℝ) ≤ 4 :=
      (Real.rpow_le_rpow_left_iff hN_gt1).mp hrpow_le
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hα0]
    linarith
  have hinj_pf : ∀ d₁ ∈ Dsub.filter (fun d => d ∣ n), ∀ d₂ ∈ Dsub.filter (fun d => d ∣ n),
      d₁.primeFactors = d₂.primeFactors → d₁ = d₂ := by
    intro d₁ hd₁ d₂ hd₂ heq
    have hs₁ := (mem_primeProdSet_iff.mp (hDsub (Finset.mem_filter.mp hd₁).1)).2.2.1
    have hs₂ := (mem_primeProdSet_iff.mp (hDsub (Finset.mem_filter.mp hd₂).1)).2.2.1
    rw [← Nat.prod_primeFactors_of_squarefree hs₁,
      ← Nat.prod_primeFactors_of_squarefree hs₂, heq]
  have himg_sub : (Dsub.filter (fun d => d ∣ n)).image (fun d => d.primeFactors) ⊆ Sn.powerset := by
    intro T hT
    obtain ⟨d, hd_f, rfl⟩ := Finset.mem_image.mp hT
    have ⟨hdD, hdn⟩ := Finset.mem_filter.mp hd_f
    have ⟨_, _, _, _, hpf⟩ := mem_primeProdSet_iff.mp (hDsub hdD)
    refine Finset.mem_powerset.mpr fun p hp => Finset.mem_filter.mpr ⟨?_, (hpf p hp).1⟩
    exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      dvd_trans (Nat.dvd_of_mem_primeFactors hp) hdn, by omega⟩
  have hcard_nat : (Dsub.filter (fun d => d ∣ n)).card ≤ 2 ^ ⌊2 / α⌋₊ := by
    calc (Dsub.filter (fun d => d ∣ n)).card
        = ((Dsub.filter (fun d => d ∣ n)).image (fun d => d.primeFactors)).card :=
          (Finset.card_image_of_injOn hinj_pf).symm
      _ ≤ Sn.powerset.card := Finset.card_le_card himg_sub
      _ = 2 ^ Sn.card := Finset.card_powerset Sn
      _ ≤ 2 ^ ⌊2 / α⌋₊ := Nat.pow_le_pow_right (by norm_num) hSn_card
  exact_mod_cast hcard_nat

lemma sum_ab_lowSlice_le {N Y : ℕ} {C_web : ℝ} (hN16 : 16 ≤ N) (hCweb_pos : 0 < C_web)
    (hweb : ∀ x : ℝ, 1 ≤ x → |(idealCount x : ℝ) - gamma0 * x| ≤ C_web * x ^ ((2 : ℝ) / 3)) :
    let X_R : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
    let V_lo : ℝ := X_R / (Real.log X_R) ^ (4 : ℕ)
    ∑ n ∈ Finset.Icc 1 ⌊V_lo⌋₊, (aIdealWeight N Y n + bIdealWeight N Y n) ≤
      (4 + idealMainTermConst Y * (gamma0 + C_web)) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3)) := by
  intro X_R V_lo
  set M_v : ℕ := ⌊V_lo⌋₊
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_ge1 : 1 ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) (le_trans (by linarith [Real.exp_one_lt_d9]) (show (16 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN16))
    rwa [Real.log_exp] at h
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hX_R_pos : 0 < X_R := by dsimp only [X_R]; positivity
  have hlogX_ge : Real.log (N : ℝ) ≤ Real.log X_R :=
    Real.log_le_log hNpos (by dsimp only [X_R]; exact_mod_cast (show N ≤ 3 * N ^ 3 by have : 1 ≤ N ^ 2 := one_le_pow₀ hN1; nlinarith))
  have hV_nn : 0 ≤ V_lo := by dsimp only [V_lo]; positivity
  have hMTC_nn : 0 ≤ idealMainTermConst Y := by
    have h1 := idealCompScale_mul_three_cube (show 1 ≤ 1 by omega) Y
    have h2 := idealCompScale_nonneg 1 Y; norm_num at h1; nlinarith
  by_cases hMv1 : 1 ≤ M_v
  · rw [Finset.sum_add_distrib]
    have ha_bd : ∑ n ∈ Finset.Icc 1 M_v, aIdealWeight N Y n ≤ 4 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3)) := by
      have hV_le : V_lo ≤ (3 * (N : ℝ) ^ 3) / (Real.log (N : ℝ)) ^ (4 : ℕ) := by
        calc V_lo = X_R / (Real.log X_R) ^ (4 : ℕ) := rfl
          _ ≤ X_R / (Real.log (N : ℝ)) ^ (4 : ℕ) := div_le_div_of_nonneg_left hX_R_pos.le (pow_pos hlogN_pos 4) (pow_le_pow_left₀ hlogN_pos.le hlogX_ge 4)
          _ = (3 * (N : ℝ) ^ 3) / (Real.log (N : ℝ)) ^ (4 : ℕ) := by dsimp only [X_R]; push_cast; rfl
      calc ∑ n ∈ Finset.Icc 1 M_v, aIdealWeight N Y n
          ≤ (M_v : ℝ) ^ ((2 : ℝ) / 3) := sum_aIdealWeight_le_rpow_two_thirds N Y hMv1
        _ ≤ ((3 * (N : ℝ) ^ 3) / (Real.log (N : ℝ)) ^ (4 : ℕ)) ^ ((2 : ℝ) / 3) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (le_trans (Nat.floor_le hV_nn) hV_le) (by norm_num)
        _ = (3 : ℝ) ^ ((2 : ℝ) / 3) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3)) := by
            rw [Real.div_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (pow_nonneg hNpos.le 3),
              ← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_mul hNpos.le,
              ← Real.rpow_natCast (Real.log (N : ℝ)) 4, ← Real.rpow_mul hlogN_pos.le]; norm_num; ring
        _ ≤ 4 * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3)) :=
            mul_le_mul_of_nonneg_right (le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (2 : ℝ) / 3 ≤ 1)) (by norm_num)) (by positivity)
    have hb_bd : ∑ n ∈ Finset.Icc 1 M_v, bIdealWeight N Y n ≤
        (idealMainTermConst Y * (gamma0 + C_web)) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3)) := by
      rw [sum_bIdealWeight_eq_card_filter]
      have hsub_fd : (siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs ∈ Finset.Icc 1 M_v) ⊆ fundDomainFinset V_lo := by
        intro z hz; have ⟨hs, hIcc⟩ := Finset.mem_filter.mp hz
        have hdom := (mem_fundDomainFinset.mp (Finset.mem_filter.mp hs).1).1
        refine mem_fundDomainFinset.mpr ⟨hdom, ?_⟩
        rw [← norm_natAbs_cast_eq_of_inFundDomain hdom]
        exact le_trans (by exact_mod_cast (Finset.mem_Icc.mp hIcc).2) (Nat.floor_le hV_nn)
      have hV1 : 1 ≤ V_lo := le_trans (by exact_mod_cast hMv1) (Nat.floor_le hV_nn)
      have hweb_V := (abs_sub_le_iff.mp (hweb V_lo hV1)).1
      have hV_rpow : V_lo ^ ((2 : ℝ) / 3) ≤ V_lo := le_trans (Real.rpow_le_rpow_of_exponent_le hV1 (by norm_num : (2 : ℝ) / 3 ≤ 1)) (Real.rpow_one V_lo).le
      have hic_le : (((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs ∈ Finset.Icc 1 M_v)).card : ℝ) ≤ (gamma0 + C_web) * V_lo := by
        have hc : (((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs ∈ Finset.Icc 1 M_v)).card : ℝ) ≤ (idealCount V_lo : ℝ) := by
          unfold idealCount; exact_mod_cast Finset.card_le_card hsub_fd
        nlinarith
      have hlog83 : (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3) ≤ (Real.log X_R) ^ (4 : ℕ) :=
        le_trans (Real.rpow_le_rpow_of_exponent_le hlogN_ge1 (by norm_num : (8 : ℝ) / 3 ≤ 4))
          (by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact pow_le_pow_left₀ hlogN_pos.le hlogX_ge 4)
      have hV_le2 : V_lo ≤ (3 * (N : ℝ) ^ 3) / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3) := by
        calc V_lo ≤ X_R / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3) := div_le_div_of_nonneg_left hX_R_pos.le (Real.rpow_pos_of_pos hlogN_pos _) hlog83
          _ = (3 * (N : ℝ) ^ 3) / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3) := by dsimp only [X_R]; push_cast; rfl
      calc idealCompScale N Y * (((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs ∈ Finset.Icc 1 M_v)).card : ℝ)
          ≤ idealCompScale N Y * ((gamma0 + C_web) * ((3 * (N : ℝ) ^ 3) / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3))) :=
            mul_le_mul_of_nonneg_left (le_trans hic_le (mul_le_mul_of_nonneg_left hV_le2 (by have := gamma0_pos; positivity))) (idealCompScale_nonneg N Y)
        _ = (idealCompScale N Y * (3 * (N : ℝ) ^ 3)) * ((gamma0 + C_web) / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3)) := by ring
        _ = (idealMainTermConst Y * (gamma0 + C_web)) * ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3)) := by
            rw [idealCompScale_mul_three_cube hN1 Y]; ring
    linarith
  · rw [show M_v = 0 by omega, Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
    have := gamma0_pos; positivity

lemma sum_ab_nonSquarefree_le {N Y L : ℕ} {C_sq : ℝ} (hN16 : 16 ≤ N) (hL5 : 5 ≤ L)
    (_hCsq_pos : 0 < C_sq)
    (hSqB : ∀ {X : ℝ} {L' : ℕ}, 1 ≤ X → 1 ≤ L' →
      (((fundDomainFinset X).filter (fun z => ∃ q : ℕ, q.Prime ∧ L' < q ∧ q ^ 2 ∣ z.norm.natAbs)).card : ℝ) ≤
        C_sq * X / (L' : ℝ)) :
    ∑ n ∈ (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => ∃ q : ℕ, q.Prime ∧ L < q ∧ q ^ 2 ∣ n),
        (aIdealWeight N Y n + bIdealWeight N Y n) ≤
      (12 + idealMainTermConst Y * C_sq) * (N : ℝ) ^ 2 / (L : ℝ) + 150 * (N : ℝ) ^ ((3 : ℝ) / 2) := by
  set S_nsq := (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => ∃ q : ℕ, q.Prime ∧ L < q ∧ q ^ 2 ∣ n)
  rw [Finset.sum_add_distrib, sum_aIdealWeight_eq_card_filter, sum_bIdealWeight_eq_card_filter]
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hM_le : (Nat.sqrt (3 * N ^ 3) : ℝ) ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 2) := by
    have h1 : (Nat.sqrt (3 * N ^ 3) : ℝ) ^ 2 ≤ 3 * (N : ℝ) ^ 3 := by exact_mod_cast (show Nat.sqrt (3 * N ^ 3) ^ 2 ≤ 3 * N ^ 3 by simpa [sq] using Nat.sqrt_le (3 * N ^ 3))
    have h2 : (2 * (N : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 4 * (N : ℝ) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hNpos.le]; norm_num
    nlinarith [pow_nonneg hNpos.le 3, Nat.cast_nonneg (α := ℝ) (Nat.sqrt (3 * N ^ 3)), Real.rpow_nonneg hNpos.le ((3 : ℝ) / 2)]
  have ha_bd : (((siftedCubicBox N Y).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 ∈ S_nsq)).card : ℝ) ≤
      12 * (N : ℝ) ^ 2 / (L : ℝ) + 150 * (N : ℝ) ^ ((3 : ℝ) / 2) := by
    have hc : (((siftedCubicBox N Y).filter (fun p => p.1 ^ 3 + 2 * p.2 ^ 3 ∈ S_nsq)).card : ℝ) ≤
        (((coprimeBox N).filter (fun p => ∃ q : ℕ, q.Prime ∧ L < q ∧ q ^ 2 ∣ p.1 ^ 3 + 2 * p.2 ^ 3)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card fun p hp =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1, (Finset.mem_filter.mp (Finset.mem_filter.mp hp).2).2⟩
    have hbox := card_coprimeBox_sq_prime_dvd_le hN1 hL5
    have hM13 : (Nat.sqrt (3 * N ^ 3) : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
      calc (Nat.sqrt (3 * N ^ 3) : ℝ) ^ ((1 : ℝ) / 3)
          ≤ (2 * (N : ℝ) ^ ((3 : ℝ) / 2)) ^ ((1 : ℝ) / 3) := Real.rpow_le_rpow (Nat.cast_nonneg _) hM_le (by norm_num)
        _ = (2 : ℝ) ^ ((1 : ℝ) / 3) * (N : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hNpos.le _), ← Real.rpow_mul hNpos.le]; norm_num
        _ ≤ 2 * (N : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 : ℝ) / 3 ≤ 1)) (by norm_num)) (Real.rpow_nonneg hNpos.le _)
    have hNM : (N : ℝ) * (Nat.sqrt (3 * N ^ 3) : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * (N : ℝ) ^ ((3 : ℝ) / 2) := by
      have hpow : (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) ^ ((3 : ℝ) / 2) := by
        calc (N : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 2) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ ((3 : ℝ) / 2) := by rw [← Real.rpow_add hNpos]; norm_num
      nlinarith [mul_le_mul_of_nonneg_left hM13 hNpos.le]
    linarith
  have hb_bd : idealCompScale N Y * (((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs ∈ S_nsq)).card : ℝ) ≤
      idealMainTermConst Y * C_sq * (N : ℝ) ^ 2 / (L : ℝ) := by
    have hc : (((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs ∈ S_nsq)).card : ℝ) ≤ C_sq * (3 * (N : ℝ) ^ 3) / (L : ℝ) :=
      le_trans (by exact_mod_cast Finset.card_le_card fun z hz =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).1, (Finset.mem_filter.mp (Finset.mem_filter.mp hz).2).2⟩)
        (hSqB (by have : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hN1); linarith) (by omega))
    calc idealCompScale N Y * (((siftedFundDomain (3 * (N : ℝ) ^ 3) Y).filter (fun z => z.norm.natAbs ∈ S_nsq)).card : ℝ)
        ≤ idealCompScale N Y * (C_sq * (3 * (N : ℝ) ^ 3) / (L : ℝ)) := mul_le_mul_of_nonneg_left hc (idealCompScale_nonneg N Y)
      _ = (idealCompScale N Y * (3 * (N : ℝ) ^ 3)) * (C_sq / (L : ℝ)) := by ring
      _ = idealMainTermConst Y * C_sq * (N : ℝ) ^ 2 / (L : ℝ) := by rw [idealCompScale_mul_three_cube hN1 Y]; ring
  linarith [show (12 + idealMainTermConst Y * C_sq) * (N : ℝ) ^ 2 / (L : ℝ) =
    12 * (N : ℝ) ^ 2 / (L : ℝ) + idealMainTermConst Y * C_sq * (N : ℝ) ^ 2 / (L : ℝ) by ring]

/-- Generic pair-sum bound: if every `(d, m)` in `Dset × M d` has `1 ≤ d`, `1 ≤ m`, `d * m ≤ 3 * N^3`
    and `d * m ∈ T_bad`, and each `n ∈ T_bad` has at most `M_mult` divisors in `Dset`, then
    `∑ d ∈ Dset, ∑ m ∈ M d, |idealDiffWeight N Y (d * m)| ≤ M_mult * ∑ n ∈ T_bad, (a + b)`. -/
lemma sum_abs_idealDiffWeight_pairs_le_mult {N Y : ℕ} {M_mult : ℝ}
    {Dset T_bad : Finset ℕ} {M : ℕ → Finset ℕ}
    (hD1 : ∀ d ∈ Dset, 1 ≤ d)
    (hmaps : ∀ d ∈ Dset, ∀ m ∈ M d, d * m ∈ T_bad)
    (hmult : ∀ n ∈ T_bad, ((Dset.filter (fun d => d ∣ n)).card : ℝ) ≤ M_mult) :
    ∑ d ∈ Dset, ∑ m ∈ M d, |idealDiffWeight N Y (d * m)| ≤
      M_mult * ∑ n ∈ T_bad, (aIdealWeight N Y n + bIdealWeight N Y n) := by
  have hper_d : ∀ d ∈ Dset, ∑ m ∈ M d, |idealDiffWeight N Y (d * m)| ≤
      ∑ n ∈ T_bad.filter (fun n => d ∣ n), (aIdealWeight N Y n + bIdealWeight N Y n) := by
    intro d hd
    have hd1 := hD1 d hd
    have hpt : ∀ m ∈ M d, |idealDiffWeight N Y (d * m)| ≤
        aIdealWeight N Y (d * m) + bIdealWeight N Y (d * m) := by
      intro m _
      unfold idealDiffWeight
      have h := abs_sub (aIdealWeight N Y (d * m)) (bIdealWeight N Y (d * m))
      rwa [abs_of_nonneg (aIdealWeight_nonneg N Y (d * m)),
        abs_of_nonneg (bIdealWeight_nonneg N Y (d * m))] at h
    refine le_trans (Finset.sum_le_sum hpt) ?_
    have hinj : ∀ m₁ ∈ M d, ∀ m₂ ∈ M d, d * m₁ = d * m₂ → m₁ = m₂ :=
      fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left hd1 heq
    have himg : (M d).image (fun m => d * m) ⊆ T_bad.filter (fun n => d ∣ n) := by
      intro n hn
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_filter.mpr ⟨hmaps d hd m hm, dvd_mul_right d m⟩
    rw [← Finset.sum_image (f := fun n => aIdealWeight N Y n + bIdealWeight N Y n) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun n _ _ => (add_nonneg (aIdealWeight_nonneg N Y n) (bIdealWeight_nonneg N Y n))
  calc ∑ d ∈ Dset, ∑ m ∈ M d, |idealDiffWeight N Y (d * m)|
      ≤ ∑ d ∈ Dset, ∑ n ∈ T_bad.filter (fun n => d ∣ n), (aIdealWeight N Y n + bIdealWeight N Y n) :=
        Finset.sum_le_sum hper_d
    _ = ∑ n ∈ T_bad, ((Dset.filter (fun d => d ∣ n)).card : ℝ) *
          (aIdealWeight N Y n + bIdealWeight N Y n) := by
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ T_bad, M_mult * (aIdealWeight N Y n + bIdealWeight N Y n) :=
        Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_right (hmult n hn)
          (add_nonneg (aIdealWeight_nonneg N Y n) (bIdealWeight_nonneg N Y n))
    _ = M_mult * ∑ n ∈ T_bad, (aIdealWeight N Y n + bIdealWeight N Y n) :=
        (Finset.mul_sum _ _ _).symm

/-- Non-squarefree characterization for `z₀`-rough products: if every prime factor of `n ≥ 1`
    is `≥ z₀`, then `¬ Squarefree n ↔ ∃ q.Prime, z₀ - 1 < q ∧ q ^ 2 ∣ n`. -/
lemma not_squarefree_iff_exists_sq_prime_gt {n z₀ : ℕ} (_hn1 : 1 ≤ n) (hz₀ : 2 ≤ z₀)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ n → z₀ ≤ p) :
    ¬ Squarefree n ↔ ∃ q : ℕ, q.Prime ∧ z₀ - 1 < q ∧ q ^ 2 ∣ n := by
  constructor
  · intro hnsq
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq
    push Not at hnsq
    obtain ⟨q, hq_pr, hq2⟩ := hnsq
    have hq_dvd : q ∣ n := dvd_trans ⟨q, by ring⟩ hq2
    have hq_ge : z₀ ≤ q := hrough q hq_pr hq_dvd
    exact ⟨q, hq_pr, by omega, by simpa [sq] using hq2⟩
  · rintro ⟨q, hq_pr, _, hq2⟩ hsq
    exact hq_pr.not_isUnit (hsq q (by simpa [sq] using hq2))

/-! ## Section 3: `S_A0` Bound, Dyadic Partition, Power-Interval & MultiBrun Helpers -/

lemma sum_six_div_prime_Icc_le {N z₀ P_hi : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hN2 : 2 ≤ N) (hz₀2 : 2 ≤ z₀)
    (hz₀_lo : (N : ℝ) ^ (2 * α) ≤ (z₀ : ℝ)) (hz₀_e : Real.exp 1 ≤ (z₀ : ℝ))
    (hPhi : (P_hi : ℝ) ≤ (N : ℝ) ^ (4 : ℝ)) :
    ∑ p ∈ (Finset.Icc z₀ P_hi).filter Nat.Prime, (6 / (p : ℝ)) ≤
      48 * Real.log (2 / α) + 48 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogz_ge1 : 1 ≤ Real.log (z₀ : ℝ) := by
    have h := Real.log_le_log (Real.exp_pos 1) hz₀_e; rwa [Real.log_exp] at h
  have hlogz_pos : 0 < Real.log (z₀ : ℝ) := by linarith
  have hlogz_lo : 2 * α * Real.log (N : ℝ) ≤ Real.log (z₀ : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hz₀_lo; rwa [Real.log_rpow hNpos] at h
  by_cases hz₀P : z₀ ≤ P_hi
  · have hPhi_pos : (0 : ℝ) < (P_hi : ℝ) := by exact_mod_cast (show 0 < P_hi by omega)
    have hlogP_hi : Real.log (P_hi : ℝ) ≤ 4 * Real.log (N : ℝ) := by
      have h := Real.log_le_log hPhi_pos hPhi; rwa [Real.log_rpow hNpos] at h
    have hlogP_ge : Real.log (z₀ : ℝ) ≤ Real.log (P_hi : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hz₀P)
    have hdiv_le : Real.log (P_hi : ℝ) / Real.log (z₀ : ℝ) ≤ 2 / α := by
      rw [div_le_div_iff₀ hlogz_pos hα0]
      calc Real.log (P_hi : ℝ) * α ≤ (4 * Real.log (N : ℝ)) * α := mul_le_mul_of_nonneg_right hlogP_hi hα0.le
        _ = 2 * (2 * α * Real.log (N : ℝ)) := by ring
        _ ≤ 2 * Real.log (z₀ : ℝ) := mul_le_mul_of_nonneg_left hlogz_lo (by norm_num)
    have hlog_div : Real.log (Real.log (P_hi : ℝ) / Real.log (z₀ : ℝ)) ≤ Real.log (2 / α) :=
      Real.log_le_log (div_pos (lt_of_lt_of_le hlogz_pos hlogP_ge) hlogz_pos) hdiv_le
    have hinv_z : 1 / Real.log (z₀ : ℝ) ≤ 1 := (div_le_one hlogz_pos).mpr hlogz_ge1
    have h6 : ∑ p ∈ (Finset.Icc z₀ P_hi).filter Nat.Prime, (6 / (p : ℝ)) =
        6 * ∑ p ∈ (Finset.Icc z₀ P_hi).filter Nat.Prime, ((1 : ℝ) / (p : ℝ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [h6]; have hmert := sum_inv_prime_Icc_le hz₀2 hz₀P; linarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.filter_empty, Finset.sum_empty]
    have := Real.log_nonneg ((one_le_div hα0).mpr (by linarith : α ≤ 2)); linarith

lemma sum_buchstabW6_primeProdSet_le {N z₀ P_hi s : ℕ} {α : ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hN2 : 2 ≤ N) (hz₀2 : 2 ≤ z₀)
    (hz₀_lo : (N : ℝ) ^ (2 * α) ≤ (z₀ : ℝ)) (hz₀_e : Real.exp 1 ≤ (z₀ : ℝ))
    (hPhi : (P_hi : ℝ) ≤ (N : ℝ) ^ (4 : ℝ)) :
    ∑ u ∈ primeProdSet s z₀ P_hi, buchstabW6 u ≤ Real.exp 48 * (2 / α) ^ (48 : ℕ) := by
  have hD_P : ∀ u ∈ primeProdSet s z₀ P_hi, Squarefree u ∧ u.primeFactors ⊆ (Finset.Icc z₀ P_hi).filter Nat.Prime := by
    intro u hu; have ⟨_, _, hsqf, _, hpf⟩ := mem_primeProdSet_iff.mp hu
    exact ⟨hsqf, fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hpf p hp), Nat.prime_of_mem_primeFactors hp⟩⟩
  calc ∑ u ∈ primeProdSet s z₀ P_hi, buchstabW6 u
      ≤ Real.exp (∑ p ∈ (Finset.Icc z₀ P_hi).filter Nat.Prime, (6 / (p : ℝ))) := sum_buchstabW6_le_exp_sum hD_P
    _ ≤ Real.exp (48 * Real.log (2 / α) + 48) :=
        Real.exp_le_exp.mpr (sum_six_div_prime_Icc_le hα0 hα1 hN2 hz₀2 hz₀_lo hz₀_e hPhi)
    _ = Real.exp 48 * Real.exp ((48 : ℕ) * Real.log (2 / α)) := by rw [add_comm, Real.exp_add]; push_cast; rfl
    _ = Real.exp 48 * (2 / α) ^ (48 : ℕ) := by rw [Real.exp_nat_mul, Real.exp_log (by positivity)]

/-- Uniform `S_A0` bound for `S_prev ⊆ primeProdSet s z₀ P_hi` via `card_fundDomain_norm_eq_le_three_pow`. -/
lemma S_A0_le_three_pow_mul_buchstabW6 {s z₀ P_hi : ℕ} {B_hi : ℝ}
    {S_prev : Finset ℕ} (hS : S_prev ⊆ primeProdSet s z₀ P_hi) :
    let A0 := (fundDomainFinset B_hi).filter (fun α₀ => α₀.norm.natAbs ∈ S_prev)
    (∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ)) ≤
      (3 : ℝ) ^ s * ∑ u ∈ primeProdSet s z₀ P_hi, buchstabW6 u := by
  intro A0
  have hfib : ∑ α₀ ∈ A0, (1 : ℝ) / (α₀.norm.natAbs : ℝ) =
      ∑ u ∈ S_prev, ∑ α₀ ∈ A0.filter (fun α₀ => α₀.norm.natAbs = u), (1 : ℝ) / (α₀.norm.natAbs : ℝ) := by
    rw [Finset.sum_fiberwise_of_maps_to (g := fun α₀ : CubicInt => α₀.norm.natAbs)
      (fun α₀ hα => (Finset.mem_filter.mp hα).2)]
  rw [hfib]
  have hper_u : ∀ u ∈ S_prev,
      ∑ α₀ ∈ A0.filter (fun α₀ => α₀.norm.natAbs = u), (1 : ℝ) / (α₀.norm.natAbs : ℝ) ≤
        (3 : ℝ) ^ s * buchstabW6 u := by
    intro u hu
    have ⟨hu1, _, hsqf, hcard, _⟩ := mem_primeProdSet_iff.mp (hS hu)
    have hconst : ∑ α₀ ∈ A0.filter (fun α₀ => α₀.norm.natAbs = u), (1 : ℝ) / (α₀.norm.natAbs : ℝ) =
        ((A0.filter (fun α₀ => α₀.norm.natAbs = u)).card : ℝ) * ((1 : ℝ) / (u : ℝ)) := by
      rw [Finset.sum_congr rfl (fun α₀ hα => by rw [(Finset.mem_filter.mp hα).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    have hsub_u : A0.filter (fun α₀ => α₀.norm.natAbs = u) ⊆
        (fundDomainFinset (u : ℝ)).filter (fun β => β.norm.natAbs = u) := by
      intro α₀ hα
      have ⟨hαA, hnorm⟩ := Finset.mem_filter.mp hα
      have hdom := (mem_fundDomainFinset.mp (Finset.mem_filter.mp hαA).1).1
      refine Finset.mem_filter.mpr ⟨mem_fundDomainFinset.mpr ⟨hdom, ?_⟩, hnorm⟩
      rw [← norm_natAbs_cast_eq_of_inFundDomain hdom, hnorm]
    have hcard_le : ((A0.filter (fun α₀ => α₀.norm.natAbs = u)).card : ℝ) ≤ (3 : ℝ) ^ s := by
      exact_mod_cast le_trans (Finset.card_le_card hsub_u)
        (card_fundDomain_norm_eq_le_three_pow s hu1 hsqf hcard)
    have hinv_le : (1 : ℝ) / (u : ℝ) ≤ buchstabW6 u := by
      have hprod_u : (u : ℝ) = ∏ p ∈ u.primeFactors, (p : ℝ) := by
        rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsqf]
      rw [hprod_u, one_div, ← Finset.prod_inv_distrib]
      unfold buchstabW6
      have hle : ∀ T : Finset ℕ, ∏ p ∈ T, (p : ℝ)⁻¹ ≤ ∏ p ∈ T, (6 / (p : ℝ)) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          refine mul_le_mul ?_ ih (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
          rw [div_eq_mul_inv]; linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) a)]
      exact hle u.primeFactors
    calc ((A0.filter (fun α₀ => α₀.norm.natAbs = u)).card : ℝ) * ((1 : ℝ) / (u : ℝ))
        ≤ (3 : ℝ) ^ s * ((1 : ℝ) / (u : ℝ)) := mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ ≤ (3 : ℝ) ^ s * buchstabW6 u := mul_le_mul_of_nonneg_left hinv_le (by positivity)
  calc ∑ u ∈ S_prev, _ ≤ ∑ u ∈ S_prev, (3 : ℝ) ^ s * buchstabW6 u := Finset.sum_le_sum hper_u
    _ = (3 : ℝ) ^ s * ∑ u ∈ S_prev, buchstabW6 u := (Finset.mul_sum _ _ _).symm
    _ ≤ (3 : ℝ) ^ s * ∑ u ∈ primeProdSet s z₀ P_hi, buchstabW6 u :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hS fun u _ _ => buchstabW6_nonneg u) (by positivity)

lemma S_A0_singleton_one_le_one (B_hi : ℝ) :
    ∑ α₀ ∈ (fundDomainFinset B_hi).filter (fun α₀ => α₀.norm.natAbs ∈ ({1} : Finset ℕ)),
        (1 : ℝ) / (α₀.norm.natAbs : ℝ) ≤ 1 := by
  have h := S_A0_le_three_pow_mul_buchstabW6 (s := 0) (z₀ := 2) (P_hi := 2) (B_hi := B_hi)
    (S_prev := {1}) (by rw [primeProdSet_zero])
  rw [primeProdSet_zero, Finset.sum_singleton, pow_zero, one_mul,
    show buchstabW6 1 = 1 by unfold buchstabW6; simp] at h
  exact h

lemma sum_biUnion_le_sum_nonneg {α β : Type*} [DecidableEq β] (S : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ S.biUnion t, f b ≤ ∑ a ∈ S, ∑ b ∈ t a, f b := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    linarith

lemma sum_six_div_prime_Ioc_rpow_le {N z₀ P_hi : ℕ} {α γ A B : ℝ}
    (hα0 : 0 < α) (hγ0 : 0 < γ) (hN2 : 2 ≤ N) (hz₀2 : 2 ≤ z₀)
    (hA_lo : (N : ℝ) ^ (2 * α) ≤ A) (hB_hi : B ≤ A ^ (1 + γ)) :
    ∑ p ∈ ((Finset.Icc z₀ P_hi).filter Nat.Prime).filter (fun p : ℕ => A < (p : ℝ) ∧ (p : ℝ) ≤ B),
        (6 / (p : ℝ)) ≤ 48 * (γ + 1 / (2 * α * Real.log (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hApos : 0 < A := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hA_lo
  set Sq := ((Finset.Icc z₀ P_hi).filter Nat.Prime).filter (fun p : ℕ => A < (p : ℝ) ∧ (p : ℝ) ≤ B)
  by_cases hSq : Sq = ∅
  · rw [hSq, Finset.sum_empty]; positivity
  obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hSq
  have ⟨hp₀_1, hp₀_lo, hp₀_hi⟩ := Finset.mem_filter.mp hp₀
  have hB_nn : 0 ≤ B := le_trans hApos.le (le_trans hp₀_lo.le hp₀_hi)
  set U₁ : ℕ := max z₀ (⌊A⌋₊ + 1); set U₂ : ℕ := ⌊B⌋₊
  have hU₁2 : 2 ≤ U₁ := le_trans hz₀2 (le_max_left _ _)
  have hU₁_le_U₂ : U₁ ≤ U₂ := le_trans (max_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₀_1).1).1
    ((Nat.floor_lt hApos.le).mpr hp₀_lo)) ((Nat.le_floor_iff hB_nn).mpr hp₀_hi)
  have hsub : Sq ⊆ (Finset.Icc U₁ U₂).filter Nat.Prime := fun p hp => by
    have ⟨hp1, hlo, hhi⟩ := Finset.mem_filter.mp hp; have ⟨hpIcc, hpr⟩ := Finset.mem_filter.mp hp1
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨max_le (Finset.mem_Icc.mp hpIcc).1 ((Nat.floor_lt hApos.le).mpr hlo),
      (Nat.le_floor_iff hB_nn).mpr hhi⟩, hpr⟩
  have hA_le_U₁ : A ≤ (U₁ : ℝ) := by
    have h2 : ((⌊A⌋₊ + 1 : ℕ) : ℝ) ≤ (U₁ : ℝ) := by exact_mod_cast le_max_right z₀ (⌊A⌋₊ + 1)
    push_cast at h2; linarith [Nat.lt_floor_add_one A]
  have hU₁_pos : (0 : ℝ) < (U₁ : ℝ) := lt_of_lt_of_le hApos hA_le_U₁
  have hU₂_pos : (0 : ℝ) < (U₂ : ℝ) := lt_of_lt_of_le hU₁_pos (by exact_mod_cast hU₁_le_U₂)
  have hlogU₁_ge : 2 * α * Real.log (N : ℝ) ≤ Real.log (U₁ : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) (le_trans hA_lo hA_le_U₁); rwa [Real.log_rpow hNpos] at h
  have hlogU₁_pos : 0 < Real.log (U₁ : ℝ) := lt_of_lt_of_le (by positivity) hlogU₁_ge
  have hlogU₂_le : Real.log (U₂ : ℝ) ≤ (1 + γ) * Real.log (U₁ : ℝ) := by
    have h := Real.log_le_log hU₂_pos (le_trans (Nat.floor_le hB_nn) (le_trans hB_hi (Real.rpow_le_rpow hApos.le hA_le_U₁ (by linarith))))
    rwa [Real.log_rpow hU₁_pos] at h
  have hdiv_pos : 0 < Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ) :=
    div_pos (lt_of_lt_of_le hlogU₁_pos (Real.log_le_log hU₁_pos (by exact_mod_cast hU₁_le_U₂))) hlogU₁_pos
  have hlog_rat : Real.log (Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ)) ≤ γ := by
    linarith [Real.log_le_sub_one_of_pos hdiv_pos, (div_le_iff₀ hlogU₁_pos).mpr hlogU₂_le]
  have hinv_le : 1 / Real.log (U₁ : ℝ) ≤ 1 / (2 * α * Real.log (N : ℝ)) := one_div_le_one_div_of_le (by positivity) hlogU₁_ge
  calc ∑ p ∈ Sq, (6 / (p : ℝ))
      ≤ ∑ p ∈ (Finset.Icc U₁ U₂).filter Nat.Prime, (6 / (p : ℝ)) := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = 6 * ∑ p ∈ (Finset.Icc U₁ U₂).filter Nat.Prime, ((1 : ℝ) / (p : ℝ)) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 6 * (8 * (Real.log (Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ)) + 1 / Real.log (U₁ : ℝ))) := mul_le_mul_of_nonneg_left (sum_inv_prime_Icc_le hU₁2 hU₁_le_U₂) (by norm_num)
    _ ≤ 48 * (γ + 1 / (2 * α * Real.log (N : ℝ))) := by linarith

/-- Pair-collision `buchstabW6` bound across a monotone power-interval grid `P : ℕ → ℝ` (`j < J`). -/
lemma sum_buchstabW6_grid_pair_le {N z₀ P_hi J : ℕ} {α γ : ℝ} {P : ℕ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hγ0 : 0 < γ)
    (hN2 : 2 ≤ N) (hz₀2 : 2 ≤ z₀)
    (hz₀_lo : (N : ℝ) ^ (2 * α) ≤ (z₀ : ℝ)) (hz₀_e : Real.exp 1 ≤ (z₀ : ℝ))
    (hPhi : (P_hi : ℝ) ≤ (N : ℝ) ^ (4 : ℝ))
    (hP_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → P j₁ ≤ P j₂)
    (hP_lo : ∀ j < J, (N : ℝ) ^ (2 * α) ≤ P j)
    (hP_step : ∀ j < J, P (j + 1) ≤ (P j) ^ (1 + γ))
    {Dset : Finset ℕ}
    (hD : ∀ d ∈ Dset, d ∈ primeProdSet 2 z₀ P_hi ∧
      ∃ j < J, P j < (d.minFac : ℝ) ∧ ((d / d.minFac : ℕ) : ℝ) ≤ P (j + 1)) :
    ∑ d ∈ Dset, buchstabW6 d ≤
      (48 * Real.log (2 / α) + 48) * (48 * (γ + 1 / (2 * α * Real.log (N : ℝ)))) := by
  let Q : ℕ → Finset ℕ := fun j =>
    ((Finset.Icc z₀ P_hi).filter Nat.Prime).filter (fun p : ℕ => P j < (p : ℝ) ∧ (p : ℝ) ≤ P (j + 1))
  set B_step : ℝ := 48 * (γ + 1 / (2 * α * Real.log (N : ℝ)))
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hB_nn : 0 ≤ B_step := by dsimp only [B_step]; positivity
  let f : ℕ → ℕ × ℕ := fun d => (d.minFac, d / d.minFac)
  have hD_decomp : ∀ d ∈ Dset, buchstabW6 d = (6 / ((f d).1 : ℝ)) * (6 / ((f d).2 : ℝ)) ∧
      f d ∈ (Finset.range J).biUnion (fun j => Q j ×ˢ Q j) := by
    intro d hd
    obtain ⟨hdP, j, hjJ, hlo, hhi⟩ := hD d hd
    have ⟨hd1, _, hsqf, hcard, hpf⟩ := mem_primeProdSet_iff.mp hdP
    have ⟨hp_pr, _, hp_z0, hp_hi⟩ := minFac_mem_of_mem_primeProdSet (by norm_num) hdP
    set p := d.minFac
    set q := d / p
    have hd_eq : d = p * q := (Nat.mul_div_cancel' (Nat.minFac_dvd d)).symm
    have hcop : Nat.Coprime p q := (Nat.Prime.coprime_iff_not_dvd hp_pr).mpr fun hqp => by
      rcases hqp with ⟨k, hk⟩
      exact hp_pr.not_isUnit (hsqf p ⟨k, by rw [hd_eq, hk]; ring⟩)
    have hne_pq : p ≠ q := fun he => hp_pr.not_isUnit (hsqf p ⟨1, by rw [hd_eq, he]; ring⟩)
    have hq_pr : q.Prime := by
      have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.minFac_dvd d)) hp_pr.pos
      have hq_ne1 : q ≠ 1 := by
        intro h1; rw [h1, mul_one] at hd_eq; rw [hd_eq, hp_pr.primeFactors, Finset.card_singleton] at hcard; omega
      have hpf_eq : d.primeFactors = insert p q.primeFactors := by
        rw [hd_eq, Nat.primeFactors_mul hp_pr.ne_zero (by omega), hp_pr.primeFactors]; ext x; simp
      have hp_not_q : p ∉ q.primeFactors := fun h =>
        (Nat.Prime.coprime_iff_not_dvd hp_pr).mp hcop (Nat.dvd_of_mem_primeFactors h)
      have hcard_q : q.primeFactors.card = 1 := by
        rw [hpf_eq, Finset.card_insert_of_notMem hp_not_q] at hcard; omega
      obtain ⟨r, hr_eq⟩ := Finset.card_eq_one.mp hcard_q
      have hr_mem : r ∈ q.primeFactors := hr_eq ▸ Finset.mem_singleton_self r
      have hsq_q : Squarefree q := hsqf.squarefree_of_dvd ⟨p, by rw [hd_eq, mul_comm]⟩
      have hqr : q = r := by
        have := Nat.prod_primeFactors_of_squarefree hsq_q
        rw [hr_eq, Finset.prod_singleton] at this; exact this.symm
      rw [hqr]; exact Nat.prime_of_mem_primeFactors hr_mem
    have hq_mem : q ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hq_pr, ⟨p, by linarith⟩, by omega⟩
    have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq_pr.two_le ⟨p, by linarith⟩
    have hpQ : p ∈ Q j := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_z0, hp_hi⟩, hp_pr⟩,
      hlo, le_trans (by exact_mod_cast hp_le_q) hhi⟩
    have hqQ : q ∈ Q j := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hpf q hq_mem), hq_pr⟩,
      lt_of_lt_of_le hlo (by exact_mod_cast hp_le_q), hhi⟩
    refine ⟨?_, Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjJ, Finset.mem_product.mpr ⟨hpQ, hqQ⟩⟩⟩
    dsimp only [f]
    conv_lhs => rw [hd_eq]
    rw [buchstabW6_mul_prime_of_notMem hp_pr.ne_zero hq_pr (by rw [hp_pr.primeFactors]; simp [Ne.symm hne_pq])]
    unfold buchstabW6; rw [hp_pr.primeFactors, Finset.prod_singleton]
  have hf_inj : Set.InjOn f (Dset : Set ℕ) := by
    intro d₁ h₁ d₂ h₂ heq
    have h1 := Nat.mul_div_cancel' (Nat.minFac_dvd d₁)
    have h2 := Nat.mul_div_cancel' (Nat.minFac_dvd d₂)
    have hf1 : d₁.minFac = d₂.minFac := congrArg Prod.fst heq
    have hf2 : d₁ / d₁.minFac = d₂ / d₂.minFac := congrArg Prod.snd heq
    rw [← h1, hf2, hf1, h2]
  have hQ_disj : Set.PairwiseDisjoint (↑(Finset.range J) : Set ℕ) Q := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    have ⟨_, hlo₁, hhi₁⟩ := Finset.mem_filter.mp hp₁
    have ⟨_, hlo₂, hhi₂⟩ := Finset.mem_filter.mp hp₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hP_mono (j₁ + 1) j₂ (by omega); linarith
    · have := hP_mono (j₂ + 1) j₁ (by omega); linarith
  have hQQ_disj : Set.PairwiseDisjoint (↑(Finset.range J) : Set ℕ) (fun j => Q j ×ˢ Q j) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨p, q⟩ h₁ h₂
    exact Finset.disjoint_left.mp (hQ_disj hj₁ hj₂ hne) (Finset.mem_product.mp h₁).1 (Finset.mem_product.mp h₂).1
  have himg_sub : Dset.image f ⊆ (Finset.range J).biUnion (fun j => Q j ×ˢ Q j) := by
    intro pq hpq
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hpq
    exact (hD_decomp d hd).2
  have hQ_sum : ∑ j ∈ Finset.range J, ∑ p ∈ Q j, (6 / (p : ℝ)) ≤ 48 * Real.log (2 / α) + 48 := by
    rw [← Finset.sum_biUnion hQ_disj]
    have hQsub : (Finset.range J).biUnion Q ⊆ (Finset.Icc z₀ P_hi).filter Nat.Prime := by
      intro p hp
      obtain ⟨j, _, hpj⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hpj).1
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hQsub fun _ _ _ => by positivity)
      (sum_six_div_prime_Icc_le hα0 hα1 hN2 hz₀2 hz₀_lo hz₀_e hPhi)
  calc ∑ d ∈ Dset, buchstabW6 d
      = ∑ d ∈ Dset, (6 / ((f d).1 : ℝ)) * (6 / ((f d).2 : ℝ)) :=
        Finset.sum_congr rfl fun d hd => (hD_decomp d hd).1
    _ = ∑ pq ∈ Dset.image f, (6 / (pq.1 : ℝ)) * (6 / (pq.2 : ℝ)) :=
        (Finset.sum_image (f := fun pq : ℕ × ℕ => (6 / (pq.1 : ℝ)) * (6 / (pq.2 : ℝ))) hf_inj).symm
    _ ≤ ∑ pq ∈ (Finset.range J).biUnion (fun j => Q j ×ˢ Q j), (6 / (pq.1 : ℝ)) * (6 / (pq.2 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
    _ = ∑ j ∈ Finset.range J, ∑ pq ∈ Q j ×ˢ Q j, (6 / (pq.1 : ℝ)) * (6 / (pq.2 : ℝ)) :=
        Finset.sum_biUnion hQQ_disj
    _ = ∑ j ∈ Finset.range J, (∑ p ∈ Q j, (6 / (p : ℝ))) * (∑ q ∈ Q j, (6 / (q : ℝ))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ j ∈ Finset.range J, (∑ p ∈ Q j, (6 / (p : ℝ))) * B_step :=
        Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_left
            (sum_six_div_prime_Ioc_rpow_le hα0 hγ0 hN2 hz₀2 (hP_lo j (Finset.mem_range.mp hj))
              (hP_step j (Finset.mem_range.mp hj)))
            (Finset.sum_nonneg fun _ _ => by positivity)
    _ = (∑ j ∈ Finset.range J, ∑ p ∈ Q j, (6 / (p : ℝ))) * B_step := (Finset.sum_mul _ _ _).symm
    _ ≤ (48 * Real.log (2 / α) + 48) * B_step := mul_le_mul_of_nonneg_right hQ_sum hB_nn

/-- Cutpoint dyadic strip `buchstabW6` bound for `d ∈ primeProdSet r z₀ P_hi` (`r ≥ 1`). -/
lemma sum_buchstabW6_minFac_band_le {N z₀ P_hi r : ℕ} {α A B K : ℝ}
    (hr : 1 ≤ r) (hα0 : 0 < α) (hα1 : α ≤ 1) (hN2 : 2 ≤ N) (hz₀2 : 2 ≤ z₀)
    (hz₀_lo : (N : ℝ) ^ (2 * α) ≤ (z₀ : ℝ)) (hz₀_e : Real.exp 1 ≤ (z₀ : ℝ))
    (hPhi : (P_hi : ℝ) ≤ (N : ℝ) ^ (4 : ℝ)) (hA0 : 0 < A) (hK1 : 1 ≤ K) (hBK : B ≤ K * A) :
    ∑ d ∈ (primeProdSet r z₀ P_hi).filter (fun d : ℕ => A < (d.minFac : ℝ) ∧ (d.minFac : ℝ) ≤ B), buchstabW6 d ≤
      (Real.exp 48 * (2 / α) ^ (48 : ℕ)) * (24 * (Real.log K + 1) / (α * Real.log (N : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  set Q := ((Finset.Icc z₀ P_hi).filter Nat.Prime).filter (fun p : ℕ => A < (p : ℝ) ∧ (p : ℝ) ≤ B)
  set U := primeProdSet (r - 1) z₀ P_hi
  have hQ_bd : ∑ p ∈ Q, (6 / (p : ℝ)) ≤ 24 * (Real.log K + 1) / (α * Real.log (N : ℝ)) := by
    have hlogz_lo : 2 * α * Real.log (N : ℝ) ≤ Real.log (z₀ : ℝ) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hNpos _) hz₀_lo; rwa [Real.log_rpow hNpos] at h
    by_cases hQ : Q = ∅
    · rw [hQ, Finset.sum_empty]; have := Real.log_nonneg hK1; positivity
    obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.mpr hQ
    have ⟨hp₀_1, hp₀_lo, hp₀_hi⟩ := Finset.mem_filter.mp hp₀
    have hB_nn : 0 ≤ B := le_trans hA0.le (le_trans hp₀_lo.le hp₀_hi)
    set U₁ : ℕ := max z₀ (⌊A⌋₊ + 1); set U₂ : ℕ := ⌊B⌋₊
    have hU₁2 : 2 ≤ U₁ := le_trans hz₀2 (le_max_left _ _)
    have hU₁_le_U₂ : U₁ ≤ U₂ := le_trans (max_le (Finset.mem_Icc.mp (Finset.mem_filter.mp hp₀_1).1).1
      ((Nat.floor_lt hA0.le).mpr hp₀_lo)) ((Nat.le_floor_iff hB_nn).mpr hp₀_hi)
    have hsubQ : Q ⊆ (Finset.Icc U₁ U₂).filter Nat.Prime := fun p hp => by
      have ⟨hp1, hlo, hhi⟩ := Finset.mem_filter.mp hp; have ⟨hpIcc, hpr⟩ := Finset.mem_filter.mp hp1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨max_le (Finset.mem_Icc.mp hpIcc).1 ((Nat.floor_lt hA0.le).mpr hlo),
        (Nat.le_floor_iff hB_nn).mpr hhi⟩, hpr⟩
    have hA_le_U₁ : A ≤ (U₁ : ℝ) := by
      have h2 : ((⌊A⌋₊ + 1 : ℕ) : ℝ) ≤ (U₁ : ℝ) := by exact_mod_cast le_max_right z₀ (⌊A⌋₊ + 1)
      push_cast at h2; linarith [Nat.lt_floor_add_one A]
    have hU₁_pos : (0 : ℝ) < (U₁ : ℝ) := lt_of_lt_of_le hA0 hA_le_U₁
    have hU₂_pos : (0 : ℝ) < (U₂ : ℝ) := lt_of_lt_of_le hU₁_pos (by exact_mod_cast hU₁_le_U₂)
    have hlogU₁_ge : 2 * α * Real.log (N : ℝ) ≤ Real.log (U₁ : ℝ) :=
      le_trans hlogz_lo (Real.log_le_log (by positivity) (by exact_mod_cast le_max_left z₀ _))
    have hlogU₁_pos : 0 < Real.log (U₁ : ℝ) := lt_of_lt_of_le (by positivity) hlogU₁_ge
    have hlogU₂_le : Real.log (U₂ : ℝ) ≤ Real.log K + Real.log (U₁ : ℝ) := by
      have h := Real.log_le_log hU₂_pos (le_trans (Nat.floor_le hB_nn) (le_trans hBK (mul_le_mul_of_nonneg_left hA_le_U₁ (by linarith))))
      rwa [Real.log_mul (by linarith) hU₁_pos.ne'] at h
    have hdiv_le : Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ) ≤ 1 + Real.log K / Real.log (U₁ : ℝ) := by
      rw [div_le_iff₀ hlogU₁_pos]; linarith [show (1 + Real.log K / Real.log (U₁ : ℝ)) * Real.log (U₁ : ℝ) = Real.log (U₁ : ℝ) + Real.log K by field_simp [hlogU₁_pos.ne']]
    have hdiv_pos : 0 < Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ) :=
      div_pos (lt_of_lt_of_le hlogU₁_pos (Real.log_le_log hU₁_pos (by exact_mod_cast hU₁_le_U₂))) hlogU₁_pos
    have hlog_rat : Real.log (Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ)) ≤ Real.log K / (2 * α * Real.log (N : ℝ)) :=
      le_trans (Real.log_le_sub_one_of_pos hdiv_pos) (le_trans (by linarith) (div_le_div_of_nonneg_left (Real.log_nonneg hK1) (by positivity) hlogU₁_ge))
    have hinv_le : 1 / Real.log (U₁ : ℝ) ≤ 1 / (2 * α * Real.log (N : ℝ)) := one_div_le_one_div_of_le (by positivity) hlogU₁_ge
    calc ∑ p ∈ Q, (6 / (p : ℝ))
        ≤ ∑ p ∈ (Finset.Icc U₁ U₂).filter Nat.Prime, (6 / (p : ℝ)) := Finset.sum_le_sum_of_subset_of_nonneg hsubQ fun _ _ _ => by positivity
      _ = 6 * ∑ p ∈ (Finset.Icc U₁ U₂).filter Nat.Prime, ((1 : ℝ) / (p : ℝ)) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 6 * (8 * (Real.log (Real.log (U₂ : ℝ) / Real.log (U₁ : ℝ)) + 1 / Real.log (U₁ : ℝ))) := mul_le_mul_of_nonneg_left (sum_inv_prime_Icc_le hU₁2 hU₁_le_U₂) (by norm_num)
      _ ≤ 6 * (8 * (Real.log K / (2 * α * Real.log (N : ℝ)) + 1 / (2 * α * Real.log (N : ℝ)))) := by linarith
      _ = 24 * (Real.log K + 1) / (α * Real.log (N : ℝ)) := by field_simp [hα0.ne', hlogN_pos.ne']; ring
  have hsub : (primeProdSet r z₀ P_hi).filter (fun d : ℕ => A < (d.minFac : ℝ) ∧ (d.minFac : ℝ) ≤ B) ⊆
      ((U ×ˢ Q).filter (fun up => Nat.Coprime up.1 up.2)).image (fun up => up.1 * up.2) := by
    intro d hd; have ⟨hdP, hlo, hhi⟩ := Finset.mem_filter.mp hd
    have ⟨hd1, _, hsqf, hcard, hpf⟩ := mem_primeProdSet_iff.mp hdP
    have ⟨hp_pr, _, hp_z0, hp_hi⟩ := minFac_mem_of_mem_primeProdSet hr hdP
    set p := d.minFac; set u := d / p
    have hd_eq : d = u * p := (Nat.div_mul_cancel (Nat.minFac_dvd d)).symm
    have hu1 : 1 ≤ u := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.minFac_dvd d)) hp_pr.pos
    have hcop : Nat.Coprime u p := ((Nat.Prime.coprime_iff_not_dvd hp_pr).mpr fun ⟨k, hk⟩ =>
      hp_pr.not_isUnit (hsqf p ⟨k, by rw [hd_eq, hk]; ring⟩)).symm
    have hu_sqf : Squarefree u := hsqf.squarefree_of_dvd ⟨p, hd_eq⟩
    have hpf_eq : d.primeFactors = insert p u.primeFactors := by
      rw [hd_eq, Nat.primeFactors_mul (by omega) hp_pr.ne_zero, hp_pr.primeFactors]; ext x; simp
    have hu_card : u.primeFactors.card = r - 1 := by
      have hp_not : p ∉ u.primeFactors := fun h => (Nat.Prime.coprime_iff_not_dvd hp_pr).mp hcop.symm (Nat.dvd_of_mem_primeFactors h)
      rw [hpf_eq, Finset.card_insert_of_notMem hp_not] at hcard; omega
    have hu_pf : ∀ q ∈ u.primeFactors, z₀ ≤ q ∧ q ≤ P_hi := fun q hq => hpf q (hpf_eq ▸ Finset.mem_insert_of_mem hq)
    have hu_le : u ≤ P_hi ^ (r - 1) := by
      calc u = ∏ q ∈ u.primeFactors, q := (Nat.prod_primeFactors_of_squarefree hu_sqf).symm
        _ ≤ ∏ _q ∈ u.primeFactors, P_hi := Finset.prod_le_prod fun q hq => (hu_pf q hq).2
        _ = P_hi ^ (r - 1) := by rw [Finset.prod_const, hu_card]
    exact Finset.mem_image.mpr ⟨(u, p), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨mem_primeProdSet_iff.mpr ⟨hu1, hu_le, hu_sqf, hu_card, hu_pf⟩,
       Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_z0, hp_hi⟩, hp_pr⟩, hlo, hhi⟩⟩, hcop⟩, hd_eq.symm⟩
  have hpt : ∀ up ∈ (U ×ˢ Q).filter (fun up => Nat.Coprime up.1 up.2), buchstabW6 (up.1 * up.2) = buchstabW6 up.1 * (6 / (up.2 : ℝ)) := by
    rintro ⟨u, p⟩ hup; have ⟨hprod, hcop⟩ := Finset.mem_filter.mp hup; have ⟨hu, hp⟩ := Finset.mem_product.mp hprod
    have hp_pr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    exact buchstabW6_mul_prime_of_notMem (by have := (mem_primeProdSet_iff.mp hu).1; omega) hp_pr
      fun h => (Nat.Prime.coprime_iff_not_dvd hp_pr).mp hcop.symm (Nat.dvd_of_mem_primeFactors h)
  calc ∑ d ∈ (primeProdSet r z₀ P_hi).filter (fun d : ℕ => A < (d.minFac : ℝ) ∧ (d.minFac : ℝ) ≤ B), buchstabW6 d
      ≤ ∑ d ∈ ((U ×ˢ Q).filter (fun up => Nat.Coprime up.1 up.2)).image (fun up => up.1 * up.2), buchstabW6 d :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => buchstabW6_nonneg _
    _ ≤ ∑ up ∈ (U ×ˢ Q).filter (fun up => Nat.Coprime up.1 up.2), buchstabW6 (up.1 * up.2) :=
        Finset.sum_image_le_of_nonneg fun _ _ => buchstabW6_nonneg _
    _ = ∑ up ∈ (U ×ˢ Q).filter (fun up => Nat.Coprime up.1 up.2), buchstabW6 up.1 * (6 / (up.2 : ℝ)) := Finset.sum_congr rfl hpt
    _ ≤ ∑ up ∈ U ×ˢ Q, buchstabW6 up.1 * (6 / (up.2 : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => mul_nonneg (buchstabW6_nonneg _) (by positivity)
    _ = (∑ u ∈ U, buchstabW6 u) * (∑ p ∈ Q, (6 / (p : ℝ))) := by
        rw [Finset.sum_product, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
    _ ≤ (Real.exp 48 * (2 / α) ^ (48 : ℕ)) * (24 * (Real.log K + 1) / (α * Real.log (N : ℝ))) :=
        mul_le_mul (sum_buchstabW6_primeProdSet_le (s := r - 1) hα0 hα1 hN2 hz₀2 hz₀_lo hz₀_e hPhi) hQ_bd
          (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

lemma multi_brun_strip_ab_buchstabW6 {C_strip C_rem θ α : ℝ} {N Y : ℕ}
    (hCstrip_pos : 0 < C_strip) (hα0 : 0 < α) (hN16 : 16 ≤ N)
    (hYz₀ : Y + 6 ≤ ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊)
    (hSt : ∀ (Dset : Finset ℕ),
      (∀ d ∈ Dset, 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ ((8 : ℝ) / 5) ∧ Squarefree d ∧
        Nat.Coprime d (primorial Y) ∧
        ∀ p ∈ (Finset.Ico (Y + 1) ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊).filter Nat.Prime, ¬ p ∣ d) →
      (∑ d ∈ Dset,
        (harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ +
         harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊)) ≤
        (C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) *
          (∑ d ∈ Dset, (typeIDensity d + idealTypeIDensityMul d)) +
        C_rem * (N : ℝ) ^ (2 - θ))
    {Dset : Finset ℕ}
    (hD : ∀ d ∈ Dset, 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ ((8 : ℝ) / 5) ∧ Squarefree d ∧
      ∀ p ∈ d.primeFactors, ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ ≤ p) :
    (∑ d ∈ Dset,
      (harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ +
       harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊)) ≤
      (2 * C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) * (∑ d ∈ Dset, buchstabW6 d) +
      C_rem * (N : ℝ) ^ (2 - θ) := by
  set z₀ := ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hst := hSt Dset fun d hd => by
    have ⟨hd1, hd_le, hsqf, hpf⟩ := hD d hd
    refine ⟨hd1, hd_le, hsqf, ?_, fun p hp hpd => by
      have ⟨hpIco, hp_pr⟩ := Finset.mem_filter.mp hp
      have := hpf p (Nat.mem_primeFactors.mpr ⟨hp_pr, hpd, by omega⟩); have := (Finset.mem_Ico.mp hpIco).2; omega⟩
    rw [← Nat.prod_primeFactors_of_squarefree hsqf]
    refine Nat.coprime_prod_left_iff.mpr fun p hp => (Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors hp)).mpr fun hdvd => ?_
    obtain ⟨q, hq_mem, hpq⟩ := prime_dvd_finset_prod (Nat.prime_of_mem_primeFactors hp) hdvd
    have := (Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) (Finset.mem_filter.mp hq_mem).2).mp hpq
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_mem).1).2; have := hpf p hp; omega
  have hdens : ∑ d ∈ Dset, (typeIDensity d + idealTypeIDensityMul d) ≤ 2 * ∑ d ∈ Dset, buchstabW6 d := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => by
      have ⟨_, _, hsqf, hpf⟩ := hD d hd
      linarith [typeIDensity_le_buchstabW6 hsqf, idealTypeIDensityMul_le_buchstabW6 fun p hp => by have := hpf p hp; omega]
  have hmul := mul_le_mul_of_nonneg_left hdens (show 0 ≤ (C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) by positivity)
  linarith [show (C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) * (2 * ∑ d ∈ Dset, buchstabW6 d) =
    (2 * C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) * ∑ d ∈ Dset, buchstabW6 d by ring]

lemma sum_dyadic_partition {S : Finset ℕ} {A : ℝ} (hA : 0 < A) (T : ℕ) (f : ℕ → ℝ) :
    ∑ d ∈ S.filter (fun d : ℕ => A < (d : ℝ) ∧ (d : ℝ) ≤ A * (2 : ℝ) ^ T), f d =
      ∑ t ∈ Finset.range T,
        ∑ d ∈ S.filter (fun d : ℕ => A * (2 : ℝ) ^ t < (d : ℝ) ∧ (d : ℝ) ≤ 2 * (A * (2 : ℝ) ^ t)), f d := by
  induction T with
  | zero =>
    simp only [pow_zero, mul_one, Finset.range_zero, Finset.sum_empty]
    have hemp : S.filter (fun d : ℕ => A < (d : ℝ) ∧ (d : ℝ) ≤ A) = ∅ := by
      ext d; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]; rintro ⟨_, h1, h2⟩; linarith
    rw [hemp, Finset.sum_empty]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, show A * (2 : ℝ) ^ (k + 1) = 2 * (A * (2 : ℝ) ^ k) by rw [pow_succ]; ring]
    set S_all := S.filter (fun d : ℕ => A < (d : ℝ) ∧ (d : ℝ) ≤ 2 * (A * (2 : ℝ) ^ k))
    rw [← Finset.sum_filter_add_sum_filter_not S_all (fun d : ℕ => (d : ℝ) ≤ A * (2 : ℝ) ^ k)]
    congr 1
    · congr 1; ext d; simp only [S_all, Finset.mem_filter]; have : 0 ≤ A * (2 : ℝ) ^ k := by positivity
      exact ⟨fun ⟨⟨hd, h1, _⟩, h3⟩ => ⟨hd, h1, h3⟩, fun ⟨hd, h1, h3⟩ => ⟨⟨hd, h1, by linarith⟩, h3⟩⟩
    · congr 1; ext d; simp only [S_all, Finset.mem_filter, not_le]
      have hge : A ≤ A * (2 : ℝ) ^ k := by nlinarith [one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := k)]
      exact ⟨fun ⟨⟨hd, _, h2⟩, h3⟩ => ⟨hd, h3, h2⟩, fun ⟨hd, h3, h2⟩ => ⟨⟨hd, lt_of_le_of_lt hge h3, h2⟩, h3⟩⟩

lemma sum_primeProdSet_two_minFac_le {a b c : ℕ} (hab : a ≤ b + 1) (_hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ d ∈ (primeProdSet 2 a c).filter (fun d => d.minFac ≤ b), f d =
      (∑ d ∈ primeProdSet 2 a c, f d) - (∑ d ∈ primeProdSet 2 (b + 1) c, f d) := by
  rw [← Finset.sum_filter_add_sum_filter_not (primeProdSet 2 a c) (fun d => d.minFac ≤ b) f]
  have heq : (primeProdSet 2 a c).filter (fun d => ¬ d.minFac ≤ b) = primeProdSet 2 (b + 1) c := by
    ext d; simp only [Finset.mem_filter, mem_primeProdSet_iff, not_le]
    refine ⟨fun ⟨⟨hd1, hdle, hsq, hcard, hpf⟩, hgt⟩ => ⟨hd1, hdle, hsq, hcard, fun p hp =>
        ⟨by have := Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hp).two_le (Nat.dvd_of_mem_primeFactors hp); omega, (hpf p hp).2⟩⟩,
      fun ⟨hd1, hdle, hsq, hcard, hpf⟩ => ?_⟩
    have ⟨_, _, hmf_ge, _⟩ := minFac_mem_of_mem_primeProdSet (by norm_num) (mem_primeProdSet_iff.mpr ⟨hd1, hdle, hsq, hcard, hpf⟩)
    exact ⟨⟨hd1, hdle, hsq, hcard, fun p hp => ⟨le_trans hab (hpf p hp).1, (hpf p hp).2⟩⟩, by omega⟩
  rw [heq]; ring

/-- Dyadic partition of `[A, B]` (`0 < A ≤ B`): returns `T = ⌊log(B/A)/log 2⌋₊` such that
    `A * 2^T ≤ B < A * 2^(T + 1)` and `(T : ℝ) ≤ 6 * log N` when `1 ≤ A` and `B ≤ 3 * N^3` (`16 ≤ N`). -/
lemma dyadic_slice_count_props {A B : ℝ} (hA : 0 < A) (hAB : A ≤ B) :
    let T : ℕ := ⌊Real.log (B / A) / Real.log 2⌋₊
    A * (2 : ℝ) ^ T ≤ B ∧ B < A * (2 : ℝ) ^ (T + 1) ∧
    (∀ t < T, A ≤ A * (2 : ℝ) ^ t ∧ 2 * (A * (2 : ℝ) ^ t) ≤ B) := by
  intro T
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBA_ge1 : 1 ≤ B / A := (one_le_div hA).mpr hAB
  have hlogBA_nn : 0 ≤ Real.log (B / A) := Real.log_nonneg hBA_ge1
  have hT_le : (T : ℝ) ≤ Real.log (B / A) / Real.log 2 := Nat.floor_le (div_nonneg hlogBA_nn hlog2_pos.le)
  have hT_gt : Real.log (B / A) / Real.log 2 < (T : ℝ) + 1 := Nat.lt_floor_add_one _
  have h1 : A * (2 : ℝ) ^ T ≤ B := by
    have hlog_le : (T : ℝ) * Real.log 2 ≤ Real.log (B / A) := (le_div_iff₀ hlog2_pos).mp hT_le
    have hexp := Real.exp_le_exp.mpr hlog_le
    rw [Real.exp_log (div_pos (lt_of_lt_of_le hA hAB) hA), Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
    exact (le_div_iff₀ hA).mp hexp |> fun h => by linarith
  have h2 : B < A * (2 : ℝ) ^ (T + 1) := by
    have hlog_lt : Real.log (B / A) < ((T + 1 : ℕ) : ℝ) * Real.log 2 := by
      push_cast; exact (div_lt_iff₀ hlog2_pos).mp hT_gt
    have hexp := Real.exp_lt_exp.mpr hlog_lt
    rw [Real.exp_log (div_pos (lt_of_lt_of_le hA hAB) hA), Real.exp_nat_mul, Real.exp_log (by norm_num)] at hexp
    have := (div_lt_iff₀ hA).mp hexp; linarith
  refine ⟨h1, h2, fun t ht => ⟨?_, ?_⟩⟩
  · have h2t : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
    nlinarith
  · have hpow : (2 : ℝ) ^ (t + 1) ≤ (2 : ℝ) ^ T :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc 2 * (A * (2 : ℝ) ^ t) = A * (2 : ℝ) ^ (t + 1) := by rw [pow_succ]; ring
      _ ≤ A * (2 : ℝ) ^ T := mul_le_mul_of_nonneg_left hpow hA.le
      _ ≤ B := h1

lemma dyadic_slice_count_le_log {N : ℕ} {A B : ℝ} (hN16 : 16 ≤ N) (hA1 : 1 ≤ A)
    (hAB : A ≤ B) (hBX : B ≤ ((3 * N ^ 3 : ℕ) : ℝ)) :
    ((⌊Real.log (B / A) / Real.log 2⌋₊ : ℕ) : ℝ) ≤ 8 * Real.log (N : ℝ) := by
  have hApos : 0 < A := by linarith
  have hBpos : 0 < B := by linarith
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hBA_le : B / A ≤ (N : ℝ) ^ (4 : ℕ) := by
    have hX_le : ((3 * N ^ 3 : ℕ) : ℝ) ≤ (N : ℝ) ^ (4 : ℕ) := by
      push_cast; have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
      nlinarith [pow_nonneg hNpos.le 3]
    calc B / A ≤ B := div_le_self hBpos.le hA1
      _ ≤ (N : ℝ) ^ (4 : ℕ) := le_trans hBX hX_le
  have hlog_le : Real.log (B / A) ≤ 4 * Real.log (N : ℝ) := by
    have h := Real.log_le_log (div_pos hBpos hApos) hBA_le
    rw [Real.log_pow] at h; simpa using h
  have hfl : ((⌊Real.log (B / A) / Real.log 2⌋₊ : ℕ) : ℝ) ≤ Real.log (B / A) / Real.log 2 :=
    Nat.floor_le (div_nonneg (Real.log_nonneg ((one_le_div hApos).mpr hAB)) hlog2_pos.le)
  calc ((⌊Real.log (B / A) / Real.log 2⌋₊ : ℕ) : ℝ)
      ≤ Real.log (B / A) / Real.log 2 := hfl
    _ ≤ (4 * Real.log (N : ℝ)) / ((1 : ℝ) / 2) :=
        div_le_div₀ (by positivity) hlog_le (by norm_num) hlog2_ge
    _ = 8 * Real.log (N : ℝ) := by ring

/-! ## Section 4: Bundled Geometric Thresholds, Dyadic Swap & Excision Wrappers -/

structure BridgeGeom (N Y : ℕ) (α τ δ : ℝ) : Prop where
  hN16 : 16 ≤ N
  hX1 : 1 ≤ ((3 * N ^ 3 : ℕ) : ℝ)
  hX_N4 : ((3 * N ^ 3 : ℕ) : ℝ) ≤ (N : ℝ) ^ (4 : ℝ)
  hz₀_lo : (N : ℝ) ^ (2 * α) ≤ (⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ : ℝ)
  hz₀_e : Real.exp 1 ≤ (⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ : ℝ)
  hYz₀ : Y + 6 ≤ ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊
  hz₀_sub_half : (N : ℝ) ^ (2 * α) ≤ (⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ : ℝ) - 1 / 2
  hz₀_sub_rpow : ((3 * N ^ 3 : ℕ) : ℝ) ^ (α - δ) ≤ (⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ : ℝ) - 1 / 2
  hz₀m1_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (2 * α) ≤ ((⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ - 1 : ℕ) : ℝ)
  hXhalf_N85 : ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((8 : ℝ) / 5)
  hztop_N4 : ((buchstabZTop N - 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (4 : ℝ)
  hztop_ge_half : ((3 * N ^ 3 : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - τ) ≤ ((buchstabZTop N - 1 : ℕ) : ℝ)
  hzStar_lt : ∀ {D : ℝ}, 1 ≤ D → D ≤ ((3 * N ^ 3 : ℕ) : ℝ) →
    zStar D < ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊
  hlog4_le : 4 * (Real.log ((3 * N ^ 3 : ℕ) : ℝ)) ^ (4 : ℕ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ (τ / 2)
  hXδ_ge8 : 8 ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ δ
  hXτ2_ge8 : 8 ≤ ((3 * N ^ 3 : ℕ) : ℝ) ^ (τ / 2)

lemma exists_bridge_geom {α τ δ : ℝ} (hα0 : 0 < α) (_hα_le : α ≤ 1 / 12000)
    (hτ0 : 0 < τ) (_hτ_60 : τ ≤ 1 / 60) (hδ0 : 0 < δ) (hδ_le : δ ≤ α / 4)
    {Y : ℕ} (_hY24 : 24 ≤ Y) :
    ∃ N₀ : ℕ, 16 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → BridgeGeom N Y α τ δ := by
  obtain ⟨N_zs, _, hNzs⟩ := bridge_eventually_zStar_lt_z0 hα0
  obtain ⟨N_l4, _, hNl4⟩ := bridge_eventually_log_four_le_rpow (c := τ / 4) (by positivity)
  set N_exp : ℕ := max (⌈Real.exp (4 / α)⌉₊ + 1) (⌈((Y + 6 : ℕ) : ℝ) ^ (1 / (2 * α))⌉₊ + 1)
  set N_pow : ℕ := max (max (⌈(8 : ℝ) ^ (1 / δ)⌉₊ + 1) (⌈(8 : ℝ) ^ (2 / τ)⌉₊ + 1))
    (max (⌈(3 : ℝ) ^ (20 : ℝ)⌉₊ + 1) (⌈(4 : ℝ) ^ (4 / τ)⌉₊ + 1))
  set N₀ : ℕ := max (max (max N_zs N_l4) (max N_exp N_pow)) 16
  refine ⟨N₀, le_max_right _ _, fun N hN => ?_⟩
  set X_R : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
  set z₀ : ℕ := ⌊X_R ^ α⌋₊
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hN_zs : N_zs ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN))
  have hN_l4 : N_l4 ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN))
  have hN_exp : N_exp ≤ N := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN))
  have hN_pow : N_pow ≤ N := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN))
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
  have hX1 : 1 ≤ X_R := by
    dsimp only [X_R]; exact_mod_cast (show 1 ≤ 3 * N ^ 3 by have : 1 ≤ N ^ 3 := one_le_pow₀ (by omega); omega)
  have hXpos : 0 < X_R := by linarith
  have hX_ge_N : (N : ℝ) ≤ X_R := by
    dsimp only [X_R]; exact_mod_cast (show N ≤ 3 * N ^ 3 by have : 1 ≤ N ^ 2 := one_le_pow₀ (by omega); nlinarith)
  have hrpow_N : ∀ (c e : ℝ), 0 < c → 0 < e → ⌈c ^ (1 / e)⌉₊ + 1 ≤ N → c ≤ (N : ℝ) ^ e := fun c e hc he hle => by
    have h1 : c ^ (1 / e) ≤ (N : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hle)
    calc c = (c ^ (1 / e)) ^ e := by rw [← Real.rpow_mul hc.le, one_div_mul_cancel he.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ e := Real.rpow_le_rpow (by positivity) h1 he.le
  have hX_N4 : X_R ≤ (N : ℝ) ^ (4 : ℝ) := by
    dsimp only [X_R]; push_cast; rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
    nlinarith [pow_nonneg hNpos.le 3]
  have hN_α_ge : Real.exp 4 ≤ (N : ℝ) ^ α := by
    have h1 : Real.exp (4 / α) ≤ (N : ℝ) := le_trans (Nat.le_ceil _)
      (by exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) hN_exp))
    calc Real.exp 4 = (Real.exp (4 / α)) ^ α := by rw [← Real.exp_mul]; congr 1; field_simp [hα0.ne']
      _ ≤ (N : ℝ) ^ α := Real.rpow_le_rpow (Real.exp_pos _).le h1 hα0.le
  have he4_ge : (4 : ℝ) ≤ Real.exp 4 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (Real.exp 1) ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_le_exp.mpr (show (2 : ℝ) ≤ 4 by norm_num)]
  have hN3_le_X : (N : ℝ) ^ (3 * α) ≤ X_R ^ α := by
    have h1 : (N : ℝ) ^ (3 : ℝ) ≤ X_R := by
      dsimp only [X_R]; rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast (show N ^ 3 ≤ 3 * N ^ 3 by omega)
    calc (N : ℝ) ^ (3 * α) = ((N : ℝ) ^ (3 : ℝ)) ^ α := by rw [← Real.rpow_mul hNpos.le]
      _ ≤ X_R ^ α := Real.rpow_le_rpow (by positivity) h1 hα0.le
  have hfl : X_R ^ α - 1 < (z₀ : ℝ) := by linarith [Nat.lt_floor_add_one (X_R ^ α)]
  have hN2α_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (2 * α) := Real.one_le_rpow hNge1 (by positivity)
  have hprod3 : (N : ℝ) ^ (2 * α) * (N : ℝ) ^ α = (N : ℝ) ^ (3 * α) := by rw [← Real.rpow_add hNpos]; congr 1; ring
  have hz₀_sub_half : (N : ℝ) ^ (2 * α) ≤ (z₀ : ℝ) - 1 / 2 := by nlinarith
  have hz₀_lo : (N : ℝ) ^ (2 * α) ≤ (z₀ : ℝ) := by linarith
  have hz₀_e : Real.exp 1 ≤ (z₀ : ℝ) := by
    linarith [Real.exp_le_exp.mpr (show (1 : ℝ) ≤ 4 by norm_num),
      Real.rpow_le_rpow_of_exponent_le hNge1 (show α ≤ 2 * α by linarith)]
  have hYz₀ : Y + 6 ≤ z₀ := by
    exact_mod_cast le_trans (hrpow_N ((Y + 6 : ℕ) : ℝ) (2 * α) (by positivity) (by positivity)
      (le_trans (le_max_right _ _) hN_exp)) hz₀_lo
  have hXδ_ge8 : 8 ≤ X_R ^ δ :=
    le_trans (hrpow_N 8 δ (by norm_num) hδ0 (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hN_pow)))
      (Real.rpow_le_rpow hNpos.le hX_ge_N hδ0.le)
  have hXτ2_ge8 : 8 ≤ X_R ^ (τ / 2) := by
    have hle : ⌈(8 : ℝ) ^ (1 / (τ / 2))⌉₊ + 1 ≤ N := by
      rw [show (1 : ℝ) / (τ / 2) = 2 / τ by ring]
      exact le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hN_pow)
    exact le_trans (hrpow_N 8 (τ / 2) (by norm_num) (by positivity) hle) (Real.rpow_le_rpow hNpos.le hX_ge_N (by positivity))
  have hz₀_sub_rpow : X_R ^ (α - δ) ≤ (z₀ : ℝ) - 1 / 2 := by
    have hprod : X_R ^ (α - δ) * X_R ^ δ = X_R ^ α := by rw [← Real.rpow_add hXpos]; congr 1; ring
    nlinarith [Real.one_le_rpow hX1 (show 0 ≤ α - δ by linarith)]
  have hz₀m1_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (2 * α) ≤ ((z₀ - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    linarith [Real.rpow_le_rpow_of_exponent_le hNge1 (show α ≤ 2 * α by linarith)]
  have hXhalf_N85 : X_R ^ ((1 : ℝ) / 2) ≤ (N : ℝ) ^ ((8 : ℝ) / 5) := by
    have h3_le : (3 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 20) := hrpow_N 3 ((1 : ℝ) / 20) (by norm_num) (by norm_num) (by
      rw [show (1 : ℝ) / ((1 : ℝ) / 20) = (20 : ℝ) by norm_num]
      exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN_pow))
    calc X_R ^ ((1 : ℝ) / 2) = (3 : ℝ) ^ ((1 : ℝ) / 2) * ((N : ℝ) ^ (3 : ℕ)) ^ ((1 : ℝ) / 2) := by
            dsimp only [X_R]; push_cast; exact Real.mul_rpow (by norm_num) (pow_nonneg hNpos.le 3)
      _ ≤ (3 : ℝ) * (N : ℝ) ^ ((3 : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 : ℝ) / 2 ≤ 1)) (by norm_num)
      _ ≤ (N : ℝ) ^ ((1 : ℝ) / 20) * (N : ℝ) ^ ((3 : ℝ) / 2) := mul_le_mul_of_nonneg_right h3_le (by positivity)
      _ = (N : ℝ) ^ ((31 : ℝ) / 20) := by rw [← Real.rpow_add hNpos]; congr 1; norm_num
      _ ≤ (N : ℝ) ^ ((8 : ℝ) / 5) := Real.rpow_le_rpow_of_exponent_le hNge1 (by norm_num)
  have hztop_N4 : ((buchstabZTop N - 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ (4 : ℝ) := by
    have hz_le := buchstabZTop_le_two_mul_sq (show 1 ≤ N by omega)
    have h1 : ((buchstabZTop N - 1 : ℕ) : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by exact_mod_cast (show buchstabZTop N - 1 ≤ 2 * N ^ 2 by omega)
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hN2 : (2 : ℝ) ≤ (N : ℝ) ^ 2 :=
      le_trans (by norm_num : (2 : ℝ) ≤ 16) (le_trans (by exact_mod_cast hN16) (le_self_pow₀ hNge1 (by norm_num)))
    nlinarith [sq_nonneg (N : ℝ)]
  have hztop_ge_half : X_R ^ ((1 : ℝ) / 2 - τ) ≤ ((buchstabZTop N - 1 : ℕ) : ℝ) := by
    rw [show buchstabZTop N - 1 = Nat.sqrt (3 * N ^ 3) by unfold buchstabZTop; omega]
    have hsq_gt : X_R < ((Nat.sqrt (3 * N ^ 3) : ℝ) + 1) ^ 2 := by
      dsimp only [X_R]; exact_mod_cast (show 3 * N ^ 3 < (Nat.sqrt (3 * N ^ 3) + 1) ^ 2 by simpa [sq] using Nat.lt_succ_sqrt (3 * N ^ 3))
    have hxh : X_R ^ ((1 : ℝ) / 2) < (Nat.sqrt (3 * N ^ 3) : ℝ) + 1 := by
      have hsq : (X_R ^ ((1 : ℝ) / 2)) ^ 2 = X_R := by rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; norm_num
      by_contra hle; push Not at hle; linarith [pow_le_pow_left₀ (by positivity) hle 2]
    have hXτ_ge2 : 2 ≤ X_R ^ τ := by linarith [Real.rpow_le_rpow_of_exponent_le hX1 (show τ / 2 ≤ τ by linarith)]
    have hprod : X_R ^ ((1 : ℝ) / 2 - τ) * X_R ^ τ = X_R ^ ((1 : ℝ) / 2) := by rw [← Real.rpow_add hXpos]; congr 1; ring
    nlinarith [Real.one_le_rpow hX1 (show (0 : ℝ) ≤ (1 : ℝ) / 2 - τ by linarith)]
  have hlog4_le : 4 * (Real.log X_R) ^ (4 : ℕ) ≤ X_R ^ (τ / 2) := by
    have h4_le : (4 : ℝ) ≤ X_R ^ (τ / 4) := by
      have hle : ⌈(4 : ℝ) ^ (1 / (τ / 4))⌉₊ + 1 ≤ N := by
        rw [show (1 : ℝ) / (τ / 4) = 4 / τ by ring]
        exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN_pow)
      exact le_trans (hrpow_N 4 (τ / 4) (by norm_num) (by positivity) hle) (Real.rpow_le_rpow hNpos.le hX_ge_N (by positivity))
    calc 4 * (Real.log X_R) ^ (4 : ℕ) ≤ X_R ^ (τ / 4) * X_R ^ (τ / 4) :=
            mul_le_mul h4_le (hNl4 N hN_l4) (by positivity) (by positivity)
      _ = X_R ^ (τ / 2) := by rw [← Real.rpow_add hXpos]; congr 1; ring
  exact ⟨hN16, hX1, hX_N4, hz₀_lo, hz₀_e, hYz₀, hz₀_sub_half, hz₀_sub_rpow, hz₀m1_lo,
    hXhalf_N85, hztop_N4, hztop_ge_half, fun hD1 hDX => hNzs N hN_zs hD1 hDX, hlog4_le, hXδ_ge8, hXτ2_ge8⟩

/-- Generic sum-swap identity converting a `TypeIIDyadicConvDiffHyp` double sum into a
    `(d ∈ D_good, m ∈ M_set, d * m ≤ X)` double sum. -/
lemma dyadic_conv_sum_eq_swap {X : ℕ} {D : ℝ} (w : ℕ → ℝ)
    (M_set S_prev D_good : Finset ℕ)
    (hM1 : ∀ m ∈ M_set, 1 ≤ m)
    (hD_iff : ∀ d : ℕ, d ∈ D_good ↔
      1 ≤ d ∧ d ≤ X ∧ D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D ∧
      (∀ q : ℕ, q.Prime → q < zStar D → ¬ q ∣ d) ∧
      (∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ d = u * p)) :
    (∑ m ∈ M_set, ∑ d ∈ (harmanSiftSet (X / m) (zStar D)).filter (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
        w (m * d) * (if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ d = u * p then (1 : ℝ) else 0)) =
    ∑ d ∈ D_good, ∑ m ∈ M_set.filter (fun m => d * m ≤ X), w (d * m) := by
  have hinner : ∀ m ∈ M_set,
      (∑ d ∈ (harmanSiftSet (X / m) (zStar D)).filter (fun d : ℕ => D < (d : ℝ) ∧ (d : ℝ) ≤ 2 * D),
          w (m * d) * (if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ d = u * p then (1 : ℝ) else 0)) =
      ∑ d ∈ D_good.filter (fun d => d * m ≤ X), w (d * m) := by
    intro m hm
    have hm1 := hM1 m hm
    have hmul_ite : ∀ d : ℕ,
        w (m * d) * (if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ d = u * p then (1 : ℝ) else 0) =
        if ∃ u ∈ S_prev, ∃ p : ℕ, p.Prime ∧ d = u * p then w (d * m) else 0 := by
      intro d; split_ifs <;> simp [mul_comm]
    simp_rw [hmul_ite, ← Finset.sum_filter]
    congr 1; ext d
    simp only [Finset.mem_filter, mem_harmanSiftSet_iff, hD_iff]
    constructor
    · rintro ⟨⟨⟨hd1, hd_div, hrough⟩, hlo, hhi⟩, hex⟩
      have hdm : d * m ≤ X := (Nat.le_div_iff_mul_le hm1).mp hd_div
      have hdX : d ≤ X := le_trans (Nat.le_mul_of_pos_right d hm1) hdm
      exact ⟨⟨hd1, hdX, hlo, hhi, hrough, hex⟩, hdm⟩
    · rintro ⟨⟨hd1, _, hlo, hhi, hrough, hex⟩, hdm⟩
      exact ⟨⟨⟨hd1, (Nat.le_div_iff_mul_le hm1).mpr hdm, hrough⟩, hlo, hhi⟩, hex⟩
  rw [Finset.sum_congr rfl hinner]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]

/-- Reusable low-slice excision bound for ANY `Dsub ⊆ primeProdSet r z₀ (3 * N^3)`. -/
lemma abs_sum_lowSlice_of_subset_primeProdSet {N Y r : ℕ} {α C_web : ℝ}
    (hα0 : 0 < α) (hN16 : 16 ≤ N) (hCweb_pos : 0 < C_web)
    (hWeb : ∀ x : ℝ, 1 ≤ x → |(idealCount x : ℝ) - gamma0 * x| ≤ C_web * x ^ ((2 : ℝ) / 3))
    (hz₀_lo : (N : ℝ) ^ (2 * α) ≤ (⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ : ℝ))
    {Dsub : Finset ℕ} (hDsub : Dsub ⊆ primeProdSet r ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ (3 * N ^ 3))
    {M : ℕ → Finset ℕ}
    (hM : ∀ d ∈ Dsub, ∀ m ∈ M d, 1 ≤ m ∧
      ((d * m : ℕ) : ℝ) ≤ ((3 * N ^ 3 : ℕ) : ℝ) / (Real.log ((3 * N ^ 3 : ℕ) : ℝ)) ^ (4 : ℕ)) :
    |∑ d ∈ Dsub, ∑ m ∈ M d, idealDiffWeight N Y (d * m)| ≤
      (((2 ^ ⌊2 / α⌋₊ : ℕ) : ℝ) * (4 + idealMainTermConst Y * (gamma0 + C_web))) *
        ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3)) := by
  set X_R : ℝ := ((3 * N ^ 3 : ℕ) : ℝ)
  set V_lo : ℝ := X_R / (Real.log X_R) ^ (4 : ℕ)
  have hV_nn : 0 ≤ V_lo := by dsimp only [V_lo, X_R]; positivity
  have hMv_le : ⌊V_lo⌋₊ ≤ 3 * N ^ 3 := by
    have hlogX1 : 1 ≤ Real.log X_R := by
      have h1 : Real.exp 1 ≤ X_R := by
        have hN16R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
        have hXN : (N : ℝ) ≤ X_R := by
          dsimp only [X_R]; exact_mod_cast (show N ≤ 3 * N ^ 3 by have : 1 ≤ N ^ 2 := one_le_pow₀ (by omega); nlinarith)
        linarith [Real.exp_one_lt_d9]
      have h := Real.log_le_log (Real.exp_pos 1) h1; rwa [Real.log_exp] at h
    have hle : V_lo ≤ X_R := div_le_self (by dsimp only [X_R]; positivity) (one_le_pow₀ hlogX1)
    dsimp only [X_R] at hle
    exact_mod_cast le_trans (Nat.floor_le hV_nn) hle
  have htri : |∑ d ∈ Dsub, ∑ m ∈ M d, idealDiffWeight N Y (d * m)| ≤
      ∑ d ∈ Dsub, ∑ m ∈ M d, |idealDiffWeight N Y (d * m)| :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
  have hmult := sum_abs_idealDiffWeight_pairs_le_mult (N := N) (Y := Y)
    (M_mult := ((2 ^ ⌊2 / α⌋₊ : ℕ) : ℝ)) (Dset := Dsub) (T_bad := Finset.Icc 1 ⌊V_lo⌋₊) (M := M)
    (fun d hd => (mem_primeProdSet_iff.mp (hDsub hd)).1)
    (fun d hd m hm => Finset.mem_Icc.mpr ⟨Nat.mul_pos (mem_primeProdSet_iff.mp (hDsub hd)).1 (hM d hd m hm).1,
      (Nat.le_floor_iff hV_nn).mpr (hM d hd m hm).2⟩)
    (fun n hn => card_divisors_primeProdSet_z0_le hα0 (by omega) hz₀_lo hDsub
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, le_trans (Finset.mem_Icc.mp hn).2 hMv_le⟩))
  have hlow := sum_ab_lowSlice_le (Y := Y) hN16 hCweb_pos hWeb
  have hmul := mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α := ℝ) (2 ^ ⌊2 / α⌋₊))
  calc |∑ d ∈ Dsub, ∑ m ∈ M d, idealDiffWeight N Y (d * m)|
      ≤ ((2 ^ ⌊2 / α⌋₊ : ℕ) : ℝ) * ∑ n ∈ Finset.Icc 1 ⌊V_lo⌋₊, (aIdealWeight N Y n + bIdealWeight N Y n) :=
        le_trans htri hmult
    _ ≤ ((2 ^ ⌊2 / α⌋₊ : ℕ) : ℝ) * ((4 + idealMainTermConst Y * (gamma0 + C_web)) *
          ((N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ ((8 : ℝ) / 3))) := hmul
    _ = _ := by ring

/-- Reusable non-squarefree excision bound for ANY `Dsub ⊆ primeProdSet r z₀ (3 * N^3)`. -/
lemma abs_sum_nonSquarefree_of_subset_primeProdSet {N Y r : ℕ} {α C_sq : ℝ}
    (hα0 : 0 < α) (hN16 : 16 ≤ N) (hCsq_pos : 0 < C_sq)
    (hSqB : ∀ {X : ℝ} {L' : ℕ}, 1 ≤ X → 1 ≤ L' →
      (((fundDomainFinset X).filter (fun z =>
          ∃ q : ℕ, q.Prime ∧ L' < q ∧ q ^ 2 ∣ z.norm.natAbs)).card : ℝ) ≤
        C_sq * X / (L' : ℝ))
    (hz₀_lo : (N : ℝ) ^ (2 * α) ≤ (⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ : ℝ))
    (hz₀5 : 6 ≤ ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊)
    (hz₀m1_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (2 * α) ≤ ((⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ - 1 : ℕ) : ℝ))
    {Dsub : Finset ℕ} (hDsub : Dsub ⊆ primeProdSet r ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ (3 * N ^ 3))
    {M : ℕ → Finset ℕ}
    (hM : ∀ d ∈ Dsub, ∀ m ∈ M d, 1 ≤ m ∧ d * m ≤ 3 * N ^ 3 ∧
      ∃ q : ℕ, q.Prime ∧ ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ - 1 < q ∧ q ^ 2 ∣ d * m) :
    |∑ d ∈ Dsub, ∑ m ∈ M d, idealDiffWeight N Y (d * m)| ≤
      (((2 ^ ⌊2 / α⌋₊ : ℕ) : ℝ) * (2 * (12 + idealMainTermConst Y * C_sq))) * (N : ℝ) ^ (2 - 2 * α) +
      (((2 ^ ⌊2 / α⌋₊ : ℕ) : ℝ) * 150) * (N : ℝ) ^ (2 - (1 : ℝ) / 2) := by
  set z₀ : ℕ := ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊
  set L : ℕ := z₀ - 1
  set T_nsq := (Finset.Icc 1 (3 * N ^ 3)).filter (fun n => ∃ q : ℕ, q.Prime ∧ L < q ∧ q ^ 2 ∣ n)
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have htri : |∑ d ∈ Dsub, ∑ m ∈ M d, idealDiffWeight N Y (d * m)| ≤
      ∑ d ∈ Dsub, ∑ m ∈ M d, |idealDiffWeight N Y (d * m)| :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
  have hmult := sum_abs_idealDiffWeight_pairs_le_mult (N := N) (Y := Y)
    (M_mult := ((2 ^ ⌊2 / α⌋₊ : ℕ) : ℝ)) (Dset := Dsub) (T_bad := T_nsq) (M := M)
    (fun d hd => (mem_primeProdSet_iff.mp (hDsub hd)).1)
    (fun d hd m hm => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos (mem_primeProdSet_iff.mp (hDsub hd)).1 (hM d hd m hm).1, (hM d hd m hm).2.1⟩,
      (hM d hd m hm).2.2⟩)
    (fun n hn => card_divisors_primeProdSet_z0_le hα0 (by omega) hz₀_lo hDsub (Finset.mem_filter.mp hn).1)
  have hnsq := sum_ab_nonSquarefree_le (Y := Y) (L := L) hN16 (by omega) hCsq_pos hSqB
  have hMTC_nn : 0 ≤ idealMainTermConst Y := by
    have h1 := idealCompScale_mul_three_cube (show 1 ≤ 1 by omega) Y
    have h2 := idealCompScale_nonneg 1 Y
    norm_num at h1; nlinarith
  have hdiv_le : (12 + idealMainTermConst Y * C_sq) * (N : ℝ) ^ 2 / (L : ℝ) ≤
      (2 * (12 + idealMainTermConst Y * C_sq)) * (N : ℝ) ^ (2 - 2 * α) := by
    have hpow : (N : ℝ) ^ (2 - 2 * α) = (N : ℝ) ^ 2 / (N : ℝ) ^ (2 * α) := by
      rw [Real.rpow_sub hNpos, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [hpow]
    have h1 := div_le_div_of_nonneg_left
      (show 0 ≤ (12 + idealMainTermConst Y * C_sq) * (N : ℝ) ^ 2 by positivity)
      (show 0 < (1 / 2 : ℝ) * (N : ℝ) ^ (2 * α) by positivity) hz₀m1_lo
    linarith [show (12 + idealMainTermConst Y * C_sq) * (N : ℝ) ^ 2 / ((1 / 2 : ℝ) * (N : ℝ) ^ (2 * α)) =
      2 * (12 + idealMainTermConst Y * C_sq) * ((N : ℝ) ^ 2 / (N : ℝ) ^ (2 * α)) by ring]
  have h32 : (2 : ℝ) - (1 : ℝ) / 2 = (3 : ℝ) / 2 := by norm_num
  rw [h32]
  have hmul := mul_le_mul_of_nonneg_left (le_trans hnsq (add_le_add hdiv_le le_rfl))
    (Nat.cast_nonneg (α := ℝ) (2 ^ ⌊2 / α⌋₊))
  calc |∑ d ∈ Dsub, ∑ m ∈ M d, idealDiffWeight N Y (d * m)|
      ≤ ((2 ^ ⌊2 / α⌋₊ : ℕ) : ℝ) * ∑ n ∈ T_nsq, (aIdealWeight N Y n + bIdealWeight N Y n) :=
        le_trans htri hmult
    _ ≤ ((2 ^ ⌊2 / α⌋₊ : ℕ) : ℝ) * ((2 * (12 + idealMainTermConst Y * C_sq)) * (N : ℝ) ^ (2 - 2 * α) +
          150 * (N : ℝ) ^ ((3 : ℝ) / 2)) := hmul
    _ = _ := by ring

/-- Reusable `MultiBrun` bound for ANY subset of pairs `(d ∈ Dset, m ∈ M d)` with `M d ⊆ harmanSiftSet (X / d) z₀`. -/
lemma abs_sum_pairs_le_multi_brun {C_strip C_rem θ α : ℝ} {N Y : ℕ}
    (hCstrip_pos : 0 < C_strip) (hα0 : 0 < α) (hN16 : 16 ≤ N)
    (hYz₀ : Y + 6 ≤ ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊)
    (hSt : ∀ (Dset : Finset ℕ),
      (∀ d ∈ Dset, 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ ((8 : ℝ) / 5) ∧ Squarefree d ∧
        Nat.Coprime d (primorial Y) ∧
        ∀ p ∈ (Finset.Ico (Y + 1) ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊).filter Nat.Prime, ¬ p ∣ d) →
      (∑ d ∈ Dset,
        (harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ +
         harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊)) ≤
        (C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) *
          (∑ d ∈ Dset, (typeIDensity d + idealTypeIDensityMul d)) +
        C_rem * (N : ℝ) ^ (2 - θ))
    {Dset : Finset ℕ} {M : ℕ → Finset ℕ}
    (hD : ∀ d ∈ Dset, 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ ((8 : ℝ) / 5) ∧ Squarefree d ∧
      ∀ p ∈ d.primeFactors, ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ ≤ p)
    (hM : ∀ d ∈ Dset, M d ⊆ harmanSiftSet (3 * N ^ 3 / d) ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊) :
    |∑ d ∈ Dset, ∑ m ∈ M d, idealDiffWeight N Y (d * m)| ≤
      (2 * C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) * (∑ d ∈ Dset, buchstabW6 d) +
      C_rem * (N : ℝ) ^ (2 - θ) := by
  have hpt : ∀ d ∈ Dset,
      |∑ m ∈ M d, idealDiffWeight N Y (d * m)| ≤
      harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ +
      harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ := by
    intro d hd
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have hab : ∀ m ∈ M d, |idealDiffWeight N Y (d * m)| ≤ aIdealWeight N Y (d * m) + bIdealWeight N Y (d * m) := fun m _ => by
      unfold idealDiffWeight
      have h := abs_sub (aIdealWeight N Y (d * m)) (bIdealWeight N Y (d * m))
      rwa [abs_of_nonneg (aIdealWeight_nonneg N Y (d * m)), abs_of_nonneg (bIdealWeight_nonneg N Y (d * m))] at h
    refine le_trans (Finset.sum_le_sum hab) ?_
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (hM d hd) fun m _ _ => (add_nonneg (aIdealWeight_nonneg N Y (d * m)) (bIdealWeight_nonneg N Y (d * m)))) ?_
    unfold harmanSiftSum; rw [Finset.sum_add_distrib]
  exact le_trans (le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum hpt))
    (multi_brun_strip_ab_buchstabW6 hCstrip_pos hα0 hN16 hYz₀ hSt hD)

lemma abs_sum_collision_pairs_le_multi_brun {C_strip C_rem θ α : ℝ} {N Y r : ℕ}
    (hCstrip_pos : 0 < C_strip) (hα0 : 0 < α) (hN16 : 16 ≤ N)
    (hz₀_lo : (N : ℝ) ^ (2 * α) ≤ (⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ : ℝ))
    (hYz₀ : Y + 6 ≤ ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊)
    (hSt : ∀ (Dset : Finset ℕ),
      (∀ d ∈ Dset, 1 ≤ d ∧ (d : ℝ) ≤ (N : ℝ) ^ ((8 : ℝ) / 5) ∧ Squarefree d ∧
        Nat.Coprime d (primorial Y) ∧
        ∀ p ∈ (Finset.Ico (Y + 1) ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊).filter Nat.Prime, ¬ p ∣ d) →
      (∑ d ∈ Dset,
        (harmanSiftSum (3 * N ^ 3 / d) (fun m => aIdealWeight N Y (d * m)) ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ +
         harmanSiftSum (3 * N ^ 3 / d) (fun m => bIdealWeight N Y (d * m)) ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊)) ≤
        (C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) *
          (∑ d ∈ Dset, (typeIDensity d + idealTypeIDensityMul d)) +
        C_rem * (N : ℝ) ^ (2 - θ))
    {D_outer D_pair : Finset ℕ} {M_coll : ℕ → Finset ℕ}
    (hD_out : D_outer ⊆ primeProdSet r ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ (3 * N ^ 3))
    (hD_pair : ∀ s ∈ D_pair, 1 ≤ s ∧ (s : ℝ) ≤ (N : ℝ) ^ ((8 : ℝ) / 5) ∧ Squarefree s ∧
      ∀ p ∈ s.primeFactors, ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊ ≤ p)
    (hcoll : ∀ d ∈ D_outer, ∀ m ∈ M_coll d,
      ∃ s ∈ D_pair, ∃ m' ∈ harmanSiftSet (3 * N ^ 3 / s) ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊, d * m = s * m') :
    |∑ d ∈ D_outer, ∑ m ∈ M_coll d, idealDiffWeight N Y (d * m)| ≤
      ((2 ^ ⌊2 / α⌋₊ : ℕ) : ℝ) *
        ((2 * C_strip / α) * ((N : ℝ) ^ 2 / Real.log (N : ℝ)) * (∑ s ∈ D_pair, buchstabW6 s) +
          C_rem * (N : ℝ) ^ (2 - θ)) := by
  set z₀ : ℕ := ⌊((3 * N ^ 3 : ℕ) : ℝ) ^ α⌋₊
  set T_coll : Finset ℕ := D_pair.biUnion (fun s => (harmanSiftSet (3 * N ^ 3 / s) z₀).image (fun m' => s * m'))
  have htri : |∑ d ∈ D_outer, ∑ m ∈ M_coll d, idealDiffWeight N Y (d * m)| ≤
      ∑ d ∈ D_outer, ∑ m ∈ M_coll d, |idealDiffWeight N Y (d * m)| :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
  have hT_sub : T_coll ⊆ Finset.Icc 1 (3 * N ^ 3) := by
    intro n hn; obtain ⟨s, hs, hn_img⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨m', hm', rfl⟩ := Finset.mem_image.mp hn_img
    have ⟨hm'1, hm'le, _⟩ := mem_harmanSiftSet_iff.mp hm'
    exact Finset.mem_Icc.mpr ⟨Nat.mul_pos (hD_pair s hs).1 hm'1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le (hD_pair s hs).1).mp hm'le⟩
  have hmult := sum_abs_idealDiffWeight_pairs_le_mult (N := N) (Y := Y)
    (M_mult := ((2 ^ ⌊2 / α⌋₊ : ℕ) : ℝ)) (Dset := D_outer) (T_bad := T_coll) (M := M_coll)
    (fun d hd => (mem_primeProdSet_iff.mp (hD_out hd)).1)
    (fun d hd m hm => by obtain ⟨s, hs, m', hm', heq⟩ := hcoll d hd m hm; exact Finset.mem_biUnion.mpr ⟨s, hs, Finset.mem_image.mpr ⟨m', hm', heq.symm⟩⟩)
    (fun n hn => card_divisors_primeProdSet_z0_le hα0 (by omega) hz₀_lo hD_out (hT_sub hn))
  have hT_le : ∑ n ∈ T_coll, (aIdealWeight N Y n + bIdealWeight N Y n) ≤
      ∑ s ∈ D_pair,
        (harmanSiftSum (3 * N ^ 3 / s) (fun m' => aIdealWeight N Y (s * m')) z₀ +
         harmanSiftSum (3 * N ^ 3 / s) (fun m' => bIdealWeight N Y (s * m')) z₀) := by
    refine le_trans (sum_biUnion_le_sum_nonneg D_pair _ (fun n => aIdealWeight N Y n + bIdealWeight N Y n)
        (fun n => add_nonneg (aIdealWeight_nonneg N Y n) (bIdealWeight_nonneg N Y n)))
      (Finset.sum_le_sum fun s hs => ?_)
    rw [Finset.sum_image (fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left (hD_pair s hs).1 heq)]
    unfold harmanSiftSum; rw [Finset.sum_add_distrib]
  exact le_trans (le_trans htri hmult)
    (mul_le_mul_of_nonneg_left (le_trans hT_le (multi_brun_strip_ab_buchstabW6 hCstrip_pos hα0 hN16 hYz₀ hSt hD_pair)) (Nat.cast_nonneg _))

end

end HeathBrown2001
