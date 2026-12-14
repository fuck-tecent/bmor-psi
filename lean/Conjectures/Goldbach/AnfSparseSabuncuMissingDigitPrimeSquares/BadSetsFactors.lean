import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.Digits
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.MertensModFour
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.CircleDecomp
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.CircleDivisors
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.PrimePairsAndFactor
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.DivisorWeights
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.BadSetsSmooth

namespace Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares

open Finset Filter
open scoped BigOperators Classical
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

noncomputable section

/-! ## Helper Lemmas for Prime-Product Sets and Parameter Growth -/

private lemma prod_primes_primeFactors {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    (∏ p ∈ A, p).primeFactors = A := by
  have hpos : 0 < ∏ p ∈ A, p := Finset.prod_pos (fun p hp => (hA p hp).pos)
  ext q
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hq, hdvd, _⟩
    obtain ⟨p, hp, hqp⟩ := prime_dvd_finset_prod hq hdvd
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hq (hA p hp)).mp hqp
    exact heq ▸ hp
  · intro hq
    exact ⟨hA q hq, Finset.dvd_prod_of_mem _ hq, hpos.ne'⟩

private lemma prod_primes_weight {A : Finset ℕ} (hA : ∀ p ∈ A, p.Prime) :
    (2 : ℝ) ^ (∏ p ∈ A, p).primeFactors.card / (Nat.totient (∏ p ∈ A, p) : ℝ) =
      ∏ p ∈ A, (2 / ((p : ℝ) - 1)) := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    have hpr : p.Prime := hA p (Finset.mem_insert_self p s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hA q (Finset.mem_insert_of_mem hq)
    rw [Finset.prod_insert hp, Finset.prod_insert hp]
    have hpf1 : (p * ∏ q ∈ s, q).primeFactors = insert p s := by
      rw [← Finset.prod_insert (f := fun q => q) hp]
      exact prod_primes_primeFactors hA
    have hpf2 : (∏ q ∈ s, q).primeFactors = s := prod_primes_primeFactors hs
    have hcop : Nat.Coprime p (∏ q ∈ s, q) := by
      refine hpr.coprime_iff_not_dvd.mpr (fun hdvd => ?_)
      obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hpr hdvd
      have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpr (hs q hq)).mp hpq
      exact hp (heq ▸ hq)
    rw [hpf1, Finset.card_insert_of_notMem hp, pow_succ', Nat.totient_mul hcop, Nat.totient_prime hpr,
      Nat.cast_mul, Nat.cast_sub hpr.pos, Nat.cast_one]
    have hih := ih hs
    rw [hpf2] at hih
    rw [← hih, ← mul_div_mul_comm]

private lemma tendsto_log_log_log_pow {g : ℕ} (hg : 2 ≤ g) :
    Tendsto (fun k : ℕ => Real.log (Real.log (Real.log ((g ^ k : ℕ) : ℝ)))) atTop atTop := by
  have hg1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
  have ht1 : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa [Nat.cast_pow] using tendsto_pow_atTop_atTop_of_one_lt hg1
  exact Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp ht1))

/-! ## Bad Set 4 (`B₂`): Too Many Prime Factors in `(z₀, z₁]` -/

set_option maxHeartbeats 800000 in
lemma sum_r0Star_B2_le (hGRH : GRH)
    {g₁ : ℕ} (hg₁25 : 25 ≤ g₁)
    (hg₁_prop : ∀ g : ℕ, g₁ ≤ g →
      10 + 2 * Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 100) ∧
      8 + Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 16000) ∧
      (g : ℝ) / ((g : ℝ) - 1) ≤ (g : ℝ) ^ ((1 : ℝ) / 16000)) :
    ∀ g b : ℕ, g₁ ≤ g → b < g →
      ∃ k_2 : ℕ, 20 ≤ k_2 ∧ ∀ k : ℕ, k_2 ≤ k →
        let N := g ^ k
        let z₀ := z0_param N
        let z₁ := z1_param N
        let L₁ := L1_param N
        let B₂ := (topBox g b k).filter (fun n =>
          0 < r0Star N n ∧ L₁ ≤ (rangePart n (fun p => z₀ < (p : ℝ) ∧ (p : ℝ) ≤ z₁)).primeFactors.card)
        (∑ n ∈ B₂, (r0Star N n : ℝ)) ≤
          (1 / 20 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨C_div, hCdiv_pos, hmaster⟩ := master_divisor_sum_bound hGRH hg₁25 hg₁_prop
  obtain ⟨C_w, hCw_pos, hCw⟩ := gcd_sum_weight_rpow_le
  obtain ⟨C_m, hCm_pos, hCm⟩ := sum_inv_prime_mod4_one_asymptotic hGRH
  intro g b hg hb
  obtain ⟨k₂, hk₂20, hk₂⟩ := hmaster g b hg hb
  have hg25 : 25 ≤ g := hg₁25.trans hg
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
  have htend_gk : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa [Nat.cast_pow] using tendsto_pow_atTop_atTop_of_one_lt hg_gt1
  have htend_logN : Tendsto (fun k : ℕ => Real.log ((g ^ k : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp htend_gk
  have htend_llN : Tendsto (fun k : ℕ => Real.log (Real.log ((g ^ k : ℕ) : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp htend_logN
  have htend_lllN : Tendsto (fun k : ℕ => Real.log (Real.log (Real.log ((g ^ k : ℕ) : ℝ)))) atTop atTop :=
    tendsto_log_log_log_pow (by omega)
  have htend_u : Tendsto (fun k : ℕ => u_param (g ^ k)) atTop atTop := by
    dsimp only [u_param]
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) htend_llN
  have htend_L1 : Tendsto (fun k : ℕ => (L1_param (g ^ k) : ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => Nat.le_ceil _) ?_
    exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 4) htend_lllN
  -- Choose k_2 large enough for all asymptotic bounds on z₀, z₁, L₁, S₂
  let K_b2 : ℝ := 16 * C_div * (1 + (g : ℝ) ^ ((1 : ℝ) / 50) * (1 + C_w))
  have hk_ev : ∀ᶠ k : ℕ in atTop,
      k₂ ≤ k ∧
      256 ≤ g ^ k ∧
      10 ≤ (D_param (g ^ k) : ℝ) ∧
      25 ≤ z0_param (g ^ k) ∧
      1 ≤ L1_param (g ^ k) ∧
      (L1_param (g ^ k) : ℝ) ≤ u_param (g ^ k) ∧
      20 * u_param (g ^ k) ≤ Real.log (z0_param (g ^ k)) ∧
      (21 / 20 : ℝ) * (Real.log (Real.log (Real.log ((g ^ k : ℕ) : ℝ))) + 2) + 5 * C_m ≤
        u_param (g ^ k) ∧
      Real.exp 1 * ((21 / 20 : ℝ) * (Real.log (Real.log (Real.log ((g ^ k : ℕ) : ℝ))) + 2) + 5 * C_m) /
        (L1_param (g ^ k) : ℝ) ≤ 4 / 5 ∧
      K_b2 * ((4 / 5 : ℝ) ^ L1_param (g ^ k) + Real.exp (-(u_param (g ^ k)))) ≤ 1 / 40 ∧
      16 * C_div * ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 10000) ≤ 1 / 40 := by
    -- 1. log D ≥ log N / 10000 and D ≥ 10
    have hlogD_big : ∀ᶠ k : ℕ in atTop,
        Real.log ((g ^ k : ℕ) : ℝ) / 10000 ≤ Real.log (D_param (g ^ k) : ℝ) ∧
        10 ≤ (D_param (g ^ k) : ℝ) := by
      have ht_D : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8000)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8000)).comp htend_gk
      filter_upwards [ht_D.eventually_ge_atTop 22, htend_logN.eventually_ge_atTop 100000] with k hD22 hlog10
      have hD_ge : ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8000) / 2 ≤ (D_param (g ^ k) : ℝ) := by
        have := Nat.lt_floor_add_one (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8000)); dsimp only [D_param]; linarith
      refine ⟨?_, by linarith⟩
      have h1 : Real.log (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8000) / 2) ≤ Real.log (D_param (g ^ k) : ℝ) :=
        Real.log_le_log (by positivity) hD_ge
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by positivity)] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    -- 2. log z₀ ≥ 20 u and z₀ ≥ 25
    have hz0_big : ∀ᶠ k : ℕ in atTop, 25 ≤ z0_param (g ^ k) ∧ 20 * u_param (g ^ k) ≤ Real.log (z0_param (g ^ k)) := by
      have hlog_o := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num : (0 : ℝ) < 1 / 4000000)
      filter_upwards [hlogD_big, htend_logN.eventually hlog_o, htend_logN.eventually_ge_atTop 100000,
        htend_u.eventually_ge_atTop 10] with k ⟨hlogD, hD10⟩ hlo hlog10 hu10
      set N := g ^ k
      have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos (by linarith)
      rw [Real.norm_of_nonneg hll_pos.le, Real.norm_of_nonneg (by positivity)] at hlo
      have hlogz0_eq : Real.log (z0_param N) = Real.log (D_param N : ℝ) / u_param N := by
        dsimp only [z0_param]; rw [Real.log_rpow (by linarith)]; ring
      have hge20u : 20 * u_param N ≤ Real.log (z0_param N) := by
        rw [hlogz0_eq, le_div_iff₀ (by linarith)]
        have h1 : Real.log (Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ)) ≤
            ((1 / 4000000 : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) ^ 2 := by
          have := mul_le_mul hlo hlo hll_pos.le (by positivity); linarith
        have h2 : ((Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) ^ 2 = Real.log (N : ℝ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith)]; norm_num
        have h3 : 20 * u_param N * u_param N = 320 * (Real.log (Real.log (N : ℝ)) * Real.log (Real.log (N : ℝ))) := by
          dsimp only [u_param]; ring
        have h4 : ((1 / 4000000 : ℝ) * (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2)) ^ 2 =
            (1 / 16000000000000 : ℝ) * Real.log (N : ℝ) := by rw [mul_pow, h2]; norm_num
        linarith
      refine ⟨?_, hge20u⟩
      have hz_eq : z0_param N = Real.exp (Real.log (z0_param N)) :=
        (Real.exp_log (Real.rpow_pos_of_pos (by linarith) _)).symm
      rw [hz_eq]
      have h25 : (25 : ℝ) ≤ Real.exp 200 := by linarith [Real.add_one_le_exp (200 : ℝ)]
      exact h25.trans (Real.exp_le_exp.mpr (by linarith))
    -- 3. L₁ ≤ u and S₂_ub ≤ u and e * S₂_ub / L₁ ≤ 4/5
    have hL1_bounds : ∀ᶠ k : ℕ in atTop,
        1 ≤ L1_param (g ^ k) ∧
        (L1_param (g ^ k) : ℝ) ≤ u_param (g ^ k) ∧
        (21 / 20 : ℝ) * (Real.log (Real.log (Real.log ((g ^ k : ℕ) : ℝ))) + 2) + 5 * C_m ≤ u_param (g ^ k) ∧
        Real.exp 1 * ((21 / 20 : ℝ) * (Real.log (Real.log (Real.log ((g ^ k : ℕ) : ℝ))) + 2) + 5 * C_m) /
          (L1_param (g ^ k) : ℝ) ≤ 4 / 5 := by
      -- Since log(x) ≤ x / 4 for large x, here x = log log N → ∞
      filter_upwards [htend_lllN.eventually_ge_atTop (max 10 (50 * (5 * C_m + 3))),
        htend_llN.eventually_ge_atTop (max 20 (5 * C_m + 20))] with k hlll hll
      set lll := Real.log (Real.log (Real.log ((g ^ k : ℕ) : ℝ)))
      set ll := Real.log (Real.log ((g ^ k : ℕ) : ℝ))
      have hlll10 : 10 ≤ lll := (le_max_left _ _).trans hlll
      have hlll_C : 50 * (5 * C_m + 3) ≤ lll := (le_max_right _ _).trans hlll
      have hll_pos : 0 < ll := by linarith [(le_max_left 20 _).trans hll]
      have hlll_le_ll : lll ≤ ll / 2 := by
        -- log(ll) ≤ √ll ≤ ll / 2 for ll ≥ 20; even simpler: log(ll / 2) ≤ ll / 2 - 1 ⇒ log(ll) ≤ ll/2 - 1 + log 2 ≤ ll/2
        have h1 : Real.log (ll / 2) ≤ ll / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
        have h2 : Real.log (ll / 2) = lll - Real.log 2 := Real.log_div hll_pos.ne' (by norm_num)
        have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hL1_ge : 4 * lll ≤ (L1_param (g ^ k) : ℝ) := Nat.le_ceil _
      have hL1_lt : (L1_param (g ^ k) : ℝ) < 4 * lll + 1 := Nat.ceil_lt_add_one (by linarith)
      have hL1_1 : 1 ≤ L1_param (g ^ k) := by
        have : (1 : ℝ) ≤ (L1_param (g ^ k) : ℝ) := by linarith
        exact_mod_cast this
      have hL1_le_u : (L1_param (g ^ k) : ℝ) ≤ u_param (g ^ k) := by
        dsimp only [u_param]; linarith [(le_max_left 20 _).trans hll]
      have hS2_le_u : (21 / 20 : ℝ) * (lll + 2) + 5 * C_m ≤ u_param (g ^ k) := by
        dsimp only [u_param]; linarith [(le_max_right 20 _).trans hll]
      have hrat : Real.exp 1 * ((21 / 20 : ℝ) * (lll + 2) + 5 * C_m) / (L1_param (g ^ k) : ℝ) ≤ 4 / 5 := by
        rw [div_le_iff₀ (by linarith)]
        have he1 : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
        have hS2_le : (21 / 20 : ℝ) * (lll + 2) + 5 * C_m ≤ (11 / 10 : ℝ) * lll := by linarith
        have hprod : Real.exp 1 * ((21 / 20 : ℝ) * (lll + 2) + 5 * C_m) ≤ (272 / 100 : ℝ) * ((11 / 10 : ℝ) * lll) :=
          mul_le_mul he1 hS2_le (by positivity) (by norm_num)
        linarith
      exact ⟨hL1_1, hL1_le_u, hS2_le_u, hrat⟩
    -- 4. (4/5)^L1 + exp(-u) small and N^(-1/10000) small
    have hdecay : ∀ᶠ k : ℕ in atTop,
        K_b2 * ((4 / 5 : ℝ) ^ L1_param (g ^ k) + Real.exp (-(u_param (g ^ k)))) ≤ 1 / 40 := by
      have hK_pos : 0 < K_b2 := by dsimp only [K_b2]; positivity
      have ht1 : Tendsto (fun n : ℕ => (4 / 5 : ℝ) ^ n) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have ht_L1_nat : Tendsto (fun k : ℕ => L1_param (g ^ k)) atTop atTop := by
        rw [Filter.tendsto_atTop_atTop]
        intro b_n
        obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp (htend_L1.eventually_ge_atTop (b_n : ℝ))
        exact ⟨K0, fun k hk => by exact_mod_cast hK0 k hk⟩
      have h45 : ∀ᶠ k : ℕ in atTop, (4 / 5 : ℝ) ^ L1_param (g ^ k) ≤ 1 / (80 * K_b2) := by
        have hlim := ht1.comp ht_L1_nat
        filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (80 * K_b2)))] with k hk
        exact hk.le
      have hexpu : ∀ᶠ k : ℕ in atTop, Real.exp (-(u_param (g ^ k))) ≤ 1 / (80 * K_b2) := by
        filter_upwards [htend_u.eventually_ge_atTop (Real.log (80 * K_b2))] with k hk
        calc Real.exp (-(u_param (g ^ k))) ≤ Real.exp (-Real.log (80 * K_b2)) := Real.exp_le_exp.mpr (by linarith)
          _ = 1 / (80 * K_b2) := by rw [Real.exp_neg, Real.exp_log (by positivity), one_div]
      filter_upwards [h45, hexpu] with k h1 h2
      have hsum : (4 / 5 : ℝ) ^ L1_param (g ^ k) + Real.exp (-(u_param (g ^ k))) ≤ 1 / (40 * K_b2) := by
        have : 1 / (80 * K_b2) + 1 / (80 * K_b2) = 1 / (40 * K_b2) := by field_simp [hK_pos.ne']; ring
        linarith
      calc K_b2 * ((4 / 5 : ℝ) ^ L1_param (g ^ k) + Real.exp (-(u_param (g ^ k))))
          ≤ K_b2 * (1 / (40 * K_b2)) := mul_le_mul_of_nonneg_left hsum hK_pos.le
        _ = 1 / 40 := by field_simp [hK_pos.ne']
    have hN_small : ∀ᶠ k : ℕ in atTop, 16 * C_div * ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 10000) ≤ 1 / 40 := by
      have ht_N : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 10000)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10000)).comp htend_gk
      filter_upwards [ht_N.eventually_ge_atTop (max 1 (40 * 16 * C_div)), htend_gk.eventually_ge_atTop 2] with k hNbig hN2
      have hNpos : (0 : ℝ) < ((g ^ k : ℕ) : ℝ) := by linarith
      have hinv : ((g ^ k : ℕ) : ℝ) ^ (-(1 : ℝ) / 10000) = (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 10000))⁻¹ := by
        rw [show -(1 : ℝ) / 10000 = -((1 : ℝ) / 10000) by ring, Real.rpow_neg hNpos.le]
      rw [hinv, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      have h1 := (le_max_right 1 (40 * 16 * C_div)).trans hNbig
      linarith
    filter_upwards [Filter.eventually_ge_atTop k₂, htend_gk.eventually_ge_atTop 256,
      hlogD_big, hz0_big, hL1_bounds, hdecay, hN_small]
      with k hk2 h256 ⟨_, hD10⟩ ⟨hz25, hlogz0⟩ ⟨hL1_1, hL1_u, hS2_u, hrat⟩ hdec hNs
    exact ⟨hk2, by exact_mod_cast h256, hD10, hz25, hL1_1, hL1_u, hlogz0, hS2_u, hrat, hdec, hNs⟩
  obtain ⟨k_2, hk_2⟩ := Filter.eventually_atTop.mp hk_ev
  refine ⟨k_2, hk₂20.trans (hk_2 k_2 le_rfl).1, fun k hk => ?_⟩
  dsimp only
  obtain ⟨hk2, hN256, hD10, hz25, hL1_1, hL1_u, hlogz0_20u, hS2_u, hrat_45, hdecay, hNerr⟩ := hk_2 k hk
  set N := g ^ k
  set P := Nat.sqrt N
  set D := D_param N
  set Q₀ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 256))
  set u := u_param N
  set z₀ := z0_param N
  set L₁ := L1_param N
  set z₁ := z1_param N
  set B₂ := (topBox g b k).filter (fun n =>
    0 < r0Star N n ∧ L₁ ≤ (rangePart n (fun p => z₀ < (p : ℝ) ∧ (p : ℝ) ≤ z₁)).primeFactors.card)
  set P₂ := (Finset.Icc 1 (Nat.floor z₁)).filter (fun (p : ℕ) => p.Prime ∧ p % 4 = 1 ∧ z₀ < (p : ℝ))
  set 𝒟₂ := (P₂.powersetCard L₁).image (fun A => ∏ p ∈ A, p)
  have hP₂_pr : ∀ p ∈ P₂, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  have hz₀_le_z₁ : z₀ ≤ z₁ := by
    dsimp only [z₀, z₁, z0_param, z1_param]
    have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast hL1_1
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (one_div_le_one_div_of_le hL1_pos hL1_u)
  have hz₁_pow : z₁ ^ L₁ = (D : ℝ) := by
    dsimp only [z₁, z1_param]
    have hL1_ne : (L₁ : ℝ) ≠ 0 := by exact_mod_cast (show L₁ ≠ 0 by omega)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), one_div_mul_cancel hL1_ne, Real.rpow_one]
  have h𝒟₂_prop : ∀ d ∈ 𝒟₂, 1 ≤ d ∧ d ≤ D ∧ Odd d := by
    intro d hd
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hAS, hAc⟩ := Finset.mem_powersetCard.mp hA
    have hA_pr : ∀ p ∈ A, p.Prime := fun p hp => hP₂_pr p (hAS hp)
    refine ⟨Finset.prod_pos (fun p hp => (hA_pr p hp).pos), ?_, ?_⟩
    · have hprod_le : ((∏ p ∈ A, p : ℕ) : ℝ) ≤ (D : ℝ) := by
        rw [Nat.cast_prod, ← hz₁_pow, ← hAc, ← Finset.prod_const]
        refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun p hp => ?_)
        have hpI := (Finset.mem_filter.mp (hAS hp)).1
        exact ((Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp hpI).2)
      exact_mod_cast hprod_le
    · rw [Nat.odd_iff]
      have hodd_prod : ∀ S : Finset ℕ, (∀ p ∈ S, Odd p) → Odd (∏ p ∈ S, p) := by
        intro S; induction S using Finset.induction_on with
        | empty => intro _; exact odd_one
        | insert p s hp ih =>
          intro hS; rw [Finset.prod_insert hp]
          exact (hS p (Finset.mem_insert_self p s)).mul (ih (fun q hq => hS q (Finset.mem_insert_of_mem hq)))
      have hodd_A : ∀ p ∈ A, Odd p := fun p hp => by
        have hp4 := (Finset.mem_filter.mp (hAS hp)).2.2.1
        rw [Nat.odd_iff]; omega
      exact (Nat.odd_iff.mp (hodd_prod A hodd_A))
  have hcover : ∀ n ∈ B₂, (1 : ℝ) ≤ ∑ d ∈ 𝒟₂, if d ∣ n then (1 : ℝ) else 0 := by
    intro n hn
    obtain ⟨_, hr0_pos, hcard_ge⟩ := Finset.mem_filter.mp hn
    have hprops := r0Star_pos_props hN256 hr0_pos
    have hn_ne0 : n ≠ 0 := Nat.ne_of_gt hprops.1
    set n₂ := rangePart n (fun p => z₀ < (p : ℝ) ∧ (p : ℝ) ≤ z₁)
    obtain ⟨d, hd_dvd_n2, hd_sq, hd_pf_sub, hd_card⟩ :=
      exists_sqfree_divisor_card_eq (rangePart_pos n _).ne' hcard_ge
    have hd_dvd_n : d ∣ n := hd_dvd_n2.trans (rangePart_dvd hn_ne0 _)
    have hA_sub : d.primeFactors ⊆ P₂ := by
      intro p hp
      have hp_n2 := hd_pf_sub hp
      have hm := (rangePart_primeFactors hn_ne0 (fun p => z₀ < (p : ℝ) ∧ (p : ℝ) ≤ z₁)) ▸ hp_n2
      obtain ⟨hp_n, hp_gt, hp_le⟩ := Finset.mem_filter.mp hm
      have hpr := Nat.prime_of_mem_primeFactors hp_n
      have hp4 : p % 4 = 1 := by
        rcases hprops.2.2.2 p hp_n with rfl | h1
        · norm_num at hp_gt; linarith
        · exact h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, (Nat.le_floor_iff (by linarith)).mpr hp_le⟩,
        hpr, hp4, hp_gt⟩
    have hd_eq_prod : ∏ p ∈ d.primeFactors, p = d := Nat.prod_primeFactors_of_squarefree hd_sq
    have hd_mem : d ∈ 𝒟₂ := Finset.mem_image.mpr
      ⟨d.primeFactors, Finset.mem_powersetCard.mpr ⟨hA_sub, hd_card⟩, hd_eq_prod⟩
    have hsingle := Finset.single_le_sum (f := fun x => if x ∣ n then (1 : ℝ) else 0)
      (fun _ _ => by split_ifs <;> norm_num) hd_mem
    simpa [hd_dvd_n] using hsingle
  -- Bound S₂ := ∑ p ∈ P₂, 2 / (p - 1)
  set S₂ : ℝ := ∑ p ∈ P₂, 2 / ((p : ℝ) - 1)
  have hS₂_nn : 0 ≤ S₂ := Finset.sum_nonneg (fun p hp => by
    have hp25 : (25 : ℝ) < (p : ℝ) := lt_of_le_of_lt hz25 (Finset.mem_filter.mp hp).2.2.2
    have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    positivity)
  have hS₂_le : S₂ ≤ (21 / 20 : ℝ) * (Real.log (Real.log (Real.log (N : ℝ))) + 2) + 5 * C_m := by
    -- 2/(p-1) ≤ (21/10) * (1/p) for p > 25
    have hpt : ∀ p ∈ P₂, 2 / ((p : ℝ) - 1) ≤ (21 / 10 : ℝ) * (1 / (p : ℝ)) := by
      intro p hp
      have hp25 : (25 : ℝ) < (p : ℝ) := lt_of_le_of_lt hz25 (Finset.mem_filter.mp hp).2.2.2
      rw [show (21 / 10 : ℝ) * (1 / (p : ℝ)) = 21 / (10 * (p : ℝ)) by ring,
        div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    -- ∑_{p ∈ P₂} 1/p = ∑_{p ≤ z₁} 1/p - ∑_{p ≤ z₀} 1/p
    set Q_z0 := (Finset.Icc 1 (Nat.floor z₀)).filter (fun (p : ℕ) => p.Prime ∧ p % 4 = 1)
    set Q_z1 := (Finset.Icc 1 (Nat.floor z₁)).filter (fun (p : ℕ) => p.Prime ∧ p % 4 = 1)
    have hdisj_Q : Disjoint Q_z0 P₂ := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have hle : (p : ℝ) ≤ z₀ := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      have hgt : z₀ < (p : ℝ) := (Finset.mem_filter.mp h2).2.2.2
      linarith
    have hunion_Q : Q_z0 ∪ P₂ = Q_z1 := by
      ext p; simp only [Finset.mem_union, Q_z0, P₂, Q_z1, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro (⟨⟨h1, h2⟩, hpr, h4⟩ | ⟨⟨h1, h2⟩, hpr, h4, _⟩)
        · exact ⟨⟨h1, h2.trans (Nat.floor_mono hz₀_le_z₁)⟩, hpr, h4⟩
        · exact ⟨⟨h1, h2⟩, hpr, h4⟩
      · rintro ⟨⟨h1, h2⟩, hpr, h4⟩
        by_cases hle : (p : ℝ) ≤ z₀
        · exact Or.inl ⟨⟨h1, (Nat.le_floor_iff (by linarith)).mpr hle⟩, hpr, h4⟩
        · exact Or.inr ⟨⟨h1, h2⟩, hpr, h4, lt_of_not_ge hle⟩
    have hsum_diff : (∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) =
        (∑ p ∈ Q_z1, (1 : ℝ) / (p : ℝ)) - (∑ p ∈ Q_z0, (1 : ℝ) / (p : ℝ)) := by
      have h := Finset.sum_union (f := fun (p : ℕ) => (1 : ℝ) / (p : ℝ)) hdisj_Q
      rw [hunion_Q] at h; linarith
    have hm1 := hCm z₁ (by linarith)
    have hm0 := hCm z₀ (by linarith)
    have hdiff_ll : Real.log (Real.log z₁) - Real.log (Real.log z₀) ≤ Real.log (Real.log (Real.log (N : ℝ))) + 2 := by
      have hlogz0_pos : 0 < Real.log z₀ := Real.log_pos (by linarith)
      have hlogz1_pos : 0 < Real.log z₁ := Real.log_pos (by linarith)
      have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by linarith)
      have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast hL1_1
      have hratio : Real.log z₁ / Real.log z₀ = u / (L₁ : ℝ) := by
        have h1 : Real.log z₁ = Real.log (D : ℝ) / (L₁ : ℝ) := by
          dsimp only [z₁, z1_param]; rw [Real.log_rpow (by linarith)]; ring
        have h0 : Real.log z₀ = Real.log (D : ℝ) / u := by
          dsimp only [z₀, z0_param]; rw [Real.log_rpow (by linarith)]; ring
        rw [h1, h0]
        field_simp [hlogD_pos.ne', hL1_pos.ne', (show u ≠ 0 by linarith)]
      rw [← Real.log_div hlogz1_pos.ne' hlogz0_pos.ne', hratio]
      have hdiv_le : u / (L₁ : ℝ) ≤ u := div_le_self (by linarith) (by exact_mod_cast hL1_1)
      have hlog_u : Real.log u ≤ Real.log (Real.log (Real.log (N : ℝ))) + 2 := by
        have hu_pos : 0 < u := by linarith
        dsimp only [u, u_param] at hu_pos ⊢
        have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
        rw [Real.log_mul (by norm_num) hll_pos.ne']
        have hlog4 : Real.log 4 ≤ 2 := by
          have h1 : Real.log 4 = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by norm_num
          rw [h1, Real.log_pow]; push_cast
          linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      exact (Real.log_le_log (div_pos (by linarith) hL1_pos) hdiv_le).trans hlog_u
    have hinv_le : (∑ p ∈ P₂, (1 : ℝ) / (p : ℝ)) ≤
        (1 / 2 : ℝ) * (Real.log (Real.log (Real.log (N : ℝ))) + 2) + 2 * C_m := by
      have h1 := (abs_le.mp hm1).2
      have h0 := (abs_le.mp hm0).1
      linarith
    calc S₂ ≤ ∑ p ∈ P₂, (21 / 10 : ℝ) * (1 / (p : ℝ)) := Finset.sum_le_sum hpt
      _ = (21 / 10 : ℝ) * ∑ p ∈ P₂, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (21 / 10 : ℝ) * ((1 / 2 : ℝ) * (Real.log (Real.log (Real.log (N : ℝ))) + 2) + 2 * C_m) :=
          mul_le_mul_of_nonneg_left hinv_le (by norm_num)
      _ ≤ (21 / 20 : ℝ) * (Real.log (Real.log (Real.log (N : ℝ))) + 2) + 5 * C_m := by linarith
  -- Main sum ≤ (4/5)^L₁
  have hmain_sum : (∑ d ∈ 𝒟₂, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) ≤ (4 / 5 : ℝ) ^ L₁ := by
    have hinj : Set.InjOn (fun A : Finset ℕ => ∏ p ∈ A, p) (P₂.powersetCard L₁ : Set (Finset ℕ)) := by
      intro A hA B hB hAB
      have hAp : ∀ p ∈ A, p.Prime := fun p hp => hP₂_pr p ((Finset.mem_powersetCard.mp hA).1 hp)
      have hBp : ∀ p ∈ B, p.Prime := fun p hp => hP₂_pr p ((Finset.mem_powersetCard.mp hB).1 hp)
      have hpf := congr_arg Nat.primeFactors hAB
      rwa [prod_primes_primeFactors hAp, prod_primes_primeFactors hBp] at hpf
    rw [Finset.sum_image hinj]
    have hrew : (∑ A ∈ P₂.powersetCard L₁,
        (2 : ℝ) ^ (∏ p ∈ A, p).primeFactors.card / (Nat.totient (∏ p ∈ A, p) : ℝ)) =
        ∑ A ∈ P₂.powersetCard L₁, ∏ p ∈ A, (2 / ((p : ℝ) - 1)) :=
      Finset.sum_congr rfl (fun A hA => prod_primes_weight (fun p hp => hP₂_pr p ((Finset.mem_powersetCard.mp hA).1 hp)))
    rw [hrew]
    have h1 := sum_powersetCard_prod_le (S := P₂) (f := fun p => 2 / ((p : ℝ) - 1)) (fun p hp => by
      have hp25 : (25 : ℝ) < (p : ℝ) := lt_of_le_of_lt hz25 (Finset.mem_filter.mp hp).2.2.2
      have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      positivity) L₁
    have h2 := pow_div_factorial_le_exp_pow hS₂_nn hL1_1
    have hbase : Real.exp 1 * S₂ / (L₁ : ℝ) ≤ 4 / 5 := by
      have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast hL1_1
      calc Real.exp 1 * S₂ / (L₁ : ℝ)
          ≤ Real.exp 1 * ((21 / 20 : ℝ) * (Real.log (Real.log (Real.log (N : ℝ))) + 2) + 5 * C_m) / (L₁ : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hS₂_le (Real.exp_pos 1).le) hL1_pos.le
        _ ≤ 4 / 5 := hrat_45
    exact (h1.trans h2).trans (pow_le_pow_left₀ (by positivity) hbase L₁)
  -- W bound: W₂ := (4/5)^L₁ + C_w * exp(-u)
  let W₂ : ℝ := (4 / 5 : ℝ) ^ L₁ + C_w * Real.exp (-u)
  have hW_bound : ∀ q' ∈ Finset.Icc 2 (Q₀ * D),
      (∑ d ∈ 𝒟₂, ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
        ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) ≤
      W₂ * (q' : ℝ) ^ (-(1 : ℝ) / 2) := by
    intro q' hq'
    have hq'1 : 1 ≤ q' := by have := (Finset.mem_Icc.mp hq').1; omega
    have hq'pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'1
    have hq'ge1 : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'1
    have hsplit := (Finset.sum_filter_add_sum_filter_not 𝒟₂ (fun d => Nat.gcd q' d = 1)
      (fun d => ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
        ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4))).symm
    rw [hsplit]
    have hpart1 : (∑ d ∈ 𝒟₂.filter (fun d => Nat.gcd q' d = 1),
          ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
            ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) ≤
        (4 / 5 : ℝ) ^ L₁ * (q' : ℝ) ^ (-(1 : ℝ) / 2) := by
      have heq : (∑ d ∈ 𝒟₂.filter (fun d => Nat.gcd q' d = 1),
          ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
            ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) =
          (∑ d ∈ 𝒟₂.filter (fun d => Nat.gcd q' d = 1), (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
            (q' : ℝ) ^ (-(3 : ℝ) / 4) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun d hd => by rw [(Finset.mem_filter.mp hd).2, Nat.div_one])
      rw [heq]
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun d => (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ))
        (Finset.filter_subset (fun d => Nat.gcd q' d = 1) 𝒟₂) (fun _ _ _ => by positivity)
      have hrpow : (q' : ℝ) ^ (-(3 : ℝ) / 4) ≤ (q' : ℝ) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hq'ge1 (by norm_num)
      exact mul_le_mul (hsub.trans hmain_sum) hrpow (by positivity) (by positivity)
    have hpart2 : (∑ d ∈ 𝒟₂.filter (fun d => Nat.gcd q' d ≠ 1),
          ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
            ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) ≤
        (C_w * Real.exp (-u)) * (q' : ℝ) ^ (-(1 : ℝ) / 2) := by
      -- Map d ↦ (gcd q' d, (d / gcd q' d).primeFactors) injectively into q'.divisors ×ˢ P₂.powerset
      set 𝒟₂_gt := 𝒟₂.filter (fun d => Nat.gcd q' d ≠ 1)
      let pair : ℕ → ℕ × Finset ℕ := fun d => (Nat.gcd q' d, (d / Nat.gcd q' d).primeFactors)
      have hsq_m : ∀ d ∈ 𝒟₂, Squarefree (d / Nat.gcd q' d) ∧ (d / Nat.gcd q' d).primeFactors ⊆ P₂ := by
        intro d hd
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hd
        have hAS := (Finset.mem_powersetCard.mp hA).1
        have hAp : ∀ p ∈ A, p.Prime := fun p hp => hP₂_pr p (hAS hp)
        have hd_sq : Squarefree (∏ p ∈ A, p) := by
          rw [Nat.squarefree_iff_prime_squarefree]
          intro p hp hp2
          by_cases hpA : p ∈ A
          · have hpr : (∏ q ∈ A, q) = p * ∏ q ∈ A.erase p, q := (Finset.mul_prod_erase A id hpA).symm
            rw [hpr] at hp2
            have h1 := (Nat.mul_dvd_mul_iff_left hp.pos).mp hp2
            obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp h1
            exact (Finset.mem_erase.mp hq).1.symm ((Nat.prime_dvd_prime_iff_eq hp (hAp q (Finset.mem_erase.mp hq).2)).mp hpq)
          · have h1 := (dvd_mul_left p p).trans hp2
            obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp h1
            exact hpA (((Nat.prime_dvd_prime_iff_eq hp (hAp q hq)).mp hpq) ▸ hq)
        have hm_dvd : (∏ p ∈ A, p) / Nat.gcd q' (∏ p ∈ A, p) ∣ ∏ p ∈ A, p :=
          ⟨Nat.gcd q' (∏ p ∈ A, p), by rw [mul_comm, Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]⟩
        have hm_sq : Squarefree ((∏ p ∈ A, p) / Nat.gcd q' (∏ p ∈ A, p)) := hd_sq.squarefree_of_dvd hm_dvd
        have hm_sub : ((∏ p ∈ A, p) / Nat.gcd q' (∏ p ∈ A, p)).primeFactors ⊆ P₂ := by
          intro p hp
          have hpr := Nat.prime_of_mem_primeFactors hp
          have hd_pos := Finset.prod_pos (fun q hq => (hAp q hq).pos)
          have hp_in : p ∈ (∏ q ∈ A, q).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hpr, (Nat.dvd_of_mem_primeFactors hp).trans hm_dvd, hd_pos.ne'⟩
          rw [prod_primes_primeFactors hAp] at hp_in
          exact hAS hp_in
        exact ⟨hm_sq, hm_sub⟩
      have hmaps : ∀ d ∈ 𝒟₂_gt, pair d ∈ q'.divisors ×ˢ P₂.powerset := by
        intro d hd
        have hd2 := (Finset.mem_filter.mp hd).1
        exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by omega⟩,
          Finset.mem_powerset.mpr (hsq_m d hd2).2⟩
      have hinj : Set.InjOn pair (𝒟₂_gt : Set ℕ) := by
        intro a ha b hb hab
        have h1 : Nat.gcd q' a = Nat.gcd q' b := (Prod.mk.inj hab).1
        have h2 : (a / Nat.gcd q' a).primeFactors = (b / Nat.gcd q' b).primeFactors := (Prod.mk.inj hab).2
        have hma := Nat.prod_primeFactors_of_squarefree (hsq_m a (Finset.mem_filter.mp ha).1).1
        have hmb := Nat.prod_primeFactors_of_squarefree (hsq_m b (Finset.mem_filter.mp hb).1).1
        have hdiv_eq : a / Nat.gcd q' a = b / Nat.gcd q' b := by rw [← hma, h2, hmb]
        calc a = Nat.gcd q' a * (a / Nat.gcd q' a) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
          _ = Nat.gcd q' b * (b / Nat.gcd q' b) := by rw [hdiv_eq, h1]
          _ = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
      let F_p : ℕ × Finset ℕ → ℝ := fun x =>
        (((2 : ℝ) ^ x.1.primeFactors.card / (Nat.totient x.1 : ℝ)) * (x.1 : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 8)) *
        (∏ p ∈ x.2, (2 / ((p : ℝ) - 1)))
      have hpt : ∀ d ∈ 𝒟₂_gt,
          ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
            ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) ≤
          (q' : ℝ) ^ (-(3 : ℝ) / 4) * z₀ ^ (-(1 : ℝ) / 8) * F_p (pair d) := by
        intro d hd
        obtain ⟨hd2, hne1⟩ := Finset.mem_filter.mp hd
        have hd1 := (h𝒟₂_prop d hd2).1
        set d₁ := Nat.gcd q' d
        set m := d / d₁
        have hd₁_pos : 1 ≤ d₁ := Nat.gcd_pos_of_pos_left d hq'1
        have hd₁_gt1 : 2 ≤ d₁ := by omega
        have hd_eq : d = d₁ * m := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
        have hm1 : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with h0 | hpos
          · rw [h0, mul_zero] at hd_eq; omega
          · exact hpos
        -- d₁ has a prime factor p ∣ d, so p ∈ P₂, hence z₀ < p ≤ d₁
        have hd₁_gt_z0 : z₀ < (d₁ : ℝ) := by
          obtain ⟨p, hp, hpd1⟩ := Nat.exists_prime_and_dvd (by omega : d₁ ≠ 1)
          obtain ⟨A, hA, hd_prod⟩ := Finset.mem_image.mp hd2
          have hAS := (Finset.mem_powersetCard.mp hA).1
          have hAp : ∀ q ∈ A, q.Prime := fun q hq => hP₂_pr q (hAS hq)
          have hpd : p ∣ ∏ q ∈ A, q := by rw [hd_prod]; exact hpd1.trans (Nat.gcd_dvd_right _ _)
          obtain ⟨q, hq, hpq⟩ := prime_dvd_finset_prod hp hpd
          have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp (hAp q hq)).mp hpq
          have hp_gt : z₀ < (p : ℝ) := (Finset.mem_filter.mp (hAS (heq ▸ hq))).2.2.2
          have hp_le_d1 : (p : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast Nat.le_of_dvd hd₁_pos hpd1
          linarith
        have hge1 : (1 : ℝ) ≤ z₀ ^ (-(1 : ℝ) / 8) * (d₁ : ℝ) ^ ((1 : ℝ) / 8) := by
          rw [show -(1 : ℝ) / 8 = -((1 : ℝ) / 8) by ring, Real.rpow_neg (by linarith),
            ← div_eq_inv_mul, one_le_div (by positivity)]
          exact Real.rpow_le_rpow (by linarith) hd₁_gt_z0.le (by norm_num)
        have hdiv_eq : ((q' / d₁ : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) =
            (q' : ℝ) ^ (-(3 : ℝ) / 4) * (d₁ : ℝ) ^ ((3 : ℝ) / 4) := by
          have hqdiv : ((q' / d₁ : ℕ) : ℝ) = (q' : ℝ) / (d₁ : ℝ) := by
            have hd₁_ne : (d₁ : ℝ) ≠ 0 := by exact_mod_cast (show d₁ ≠ 0 by omega)
            rw [eq_div_iff hd₁_ne]; exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left q' d)
          rw [hqdiv, Real.div_rpow hq'pos.le (Nat.cast_nonneg d₁), div_eq_mul_inv,
            ← Real.rpow_neg (Nat.cast_nonneg d₁), show -(-(3 : ℝ) / 4) = (3 : ℝ) / 4 by ring]
        have hmul_w : (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ) ≤
            ((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) *
              ((2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)) := by
          rw [hd_eq]
          have hnum := two_pow_primeFactors_mul_le hd₁_pos hm1
          have hden := totient_mul_ge hd₁_pos hm1
          have hphi1 : (0 : ℝ) < (Nat.totient d₁ : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd₁_pos
          have hphi2 : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm1
          calc (2 : ℝ) ^ (d₁ * m).primeFactors.card / (Nat.totient (d₁ * m) : ℝ)
              ≤ ((2 : ℝ) ^ d₁.primeFactors.card * (2 : ℝ) ^ m.primeFactors.card) /
                  ((Nat.totient d₁ : ℝ) * (Nat.totient m : ℝ)) :=
                div_le_div₀ (by positivity) hnum (mul_pos hphi1 hphi2) hden
            _ = ((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) *
                  ((2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)) := by ring
        have hm_wt : (2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ) =
            ∏ p ∈ m.primeFactors, (2 / ((p : ℝ) - 1)) := by
          have hm_eq : m = ∏ p ∈ m.primeFactors, p := (Nat.prod_primeFactors_of_squarefree (hsq_m d hd2).1).symm
          conv_lhs => rw [hm_eq]
          exact prod_primes_weight (fun p hp => Nat.prime_of_mem_primeFactors hp)
        have hd1_add : (d₁ : ℝ) ^ ((3 : ℝ) / 4) * (d₁ : ℝ) ^ ((1 : ℝ) / 8) =
            (d₁ : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 8) :=
          (Real.rpow_add (by exact_mod_cast (show 0 < d₁ by omega)) _ _).symm
        rw [hdiv_eq]
        dsimp only [F_p, pair]
        calc ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
                ((q' : ℝ) ^ (-(3 : ℝ) / 4) * (d₁ : ℝ) ^ ((3 : ℝ) / 4))
            ≤ (z₀ ^ (-(1 : ℝ) / 8) * (d₁ : ℝ) ^ ((1 : ℝ) / 8)) *
                (((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
                  ((q' : ℝ) ^ (-(3 : ℝ) / 4) * (d₁ : ℝ) ^ ((3 : ℝ) / 4))) := by
              have h1 := mul_le_mul_of_nonneg_right hge1
                (by positivity : 0 ≤ ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
                  ((q' : ℝ) ^ (-(3 : ℝ) / 4) * (d₁ : ℝ) ^ ((3 : ℝ) / 4)))
              linarith
          _ ≤ (z₀ ^ (-(1 : ℝ) / 8) * (d₁ : ℝ) ^ ((1 : ℝ) / 8)) *
                ((((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) *
                  ((2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ))) *
                  ((q' : ℝ) ^ (-(3 : ℝ) / 4) * (d₁ : ℝ) ^ ((3 : ℝ) / 4))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmul_w (by positivity)) (by positivity)
          _ = (q' : ℝ) ^ (-(3 : ℝ) / 4) * z₀ ^ (-(1 : ℝ) / 8) *
                ((((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) *
                  ((d₁ : ℝ) ^ ((3 : ℝ) / 4) * (d₁ : ℝ) ^ ((1 : ℝ) / 8))) *
                ((2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ))) := by ring
          _ = (q' : ℝ) ^ (-(3 : ℝ) / 4) * z₀ ^ (-(1 : ℝ) / 8) *
                ((((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) *
                  (d₁ : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 8)) *
                (∏ p ∈ m.primeFactors, (2 / ((p : ℝ) - 1)))) := by rw [hd1_add, hm_wt]
      have hpow_sum : (∑ B ∈ P₂.powerset, ∏ p ∈ B, (2 / ((p : ℝ) - 1))) ≤ Real.exp S₂ := by
        rw [← Finset.prod_one_add]
        calc (∏ p ∈ P₂, (1 + 2 / ((p : ℝ) - 1)))
            ≤ ∏ p ∈ P₂, Real.exp (2 / ((p : ℝ) - 1)) := by
              refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p _ => ?_)
              · have hp25 : (25 : ℝ) < (p : ℝ) := lt_of_le_of_lt hz25 (Finset.mem_filter.mp hp).2.2.2
                have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
                positivity
              · linarith [Real.add_one_le_exp (2 / ((p : ℝ) - 1))]
          _ = Real.exp S₂ := (Real.exp_sum _ _).symm
      have hz0_exp : z₀ ^ (-(1 : ℝ) / 8) * Real.exp S₂ ≤ Real.exp (-u) := by
        rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have hS2_le_u : S₂ ≤ u := hS₂_le.trans hS2_u
        linarith
      have hsum_img : (∑ d ∈ 𝒟₂_gt, F_p (pair d)) ≤
          (∑ d₁ ∈ q'.divisors, ((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) *
            (d₁ : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 8)) *
          (∑ B ∈ P₂.powerset, ∏ p ∈ B, (2 / ((p : ℝ) - 1))) := by
        have hsub_img : 𝒟₂_gt.image pair ⊆ q'.divisors ×ˢ P₂.powerset := by
          intro x hx; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx; exact hmaps d hd
        have hFp_nn : ∀ x ∈ q'.divisors ×ˢ P₂.powerset, 0 ≤ F_p x := by
          intro x hx
          have hB := Finset.mem_powerset.mp (Finset.mem_product.mp hx).2
          have hp_nn : 0 ≤ ∏ p ∈ x.2, (2 / ((p : ℝ) - 1)) := Finset.prod_nonneg (fun p hp => by
            have hp25 : (25 : ℝ) < (p : ℝ) := lt_of_le_of_lt hz25 (Finset.mem_filter.mp (hB hp)).2.2.2
            have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity)
          dsimp only [F_p]; positivity
        calc (∑ d ∈ 𝒟₂_gt, F_p (pair d))
            = ∑ x ∈ 𝒟₂_gt.image pair, F_p x := (Finset.sum_image hinj).symm
          _ ≤ ∑ x ∈ q'.divisors ×ˢ P₂.powerset, F_p x :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun x hx _ => hFp_nn x hx)
          _ = ∑ d₁ ∈ q'.divisors, ∑ B ∈ P₂.powerset, F_p (d₁, B) := by rw [Finset.sum_product]
          _ = (∑ d₁ ∈ q'.divisors, ((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) *
                (d₁ : ℝ) ^ ((3 : ℝ) / 4 + (1 : ℝ) / 8)) *
              (∑ B ∈ P₂.powerset, ∏ p ∈ B, (2 / ((p : ℝ) - 1))) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl (fun d₁ _ => by dsimp only [F_p]; exact (Finset.mul_sum _ _ _).symm)
      calc (∑ d ∈ 𝒟₂_gt, ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
              ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4))
          ≤ ∑ d ∈ 𝒟₂_gt, (q' : ℝ) ^ (-(3 : ℝ) / 4) * z₀ ^ (-(1 : ℝ) / 8) * F_p (pair d) :=
            Finset.sum_le_sum hpt
        _ = (q' : ℝ) ^ (-(3 : ℝ) / 4) * z₀ ^ (-(1 : ℝ) / 8) * ∑ d ∈ 𝒟₂_gt, F_p (pair d) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ (q' : ℝ) ^ (-(3 : ℝ) / 4) * z₀ ^ (-(1 : ℝ) / 8) *
              ((C_w * (q' : ℝ) ^ ((1 : ℝ) / 4)) * Real.exp S₂) := by
            refine mul_le_mul_of_nonneg_left (hsum_img.trans ?_) (by positivity)
            exact mul_le_mul (hCw q' hq'1 ((1 : ℝ) / 8) (by norm_num) (by norm_num)) hpow_sum
              (Finset.sum_nonneg (fun B hB => Finset.prod_nonneg (fun p hp => by
                have hp25 : (25 : ℝ) < (p : ℝ) := lt_of_le_of_lt hz25
                  (Finset.mem_filter.mp (Finset.mem_powerset.mp hB hp)).2.2.2
                have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
                positivity)))
              (by positivity)
        _ = C_w * ((q' : ℝ) ^ (-(3 : ℝ) / 4) * (q' : ℝ) ^ ((1 : ℝ) / 4)) *
              (z₀ ^ (-(1 : ℝ) / 8) * Real.exp S₂) := by ring
        _ ≤ C_w * (q' : ℝ) ^ (-(1 : ℝ) / 2) * Real.exp (-u) := by
            rw [← Real.rpow_add hq'pos, show -(3 : ℝ) / 4 + 1 / 4 = -(1 : ℝ) / 2 by norm_num]
            exact mul_le_mul_of_nonneg_left hz0_exp (by positivity)
        _ = (C_w * Real.exp (-u)) * (q' : ℝ) ^ (-(1 : ℝ) / 2) := by ring
    dsimp only [W₂]
    linarith [show ((4 / 5 : ℝ) ^ L₁ + C_w * Real.exp (-u)) * (q' : ℝ) ^ (-(1 : ℝ) / 2) =
      (4 / 5 : ℝ) ^ L₁ * (q' : ℝ) ^ (-(1 : ℝ) / 2) + (C_w * Real.exp (-u)) * (q' : ℝ) ^ (-(1 : ℝ) / 2) by ring]
  have hcov := sum_r0Star_bad_le_of_div_cover (show 16 ≤ N by omega) (Finset.filter_subset _ _)
    (by norm_num : (0 : ℝ) < 1) hcover
  have hms := hk₂ k hk2 𝒟₂ h𝒟₂_prop W₂ (by dsimp only [W₂]; positivity) hW_bound
  have hcomb : 16 * C_div *
      ((∑ d ∈ 𝒟₂, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) +
        (g : ℝ) ^ ((1 : ℝ) / 50) * W₂ + (N : ℝ) ^ (-(1 : ℝ) / 10000)) ≤ 1 / 20 := by
    have h1 : 16 * C_div * ((4 / 5 : ℝ) ^ L₁ + (g : ℝ) ^ ((1 : ℝ) / 50) * W₂) ≤
        K_b2 * ((4 / 5 : ℝ) ^ L₁ + Real.exp (-u)) := by
      dsimp only [W₂, K_b2]
      have hdiff : 16 * C_div * (1 + (g : ℝ) ^ ((1 : ℝ) / 50) * (1 + C_w)) * ((4 / 5 : ℝ) ^ L₁ + Real.exp (-u)) -
          16 * C_div * ((4 / 5 : ℝ) ^ L₁ + (g : ℝ) ^ ((1 : ℝ) / 50) * ((4 / 5 : ℝ) ^ L₁ + C_w * Real.exp (-u))) =
          16 * C_div * ((g : ℝ) ^ ((1 : ℝ) / 50) * C_w * (4 / 5 : ℝ) ^ L₁ +
            (1 + (g : ℝ) ^ ((1 : ℝ) / 50)) * Real.exp (-u)) := by ring
      have hdiff_nn : 0 ≤ 16 * C_div * ((g : ℝ) ^ ((1 : ℝ) / 50) * C_w * (4 / 5 : ℝ) ^ L₁ +
          (1 + (g : ℝ) ^ ((1 : ℝ) / 50)) * Real.exp (-u)) := by positivity
      linarith
    have h2 : 16 * C_div * (∑ d ∈ 𝒟₂, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) ≤
        16 * C_div * (4 / 5 : ℝ) ^ L₁ :=
      mul_le_mul_of_nonneg_left hmain_sum (by positivity)
    linarith
  have hlogN_sq_pos : 0 < (Real.log (N : ℝ)) ^ 2 := sq_pos_of_pos (Real.log_pos (by exact_mod_cast (show 1 < N by omega)))
  calc (∑ n ∈ B₂, (r0Star N n : ℝ))
      ≤ (16 / (1 * (Real.log (N : ℝ)) ^ 2)) * ∑ d ∈ 𝒟₂, repLambda P (topBoxDiv g b k d) := hcov
    _ ≤ (16 / (Real.log (N : ℝ)) ^ 2) * (C_div * ((topBox g b k).card : ℝ) *
          ((∑ d ∈ 𝒟₂, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) +
            (g : ℝ) ^ ((1 : ℝ) / 50) * W₂ + (N : ℝ) ^ (-(1 : ℝ) / 10000))) := by
        rw [one_mul]; exact mul_le_mul_of_nonneg_left hms (by positivity)
    _ = (16 * C_div * ((∑ d ∈ 𝒟₂, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) +
          (g : ℝ) ^ ((1 : ℝ) / 50) * W₂ + (N : ℝ) ^ (-(1 : ℝ) / 10000))) *
          ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
    _ ≤ (1 / 20 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcomb (Nat.cast_nonneg _)) hlogN_sq_pos.le

/-! ## Bad Set 5 (`B₃`): Too Many Prime Factors in `(z₁, D]` -/

lemma sum_r0Star_B3_le (hGRH : GRH)
    {g₁ : ℕ} (hg₁25 : 25 ≤ g₁)
    (hg₁_prop : ∀ g : ℕ, g₁ ≤ g →
      10 + 2 * Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 100) ∧
      8 + Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 16000) ∧
      (g : ℝ) / ((g : ℝ) - 1) ≤ (g : ℝ) ^ ((1 : ℝ) / 16000)) :
    ∀ g b : ℕ, g₁ ≤ g → b < g →
      ∃ k_3 : ℕ, 20 ≤ k_3 ∧ ∀ k : ℕ, k_3 ≤ k →
        let N := g ^ k
        let D := D_param N
        let z₁ := z1_param N
        let M₃ := M3_param N
        let B₃ := (topBox g b k).filter (fun n =>
          0 < r0Star N n ∧ M₃ ≤ (rangePart n (fun p => z₁ < (p : ℝ) ∧ (p : ℝ) ≤ (D : ℝ))).primeFactors.card)
        (∑ n ∈ B₃, (r0Star N n : ℝ)) ≤
          (1 / 20 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨C_div, hCdiv_pos, hmaster⟩ := master_divisor_sum_bound hGRH hg₁25 hg₁_prop
  obtain ⟨C4, hC4_pos, hC4⟩ := card_divisors_le_rpow ((1 : ℝ) / 4) (by norm_num)
  obtain ⟨C_m, hCm_pos, hCm⟩ := sum_inv_prime_mod4_one_asymptotic hGRH
  intro g b hg hb
  obtain ⟨k₂, hk₂20, hk₂⟩ := hmaster g b hg hb
  have hg25 : 25 ≤ g := hg₁25.trans hg
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
  have htend_gk : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa [Nat.cast_pow] using tendsto_pow_atTop_atTop_of_one_lt hg_gt1
  have htend_logN : Tendsto (fun k : ℕ => Real.log ((g ^ k : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp htend_gk
  have htend_lllN : Tendsto (fun k : ℕ => Real.log (Real.log (Real.log ((g ^ k : ℕ) : ℝ)))) atTop atTop :=
    tendsto_log_log_log_pow (by omega)
  let K_3 : ℝ := 16 * C_div * (1 + (g : ℝ) ^ ((1 : ℝ) / 50))
  let K_3c : ℝ := 16 * C_div * ((1 + (g : ℝ) ^ ((1 : ℝ) / 50)) * (5 * C_m) + (g : ℝ) ^ ((1 : ℝ) / 50) * (4 * C4) + 1)
  have hk_ev : ∀ᶠ k : ℕ in atTop,
      k₂ ≤ k ∧
      256 ≤ g ^ k ∧
      10 ≤ (D_param (g ^ k) : ℝ) ∧
      25 ≤ z1_param (g ^ k) ∧
      1 ≤ L1_param (g ^ k) ∧
      1 ≤ M3_param (g ^ k) ∧
      (K_3 * ((21 / 20 : ℝ) * Real.log (L1_param (g ^ k) : ℝ)) + K_3c) / (M3_param (g ^ k) : ℝ) ≤ 1 / 20 := by
    have hlogD_big : ∀ᶠ k : ℕ in atTop,
        Real.log ((g ^ k : ℕ) : ℝ) / 10000 ≤ Real.log (D_param (g ^ k) : ℝ) ∧
        10 ≤ (D_param (g ^ k) : ℝ) := by
      have ht_D : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8000)) atTop atTop :=
        (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8000)).comp htend_gk
      filter_upwards [ht_D.eventually_ge_atTop 22, htend_logN.eventually_ge_atTop 100000] with k hD22 hlog10
      have hD_ge : ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8000) / 2 ≤ (D_param (g ^ k) : ℝ) := by
        have := Nat.lt_floor_add_one (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8000)); dsimp only [D_param]; linarith
      refine ⟨?_, by linarith⟩
      have h1 : Real.log (((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8000) / 2) ≤ Real.log (D_param (g ^ k) : ℝ) :=
        Real.log_le_log (by positivity) hD_ge
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow (by positivity)] at h1
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hz1_big : ∀ᶠ k : ℕ in atTop, 25 ≤ z1_param (g ^ k) ∧ 1 ≤ L1_param (g ^ k) := by
      -- log(z₁) = log(D) / L₁ ≥ (log N / 10000) / (5 log log log N) ≥ 25 eventually
      have hll_o := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num : (0 : ℝ) < 1 / 2000000)
      filter_upwards [hlogD_big, htend_logN.eventually hll_o, htend_logN.eventually_ge_atTop 1000000,
        htend_lllN.eventually_ge_atTop 10] with k ⟨hlogD, hD10⟩ hlo hlog10 hlll10
      set N := g ^ k
      have hL1_ge : 4 * Real.log (Real.log (Real.log (N : ℝ))) ≤ (L1_param N : ℝ) := Nat.le_ceil _
      have hL1_lt : (L1_param N : ℝ) < 4 * Real.log (Real.log (Real.log (N : ℝ))) + 1 := Nat.ceil_lt_add_one (by linarith)
      have hL1_1 : 1 ≤ L1_param N := by
        have : (1 : ℝ) ≤ (L1_param N : ℝ) := by linarith
        exact_mod_cast this
      have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := by
        have := Real.log_pos (by linarith : (1 : ℝ) < Real.log (N : ℝ)); exact this
      rw [Real.norm_of_nonneg hll_pos.le, Real.norm_of_nonneg (by positivity)] at hlo
      have hlll_le_ll : Real.log (Real.log (Real.log (N : ℝ))) ≤ Real.log (Real.log (N : ℝ)) := by
        linarith [Real.log_le_sub_one_of_pos hll_pos]
      have hlogz1 : 25 ≤ Real.log (z1_param N) := by
        dsimp only [z1_param]
        rw [Real.log_rpow (by linarith), one_div_mul_eq_div, le_div_iff₀ (by linarith)]
        have hsqrt : (Real.log (N : ℝ)) ^ ((1 : ℝ) / 2) ≤ Real.log (N : ℝ) :=
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans_eq (Real.rpow_one _)
        linarith
      have hz_eq : z1_param N = Real.exp (Real.log (z1_param N)) :=
        (Real.exp_log (Real.rpow_pos_of_pos (by linarith) _)).symm
      refine ⟨?_, hL1_1⟩
      rw [hz_eq]
      exact (by linarith [Real.add_one_le_exp (25 : ℝ)] : (25 : ℝ) ≤ Real.exp 25).trans (Real.exp_le_exp.mpr hlogz1)
    have hM3_ratio : ∀ᶠ k : ℕ in atTop,
        1 ≤ M3_param (g ^ k) ∧
        (K_3 * ((21 / 20 : ℝ) * Real.log (L1_param (g ^ k) : ℝ)) + K_3c) / (M3_param (g ^ k) : ℝ) ≤ 1 / 20 := by
      have hK3_pos : 0 < K_3 := by dsimp only [K_3]; positivity
      have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).bound
        (by positivity : (0 : ℝ) < 1 / (200 * K_3 * 5))
      filter_upwards [htend_lllN.eventually_ge_atTop (max 10 (100 * K_3c)),
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 5) htend_lllN).eventually ho] with k hlll hlo
      set lll := Real.log (Real.log (Real.log ((g ^ k : ℕ) : ℝ)))
      have hlll10 : 10 ≤ lll := (le_max_left _ _).trans hlll
      have hlll_C : 100 * K_3c ≤ lll := (le_max_right _ _).trans hlll
      have hM3_ge : (1 / 2 : ℝ) * lll ≤ (M3_param (g ^ k) : ℝ) := Nat.le_ceil _
      have hM3_1 : 1 ≤ M3_param (g ^ k) := by
        have : (1 : ℝ) ≤ (M3_param (g ^ k) : ℝ) := by linarith
        exact_mod_cast this
      have hL1_le : (L1_param (g ^ k) : ℝ) ≤ 5 * lll := by
        have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ 4 * lll)
        dsimp only [L1_param]; linarith
      have hlogL1 : Real.log (L1_param (g ^ k) : ℝ) ≤ Real.log (5 * lll) :=
        Real.log_le_log (by
          have : 4 * lll ≤ (L1_param (g ^ k) : ℝ) := Nat.le_ceil _; linarith) hL1_le
      have hlog5_nn : 0 ≤ Real.log (5 * lll) := Real.log_nonneg (by linarith)
      rw [Real.norm_of_nonneg hlog5_nn, Real.rpow_one, Real.norm_of_nonneg (by linarith)] at hlo
      have hterm1 : K_3 * ((21 / 20 : ℝ) * Real.log (L1_param (g ^ k) : ℝ)) ≤ (1 / 80 : ℝ) * lll := by
        have h1 : K_3 * Real.log (L1_param (g ^ k) : ℝ) ≤ K_3 * ((1 / (200 * K_3 * 5)) * (5 * lll)) :=
          mul_le_mul_of_nonneg_left (hlogL1.trans hlo) hK3_pos.le
        have h2 : K_3 * ((1 / (200 * K_3 * 5)) * (5 * lll)) = (1 / 200 : ℝ) * lll := by
          field_simp [hK3_pos.ne']
        have h3 : K_3 * ((21 / 20 : ℝ) * Real.log (L1_param (g ^ k) : ℝ)) =
            (21 / 20 : ℝ) * (K_3 * Real.log (L1_param (g ^ k) : ℝ)) := by ring
        linarith
      refine ⟨hM3_1, ?_⟩
      rw [div_le_iff₀ (by linarith)]
      linarith
    filter_upwards [Filter.eventually_ge_atTop k₂, htend_gk.eventually_ge_atTop 256,
      hlogD_big, hz1_big, hM3_ratio] with k hk2 h256 ⟨_, hD10⟩ ⟨hz25, hL1_1⟩ ⟨hM3_1, hrat⟩
    exact ⟨hk2, by exact_mod_cast h256, hD10, hz25, hL1_1, hM3_1, hrat⟩
  obtain ⟨k_3, hk_3⟩ := Filter.eventually_atTop.mp hk_ev
  refine ⟨k_3, hk₂20.trans (hk_3 k_3 le_rfl).1, fun k hk => ?_⟩
  dsimp only
  obtain ⟨hk2, hN256, hD10, hz25, hL1_1, hM3_1, hrat_M3⟩ := hk_3 k hk
  set N := g ^ k
  set P := Nat.sqrt N
  set D := D_param N
  set Q₀ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 256))
  set L₁ := L1_param N
  set z₁ := z1_param N
  set M₃ := M3_param N
  set B₃ := (topBox g b k).filter (fun n =>
    0 < r0Star N n ∧ M₃ ≤ (rangePart n (fun p => z₁ < (p : ℝ) ∧ (p : ℝ) ≤ (D : ℝ))).primeFactors.card)
  set 𝒟₃ := (Finset.Icc 1 D).filter (fun (p : ℕ) => p.Prime ∧ p % 4 = 1 ∧ z₁ < (p : ℝ))
  have h𝒟₃_prop : ∀ p ∈ 𝒟₃, 1 ≤ p ∧ p ≤ D ∧ Odd p := fun p hp => by
    obtain ⟨hI, _, hp4, _⟩ := Finset.mem_filter.mp hp
    exact ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2, Nat.odd_iff.mpr (by omega)⟩
  have hcover : ∀ n ∈ B₃, (M₃ : ℝ) ≤ ∑ p ∈ 𝒟₃, if p ∣ n then (1 : ℝ) else 0 := by
    intro n hn
    obtain ⟨_, hr0_pos, hcard_ge⟩ := Finset.mem_filter.mp hn
    have hprops := r0Star_pos_props hN256 hr0_pos
    have hn_ne0 : n ≠ 0 := Nat.ne_of_gt hprops.1
    set n₃ := rangePart n (fun p => z₁ < (p : ℝ) ∧ (p : ℝ) ≤ (D : ℝ))
    have hsub : n₃.primeFactors ⊆ 𝒟₃.filter (fun p => p ∣ n) := by
      intro p hp
      have hm := (rangePart_primeFactors hn_ne0 (fun p => z₁ < (p : ℝ) ∧ (p : ℝ) ≤ (D : ℝ))) ▸ hp
      obtain ⟨hp_n, hp_gt, hp_le⟩ := Finset.mem_filter.mp hm
      have hpr := Nat.prime_of_mem_primeFactors hp_n
      have hp4 : p % 4 = 1 := by
        rcases hprops.2.2.2 p hp_n with rfl | h1
        · norm_num at hp_gt; linarith
        · exact h1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, by exact_mod_cast hp_le⟩, hpr, hp4, hp_gt⟩,
         Nat.dvd_of_mem_primeFactors hp_n⟩
    have hsum_eq : (∑ p ∈ 𝒟₃, if p ∣ n then (1 : ℝ) else 0) = ((𝒟₃.filter (fun p => p ∣ n)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq]
    exact_mod_cast (hcard_ge.trans (Finset.card_le_card hsub))
  -- Main sum ≤ (21/20) log L₁ + 5 C_m
  set S₃_ub : ℝ := (21 / 20 : ℝ) * Real.log (L₁ : ℝ) + 5 * C_m
  have hmain_sum : (∑ p ∈ 𝒟₃, (2 : ℝ) ^ p.primeFactors.card / (Nat.totient p : ℝ)) ≤ S₃_ub := by
    have hpt : ∀ p ∈ 𝒟₃, (2 : ℝ) ^ p.primeFactors.card / (Nat.totient p : ℝ) ≤ (21 / 10 : ℝ) * (1 / (p : ℝ)) := by
      intro p hp
      obtain ⟨_, hpr, _, hp_gt⟩ := Finset.mem_filter.mp hp
      have hp25 : (25 : ℝ) < (p : ℝ) := lt_of_le_of_lt hz25 hp_gt
      rw [hpr.primeFactors, Finset.card_singleton, pow_one, Nat.totient_prime hpr, Nat.cast_sub hpr.pos, Nat.cast_one]
      rw [show (21 / 10 : ℝ) * (1 / (p : ℝ)) = 21 / (10 * (p : ℝ)) by ring,
        div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    set Q_z1 := (Finset.Icc 1 (Nat.floor z₁)).filter (fun (p : ℕ) => p.Prime ∧ p % 4 = 1)
    set Q_D := (Finset.Icc 1 D).filter (fun (p : ℕ) => p.Prime ∧ p % 4 = 1)
    have hz1_le_D : z₁ ≤ (D : ℝ) := by
      dsimp only [z₁, z1_param]
      have h1 : (1 : ℝ) / (L₁ : ℝ) ≤ 1 := by
        rw [div_le_one (by exact_mod_cast hL1_1)]; exact_mod_cast hL1_1
      exact (Real.rpow_le_rpow_of_exponent_le (by linarith) h1).trans_eq (Real.rpow_one _)
    have hdisj : Disjoint Q_z1 𝒟₃ := by
      rw [Finset.disjoint_left]; intro p h1 h2
      have hle : (p : ℝ) ≤ z₁ := (Nat.le_floor_iff (by linarith)).mp (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
      linarith [(Finset.mem_filter.mp h2).2.2.2]
    have hunion : Q_z1 ∪ 𝒟₃ = Q_D := by
      have hfl_le_D : Nat.floor z₁ ≤ D := by exact_mod_cast (Nat.floor_le (by linarith : 0 ≤ z₁)).trans hz1_le_D
      ext p; simp only [Finset.mem_union, Q_z1, 𝒟₃, Q_D, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro (⟨⟨h1, h2⟩, hpr, h4⟩ | ⟨⟨h1, h2⟩, hpr, h4, _⟩)
        · exact ⟨⟨h1, h2.trans hfl_le_D⟩, hpr, h4⟩
        · exact ⟨⟨h1, h2⟩, hpr, h4⟩
      · rintro ⟨⟨h1, h2⟩, hpr, h4⟩
        by_cases hle : (p : ℝ) ≤ z₁
        · exact Or.inl ⟨⟨h1, (Nat.le_floor_iff (by linarith)).mpr hle⟩, hpr, h4⟩
        · exact Or.inr ⟨⟨h1, h2⟩, hpr, h4, lt_of_not_ge hle⟩
    have hsum_diff : (∑ p ∈ 𝒟₃, (1 : ℝ) / (p : ℝ)) =
        (∑ p ∈ Q_D, (1 : ℝ) / (p : ℝ)) - (∑ p ∈ Q_z1, (1 : ℝ) / (p : ℝ)) := by
      have h := Finset.sum_union (f := fun (p : ℕ) => (1 : ℝ) / (p : ℝ)) hdisj
      rw [hunion] at h; linarith
    have hmD := hCm (D : ℝ) (by linarith); rw [Nat.floor_natCast] at hmD
    have hm1 := hCm z₁ (by linarith)
    have hdiff_ll : Real.log (Real.log (D : ℝ)) - Real.log (Real.log z₁) = Real.log (L₁ : ℝ) := by
      have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by linarith)
      have hlogz1_pos : 0 < Real.log z₁ := Real.log_pos (by linarith)
      have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast hL1_1
      have h1 : Real.log z₁ = Real.log (D : ℝ) / (L₁ : ℝ) := by
        dsimp only [z₁, z1_param]; rw [Real.log_rpow (by linarith)]; ring
      rw [← Real.log_div hlogD_pos.ne' hlogz1_pos.ne', h1]
      congr 1; field_simp [hlogD_pos.ne', hL1_pos.ne']
    have hinv_le : (∑ p ∈ 𝒟₃, (1 : ℝ) / (p : ℝ)) ≤ (1 / 2 : ℝ) * Real.log (L₁ : ℝ) + 2 * C_m := by
      have hD_hi := (abs_le.mp hmD).2
      have hz_lo := (abs_le.mp hm1).1
      linarith
    calc (∑ p ∈ 𝒟₃, (2 : ℝ) ^ p.primeFactors.card / (Nat.totient p : ℝ))
        ≤ ∑ p ∈ 𝒟₃, (21 / 10 : ℝ) * (1 / (p : ℝ)) := Finset.sum_le_sum hpt
      _ = (21 / 10 : ℝ) * ∑ p ∈ 𝒟₃, (1 : ℝ) / (p : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ (21 / 10 : ℝ) * ((1 / 2 : ℝ) * Real.log (L₁ : ℝ) + 2 * C_m) :=
          mul_le_mul_of_nonneg_left hinv_le (by norm_num)
      _ ≤ S₃_ub := by dsimp only [S₃_ub]; linarith
  -- W bound: W₃ := S₃_ub + 4 * C4
  let W₃ : ℝ := S₃_ub + 4 * C4
  have hW_bound : ∀ q' ∈ Finset.Icc 2 (Q₀ * D),
      (∑ p ∈ 𝒟₃, ((2 : ℝ) ^ p.primeFactors.card / (Nat.totient p : ℝ)) *
        ((q' / Nat.gcd q' p : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) ≤
      W₃ * (q' : ℝ) ^ (-(1 : ℝ) / 2) := by
    intro q' hq'
    have hq'1 : 1 ≤ q' := by have := (Finset.mem_Icc.mp hq').1; omega
    have hq'pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'1
    have hq'ge1 : (1 : ℝ) ≤ (q' : ℝ) := by exact_mod_cast hq'1
    have hsplit := (Finset.sum_filter_add_sum_filter_not 𝒟₃ (fun p => Nat.gcd q' p = 1)
      (fun p => ((2 : ℝ) ^ p.primeFactors.card / (Nat.totient p : ℝ)) *
        ((q' / Nat.gcd q' p : ℕ) : ℝ) ^ (-(3 : ℝ) / 4))).symm
    rw [hsplit]
    have hpart1 : (∑ p ∈ 𝒟₃.filter (fun p => Nat.gcd q' p = 1),
          ((2 : ℝ) ^ p.primeFactors.card / (Nat.totient p : ℝ)) *
            ((q' / Nat.gcd q' p : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) ≤
        S₃_ub * (q' : ℝ) ^ (-(1 : ℝ) / 2) := by
      have heq : (∑ p ∈ 𝒟₃.filter (fun p => Nat.gcd q' p = 1),
          ((2 : ℝ) ^ p.primeFactors.card / (Nat.totient p : ℝ)) *
            ((q' / Nat.gcd q' p : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) =
          (∑ p ∈ 𝒟₃.filter (fun p => Nat.gcd q' p = 1), (2 : ℝ) ^ p.primeFactors.card / (Nat.totient p : ℝ)) *
            (q' : ℝ) ^ (-(3 : ℝ) / 4) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2, Nat.div_one])
      rw [heq]
      have hsub := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun p => (2 : ℝ) ^ p.primeFactors.card / (Nat.totient p : ℝ))
        (Finset.filter_subset (fun p => Nat.gcd q' p = 1) 𝒟₃) (fun _ _ _ => by positivity)
      have hrpow : (q' : ℝ) ^ (-(3 : ℝ) / 4) ≤ (q' : ℝ) ^ (-(1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hq'ge1 (by norm_num)
      have hS3_nn : 0 ≤ S₃_ub := by
        dsimp only [S₃_ub]; have : 0 ≤ Real.log (L₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hL1_1); positivity
      exact mul_le_mul (hsub.trans hmain_sum) hrpow (by positivity) hS3_nn
    have hpart2 : (∑ p ∈ 𝒟₃.filter (fun p => Nat.gcd q' p ≠ 1),
          ((2 : ℝ) ^ p.primeFactors.card / (Nat.totient p : ℝ)) *
            ((q' / Nat.gcd q' p : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) ≤
        (4 * C4) * (q' : ℝ) ^ (-(1 : ℝ) / 2) := by
      have hterm2 : ∀ p ∈ 𝒟₃.filter (fun p => Nat.gcd q' p ≠ 1),
          ((2 : ℝ) ^ p.primeFactors.card / (Nat.totient p : ℝ)) *
            ((q' / Nat.gcd q' p : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) ≤
          4 * (q' : ℝ) ^ (-(3 : ℝ) / 4) := by
        intro p hp
        obtain ⟨hp3, _⟩ := Finset.mem_filter.mp hp
        obtain ⟨_, hpr, _, hp_gt⟩ := Finset.mem_filter.mp hp3
        have hp25 : (25 : ℝ) < (p : ℝ) := lt_of_le_of_lt hz25 hp_gt
        have hg_le : (Nat.gcd q' p : ℝ) ≤ (p : ℝ) := by exact_mod_cast Nat.le_of_dvd hpr.pos (Nat.gcd_dvd_right _ _)
        have hdiv_eq : ((q' / Nat.gcd q' p : ℕ) : ℝ) = (q' : ℝ) / (Nat.gcd q' p : ℝ) := by
          have hg_pos : (0 : ℝ) < (Nat.gcd q' p : ℝ) := by exact_mod_cast Nat.gcd_pos_of_pos_left _ hq'1
          rw [eq_div_iff hg_pos.ne']; exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
        have hpow_g : ((q' / Nat.gcd q' p : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) ≤
            (q' : ℝ) ^ (-(3 : ℝ) / 4) * (p : ℝ) := by
          rw [hdiv_eq, Real.div_rpow hq'pos.le (Nat.cast_nonneg _), div_eq_mul_inv,
            ← Real.rpow_neg (Nat.cast_nonneg _), show -(-(3 : ℝ) / 4) = (3 : ℝ) / 4 by ring]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (Nat.gcd q' p : ℝ) ^ ((3 : ℝ) / 4)
              ≤ (p : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow (Nat.cast_nonneg _) hg_le (by norm_num)
            _ ≤ (p : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = (p : ℝ) := Real.rpow_one _
        rw [hpr.primeFactors, Finset.card_singleton, pow_one, Nat.totient_prime hpr, Nat.cast_sub hpr.pos, Nat.cast_one]
        have hratio : 2 / ((p : ℝ) - 1) * (p : ℝ) ≤ 4 := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; linarith
        have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        calc (2 / ((p : ℝ) - 1)) * ((q' / Nat.gcd q' p : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)
            ≤ (2 / ((p : ℝ) - 1)) * ((q' : ℝ) ^ (-(3 : ℝ) / 4) * (p : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow_g (by positivity)
          _ = (2 / ((p : ℝ) - 1) * (p : ℝ)) * (q' : ℝ) ^ (-(3 : ℝ) / 4) := by ring
          _ ≤ 4 * (q' : ℝ) ^ (-(3 : ℝ) / 4) := mul_le_mul_of_nonneg_right hratio (by positivity)
      have hsub_div : 𝒟₃.filter (fun p => Nat.gcd q' p ≠ 1) ⊆ q'.divisors := by
        intro p hp
        obtain ⟨hp3, hne1⟩ := Finset.mem_filter.mp hp
        have hpr := (Finset.mem_filter.mp hp3).2.1
        have hp_dvd : p ∣ q' := by
          by_contra hndvd
          exact hne1 (hpr.coprime_iff_not_dvd.mpr hndvd).symm.gcd_eq_one
        exact Nat.mem_divisors.mpr ⟨hp_dvd, by omega⟩
      calc (∑ p ∈ 𝒟₃.filter (fun p => Nat.gcd q' p ≠ 1),
              ((2 : ℝ) ^ p.primeFactors.card / (Nat.totient p : ℝ)) *
                ((q' / Nat.gcd q' p : ℕ) : ℝ) ^ (-(3 : ℝ) / 4))
          ≤ ∑ _p ∈ 𝒟₃.filter (fun p => Nat.gcd q' p ≠ 1), (4 * (q' : ℝ) ^ (-(3 : ℝ) / 4)) :=
            Finset.sum_le_sum hterm2
        _ = ((𝒟₃.filter (fun p => Nat.gcd q' p ≠ 1)).card : ℝ) * (4 * (q' : ℝ) ^ (-(3 : ℝ) / 4)) := by simp
        _ ≤ (q'.divisors.card : ℝ) * (4 * (q' : ℝ) ^ (-(3 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub_div) (by positivity)
        _ ≤ (C4 * (q' : ℝ) ^ ((1 : ℝ) / 4)) * (4 * (q' : ℝ) ^ (-(3 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right (hC4 q' hq'1) (by positivity)
        _ = (4 * C4) * ((q' : ℝ) ^ ((1 : ℝ) / 4) * (q' : ℝ) ^ (-(3 : ℝ) / 4)) := by ring
        _ = (4 * C4) * (q' : ℝ) ^ (-(1 : ℝ) / 2) := by rw [← Real.rpow_add hq'pos]; congr 2; norm_num
    dsimp only [W₃]
    linarith [show (S₃_ub + 4 * C4) * (q' : ℝ) ^ (-(1 : ℝ) / 2) =
      S₃_ub * (q' : ℝ) ^ (-(1 : ℝ) / 2) + (4 * C4) * (q' : ℝ) ^ (-(1 : ℝ) / 2) by ring]
  have hM3_pos : (0 : ℝ) < (M₃ : ℝ) := by exact_mod_cast hM3_1
  have hcov := sum_r0Star_bad_le_of_div_cover (show 16 ≤ N by omega) (Finset.filter_subset _ _) hM3_pos hcover
  have hW3_nn : 0 ≤ W₃ := by
    dsimp only [W₃, S₃_ub]; have : 0 ≤ Real.log (L₁ : ℝ) := Real.log_nonneg (by exact_mod_cast hL1_1); positivity
  have hms := hk₂ k hk2 𝒟₃ h𝒟₃_prop W₃ hW3_nn hW_bound
  have hN_rpow1 : (N : ℝ) ^ (-(1 : ℝ) / 10000) ≤ 1 := by
    rw [show -(1 : ℝ) / 10000 = -((1 : ℝ) / 10000) by ring, Real.rpow_neg (by positivity)]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num))
  have hcomb : (16 * C_div *
      ((∑ p ∈ 𝒟₃, (2 : ℝ) ^ p.primeFactors.card / (Nat.totient p : ℝ)) +
        (g : ℝ) ^ ((1 : ℝ) / 50) * W₃ + (N : ℝ) ^ (-(1 : ℝ) / 10000))) / (M₃ : ℝ) ≤ 1 / 20 := by
    have hnum : 16 * C_div * ((∑ p ∈ 𝒟₃, (2 : ℝ) ^ p.primeFactors.card / (Nat.totient p : ℝ)) +
        (g : ℝ) ^ ((1 : ℝ) / 50) * W₃ + (N : ℝ) ^ (-(1 : ℝ) / 10000)) ≤
        K_3 * ((21 / 20 : ℝ) * Real.log (L₁ : ℝ)) + K_3c := by
      have h1 : (∑ p ∈ 𝒟₃, (2 : ℝ) ^ p.primeFactors.card / (Nat.totient p : ℝ)) +
          (g : ℝ) ^ ((1 : ℝ) / 50) * W₃ + (N : ℝ) ^ (-(1 : ℝ) / 10000) ≤
          S₃_ub + (g : ℝ) ^ ((1 : ℝ) / 50) * (S₃_ub + 4 * C4) + 1 := by
        dsimp only [W₃]; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 16 * C_div)
      have heq : 16 * C_div * (S₃_ub + (g : ℝ) ^ ((1 : ℝ) / 50) * (S₃_ub + 4 * C4) + 1) =
          K_3 * ((21 / 20 : ℝ) * Real.log (L₁ : ℝ)) + K_3c := by
        dsimp only [S₃_ub, K_3, K_3c]; ring
      linarith
    exact (div_le_div_of_nonneg_right hnum hM3_pos.le).trans hrat_M3
  have hlogN_sq_pos : 0 < (Real.log (N : ℝ)) ^ 2 := sq_pos_of_pos (Real.log_pos (by exact_mod_cast (show 1 < N by omega)))
  calc (∑ n ∈ B₃, (r0Star N n : ℝ))
      ≤ (16 / ((M₃ : ℝ) * (Real.log (N : ℝ)) ^ 2)) * ∑ p ∈ 𝒟₃, repLambda P (topBoxDiv g b k p) := hcov
    _ ≤ (16 / ((M₃ : ℝ) * (Real.log (N : ℝ)) ^ 2)) * (C_div * ((topBox g b k).card : ℝ) *
          ((∑ p ∈ 𝒟₃, (2 : ℝ) ^ p.primeFactors.card / (Nat.totient p : ℝ)) +
            (g : ℝ) ^ ((1 : ℝ) / 50) * W₃ + (N : ℝ) ^ (-(1 : ℝ) / 10000))) :=
        mul_le_mul_of_nonneg_left hms (by positivity)
    _ = ((16 * C_div * ((∑ p ∈ 𝒟₃, (2 : ℝ) ^ p.primeFactors.card / (Nat.totient p : ℝ)) +
          (g : ℝ) ^ ((1 : ℝ) / 50) * W₃ + (N : ℝ) ^ (-(1 : ℝ) / 10000))) / (M₃ : ℝ)) *
          ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
    _ ≤ (1 / 20 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcomb (Nat.cast_nonneg _)) hlogN_sq_pos.le

/-! ## Bad Set 6 (`B₄`): Large Divisor Count on the `z₀`-Smooth Part `n₁ ≤ D` -/

lemma sum_r0Star_B4_le (hGRH : GRH)
    {g₁ : ℕ} (hg₁25 : 25 ≤ g₁)
    (hg₁_prop : ∀ g : ℕ, g₁ ≤ g →
      10 + 2 * Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 100) ∧
      8 + Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 16000) ∧
      (g : ℝ) / ((g : ℝ) - 1) ≤ (g : ℝ) ^ ((1 : ℝ) / 16000)) :
    ∀ g b : ℕ, g₁ ≤ g → b < g →
      ∃ k_4 : ℕ, 20 ≤ k_4 ∧ ∀ k : ℕ, k_4 ≤ k →
        let N := g ^ k
        let D := D_param N
        let z₀ := z0_param N
        let T₁ := T1_param N
        let B₄ := (topBox g b k).filter (fun n =>
          0 < r0Star N n ∧
          rangePart n (fun p => p ≠ 2 ∧ (p : ℝ) ≤ z₀) ≤ D ∧
          T₁ < ((rangePart n (fun p => p ≠ 2 ∧ (p : ℝ) ≤ z₀)).divisors.card : ℝ))
        (∑ n ∈ B₄, (r0Star N n : ℝ)) ≤
          (1 / 20 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  obtain ⟨C_div, hCdiv_pos, hmaster⟩ := master_divisor_sum_bound hGRH hg₁25 hg₁_prop
  obtain ⟨C_w, hCw_pos, hCw⟩ := gcd_sum_weight_rpow_le
  obtain ⟨C_4s, hC4s_pos, hC4s⟩ := sum_two_p_div_sub_one_sq_le hGRH
  intro g b hg hb
  obtain ⟨k₂, hk₂20, hk₂⟩ := hmaster g b hg hb
  have hg25 : 25 ≤ g := hg₁25.trans hg
  have hg_gt1 : (1 : ℝ) < (g : ℝ) := by exact_mod_cast (show 1 < g by omega)
  have htend_gk : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ)) atTop atTop := by
    simpa [Nat.cast_pow] using tendsto_pow_atTop_atTop_of_one_lt hg_gt1
  have htend_logN : Tendsto (fun k : ℕ => Real.log ((g ^ k : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp htend_gk
  have htend_llN : Tendsto (fun k : ℕ => Real.log (Real.log ((g ^ k : ℕ) : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp htend_logN
  let K_4 : ℝ := 16 * C_div * ((1 + (g : ℝ) ^ ((1 : ℝ) / 50) * C_w) * Real.exp C_4s + 1)
  have hk_ev : ∀ᶠ k : ℕ in atTop,
      k₂ ≤ k ∧
      256 ≤ g ^ k ∧
      4 ≤ D_param (g ^ k) ∧
      2 ≤ Real.log ((g ^ k : ℕ) : ℝ) ∧
      20 * K_4 ≤ (Real.log (Real.log ((g ^ k : ℕ) : ℝ))) ^ ((1 : ℝ) / 10) := by
    have ht_D : Tendsto (fun k : ℕ => ((g ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / 8000)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 8000)).comp htend_gk
    have ht_ll10 : Tendsto (fun k : ℕ => (Real.log (Real.log ((g ^ k : ℕ) : ℝ))) ^ ((1 : ℝ) / 10)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp htend_llN
    filter_upwards [Filter.eventually_ge_atTop k₂, htend_gk.eventually_ge_atTop 256,
      ht_D.eventually_ge_atTop 10, htend_logN.eventually_ge_atTop 2,
      ht_ll10.eventually_ge_atTop (max 1 (20 * K_4))] with k hk2 h256 hD10 hlog2 hll10
    have hD4 : 4 ≤ D_param (g ^ k) := (Nat.le_floor_iff (by positivity)).mpr (by linarith)
    exact ⟨hk2, by exact_mod_cast h256, hD4, hlog2, (le_max_right 1 (20 * K_4)).trans hll10⟩
  obtain ⟨k_4, hk_4⟩ := Filter.eventually_atTop.mp hk_ev
  refine ⟨k_4, hk₂20.trans (hk_4 k_4 le_rfl).1, fun k hk => ?_⟩
  dsimp only
  obtain ⟨hk2, hN256, hD4, hlogN2, hll10⟩ := hk_4 k hk
  set N := g ^ k
  set P := Nat.sqrt N
  set D := D_param N
  set Q₀ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 256))
  set z₀ := z0_param N
  set T₁ := T1_param N
  set B₄ := (topBox g b k).filter (fun n =>
    0 < r0Star N n ∧
    rangePart n (fun p => p ≠ 2 ∧ (p : ℝ) ≤ z₀) ≤ D ∧
    T₁ < ((rangePart n (fun p => p ≠ 2 ∧ (p : ℝ) ≤ z₀)).divisors.card : ℝ))
  set 𝒟₄ := (Finset.Icc 1 D).filter (fun (d : ℕ) => Odd d ∧ ∀ (p : ℕ), p ∈ d.primeFactors → p % 4 = 1)
  have h𝒟₄_prop : ∀ d ∈ 𝒟₄, 1 ≤ d ∧ d ≤ D ∧ Odd d := fun d hd => by
    obtain ⟨hI, hodd, _⟩ := Finset.mem_filter.mp hd
    exact ⟨(Finset.mem_Icc.mp hI).1, (Finset.mem_Icc.mp hI).2, hodd⟩
  have hcover : ∀ n ∈ B₄, T₁ ≤ ∑ d ∈ 𝒟₄, if d ∣ n then (1 : ℝ) else 0 := by
    intro n hn
    obtain ⟨_, hr0_pos, hn1_le, hcard_gt⟩ := Finset.mem_filter.mp hn
    have hprops := r0Star_pos_props hN256 hr0_pos
    set n₁ := rangePart n (fun p => p ≠ 2 ∧ (p : ℝ) ≤ z₀)
    have hsub : n₁.divisors ⊆ 𝒟₄.filter (fun d => d ∣ n) := by
      intro d hd
      have hd_dvd_n1 : d ∣ n₁ := Nat.dvd_of_mem_divisors hd
      have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd_n1 (rangePart_pos n _)
      have hn_ne0 : n ≠ 0 := Nat.ne_of_gt hprops.1
      have hdD : d ≤ D := (Nat.le_of_dvd (rangePart_pos n _) hd_dvd_n1).trans hn1_le
      have hd_dvd_n : d ∣ n := hd_dvd_n1.trans (rangePart_dvd hn_ne0 _)
      have hd_pf : ∀ (p : ℕ), p ∈ d.primeFactors → p % 4 = 1 := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hp_n1 : p ∈ n₁.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hpr, (Nat.dvd_of_mem_primeFactors hp).trans hd_dvd_n1, (rangePart_pos n _).ne'⟩
        have hm := (rangePart_primeFactors hn_ne0 (fun p => p ≠ 2 ∧ (p : ℝ) ≤ z₀)) ▸ hp_n1
        obtain ⟨hp_n, hp2, _⟩ := Finset.mem_filter.mp hm
        rcases hprops.2.2.2 p hp_n with rfl | h1
        · exact absurd rfl hp2
        · exact h1
      have hd_odd : Odd d := by
        rw [Nat.odd_iff]; by_contra h
        have h2 : 2 ∈ d.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_two, Nat.dvd_of_mod_eq_zero (by omega), by omega⟩
        have := hd_pf 2 h2; norm_num at this
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdD⟩, hd_odd, hd_pf⟩, hd_dvd_n⟩
    have hsum_eq : (∑ d ∈ 𝒟₄, if d ∣ n then (1 : ℝ) else 0) = ((𝒟₄.filter (fun d => d ∣ n)).card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hsum_eq]
    exact hcard_gt.le.trans (by exact_mod_cast Finset.card_le_card hsub)
  -- Main sum ≤ exp(C_4s) * log N
  have hmain_sum : (∑ d ∈ 𝒟₄, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) ≤
      Real.exp C_4s * Real.log (N : ℝ) := by
    have h1 := sum_mod4_weight_le_exp (show 1 ≤ D by omega)
    have h2 := hC4s D hD4
    have hD_le_N : (D : ℝ) ≤ (N : ℝ) := by
      have ha : (D : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 8000) := Nat.floor_le (by positivity)
      exact ha.trans ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num)).trans_eq (Real.rpow_one _))
    have hlogD_pos : 0 < Real.log (D : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < D by omega))
    have hlogD_le : Real.log (D : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by exact_mod_cast (show 0 < D by omega)) hD_le_N
    calc (∑ d ∈ 𝒟₄, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ))
        ≤ Real.exp (∑ p ∈ (Finset.Icc 1 D).filter (fun (p : ℕ) => p.Prime ∧ p % 4 = 1),
            2 * (p : ℝ) / ((p : ℝ) - 1) ^ 2) := h1
      _ ≤ Real.exp (Real.log (Real.log (D : ℝ)) + C_4s) := Real.exp_le_exp.mpr h2
      _ = Real.exp C_4s * Real.log (D : ℝ) := by
          rw [Real.exp_add, Real.exp_log hlogD_pos, mul_comm]
      _ ≤ Real.exp C_4s * Real.log (N : ℝ) := mul_le_mul_of_nonneg_left hlogD_le (Real.exp_pos _).le
  -- W bound: W₄ := C_w * exp(C_4s) * log N via d = d₁ * m with η = 0
  let W₄ : ℝ := C_w * (Real.exp C_4s * Real.log (N : ℝ))
  have hW_bound : ∀ q' ∈ Finset.Icc 2 (Q₀ * D),
      (∑ d ∈ 𝒟₄, ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
        ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4)) ≤
      W₄ * (q' : ℝ) ^ (-(1 : ℝ) / 2) := by
    intro q' hq'
    have hq'1 : 1 ≤ q' := by have := (Finset.mem_Icc.mp hq').1; omega
    have hq'pos : (0 : ℝ) < (q' : ℝ) := by exact_mod_cast hq'1
    let pair : ℕ → ℕ × ℕ := fun d => (Nat.gcd q' d, d / Nat.gcd q' d)
    have hmaps : ∀ d ∈ 𝒟₄, pair d ∈ q'.divisors ×ˢ 𝒟₄ := by
      intro d hd
      obtain ⟨hI, hodd, hpf⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd1, hdD⟩ := Finset.mem_Icc.mp hI
      set d₁ := Nat.gcd q' d
      set m := d / d₁
      have hd_eq : d = d₁ * m := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · rw [h0, mul_zero] at hd_eq; omega
        · exact hpos
      have hm_dvd : m ∣ d := ⟨d₁, by rw [hd_eq, mul_comm]⟩
      have hm_odd : Odd m := by
        rw [Nat.odd_iff]; by_contra h
        have h2 : 2 ∣ d := (Nat.dvd_of_mod_eq_zero (by omega)).trans hm_dvd
        obtain ⟨t, ht⟩ := hodd; omega
      have hm_pf : ∀ (p : ℕ), p ∈ m.primeFactors → p % 4 = 1 := fun p hp =>
        hpf p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
          (Nat.dvd_of_mem_primeFactors hp).trans hm_dvd, by omega⟩)
      exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, (Nat.le_of_dvd hd1 hm_dvd).trans hdD⟩, hm_odd, hm_pf⟩⟩
    have hinj : Set.InjOn pair (𝒟₄ : Set ℕ) := by
      intro a _ b _ hab
      calc a = Nat.gcd q' a * (a / Nat.gcd q' a) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
        _ = Nat.gcd q' b * (b / Nat.gcd q' b) := by rw [(Prod.mk.inj hab).2, (Prod.mk.inj hab).1]
        _ = b := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    let F_p : ℕ × ℕ → ℝ := fun x =>
      (((2 : ℝ) ^ x.1.primeFactors.card / (Nat.totient x.1 : ℝ)) * (x.1 : ℝ) ^ ((3 : ℝ) / 4 + 0)) *
      ((2 : ℝ) ^ x.2.primeFactors.card / (Nat.totient x.2 : ℝ))
    have hpt : ∀ d ∈ 𝒟₄,
        ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
          ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) ≤
        (q' : ℝ) ^ (-(3 : ℝ) / 4) * F_p (pair d) := by
      intro d hd
      have hd1 := (h𝒟₄_prop d hd).1
      set d₁ := Nat.gcd q' d
      set m := d / d₁
      have hd₁_pos : 1 ≤ d₁ := Nat.gcd_pos_of_pos_left d hq'1
      have hd_eq : d = d₁ * m := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h0 | hpos
        · rw [h0, mul_zero] at hd_eq; omega
        · exact hpos
      have hdiv_eq : ((q' / d₁ : ℕ) : ℝ) ^ (-(3 : ℝ) / 4) =
          (q' : ℝ) ^ (-(3 : ℝ) / 4) * (d₁ : ℝ) ^ ((3 : ℝ) / 4) := by
        have hqdiv : ((q' / d₁ : ℕ) : ℝ) = (q' : ℝ) / (d₁ : ℝ) := by
          have hd₁_ne : (d₁ : ℝ) ≠ 0 := by exact_mod_cast (show d₁ ≠ 0 by omega)
          rw [eq_div_iff hd₁_ne]; exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left q' d)
        rw [hqdiv, Real.div_rpow hq'pos.le (Nat.cast_nonneg d₁), div_eq_mul_inv,
          ← Real.rpow_neg (Nat.cast_nonneg d₁), show -(-(3 : ℝ) / 4) = (3 : ℝ) / 4 by ring]
      have hmul_w : (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ) ≤
          ((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) *
            ((2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)) := by
        rw [hd_eq]
        have hnum := two_pow_primeFactors_mul_le hd₁_pos hm1
        have hden := totient_mul_ge hd₁_pos hm1
        have hphi1 : (0 : ℝ) < (Nat.totient d₁ : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd₁_pos
        have hphi2 : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm1
        calc (2 : ℝ) ^ (d₁ * m).primeFactors.card / (Nat.totient (d₁ * m) : ℝ)
            ≤ ((2 : ℝ) ^ d₁.primeFactors.card * (2 : ℝ) ^ m.primeFactors.card) /
                ((Nat.totient d₁ : ℝ) * (Nat.totient m : ℝ)) :=
              div_le_div₀ (by positivity) hnum (mul_pos hphi1 hphi2) hden
          _ = ((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) *
                ((2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)) := by ring
      rw [hdiv_eq]
      dsimp only [F_p, pair]
      rw [add_zero]
      calc ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
              ((q' : ℝ) ^ (-(3 : ℝ) / 4) * (d₁ : ℝ) ^ ((3 : ℝ) / 4))
          ≤ (((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) *
              ((2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ))) *
              ((q' : ℝ) ^ (-(3 : ℝ) / 4) * (d₁ : ℝ) ^ ((3 : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right hmul_w (by positivity)
        _ = (q' : ℝ) ^ (-(3 : ℝ) / 4) *
              ((((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) * (d₁ : ℝ) ^ ((3 : ℝ) / 4)) *
              ((2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ))) := by ring
    have hsum_img : (∑ d ∈ 𝒟₄, F_p (pair d)) ≤
        (∑ d₁ ∈ q'.divisors, ((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) *
          (d₁ : ℝ) ^ ((3 : ℝ) / 4 + 0)) *
        (∑ m ∈ 𝒟₄, (2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)) := by
      have hsub_img : 𝒟₄.image pair ⊆ q'.divisors ×ˢ 𝒟₄ := by
        intro x hx; obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx; exact hmaps d hd
      calc (∑ d ∈ 𝒟₄, F_p (pair d))
          = ∑ x ∈ 𝒟₄.image pair, F_p x := (Finset.sum_image hinj).symm
        _ ≤ ∑ x ∈ q'.divisors ×ˢ 𝒟₄, F_p x :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => by dsimp only [F_p]; positivity)
        _ = ∑ d₁ ∈ q'.divisors, ∑ m ∈ 𝒟₄, F_p (d₁, m) := by rw [Finset.sum_product]
        _ = (∑ d₁ ∈ q'.divisors, ((2 : ℝ) ^ d₁.primeFactors.card / (Nat.totient d₁ : ℝ)) *
              (d₁ : ℝ) ^ ((3 : ℝ) / 4 + 0)) *
            (∑ m ∈ 𝒟₄, (2 : ℝ) ^ m.primeFactors.card / (Nat.totient m : ℝ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun d₁ _ => by dsimp only [F_p]; exact (Finset.mul_sum _ _ _).symm)
    calc (∑ d ∈ 𝒟₄, ((2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) *
            ((q' / Nat.gcd q' d : ℕ) : ℝ) ^ (-(3 : ℝ) / 4))
        ≤ ∑ d ∈ 𝒟₄, (q' : ℝ) ^ (-(3 : ℝ) / 4) * F_p (pair d) := Finset.sum_le_sum hpt
      _ = (q' : ℝ) ^ (-(3 : ℝ) / 4) * ∑ d ∈ 𝒟₄, F_p (pair d) := (Finset.mul_sum _ _ _).symm
      _ ≤ (q' : ℝ) ^ (-(3 : ℝ) / 4) * ((C_w * (q' : ℝ) ^ ((1 : ℝ) / 4)) * (Real.exp C_4s * Real.log (N : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (hsum_img.trans ?_) (by positivity)
          exact mul_le_mul (hCw q' hq'1 0 le_rfl (by norm_num)) hmain_sum
            (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
      _ = W₄ * ((q' : ℝ) ^ (-(3 : ℝ) / 4) * (q' : ℝ) ^ ((1 : ℝ) / 4)) := by dsimp only [W₄]; ring
      _ = W₄ * (q' : ℝ) ^ (-(1 : ℝ) / 2) := by rw [← Real.rpow_add hq'pos]; congr 2; norm_num
  have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos (by linarith)
  have hT₁_pos : 0 < T₁ := by dsimp only [T₁, T1_param]; positivity
  have hcov := sum_r0Star_bad_le_of_div_cover (show 16 ≤ N by omega) (Finset.filter_subset _ _) hT₁_pos hcover
  have hms := hk₂ k hk2 𝒟₄ h𝒟₄_prop W₄ (by dsimp only [W₄]; positivity) hW_bound
  have hN_rpow_le : (N : ℝ) ^ (-(1 : ℝ) / 10000) ≤ Real.log (N : ℝ) := by
    have h1 : (N : ℝ) ^ (-(1 : ℝ) / 10000) ≤ 1 := by
      rw [show -(1 : ℝ) / 10000 = -((1 : ℝ) / 10000) by ring, Real.rpow_neg (by positivity)]
      exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num))
    linarith
  have hcomb : (16 * C_div *
      ((∑ d ∈ 𝒟₄, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) +
        (g : ℝ) ^ ((1 : ℝ) / 50) * W₄ + (N : ℝ) ^ (-(1 : ℝ) / 10000))) / T₁ ≤ 1 / 20 := by
    have hnum : 16 * C_div *
        ((∑ d ∈ 𝒟₄, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) +
          (g : ℝ) ^ ((1 : ℝ) / 50) * W₄ + (N : ℝ) ^ (-(1 : ℝ) / 10000)) ≤
        K_4 * Real.log (N : ℝ) := by
      have h1 : (∑ d ∈ 𝒟₄, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) +
          (g : ℝ) ^ ((1 : ℝ) / 50) * W₄ + (N : ℝ) ^ (-(1 : ℝ) / 10000) ≤
          ((1 + (g : ℝ) ^ ((1 : ℝ) / 50) * C_w) * Real.exp C_4s + 1) * Real.log (N : ℝ) := by
        dsimp only [W₄]; linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 16 * C_div)
      dsimp only [K_4]; linarith
    calc (16 * C_div * ((∑ d ∈ 𝒟₄, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) +
            (g : ℝ) ^ ((1 : ℝ) / 50) * W₄ + (N : ℝ) ^ (-(1 : ℝ) / 10000))) / T₁
        ≤ (K_4 * Real.log (N : ℝ)) / T₁ := div_le_div_of_nonneg_right hnum hT₁_pos.le
      _ = K_4 / (Real.log (Real.log (N : ℝ))) ^ ((1 : ℝ) / 10) := by
          dsimp only [T₁, T1_param]
          field_simp [(show Real.log (N : ℝ) ≠ 0 by linarith), (Real.rpow_pos_of_pos hll_pos _).ne']
      _ ≤ 1 / 20 := by
          rw [div_le_iff₀ (Real.rpow_pos_of_pos hll_pos _)]
          linarith
  have hlogN_sq_pos : 0 < (Real.log (N : ℝ)) ^ 2 := sq_pos_of_pos (by linarith)
  calc (∑ n ∈ B₄, (r0Star N n : ℝ))
      ≤ (16 / (T₁ * (Real.log (N : ℝ)) ^ 2)) * ∑ d ∈ 𝒟₄, repLambda P (topBoxDiv g b k d) := hcov
    _ ≤ (16 / (T₁ * (Real.log (N : ℝ)) ^ 2)) * (C_div * ((topBox g b k).card : ℝ) *
          ((∑ d ∈ 𝒟₄, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) +
            (g : ℝ) ^ ((1 : ℝ) / 50) * W₄ + (N : ℝ) ^ (-(1 : ℝ) / 10000))) :=
        mul_le_mul_of_nonneg_left hms (by positivity)
    _ = ((16 * C_div * ((∑ d ∈ 𝒟₄, (2 : ℝ) ^ d.primeFactors.card / (Nat.totient d : ℝ)) +
          (g : ℝ) ^ ((1 : ℝ) / 50) * W₄ + (N : ℝ) ^ (-(1 : ℝ) / 10000))) / T₁) *
          ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
    _ ≤ (1 / 20 : ℝ) * ((topBox g b k).card : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcomb (Nat.cast_nonneg _)) hlogN_sq_pos.le

end

end Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares
