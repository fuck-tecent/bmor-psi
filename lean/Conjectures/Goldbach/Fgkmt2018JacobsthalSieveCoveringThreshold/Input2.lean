import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.Basis
import Mathlib.Tactic
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.Basic

/- Adapted for Goldbach Proofs from the Open Math Agents proof of Erdos 687, FGKMT variant. Apache-2.0. See provenance in the entry module. -/

namespace FgkmtInput2

namespace LongGapsBetweenPrimes
noncomputable section
  
lemma sum_log_prime_divisors_le_log {n N : ℕ} (hn : 0 < n) (hnN : n ≤ N) :
    (∑ p ∈ N.primesLE, if p ∣ n then Real.log p else 0) ≤ Real.log n := by
  have hfilter : N.primesLE.filter (fun p => p ∣ n) = n.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    exact ⟨fun h => ⟨h.1.2, h.2, hn.ne'⟩,
      fun h => ⟨⟨(Nat.le_of_dvd hn h.2.1).trans hnN, h.1⟩, h.2.1⟩⟩
  rw [← Finset.sum_filter, hfilter, ← Real.log_prod (fun p hp =>
    Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp hp).1.ne_zero)]
  apply Real.log_le_log
  · exact Finset.prod_pos fun p hp =>
      Nat.cast_pos.mpr (Nat.mem_primeFactors.mp hp).1.pos
  · rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

theorem sum_prime_log_div_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ N.primesLE, Real.log p / p) ≤ Real.log N + Real.log 4 := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hcount (p : ℕ) (_hp : p ∈ N.primesLE) :
      (N : ℝ) / p - 1 ≤ (N / p : ℕ) := by
    simpa only [Nat.floor_div_natCast, Nat.floor_natCast] using
      (Nat.sub_one_lt_floor ((N : ℝ) / p)).le
  have hsum : (∑ p ∈ N.primesLE, ((N / p : ℕ) : ℝ) * Real.log p) ≤
      (N : ℝ) * Real.log N := by
    calc
      _ = ∑ p ∈ N.primesLE, ∑ n ∈ Finset.range N,
          if p ∣ n + 1 then Real.log p else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        rw [← Nat.card_multiples N p, ← Finset.sum_boole]
        simp only [Finset.sum_mul, ite_mul, one_mul, zero_mul]
      _ = ∑ n ∈ Finset.range N, ∑ p ∈ N.primesLE,
          if p ∣ n + 1 then Real.log p else 0 := Finset.sum_comm
      _ ≤ ∑ n ∈ Finset.range N, Real.log N := by
        apply Finset.sum_le_sum
        intro n hn
        have hnN : n + 1 ≤ N := by simpa using Finset.mem_range.mp hn
        exact (sum_log_prime_divisors_le_log (by omega : 0 < n + 1) hnN).trans
          (Real.log_le_log (by positivity) (by exact_mod_cast hnN))
      _ = (N : ℝ) * Real.log N := by simp
  have hlower : (N : ℝ) * (∑ p ∈ N.primesLE, Real.log p / p) -
      Chebyshev.theta N ≤ (N : ℝ) * Real.log N := by
    apply le_trans _ hsum
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have h := mul_le_mul_of_nonneg_right (hcount p hp)
      (Nat.mem_primesLE.mp hp).2.log_pos.le
    calc
      (N : ℝ) * (Real.log p / p) - Real.log p =
        ((N : ℝ) / p - 1) * Real.log p := by ring
      _ ≤ _ := h
  have htheta := Chebyshev.theta_le_log4_mul_x hNr.le
  apply (mul_le_mul_iff_right₀ hNr).mp
  nlinarith

def eulerProduct (N : ℕ) (σ : ℝ) : ℝ :=
  ∏ p ∈ N.primesLE, (1 - (p : ℝ) ^ (-σ))⁻¹

def natPowerHom (σ : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ) ^ (-σ)
  map_one' := by simp
  map_mul' a b := by
    simp only [Nat.cast_mul]
    exact Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)

lemma sum_smooth_le_eulerProduct {N : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (S : Finset ℕ) (hS : ∀ n ∈ S, n ∈ (N + 1).smoothNumbers) :
    (∑ n ∈ S, (n : ℝ) ^ (-σ)) ≤ eulerProduct N σ := by
  classical
  have hprime {p : ℕ} (hp : p.Prime) : ‖natPowerHom σ p‖ < 1 := by
    change ‖(p : ℝ) ^ (-σ)‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg p) _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg
      (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hσ)
  have hsum :=
    (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      (f := natPowerHom σ) hprime (N + 1)).2
  rw [← Finset.sum_subtype_of_mem _ hS]
  exact sum_le_hasSum _ (fun n _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hsum

theorem tsum_succ_rpow_le {σ : ℝ} (hσ : 1 < σ) :
    (∑' n : ℕ, ((n : ℝ) + 1) ^ (-σ)) ≤ 1 + 1 / (σ - 1) := by
  have hexp : -σ < -1 := neg_lt_neg hσ
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-σ)) (Set.Ici 1) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by linarith)
  have htail := AntitoneOn.tsum_comp_add_le_integral (f := fun x : ℝ => x ^ (-σ)) 1 (by simpa using hanti)
    (integrableOn_Ioi_rpow_of_lt hexp (by norm_num))
    (fun x hx => Real.rpow_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ (1 : ℕ)) (le_of_lt hx)) _)
  rw [integral_Ioi_rpow_of_lt hexp (by norm_num), Nat.cast_one, Real.one_rpow,
    show -σ + 1 = -(σ - 1) by ring, neg_div_neg_eq] at htail
  have hs : Summable (fun n : ℕ => ((n : ℝ) + 1) ^ (-σ)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr hexp)
  rw [hs.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, Real.one_rpow]
  apply add_le_add le_rfl
  simpa only [Nat.cast_add, Nat.cast_one] using htail

lemma eulerProduct_le_zeta_bound {σ : ℝ} (hσ : 1 < σ) (N : ℕ) :
    eulerProduct N σ ≤ 1 + 1 / (σ - 1) := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  have ht := Summable.tsum_subtype_le (fun n : ℕ => (n : ℝ) ^ (-σ))
    ((N + 1).smoothNumbers) (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _) hs
  have hseries := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := natPowerHom σ) (fun {p} hp => by
      change ‖(p : ℝ) ^ (-σ)‖ < 1
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
      exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt)
        (by linarith)) (N + 1)).2
  change HasSum (fun n : (N + 1).smoothNumbers => (n.val : ℝ) ^ (-σ))
    (eulerProduct N σ) at hseries
  rw [hseries.tsum_eq] at ht
  rw [hs.tsum_eq_zero_add, Nat.cast_zero, Real.zero_rpow (by linarith : -σ ≠ 0), zero_add] at ht
  simp only [Nat.cast_add, Nat.cast_one] at ht
  exact ht.trans (tsum_succ_rpow_le hσ)

lemma euler_factor_comparison {p r : ℝ} (hp : 2 ≤ p) (hr : 0 ≤ r) :
    (1 - p ^ (-(1 : ℝ)))⁻¹ ≤
      (1 - p ^ (-(1 + r)))⁻¹ * Real.exp (2 * r * Real.log p / p) := by
  have hp0 : 0 < p := lt_of_lt_of_le (by norm_num) hp
  have hp1 : 1 < p := lt_of_lt_of_le (by norm_num) hp
  have hden : 0 < 1 - p ^ (-(1 + r)) := sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg hp1 (by linarith))
  have hpm : 0 < p - 1 := sub_pos.mpr hp1
  have hlog : 0 ≤ r * Real.log p := mul_nonneg hr (Real.log_pos hp1).le
  have hpow : 1 - p ^ (-r) ≤ r * Real.log p := by
    rw [Real.rpow_def_of_pos hp0]
    have h := Real.add_one_le_exp (Real.log p * -r)
    nlinarith
  rw [Real.rpow_neg_one, ← div_eq_inv_mul]
  apply (le_div_iff₀ hden).mpr
  rw [← div_eq_inv_mul]
  calc
    (1 - p ^ (-(1 + r))) / (1 - p⁻¹) =
        1 + (1 - p ^ (-r)) / (p - 1) := by
      rw [neg_add, Real.rpow_add hp0, Real.rpow_neg_one]
      field_simp
      ring
    _ ≤ 1 + (r * Real.log p) / (p - 1) := add_le_add le_rfl (div_le_div_of_nonneg_right hpow hpm.le)
    _ ≤ 1 + 2 * r * Real.log p / p := by
      apply add_le_add le_rfl
      apply (div_le_div_iff₀ hpm hp0).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hp) hlog]
    _ ≤ Real.exp (2 * r * Real.log p / p) := by
      simpa [add_comm] using Real.add_one_le_exp (2 * r * Real.log p / p)

theorem eulerProduct_comparison (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    eulerProduct N 1 ≤ eulerProduct N (1 + r) *
      Real.exp (2 * r * ∑ p ∈ N.primesLE, Real.log p / p) := by
  unfold eulerProduct
  calc
    _ ≤ ∏ p ∈ N.primesLE,
        (1 - (p : ℝ) ^ (-(1 + r)))⁻¹ * Real.exp (2 * r * Real.log p / p) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        apply inv_nonneg.mpr
        apply sub_nonneg.mpr
        exact (Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt)
          (by norm_num : -(1 : ℝ) < 0)).le
      · intro p hp
        exact euler_factor_comparison
          (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le) hr
    _ = _ := by
      simp_rw [mul_div_assoc]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]

theorem eulerProduct_one_le {N : ℕ} (hN : 2 ≤ N) :
    eulerProduct N 1 ≤ Real.exp 6 * (1 + Real.log N) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hlog : 0 < Real.log N := Real.log_pos (by linarith)
  have hlog4 : Real.log 4 ≤ 2 * Real.log N := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by norm_num : (0 : ℝ) < 4)
        (show (4 : ℝ) ≤ (N : ℝ) ^ 2 by nlinarith)
  have hsum : (∑ p ∈ N.primesLE, Real.log p / p) ≤ 3 * Real.log N := by
    linarith [sum_prime_log_div_le (by omega : 1 ≤ N)]
  have hcost : 2 * (Real.log N)⁻¹ * (∑ p ∈ N.primesLE, Real.log p / p) ≤ 6 := by
    calc
      _ ≤ 2 * (Real.log N)⁻¹ * (3 * Real.log N) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = 6 := by field_simp; norm_num
  have hzeta : eulerProduct N (1 + (Real.log N)⁻¹) ≤ 1 + Real.log N := by
    simpa using eulerProduct_le_zeta_bound
      (lt_add_of_pos_right 1 (inv_pos.mpr hlog)) N
  calc
    _ ≤ eulerProduct N (1 + (Real.log N)⁻¹) *
        Real.exp (2 * (Real.log N)⁻¹ * ∑ p ∈ N.primesLE, Real.log p / p) :=
      eulerProduct_comparison N (inv_nonneg.mpr hlog.le)
    _ ≤ (1 + Real.log N) * Real.exp 6 :=
      mul_le_mul hzeta (Real.exp_le_exp.mpr hcost) (Real.exp_nonneg _) (by positivity)
    _ = _ := mul_comm _ _

lemma eulerProduct_pos (N : ℕ) {σ : ℝ} (hσ : 0 < σ) : 0 < eulerProduct N σ := by
  apply Finset.prod_pos
  intro p hp
  exact inv_pos.mpr (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
    (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt) (by linarith)))

def smoothEulerConstant : ℝ := (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹

lemma smoothEulerConstant_pos : 0 < smoothEulerConstant := by
  exact inv_pos.mpr (sub_pos.mpr
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)))

lemma euler_factor_left_comparison {p t : ℝ} (hp : 2 ≤ p) (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    (1 - p ^ (-(1 - t)))⁻¹ ≤ (1 - p ^ (-(1 : ℝ)))⁻¹ *
      Real.exp (smoothEulerConstant * (p ^ t - 1) / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hpow : p ^ (-(1 - t)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc
      _ ≤ p ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos (by norm_num) hp (by norm_num)
  have hcden : 0 < 1 - (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hden : 0 < 1 - p ^ (-(1 - t)) := by linarith
  have hnum : 0 ≤ p ^ t - 1 := sub_nonneg.mpr (Real.one_le_rpow hp1 ht)
  have hsplit : p ^ (-(1 - t)) = p ^ t / p := by
    rw [show -(1 - t) = t + -1 by ring, Real.rpow_add hp0, Real.rpow_neg_one,
      div_eq_mul_inv]
  have he : (1 - p⁻¹) * (1 - p ^ (-(1 - t)))⁻¹ =
      1 + ((p ^ t - 1) / p) / (1 - p ^ (-(1 - t))) := by
    have hpt : p ^ t < p := (div_lt_one hp0).mp (by rw [← hsplit]; linarith)
    rw [hsplit]
    field_simp [ne_of_gt hp0, ne_of_gt (sub_pos.mpr hpt)]
    ring
  have hratio : (1 - p⁻¹) * (1 - p ^ (-(1 - t)))⁻¹ ≤
      Real.exp (smoothEulerConstant * (p ^ t - 1) / p) := by
    rw [he]
    calc
      _ ≤ 1 + ((p ^ t - 1) / p) / (1 - (2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
        exact add_le_add le_rfl
          (div_le_div_of_nonneg_left (div_nonneg hnum hp0.le) hcden (by linarith))
      _ = 1 + smoothEulerConstant * (p ^ t - 1) / p := by
        unfold smoothEulerConstant
        ring
      _ ≤ _ := by simpa only [add_comm] using
        Real.add_one_le_exp (smoothEulerConstant * (p ^ t - 1) / p)
  rw [Real.rpow_neg_one, inv_mul_eq_div]
  apply (le_div_iff₀ (show 0 < 1 - p⁻¹ by
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith)))).mpr
  simpa only [mul_comm] using hratio

lemma eulerProduct_left_comparison (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    eulerProduct N (1 - t) ≤ eulerProduct N 1 *
      Real.exp (smoothEulerConstant * ∑ p ∈ N.primesLE, ((p : ℝ) ^ t - 1) / p) := by
  unfold eulerProduct
  calc
    _ ≤ ∏ p ∈ N.primesLE, (1 - (p : ℝ) ^ (-(1 : ℝ)))⁻¹ *
        Real.exp (smoothEulerConstant * ((p : ℝ) ^ t - 1) / p) := by
      apply Finset.prod_le_prod₀
      · intro p hp
        exact inv_nonneg.mpr (sub_nonneg.mpr (Real.rpow_lt_one_of_one_lt_of_neg
          (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt) (by linarith)).le)
      · intro p hp
        exact euler_factor_left_comparison
          (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le) ht ht'
    _ = _ := by
      simp_rw [mul_div_assoc]
      rw [Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum]

lemma rpow_secant_log {p z t : ℝ} (hp : 1 ≤ p) (hpz : p ≤ z) (hz : 1 < z)
    (ht : 0 ≤ t) : p ^ t - 1 ≤ (Real.log p / Real.log z) * (Real.exp (t * Real.log z) - 1) := by
  rcases ht.eq_or_lt with rfl | _
  · simp
  have hlogz := Real.log_pos hz
  have hratio : Real.log p / Real.log z ≤ 1 :=
    (div_le_one hlogz).mpr (Real.log_le_log (zero_lt_one.trans_le hp) hpz)
  have h := convexOn_exp.2 (Set.mem_univ (t * Real.log z)) (Set.mem_univ 0)
    (div_nonneg (Real.log_nonneg hp) hlogz.le) (sub_nonneg.mpr hratio)
    (show Real.log p / Real.log z + (1 - Real.log p / Real.log z) = 1 by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h
  have harg : Real.log p / Real.log z * (t * Real.log z) = Real.log p * t := by
    field_simp
  rw [harg, ← Real.rpow_def_of_pos (zero_lt_one.trans_le hp)] at h
  linarith

lemma eulerProduct_left_bound {N : ℕ} {z t : ℝ} (hN : 2 ≤ N) (hNz : (N : ℝ) ≤ z)
    (ht : 0 ≤ t) (ht' : t ≤ 1 / 2) :
    eulerProduct N (1 - t) ≤ eulerProduct N 1 *
      Real.exp (3 * smoothEulerConstant * Real.exp (t * Real.log z)) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hz : 1 < z := by linarith
  have hlogz := Real.log_pos hz
  have hlogN : Real.log N ≤ Real.log z :=
    Real.log_le_log (by linarith) hNz
  have hlog4 : Real.log 4 ≤ 2 * Real.log z := by
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.log_le_log (by norm_num : (0 : ℝ) < 4)
        (show (4 : ℝ) ≤ z ^ 2 by nlinarith)
  have hlogs : (∑ p ∈ N.primesLE, Real.log p / p) ≤ 3 * Real.log z := by
    linarith [sum_prime_log_div_le (by omega : 1 ≤ N)]
  have hsum : (∑ p ∈ N.primesLE, ((p : ℝ) ^ t - 1) / p) ≤
      3 * Real.exp (t * Real.log z) := by
    calc
      _ ≤ ∑ p ∈ N.primesLE,
          (Real.log p / p) * (Real.exp (t * Real.log z) / Real.log z) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpN, hp⟩ := Nat.mem_primesLE.mp hp
        calc
          _ ≤ (Real.log p / Real.log z) * (Real.exp (t * Real.log z) - 1) / p :=
            div_le_div_of_nonneg_right
              (rpow_secant_log (by exact_mod_cast hp.one_lt.le)
                ((by exact_mod_cast hpN : (p : ℝ) ≤ N).trans hNz) hz ht)
              (Nat.cast_nonneg p)
          _ ≤ (Real.log p / Real.log z) * Real.exp (t * Real.log z) / p := by
            gcongr
            exact sub_le_self _ zero_le_one
          _ = _ := by ring
      _ = (∑ p ∈ N.primesLE, Real.log p / p) *
          (Real.exp (t * Real.log z) / Real.log z) := (Finset.sum_mul ..).symm
      _ ≤ (3 * Real.log z) * (Real.exp (t * Real.log z) / Real.log z) :=
        mul_le_mul_of_nonneg_right hlogs (by positivity)
      _ = 3 * Real.exp (t * Real.log z) := by field_simp
  apply (eulerProduct_left_comparison N ht ht').trans
  apply mul_le_mul_of_nonneg_left _ (eulerProduct_pos N (by norm_num)).le
  apply Real.exp_le_exp.mpr
  simpa [mul_left_comm, mul_assoc] using
    mul_le_mul_of_nonneg_left hsum smoothEulerConstant_pos.le

lemma smooth_count_rankin {N H : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (S : Finset ℕ) (hS : S ⊆ Finset.Icc 1 H)
    (hsmooth : ∀ n ∈ S, n ∈ (N + 1).smoothNumbers) :
    (S.card : ℝ) ≤ (H : ℝ) ^ σ * eulerProduct N σ := by
  have hsum := sum_smooth_le_eulerProduct hσ S hsmooth
  have hpoint (n : ℕ) (hn : n ∈ S) : (1 : ℝ) ≤ (H : ℝ) ^ σ * (n : ℝ) ^ (-σ) := by
    have hnI := Finset.mem_Icc.mp (hS hn)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hnH : (n : ℝ) ≤ H := by exact_mod_cast hnI.2
    rw [Real.rpow_neg hn0.le, ← div_eq_mul_inv]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hn0 σ)).mpr
      (by simpa only [one_mul] using Real.rpow_le_rpow hn0.le hnH hσ.le)
  calc
    (S.card : ℝ) = ∑ _n ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ n ∈ S, (H : ℝ) ^ σ * (n : ℝ) ^ (-σ) := Finset.sum_le_sum hpoint
    _ = (H : ℝ) ^ σ * ∑ n ∈ S, (n : ℝ) ^ (-σ) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (Nat.cast_nonneg H) σ)

end
end LongGapsBetweenPrimes

open Real Filter LongGapsBetweenPrimes

namespace GreenSmooth

private lemma count_at_cutoff (x : ℕ)
    (hx : 2 ≤ (x : ℝ)) (hL : 2 ≤ log x)
    (hM : 32 ≤ log (log x)) (hK : 1 ≤ log (log (log x)))
    (hslow : 8 * log (log x) ≤ log x)
    (hcost : 12 * smoothEulerConstant ≤ exp (log (log (log x)) / 8)) :
    ({n : ℕ | 0 < n ∧ (n : ℝ) ≤ x * log x ∧
        ∀ p : ℕ, p.Prime → p ∣ n →
          (p : ℝ) ≤ (x : ℝ) ^ (log (log (log x)) / (4 * log (log x)))}.ncard : ℝ)
      ≤ (x : ℝ) / log x := by
  classical
  let L := log x
  let M := log L
  let K := log M
  let t := (7 / 2 : ℝ) * M / L
  let z := (x : ℝ) ^ (K / (4 * M))
  let N := ⌊z⌋₊
  let H := ⌊(x : ℝ) * L⌋₊
  let S := (Finset.Icc 1 H).filter fun n => ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ z
  change 2 ≤ L at hL
  change 32 ≤ M at hM
  change 1 ≤ K at hK
  change 8 * M ≤ L at hslow
  change 12 * smoothEulerConstant ≤ exp (K / 8) at hcost
  have hx0 : 0 < (x : ℝ) := by linarith
  have hL0 : 0 < L := by linarith
  have hM0 : 0 < M := by linarith
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1/2 := by dsimp [t]; apply (div_le_iff₀ hL0).mpr; linarith
  have heL : exp M = L := exp_log hL0
  have heM : exp K = M := exp_log hM0
  have hlogz : log z = L * (K / (4 * M)) := by
    exact (log_rpow hx0 _).trans (mul_comm _ _)
  have hKle : K ≤ M := (log_le_sub_one_of_pos hM0).trans (by linarith)
  have hlogzL : log z ≤ L := by
    rw [hlogz]; apply mul_le_of_le_one_right hL0.le
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hzpos : 0 < z := rpow_pos_of_pos hx0 _
  have hz2 : 2 ≤ z := by
    have hzlog : 2 ≤ log z := by
      rw [hlogz, ← mul_div_assoc]; apply (le_div_iff₀ (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hK hL0.le]
    linarith [log_le_sub_one_of_pos hzpos]
  have hN : 2 ≤ N := Nat.le_floor (by exact_mod_cast hz2)
  have hNz : (N : ℝ) ≤ z := Nat.floor_le hzpos.le
  have hlogN : log N ≤ L :=
    (Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) hNz).trans hlogzL
  have hshift : t * log z = (7/8 : ℝ) * K := by
    rw [hlogz]; dsimp [t]; field_simp; ring
  have hsmall : 3 * smoothEulerConstant * exp (t * log z) ≤ M / 4 := by
    have h := mul_le_mul_of_nonneg_right hcost (exp_pos ((7/8 : ℝ) * K)).le
    rw [← exp_add, show K / 8 + (7/8 : ℝ) * K = K by ring, heM] at h
    rw [hshift]; linarith
  have hEulerOne : eulerProduct N 1 ≤ exp (5/4 * M) := by
    calc
      _ ≤ exp 6 * (1 + log N) := eulerProduct_one_le hN
      _ ≤ exp 6 * (2 * L) := by gcongr <;> linarith
      _ ≤ exp 6 * (exp 1 * exp M) := by
        rw [heL]; gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
      _ = exp (6 + (1 + M)) := by rw [exp_add, exp_add]
      _ ≤ _ := exp_le_exp.mpr (by linarith)
  have hEuler : eulerProduct N (1 - t) ≤ exp (3 / 2 * M) := by
    calc
      _ ≤ eulerProduct N 1 * exp (3 * smoothEulerConstant * exp (t * log z)) :=
        eulerProduct_left_bound hN hNz ht ht'
      _ ≤ exp (5 / 4 * M) * exp (M / 4) :=
        mul_le_mul hEulerOne (exp_le_exp.mpr hsmall) (exp_pos _).le (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  have hHx : x ≤ H := Nat.le_floor (by nlinarith : (x : ℝ) ≤ x * L)
  have hHxr : (x : ℝ) ≤ H := by exact_mod_cast hHx
  have hH0 : 0 < (H : ℝ) := hx0.trans_le hHxr
  have hHle : (H : ℝ) ≤ x * L := Nat.floor_le (by positivity)
  have hpow : (H : ℝ) ^ (1 - t) ≤ (H : ℝ) * exp (-(7 / 2) * M) := by
    rw [sub_eq_add_neg, rpow_add hH0, rpow_one]
    apply mul_le_mul_of_nonneg_left _ hH0.le
    calc
      _ ≤ (x : ℝ) ^ (-t) := rpow_le_rpow_of_nonpos hx0 hHxr (neg_nonpos.mpr ht)
      _ = _ := by
        rw [rpow_def_of_pos hx0]; congr 1
        change L * -((7 / 2 : ℝ) * M / L) = _
        field_simp
  have hcount : (S.card : ℝ) ≤ (H : ℝ) ^ (1 - t) * eulerProduct N (1 - t) := by
    apply smooth_count_rankin (by linarith) S (Finset.filter_subset ..)
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnI, hp⟩
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hnI).1; omega
    refine Nat.mem_smoothNumbers.mpr ⟨hn0, fun p h => ?_⟩
    obtain ⟨hprime, hdvd⟩ := (Nat.mem_primeFactorsList hn0).mp h
    exact Nat.lt_succ_of_le (Nat.le_floor (hp p hprime hdvd))
  have heq : {n : ℕ | 0 < n ∧ (n : ℝ) ≤ x * L ∧
      ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ z} = (S : Set ℕ) := by
    ext n; simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq]
    rw [show n ≤ H ↔ (n : ℝ) ≤ x * L from Nat.le_floor_iff (by positivity)]
    exact and_assoc.symm
  change (Set.ncard {n : ℕ | 0 < n ∧ (n : ℝ) ≤ x * L ∧
      ∀ p : ℕ, p.Prime → p ∣ n → (p : ℝ) ≤ z} : ℝ) ≤ x / L
  rw [heq, Set.ncard_coe_finset]
  calc
    _ ≤ _ := hcount
    _ ≤ (H * exp (-(7 / 2) * M)) * exp (3 / 2 * M) :=
      mul_le_mul hpow hEuler (eulerProduct_pos _ (by linarith)).le (by positivity)
    _ = (H : ℝ) / L ^ 2 := by
      rw [mul_assoc, ← exp_add, show -(7 / 2) * M + 3 / 2 * M = -(2 * M) by ring,
        exp_neg, show exp (2 * M) = L ^ 2 by
          simpa only [heL, Nat.cast_ofNat] using Real.exp_nat_mul M 2, div_eq_mul_inv]
    _ ≤ (x * L) / L ^ 2 := div_le_div_of_nonneg_right hHle (sq_nonneg _)
    _ = (x : ℝ) / L := by field_simp

end GreenSmooth

theorem g46_H2 : ∀ᶠ x : ℕ in atTop,
    ({n : ℕ | 0 < n ∧ (n : ℝ) ≤ (x : ℝ) * Real.log (x : ℝ) ∧
        ∀ p : ℕ, p.Prime → p ∣ n →
          (p : ℝ) ≤ (x : ℝ) ^
            (Real.log (Real.log (Real.log (x : ℝ))) / (4 * Real.log (Real.log (x : ℝ))))}.ncard : ℝ)
      ≤ (x : ℝ) / Real.log (x : ℝ) := by
  have hX := (tendsto_natCast_atTop_atTop (R := ℝ))
  have hL := tendsto_log_atTop.comp hX
  have hM := tendsto_log_atTop.comp hL
  have hK := tendsto_log_atTop.comp hM
  have hslow := hL.eventually (isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/8 by norm_num))
  have hcost := hK.eventually_ge_atTop (8 * log (12 * smoothEulerConstant))
  filter_upwards [hX.eventually_ge_atTop 2, hL.eventually_ge_atTop 2,
    hM.eventually_ge_atTop 32, hK.eventually_ge_atTop 1, hslow, hcost] with x hx hl hm hk hs hc
  change 2 ≤ log x at hl
  change 32 ≤ log (log x) at hm
  apply GreenSmooth.count_at_cutoff x hx hl hm hk
  · change ‖log (log x)‖ ≤ 1/8 * ‖log x‖ at hs
    rw [Real.norm_of_nonneg (by linarith : 0 ≤ log (log x)),
      Real.norm_of_nonneg (by linarith : 0 ≤ log x)] at hs
    linarith
  · have hp : 0 < 12 * smoothEulerConstant := mul_pos (by norm_num) smoothEulerConstant_pos
    rw [← exp_log hp]; apply exp_le_exp.mpr
    change 8 * log (12 * smoothEulerConstant) ≤ log (log (log x)) at hc
    linarith

theorem OMA.solution : OMA.R_Erdos687_erdos_687_variants_fgkmt_R1.H2 := by
  filter_upwards [g46_H2] with x hx
  refine le_of_eq_of_le ?_ hx
  rw [← Set.ncard_coe_finset]
  congr 2
  ext n
  have hy : (0 : ℝ) ≤ (x : ℝ) * Real.log (x : ℝ) :=
    mul_nonneg (Nat.cast_nonneg x) (Real.log_natCast_nonneg x)
  simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_setOf_eq, Nat.le_floor_iff hy]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun p hp hpn => h3 p (Nat.le_of_dvd h1 hpn) hp hpn⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun p _ hp hpn => h3 p hp hpn⟩

end FgkmtInput2
