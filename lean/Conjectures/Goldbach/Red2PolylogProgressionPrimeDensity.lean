import Mathlib
import Conjectures.Goldbach.VinogradovThreePrimes

open Finset Filter GoldbachMajorArc

namespace Conjectures.Goldbach.PolylogDensityAux

lemma pw_nonneg (k : ℕ) : 0 ≤ primeWeight k := by
  unfold primeWeight
  split_ifs with hk
  · exact Real.log_nonneg (by exact_mod_cast hk.one_le)
  · rfl

lemma pw_le (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) : primeWeight k ≤ Real.log n := by
  unfold primeWeight
  split_ifs with hp
  · exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hk)
  · exact Real.log_nonneg (by exact_mod_cast hn)

lemma nat_log_two_le {u : ℕ} (hu : 1 ≤ u) :
    (Nat.log 2 u : ℝ) ≤ 2 * Real.log u := by
  have hL : 0 ≤ Real.log u := Real.log_nonneg (by exact_mod_cast hu)
  have h₂ := Real.log_two_gt_d9
  have h := Real.natLog_le_logb u 2
  simp only [Nat.cast_ofNat, Real.logb] at h
  refine h.trans ((div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr ?_)
  nlinarith only [mul_nonneg hL (show 0 ≤ 2 * Real.log 2 - 1 by linarith)]

lemma scales : ∀ᶠ n : ℕ in atTop, 16 ≤ n ∧ 8 ≤ Real.log n ∧
    (Real.log n)^12 ≤ Real.sqrt n ∧ (3/4 : ℝ)*(n : ℝ) ≤ Chebyshev.theta n := by
  have hpow := (OAI.LargePrimeGaps.eventually_log_rpow_le_rpow (12 : ℝ) (s := 1/2) (by norm_num)).filter_mono (show Filter.map (fun n : ℕ => (n : ℝ)) atTop ≤ atTop from tendsto_natCast_atTop_atTop)
  have ht := (Chebyshev.tendsto_theta_div_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_const_lt (show (3/4 : ℝ) < 1 by norm_num)
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 8
  filter_upwards [hpow, ht, hl, eventually_ge_atTop (16 : ℕ)] with n hp ht hl hn
  refine ⟨hn, hl, ?_, ?_⟩
  · have hh : (Real.log (n : ℝ))^((12 : ℕ) : ℝ) ≤ (n : ℝ)^(1/2 : ℝ) := hp
    rw [Real.rpow_natCast] at hh
    simpa only [Real.sqrt_eq_rpow] using hh
  · have hnp : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact le_of_lt ((lt_div_iff₀ hnp).mp ht)

lemma lower_count (n : ℕ) (hn : 16 ≤ n) (hl : 8 ≤ Real.log n)
    (hp : (Real.log n)^12 ≤ Real.sqrt n) (ht : (3/4 : ℝ)*(n : ℝ) ≤ Chebyshev.theta n) :
    (n : ℝ) ≤ 2 * (((range n).filter Nat.Prime).card : ℝ) * Real.log n := by
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ)/4 := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · nlinarith
  have hlog : Real.log (n : ℝ) ≤ (n : ℝ)/4 := by
    have h1 : Real.log (n : ℝ) ≤ (Real.log (n : ℝ))^12 := by
      simpa using (pow_le_pow_right₀ (by linarith : 1 ≤ Real.log (n : ℝ)) (show 1 ≤ 12 by omega))
    exact h1.trans (hp.trans hsqrt)
  have he : Chebyshev.theta (n : ℝ) = ∑ k ∈ range (n+1), primeWeight k := by
    simp [Chebyshev.theta, primeWeight, sum_filter, Nat.range_succ_eq_Icc_zero,
      ← add_sum_Ioc_eq_sum_Icc, Nat.zero_le]
  have hsum : ∑ k ∈ range n, primeWeight k ≤ (((range n).filter Nat.Prime).card : ℝ) * Real.log n := by
    have eqs : ∑ k ∈ range n, primeWeight k = ∑ k ∈ (range n).filter Nat.Prime, Real.log k := by
      simp [primeWeight, sum_filter]
    rw [eqs]
    calc ∑ k ∈ (range n).filter Nat.Prime, Real.log k
        ≤ ∑ _k ∈ (range n).filter Nat.Prime, Real.log (n : ℝ) := by
          refine sum_le_sum fun k hk => ?_
          have h := mem_filter.mp hk
          exact Real.log_le_log (by exact_mod_cast h.2.pos) (by exact_mod_cast (mem_range.mp h.1).le)
      _ = _ := by simp
  rw [he, sum_range_succ] at ht
  have hw := pw_le n n (by omega) le_rfl
  nlinarith

lemma count_weight (n q a : ℕ) (hn : 1 ≤ n) :
    (((range n).filter (fun p => p.Prime ∧ p % q = a % q)).card : ℝ) * Real.log n ≤
      2 * classMass (n+1) q (a % q) + (Real.sqrt n + 1) * Real.log n := by
  classical
  let T := (range n).filter (fun p => p.Prime ∧ p % q = a % q)
  let U := T.filter (fun (p : ℕ) => (p : ℝ) ≤ Real.sqrt n)
  have hL : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  have hs : U ⊆ range (⌊Real.sqrt (n : ℝ)⌋₊ + 1) := by
    intro p hp
    have h := (mem_filter.mp hp).2
    exact mem_range.mpr (by have hh := Nat.le_floor h; omega)
  have hc : (U.card : ℝ) ≤ Real.sqrt n + 1 := by
    have h := card_le_card hs
    have hr : (U.card : ℝ) ≤ (⌊Real.sqrt (n : ℝ)⌋₊ : ℝ)+1 := by exact_mod_cast (by simpa using h : U.card ≤ ⌊Real.sqrt (n : ℝ)⌋₊+1)
    linarith [Nat.floor_le (Real.sqrt_nonneg (n : ℝ))]
  have hpoint : ∀ p ∈ T, Real.log (n : ℝ) ≤ 2 * primeWeight p + if p ∈ U then Real.log (n : ℝ) else 0 := by
    intro p hp
    by_cases hu : p ∈ U
    · simp only [hu, ite_true]
      linarith [pw_nonneg p]
    · have h := (mem_filter.mp hp).2.1
      have hlarge : Real.sqrt (n : ℝ) < p := by
        have hh : ¬ (p : ℝ) ≤ Real.sqrt (n : ℝ) := by simpa [U, hp] using hu
        exact lt_of_not_ge hh
      have hlo := Real.log_le_log (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0<n))) hlarge.le
      rw [Real.log_sqrt (Nat.cast_nonneg n)] at hlo
      simp only [hu, ite_false, add_zero, primeWeight, h, ite_true]
      linarith
  have htotal : ∑ p ∈ T, primeWeight p ≤ classMass (n+1) q (a % q) := by
    apply sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => pw_nonneg k)
    intro p hp
    have h := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp h.1; omega), h.2.2⟩
  have hsum := sum_le_sum hpoint
  have huSum : (∑ p ∈ T, if p ∈ U then Real.log (n : ℝ) else 0) = U.card * Real.log (n : ℝ) := by
    rw [← sum_filter]
    have heq : T.filter (fun p => p ∈ U) = U := by
      ext p
      simp [U, and_assoc]
    rw [heq]; simp
  simp only [sum_const, nsmul_eq_mul, sum_add_distrib, ← mul_sum] at hsum
  rw [huSum] at hsum
  have hh := mul_le_mul_of_nonneg_right hc hL
  exact hsum.trans (by linarith)

lemma main : ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, 4 ≤ n₀ ∧ ∀ n ≥ n₀, ∀ m a : ℕ,
    1 ≤ m → (m : ℝ) ≤ (Real.log ((n : ℝ)+2))^3 → Nat.Coprime a m →
    (((range n).filter (fun p => p.Prime ∧ p % m = a % m)).card : ℝ) ≤
      C * (((range n).filter Nat.Prime).card : ℝ) / (m.totient : ℝ) := by
  obtain ⟨M, hM, x₀, hx₀, he⟩ := prime_progression_error 8 4 (by norm_num) (by norm_num)
  refine ⟨8*M+64, by positivity, ?_⟩
  have ev : ∀ᶠ n : ℕ in atTop, ∀ m a : ℕ,
      1 ≤ m → (m : ℝ) ≤ (Real.log ((n : ℝ)+2))^3 → Nat.Coprime a m →
      (((range n).filter (fun p => p.Prime ∧ p % m = a % m)).card : ℝ) ≤
        (8*M+64) * (((range n).filter Nat.Prime).card : ℝ) / (m.totient : ℝ) := by
    filter_upwards [scales, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop x₀] with n hn hx
    intro m a hm hmq hcop
    obtain ⟨hn16, hL8, hpow, htheta⟩ := hn
    let L := Real.log (n : ℝ)
    let r := Real.sqrt (n : ℝ)
    have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn16
    have hnp : (0 : ℝ) < n := by linarith
    have hL : 1 ≤ L := by dsimp [L]; linarith
    have hLp : 0 < L := by linarith
    have hr1 : 1 ≤ r := by
      dsimp [r]
      nlinarith [Real.sq_sqrt hnp.le, Real.sqrt_nonneg (n : ℝ)]
    have hrsq : r^2 = (n : ℝ) := Real.sq_sqrt hnp.le
    have hrn : r ≤ (n : ℝ) := by nlinarith
    have hlog2 : Real.log ((n : ℝ)+2) ≤ 2*L := by
      have harg : (n : ℝ)+2 ≤ (n : ℝ)^2 := by nlinarith
      have hh := Real.log_le_log (by positivity : 0 < (n : ℝ)+2) harg
      simpa [Real.log_pow, L] using hh
    have hlog2n : 0 ≤ Real.log ((n : ℝ)+2) := Real.log_nonneg (by linarith)
    have hmL : (m : ℝ) ≤ L^4 := by
      calc (m : ℝ) ≤ (Real.log ((n : ℝ)+2))^3 := hmq
        _ ≤ (2*L)^3 := by gcongr
        _ ≤ L^4 := by nlinarith [mul_nonneg (pow_nonneg hLp.le 3) (show 0 ≤ L-8 by exact sub_nonneg.mpr hL8)]
    have hphi : (m.totient : ℝ) ≤ L^4 := by
      have h : (m.totient : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.totient_le m
      exact h.trans hmL
    have hphip : (0 : ℝ) < m.totient := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < m))
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have hlogm : Real.log (m : ℝ) ≤ (m : ℝ) := (Real.log_le_sub_one_of_pos hm0).trans (by linarith)
    have hlogmn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
    have hpsmall (j : ℕ) (hj : j ≤ 12) : L^j ≤ r :=
      (pow_le_pow_right₀ hL hj).trans hpow
    have hmLr : (m : ℝ) ≤ (Real.log (n : ℝ))^((4 : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]; exact hmL
    have hmass := he n m (a % m) hx (by omega) hmLr (Nat.mod_lt _ (by omega)) (by simpa using hcop)
    have h8 : (Real.log (n : ℝ))^(-(8 : ℝ)) = 1/L^8 := by
      rw [Real.rpow_neg hLp.le]
      change ((Real.log (n : ℝ))^((8 : ℕ) : ℝ))⁻¹ = 1/L^8
      rw [Real.rpow_natCast]; simp only [one_div]; rfl
    rw [h8] at hmass
    have hmain : (M * (n : ℝ) * (1/L^8)) * (m.totient : ℝ) ≤ M * (n : ℝ) := by
      have hh : (m.totient : ℝ) ≤ L^8 := hphi.trans (pow_le_pow_right₀ hL (by omega : 4≤8))
      have hb := mul_le_mul_of_nonneg_left ((div_le_one (by positivity : 0<L^8)).mpr hh) (by positivity : 0 ≤ M*(n : ℝ))
      convert hb using 1 <;> ring
    have hmid : ((Nat.log 2 n : ℝ) * Real.log m) * (m.totient : ℝ) ≤ 2 * (n : ℝ) := by
      calc ((Nat.log 2 n : ℝ) * Real.log m) * (m.totient : ℝ)
          ≤ (2*L*L^4)*L^4 := by
            gcongr
            · exact nat_log_two_le (by omega)
            · exact hlogm.trans hmL
        _ = 2*L^9 := by ring
        _ ≤ 2*(n : ℝ) := by linarith [hpsmall 9 (by omega)]
    have hlast : (2*r*L)*(m.totient : ℝ) ≤ 2*(n : ℝ) := by
      calc (2*r*L)*(m.totient : ℝ) ≤ (2*r*L)*L^4 := by gcongr
        _ = 2*r*L^5 := by ring
        _ ≤ 2*r*r := by gcongr; exact hpsmall 5 (by omega)
        _ = 2*(n : ℝ) := by nlinarith only [hrsq]
    have hmass2 : classMass (n+1) m (a % m) * (m.totient : ℝ) ≤ (M+5)*(n : ℝ) := by
      have hh := mul_le_mul_of_nonneg_right (le_of_abs_le hmass) hphip.le
      have hdiv : ((n : ℝ)/(m.totient : ℝ))*(m.totient : ℝ) = (n : ℝ) := div_mul_cancel₀ _ hphip.ne'
      nlinarith only [hh, hdiv, hmain, hmid, hlast]
    have hlow : ((r+1)*L)*(m.totient : ℝ) ≤ 2*(n : ℝ) := by
      calc ((r+1)*L)*(m.totient : ℝ) ≤ ((r+1)*L)*L^4 := by gcongr
        _ = (r+1)*L^5 := by ring
        _ ≤ (r+1)*r := by gcongr; exact hpsmall 5 (by omega)
        _ ≤ 2*(n : ℝ) := by nlinarith [hrsq]
    have hcount := mul_le_mul_of_nonneg_right (count_weight n m a (by omega)) hphip.le
    have hlower := lower_count n hn16 hL8 hpow htheta
    have hP : 0 ≤ (((range n).filter Nat.Prime).card : ℝ) := Nat.cast_nonneg _
    apply (le_div_iff₀ hphip).mpr
    have hh : ((((range n).filter (fun p => p.Prime ∧ p % m = a % m)).card : ℝ) * (m.totient : ℝ))*L ≤
        ((8*M+64) * (((range n).filter Nat.Prime).card : ℝ))*L := by
      nlinarith [hmass2, hlow, hcount, mul_nonneg (by positivity : 0 ≤ 4*M+32) (sub_nonneg.mpr hlower)]
    exact (mul_le_mul_iff_left₀ hLp).mp hh
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ev
  refine ⟨max n₀ 4, le_max_right _ _, ?_⟩
  intro n hn
  exact hn₀ n ((le_max_left _ _).trans hn)

end Conjectures.Goldbach.PolylogDensityAux

theorem Conjectures.Goldbach.Red2PolylogProgressionPrimeDensity : (by
  classical
  exact
    let P := fun N : ℕ => (Finset.range N).filter Nat.Prime
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, ∀ m a : ℕ,
      1 ≤ m → (m : ℝ) ≤ (Real.log ((N : ℝ)+2))^3 → Nat.Coprime a m →
      (((P N).filter (fun p => p % m = a % m)).card : ℝ) ≤
        C * ((P N).card : ℝ) / (m.totient : ℝ)) := by
  simpa only [Finset.filter_filter, and_comm] using Conjectures.Goldbach.PolylogDensityAux.main
