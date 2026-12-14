import Mathlib.NumberTheory.LSeries.WeakPNT
import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.PuncturePatch

namespace Goldbach.IsolatedLoggap

open Finset Filter
open scoped BigOperators Topology


noncomputable def puncturePatchStock (x : ℝ) : Finset ℕ :=
  Nat.primesLE ⌊2 * x ^ 2⌋₊ \ Nat.primesLE ⌊x ^ 2⌋₊

theorem bounds_of_mem_puncturePatchStock {x : ℝ} {p : ℕ}
    (hp : p ∈ puncturePatchStock x) : p.Prime ∧ x ^ 2 < (p : ℝ) ∧ (p : ℝ) ≤ 2 * x ^ 2 := by
  obtain ⟨hu, hl⟩ := mem_sdiff.mp hp
  obtain ⟨hpu, hprime⟩ := Nat.mem_primesLE.mp hu
  refine ⟨hprime, lt_of_not_ge ?_, (Nat.cast_le.mpr hpu).trans (Nat.floor_le (by positivity))⟩
  exact fun h => hl (Nat.mem_primesLE.mpr ⟨Nat.le_floor h, hprime⟩)

private theorem log_patch_cap_le {x : ℝ} (hx : 2 ≤ x) :
    Real.log (2 * x ^ 2) ≤ 3 * Real.log x := by
  have h2 := Real.log_le_log (show (0 : ℝ) < 2 by norm_num) hx
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ (by linarith)), Real.log_pow]
  norm_num
  linarith



theorem eventually_puncturePatchStock_card (C : ℝ) : ∀ᶠ x : ℝ in atTop,
    C * x / Real.log x ≤ ((puncturePatchStock x).card : ℝ) := by
  have hpow : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hdouble : Tendsto (fun x : ℝ => 2 * x ^ 2) atTop atTop :=
    hpow.const_mul_atTop (by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (6 * C),
    hpow.eventually (Chebyshev.tendsto_theta_div_atTop.eventually_lt_const
      (show (1 : ℝ) < 9 / 8 by norm_num)),
    hdouble.eventually (Chebyshev.tendsto_theta_div_atTop.eventually_const_lt
      (show (7 / 8 : ℝ) < 1 by norm_num))] with x hx hCx hlow hhigh
  have hx₀ : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  change Chebyshev.theta (x ^ 2) / x ^ 2 < 9 / 8 at hlow
  change 7 / 8 < Chebyshev.theta (2 * x ^ 2) / (2 * x ^ 2) at hhigh
  have hsmall := (div_lt_iff₀ (pow_pos hx₀ _)).mp hlow
  have hlarge := (lt_div_iff₀ (show 0 < 2 * x ^ 2 by positivity)).mp hhigh
  have hsub : Nat.primesLE ⌊x ^ 2⌋₊ ⊆ Nat.primesLE ⌊2 * x ^ 2⌋₊ :=
    Nat.primesLE_mono (Nat.floor_le_floor (by nlinarith [sq_nonneg x]))
  have hmass : x ^ 2 / 2 ≤ ∑ p ∈ puncturePatchStock x, Real.log (p : ℝ) := by
    have hsplit := Finset.sum_sdiff (f := fun p : ℕ => Real.log (p : ℝ)) hsub
    change (∑ p ∈ puncturePatchStock x, Real.log (p : ℝ)) + _ = _ at hsplit
    rw [← Chebyshev.theta_eq_sum_primesLE, ← Chebyshev.theta_eq_sum_primesLE] at hsplit
    linarith only [hsmall, hlarge, hsplit, sq_nonneg x]
  have hupper : (∑ p ∈ puncturePatchStock x, Real.log (p : ℝ)) ≤
      ((puncturePatchStock x).card : ℝ) * (3 * Real.log x) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun p hp =>
      ((Real.log_le_log (by exact_mod_cast (bounds_of_mem_puncturePatchStock hp).1.pos)
        (bounds_of_mem_puncturePatchStock hp).2.2).trans (log_patch_cap_le hx)))
  apply (div_le_iff₀ hlog).2
  have hmul := mul_le_mul_of_nonneg_right hCx hx₀.le
  linarith only [hmul, hmass.trans hupper]

private theorem log_prime_product {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime) :
    Real.log ((∏ p ∈ U, p : ℕ) : ℝ) = ∑ p ∈ U, Real.log (p : ℝ) := by
  rw [Nat.cast_prod, Real.log_prod (fun p hp => by exact_mod_cast (hU p hp).ne_zero)]


theorem log_retained_prime_product_le {U : Finset ℕ} {x : ℝ} (hx : 0 ≤ x)
    (hU : ∀ p ∈ U, p.Prime ∧ (p : ℝ) ≤ x) :
    Real.log ((∏ p ∈ U, p : ℕ) : ℝ) ≤ Real.log 4 * x := by
  rw [log_prime_product (fun p hp => (hU p hp).1)]
  exact (sum_le_sum_of_subset_of_nonneg
    (show U ⊆ Nat.primesLE ⌊x⌋₊ from fun p hp =>
      Nat.mem_primesLE.mpr ⟨Nat.le_floor (hU p hp).2, (hU p hp).1⟩)
    (fun p _ _ => Real.log_natCast_nonneg p)).trans (by
      rw [← Chebyshev.theta_eq_sum_primesLE]
      exact Chebyshev.theta_le_log4_mul_x hx)


theorem log_puncture_modulus_le {U R : Finset ℕ} {x C : ℝ} (hx : 2 ≤ x)
    (hU : ∀ p ∈ U, p.Prime ∧ (p : ℝ) ≤ x)
    (hR : ∀ p ∈ R, p.Prime ∧ (p : ℝ) ≤ 2 * x ^ 2) (hdis : Disjoint U R)
    (hcard : (R.card : ℝ) ≤ C * x / Real.log x) :
    Real.log ((∏ p ∈ U ∪ R, p : ℕ) : ℝ) ≤ (Real.log 4 + 3 * C) * x := by
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hprime : ∀ p ∈ U ∪ R, p.Prime := fun p hp =>
    (mem_union.mp hp).elim (fun hpU => (hU p hpU).1) (fun hpR => (hR p hpR).1)
  rw [log_prime_product hprime, sum_union hdis, ← log_prime_product (fun p hp => (hU p hp).1)]
  have hsum : (∑ p ∈ R, Real.log (p : ℝ)) ≤ (R.card : ℝ) * (3 * Real.log x) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun p hp =>
      (Real.log_le_log (by exact_mod_cast (hR p hp).1.pos) (hR p hp).2).trans (log_patch_cap_le hx))
  linarith only [log_retained_prime_product_le (show 0 ≤ x by linarith) hU, hsum,
    (le_div_iff₀ hlog).mp hcard]


theorem squarefree_prime_finset_product {U : Finset ℕ} (hU : ∀ p ∈ U, p.Prime) :
    Squarefree (∏ p ∈ U, p) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    (fun p hp => (hU p hp).squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hU p hp) (hU q hq)).mpr hpq)


private theorem card_mul_log_le_log_of_dvd {U : Finset ℕ} {x : ℝ} {n : ℕ}
    (hx : 0 < x) (hn : 0 < n)
    (hU : ∀ p ∈ U, p.Prime ∧ x ≤ (p : ℝ) ∧ p ∣ n) :
    (U.card : ℝ) * Real.log x ≤ Real.log (n : ℝ) := by
  have hprod : (∏ p ∈ U, p) ∣ n := by
    refine Finset.prod_dvd_of_isRelPrime (fun p hp q hq hpq => ?_) (fun p hp => (hU p hp).2.2)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hU p hp).1 (hU q hq).1).mpr hpq)
  calc
    (U.card : ℝ) * Real.log x = ∑ _ ∈ U, Real.log x := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ U, Real.log (p : ℝ) := sum_le_sum (fun p hp => Real.log_le_log hx (hU p hp).2.1)
    _ = Real.log ((∏ p ∈ U, p : ℕ) : ℝ) := (log_prime_product (fun p hp => (hU p hp).1)).symm
    _ ≤ Real.log (n : ℝ) := Real.log_le_log
      (by exact_mod_cast Finset.prod_pos (fun p hp => (hU p hp).1.pos))
      (by exact_mod_cast Nat.le_of_dvd hn hprod)



theorem eventually_puncturePatch_stock (K C : ℝ) :
    ∀ᶠ x : ℝ in atTop, ∀ N v : ℤ, 1 ≤ N → v ≠ 0 → |(v : ℝ)| ≤ x ^ 2 →
      |(v : ℝ)| < (N : ℝ) → Real.log (N : ℝ) ≤ K * x →
      C * x / Real.log x ≤ ((puncturePatchPrimes (puncturePatchStock x) N v).card : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_puncturePatchStock_card (C + (K + 1))]
    with x hx hstock N v hN hv hvX hvN hlogN
  have hx₀ : 0 < x := by linarith
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hxx : x ≤ x ^ 2 := le_self_pow₀ (by linarith) (by decide)
  let R := puncturePatchStock x
  let D := R.filter (fun p : ℕ => (p : ℤ) ∣ N + v)
  have hn0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hn : 0 < N + v := by exact_mod_cast (show (0 : ℝ) < (N : ℝ) + (v : ℝ) by
    linarith only [(abs_lt.mp hvN).1])
  have hnot {p : ℕ} (hp : p ∈ R) : ¬ (p : ℤ) ∣ v := by
    intro hpv
    have hle : (p : ℝ) ≤ |(v : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
      exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hv) (Int.natCast_dvd.mp hpv)
    exact not_lt_of_ge (hle.trans hvX) (bounds_of_mem_puncturePatchStock hp).2.1
  have hrow : puncturePatchPrimes R N v = R \ D := by
    ext p
    simp only [puncturePatchPrimes, mem_filter, Finset.mem_sdiff, D]
    exact ⟨fun ⟨hp, _, hpv⟩ => ⟨hp, fun h => hpv h.2⟩,
      fun ⟨hp, hpv⟩ => ⟨hp, hnot hp, fun h => hpv ⟨hp, h⟩⟩⟩
  have hbad : (D.card : ℝ) * Real.log x ≤ (K + 1) * x := by
    have hd := card_mul_log_le_log_of_dvd (U := D) (n := (N + v).natAbs) hx₀
      (Int.natAbs_pos.mpr hn.ne') (fun p hp => by
        obtain ⟨hpR, hpv⟩ := mem_filter.mp hp
        have h := bounds_of_mem_puncturePatchStock hpR
        exact ⟨h.1, hxx.trans h.2.1.le, Int.natCast_dvd.mp hpv⟩)
    have habs : ((N + v).natAbs : ℝ) = (N : ℝ) + (v : ℝ) := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hn, Int.cast_add]
    have hNup : (N : ℝ) + (v : ℝ) ≤ 2 * (N : ℝ) := by
      linarith only [(abs_lt.mp hvN).2]
    have hlog₂ : Real.log 2 ≤ x :=
      (Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)).trans (by linarith)
    rw [habs] at hd
    refine hd.trans ((Real.log_le_log (by exact_mod_cast hn) hNup).trans ?_)
    rw [Real.log_mul (by norm_num) hn0.ne']
    linarith only [hlog₂, hlogN]
  have hDsub : D ⊆ R := filter_subset _ _
  have hsplit : ((R \ D).card : ℝ) + (D.card : ℝ) = (R.card : ℝ) := by
    exact_mod_cast card_sdiff_add_card_eq_card hDsub
  rw [hrow]
  apply (div_le_iff₀ hlog).2
  have htotal := (div_le_iff₀ hlog).mp hstock
  change (C + (K + 1)) * x ≤ (R.card : ℝ) * Real.log x at htotal
  rw [← hsplit, add_mul] at htotal
  linarith only [htotal, hbad]

end Goldbach.IsolatedLoggap
