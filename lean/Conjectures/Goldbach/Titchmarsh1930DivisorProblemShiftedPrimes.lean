import Mathlib
import Conjectures.TwinPrimes.UnconditionalShort
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh

/-!
# Titchmarsh Divisor Problem for Shifted Primes (1930 / 1961)

We prove unconditionally that there exist constants `c > 0` and `C > 0` such that
for all `N ≥ 4`,
`|∑_{p ≤ N} d(p - 1) - c * N| ≤ C * N * log(log N) / log N`,
with `c = ∑'_{k ≥ 1} μ^2(k) / (k * φ(k)) = 315 ζ(3) / (2 π^4)`.

## Proof outline
1. Elementary Landau asymptotic `∑_{d ≤ X} 1 / φ(d) = c * log X + O(1)` via the
   multiplicative identity `n / φ(n) = ∑_{k ∣ n} μ^2(k) / φ(k)` and harmonic bounds.
2. Unconditional Bombieri–Vinogradov (`OAI.LargePrimeGaps.roughFifthBV`) combined with
   discrete Abel summation by parts (split at `K = ⌊N / (log N)^2⌋₊`) to evaluate
   `∑_{d ≤ Q} π(N; d, 1)` for `Q = ⌊√N / (log N)^B⌋₊`.
3. Dirichlet hyperbola decomposition of `∑_{p ≤ N} d(p - 1)` at cutoff `Q`, with the
   middle range `Q < d ≤ N / Q` bounded via
   `Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh`.
-/

namespace Titchmarsh1930

open scoped BigOperators Classical

/-! ### Part 1: Elementary logarithmic and harmonic bounds -/

private lemma log_two_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have h := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

lemma log_four_gt_one : (1 : ℝ) < Real.log 4 := by
  have he : Real.exp 1 < (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
  simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) he

private lemma log_le_four_rpow_quarter {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 4 : ℝ))
  rw [Real.log_rpow hx] at h1
  linarith

private lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * Real.sqrt x := by
  have h1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h1
  linarith

private lemma log_sq_le_sixteen_sqrt {x : ℝ} (hx : 1 ≤ x) :
    (Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
  have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter hx0
  have h2 : (Real.log x) ^ 2 ≤ (4 * x ^ (1 / 4 : ℝ)) ^ 2 := by nlinarith
  have hpow : (x ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, Real.sqrt_eq_rpow]
    norm_num
  calc
    (Real.log x) ^ 2 ≤ (4 * x ^ (1 / 4 : ℝ)) ^ 2 := h2
    _ = 16 * (x ^ (1 / 4 : ℝ)) ^ 2 := by ring
    _ = 16 * Real.sqrt x := by rw [hpow]

private noncomputable def harm (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ)

private lemma log_succ_le_harm {M : ℕ} (hM : 1 ≤ M) :
    Real.log ((M + 1 : ℕ) : ℝ) ≤ harm M := by
  induction M, hM using Nat.le_induction with
  | base =>
    simp only [harm, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one]
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    norm_num at h ⊢
    linarith
  | succ k hk ih =>
    have hsum : harm (k + 1) = harm k + (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      unfold harm
      exact Finset.sum_Icc_succ_top (by omega) _
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
    have hlog_step : Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤
        (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div hk2_pos.ne' hk1_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk2_pos hk1_pos)
      have h2 : ((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        push_cast
        field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
        ring
      linarith
    rw [hsum]
    linarith

private lemma harm_le_log_add_one {M : ℕ} (hM : 1 ≤ M) :
    harm M ≤ Real.log (M : ℝ) + 1 := by
  induction M, hM using Nat.le_induction with
  | base =>
    simp only [harm, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one,
      Real.log_one, zero_add, le_refl]
  | succ k hk ih =>
    have hsum : harm (k + 1) = harm k + (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      unfold harm
      exact Finset.sum_Icc_succ_top (by omega) _
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hlog_step : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
        Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]
        ring
      linarith
    rw [hsum]
    linarith

private lemma harm_bounds {M : ℕ} (hM : 1 ≤ M) :
    Real.log (M : ℝ) ≤ harm M ∧ harm M ≤ Real.log (M : ℝ) + 1 := by
  refine ⟨?_, harm_le_log_add_one hM⟩
  have h1 : Real.log (M : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ M)
  exact h1.trans (log_succ_le_harm hM)

/-! ### Part 2: Landau's asymptotic for `∑_{d ≤ X} 1 / φ(d)` -/

private lemma odd_le_totient_sq {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    n ≤ n.totient ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    have hp_odd : Odd p := by
      rcases hodd with ⟨m, hm⟩
      by_contra heven
      rw [Nat.not_odd_iff_even] at heven
      have h2p : 2 ∣ p := even_iff_two_dvd.mp heven
      have h2pk : 2 ∣ p ^ k := dvd_trans h2p (dvd_pow_self p (by omega))
      omega
    have hp3 : 3 ≤ p := by
      have h2 := hp.two_le
      rcases hp_odd with ⟨t, ht⟩
      omega
    rw [Nat.totient_prime_pow hp hk]
    have hpow : p ^ (k - 1) ≤ (p ^ (k - 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
    have hp_sq : p ≤ (p - 1) ^ 2 := by
      have h1 : 1 ≤ p := by omega
      zify [h1]
      nlinarith
    calc
      p ^ k = p ^ (k - 1) * p := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      _ ≤ (p ^ (k - 1)) ^ 2 * (p - 1) ^ 2 := Nat.mul_le_mul hpow hp_sq
      _ = (p ^ (k - 1) * (p - 1)) ^ 2 := by ring
  | zero => omega
  | one => norm_num
  | coprime a b ha hb hcop iha ihb =>
    obtain ⟨ha_odd, hb_odd⟩ := Nat.odd_mul.mp hodd
    rw [Nat.totient_mul hcop, mul_pow]
    exact Nat.mul_le_mul (iha (by omega) ha_odd) (ihb (by omega) hb_odd)

private lemma nat_le_two_mul_totient_sq {n : ℕ} (hn : 1 ≤ n) :
    n ≤ 2 * n.totient ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    by_cases hp2 : p = 2
    · subst hp2
      rw [Nat.totient_prime_pow Nat.prime_two hk]
      simp only [show 2 - 1 = 1 by rfl, mul_one]
      have hpow : 2 ^ (k - 1) ≤ (2 ^ (k - 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
      calc
        2 ^ k = 2 * 2 ^ (k - 1) := by
          rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk]
        _ ≤ 2 * (2 ^ (k - 1)) ^ 2 := Nat.mul_le_mul_left 2 hpow
    · have hp_odd : Odd p := by
        rcases hp.eq_two_or_odd with rfl | hmod
        · exact False.elim (hp2 rfl)
        · exact Nat.odd_iff.mpr hmod
      have hpk_odd : Odd (p ^ k) := hp_odd.pow
      have h1 := odd_le_totient_sq hn hpk_odd
      omega
  | zero => omega
  | one => norm_num
  | coprime a b ha hb hcop iha ihb =>
    rw [Nat.totient_mul hcop, mul_pow]
    by_cases ha_odd : Odd a
    · have h1 : a ≤ a.totient ^ 2 := odd_le_totient_sq (by omega) ha_odd
      have h2 : b ≤ 2 * b.totient ^ 2 := ihb (by omega)
      calc
        a * b ≤ a.totient ^ 2 * (2 * b.totient ^ 2) := Nat.mul_le_mul h1 h2
        _ = 2 * (a.totient ^ 2 * b.totient ^ 2) := by ring
    · have ha_even : Even a := Nat.not_odd_iff_even.mp ha_odd
      have h2a : 2 ∣ a := even_iff_two_dvd.mp ha_even
      have hnot2b : ¬ 2 ∣ b := fun h2b => by
        have h2g : 2 ∣ Nat.gcd a b := Nat.dvd_gcd h2a h2b
        rw [hcop.gcd_eq_one] at h2g
        omega
      have hb_odd : Odd b := by
        rw [Nat.odd_iff]
        omega
      have h1 : a ≤ 2 * a.totient ^ 2 := iha (by omega)
      have h2 : b ≤ b.totient ^ 2 := odd_le_totient_sq (by omega) hb_odd
      calc
        a * b ≤ (2 * a.totient ^ 2) * b.totient ^ 2 := Nat.mul_le_mul h1 h2
        _ = 2 * (a.totient ^ 2 * b.totient ^ 2) := by ring

private lemma sqrt_le_two_mul_totient {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (n : ℝ) ≤ 2 * (n.totient : ℝ) := by
  have h1 : (n : ℝ) ≤ 2 * (n.totient : ℝ) ^ 2 := by
    exact_mod_cast nat_le_two_mul_totient_sq hn
  have h2 : (n : ℝ) ≤ (2 * (n.totient : ℝ)) ^ 2 := by nlinarith
  calc
    Real.sqrt (n : ℝ) ≤ Real.sqrt ((2 * (n.totient : ℝ)) ^ 2) := Real.sqrt_le_sqrt h2
    _ = 2 * (n.totient : ℝ) := Real.sqrt_sq (by positivity)

private lemma div_totient_eq_sum_divisors {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (n.totient : ℝ) =
      ∑ k ∈ n.divisors, if Squarefree k then (1 : ℝ) / (k.totient : ℝ) else 0 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p m hp hm =>
    have hp2 : 2 ≤ p := hp.two_le
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hpm1_ne : (p : ℝ) - 1 ≠ 0 := by linarith
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hsub : ({0, 1} : Finset ℕ) ⊆ Finset.range (m + 1) := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hj ⊢
      omega
    have hzero : ∀ j ∈ Finset.range (m + 1), j ∉ ({0, 1} : Finset ℕ) →
        (if Squarefree (p ^ j) then (1 : ℝ) / ((p ^ j).totient : ℝ) else 0) = 0 := by
      intro j hj hj01
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj01
      have hj2 : 2 ≤ j := by omega
      have hnsqf : ¬ Squarefree (p ^ j) := by
        intro hsq
        have hdvd : p * p ∣ p ^ j := by
          refine ⟨p ^ (j - 2), ?_⟩
          rw [← pow_two, ← pow_add, Nat.add_sub_of_le hj2]
        have hu : IsUnit p := hsq p hdvd
        have hp1 : p = 1 := Nat.isUnit_iff.mp hu
        exact hp.ne_one hp1
      simp [hnsqf]
    rw [← Finset.sum_subset hsub hzero]
    rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
    simp only [pow_zero, pow_one, squarefree_one, ↓reduceIte, Nat.totient_one, Nat.cast_one,
      div_one, hp.squarefree, Nat.totient_prime hp]
    rw [Nat.totient_prime_pow hp hm]
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)]
    have hpow_ne : ((p : ℝ) ^ (m - 1)) ≠ 0 := pow_ne_zero _ (by linarith)
    have hpow_eq : (p : ℝ) ^ m = (p : ℝ) ^ (m - 1) * (p : ℝ) := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    rw [hpow_eq]
    field_simp [hpow_ne, hpm1_ne]
    ring
  | zero => omega
  | one =>
    simp [Nat.divisors_one]
  | coprime a b ha hb hcop iha ihb =>
    have ha0 : 0 < a := by omega
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    have h_lhs : ((a * b : ℕ) : ℝ) / ((a * b).totient : ℝ) =
        ((a : ℝ) / (a.totient : ℝ)) * ((b : ℝ) / (b.totient : ℝ)) := by
      rw [Nat.totient_mul hcop]
      push_cast
      ring
    rw [h_lhs, iha ha1, ihb hb1, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_bij (fun xy _ => xy.1 * xy.2) ?_ ?_ ?_ ?_
    · intro xy hxy
      rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hxy
      rw [Nat.mem_divisors]
      exact ⟨mul_dvd_mul hxy.1.1 hxy.2.1, Nat.mul_ne_zero (by omega) (by omega)⟩
    · intro xy₁ hxy₁ xy₂ hxy₂ heq
      rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hxy₁ hxy₂
      have hcop12 : Nat.Coprime xy₁.1 xy₂.2 :=
        (hcop.coprime_dvd_left hxy₁.1.1).coprime_dvd_right hxy₂.2.1
      have hcop21 : Nat.Coprime xy₂.1 xy₁.2 :=
        (hcop.coprime_dvd_left hxy₂.1.1).coprime_dvd_right hxy₁.2.1
      have h12 : xy₁.1 ∣ xy₂.1 := hcop12.dvd_of_dvd_mul_right ⟨xy₁.2, heq.symm⟩
      have h21 : xy₂.1 ∣ xy₁.1 := hcop21.dvd_of_dvd_mul_right ⟨xy₂.2, heq⟩
      have hx : xy₁.1 = xy₂.1 := Nat.dvd_antisymm h12 h21
      have hx_pos : 0 < xy₁.1 := Nat.pos_of_dvd_of_pos hxy₁.1.1 ha0
      have hy : xy₁.2 = xy₂.2 := Nat.eq_of_mul_eq_mul_left hx_pos (by rw [← hx] at heq; exact heq)
      exact Prod.ext hx hy
    · intro k hk
      rw [Nat.mem_divisors] at hk
      have hgcd : Nat.gcd k a * Nat.gcd k b = k := by
        have hdvd1 : Nat.gcd k a ∣ k := Nat.gcd_dvd_left k a
        have hdvd2 : Nat.gcd k b ∣ k := Nat.gcd_dvd_left k b
        have hcop_g : Nat.Coprime (Nat.gcd k a) (Nat.gcd k b) :=
          (hcop.coprime_dvd_left (Nat.gcd_dvd_right k a)).coprime_dvd_right (Nat.gcd_dvd_right k b)
        have h1 : Nat.gcd k a * Nat.gcd k b ∣ k := hcop_g.mul_dvd_of_dvd_of_dvd hdvd1 hdvd2
        have h2 : k ∣ Nat.gcd k a * Nat.gcd k b := by
          have hdiv : k = Nat.gcd k a * (k / Nat.gcd k a) := (Nat.mul_div_cancel' hdvd1).symm
          have hga_pos : 0 < Nat.gcd k a := Nat.gcd_pos_of_pos_right k ha0
          have hcop_q : Nat.Coprime (k / Nat.gcd k a) (a / Nat.gcd k a) :=
            Nat.coprime_div_gcd_div_gcd hga_pos
          have hdab : k / Nat.gcd k a ∣ (a / Nat.gcd k a) * b := by
            have : Nat.gcd k a * (k / Nat.gcd k a) ∣ Nat.gcd k a * ((a / Nat.gcd k a) * b) := by
              rw [← hdiv, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right k a)]
              exact hk.1
            exact (Nat.mul_dvd_mul_iff_left hga_pos).mp this
          have hd1 : k / Nat.gcd k a ∣ b := hcop_q.dvd_of_dvd_mul_left hdab
          have hd2 : k / Nat.gcd k a ∣ k := Nat.div_dvd_of_dvd hdvd1
          have hd3 : k / Nat.gcd k a ∣ Nat.gcd k b := Nat.dvd_gcd hd2 hd1
          calc
            k = Nat.gcd k a * (k / Nat.gcd k a) := hdiv
            _ ∣ Nat.gcd k a * Nat.gcd k b := Nat.mul_dvd_mul_left _ hd3
        exact Nat.dvd_antisymm h1 h2
      refine ⟨(Nat.gcd k a, Nat.gcd k b), ?_, hgcd⟩
      rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors]
      exact ⟨⟨Nat.gcd_dvd_right k a, by omega⟩, ⟨Nat.gcd_dvd_right k b, by omega⟩⟩
    · intro xy hxy
      rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hxy
      have hcop_xy : Nat.Coprime xy.1 xy.2 :=
        (hcop.coprime_dvd_left hxy.1.1).coprime_dvd_right hxy.2.1
      simp only [Nat.squarefree_mul hcop_xy, Nat.totient_mul hcop_xy]
      by_cases h1 : Squarefree xy.1 <;> by_cases h2 : Squarefree xy.2 <;> simp [h1, h2]
      ring

private noncomputable def sqfWeight (k : ℕ) : ℝ :=
  if 1 ≤ k ∧ Squarefree k then (1 : ℝ) / ((k : ℝ) * (k.totient : ℝ)) else 0

private lemma sqfWeight_nonneg (k : ℕ) : 0 ≤ sqfWeight k := by
  unfold sqfWeight
  split_ifs <;> positivity

private lemma sqfWeight_le_inv_rpow {k : ℕ} (hk : 1 ≤ k) :
    sqfWeight k ≤ 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) := by
  unfold sqfWeight
  split_ifs with h
  · have htot_pos : (0 : ℝ) < (k.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hsqrt : Real.sqrt (k : ℝ) ≤ 2 * (k.totient : ℝ) := sqrt_le_two_mul_totient hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · positivity

private lemma sqfWeight_summable : Summable sqfWeight := by
  have hp : Summable (fun k : ℕ => 2 * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left 2
  refine Summable.of_nonneg_of_le sqfWeight_nonneg (fun k => ?_) hp
  rcases eq_or_ne k 0 with rfl | hk0
  · simp [sqfWeight]
  · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hpow : (k : ℝ) * Real.sqrt (k : ℝ) = (k : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hk_pos.le (by norm_num)]
      norm_num
    calc
      sqfWeight k ≤ 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) := sqfWeight_le_inv_rpow hk
      _ = 2 * ((k : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [hpow, div_eq_mul_inv]

private lemma sqfWeight_mul_log_add_two_summable :
    Summable (fun k : ℕ => sqfWeight k * (Real.log (k : ℝ) + 2)) := by
  have hp : Summable (fun k : ℕ => 12 * ((k : ℝ) ^ (5 / 4 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 5 / 4)).mul_left 12
  refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_) hp
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp [sqfWeight]
    · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
      exact mul_nonneg (sqfWeight_nonneg k) (by linarith [Real.log_nonneg hk1])
  · rcases eq_or_ne k 0 with rfl | hk0
    · simp [sqfWeight]
    · have hk : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hlog : Real.log (k : ℝ) + 2 ≤ 6 * (k : ℝ) ^ (1 / 4 : ℝ) := by
        have h1 := log_le_four_rpow_quarter hk_pos
        have h2 : (1 : ℝ) ≤ (k : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
        linarith
      have hpow : (k : ℝ) ^ (1 / 4 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) =
          ((k : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hk_pos.le (by norm_num),
          show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num, ← Real.rpow_sub hk_pos,
          show (1 / 4 : ℝ) - 3 / 2 = -(5 / 4) by norm_num, Real.rpow_neg hk_pos.le]
      calc
        sqfWeight k * (Real.log (k : ℝ) + 2)
          ≤ (2 / ((k : ℝ) * Real.sqrt (k : ℝ))) * (6 * (k : ℝ) ^ (1 / 4 : ℝ)) :=
            mul_le_mul (sqfWeight_le_inv_rpow hk) hlog
              (by linarith [Real.log_nonneg hk1]) (by positivity)
        _ = 12 * ((k : ℝ) ^ (1 / 4 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))) := by ring
        _ = 12 * ((k : ℝ) ^ (5 / 4 : ℝ))⁻¹ := by rw [hpow]

noncomputable def cTitchmarsh : ℝ :=
  ∑' k : ℕ, sqfWeight k

lemma one_le_cTitchmarsh : (1 : ℝ) ≤ cTitchmarsh := by
  have h1 : sqfWeight 1 = 1 := by simp [sqfWeight]
  rw [← h1]
  exact sqfWeight_summable.le_tsum 1 (fun k _ => sqfWeight_nonneg k)

private lemma inv_mul_sqrt_le_two_diff {k : ℕ} (hk : 2 ≤ k) :
    (1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ)) ≤
      2 * ((1 : ℝ) / Real.sqrt ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 1 ≤ k - 1 := by omega
    positivity
  set u := Real.sqrt ((k - 1 : ℕ) : ℝ)
  set v := Real.sqrt (k : ℝ)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr hkm1_pos
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hk_pos
  have huv : u ≤ v := Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le k 1)
  have hv_sq : v ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
  have hu_sq : u ^ 2 = ((k - 1 : ℕ) : ℝ) := Real.sq_sqrt hkm1_pos.le
  have hdiff_sq : v ^ 2 - u ^ 2 = 1 := by
    rw [hv_sq, hu_sq, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    ring
  have hdiff : v - u = 1 / (v + u) := by
    have hsum_ne : v + u ≠ 0 := by positivity
    field_simp [hsum_ne]
    nlinarith
  have h1 : (1 : ℝ) / u - (1 : ℝ) / v = 1 / (u * v * (v + u)) := by
    have hsum_ne : v + u ≠ 0 := by positivity
    rw [div_sub_div _ _ hu_pos.ne' hv_pos.ne', one_mul, mul_one, hdiff]
    field_simp [hu_pos.ne', hv_pos.ne', hsum_ne]
  have hden : u * v * (v + u) ≤ 2 * ((k : ℝ) * v) := by
    have hvu : v + u ≤ 2 * v := by linarith
    calc
      u * v * (v + u) ≤ v * v * (2 * v) := by nlinarith
      _ = 2 * (v ^ 2 * v) := by ring
      _ = 2 * ((k : ℝ) * v) := by rw [hv_sq]
  rw [h1]
  have hle : (1 : ℝ) / (2 * ((k : ℝ) * v)) ≤ 1 / (u * v * (v + u)) :=
    one_div_le_one_div_of_le (by positivity) hden
  have h2 : (1 : ℝ) / ((k : ℝ) * v) = 2 * ((1 : ℝ) / (2 * ((k : ℝ) * v))) := by ring
  linarith

private lemma sum_Ioc_sqfWeight_le {X M : ℕ} (hX : 1 ≤ X) :
    ∑ k ∈ Finset.Ioc X M, sqfWeight k ≤ 4 / Real.sqrt (X : ℝ) := by
  by_cases hXM : M ≤ X
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · push Not at hXM
    have htele : ∀ n : ℕ, X ≤ n →
        ∑ k ∈ Finset.Ioc X n,
          ((1 : ℝ) / Real.sqrt ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (k : ℝ)) =
        (1 : ℝ) / Real.sqrt (X : ℝ) - (1 : ℝ) / Real.sqrt (n : ℝ) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        rw [Finset.sum_Ioc_succ_top hm, ih, Nat.add_sub_cancel]
        ring
    calc
      ∑ k ∈ Finset.Ioc X M, sqfWeight k
        ≤ ∑ k ∈ Finset.Ioc X M,
            4 * ((1 : ℝ) / Real.sqrt ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkX : X < k := (Finset.mem_Ioc.mp hk).1
          have hk2 : 2 ≤ k := by omega
          calc
            sqfWeight k ≤ 2 / ((k : ℝ) * Real.sqrt (k : ℝ)) := sqfWeight_le_inv_rpow (by omega)
            _ = 2 * ((1 : ℝ) / ((k : ℝ) * Real.sqrt (k : ℝ))) := by ring
            _ ≤ 2 * (2 * ((1 : ℝ) / Real.sqrt ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (k : ℝ))) :=
              mul_le_mul_of_nonneg_left (inv_mul_sqrt_le_two_diff hk2) (by norm_num)
            _ = 4 * ((1 : ℝ) / Real.sqrt ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (k : ℝ)) := by
              ring
      _ = 4 * ∑ k ∈ Finset.Ioc X M,
            ((1 : ℝ) / Real.sqrt ((k - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (k : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = 4 * ((1 : ℝ) / Real.sqrt (X : ℝ) - (1 : ℝ) / Real.sqrt (M : ℝ)) := by
          rw [htele M hXM.le]
      _ ≤ 4 * ((1 : ℝ) / Real.sqrt (X : ℝ)) := by
          have hnn : 0 ≤ (1 : ℝ) / Real.sqrt (M : ℝ) := by positivity
          linarith
      _ = 4 / Real.sqrt (X : ℝ) := by ring

private lemma tsum_sqfWeight_tail_le {X : ℕ} (hX : 1 ≤ X) :
    (∑' k : ℕ, if X < k then sqfWeight k else 0) ≤ 4 / Real.sqrt (X : ℝ) := by
  have hsum : Summable (fun k : ℕ => if X < k then sqfWeight k else 0) :=
    Summable.of_nonneg_of_le
      (fun k => by split_ifs <;> [exact sqfWeight_nonneg k; exact le_refl 0])
      (fun k => by split_ifs <;> [exact le_refl _; exact sqfWeight_nonneg k])
      sqfWeight_summable
  refine hsum.tsum_le_of_sum_range_le fun n => ?_
  have heq : ∑ k ∈ Finset.range n, (if X < k then sqfWeight k else 0) =
      ∑ k ∈ Finset.Ioc X (n - 1), sqfWeight k := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
    omega
  rw [heq]
  exact sum_Ioc_sqfWeight_le hX

private lemma sum_Icc_divisors_eq (X : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ d ∈ Finset.Icc 1 X, ∑ k ∈ d.divisors, f d k =
      ∑ k ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc 1 (X / k), f (k * m) k := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨hd1, hdX⟩, hk_dvd, _⟩ := hp
    have hk1 : 1 ≤ p.2 := Nat.pos_of_dvd_of_pos hk_dvd (by omega)
    have hkX : p.2 ≤ X := le_trans (Nat.le_of_dvd (by omega) hk_dvd) hdX
    have hq1 : 1 ≤ p.1 / p.2 := Nat.div_pos (Nat.le_of_dvd (by omega) hk_dvd) hk1
    have hqX : p.1 / p.2 ≤ X / p.2 := Nat.div_le_div_right hdX
    exact ⟨⟨hk1, hkX⟩, ⟨hq1, hqX⟩⟩
  · rintro ⟨d₁, k₁⟩ hp₁ ⟨d₂, k₂⟩ hp₂ heq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp₁ hp₂
    dsimp only at heq
    injection heq with h2 hq
    subst h2
    have hq' : d₁ / k₁ = d₂ / k₁ := by simpa using hq
    have h1 : d₁ = d₂ := by
      calc
        d₁ = k₁ * (d₁ / k₁) := (Nat.mul_div_cancel' hp₁.2.1).symm
        _ = k₁ * (d₂ / k₁) := by rw [hq']
        _ = d₂ := Nat.mul_div_cancel' hp₂.2.1
    subst h1
    rfl
  · intro q hq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    obtain ⟨⟨hk1, hkX⟩, ⟨hm1, hmX⟩⟩ := hq
    refine ⟨⟨q.1 * q.2, q.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      have hmul1 : 1 ≤ q.1 * q.2 := Nat.mul_pos hk1 hm1
      have hmulX : q.1 * q.2 ≤ X := by
        calc
          q.1 * q.2 ≤ q.1 * (X / q.1) := Nat.mul_le_mul_left q.1 hmX
          _ ≤ X := Nat.mul_div_le X q.1
      exact ⟨⟨hmul1, hmulX⟩, dvd_mul_right q.1 q.2, by omega⟩
    · exact Sigma.ext rfl (by simp [Nat.mul_div_cancel_left q.2 (by omega : 0 < q.1)])
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
    rw [Nat.mul_div_cancel' hp.2.1]

private lemma sum_inv_totient_eq_sum_harm {X : ℕ} :
    ∑ d ∈ Finset.Icc 1 X, (1 : ℝ) / (d.totient : ℝ) =
      ∑ k ∈ Finset.Icc 1 X, sqfWeight k * harm (X / k) := by
  have h1 : ∀ d ∈ Finset.Icc 1 X,
      (1 : ℝ) / (d.totient : ℝ) =
        ∑ k ∈ d.divisors, if Squarefree k then (1 : ℝ) / ((d : ℝ) * (k.totient : ℝ)) else 0 := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    have hdiv := div_totient_eq_sum_divisors hd1
    have h2 : (1 : ℝ) / (d.totient : ℝ) = (1 / (d : ℝ)) * ((d : ℝ) / (d.totient : ℝ)) := by
      field_simp [hd_ne]
    rw [h2, hdiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl h1, sum_Icc_divisors_eq]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  unfold sqfWeight harm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [hk1, true_and]
  split_ifs with hsq
  · push_cast
    ring
  · ring

private lemma sum_inv_totient_asymp :
    ∃ Cφ : ℝ, 0 < Cφ ∧ ∀ X : ℕ, 1 ≤ X →
      |(∑ d ∈ Finset.Icc 1 X, (1 : ℝ) / (d.totient : ℝ)) - cTitchmarsh * Real.log (X : ℝ)| ≤ Cφ := by
  let Cφ : ℝ := (∑' k : ℕ, sqfWeight k * (Real.log (k : ℝ) + 2)) + 9
  have hCφ_pos : 0 < Cφ := by
    have hnn : 0 ≤ ∑' k : ℕ, sqfWeight k * (Real.log (k : ℝ) + 2) := by
      refine tsum_nonneg fun k => ?_
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [sqfWeight]
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
        exact mul_nonneg (sqfWeight_nonneg k) (by linarith [Real.log_nonneg hk1])
    linarith
  refine ⟨Cφ, hCφ_pos, fun X hX => ?_⟩
  rw [sum_inv_totient_eq_sum_harm]
  have hc_split : cTitchmarsh =
      (∑ k ∈ Finset.Icc 1 X, sqfWeight k) +
      (∑' k : ℕ, if X < k then sqfWeight k else 0) := by
    unfold cTitchmarsh
    have hpart : ∀ k : ℕ, sqfWeight k =
        (if k ∈ Finset.Icc 1 X then sqfWeight k else 0) +
        (if X < k then sqfWeight k else 0) := by
      intro k
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [sqfWeight]
      · by_cases hkX : k ≤ X
        · have hmem : k ∈ Finset.Icc 1 X := Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0, hkX⟩
          have hnot : ¬ X < k := by omega
          simp [hmem, hnot]
        · have hnot : k ∉ Finset.Icc 1 X := by simp [Finset.mem_Icc]; omega
          have hgt : X < k := by omega
          simp [hnot, hgt]
    have hsum1 : Summable (fun k : ℕ => if k ∈ Finset.Icc 1 X then sqfWeight k else 0) :=
      summable_of_ne_finset_zero (s := Finset.Icc 1 X) (fun k hk => ite_eq_right hk)
    have hsum2 : Summable (fun k : ℕ => if X < k then sqfWeight k else 0) :=
      Summable.of_nonneg_of_le
        (fun k => by split_ifs <;> [exact sqfWeight_nonneg k; exact le_refl 0])
        (fun k => by split_ifs <;> [exact le_refl _; exact sqfWeight_nonneg k])
        sqfWeight_summable
    rw [tsum_congr hpart, hsum1.tsum_add hsum2, tsum_eq_sum (s := Finset.Icc 1 X) (fun k hk => ite_eq_right hk)]
    congr 1
    exact Finset.sum_congr rfl fun k hk => ite_eq_left hk
  have hdiff : (∑ k ∈ Finset.Icc 1 X, sqfWeight k * harm (X / k)) - cTitchmarsh * Real.log (X : ℝ) =
      (∑ k ∈ Finset.Icc 1 X, sqfWeight k * (harm (X / k) - Real.log (X : ℝ))) -
      (∑' k : ℕ, if X < k then sqfWeight k else 0) * Real.log (X : ℝ) := by
    rw [hc_split, add_mul, Finset.sum_mul, ← sub_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hdiff]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast hX)
  have hterm : ∀ k ∈ Finset.Icc 1 X,
      |sqfWeight k * (harm (X / k) - Real.log (X : ℝ))| ≤
        sqfWeight k * (Real.log (k : ℝ) + 2) := by
    intro k hk
    obtain ⟨hk1, hkX⟩ := Finset.mem_Icc.mp hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hM1 : 1 ≤ X / k := Nat.div_pos hkX hk1
    have hM_pos : (0 : ℝ) < ((X / k : ℕ) : ℝ) := by positivity
    have hM_le : ((X / k : ℕ) : ℝ) ≤ (X : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos]
      exact_mod_cast Nat.div_mul_le_self X k
    have hM_ge : (X : ℝ) / (2 * (k : ℝ)) ≤ ((X / k : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : X < k * (X / k + 1) := by
        have := Nat.div_add_mod X k
        have := Nat.mod_lt X (by omega : 0 < k)
        nlinarith
      have h2 : X / k + 1 ≤ 2 * (X / k) := by omega
      have h3 : X ≤ 2 * k * (X / k) := by nlinarith
      have h3R : (X : ℝ) ≤ ((2 * k * (X / k) : ℕ) : ℝ) := by exact_mod_cast h3
      push_cast at h3R
      linarith
    have hlogM_le : Real.log ((X / k : ℕ) : ℝ) ≤ Real.log (X : ℝ) - Real.log (k : ℝ) := by
      rw [← Real.log_div hX_pos.ne' hk_pos.ne']
      exact Real.log_le_log hM_pos hM_le
    have hlogM_ge : Real.log (X : ℝ) - Real.log (k : ℝ) - Real.log 2 ≤
        Real.log ((X / k : ℕ) : ℝ) := by
      have h1 : Real.log ((X : ℝ) / (2 * (k : ℝ))) ≤ Real.log ((X / k : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) hM_ge
      rw [Real.log_div hX_pos.ne' (by positivity), Real.log_mul (by norm_num) hk_pos.ne'] at h1
      linarith
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    obtain ⟨hh_lo, hh_hi⟩ := harm_bounds hM1
    have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast hk1)
    have habs : |harm (X / k) - Real.log (X : ℝ)| ≤ Real.log (k : ℝ) + 2 := by
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_nonneg (sqfWeight_nonneg k)]
    exact mul_le_mul_of_nonneg_left habs (sqfWeight_nonneg k)
  have hmain : |∑ k ∈ Finset.Icc 1 X, sqfWeight k * (harm (X / k) - Real.log (X : ℝ))| ≤
      ∑' k : ℕ, sqfWeight k * (Real.log (k : ℝ) + 2) := by
    calc
      |∑ k ∈ Finset.Icc 1 X, sqfWeight k * (harm (X / k) - Real.log (X : ℝ))|
        ≤ ∑ k ∈ Finset.Icc 1 X, |sqfWeight k * (harm (X / k) - Real.log (X : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.Icc 1 X, sqfWeight k * (Real.log (k : ℝ) + 2) :=
          Finset.sum_le_sum hterm
      _ ≤ ∑' k : ℕ, sqfWeight k * (Real.log (k : ℝ) + 2) :=
          sqfWeight_mul_log_add_two_summable.sum_le_tsum (Finset.Icc 1 X) fun k _ => by
            rcases eq_or_ne k 0 with rfl | hk0
            · simp [sqfWeight]
            · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
              exact mul_nonneg (sqfWeight_nonneg k) (by linarith [Real.log_nonneg hk1])
  have htail_nn : 0 ≤ ∑' k : ℕ, if X < k then sqfWeight k else 0 :=
    tsum_nonneg fun k => by split_ifs <;> [exact sqfWeight_nonneg k; exact le_refl 0]
  have htail : |(∑' k : ℕ, if X < k then sqfWeight k else 0) * Real.log (X : ℝ)| ≤ 8 := by
    rw [abs_of_nonneg (mul_nonneg htail_nn hlogX_nn)]
    calc
      (∑' k : ℕ, if X < k then sqfWeight k else 0) * Real.log (X : ℝ)
        ≤ (4 / Real.sqrt (X : ℝ)) * (2 * Real.sqrt (X : ℝ)) :=
          mul_le_mul (tsum_sqfWeight_tail_le hX) (log_le_two_sqrt hX_pos) hlogX_nn (by positivity)
      _ = 8 := by
          have hsq_ne : Real.sqrt (X : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hX_pos).ne'
          field_simp [hsq_ne]
          ring
  calc
    |(∑ k ∈ Finset.Icc 1 X, sqfWeight k * (harm (X / k) - Real.log (X : ℝ))) -
        (∑' k : ℕ, if X < k then sqfWeight k else 0) * Real.log (X : ℝ)|
      ≤ |∑ k ∈ Finset.Icc 1 X, sqfWeight k * (harm (X / k) - Real.log (X : ℝ))| +
          |(∑' k : ℕ, if X < k then sqfWeight k else 0) * Real.log (X : ℝ)| := abs_sub _ _
    _ ≤ (∑' k : ℕ, sqfWeight k * (Real.log (k : ℝ) + 2)) + 8 := add_le_add hmain htail
    _ ≤ Cφ := by dsimp only [Cφ]; linarith

/-! ### Part 3: Prime counting in arithmetic progressions `p ≡ 1 (mod d)` -/

private lemma dvd_sub_one_iff_mod {p d : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d) :
    d ∣ (p - 1) ↔ p % d = 1 % d := by
  constructor
  · rintro ⟨k, hk⟩
    have hp_eq : p = d * k + 1 := by omega
    rw [hp_eq, Nat.mul_add_mod]
  · intro hmod
    have h1 : p = d * (p / d) + p % d := (Nat.div_add_mod p d).symm
    by_cases hd1 : d = 1
    · subst hd1; exact one_dvd _
    · have h1mod : 1 % d = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1mod] at hmod
      refine ⟨p / d, ?_⟩
      omega

private noncomputable def piOne (X d : ℕ) : ℝ :=
  (((Finset.Icc 2 X).filter (fun p : ℕ => p.Prime ∧ p % d = 1 % d)).card : ℝ)

private noncomputable def thetaOne (X d : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 2 X).filter (fun p : ℕ => p.Prime ∧ p % d = 1 % d), Real.log (p : ℝ)

private noncomputable def psiOne (X d : ℕ) : ℝ :=
  ∑ k ∈ (Finset.Ioc 0 X).filter (fun k : ℕ => k % d = 1 % d),
    ArithmeticFunction.vonMangoldt k

private lemma psiOne_err_le_endpointError {X d : ℕ} (hd : 1 ≤ d) :
    |psiOne X d - (X : ℝ) / (d.totient : ℝ)| ≤
      (OAI.LargePrimeGaps.endpointError (X : ℝ) d : ℝ) := by
  have hlt : 1 % d < d := Nat.mod_lt 1 (by omega)
  have hcop : Nat.Coprime (1 % d) d := by
    rcases eq_or_ne d 1 with rfl | hd1
    · simp
    · rw [Nat.mod_eq_of_lt (by omega)]
      exact Nat.coprime_one_left d
  have h0 := OAI.LargePrimeGaps.endpointClassError_le X hlt hcop
  unfold psiOne
  simpa only [OAI.LargePrimeGaps.residuePrefix, OAI.LargePrimeGaps.residueSlice] using h0

private lemma psiOne_sub_thetaOne_bounds {X d : ℕ} (hX : 2 ≤ X) :
    0 ≤ psiOne X d - thetaOne X d ∧
      psiOne X d - thetaOne X d ≤ 2 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by
  have htheta_eq : thetaOne X d =
      ∑ k ∈ ((Finset.Ioc 0 X).filter (fun k : ℕ => k % d = 1 % d)).filter Nat.Prime,
        ArithmeticFunction.vonMangoldt k := by
    unfold thetaOne
    refine Finset.sum_congr ?_ fun k hk => ?_
    · ext k
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨hk2, hkX⟩, hkp, hkmod⟩
        exact ⟨⟨⟨by omega, hkX⟩, hkmod⟩, hkp⟩
      · rintro ⟨⟨⟨_, hkX⟩, hkmod⟩, hkp⟩
        exact ⟨⟨hkp.two_le, hkX⟩, hkp, hkmod⟩
    · have hkp : k.Prime := (Finset.mem_filter.mp hk).2
      exact (ArithmeticFunction.vonMangoldt_apply_prime hkp).symm
  have hsplit := Finset.sum_filter_add_sum_filter_not
    ((Finset.Ioc 0 X).filter (fun k : ℕ => k % d = 1 % d)) Nat.Prime
    (fun k => ArithmeticFunction.vonMangoldt k)
  have hdiff : psiOne X d - thetaOne X d =
      ∑ k ∈ ((Finset.Ioc 0 X).filter (fun k : ℕ => k % d = 1 % d)).filter
          (fun k => ¬ k.Prime),
        ArithmeticFunction.vonMangoldt k := by
    unfold psiOne
    rw [htheta_eq]
    linarith
  rw [hdiff]
  refine ⟨Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg, ?_⟩
  let S : Finset ℕ := (Finset.Ioc 0 X).filter (fun k : ℕ => ¬ k.Prime ∧ IsPrimePow k)
  have hsub_sum :
      ∑ k ∈ ((Finset.Ioc 0 X).filter (fun k : ℕ => k % d = 1 % d)).filter
          (fun k => ¬ k.Prime),
        ArithmeticFunction.vonMangoldt k ≤
      ∑ k ∈ S, ArithmeticFunction.vonMangoldt k := by
    have h1 : ∑ k ∈ ((Finset.Ioc 0 X).filter (fun k : ℕ => k % d = 1 % d)).filter
          (fun k => ¬ k.Prime), ArithmeticFunction.vonMangoldt k =
        ∑ k ∈ (Finset.Ioc 0 X).filter (fun k : ℕ => k % d = 1 % d),
          (if ¬ k.Prime then ArithmeticFunction.vonMangoldt k else 0) := Finset.sum_filter _ _
    have h2 : ∑ k ∈ S, ArithmeticFunction.vonMangoldt k =
        ∑ k ∈ Finset.Ioc 0 X,
          (if ¬ k.Prime ∧ IsPrimePow k then ArithmeticFunction.vonMangoldt k else 0) :=
      Finset.sum_filter _ _
    rw [h1, h2]
    have hsub : (Finset.Ioc 0 X).filter (fun k : ℕ => k % d = 1 % d) ⊆
        Finset.Ioc 0 X := Finset.filter_subset _ _
    calc
      ∑ k ∈ (Finset.Ioc 0 X).filter (fun k : ℕ => k % d = 1 % d),
          (if ¬ k.Prime then ArithmeticFunction.vonMangoldt k else 0)
        ≤ ∑ k ∈ Finset.Ioc 0 X,
            (if ¬ k.Prime then ArithmeticFunction.vonMangoldt k else 0) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => ?_
          by_cases hnp : ¬ k.Prime
          · simp [hnp, ArithmeticFunction.vonMangoldt_nonneg]
          · simp [hnp]
      _ = ∑ k ∈ Finset.Ioc 0 X,
            (if ¬ k.Prime ∧ IsPrimePow k then ArithmeticFunction.vonMangoldt k else 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hnp : ¬ k.Prime
          · by_cases hpp : IsPrimePow k
            · simp [hnp, hpp]
            · simp [hnp, hpp, ArithmeticFunction.vonMangoldt_apply]
          · simp [hnp]
  have hS_sub : S ⊆ ((Finset.Icc 2 (Nat.sqrt X)) ×ˢ (Finset.Icc 2 (Nat.log 2 X))).image
      (fun pm : ℕ × ℕ => pm.1 ^ pm.2) := by
    intro k hk
    simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hk
    obtain ⟨⟨_, hkX⟩, hnp, hpp⟩ := hk
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, m, hp, hm, rfl⟩ := hpp
    have hm2 : 2 ≤ m := by
      rcases eq_or_ne m 1 with rfl | hm1
      · simp at hnp; exact False.elim (hnp hp)
      · omega
    have hp_sq : p * p ≤ X := by
      have : p ^ 2 ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm2
      rw [pow_two] at this
      omega
    have hp_le : p ≤ Nat.sqrt X := Nat.le_sqrt.mpr hp_sq
    have h2m : 2 ^ m ≤ X := by
      have : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
      omega
    have hm_le : m ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by omega) h2m
    rw [Finset.mem_image]
    refine ⟨(p, m), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨hp.two_le, hp_le⟩, ⟨hm2, hm_le⟩⟩
  have hcard : (S.card : ℝ) ≤ Real.sqrt (X : ℝ) * (2 * Real.log (X : ℝ)) := by
    have hc1 : S.card ≤ Nat.sqrt X * Nat.log 2 X := by
      calc
        S.card ≤ (((Finset.Icc 2 (Nat.sqrt X)) ×ˢ (Finset.Icc 2 (Nat.log 2 X))).image
            (fun pm : ℕ × ℕ => pm.1 ^ pm.2)).card := Finset.card_le_card hS_sub
        _ ≤ ((Finset.Icc 2 (Nat.sqrt X)) ×ˢ (Finset.Icc 2 (Nat.log 2 X))).card :=
            Finset.card_image_le
        _ = (Finset.Icc 2 (Nat.sqrt X)).card * (Finset.Icc 2 (Nat.log 2 X)).card :=
            Finset.card_product _ _
        _ ≤ Nat.sqrt X * Nat.log 2 X := by
            refine Nat.mul_le_mul ?_ ?_ <;> (rw [Nat.card_Icc]; omega)
    have hsqrt_le : (Nat.sqrt X : ℝ) ≤ Real.sqrt (X : ℝ) := by
      rw [Real.le_sqrt (by positivity) (by positivity)]
      have hsq : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
      have hsqR : ((Nat.sqrt X * Nat.sqrt X : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hsq
      push_cast at hsqR
      nlinarith
    have hlog2_le : (Nat.log 2 X : ℝ) ≤ 2 * Real.log (X : ℝ) := by
      have hpow : (2 : ℝ) ^ (Nat.log 2 X) ≤ (X : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)
      have hlg := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow] at hlg
      have hhalf := log_two_ge_half
      nlinarith
    calc
      (S.card : ℝ) ≤ ((Nat.sqrt X * Nat.log 2 X : ℕ) : ℝ) := by exact_mod_cast hc1
      _ = (Nat.sqrt X : ℝ) * (Nat.log 2 X : ℝ) := by push_cast; rfl
      _ ≤ Real.sqrt (X : ℝ) * (2 * Real.log (X : ℝ)) :=
          mul_le_mul hsqrt_le hlog2_le (by positivity) (by positivity)
  have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))
  calc
    ∑ k ∈ ((Finset.Ioc 0 X).filter (fun k : ℕ => k % d = 1 % d)).filter
        (fun k => ¬ k.Prime),
      ArithmeticFunction.vonMangoldt k
      ≤ ∑ k ∈ S, ArithmeticFunction.vonMangoldt k := hsub_sum
    _ ≤ ∑ _k ∈ S, Real.log (X : ℝ) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkX : k ≤ X := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).2
        have hk_pos : 0 < k := ((Finset.mem_filter.mp hk).2.2).pos
        calc
          ArithmeticFunction.vonMangoldt k ≤ Real.log (k : ℝ) :=
            ArithmeticFunction.vonMangoldt_le_log
          _ ≤ Real.log (X : ℝ) := Real.log_le_log (by positivity) (by exact_mod_cast hkX)
    _ = (S.card : ℝ) * Real.log (X : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Real.sqrt (X : ℝ) * (2 * Real.log (X : ℝ))) * Real.log (X : ℝ) :=
        mul_le_mul_of_nonneg_right hcard hlogX_nn
    _ = 2 * Real.sqrt (X : ℝ) * (Real.log (X : ℝ)) ^ 2 := by ring

private lemma thetaOne_nonneg (X d : ℕ) : 0 ≤ thetaOne X d := by
  unfold thetaOne
  refine Finset.sum_nonneg fun p hp => ?_
  have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
  exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))

private lemma piOne_le_div {X d : ℕ} (hd : 1 ≤ d) :
    piOne X d ≤ (X : ℝ) / (d : ℝ) := by
  unfold piOne
  have hcard : ((Finset.Icc 2 X).filter (fun p : ℕ => p.Prime ∧ p % d = 1 % d)).card ≤
      (Finset.Icc 1 (X / d)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p - 1) / d) ?_ ?_
    · intro p hp
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
      obtain ⟨⟨hp2, hpX⟩, _, hmod⟩ := hp
      have hdvd : d ∣ (p - 1) := (dvd_sub_one_iff_mod (by omega) hd).mpr hmod
      have hq1 : 1 ≤ (p - 1) / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd
      have hqX : (p - 1) / d ≤ X / d := Nat.div_le_div_right (by omega)
      exact ⟨hq1, hqX⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hp₁ hp₂
      have hd1 : d ∣ (p₁ - 1) := (dvd_sub_one_iff_mod (by omega) hd).mpr hp₁.2.2
      have hd2 : d ∣ (p₂ - 1) := (dvd_sub_one_iff_mod (by omega) hd).mpr hp₂.2.2
      have hsub : p₁ - 1 = p₂ - 1 := by
        calc
          p₁ - 1 = d * ((p₁ - 1) / d) := (Nat.mul_div_cancel' hd1).symm
          _ = d * ((p₂ - 1) / d) := by rw [heq]
          _ = p₂ - 1 := Nat.mul_div_cancel' hd2
      omega
  have hR : (((Finset.Icc 2 X).filter (fun p : ℕ => p.Prime ∧ p % d = 1 % d)).card : ℝ) ≤
      ((X / d : ℕ) : ℝ) := by
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    exact_mod_cast hcard
  have hdiv : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self X d
  exact hR.trans hdiv

private lemma thetaOne_le_div_mul_log {k d : ℕ} (hk : 2 ≤ k) (hd : 1 ≤ d) :
    thetaOne k d ≤ ((k : ℝ) / (d : ℝ)) * Real.log (k : ℝ) := by
  have h1 : thetaOne k d ≤ piOne k d * Real.log (k : ℝ) := by
    unfold thetaOne piOne
    calc
      ∑ p ∈ (Finset.Icc 2 k).filter (fun p : ℕ => p.Prime ∧ p % d = 1 % d), Real.log (p : ℝ)
        ≤ ∑ _p ∈ (Finset.Icc 2 k).filter (fun p : ℕ => p.Prime ∧ p % d = 1 % d), Real.log (k : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hp2, hpk⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1
          exact Real.log_le_log (by positivity) (by exact_mod_cast hpk)
      _ = (((Finset.Icc 2 k).filter (fun p : ℕ => p.Prime ∧ p % d = 1 % d)).card : ℝ) *
            Real.log (k : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hlog_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ k))
  exact h1.trans (mul_le_mul_of_nonneg_right (piOne_le_div hd) hlog_nn)

private lemma abel_sum_Icc (f g : ℕ → ℝ) {N : ℕ} (hN : 2 ≤ N) :
    ∑ k ∈ Finset.Icc 2 N, f k * g k =
      (∑ k ∈ Finset.Icc 2 N, f k) * g N +
      ∑ k ∈ Finset.Icc 2 (N - 1), (∑ j ∈ Finset.Icc 2 k, f j) * (g k - g (k + 1)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    simp
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1), ih,
      Finset.sum_Icc_succ_top (by omega : 2 ≤ n + 1)]
    have hsub : n + 1 - 1 = n := by omega
    rw [hsub]
    have hsplit : ∑ k ∈ Finset.Icc 2 n, (∑ j ∈ Finset.Icc 2 k, f j) * (g k - g (k + 1)) =
        (∑ k ∈ Finset.Icc 2 (n - 1), (∑ j ∈ Finset.Icc 2 k, f j) * (g k - g (k + 1))) +
        (∑ j ∈ Finset.Icc 2 n, f j) * (g n - g (n + 1)) := by
      have hn1 : n - 1 + 1 = n := by omega
      conv_lhs => rw [← hn1]
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n - 1 + 1), hn1]
    rw [hsplit]
    ring

private lemma piOne_eq_abel (N d : ℕ) (hN : 2 ≤ N) :
    piOne N d = thetaOne N d * (Real.log (N : ℝ))⁻¹ +
      ∑ k ∈ Finset.Icc 2 (N - 1),
        thetaOne k d * ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) := by
  let f : ℕ → ℝ := fun k => if k.Prime ∧ k % d = 1 % d then Real.log (k : ℝ) else 0
  let g : ℕ → ℝ := fun k => (Real.log (k : ℝ))⁻¹
  have hpi_eq : piOne N d = ∑ k ∈ Finset.Icc 2 N, f k * g k := by
    unfold piOne
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hlk_ne : Real.log (k : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
    dsimp only [f, g]
    split_ifs <;> simp [hlk_ne]
  have htheta_eq : ∀ n : ℕ, ∑ j ∈ Finset.Icc 2 n, f j = thetaOne n d := by
    intro n
    unfold thetaOne
    rw [Finset.sum_filter]
  rw [hpi_eq, abel_sum_Icc f g hN]
  simp_rw [htheta_eq]
  rfl

private lemma inv_log_diff_bounds {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ (Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹ ∧
      (k : ℝ) * ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) ≤
        1 / (Real.log (k : ℝ)) ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hlk_pos : 0 < Real.log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hlk_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
    Real.log_le_log hk_pos (by exact_mod_cast Nat.le_succ k)
  have hlk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := lt_of_lt_of_le hlk_pos hlk_le
  have hsub_eq : (Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹ =
      (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) /
        (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
    field_simp [hlk_pos.ne', hlk1_pos.ne']
  rw [hsub_eq]
  refine ⟨div_nonneg (sub_nonneg.mpr hlk_le) (by positivity), ?_⟩
  have hlog_step : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
    rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
    have h2 : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
      push_cast
      field_simp [hk_pos.ne']
      ring
    linarith
  have hden : (Real.log (k : ℝ)) ^ 2 ≤ Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hlk_le hlk_pos.le
  calc
    (k : ℝ) * ((Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) /
        (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)))
      ≤ (k : ℝ) * ((1 / (k : ℝ)) / (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))) := by
        gcongr
    _ = 1 / (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
        field_simp [hk_pos.ne']
    _ ≤ 1 / (Real.log (k : ℝ)) ^ 2 := one_div_le_one_div_of_le (by positivity) hden

private lemma sum_inv_log_diff_le_two {N : ℕ} (hN : 2 ≤ N) :
    ∑ k ∈ Finset.Icc 2 (N - 1),
        ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) ≤ 2 := by
  have htele : ∑ k ∈ Finset.Icc 2 (N - 1),
      ((Real.log (k : ℝ))⁻¹ - (Real.log ((k + 1 : ℕ) : ℝ))⁻¹) =
      (Real.log (2 : ℝ))⁻¹ - (Real.log (N : ℝ))⁻¹ := by
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hsub : n + 1 - 1 = n := by omega
      rw [hsub]
      have hn1 : n - 1 + 1 = n := by omega
      conv_lhs => rw [← hn1]
      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n - 1 + 1), hn1, ih]
      ring
  rw [htele]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := log_two_ge_half
  have hinv2 : (Real.log 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hinvN : 0 ≤ (Real.log (N : ℝ))⁻¹ := by
    have : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    positivity
  linarith

private lemma sum_inv_log_sq_le {N : ℕ} (hN : 4 ≤ N) :
    ∑ k ∈ Finset.Icc 2 (N - 1), (1 : ℝ) / (Real.log (k : ℝ)) ^ 2 ≤
      68 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  let M : ℕ := Nat.sqrt N
  have hM2 : 2 ≤ M := by
    rw [Nat.le_sqrt]
    omega
  have hM_lt : M < N := by
    have hsq : M * M ≤ N := Nat.sqrt_le N
    nlinarith
  have hMN : M ≤ N - 1 := by omega
  have hpart : Finset.Icc 2 (N - 1) = Finset.Icc 2 M ∪ Finset.Ioc M (N - 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 2 M) (Finset.Ioc M (N - 1)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk1 hk2
    omega
  rw [hpart, Finset.sum_union hdisj]
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := log_two_ge_half
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlow : ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / (Real.log (k : ℝ)) ^ 2 ≤
      64 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have h1 : ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / (Real.log (k : ℝ)) ^ 2 ≤ 4 * Real.sqrt (N : ℝ) := by
      calc
        ∑ k ∈ Finset.Icc 2 M, (1 : ℝ) / (Real.log (k : ℝ)) ^ 2
          ≤ ∑ _k ∈ Finset.Icc 2 M, (4 : ℝ) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
            have hlk : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) :=
              hlog2.trans (Real.log_le_log (by norm_num) hk2)
            rw [div_le_iff₀ (by positivity)]
            nlinarith
        _ = ((Finset.Icc 2 M).card : ℝ) * 4 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (M : ℝ) * 4 := by
            have hc : (Finset.Icc 2 M).card ≤ M := by rw [Nat.card_Icc]; omega
            gcongr
        _ ≤ Real.sqrt (N : ℝ) * 4 := by
            have hMle : (M : ℝ) ≤ Real.sqrt (N : ℝ) := by
              rw [Real.le_sqrt (by positivity) (by positivity)]
              have hsq : M * M ≤ N := Nat.sqrt_le N
              have hsqR : ((M * M : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsq
              push_cast at hsqR
              nlinarith
            linarith
        _ = 4 * Real.sqrt (N : ℝ) := by ring
    have h2 : 4 * Real.sqrt (N : ℝ) ≤ 64 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have hsq := log_sq_le_sixteen_sqrt hN1
      calc
        4 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2
          ≤ 4 * Real.sqrt (N : ℝ) * (16 * Real.sqrt (N : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = 64 * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) := by ring
        _ = 64 * (N : ℝ) := by rw [Real.mul_self_sqrt hN_pos.le]
    exact h1.trans h2
  have hhigh : ∑ k ∈ Finset.Ioc M (N - 1), (1 : ℝ) / (Real.log (k : ℝ)) ^ 2 ≤
      4 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    calc
      ∑ k ∈ Finset.Ioc M (N - 1), (1 : ℝ) / (Real.log (k : ℝ)) ^ 2
        ≤ ∑ _k ∈ Finset.Ioc M (N - 1), (4 : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkM : M < k := (Finset.mem_Ioc.mp hk).1
          have hN_lt : N < k * k := by
            have := Nat.lt_succ_sqrt N
            have hle : M + 1 ≤ k := hkM
            nlinarith
          have hsqrt_le : Real.sqrt (N : ℝ) ≤ (k : ℝ) := by
            rw [Real.sqrt_le_iff]
            refine ⟨by positivity, ?_⟩
            have hNR : (N : ℝ) ≤ ((k * k : ℕ) : ℝ) := by exact_mod_cast hN_lt.le
            push_cast at hNR
            nlinarith
          have hlk : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (k : ℝ) := by
            have h1 := Real.log_le_log (Real.sqrt_pos.mpr hN_pos) hsqrt_le
            rw [Real.log_sqrt hN_pos.le] at h1
            linarith
          have hlk_pos : 0 < Real.log (k : ℝ) := by linarith
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
      _ = ((Finset.Ioc M (N - 1)).card : ℝ) * (4 / (Real.log (N : ℝ)) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (4 / (Real.log (N : ℝ)) ^ 2) := by
          have hc : (Finset.Ioc M (N - 1)).card ≤ N := by rw [Nat.card_Ioc]; omega
          gcongr
      _ = 4 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
  have hsum_eq : 64 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 +
      4 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 =
      68 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
  linarith

/-! ### Part 4: Hyperbola decomposition of `∑_{p ≤ N} d(p - 1)` -/

private lemma piOne_mul_add_one_le {Q e : ℕ} (he : 1 ≤ e) :
    piOne (Q * e + 1) e ≤ (Q : ℝ) := by
  unfold piOne
  suffices h : ((Finset.Icc 2 (Q * e + 1)).filter (fun p : ℕ => p.Prime ∧ p % e = 1 % e)).card ≤
      (Finset.Icc 1 Q).card by
    have hR : (((Finset.Icc 2 (Q * e + 1)).filter
        (fun p : ℕ => p.Prime ∧ p % e = 1 % e)).card : ℝ) ≤ ((Finset.Icc 1 Q).card : ℝ) := by
      exact_mod_cast h
    rwa [Nat.card_Icc, Nat.add_sub_cancel] at hR
  refine Finset.card_le_card_of_injOn (fun p => (p - 1) / e) ?_ ?_
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
    obtain ⟨⟨hp2, hp_le⟩, _, hmod⟩ := hp
    have hdvd : e ∣ (p - 1) := (dvd_sub_one_iff_mod (by omega) he).mpr hmod
    have hq1 : 1 ≤ (p - 1) / e := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) he
    have hqQ : (p - 1) / e ≤ Q := by
      have : p - 1 ≤ Q * e := by omega
      calc
        (p - 1) / e ≤ (Q * e) / e := Nat.div_le_div_right this
        _ = Q := Nat.mul_div_cancel Q he
    exact ⟨hq1, hqQ⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    dsimp only at heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hp₁ hp₂
    have hd1 : e ∣ (p₁ - 1) := (dvd_sub_one_iff_mod (by omega) he).mpr hp₁.2.2
    have hd2 : e ∣ (p₂ - 1) := (dvd_sub_one_iff_mod (by omega) he).mpr hp₂.2.2
    have hsub : p₁ - 1 = p₂ - 1 := by
      calc
        p₁ - 1 = e * ((p₁ - 1) / e) := (Nat.mul_div_cancel' hd1).symm
        _ = e * ((p₂ - 1) / e) := by rw [heq]
        _ = p₂ - 1 := Nat.mul_div_cancel' hd2
    omega

private lemma shifted_prime_divisor_hyperbola {N Q : ℕ} (_hN : 4 ≤ N) (hQ1 : 1 ≤ Q)
    (hQN : Q * Q + 1 ≤ N) :
    |(∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (((p - 1).divisors.card : ℕ) : ℝ)) -
        2 * ∑ d ∈ Finset.Icc 1 Q, piOne N d| ≤
      (Q : ℝ) ^ 2 + ∑ d ∈ Finset.Ioc Q (N / Q), piOne N d := by
  let P : Finset ℕ := (Finset.Icc 2 N).filter Nat.Prime
  let A : ℕ → Finset ℕ := fun p => (p - 1).divisors.filter (fun d => d ≤ Q)
  let B : ℕ → Finset ℕ := fun p => (p - 1).divisors.filter (fun d => Q < d ∧ (p - 1) / d ≤ Q)
  let C : ℕ → Finset ℕ := fun p => (p - 1).divisors.filter (fun d => Q < d ∧ Q < (p - 1) / d)
  have hpart_card : ∀ p ∈ P,
      (((p - 1).divisors.card : ℕ) : ℝ) = (A p).card + (B p).card + (C p).card := by
    intro p _
    have hu : (p - 1).divisors = (A p ∪ B p) ∪ C p := by
      ext d
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter]
      by_cases h1 : d ≤ Q
      · simp [h1, show ¬ Q < d by omega]
      · by_cases h2 : (p - 1) / d ≤ Q
        · simp [h1, h2, show Q < d by omega, show ¬ Q < (p - 1) / d by omega]
        · simp [h1, h2, show Q < d by omega, show Q < (p - 1) / d by omega]
    have hd1 : Disjoint (A p) (B p) := by
      rw [Finset.disjoint_left]
      intro d h1 h2
      simp only [A, B, Finset.mem_filter] at h1 h2
      omega
    have hd2 : Disjoint (A p ∪ B p) (C p) := by
      rw [Finset.disjoint_left]
      intro d h1 h2
      simp only [A, B, C, Finset.mem_union, Finset.mem_filter] at h1 h2
      omega
    have hc : (p - 1).divisors.card = (A p).card + (B p).card + (C p).card := by
      rw [hu, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    exact_mod_cast hc
  have hsumA : ∑ p ∈ P, ((A p).card : ℝ) = ∑ d ∈ Finset.Icc 1 Q, piOne N d := by
    have h1 : ∀ p ∈ P, ((A p).card : ℝ) =
        ∑ d ∈ Finset.Icc 1 Q, if p % d = 1 % d then (1 : ℝ) else 0 := by
      intro p hp
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => by simp)
      ext d
      simp only [A, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hdQ⟩
        have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
        exact ⟨⟨hd1, hdQ⟩, (dvd_sub_one_iff_mod (by omega) hd1).mp hdvd⟩
      · rintro ⟨⟨hd1, hdQ⟩, hmod⟩
        exact ⟨⟨(dvd_sub_one_iff_mod (by omega) hd1).mpr hmod, by omega⟩, hdQ⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold piOne
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => by simp)
    ext p
    simp only [P, Finset.mem_filter]
    tauto
  have hB_card : ∀ p ∈ P, (B p).card =
      ((p - 1).divisors.filter (fun e => e ≤ Q ∧ Q * e + 1 < p)).card := by
    intro p hp
    have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hp_eq : p = (p - 1) + 1 := by omega
    refine Finset.card_bij (fun d _ => (p - 1) / d) ?_ ?_ ?_
    · intro d hd
      simp only [B, Finset.mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨hdvd, hne⟩, hQd, heQ⟩ := hd
      have he_dvd : (p - 1) / d ∣ (p - 1) := Nat.div_dvd_of_dvd hdvd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have he_pos : 0 < (p - 1) / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
      have hmul : d * ((p - 1) / d) = p - 1 := Nat.mul_div_cancel' hdvd
      have hlt_sub : Q * ((p - 1) / d) < p - 1 :=
        (Nat.mul_lt_mul_of_pos_right hQd he_pos).trans_eq hmul
      have hlt : Q * ((p - 1) / d) + 1 < p := by omega
      exact ⟨⟨he_dvd, hne⟩, heQ, hlt⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      simp only [B, Finset.mem_filter, Nat.mem_divisors] at hd₁ hd₂
      have hm1 : d₁ * ((p - 1) / d₁) = p - 1 := Nat.mul_div_cancel' hd₁.1.1
      have hm2 : d₂ * ((p - 1) / d₂) = p - 1 := Nat.mul_div_cancel' hd₂.1.1
      have hq_pos : 0 < (p - 1) / d₁ :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hd₁.1.1) (Nat.pos_of_dvd_of_pos hd₁.1.1 (by omega))
      rw [heq] at hm1
      exact Nat.eq_of_mul_eq_mul_right (by rwa [← heq]) (hm1.trans hm2.symm)
    · intro e he
      simp only [Finset.mem_filter, Nat.mem_divisors] at he
      obtain ⟨⟨he_dvd, hne⟩, heQ, hlt⟩ := he
      have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd (by omega)
      refine ⟨(p - 1) / e, ?_, Nat.div_div_self he_dvd hne⟩
      simp only [B, Finset.mem_filter, Nat.mem_divisors]
      have hd_dvd : (p - 1) / e ∣ (p - 1) := Nat.div_dvd_of_dvd he_dvd
      have hmul : e * ((p - 1) / e) = p - 1 := Nat.mul_div_cancel' he_dvd
      have hlt_sub : Q * e < e * ((p - 1) / e) := by omega
      have hQd : Q < (p - 1) / e := by
        rw [mul_comm Q e] at hlt_sub
        exact (Nat.mul_lt_mul_left he_pos).mp hlt_sub
      rw [Nat.div_div_self he_dvd hne]
      exact ⟨⟨hd_dvd, hne⟩, hQd, heQ⟩
  have hsumB_eq : ∑ p ∈ P, ((B p).card : ℝ) =
      ∑ e ∈ Finset.Icc 1 Q, (piOne N e - piOne (Q * e + 1) e) := by
    have h1 : ∀ p ∈ P, ((B p).card : ℝ) =
        ∑ e ∈ Finset.Icc 1 Q, if p % e = 1 % e ∧ Q * e + 1 < p then (1 : ℝ) else 0 := by
      intro p hp
      have hp2 : 2 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
      rw [hB_card p hp, Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => by simp)
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨he_dvd, _⟩, heQ, hlt⟩
        have he1 : 1 ≤ e := Nat.pos_of_dvd_of_pos he_dvd (by omega)
        exact ⟨⟨he1, heQ⟩, (dvd_sub_one_iff_mod (by omega) he1).mp he_dvd, hlt⟩
      · rintro ⟨⟨he1, heQ⟩, hmod, hlt⟩
        exact ⟨⟨(dvd_sub_one_iff_mod (by omega) he1).mpr hmod, by omega⟩, heQ, hlt⟩
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    obtain ⟨he1, heQ⟩ := Finset.mem_Icc.mp he
    have hQeN : Q * e + 1 ≤ N := by nlinarith
    unfold piOne
    let Sfull := (Finset.Icc 2 N).filter (fun p : ℕ => p.Prime ∧ p % e = 1 % e)
    let Ssmall := (Finset.Icc 2 (Q * e + 1)).filter (fun p : ℕ => p.Prime ∧ p % e = 1 % e)
    let Sbig := P.filter (fun p : ℕ => p % e = 1 % e ∧ Q * e + 1 < p)
    have hdisj : Disjoint Ssmall Sbig := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [Ssmall, Sbig, P, Finset.mem_filter, Finset.mem_Icc] at h1 h2
      omega
    have hunion : Sfull = Ssmall ∪ Sbig := by
      ext p
      simp only [Sfull, Ssmall, Sbig, P, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hp2, hpN⟩, hpr, hmod⟩
        by_cases hle : p ≤ Q * e + 1
        · exact Or.inl ⟨⟨hp2, hle⟩, hpr, hmod⟩
        · exact Or.inr ⟨⟨⟨hp2, hpN⟩, hpr⟩, hmod, by omega⟩
      · rintro (⟨⟨hp2, hle⟩, hpr, hmod⟩ | ⟨⟨⟨hp2, hpN⟩, hpr⟩, hmod, _⟩)
        · exact ⟨⟨hp2, le_trans hle hQeN⟩, hpr, hmod⟩
        · exact ⟨⟨hp2, hpN⟩, hpr, hmod⟩
    have hcard : Sfull.card = Ssmall.card + Sbig.card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hcardR : (Sbig.card : ℝ) = (Sfull.card : ℝ) - (Ssmall.card : ℝ) := by
      have : (Sfull.card : ℝ) = (Ssmall.card : ℝ) + (Sbig.card : ℝ) := by exact_mod_cast hcard
      linarith
    rw [← hcardR, Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Sbig, Finset.sum_filter, Nat.cast_one]
  have hsumB_lo : (∑ d ∈ Finset.Icc 1 Q, piOne N d) - (Q : ℝ) ^ 2 ≤
      ∑ p ∈ P, ((B p).card : ℝ) := by
    rw [hsumB_eq, Finset.sum_sub_distrib]
    have htail : ∑ e ∈ Finset.Icc 1 Q, piOne (Q * e + 1) e ≤ (Q : ℝ) ^ 2 := by
      calc
        ∑ e ∈ Finset.Icc 1 Q, piOne (Q * e + 1) e
          ≤ ∑ _e ∈ Finset.Icc 1 Q, (Q : ℝ) :=
            Finset.sum_le_sum fun e he => piOne_mul_add_one_le (Finset.mem_Icc.mp he).1
        _ = ((Finset.Icc 1 Q).card : ℝ) * (Q : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (Q : ℝ) ^ 2 := by rw [Nat.card_Icc, Nat.add_sub_cancel]; ring
    linarith
  have hsumB_hi : ∑ p ∈ P, ((B p).card : ℝ) ≤ ∑ d ∈ Finset.Icc 1 Q, piOne N d := by
    rw [hsumB_eq]
    refine Finset.sum_le_sum fun e _ => ?_
    have : 0 ≤ piOne (Q * e + 1) e := by unfold piOne; positivity
    linarith
  have hsumC_nn : 0 ≤ ∑ p ∈ P, ((C p).card : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hsumC_hi : ∑ p ∈ P, ((C p).card : ℝ) ≤ ∑ d ∈ Finset.Ioc Q (N / Q), piOne N d := by
    have h1 : ∀ p ∈ P, ((C p).card : ℝ) ≤
        ∑ d ∈ Finset.Ioc Q (N / Q), if p % d = 1 % d then (1 : ℝ) else 0 := by
      intro p hp
      obtain ⟨⟨hp2, hpN⟩, _⟩ := by
        simpa only [P, Finset.mem_filter, Finset.mem_Icc] using hp
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
      have hsub : C p ⊆ (Finset.Ioc Q (N / Q)).filter (fun d => p % d = 1 % d) := by
        intro d hd
        simp only [C, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ioc] at hd ⊢
        obtain ⟨⟨hdvd, _⟩, hQd, hqQ⟩ := hd
        have hd1 : 1 ≤ d := by omega
        have hmul : d * ((p - 1) / d) = p - 1 := Nat.mul_div_cancel' hdvd
        have hdQ_le : d * Q ≤ N := by
          have h1 : d * Q ≤ d * ((p - 1) / d) := Nat.mul_le_mul_left d hqQ.le
          omega
        have hd_le : d ≤ N / Q := (Nat.le_div_iff_mul_le (by omega)).mpr hdQ_le
        exact ⟨⟨hQd, hd_le⟩, (dvd_sub_one_iff_mod (by omega) hd1).mp hdvd⟩
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by norm_num)
    calc
      ∑ p ∈ P, ((C p).card : ℝ)
        ≤ ∑ p ∈ P, ∑ d ∈ Finset.Ioc Q (N / Q), if p % d = 1 % d then (1 : ℝ) else 0 :=
          Finset.sum_le_sum h1
      _ = ∑ d ∈ Finset.Ioc Q (N / Q), ∑ p ∈ P, if p % d = 1 % d then (1 : ℝ) else 0 :=
          Finset.sum_comm
      _ = ∑ d ∈ Finset.Ioc Q (N / Q), piOne N d := by
          refine Finset.sum_congr rfl fun d _ => ?_
          unfold piOne
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => by simp)
          ext p
          simp only [P, Finset.mem_filter]
          tauto
  have htotal : ∑ p ∈ P, (((p - 1).divisors.card : ℕ) : ℝ) =
      (∑ p ∈ P, ((A p).card : ℝ)) + (∑ p ∈ P, ((B p).card : ℝ)) + (∑ p ∈ P, ((C p).card : ℝ)) := by
    rw [Finset.sum_congr rfl hpart_card, Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [htotal, hsumA]
  rw [abs_le]
  have hQ2_nn : (0 : ℝ) ≤ (Q : ℝ) ^ 2 := by positivity
  have hmid_nn : 0 ≤ ∑ d ∈ Finset.Ioc Q (N / Q), piOne N d :=
    Finset.sum_nonneg fun _ _ => by unfold piOne; positivity
  constructor <;> linarith

/-! ### Part 5: Modular unconditional asymptotic assembly -/

private lemma eventually_cutoff_good (B x₀ : ℝ) (hB : 4 ≤ B) :
    ∃ N₀ : ℕ, 256 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      1 ≤ Real.log (Real.log (N : ℝ)) ∧
      2 * (Real.log (N : ℝ)) ^ B ≤ (N : ℝ) ^ (1 / 4 : ℝ) ∧
      x₀ ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  have hev1 := OAI.LargePrimeGaps.eventually_log_rpow_le_rpow B (show (0 : ℝ) < 1 / 8 by norm_num)
  let R0 : ℝ := max (max 256 (Real.exp (Real.exp 1))) ((max 0 x₀) ^ 2)
  have hev2 : ∀ᶠ x : ℝ in Filter.atTop, R0 ≤ x := Filter.eventually_ge_atTop R0
  obtain ⟨R, hR⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  refine ⟨max 256 ⌈R⌉₊, le_max_left _ _, fun N hN => ?_⟩
  have hNR : R ≤ (N : ℝ) := (Nat.le_ceil R).trans (by exact_mod_cast (le_max_right 256 ⌈R⌉₊).trans hN)
  obtain ⟨hb, hge⟩ := hR (N : ℝ) hNR
  have hN256 : (256 : ℝ) ≤ (N : ℝ) :=
    (le_trans (le_max_left _ _) (le_max_left _ _)).trans hge
  have hNee : Real.exp (Real.exp 1) ≤ (N : ℝ) :=
    (le_trans (le_max_right _ _) (le_max_left _ _)).trans hge
  have hNx0 : (max 0 x₀) ^ 2 ≤ (N : ℝ) := (le_max_right _ _).trans hge
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hll : 1 ≤ Real.log (Real.log (N : ℝ)) := by
    have h1 : Real.exp 1 ≤ Real.log (N : ℝ) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hNee
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) h1
  have hlogN_ge1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have h1 : Real.exp 1 ≤ Real.log (N : ℝ) := by
      simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hNee
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have h2_le_eighth : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
    have h256 : (256 : ℝ) ^ (1 / 8 : ℝ) = 2 := by
      rw [show (256 : ℝ) = (2 : ℝ) ^ (8 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [← h256]
    exact Real.rpow_le_rpow (by norm_num) hN256 (by norm_num)
  have hcut : 2 * (Real.log (N : ℝ)) ^ B ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    calc
      2 * (Real.log (N : ℝ)) ^ B
        ≤ (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) :=
          mul_le_mul h2_le_eighth hb (by positivity) (by positivity)
      _ = (N : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← Real.rpow_add hNpos]
          norm_num
  have hx0_le : x₀ ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have hlog2_le_B : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ B := by
      rw [← Real.rpow_natCast (Real.log (N : ℝ)) 2]
      exact Real.rpow_le_rpow_of_exponent_le hlogN_ge1 (by norm_num; linarith)
    have hqtr_le_sqrt : (N : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hlog2_le_sqrt : (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt (N : ℝ) := by
      have : (Real.log (N : ℝ)) ^ B ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        have : (0 : ℝ) ≤ (Real.log (N : ℝ)) ^ B := by positivity
        linarith
      exact hlog2_le_B.trans (this.trans hqtr_le_sqrt)
    have hsqrt_le_div : Real.sqrt (N : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      calc
        Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2
          ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
            mul_le_mul_of_nonneg_left hlog2_le_sqrt (by positivity)
        _ = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    have hx0_le_sqrt : x₀ ≤ Real.sqrt (N : ℝ) := by
      have h1 : max 0 x₀ ≤ Real.sqrt (N : ℝ) := by
        rw [Real.le_sqrt (le_max_left _ _) hNpos.le]
        simpa [pow_two] using hNx0
      exact (le_max_right 0 x₀).trans h1
    exact hx0_le_sqrt.trans hsqrt_le_div
  exact ⟨hll, hcut, hx0_le⟩

private lemma middle_range_bound {N Q : ℕ} {B Cφ : ℝ}
    (hN : 256 ≤ N) (hB : 4 ≤ B) (hCφ : 0 < Cφ) (hll : 1 ≤ Real.log (Real.log (N : ℝ)))
    (hlogN_ge2 : 2 ≤ Real.log (N : ℝ))
    (hQ2 : 2 ≤ Q) (hQ_le_N : Q ≤ N)
    (hQ_ge_qtr : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (Q : ℝ))
    (hQ_ge_half_y : (Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ B) / 2 ≤ (Q : ℝ))
    (hphi : ∀ X : ℕ, 1 ≤ X →
      |(∑ d ∈ Finset.Icc 1 X, (1 : ℝ) / (d.totient : ℝ)) - cTitchmarsh * Real.log (X : ℝ)| ≤ Cφ) :
    ∑ d ∈ Finset.Ioc Q (N / Q), piOne N d ≤
      8 * (cTitchmarsh * (2 * B + 2) + 2 * Cφ) *
        (N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) := by
  have hc_pos : 0 < cTitchmarsh := lt_of_lt_of_le zero_lt_one one_le_cTitchmarsh
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hQ1 : 1 ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  let R : ℕ := N / Q
  have hR1 : 1 ≤ R := Nat.div_pos hQ_le_N hQ1
  have hpt : ∀ d ∈ Finset.Ioc Q R,
      piOne N d ≤ (8 * (N : ℝ) / Real.log (N : ℝ)) * ((1 : ℝ) / (d.totient : ℝ)) := by
    intro d hd
    obtain ⟨hQd, hdR⟩ := Finset.mem_Ioc.mp hd
    have hd1 : 1 ≤ d := by omega
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    have hd_le_div : (d : ℝ) ≤ (N : ℝ) / (Q : ℝ) := by
      rw [le_div_iff₀ hQ_pos]
      have : d * Q ≤ N := (Nat.le_div_iff_mul_le hQ1).mp hdR
      exact_mod_cast this
    have hd_lt_N : (d : ℝ) < (N : ℝ) := by
      have hQ2R : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
      have : (N : ℝ) / (Q : ℝ) ≤ (N : ℝ) / 2 :=
        div_le_div_of_nonneg_left hNpos.le (by norm_num) hQ2R
      linarith
    have hMV := Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh
      (N : ℝ) d 1 hd1 hd_lt_N (Nat.coprime_one_left d)
    rw [Nat.floor_natCast] at hMV
    have hNd_ge : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      calc
        (N : ℝ) ^ (1 / 4 : ℝ) ≤ (Q : ℝ) := hQ_ge_qtr
        _ = (N : ℝ) / ((N : ℝ) / (Q : ℝ)) := by field_simp [hNpos.ne', hQ_pos.ne']
        _ ≤ (N : ℝ) / (d : ℝ) := div_le_div_of_nonneg_left hNpos.le hd_pos hd_le_div
    have hlog_ge : (1 / 4 : ℝ) * Real.log (N : ℝ) ≤ Real.log ((N : ℝ) / (d : ℝ)) := by
      have h1 := Real.log_le_log (by positivity) hNd_ge
      rw [Real.log_rpow hNpos] at h1
      exact h1
    have htot_pos : (0 : ℝ) < (d.totient : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    calc
      piOne N d ≤ 2 * (N : ℝ) / ((d.totient : ℝ) * Real.log ((N : ℝ) / (d : ℝ))) := by
        refine (le_of_eq ?_).trans hMV
        unfold piOne
        congr 2
        ext p
        simp only [Finset.mem_filter]
      _ ≤ 2 * (N : ℝ) / ((d.totient : ℝ) * ((1 / 4 : ℝ) * Real.log (N : ℝ))) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_left hlog_ge htot_pos.le
      _ = (8 * (N : ℝ) / Real.log (N : ℝ)) * ((1 : ℝ) / (d.totient : ℝ)) := by ring
  have hsum_inv_diff :
      ∑ d ∈ Finset.Ioc Q R, (1 : ℝ) / (d.totient : ℝ) ≤
        (cTitchmarsh * (2 * B + 2) + 2 * Cφ) * Real.log (Real.log (N : ℝ)) := by
    by_cases hQR : R ≤ Q
    · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
      positivity
    · push Not at hQR
      have hpart : Finset.Icc 1 R = Finset.Icc 1 Q ∪ Finset.Ioc Q R := by
        ext d
        simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        omega
      have hdisj : Disjoint (Finset.Icc 1 Q) (Finset.Ioc Q R) := by
        rw [Finset.disjoint_left]
        intro d h1 h2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
        omega
      have hsplit : ∑ d ∈ Finset.Ioc Q R, (1 : ℝ) / (d.totient : ℝ) =
          (∑ d ∈ Finset.Icc 1 R, (1 : ℝ) / (d.totient : ℝ)) -
          (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d.totient : ℝ)) := by
        have := Finset.sum_union hdisj (f := fun d : ℕ => (1 : ℝ) / (d.totient : ℝ))
        rw [← hpart] at this
        linarith
      rw [hsplit]
      have hR_phi := (abs_le.mp (hphi R hR1)).2
      have hQ_phi := (abs_le.mp (hphi Q hQ1)).1
      have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
      have hRQ_le : (R : ℝ) / (Q : ℝ) ≤ 4 * (Real.log (N : ℝ)) ^ (2 * B) := by
        have hR_le : (R : ℝ) ≤ (N : ℝ) / (Q : ℝ) := by
          rw [le_div_iff₀ hQ_pos]
          exact_mod_cast Nat.div_mul_le_self N Q
        have hQ2_ge : (N : ℝ) / (4 * (Real.log (N : ℝ)) ^ (2 * B)) ≤ (Q : ℝ) ^ 2 := by
          have hy_nn : 0 ≤ (Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ B) / 2 := by positivity
          have h1 : ((Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ B) / 2) ^ 2 ≤ (Q : ℝ) ^ 2 := by
            nlinarith
          have hpow2B : ((Real.log (N : ℝ)) ^ B) ^ 2 = (Real.log (N : ℝ)) ^ (2 * B) := by
            rw [← Real.rpow_natCast ((Real.log (N : ℝ)) ^ B) 2,
              ← Real.rpow_mul hlogN_pos.le]
            congr 1; push_cast; ring
          have h2 : ((Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ B) / 2) ^ 2 =
              (N : ℝ) / (4 * (Real.log (N : ℝ)) ^ (2 * B)) := by
            rw [div_pow, div_pow, Real.sq_sqrt hNpos.le, hpow2B]
            ring
          linarith
        calc
          (R : ℝ) / (Q : ℝ) ≤ ((N : ℝ) / (Q : ℝ)) / (Q : ℝ) :=
            div_le_div_of_nonneg_right hR_le hQ_pos.le
          _ = (N : ℝ) / (Q : ℝ) ^ 2 := by rw [div_div, pow_two]
          _ ≤ (N : ℝ) / ((N : ℝ) / (4 * (Real.log (N : ℝ)) ^ (2 * B))) :=
            div_le_div_of_nonneg_left hNpos.le (by positivity) hQ2_ge
          _ = 4 * (Real.log (N : ℝ)) ^ (2 * B) := by field_simp [hNpos.ne']
      have hlogRQ : Real.log (R : ℝ) - Real.log (Q : ℝ) ≤
          (2 * B + 2) * Real.log (Real.log (N : ℝ)) := by
        rw [← Real.log_div hR_pos.ne' hQ_pos.ne']
        have h1 := Real.log_le_log (div_pos hR_pos hQ_pos) hRQ_le
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hlogN_pos] at h1
        have hlog4_le : Real.log 4 ≤ 2 := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          linarith
        linarith
      calc
        (∑ d ∈ Finset.Icc 1 R, (1 : ℝ) / (d.totient : ℝ)) -
            (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d.totient : ℝ))
          ≤ cTitchmarsh * (Real.log (R : ℝ) - Real.log (Q : ℝ)) + 2 * Cφ := by linarith
        _ ≤ cTitchmarsh * ((2 * B + 2) * Real.log (Real.log (N : ℝ))) + 2 * Cφ := by gcongr
        _ ≤ (cTitchmarsh * (2 * B + 2) + 2 * Cφ) * Real.log (Real.log (N : ℝ)) := by nlinarith
  calc
    ∑ d ∈ Finset.Ioc Q R, piOne N d
      ≤ ∑ d ∈ Finset.Ioc Q R, (8 * (N : ℝ) / Real.log (N : ℝ)) * ((1 : ℝ) / (d.totient : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = (8 * (N : ℝ) / Real.log (N : ℝ)) * ∑ d ∈ Finset.Ioc Q R, (1 : ℝ) / (d.totient : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (8 * (N : ℝ) / Real.log (N : ℝ)) *
          ((cTitchmarsh * (2 * B + 2) + 2 * Cφ) * Real.log (Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hsum_inv_diff (by positivity)
    _ = 8 * (cTitchmarsh * (2 * B + 2) + 2 * Cφ) * (N : ℝ) * Real.log (Real.log (N : ℝ)) /
          Real.log (N : ℝ) := by ring

private lemma bv_theta_range_bound {N Q K : ℕ} {b B M x₀ : ℝ}
    (hN : 256 ≤ N) (hb : 0 < b) (_hB4 : 4 ≤ B) (hBb : b + 1 ≤ B) (hM : 0 < M)
    (hlogN_ge2 : 2 ≤ Real.log (N : ℝ))
    (hx0_le : x₀ ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2)
    (hsqrt_le_div2 : Real.sqrt (N : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2)
    (hK_def : K = ⌊(N : ℝ) / (Real.log (N : ℝ)) ^ 2⌋₊)
    (hK_ge2 : 2 ≤ K)
    (hQ_le_y : (Q : ℝ) ≤ Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ B)
    (hQ_le_div4 : (Q : ℝ) ≤ Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ 4)
    (hBV : ∀ x : ℝ, x₀ ≤ x →
      (∑ q ∈ Finset.Icc 1 ⌊x ^ (1 / 2 : ℝ) * (Real.log x) ^ (-b)⌋₊,
        (OAI.LargePrimeGaps.endpointError x q : ℝ)) ≤ M * x * (Real.log x) ^ (-(2 : ℝ))) :
    ∀ k : ℕ, K < k → k ≤ N →
      ∑ d ∈ Finset.Icc 1 Q, |thetaOne k d - (k : ℝ) / (d.totient : ℝ)| ≤
        (4 * M + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
  intro k hkK hkN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hk_gt : (N : ℝ) / (Real.log (N : ℝ)) ^ 2 < (k : ℝ) := by
    have h1 : (N : ℝ) / (Real.log (N : ℝ)) ^ 2 < (K : ℝ) + 1 := by
      rw [hK_def]; exact Nat.lt_floor_add_one _
    have h2 : (K : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hkK
    linarith
  have hk_ge_x0 : x₀ ≤ (k : ℝ) := le_trans hx0_le hk_gt.le
  have hk_ge_sqrt : Real.sqrt (N : ℝ) ≤ (k : ℝ) := le_trans hsqrt_le_div2 hk_gt.le
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hlogk_ge : (1 / 2 : ℝ) * Real.log (N : ℝ) ≤ Real.log (k : ℝ) := by
    have h1 := Real.log_le_log (Real.sqrt_pos.mpr hNpos) hk_ge_sqrt
    rw [Real.log_sqrt hNpos.le] at h1
    linarith
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hk_pos (by exact_mod_cast hkN)
  have hQ_le_cut : Q ≤ ⌊(k : ℝ) ^ (1 / 2 : ℝ) * (Real.log (k : ℝ)) ^ (-b)⌋₊ := by
    refine Nat.le_floor ?_
    have hsqrt_k : Real.sqrt (N : ℝ) / Real.log (N : ℝ) ≤ (k : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have h1 : Real.sqrt ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) ≤ Real.sqrt (k : ℝ) :=
        Real.sqrt_le_sqrt hk_gt.le
      rw [Real.sqrt_div hNpos.le, Real.sqrt_sq hlogN_pos.le] at h1
      exact h1
    have hlog_neg : (Real.log (N : ℝ)) ^ (-b) ≤ (Real.log (k : ℝ)) ^ (-b) :=
      Real.rpow_le_rpow_of_nonpos hlogk_pos hlogk_le (by linarith)
    have hpow_B : (Real.log (N : ℝ)) ^ (-B) ≤ (Real.log (N : ℝ)) ^ (-(b + 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hpow_split : (Real.log (N : ℝ)) ^ (-(b + 1)) =
        (Real.log (N : ℝ))⁻¹ * (Real.log (N : ℝ)) ^ (-b) := by
      rw [show -(b + 1) = (-1 : ℝ) + (-b) by ring, Real.rpow_add hlogN_pos,
        Real.rpow_neg_one]
    calc
      (Q : ℝ) ≤ Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ B := hQ_le_y
      _ = Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (-B) := by
          rw [Real.rpow_neg hlogN_pos.le, div_eq_mul_inv]
      _ ≤ Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ (-(b + 1)) :=
          mul_le_mul_of_nonneg_left hpow_B (by positivity)
      _ = (Real.sqrt (N : ℝ) / Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ (-b) := by
          rw [hpow_split, div_eq_mul_inv]; ring
      _ ≤ (k : ℝ) ^ (1 / 2 : ℝ) * (Real.log (k : ℝ)) ^ (-b) :=
          mul_le_mul hsqrt_k hlog_neg (by positivity) (by positivity)
  have hpsi_sum :
      ∑ d ∈ Finset.Icc 1 Q, |psiOne k d - (k : ℝ) / (d.totient : ℝ)| ≤
        4 * M * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    have h1 := hBV (k : ℝ) hk_ge_x0
    have hsub : Finset.Icc 1 Q ⊆
        Finset.Icc 1 ⌊(k : ℝ) ^ (1 / 2 : ℝ) * (Real.log (k : ℝ)) ^ (-b)⌋₊ :=
      Finset.Icc_subset_Icc_right hQ_le_cut
    have h2 : ∑ d ∈ Finset.Icc 1 Q, |psiOne k d - (k : ℝ) / (d.totient : ℝ)| ≤
        M * (k : ℝ) * (Real.log (k : ℝ)) ^ (-(2 : ℝ)) := by
      calc
        ∑ d ∈ Finset.Icc 1 Q, |psiOne k d - (k : ℝ) / (d.totient : ℝ)|
          ≤ ∑ d ∈ Finset.Icc 1 Q, (OAI.LargePrimeGaps.endpointError (k : ℝ) d : ℝ) :=
            Finset.sum_le_sum fun d hd => psiOne_err_le_endpointError (Finset.mem_Icc.mp hd).1
        _ ≤ ∑ d ∈ Finset.Icc 1 ⌊(k : ℝ) ^ (1 / 2 : ℝ) * (Real.log (k : ℝ)) ^ (-b)⌋₊,
              (OAI.LargePrimeGaps.endpointError (k : ℝ) d : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ =>
              (OAI.LargePrimeGaps.endpointError (k : ℝ) d).coe_nonneg
        _ ≤ M * (k : ℝ) * (Real.log (k : ℝ)) ^ (-(2 : ℝ)) := h1
    have h3 : M * (k : ℝ) * (Real.log (k : ℝ)) ^ (-(2 : ℝ)) ≤
        4 * M * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      rw [Real.rpow_neg hlogk_pos.le, Real.rpow_two, ← div_eq_mul_inv]
      have hkN_R : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
      have hden : ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 2 ≤ (Real.log (k : ℝ)) ^ 2 := by nlinarith
      calc
        M * (k : ℝ) / (Real.log (k : ℝ)) ^ 2
          ≤ M * (N : ℝ) / ((1 / 2 : ℝ) * Real.log (N : ℝ)) ^ 2 :=
            div_le_div₀ (by positivity) (by gcongr) (by positivity) hden
        _ = 4 * M * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring
    exact h2.trans h3
  have hgap_sum :
      ∑ d ∈ Finset.Icc 1 Q, |psiOne k d - thetaOne k d| ≤
        2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    calc
      ∑ d ∈ Finset.Icc 1 Q, |psiOne k d - thetaOne k d|
        ≤ ∑ _d ∈ Finset.Icc 1 Q, (2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
          refine Finset.sum_le_sum fun d _ => ?_
          obtain ⟨hnn, hle⟩ := psiOne_sub_thetaOne_bounds (d := d) hk2
          rw [abs_of_nonneg hnn]
          have hsqk : Real.sqrt (k : ℝ) ≤ Real.sqrt (N : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast hkN)
          have hlgk : (Real.log (k : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
          exact hle.trans (by gcongr)
      _ = (Q : ℝ) * (2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
      _ ≤ (Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ 4) *
            (2 * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hQ_le_div4 (by positivity)
      _ = 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
          have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) :=
            Real.mul_self_sqrt hNpos.le
          field_simp [hlogN_pos.ne']
          nlinarith
  calc
    ∑ d ∈ Finset.Icc 1 Q, |thetaOne k d - (k : ℝ) / (d.totient : ℝ)|
      ≤ ∑ d ∈ Finset.Icc 1 Q,
          (|psiOne k d - (k : ℝ) / (d.totient : ℝ)| + |psiOne k d - thetaOne k d|) := by
        refine Finset.sum_le_sum fun d _ => ?_
        have heq : thetaOne k d - (k : ℝ) / (d.totient : ℝ) =
            (psiOne k d - (k : ℝ) / (d.totient : ℝ)) - (psiOne k d - thetaOne k d) := by ring
        rw [heq]
        exact abs_sub _ _
    _ = (∑ d ∈ Finset.Icc 1 Q, |psiOne k d - (k : ℝ) / (d.totient : ℝ)|) +
        (∑ d ∈ Finset.Icc 1 Q, |psiOne k d - thetaOne k d|) := Finset.sum_add_distrib
    _ ≤ 4 * M * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 + 2 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
        exact add_le_add hpsi_sum hgap_sum
    _ = (4 * M + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by ring

private lemma bv_abel_sum_bound {N Q K : ℕ} {M Cφ : ℝ}
    (hN : 256 ≤ N) (hM : 0 < M) (hCφ : 0 < Cφ)
    (hll : 1 ≤ Real.log (Real.log (N : ℝ))) (hlogN_ge2 : 2 ≤ Real.log (N : ℝ))
    (hQ1 : 1 ≤ Q) (hQ_le_N : Q ≤ N)
    (hK_ge2 : 2 ≤ K) (hK_le_N1 : K ≤ N - 1)
    (hK_le_div2 : (K : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2)
    (hsum_inv_Q_le : ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d.totient : ℝ) ≤
      (cTitchmarsh + Cφ) * Real.log (N : ℝ))
    (hBV_theta : ∀ k : ℕ, K < k → k ≤ N →
      ∑ d ∈ Finset.Icc 1 Q, |thetaOne k d - (k : ℝ) / (d.totient : ℝ)| ≤
        (4 * M + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) :
    |(∑ d ∈ Finset.Icc 1 Q, piOne N d) -
        ((N : ℝ) / Real.log (N : ℝ)) * ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d.totient : ℝ)| ≤
      (12 * M + 10 + 68 * (cTitchmarsh + Cφ)) *
        (N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) := by
  have hc_pos : 0 < cTitchmarsh := lt_of_lt_of_le zero_lt_one one_le_cTitchmarsh
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  let M_Q : ℝ := ((N : ℝ) / Real.log (N : ℝ)) * ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d.totient : ℝ)
  let g : ℕ → ℝ := fun k => (Real.log (k : ℝ))⁻¹
  have hsum_pi_abel :
      ∑ d ∈ Finset.Icc 1 Q, piOne N d =
        (∑ d ∈ Finset.Icc 1 Q, thetaOne N d) * g N +
        ∑ k ∈ Finset.Icc 2 (N - 1), (∑ d ∈ Finset.Icc 1 Q, thetaOne k d) * (g k - g (k + 1)) := by
    have h1 : ∀ d ∈ Finset.Icc 1 Q,
        piOne N d = thetaOne N d * g N +
          ∑ k ∈ Finset.Icc 2 (N - 1), thetaOne k d * (g k - g (k + 1)) := fun d _ =>
      piOne_eq_abel N d (by omega)
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => by rw [← Finset.sum_mul]
  have hpartK : Finset.Icc 2 (N - 1) = Finset.Icc 2 K ∪ Finset.Ioc K (N - 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisjK : Disjoint (Finset.Icc 2 K) (Finset.Ioc K (N - 1)) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hpiece1 : |(∑ d ∈ Finset.Icc 1 Q, thetaOne N d) * g N - M_Q| ≤
      (4 * M + 2) * (N : ℝ) / Real.log (N : ℝ) := by
    have hrew : (∑ d ∈ Finset.Icc 1 Q, thetaOne N d) * g N - M_Q =
        (∑ d ∈ Finset.Icc 1 Q, (thetaOne N d - (N : ℝ) / (d.totient : ℝ))) * g N := by
      dsimp only [M_Q, g]
      rw [Finset.sum_sub_distrib, sub_mul, Finset.mul_sum]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [hrew, abs_mul, abs_of_pos (inv_pos.mpr hlogN_pos)]
    have h1 : |∑ d ∈ Finset.Icc 1 Q, (thetaOne N d - (N : ℝ) / (d.totient : ℝ))| ≤
        (4 * M + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
      (Finset.abs_sum_le_sum_abs _ _).trans (hBV_theta N (by omega) le_rfl)
    have hinv_le : (Real.log (N : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    calc
      |∑ d ∈ Finset.Icc 1 Q, (thetaOne N d - (N : ℝ) / (d.totient : ℝ))| * (Real.log (N : ℝ))⁻¹
        ≤ ((4 * M + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * 1 :=
          mul_le_mul h1 hinv_le (by positivity) (by positivity)
      _ = (4 * M + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := mul_one _
      _ ≤ (4 * M + 2) * (N : ℝ) / Real.log (N : ℝ) := by
          apply div_le_div_of_nonneg_left (by positivity) hlogN_pos
          nlinarith
  have hpiece2_nn : 0 ≤ ∑ k ∈ Finset.Icc 2 K,
      (∑ d ∈ Finset.Icc 1 Q, thetaOne k d) * (g k - g (k + 1)) := by
    refine Finset.sum_nonneg fun k hk => mul_nonneg
      (Finset.sum_nonneg fun d _ => thetaOne_nonneg k d)
      (inv_log_diff_bounds (Finset.mem_Icc.mp hk).1).1
  have hpiece2 : ∑ k ∈ Finset.Icc 2 K,
      (∑ d ∈ Finset.Icc 1 Q, thetaOne k d) * (g k - g (k + 1)) ≤
      4 * (N : ℝ) / Real.log (N : ℝ) := by
    have hharmQ : harm Q ≤ 2 * Real.log (N : ℝ) := by
      have h1 := (harm_bounds hQ1).2
      have h2 : Real.log (Q : ℝ) ≤ Real.log (N : ℝ) :=
        Real.log_le_log hQ_pos (by exact_mod_cast hQ_le_N)
      linarith
    have hk_term : ∀ k ∈ Finset.Icc 2 K,
        (∑ d ∈ Finset.Icc 1 Q, thetaOne k d) * (g k - g (k + 1)) ≤ 2 * harm Q := by
      intro k hk
      have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
      obtain ⟨hgd_nn, hgd_le⟩ := inv_log_diff_bounds hk2
      have hlk_ge : (1 / 2 : ℝ) ≤ Real.log (k : ℝ) :=
        log_two_ge_half.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hk2))
      have hsum_th : ∑ d ∈ Finset.Icc 1 Q, thetaOne k d ≤
          (k : ℝ) * Real.log (k : ℝ) * harm Q := by
        unfold harm
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d hd => ?_
        have h1 := thetaOne_le_div_mul_log hk2 (Finset.mem_Icc.mp hd).1
        linarith [show ((k : ℝ) / (d : ℝ)) * Real.log (k : ℝ) =
          (k : ℝ) * Real.log (k : ℝ) * ((1 : ℝ) / (d : ℝ)) by ring]
      have hinv_lk : Real.log (k : ℝ) / (Real.log (k : ℝ)) ^ 2 ≤ 2 := by
        have hlk_pos : 0 < Real.log (k : ℝ) := by linarith
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      have hharm_nn : 0 ≤ harm Q := Finset.sum_nonneg fun _ _ => by positivity
      calc
        (∑ d ∈ Finset.Icc 1 Q, thetaOne k d) * (g k - g (k + 1))
          ≤ ((k : ℝ) * Real.log (k : ℝ) * harm Q) * (g k - g (k + 1)) :=
            mul_le_mul_of_nonneg_right hsum_th hgd_nn
        _ = harm Q * (Real.log (k : ℝ) * ((k : ℝ) * (g k - g (k + 1)))) := by ring
        _ ≤ harm Q * (Real.log (k : ℝ) * (1 / (Real.log (k : ℝ)) ^ 2)) := by
            have hlk_nn : 0 ≤ Real.log (k : ℝ) := by linarith
            gcongr
        _ = harm Q * (Real.log (k : ℝ) / (Real.log (k : ℝ)) ^ 2) := by ring
        _ ≤ harm Q * 2 := mul_le_mul_of_nonneg_left hinv_lk hharm_nn
        _ = 2 * harm Q := by ring
    calc
      ∑ k ∈ Finset.Icc 2 K, (∑ d ∈ Finset.Icc 1 Q, thetaOne k d) * (g k - g (k + 1))
        ≤ ∑ _k ∈ Finset.Icc 2 K, (2 * harm Q) := Finset.sum_le_sum hk_term
      _ = ((Finset.Icc 2 K).card : ℝ) * (2 * harm Q) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K : ℝ) * (4 * Real.log (N : ℝ)) := by
          have hc : ((Finset.Icc 2 K).card : ℝ) ≤ (K : ℝ) := by
            have : (Finset.Icc 2 K).card ≤ K := by rw [Nat.card_Icc]; omega
            exact_mod_cast this
          have hharm_nn : 0 ≤ harm Q := Finset.sum_nonneg fun _ _ => by positivity
          exact mul_le_mul hc (by linarith) (by positivity) (by positivity)
      _ ≤ ((N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (4 * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_right hK_le_div2 (by positivity)
      _ = 4 * (N : ℝ) / Real.log (N : ℝ) := by
          field_simp [hlogN_pos.ne']
  have hpiece3_nn : 0 ≤ ∑ k ∈ Finset.Ioc K (N - 1),
      (∑ d ∈ Finset.Icc 1 Q, thetaOne k d) * (g k - g (k + 1)) := by
    refine Finset.sum_nonneg fun k hk => mul_nonneg
      (Finset.sum_nonneg fun d _ => thetaOne_nonneg k d)
      (inv_log_diff_bounds (by have := (Finset.mem_Ioc.mp hk).1; omega)).1
  have hpiece3 : ∑ k ∈ Finset.Ioc K (N - 1),
      (∑ d ∈ Finset.Icc 1 Q, thetaOne k d) * (g k - g (k + 1)) ≤
      (68 * (cTitchmarsh + Cφ) + 2 * (4 * M + 2)) * (N : ℝ) / Real.log (N : ℝ) := by
    have hterm_le : ∀ k ∈ Finset.Ioc K (N - 1),
        (∑ d ∈ Finset.Icc 1 Q, thetaOne k d) * (g k - g (k + 1)) ≤
          ((cTitchmarsh + Cφ) * Real.log (N : ℝ)) * ((k : ℝ) * (g k - g (k + 1))) +
          ((4 * M + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (g k - g (k + 1)) := by
      intro k hk
      obtain ⟨hkK, hkN1⟩ := Finset.mem_Ioc.mp hk
      have hk2 : 2 ≤ k := by omega
      have hgd_nn : 0 ≤ g k - g (k + 1) := (inv_log_diff_bounds hk2).1
      have hth_sum : ∑ d ∈ Finset.Icc 1 Q, thetaOne k d ≤
          (k : ℝ) * ((cTitchmarsh + Cφ) * Real.log (N : ℝ)) +
          (4 * M + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
        have h1 : ∑ d ∈ Finset.Icc 1 Q, thetaOne k d =
            (k : ℝ) * (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d.totient : ℝ)) +
            ∑ d ∈ Finset.Icc 1 Q, (thetaOne k d - (k : ℝ) / (d.totient : ℝ)) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d _ => by ring
        have h2 : ∑ d ∈ Finset.Icc 1 Q, (thetaOne k d - (k : ℝ) / (d.totient : ℝ)) ≤
            (4 * M + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 :=
          (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans (hBV_theta k hkK (by omega)))
        have h3 : (k : ℝ) * (∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d.totient : ℝ)) ≤
            (k : ℝ) * ((cTitchmarsh + Cφ) * Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_inv_Q_le (by positivity)
        linarith
      calc
        (∑ d ∈ Finset.Icc 1 Q, thetaOne k d) * (g k - g (k + 1))
          ≤ ((k : ℝ) * ((cTitchmarsh + Cφ) * Real.log (N : ℝ)) +
              (4 * M + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (g k - g (k + 1)) :=
            mul_le_mul_of_nonneg_right hth_sum hgd_nn
        _ = ((cTitchmarsh + Cφ) * Real.log (N : ℝ)) * ((k : ℝ) * (g k - g (k + 1))) +
            ((4 * M + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (g k - g (k + 1)) := by ring
    have hsubIoc : Finset.Ioc K (N - 1) ⊆ Finset.Icc 2 (N - 1) := by
      intro k hk
      simp only [Finset.mem_Ioc, Finset.mem_Icc] at hk ⊢
      omega
    have hs1 : ∑ k ∈ Finset.Ioc K (N - 1), (k : ℝ) * (g k - g (k + 1)) ≤
        68 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
      calc
        ∑ k ∈ Finset.Ioc K (N - 1), (k : ℝ) * (g k - g (k + 1))
          ≤ ∑ k ∈ Finset.Icc 2 (N - 1), (k : ℝ) * (g k - g (k + 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubIoc fun k hk _ =>
              mul_nonneg (by positivity) (inv_log_diff_bounds (Finset.mem_Icc.mp hk).1).1
        _ ≤ ∑ k ∈ Finset.Icc 2 (N - 1), (1 : ℝ) / (Real.log (k : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun k hk => (inv_log_diff_bounds (Finset.mem_Icc.mp hk).1).2
        _ ≤ 68 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := sum_inv_log_sq_le (by omega)
    have hs2 : ∑ k ∈ Finset.Ioc K (N - 1), (g k - g (k + 1)) ≤ 2 := by
      calc
        ∑ k ∈ Finset.Ioc K (N - 1), (g k - g (k + 1))
          ≤ ∑ k ∈ Finset.Icc 2 (N - 1), (g k - g (k + 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsubIoc fun k hk _ =>
              (inv_log_diff_bounds (Finset.mem_Icc.mp hk).1).1
        _ ≤ 2 := sum_inv_log_diff_le_two (by omega)
    calc
      ∑ k ∈ Finset.Ioc K (N - 1), (∑ d ∈ Finset.Icc 1 Q, thetaOne k d) * (g k - g (k + 1))
        ≤ ∑ k ∈ Finset.Ioc K (N - 1),
            (((cTitchmarsh + Cφ) * Real.log (N : ℝ)) * ((k : ℝ) * (g k - g (k + 1))) +
             ((4 * M + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * (g k - g (k + 1))) :=
          Finset.sum_le_sum hterm_le
      _ = ((cTitchmarsh + Cφ) * Real.log (N : ℝ)) *
            (∑ k ∈ Finset.Ioc K (N - 1), (k : ℝ) * (g k - g (k + 1))) +
          ((4 * M + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) *
            (∑ k ∈ Finset.Ioc K (N - 1), (g k - g (k + 1))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ((cTitchmarsh + Cφ) * Real.log (N : ℝ)) * (68 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) +
          ((4 * M + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * 2 := by
          exact add_le_add (mul_le_mul_of_nonneg_left hs1 (by positivity))
            (mul_le_mul_of_nonneg_left hs2 (by positivity))
      _ ≤ 68 * (cTitchmarsh + Cφ) * (N : ℝ) / Real.log (N : ℝ) +
          2 * (4 * M + 2) * (N : ℝ) / Real.log (N : ℝ) := by
          have h1 : ((cTitchmarsh + Cφ) * Real.log (N : ℝ)) *
              (68 * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) =
              68 * (cTitchmarsh + Cφ) * (N : ℝ) / Real.log (N : ℝ) := by
            field_simp [hlogN_pos.ne']
          have h2 : ((4 * M + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * 2 ≤
              2 * (4 * M + 2) * (N : ℝ) / Real.log (N : ℝ) := by
            rw [show ((4 * M + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2) * 2 =
              2 * (4 * M + 2) * (N : ℝ) / (Real.log (N : ℝ)) ^ 2 by ring]
            apply div_le_div_of_nonneg_left (by positivity) hlogN_pos
            nlinarith
          linarith
      _ = (68 * (cTitchmarsh + Cφ) + 2 * (4 * M + 2)) * (N : ℝ) / Real.log (N : ℝ) := by ring
  change |(∑ d ∈ Finset.Icc 1 Q, piOne N d) - M_Q| ≤ _
  rw [hsum_pi_abel, hpartK, Finset.sum_union hdisjK]
  let P2 : ℝ := ∑ k ∈ Finset.Icc 2 K, (∑ d ∈ Finset.Icc 1 Q, thetaOne k d) * (g k - g (k + 1))
  let P3 : ℝ := ∑ k ∈ Finset.Ioc K (N - 1), (∑ d ∈ Finset.Icc 1 Q, thetaOne k d) * (g k - g (k + 1))
  have hrew : ((∑ d ∈ Finset.Icc 1 Q, thetaOne N d) * g N + (P2 + P3)) - M_Q =
      ((∑ d ∈ Finset.Icc 1 Q, thetaOne N d) * g N - M_Q) + (P2 + P3) := by ring
  change |((∑ d ∈ Finset.Icc 1 Q, thetaOne N d) * g N + (P2 + P3)) - M_Q| ≤ _
  rw [hrew]
  have htri := abs_add_le ((∑ d ∈ Finset.Icc 1 Q, thetaOne N d) * g N - M_Q) (P2 + P3)
  rw [abs_of_nonneg (add_nonneg hpiece2_nn hpiece3_nn)] at htri
  have hsum_eq : (4 * M + 2) * (N : ℝ) / Real.log (N : ℝ) +
      (4 * (N : ℝ) / Real.log (N : ℝ) +
        (68 * (cTitchmarsh + Cφ) + 2 * (4 * M + 2)) * (N : ℝ) / Real.log (N : ℝ)) =
      (12 * M + 10 + 68 * (cTitchmarsh + Cφ)) * (N : ℝ) / Real.log (N : ℝ) := by ring
  have hsum_le : |((∑ d ∈ Finset.Icc 1 Q, thetaOne N d) * g N - M_Q) + (P2 + P3)| ≤
      (12 * M + 10 + 68 * (cTitchmarsh + Cφ)) * (N : ℝ) / Real.log (N : ℝ) := by
    change P2 ≤ _ at hpiece2
    change P3 ≤ _ at hpiece3
    linarith
  have hll_mul : (12 * M + 10 + 68 * (cTitchmarsh + Cφ)) * (N : ℝ) / Real.log (N : ℝ) ≤
      (12 * M + 10 + 68 * (cTitchmarsh + Cφ)) * (N : ℝ) * Real.log (Real.log (N : ℝ)) /
        Real.log (N : ℝ) := by
    rw [div_le_div_iff_of_pos_right hlogN_pos]
    have hnn : 0 ≤ (12 * M + 10 + 68 * (cTitchmarsh + Cφ)) * (N : ℝ) := by positivity
    nlinarith
  exact hsum_le.trans hll_mul

private lemma main_term_error_bound {N Q : ℕ} {B Cφ : ℝ}
    (hN : 256 ≤ N) (hB : 4 ≤ B) (hCφ : 0 < Cφ) (hll : 1 ≤ Real.log (Real.log (N : ℝ)))
    (hlogN_ge2 : 2 ≤ Real.log (N : ℝ)) (hQ1 : 1 ≤ Q)
    (hQ_le_y : (Q : ℝ) ≤ Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ B)
    (hQ_ge_half_y : (Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ B) / 2 ≤ (Q : ℝ))
    (hphi : |(∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d.totient : ℝ)) - cTitchmarsh * Real.log (Q : ℝ)| ≤ Cφ) :
    |2 * (((N : ℝ) / Real.log (N : ℝ)) * ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d.totient : ℝ)) -
        cTitchmarsh * (N : ℝ)| ≤
      2 * (cTitchmarsh * (B + 1) + Cφ) *
        (N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) := by
  have hc_pos : 0 < cTitchmarsh := lt_of_lt_of_le zero_lt_one one_le_cTitchmarsh
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlogNB_pos : 0 < (Real.log (N : ℝ)) ^ B := Real.rpow_pos_of_pos hlogN_pos B
  have hlogQ_main : |Real.log (Q : ℝ) - (1 / 2 : ℝ) * Real.log (N : ℝ)| ≤
      (B + 1) * Real.log (Real.log (N : ℝ)) := by
    have hlogQ_hi : Real.log (Q : ℝ) ≤ (1 / 2 : ℝ) * Real.log (N : ℝ) -
        B * Real.log (Real.log (N : ℝ)) := by
      have h1 := Real.log_le_log hQ_pos hQ_le_y
      rw [Real.log_div (Real.sqrt_pos.mpr hNpos).ne' hlogNB_pos.ne',
        Real.log_sqrt hNpos.le, Real.log_rpow hlogN_pos] at h1
      linarith
    have hlogQ_lo : (1 / 2 : ℝ) * Real.log (N : ℝ) - B * Real.log (Real.log (N : ℝ)) - Real.log 2 ≤
        Real.log (Q : ℝ) := by
      have hy_pos : 0 < Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ B := by positivity
      have h1 := Real.log_le_log (by linarith : 0 < (Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ B) / 2)
        hQ_ge_half_y
      rw [Real.log_div hy_pos.ne' (by norm_num),
        Real.log_div (Real.sqrt_pos.mpr hNpos).ne' hlogNB_pos.ne',
        Real.log_sqrt hNpos.le, Real.log_rpow hlogN_pos] at h1
      linarith
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hBll : 0 ≤ B * Real.log (Real.log (N : ℝ)) := by nlinarith
    rw [abs_le]
    constructor <;> nlinarith
  have hrew : 2 * (((N : ℝ) / Real.log (N : ℝ)) * ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d.totient : ℝ)) -
      cTitchmarsh * (N : ℝ) =
      (2 * (N : ℝ) / Real.log (N : ℝ)) *
        (((∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d.totient : ℝ)) -
            cTitchmarsh * Real.log (Q : ℝ)) +
          cTitchmarsh * (Real.log (Q : ℝ) - (1 / 2 : ℝ) * Real.log (N : ℝ))) := by
    field_simp [hlogN_pos.ne']
    ring
  rw [hrew, abs_mul, abs_of_pos (by positivity : 0 < 2 * (N : ℝ) / Real.log (N : ℝ))]
  have hinner :
      |((∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d.totient : ℝ)) -
            cTitchmarsh * Real.log (Q : ℝ)) +
          cTitchmarsh * (Real.log (Q : ℝ) - (1 / 2 : ℝ) * Real.log (N : ℝ))| ≤
        (cTitchmarsh * (B + 1) + Cφ) * Real.log (Real.log (N : ℝ)) := by
    calc
      |((∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d.totient : ℝ)) -
            cTitchmarsh * Real.log (Q : ℝ)) +
          cTitchmarsh * (Real.log (Q : ℝ) - (1 / 2 : ℝ) * Real.log (N : ℝ))|
        ≤ |(∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d.totient : ℝ)) -
              cTitchmarsh * Real.log (Q : ℝ)| +
            |cTitchmarsh * (Real.log (Q : ℝ) - (1 / 2 : ℝ) * Real.log (N : ℝ))| :=
          abs_add_le _ _
      _ ≤ Cφ + cTitchmarsh * ((B + 1) * Real.log (Real.log (N : ℝ))) := by
          refine add_le_add hphi ?_
          rw [abs_mul, abs_of_pos hc_pos]
          exact mul_le_mul_of_nonneg_left hlogQ_main hc_pos.le
      _ ≤ (cTitchmarsh * (B + 1) + Cφ) * Real.log (Real.log (N : ℝ)) := by nlinarith
  calc
    (2 * (N : ℝ) / Real.log (N : ℝ)) *
        |((∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d.totient : ℝ)) -
              cTitchmarsh * Real.log (Q : ℝ)) +
            cTitchmarsh * (Real.log (Q : ℝ) - (1 / 2 : ℝ) * Real.log (N : ℝ))|
      ≤ (2 * (N : ℝ) / Real.log (N : ℝ)) *
          ((cTitchmarsh * (B + 1) + Cφ) * Real.log (Real.log (N : ℝ))) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
    _ = 2 * (cTitchmarsh * (B + 1) + Cφ) * (N : ℝ) * Real.log (Real.log (N : ℝ)) /
          Real.log (N : ℝ) := by ring

lemma main_asymptotic_large :
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∃ C_hi : ℝ, 0 < C_hi ∧ ∀ N : ℕ, N₀ ≤ N →
      |(Finset.sum ((Finset.Icc 2 N).filter Nat.Prime)
          (fun p : ℕ => ((Nat.divisors (p - 1)).card : ℝ))) -
        cTitchmarsh * (N : ℝ)| ≤
        C_hi * (N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) := by
  obtain ⟨b, hb, M, hM, x₀, hx₀, hBV⟩ := OAI.LargePrimeGaps.roughFifthBV 2 (by norm_num)
  let B : ℝ := max (b + 1) 4
  have hB4 : 4 ≤ B := le_max_right _ _
  have hBb : b + 1 ≤ B := le_max_left _ _
  obtain ⟨N₀, hN₀256, hgood⟩ := eventually_cutoff_good B x₀ hB4
  obtain ⟨Cφ, hCφ, hphi⟩ := sum_inv_totient_asymp
  have hc_pos : 0 < cTitchmarsh := lt_of_lt_of_le zero_lt_one one_le_cTitchmarsh
  let C_pi : ℝ := 12 * M + 10 + 68 * (cTitchmarsh + Cφ)
  let C_hi : ℝ :=
    1 + 2 * C_pi + 2 * (cTitchmarsh * (B + 1) + Cφ) +
      8 * (cTitchmarsh * (2 * B + 2) + 2 * Cφ)
  have hChi_pos : 0 < C_hi := by positivity
  refine ⟨N₀, by omega, C_hi, hChi_pos, fun N hN => ?_⟩
  obtain ⟨hll, hcut, hx0_le⟩ := hgood N hN
  have hN256 : 256 ≤ N := le_trans hN₀256 hN
  have hNR : (256 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN256
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hlogN_ge2 : (2 : ℝ) ≤ Real.log (N : ℝ) := by
    have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
    have h1 : Real.exp 1 ≤ Real.log (N : ℝ) := by
      have : Real.log (Real.exp 1) ≤ Real.log (Real.log (N : ℝ)) := by
        simpa [Real.log_exp] using hll
      exact (Real.log_le_log_iff (Real.exp_pos 1) hlogN_pos).mp this
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hlogNB_pos : 0 < (Real.log (N : ℝ)) ^ B := Real.rpow_pos_of_pos hlogN_pos B
  let y : ℝ := Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ B
  let Q : ℕ := ⌊y⌋₊
  have hN_qtr_ge4 : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h256 : (256 : ℝ) ^ (1 / 4 : ℝ) = 4 := by
      rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    calc
      (4 : ℝ) = (256 : ℝ) ^ (1 / 4 : ℝ) := h256.symm
      _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hNR (by norm_num)
  have hsqrt_eq : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hNpos]
    norm_num
  have hy_ge : 2 * (N : ℝ) ^ (1 / 4 : ℝ) ≤ y := by
    dsimp only [y]
    rw [le_div_iff₀ hlogNB_pos, hsqrt_eq]
    have hq_nn : 0 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by positivity
    nlinarith
  have hy_ge8 : 8 ≤ y := by linarith
  have hQ_le_y : (Q : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hQ_ge_half_y : y / 2 ≤ (Q : ℝ) := by
    have hlt := Nat.lt_floor_add_one y
    linarith
  have hQ_ge_qtr : (N : ℝ) ^ (1 / 4 : ℝ) ≤ (Q : ℝ) := by linarith
  have hQ2 : 2 ≤ Q := by
    have : (2 : ℝ) ≤ (Q : ℝ) := by linarith
    exact_mod_cast this
  have hQ1 : 1 ≤ Q := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by positivity
  have hlog4_le_B : (Real.log (N : ℝ)) ^ 4 ≤ (Real.log (N : ℝ)) ^ B := by
    rw [← Real.rpow_natCast (Real.log (N : ℝ)) 4]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
  have hQ_le_div4 : (Q : ℝ) ≤ Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ 4 :=
    hQ_le_y.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hlog4_le_B)
  have hQ2_le : (Q : ℝ) ^ 2 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 8 := by
    have h1 : (Q : ℝ) ^ 2 ≤ (Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ 4) ^ 2 := by nlinarith
    have h2 : (Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ 4) ^ 2 =
        (N : ℝ) / (Real.log (N : ℝ)) ^ 8 := by
      rw [div_pow, Real.sq_sqrt hNpos.le, ← pow_mul]
    linarith only [h1, h2]
  have hQN_sq : Q * Q + 1 ≤ N := by
    have hlog8 : (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ 8 := by
      have : (2 : ℝ) ^ 8 ≤ (Real.log (N : ℝ)) ^ 8 := pow_le_pow_left₀ (by norm_num) hlogN_ge2 8
      linarith
    have h1 : (Q : ℝ) ^ 2 + 1 ≤ (N : ℝ) := by
      have hdiv : (N : ℝ) / (Real.log (N : ℝ)) ^ 8 ≤ (N : ℝ) / 2 :=
        div_le_div_of_nonneg_left hNpos.le (by norm_num) hlog8
      linarith
    have h2 : ((Q * Q + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
      push_cast
      nlinarith
    exact_mod_cast h2
  have hQ_le_N : Q ≤ N := by nlinarith
  have hQ2_err : (Q : ℝ) ^ 2 ≤ (N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) := by
    have hlog7 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ 7 := one_le_pow₀ (by linarith)
    have h1 : (N : ℝ) / (Real.log (N : ℝ)) ^ 8 ≤ (N : ℝ) / Real.log (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hlogN_pos]
      have h8 : (Real.log (N : ℝ)) ^ 8 = Real.log (N : ℝ) * (Real.log (N : ℝ)) ^ 7 := by ring
      rw [h8]
      have hNL : 0 ≤ (N : ℝ) * Real.log (N : ℝ) := by positivity
      nlinarith only [hlog7, hNL]
    have h2 : (N : ℝ) / Real.log (N : ℝ) ≤
        (N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) := by
      rw [div_le_div_iff_of_pos_right hlogN_pos]
      nlinarith only [hNpos, hll]
    linarith only [hQ2_le, h1, h2]
  let K : ℕ := ⌊(N : ℝ) / (Real.log (N : ℝ)) ^ 2⌋₊
  have hlog2_le_sqrt : (Real.log (N : ℝ)) ^ 2 ≤ Real.sqrt (N : ℝ) := by
    have h1 : (Real.log (N : ℝ)) ^ 2 ≤ (Real.log (N : ℝ)) ^ B := by
      rw [← Real.rpow_natCast (Real.log (N : ℝ)) 2]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
    have h2 : (Real.log (N : ℝ)) ^ B ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by linarith
    have h3 : (N : ℝ) ^ (1 / 4 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    exact h1.trans (h2.trans h3)
  have hsqrt_le_div2 : Real.sqrt (N : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2
        ≤ Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
          mul_le_mul_of_nonneg_left hlog2_le_sqrt (by positivity)
      _ = (N : ℝ) := Real.mul_self_sqrt hNpos.le
  have hK_ge2 : 2 ≤ K := by
    have hsq16 : (16 : ℝ) ≤ Real.sqrt (N : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hNpos.le]
      linarith
    have h1 : (2 : ℝ) ≤ (K : ℝ) := by
      have := Nat.lt_floor_add_one ((N : ℝ) / (Real.log (N : ℝ)) ^ 2)
      linarith
    exact_mod_cast h1
  have hK_le_div2 : (K : ℝ) ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 2 := Nat.floor_le (by positivity)
  have hK_le_N1 : K ≤ N - 1 := by
    have hlog2_ge4 : (4 : ℝ) ≤ (Real.log (N : ℝ)) ^ 2 := by nlinarith
    have hdiv4 : (N : ℝ) / (Real.log (N : ℝ)) ^ 2 ≤ (N : ℝ) / 4 :=
      div_le_div_of_nonneg_left hNpos.le (by norm_num) hlog2_ge4
    have hK_lt : (K : ℝ) < (N : ℝ) := by linarith
    have hKN : K < N := by exact_mod_cast hK_lt
    omega
  have hsum_inv_Q_le : ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d.totient : ℝ) ≤
      (cTitchmarsh + Cφ) * Real.log (N : ℝ) := by
    have h1 := (abs_le.mp (hphi Q hQ1)).2
    have hlogQ_le : Real.log (Q : ℝ) ≤ Real.log (N : ℝ) :=
      Real.log_le_log hQ_pos (by exact_mod_cast hQ_le_N)
    nlinarith only [h1, hlogQ_le, hc_pos, hCφ, hlogN_ge2]
  -- Assemble the four modular bounds
  have hhyp := shifted_prime_divisor_hyperbola (by omega : 4 ≤ N) hQ1 hQN_sq
  have hmid := middle_range_bound hN256 hB4 hCφ hll hlogN_ge2 hQ2 hQ_le_N
    hQ_ge_qtr hQ_ge_half_y hphi
  have hBV_theta := bv_theta_range_bound hN256 hb hB4 hBb hM hlogN_ge2 hx0_le hsqrt_le_div2
    rfl hK_ge2 hQ_le_y hQ_le_div4 hBV
  have hpi_err := bv_abel_sum_bound hN256 hM hCφ hll hlogN_ge2 hQ1 hQ_le_N hK_ge2 hK_le_N1
    hK_le_div2 hsum_inv_Q_le hBV_theta
  have hmain_term_err := main_term_error_bound hN256 hB4 hCφ hll hlogN_ge2 hQ1
    hQ_le_y hQ_ge_half_y (hphi Q hQ1)
  let S_N : ℝ := Finset.sum ((Finset.Icc 2 N).filter Nat.Prime)
    (fun p : ℕ => ((Nat.divisors (p - 1)).card : ℝ))
  let M_Q : ℝ := ((N : ℝ) / Real.log (N : ℝ)) * ∑ d ∈ Finset.Icc 1 Q, (1 : ℝ) / (d.totient : ℝ)
  let sc : ℝ := (N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)
  have h1 : |S_N - 2 * ∑ d ∈ Finset.Icc 1 Q, piOne N d| ≤
      (1 + 8 * (cTitchmarsh * (2 * B + 2) + 2 * Cφ)) * sc := by
    have hsum_eq : sc + 8 * (cTitchmarsh * (2 * B + 2) + 2 * Cφ) * sc =
        (1 + 8 * (cTitchmarsh * (2 * B + 2) + 2 * Cφ)) * sc := by ring
    change |S_N - 2 * ∑ d ∈ Finset.Icc 1 Q, piOne N d| ≤ _ at hhyp
    have hmid' : ∑ d ∈ Finset.Ioc Q (N / Q), piOne N d ≤
        8 * (cTitchmarsh * (2 * B + 2) + 2 * Cφ) * sc := by
      dsimp only [sc]; convert hmid using 1; ring
    linarith
  have h2 : |2 * (∑ d ∈ Finset.Icc 1 Q, piOne N d) - 2 * M_Q| ≤ 2 * C_pi * sc := by
    rw [show 2 * (∑ d ∈ Finset.Icc 1 Q, piOne N d) - 2 * M_Q =
      2 * ((∑ d ∈ Finset.Icc 1 Q, piOne N d) - M_Q) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hpi' : |(∑ d ∈ Finset.Icc 1 Q, piOne N d) - M_Q| ≤ C_pi * sc := by
      dsimp only [C_pi, M_Q, sc]; convert hpi_err using 1; ring
    linarith
  have h3 : |2 * M_Q - cTitchmarsh * (N : ℝ)| ≤
      2 * (cTitchmarsh * (B + 1) + Cφ) * sc := by
    dsimp only [M_Q, sc]; convert hmain_term_err using 1; ring
  have hfinal_split : S_N - cTitchmarsh * (N : ℝ) =
      (S_N - 2 * ∑ d ∈ Finset.Icc 1 Q, piOne N d) +
      (2 * (∑ d ∈ Finset.Icc 1 Q, piOne N d) - 2 * M_Q) +
      (2 * M_Q - cTitchmarsh * (N : ℝ)) := by ring
  have hChi_eq : C_hi * (N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) =
      (1 + 8 * (cTitchmarsh * (2 * B + 2) + 2 * Cφ)) * sc +
      2 * C_pi * sc + 2 * (cTitchmarsh * (B + 1) + Cφ) * sc := by
    dsimp only [C_hi, sc]; ring
  change |S_N - cTitchmarsh * (N : ℝ)| ≤ _
  rw [hfinal_split, hChi_eq]
  have htri1 := abs_add_le ((S_N - 2 * ∑ d ∈ Finset.Icc 1 Q, piOne N d) +
      (2 * (∑ d ∈ Finset.Icc 1 Q, piOne N d) - 2 * M_Q))
    (2 * M_Q - cTitchmarsh * (N : ℝ))
  have htri2 := abs_add_le (S_N - 2 * ∑ d ∈ Finset.Icc 1 Q, piOne N d)
    (2 * (∑ d ∈ Finset.Icc 1 Q, piOne N d) - 2 * M_Q)
  linarith

lemma main_theorem :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ N : ℕ, 4 ≤ N →
        |(Finset.sum ((Finset.Icc 2 N).filter Nat.Prime)
            (fun p : ℕ => ((Nat.divisors (p - 1)).card : ℝ))) -
          c * (N : ℝ)| ≤
          C * (N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) := by
  obtain ⟨N₀, hN₀, C_hi, hChi_pos, hlarge⟩ := main_asymptotic_large
  let err : ℕ → ℝ := fun N =>
    |(Finset.sum ((Finset.Icc 2 N).filter Nat.Prime)
        (fun p : ℕ => ((Nat.divisors (p - 1)).card : ℝ))) -
      cTitchmarsh * (N : ℝ)|
  let scale : ℕ → ℝ := fun N =>
    (N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)
  have hscale_pos : ∀ N : ℕ, 4 ≤ N → 0 < scale N := by
    intro N hN
    have hNR : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hlogN_gt1 : (1 : ℝ) < Real.log (N : ℝ) :=
      lt_of_lt_of_le log_four_gt_one (Real.log_le_log (by norm_num) hNR)
    have hll_pos : 0 < Real.log (Real.log (N : ℝ)) := Real.log_pos hlogN_gt1
    dsimp only [scale]
    positivity
  let C_lo : ℝ := ∑ N ∈ Finset.Ico 4 N₀, err N / scale N
  have hClo_nn : 0 ≤ C_lo := by
    refine Finset.sum_nonneg fun N hN => ?_
    exact div_nonneg (abs_nonneg _) (hscale_pos N (Finset.mem_Ico.mp hN).1).le
  refine ⟨cTitchmarsh, C_hi + C_lo,
    lt_of_lt_of_le zero_lt_one one_le_cTitchmarsh,
    by linarith, fun N hN => ?_⟩
  by_cases hbig : N₀ ≤ N
  · have h1 := hlarge N hbig
    have hsp := (hscale_pos N hN).le
    have hcl : 0 ≤ C_lo * scale N := mul_nonneg hClo_nn hsp
    have hrew : (C_hi + C_lo) * (N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) =
        C_hi * (N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) + C_lo * scale N := by
      dsimp only [scale]; ring
    rw [hrew]
    linarith
  · have hmem : N ∈ Finset.Ico 4 N₀ := Finset.mem_Ico.mpr ⟨hN, by omega⟩
    have hsp := hscale_pos N hN
    have hle : err N / scale N ≤ C_lo := by
      dsimp only [C_lo]
      refine Finset.single_le_sum (f := fun M => err M / scale M) (fun M hM => ?_) hmem
      exact div_nonneg (abs_nonneg _) (hscale_pos M (Finset.mem_Ico.mp hM).1).le
    have h1 : err N ≤ C_lo * scale N := (div_le_iff₀ hsp).mp hle
    have hchi_nn : 0 ≤ C_hi * scale N := mul_nonneg hChi_pos.le hsp.le
    have hrew : (C_hi + C_lo) * (N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ) =
        C_hi * scale N + C_lo * scale N := by
      dsimp only [scale]; ring
    rw [hrew]
    change err N ≤ _
    linarith

end Titchmarsh1930

theorem Conjectures.Goldbach.Titchmarsh1930DivisorProblemShiftedPrimes : (letI := Classical.propDecidable;
∃ c C : ℝ, 0 < c ∧ 0 < C ∧
  ∀ N : ℕ, 4 ≤ N →
    |(Finset.sum ((Finset.Icc 2 N).filter Nat.Prime)
        (fun p : ℕ => ((Nat.divisors (p - 1)).card : ℝ))) -
      c * (N : ℝ)| ≤
      C * (N : ℝ) * Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) := by
  obtain ⟨c, C, hc, hC, hmain⟩ := Titchmarsh1930.main_theorem
  refine ⟨c, C, hc, hC, fun N hN => ?_⟩
  have h1 := hmain N hN
  convert h1 using 4
  exact Finset.filter_congr_decidable _ _ _
