import Mathlib
import Conjectures.Goldbach.GrhProgressionError
import Main

open Finset Real

namespace ChenSwitch

private theorem abel
    (f w : ℕ → ℝ) (n : ℕ) (B : ℝ)
    (hB : 0 ≤ B)
    (hpref : ∀ k ≤ n, |∑ i ∈ range k, f i| ≤ B)
    (hw0 : ∀ i, 0 ≤ w i)
    (hwmono : ∀ i, i + 1 < n → w (i + 1) ≤ w i) :
    |∑ i ∈ range n, w i * f i| ≤ B * w 0 := by
  cases n with
  | zero => simpa using mul_nonneg hB (hw0 0)
  | succ k =>
      rw [show (∑ i ∈ range (k + 1), w i * f i) =
          ∑ i ∈ range (k + 1), w i • f i by simp]
      rw [Finset.sum_range_by_parts]
      simp only [Nat.add_sub_cancel, smul_eq_mul]
      calc
        |w k * (∑ i ∈ range (k + 1), f i) -
            ∑ i ∈ range k, (w (i + 1) - w i) * ∑ j ∈ range (i + 1), f j| ≤
            |w k * (∑ i ∈ range (k + 1), f i)| +
              |∑ i ∈ range k, (w (i + 1) - w i) * ∑ j ∈ range (i + 1), f j| :=
          abs_sub _ _
        _ ≤ B * w k +
            ∑ i ∈ range k, B * (w i - w (i + 1)) := by
          gcongr
          · rw [abs_mul, abs_of_nonneg (hw0 k)]
            simpa [mul_comm] using
              mul_le_mul_of_nonneg_left (hpref (k + 1) (by omega)) (hw0 k)
          · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            apply sum_le_sum
            intro i hi
            rw [mem_range] at hi
            have hmono := hwmono i (by omega)
            rw [abs_mul, abs_of_nonpos (sub_nonpos.mpr hmono), neg_sub]
            simpa [mul_comm] using
              mul_le_mul_of_nonneg_left (hpref (i + 1) (by omega))
                (sub_nonneg.mpr hmono)
        _ = B * w 0 := by
          rw [← Finset.mul_sum, Finset.sum_range_sub']
          ring

noncomputable def loads (d a n : ℕ) : ℝ :=
  if n.Prime ∧ n % d = a % d then Real.log n else 0

def primes (d a t : ℕ) : Finset ℕ :=
  (range (t+1)).filter fun n => n.Prime ∧ n % d = a % d

-- The contribution of higher prime powers in one class is bounded by their total mass.
private theorem correction (d a t : ℕ) :
    |(∑ n ∈ (range (t+1)).filter (fun n => n % d = a % d), ArithmeticFunction.vonMangoldt n) -
       ∑ n ∈ range (t+1), loads d a n| ≤ Chebyshev.psi t - Chebyshev.theta t := by
  classical
  rw [sum_filter, ← sum_sub_distrib, Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  let F := fun n : ℕ => if ¬n.Prime ∧ n % d = a % d then ArithmeticFunction.vonMangoldt n else 0
  have he (n : ℕ) : (if n % d = a % d then ArithmeticFunction.vonMangoldt n else 0) -
      loads d a n = F n := by
    by_cases hp : n.Prime
    · simp [loads, F, hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [loads, F, hp]
  simp_rw [he]
  rw [abs_of_nonneg (sum_nonneg fun i _ => by dsimp [F]; split <;> positivity), sum_filter]
  have hI : Ioc 0 t = (range (t+1)).erase 0 := by ext i; simp; omega
  rw [hI, sum_erase (range (t+1)) (f := fun n : ℕ => if ¬n.Prime then ArithmeticFunction.vonMangoldt n else 0) (by simp)]
  apply sum_le_sum
  intro n _
  by_cases hp : n.Prime <;> by_cases hn : n % d = a % d <;>
    simp [F, hp, hn, ArithmeticFunction.vonMangoldt_nonneg]

private theorem weighted :
    ∃ K : ℝ, 0 < K ∧ ∀ d a b k N X : ℕ, 0 < d → d ≤ X → a.Coprime d → b.Coprime d →
      k ≤ N+1 → N ≤ X →
      |∑ n ∈ range k, (loads d a n - loads d b n)| ≤
        K * Real.sqrt N * (1 + Real.log (2*(X:ℝ)*X)^2) := by
  classical
  obtain ⟨C,hC,h⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  obtain ⟨E,hE⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨2 * (C + |E|), by positivity, ?_⟩
  intro d a b k N X hd hdX ha hb hk hNX
  rcases k with _ | t
  · simp; positivity
  have htN : t ≤ N := by omega
  by_cases ht : 2 ≤ t
  · have hts : Real.sqrt (t:ℝ) ≤ Real.sqrt (N:ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast htN)
    have hlogs : Real.log (2*(d:ℝ)*t)^2 ≤ Real.log (2*(X:ℝ)*X)^2 := by
      have hl : 0 ≤ Real.log (2*(d:ℝ)*t) := Real.log_nonneg (by
        have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast hd
        have ht' : 2 ≤ (t:ℝ) := by exact_mod_cast ht
        nlinarith)
      apply pow_le_pow_left₀ hl
      apply Real.log_le_log (by positivity)
      gcongr
      exact_mod_cast (htN.trans hNX)
    have estimate (r : ℕ) (hr : r.Coprime d) :
        |(∑ n ∈ range (t+1), loads d r n) - (t:ℝ)/d.totient| ≤
          (C + |E|) * Real.sqrt N * (1 + Real.log (2*(X:ℝ)*X)^2) := by
      let P := ∑ n ∈ (range (t+1)).filter (fun n => n % d = r % d), ArithmeticFunction.vonMangoldt n
      have h1 : |P - ∑ n ∈ range (t+1), loads d r n| ≤ |E| * Real.sqrt (N:ℝ) :=
        (correction d r t).trans ((hE t).trans
          ((mul_le_mul_of_nonneg_right (le_abs_self E) (sqrt_nonneg _)).trans
            (mul_le_mul_of_nonneg_left hts (abs_nonneg _))))
      have h2 : |P - (t:ℝ)/d.totient| ≤ C * Real.sqrt N * Real.log (2*(X:ℝ)*X)^2 :=
        (h d r t hd hr ht).trans (by gcongr)
      have htri := abs_sub_le (∑ n ∈ range (t+1), loads d r n) P ((t:ℝ)/d.totient)
      rw [abs_sub_comm _ P] at htri
      nlinarith [mul_nonneg (mul_nonneg (abs_nonneg E) (sqrt_nonneg (N:ℝ)))
        (sq_nonneg (Real.log (2*(X:ℝ)*X))), mul_nonneg hC.le (sqrt_nonneg (N:ℝ))]
    rw [sum_sub_distrib]
    have hh := abs_sub_le (∑ n ∈ range (t+1), loads d a n) ((t:ℝ)/d.totient)
      (∑ n ∈ range (t+1), loads d b n)
    rw [abs_sub_comm ((t:ℝ)/d.totient) _] at hh
    linarith [estimate a ha, estimate b hb]
  · interval_cases t <;> simp [sum_range_succ, loads] <;> positivity

private noncomputable def weight (n : ℕ) : ℝ := (Real.log (max 2 (n:ℝ)))⁻¹

-- Summation by parts with reciprocal log weights recovers ordinary prime counts.
theorem prime_discrepancy :
    ∃ K : ℝ, 0 < K ∧ ∀ d a b t N X : ℕ, 0 < d → d ≤ X → a.Coprime d → b.Coprime d →
      t ≤ N → N ≤ X →
      |((primes d a t).card : ℝ) - (primes d b t).card| ≤
        K * Real.sqrt N * (1 + Real.log (2*(X:ℝ)*X)^2) := by
  classical
  obtain ⟨K,hK,h⟩ := weighted
  have hw (n : ℕ) : 0 < Real.log (max 2 (n:ℝ)) := Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
  refine ⟨K * weight 0, mul_pos hK (inv_pos.mpr (hw 0)), ?_⟩
  intro d a b t N X hd hdX ha hb ht hNX
  have hw_mono (n : ℕ) : weight (n+1) ≤ weight n := by
    apply inv_anti₀ (hw n)
    apply Real.log_le_log (lt_of_lt_of_le (by norm_num) (le_max_left _ _))
    apply max_le_max_left
    exact_mod_cast Nat.le_succ n
  have he (r : ℕ) :
      ((primes d r t).card : ℝ) = ∑ n ∈ range (t+1), weight n * loads d r n := by
    rw [primes, ← sum_boole]
    apply sum_congr rfl
    intro n _
    by_cases hn : n.Prime ∧ n % d = r % d
    · have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn.1.two_le
      simp [hn, loads, weight, max_eq_right hn2, Real.log_ne_zero_of_pos_of_ne_one
        (by linarith : 0 < (n:ℝ)) (by linarith : (n:ℝ) ≠ 1)]
    · simp [hn, loads]
  rw [he a, he b, ← sum_sub_distrib]
  simp_rw [← mul_sub]
  exact (abel _ weight _ _ (by positivity) (fun j hj =>
    h d a b j N X hd hdX ha hb (by omega) hNX) (fun j => (inv_pos.mpr (hw j)).le)
    (fun j _ => hw_mono j)).trans_eq (by ring)

end ChenSwitch
