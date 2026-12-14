import Conjectures.Goldbach.KcOmegaNestedSieveBound.SwitchedError

namespace KcNestedSieve

open Finset Filter
open scoped BigOperators Topology Classical

noncomputable section

private lemma divisor_totient_prime_le {B z p : ℕ} {T : ℝ}
    (hT : 1 < T) (hp : p.Prime) (hpT : T ≤ (p : ℝ)) :
    (∑ q ∈ (pan_oddProd B z).divisors, if p ∣ q then 1 / (q.totient : ℝ) else 0) ≤
      (T - 1)⁻¹ * (pan_V_full z)⁻¹ := by
  let P := pan_oddProd B z
  have hP := pan_oddProd_squarefree B z
  have hT₀ : 0 < T - 1 := by linarith
  have hV₀ := pan_V_full_pos z
  by_cases hm : p ∈ P.primeFactors
  · rw [Taske724d7d203de1af512de02c5_chen_triple_switch_aux.TSw_sum_inv_totient_dvd hP hp hm]
    have hp₀ : 0 < (p : ℝ) - 1 := lt_of_lt_of_le hT₀ (by linarith)
    have hfirst : 1 / ((p : ℝ) - 1) ≤ (T - 1)⁻¹ := by
      rw [one_div]
      exact inv_anti₀ hT₀ (by linarith)
    have hfactor (s : ℕ) (hs : s ∈ P.primeFactors) :
        1 ≤ 1 + 1 / ((s : ℝ) - 1) := by
      have hpr := Nat.prime_of_mem_primeFactors hs
      have hpos : (1 : ℝ) < s := by exact_mod_cast hpr.one_lt
      linarith [one_div_nonneg.mpr (sub_nonneg.mpr hpos.le)]
    have hprod :
        (∏ s ∈ P.primeFactors.erase p, (1 + 1 / ((s : ℝ) - 1))) ≤
          (pan_V_full z)⁻¹ := by
      calc
        _ ≤ ∏ s ∈ P.primeFactors, (1 + 1 / ((s : ℝ) - 1)) :=
          Taske724d7d203de1af512de02c5_chen_triple_switch_aux.TSw_prod_mono_subset
            (erase_subset p P.primeFactors) hfactor
        _ = ∏ s ∈ pan_oddPrimes B z, (1 + 1 / ((s : ℝ) - 1)) := by
          dsimp [P]
          rw [pan_oddProd_factors]
        _ ≤ ∏ s ∈ (Ico 3 z).filter Nat.Prime, (1 - 1 / ((s : ℝ) - 1))⁻¹ := by
          have hsub : pan_oddPrimes B z ⊆ (Ico 3 z).filter Nat.Prime := by
            intro s hs
            have h := pan_mem_oddPrimes hs
            exact mem_filter.mpr ⟨mem_Ico.mpr ⟨h.2.1, h.2.2.1⟩, h.1⟩
          have hsmall : ∀ s ∈ (Ico 3 z).filter Nat.Prime,
              0 ≤ 1 / ((s : ℝ) - 1) ∧ 1 / ((s : ℝ) - 1) ≤ 1 / 2 := by
            intro s hs
            have h3 : (3 : ℝ) ≤ (s : ℝ) := by
              exact_mod_cast (mem_Ico.mp (mem_filter.mp hs).1).1
            exact ⟨one_div_nonneg.mpr (by linarith), one_div_le_one_div_of_le (by norm_num) (by linarith)⟩
          calc
            _ ≤ ∏ s ∈ (Ico 3 z).filter Nat.Prime, (1 + 1 / ((s : ℝ) - 1)) :=
              Taske724d7d203de1af512de02c5_chen_triple_switch_aux.TSw_prod_mono_subset
                hsub (fun p hp => by linarith [(hsmall p hp).1])
            _ ≤ _ := by
              refine prod_le_prod₀ (fun s hs => by linarith [(hsmall s hs).1]) fun s hs => ?_
              have hh := hsmall s hs
              rw [← one_div, le_div_iff₀ (by linarith : 0 < 1 - 1 / ((s : ℝ) - 1))]
              nlinarith [sq_nonneg (1 / ((s : ℝ) - 1))]
        _ = (pan_V_full z)⁻¹ := by unfold pan_V_full; rw [prod_inv_distrib]
    have hn : 0 ≤ ∏ s ∈ P.primeFactors.erase p, (1 + 1 / ((s : ℝ) - 1)) :=
      prod_nonneg fun s hs => (le_trans zero_le_one (hfactor s (mem_of_mem_erase hs)))
    exact mul_le_mul hfirst hprod hn (inv_nonneg.mpr hT₀.le)
  · refine (sum_eq_zero (fun q hq => ?_)).trans_le (by positivity)
    refine if_neg fun hpq => hm ?_
    exact Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpq (Nat.mem_divisors.mp hq).1, hP.ne_zero⟩

lemma divisor_totient_nonunit_le {B z n : ℕ} {T : ℝ}
    (hn : 0 < n) (hT : 1 < T) (hrough : ∀ p ∈ n.primeFactors, T ≤ (p : ℝ)) :
    (∑ q ∈ (pan_oddProd B z).divisors, (1 / (q.totient : ℝ)) *
      (if ¬ n.Coprime q then 1 else 0)) ≤
        (n.primeFactors.card : ℝ) * ((T - 1)⁻¹ * (pan_V_full z)⁻¹) := by
  have hterm (q : ℕ) :
      (1 / (q.totient : ℝ)) * (if ¬ n.Coprime q then 1 else 0) ≤
        ∑ p ∈ n.primeFactors, if p ∣ q then 1 / (q.totient : ℝ) else 0 := by
    have hnn : ∀ p : ℕ, 0 ≤ (if p ∣ q then 1 / (q.totient : ℝ) else 0) := by
      intro p
      split_ifs <;> positivity
    by_cases h : n.Coprime q
    · simp only [not_not.mpr h, ite_false, mul_zero]
      exact sum_nonneg fun p _ => hnn p
    · obtain ⟨p, hp, hpn, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
      have hm := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩
      simpa only [if_pos h, if_pos hpq, mul_one] using
        (single_le_sum (f := fun p : ℕ => if p ∣ q then 1 / (q.totient : ℝ) else 0)
          (fun p _ => hnn p) hm)
  calc
    _ ≤ ∑ q ∈ (pan_oddProd B z).divisors, ∑ p ∈ n.primeFactors,
        if p ∣ q then 1 / (q.totient : ℝ) else 0 := sum_le_sum fun q _ => hterm q
    _ = ∑ p ∈ n.primeFactors, ∑ q ∈ (pan_oddProd B z).divisors,
        if p ∣ q then 1 / (q.totient : ℝ) else 0 := sum_comm
    _ ≤ ∑ p ∈ n.primeFactors, (T - 1)⁻¹ * (pan_V_full z)⁻¹ :=
      sum_le_sum fun p hp => divisor_totient_prime_le hT (Nat.prime_of_mem_primeFactors hp) (hrough p hp)
    _ = _ := by simp

theorem nonunitMass_bound {B z r : ℕ} {T : ℝ} (hT : 1 < T) {I : Finset ℕ} {w : ℕ → ℝ}
    (hw : ∀ n ∈ I, 0 ≤ w n)
    (hsupport : ∀ n ∈ I, 0 < w n →
      0 < n ∧ n.primeFactors.card ≤ r ∧ ∀ p ∈ n.primeFactors, T ≤ (p : ℝ)) :
    (∑ q ∈ (pan_oddProd B z).divisors, (1 / (q.totient : ℝ)) * nonunitMass I w q) ≤
      (∑ n ∈ I, w n) * ((r : ℝ) * ((T - 1)⁻¹ * (pan_V_full z)⁻¹)) := by
  have hscale : 0 ≤ (T - 1)⁻¹ * (pan_V_full z)⁻¹ :=
    mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hT.le)) (inv_nonneg.mpr (pan_V_full_pos z).le)
  unfold nonunitMass
  simp_rw [mul_sum]
  rw [sum_comm, sum_mul]
  refine sum_le_sum fun n hn => ?_
  simp_rw [show ∀ q : ℕ, (1 / (q.totient : ℝ)) * (if ¬ n.Coprime q then w n else 0) =
      w n * ((1 / (q.totient : ℝ)) * (if ¬ n.Coprime q then 1 else 0)) by
    intro q
    split_ifs <;> ring, ← mul_sum]
  by_cases hpos : 0 < w n
  · obtain ⟨hnpos, hcard, hrough⟩ := hsupport n hn hpos
    refine mul_le_mul_of_nonneg_left ((divisor_totient_nonunit_le hnpos hT hrough).trans ?_) hpos.le
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hscale
  · rw [le_antisymm (le_of_not_gt hpos) (hw n hn), zero_mul, zero_mul]

end
end KcNestedSieve

