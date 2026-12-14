import Mathlib

theorem Conjectures.TwinPrimes.EulerCostOfASquaredMarkTail : (by
  classical
  exact
    ∀ (P : Finset ℕ) (Y : ℕ) (w g : ℕ → ℝ) (K F : ℝ),
      (∀ p ∈ P, p.Prime) → (∀ q, 0 ≤ w q) → (∀ p ∈ P, 0 ≤ g p) → 0 ≤ K → 0 < F →
      let M := fun A : Finset ℕ => ∏ p ∈ A, p
      let T := fun q : ℕ => ∑ A ∈ P.powerset,
        if M A ∣ q ∧ F < ∏ p ∈ A, g p then (2:ℝ)^A.card else 0
      (∀ A ∈ P.powerset, (∑ q ∈ Finset.Icc 1 Y, if M A ∣ q then w q else 0) ≤
        K * 4^A.card / (M A:ℝ)) →
      (∑ q ∈ Finset.Icc 1 Y, w q * (T q)^2) ≤
        K/F * ∏ p ∈ P, (1 + (8 + 24*g p)/(p:ℝ))) := by
  classical
  intro P Y w g K F hp hw hg _hK hF M T hmass
  let E := fun (a : ℕ → ℝ) (q : ℕ) =>
    ∏ p ∈ P, (1 + if p ∣ q then a p else 0)
  have expand (a : ℕ → ℝ) (q : ℕ) :
      E a q = ∑ A ∈ P.powerset, if M A ∣ q then ∏ p ∈ A, a p else 0 := by
    unfold E
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl ?_
    intro A hA
    by_cases hd : M A ∣ q
    · simp only [hd, ↓reduceIte]
      refine Finset.prod_congr rfl ?_
      intro p h
      have d : p ∣ q := dvd_trans (Finset.dvd_prod_of_mem (fun i : ℕ => i) h) hd
      simp [d]
    · have hn : ¬ ∀ p ∈ A, p ∣ q := by
        intro hall
        exact hd (Finset.prod_primes_dvd q
          (fun p h => (hp p (Finset.mem_powerset.mp hA h)).prime) hall)
      push Not at hn
      obtain ⟨p, h, d⟩ := hn
      simp only [hd, ↓reduceIte]
      exact Finset.prod_eq_zero h (by simp [d])
  let c := fun p => 2 + 6 * g p
  have bound (q : ℕ) : F * (T q)^2 ≤ E c q := by
    have ht : 0 ≤ T q := by
      unfold T
      refine Finset.sum_nonneg fun A _ => ?_
      split
      · positivity
      · exact le_rfl
    have h1 : F * T q ≤ E (fun p => 2 * g p) q := by
      rw [expand]
      unfold T
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun A hA => ?_
      have hprod : 0 ≤ ∏ p ∈ A, g p :=
        Finset.prod_nonneg fun p h => hg p (Finset.mem_powerset.mp hA h)
      rw [Finset.prod_mul_distrib, Finset.prod_const]
      by_cases hd : M A ∣ q
      · simp only [hd, true_and, ↓reduceIte]
        split
        · rename_i h
          rw [mul_comm F]
          exact mul_le_mul_of_nonneg_left h.le (by positivity)
        · rw [mul_zero]
          positivity
      · simp [hd]
    have h2 : T q ≤ E (fun _ => 2) q := by
      rw [expand]
      unfold T
      refine Finset.sum_le_sum fun A _ => ?_
      rw [Finset.prod_const]
      by_cases hd : M A ∣ q
      · simp only [hd, true_and, ↓reduceIte]
        split
        · exact le_rfl
        · positivity
      · simp [hd]
    rw [sq, ← mul_assoc]
    refine (mul_le_mul h1 h2 ht ((mul_nonneg hF.le ht).trans h1)).trans_eq ?_
    unfold E
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases d : p ∣ q
    · simp only [d, ↓reduceIte, c]
      ring
    · simp [d]
  have main : F * (∑ q ∈ Finset.Icc 1 Y, w q * (T q)^2) ≤
      K * ∏ p ∈ P, (1 + (8 + 24*g p)/(p:ℝ)) := by
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ q ∈ Finset.Icc 1 Y, w q * E c q := by
        refine Finset.sum_le_sum fun q _ => ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left (bound q) (hw q)
      _ ≤ _ := by
        simp only [expand, Finset.mul_sum]
        rw [Finset.sum_comm, Finset.prod_one_add, Finset.mul_sum]
        refine Finset.sum_le_sum fun A hA => ?_
        have hc : 0 ≤ ∏ p ∈ A, c p := by
          refine Finset.prod_nonneg fun p h => ?_
          have hgp := hg p (Finset.mem_powerset.mp hA h)
          unfold c
          positivity
        calc
          _ = (∑ q ∈ Finset.Icc 1 Y, if M A ∣ q then w q else 0) *
              ∏ p ∈ A, c p := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases d : M A ∣ q
            · simp [d]
            · simp [d]
          _ ≤ _ := mul_le_mul_of_nonneg_right (hmass A hA) hc
          _ = _ := by
            have he (p : ℕ) : 8 + 24 * g p = 4 * c p := by
              unfold c
              ring
            simp only [he, Finset.prod_div_distrib, Finset.prod_mul_distrib,
              Finset.prod_const, M, Nat.cast_prod]
            ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hF, mul_comm _ F]
  exact main
