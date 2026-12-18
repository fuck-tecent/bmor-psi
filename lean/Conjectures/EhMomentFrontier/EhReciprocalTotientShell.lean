import Mathlib

private theorem totBound : (by
  classical
  exact ∀ q : ℕ, 0 < q →
    q ≤ (q.primeFactors.card + 1) * q.totient) := by
  intro q _
  have aux (s : Finset ℕ) (hs : ∀ p ∈ s, 2 ≤ p) :
      (∏ p ∈ s, p) ≤ (s.card + 1) * ∏ p ∈ s, (p - 1) := by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert a s h ih =>
      have ha := hs a (Finset.mem_insert_self _ _)
      have hn : a ∉ s := fun h' => lt_irrefl a (h a h')
      have hh : ∀ p ∈ s, 2 ≤ p := fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have sub : s ⊆ Finset.Ico 2 a := fun p hp => Finset.mem_Ico.mpr ⟨hh p hp, h p hp⟩
      have cs := Finset.card_le_card sub
      rw [Nat.card_Ico] at cs
      have step : a * (s.card + 1) ≤ (s.card + 1 + 1) * (a - 1) := by
        have e : a = a - 1 + 1 := by omega
        nlinarith [congrArg (fun n : ℕ => n * (s.card + 1)) e, show s.card + 1 ≤ a - 1 by omega]
      rw [Finset.prod_insert hn, Finset.prod_insert hn, Finset.card_insert_of_notMem hn]
      exact (Nat.mul_le_mul_left a (ih hh)).trans (by
        rw [← mul_assoc, ← mul_assoc]
        exact Nat.mul_le_mul_right _ step)
  have hp : ∀ p ∈ q.primeFactors, 2 ≤ p := fun _ h => (Nat.prime_of_mem_primeFactors h).two_le
  have hpos : 0 < ∏ p ∈ q.primeFactors, (p - 1) :=
    Finset.prod_pos fun p h => by have := hp p h; omega
  apply Nat.le_of_mul_le_mul_right _ hpos
  rw [← Nat.totient_mul_prod_primeFactors, mul_assoc]
  calc
    _ ≤ q.totient * ((q.primeFactors.card + 1) * ∏ p ∈ q.primeFactors, (p - 1)) :=
      Nat.mul_le_mul_left _ (aux _ hp)
    _ = _ := by ring



theorem Conjectures.EhMomentFrontier.EhReciprocalTotientShell : (by
  classical
  exact ∀ x : ℝ, 1 ≤ Real.log x →
    ∀ N : ℕ, 0 < N → (N : ℝ) ≤ x →
    (∑ q ∈ Finset.Ioc (N / 2) N, 1 / (q.totient : ℝ)) ≤ 6 * Real.log x) := by
  intro x hx N hN hNx
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hl : 0 < Real.log x := by linarith
  calc
    _ ≤ ∑ _q ∈ Finset.Ioc (N / 2) N, 6 * Real.log x / N := by
      refine Finset.sum_le_sum fun q hq => ?_
      obtain ⟨hq1,hq2⟩ := Finset.mem_Ioc.mp hq
      have hq0 : 0 < q := by omega
      have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
      have hpow : 2 ^ q.primeFactors.card ≤ q := by
        calc
          _ = ∏ _p ∈ q.primeFactors, (2 : ℕ) := by simp
          _ ≤ ∏ p ∈ q.primeFactors, p := Finset.prod_le_prod fun p hp =>
            (Nat.prime_of_mem_primeFactors hp).two_le
          _ ≤ q := Nat.le_of_dvd hq0 (Nat.prod_primeFactors_dvd q)
      have hpx : (2 : ℝ) ^ q.primeFactors.card ≤ x :=
        le_trans (by exact_mod_cast hpow.trans hq2 : (2 : ℝ) ^ q.primeFactors.card ≤ N) hNx
      have hlog := Real.log_le_log (by positivity) hpx
      rw [Real.log_pow] at hlog
      have hc : (q.primeFactors.card : ℝ) + 1 ≤ 3 * Real.log x := by
        nlinarith [mul_le_mul_of_nonneg_left
          (show (1:ℝ)/2 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
          (Nat.cast_nonneg (α := ℝ) q.primeFactors.card)]
      have he : (q : ℝ) ≤ ((q.primeFactors.card : ℝ) + 1) * q.totient := by
        exact_mod_cast totBound q hq0
      have h2 : (N : ℝ) ≤ 2 * q := by exact_mod_cast (show N ≤ 2 * q by omega)
      apply (div_le_div_iff₀ hφ hn).mpr
      linarith [mul_le_mul_of_nonneg_right hc hφ.le]
    _ = ((Finset.Ioc (N / 2) N).card : ℝ) * (6 * Real.log x / N) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (6 * Real.log x / N) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [Nat.card_Ioc]
      exact_mod_cast Nat.sub_le N (N / 2)
    _ = _ := by field_simp



