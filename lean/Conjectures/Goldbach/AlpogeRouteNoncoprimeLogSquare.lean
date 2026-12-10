import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Ring

open ArithmeticFunction Finset

private theorem nc_base {p a : ℕ} (hp : p.Prime) (ha : vonMangoldt a ≠ 0)
    (hd : p ∣ a) : ∃ k : ℕ, p ^ k = a := by
  obtain ⟨q, k, hq, _, he⟩ := (isPrimePow_nat_iff a).mp (vonMangoldt_ne_zero_iff.mp ha)
  rw [← he] at hd
  have heq := (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow hd)
  exact ⟨k, by rw [heq, he]⟩

theorem Conjectures.Goldbach.AlpogeRouteNoncoprimeLogSquare : (∀ N : ℕ, 2 ≤ N →
  (∑ m ∈ (Finset.range (N+1)).filter (fun m => ¬ (N-m).Coprime N),
    (ArithmeticFunction.vonMangoldt m : ℝ) * ArithmeticFunction.vonMangoldt (N-m)) ≤
  2 * (Real.log (N : ℝ)) ^ 2) := by
  intro N hN
  have hn : N ≠ 0 := by omega
  let f : ℕ → ℝ := fun d => if d ∈ N.divisors then vonMangoldt d else 0
  have hf (d : ℕ) : 0 ≤ f d := by
    unfold f
    split
    · exact vonMangoldt_nonneg
    · exact le_rfl
  have hL : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ N by omega))
  have hs : ∑ d ∈ range (N + 1), f d = Real.log (N : ℝ) := by
    unfold f
    rw [← sum_filter]
    have hset : (range (N + 1)).filter (fun d => d ∈ N.divisors) = N.divisors := by
      ext d
      rw [mem_filter, mem_range]
      exact ⟨And.right, fun hd => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1), hd⟩⟩
    rw [hset, vonMangoldt_sum]
  have hbound {a : ℕ} (ha : a ≤ N) (ha' : vonMangoldt a ≠ 0) :
      vonMangoldt a ≤ Real.log (N : ℝ) := by
    have hpos : 0 < a := Nat.pos_of_ne_zero (by intro h; subst a; simp at ha')
    exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast ha))
  calc
    _ ≤ ∑ m ∈ (range (N + 1)).filter (fun m => ¬ (N-m).Coprime N),
          (f m + f (N-m)) * Real.log (N : ℝ) := by
      apply sum_le_sum
      intro m hm
      obtain ⟨hm, hc⟩ := mem_filter.mp hm
      have hmN : m ≤ N := Nat.le_of_lt_succ (mem_range.mp hm)
      have hnn := mul_nonneg (add_nonneg (hf m) (hf (N-m))) hL
      by_cases h₁ : vonMangoldt m = 0
      · rw [h₁, zero_mul]
        exact hnn
      by_cases h₂ : vonMangoldt (N-m) = 0
      · rw [h₂, mul_zero]
        exact hnn
      obtain ⟨p, hp, hd, hn'⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
      have hpm : p ∣ m := by
        simpa [Nat.sub_sub_self hmN] using Nat.dvd_sub hn' hd
      obtain ⟨i, hi⟩ := nc_base hp h₁ hpm
      obtain ⟨j, hj⟩ := nc_base hp h₂ hd
      rcases le_total i j with hij | hji
      · have hd₁ : m ∣ N - m := by rw [← hj, ← hi]; exact pow_dvd_pow p hij
        have hmem : m ∈ N.divisors := Nat.mem_divisors.mpr
          ⟨by simpa [Nat.add_sub_of_le hmN] using Nat.dvd_add (dvd_refl m) hd₁, hn⟩
        have hfm : vonMangoldt m ≤ f m + f (N-m) := by
          exact (show vonMangoldt m = f m by unfold f; rw [ite_eq_left hmem]).le.trans (le_add_of_nonneg_right (hf _))
        exact mul_le_mul hfm (hbound (Nat.sub_le _ _) h₂) vonMangoldt_nonneg
          (add_nonneg (hf _) (hf _))
      · have hd₂ : N - m ∣ m := by rw [← hj, ← hi]; exact pow_dvd_pow p hji
        have hmem : N - m ∈ N.divisors := Nat.mem_divisors.mpr
          ⟨by simpa [Nat.add_sub_of_le hmN] using Nat.dvd_add hd₂ (dvd_refl (N-m)), hn⟩
        have hfm : vonMangoldt (N-m) ≤ f m + f (N-m) := by
          exact (show vonMangoldt (N-m) = f (N-m) by unfold f; rw [ite_eq_left hmem]).le.trans
            (le_add_of_nonneg_left (hf _))
        rw [mul_comm (vonMangoldt m)]
        exact mul_le_mul hfm (hbound hmN h₁) vonMangoldt_nonneg (add_nonneg (hf _) (hf _))
    _ ≤ ∑ m ∈ range (N + 1), (f m + f (N-m)) * Real.log (N : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        (fun m _ _ => mul_nonneg (add_nonneg (hf m) (hf (N-m))) hL)
    _ = _ := by
      have hr : ∑ m ∈ range (N + 1), f (N-m) = Real.log (N : ℝ) := by
        simpa only [Nat.add_sub_cancel] using (sum_range_reflect f (N + 1)).trans hs
      rw [← sum_mul, sum_add_distrib, hs, hr]
      ring
