import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APDefs

/-! Elementary counting of short congruences and common divisors in the period mean. -/

namespace TDAP.MeanSum
open Finset

theorem card_bound {A : Finset ℕ} {N : ℕ} (hA : A ⊆ Icc 1 N) :
    (A.card : ℝ) ≤ N := by
  exact_mod_cast (card_le_card hA).trans (by rw [Nat.card_Icc]; omega : (Icc 1 N).card ≤ N)

theorem residue_sum {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N) (h r : ℕ) :
    (∑ n ∈ A, if (h : ℤ) ∣ (r : ℤ) - n then (h : ℝ) else 0) ≤ (N : ℝ) + h := by
  let S := A.filter (fun n : ℕ => (h : ℤ) ∣ (r : ℤ) - n)
  have hc : S.card ≤ N / h + 1 := by
    rw [← card_range (N / h + 1)]
    refine card_le_card_of_injOn (fun n : ℕ => n / h) ?_ ?_
    · intro n hn
      apply mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (hA (mem_filter.mp hn).1)).2)
    · intro n hn m hm he
      have hn' : n % h = r % h := Nat.modEq_iff_dvd.mpr (mem_filter.mp hn).2
      have hm' : m % h = r % h := Nat.modEq_iff_dvd.mpr (mem_filter.mp hm).2
      change n / h = m / h at he
      calc
        n = h * (n / h) + n % h := (Nat.div_add_mod _ _).symm
        _ = h * (m / h) + m % h := by rw [he, hn', hm']
        _ = m := Nat.div_add_mod _ _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  change (S.card : ℝ) * h ≤ (N : ℝ) + h
  have hb : S.card * h ≤ N + h := by
    refine (Nat.mul_le_mul_right h hc).trans ?_
    rw [Nat.add_mul, one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self N h) _
  exact_mod_cast hb

theorem multiples_sum {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    {e : ℕ} (he : 0 < e) :
    (∑ n ∈ A with e ∣ n, (e : ℝ)) ≤ N := by
  have hc : (A.filter fun n => e ∣ n).card ≤ N / e := by
    have ht : (Icc 1 (N / e)).card = N / e := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    refine le_trans (card_le_card_of_injOn (fun n : ℕ => n / e) ?_ ?_) ht.le
    · intro n hn
      obtain ⟨hn', hd⟩ := mem_filter.mp hn
      obtain ⟨h1, h2⟩ := mem_Icc.mp (hA hn')
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hd) he, Nat.div_le_div_right h2⟩
    · intro n hn m hm heq
      change n / e = m / e at heq
      exact (Nat.div_mul_cancel (mem_filter.mp hn).2).symm.trans
        ((congrArg (fun t => t * e) heq).trans (Nat.div_mul_cancel (mem_filter.mp hm).2))
  rw [sum_const, nsmul_eq_mul]
  exact_mod_cast (Nat.mul_le_mul_right e hc).trans (Nat.div_mul_le_self N e)

theorem common_sum {N q : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (hq : 0 < q) (z : ℕ) :
    (∑ n ∈ A, ∑ e ∈ (q.gcd n).divisors with z < e, (e : ℝ)) ≤
      (q.divisors.card : ℝ) * N := by
  calc
    _ ≤ ∑ n ∈ A, ∑ e ∈ q.divisors with e ∣ n, (e : ℝ) := by
      refine sum_le_sum fun n _ => sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)
      intro e he
      obtain ⟨hl, hr⟩ := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_divisors (mem_filter.mp he).1)
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hl, hq.ne'⟩, hr⟩
    _ = ∑ e ∈ q.divisors, ∑ n ∈ A with e ∣ n, (e : ℝ) := by
      simp only [sum_filter]
      rw [sum_comm]
    _ ≤ ∑ _e ∈ q.divisors, (N : ℝ) :=
      sum_le_sum fun _ he => multiples_sum hA (Nat.pos_of_mem_divisors he)
    _ = _ := by rw [sum_const, nsmul_eq_mul]

theorem relation_sum {N : ℕ} {A B : Finset ℕ} (hA : A ⊆ Icc 1 N)
    (hB : B ⊆ Icc 1 N) {e : ℕ} (he : 0 < e) :
    (∑ n₁ ∈ A, ∑ n₂ ∈ B, ∑ h ∈ e.divisors,
      if (h : ℤ) ∣ (n₁ : ℤ) - n₂ then (h : ℝ) else 0) ≤
      (N : ℝ) * (e.divisors.card * ((N : ℝ) + e)) := by
  calc
    _ ≤ ∑ _n₁ ∈ A, ∑ _h ∈ e.divisors, ((N : ℝ) + e) := by
      refine sum_le_sum fun n₁ _ => ?_
      rw [sum_comm]
      refine sum_le_sum fun h hh => (residue_sum hB h n₁).trans ?_
      exact add_le_add_right (by exact_mod_cast Nat.le_of_dvd he (Nat.dvd_of_mem_divisors hh)) _
    _ ≤ _ := by
      rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (card_bound hA) (by positivity)

end TDAP.MeanSum
