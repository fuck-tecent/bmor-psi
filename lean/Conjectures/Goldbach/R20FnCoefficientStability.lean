import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

private lemma coeff_finset_sum {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → Polynomial ℤ) (m : ℕ) :
    (∑ a ∈ s, f a).coeff m = ∑ a ∈ s, (f a).coeff m := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

theorem Conjectures.Goldbach.R20FnCoefficientStability : (by
    classical
    exact ∀ (N m : ℕ), 0 < m → m < N → (∑ k ∈ Finset.range N,
        (∑ n ∈ Finset.Icc 1 (N - 1),
          Polynomial.C (if n.Prime ∧ Odd n then (1 : ℤ) else 0) *
            (Polynomial.X : Polynomial ℤ) ^ (k * n)) ^ 2).coeff m =
      ∑ d ∈ m.divisors, (((Finset.Icc 3 d).filter (fun p => p.Prime ∧ Odd p) ×ˢ (Finset.Icc 3 d).filter (fun p => p.Prime ∧ Odd p)).filter
          (fun pq => pq.1 + pq.2 = d)).card) := by
  classical
  intro N m hm0 hmN
  set S : Finset ℕ := (Finset.Icc 1 (N - 1)).filter (fun n => n.Prime ∧ Odd n)
  have hinner : ∀ k : ℕ,
      (∑ n ∈ Finset.Icc 1 (N - 1),
        Polynomial.C (if n.Prime ∧ Odd n then (1 : ℤ) else 0) *
          (Polynomial.X : Polynomial ℤ) ^ (k * n)) =
      ∑ n ∈ S, (Polynomial.X : Polynomial ℤ) ^ (k * n) := by
    intro k
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    split_ifs <;> simp
  have hlhs1 :
      (∑ k ∈ Finset.range N,
        (∑ n ∈ Finset.Icc 1 (N - 1),
          Polynomial.C (if n.Prime ∧ Odd n then (1 : ℤ) else 0) *
            (Polynomial.X : Polynomial ℤ) ^ (k * n)) ^ 2).coeff m =
      ∑ k ∈ Finset.range N, ∑ p ∈ S, ∑ q ∈ S,
        if k * (p + q) = m then (1 : ℤ) else 0 := by
    rw [coeff_finset_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hinner k, sq, Finset.sum_mul, coeff_finset_sum]
    refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Finset.mul_sum, coeff_finset_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [← pow_add, ← mul_add, Polynomial.coeff_X_pow]
    by_cases h : k * (p + q) = m
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hlhs1, Finset.sum_comm]
  have hlhs2 :
      (∑ p ∈ S, ∑ k ∈ Finset.range N, ∑ q ∈ S, if k * (p + q) = m then (1 : ℤ) else 0) =
      ∑ p ∈ S, ∑ q ∈ S, ∑ k ∈ Finset.range N, if k * (p + q) = m then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    exact Finset.sum_comm
  rw [hlhs2]
  have hinnerK : ∀ p ∈ S, ∀ q ∈ S,
      (∑ k ∈ Finset.range N, if k * (p + q) = m then (1 : ℤ) else 0) =
      if (p + q) ∈ m.divisors then (1 : ℤ) else 0 := by
    intro p hp q hq
    have hp1 : 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hpq_pos : 0 < p + q := by omega
    by_cases hdiv : p + q ∈ m.divisors
    · simp only [hdiv, ite_true]
      have hdvd : (p + q) ∣ m := (Nat.mem_divisors.mp hdiv).1
      rcases hdvd with ⟨k0, hk0⟩
      have hk0_lt : k0 < N := by
        have hle : k0 ≤ (p + q) * k0 := Nat.le_mul_of_pos_left k0 hpq_pos
        omega
      rw [Finset.sum_eq_single k0]
      · have heq : k0 * (p + q) = m := by rw [mul_comm, ← hk0]
        simp [heq]
      · intro k _ hkne
        have hne : k * (p + q) ≠ m := by
          intro heq
          apply hkne
          have : k * (p + q) = k0 * (p + q) := by rw [heq, hk0, mul_comm]
          exact Nat.eq_of_mul_eq_mul_right hpq_pos this
        simp [hne]
      · intro h; exact (h (Finset.mem_range.mpr hk0_lt)).elim
    · simp only [hdiv, ite_false]
      refine Finset.sum_eq_zero (fun k _ => ?_)
      have hne : k * (p + q) ≠ m := by
        intro heq
        apply hdiv
        exact Nat.mem_divisors.mpr ⟨⟨k, by rw [← heq, mul_comm]⟩, by omega⟩
      simp [hne]
  have hlhs3 :
      (∑ p ∈ S, ∑ q ∈ S, ∑ k ∈ Finset.range N, if k * (p + q) = m then (1 : ℤ) else 0) =
      ∑ p ∈ S, ∑ q ∈ S, ∑ d ∈ m.divisors, if p + q = d then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl (fun p hp => ?_)
    refine Finset.sum_congr rfl (fun q hq => ?_)
    rw [hinnerK p hp q hq]
    by_cases hmem : p + q ∈ m.divisors
    · simp only [hmem, ite_true]
      rw [Finset.sum_eq_single (p + q)]
      · simp
      · intro d _ hd; simp [Ne.symm hd]
      · intro h; exact (h hmem).elim
    · simp only [hmem, ite_false]
      refine (Finset.sum_eq_zero (fun d hd => ?_)).symm
      have hne : p + q ≠ d := fun h => hmem (h ▸ hd)
      simp [hne]
  rw [hlhs3]
  have hswap1 :
      (∑ p ∈ S, ∑ q ∈ S, ∑ d ∈ m.divisors, if p + q = d then (1 : ℤ) else 0) =
      ∑ p ∈ S, ∑ d ∈ m.divisors, ∑ q ∈ S, if p + q = d then (1 : ℤ) else 0 := by
    refine Finset.sum_congr rfl (fun p _ => ?_)
    exact Finset.sum_comm
  rw [hswap1, Finset.sum_comm]
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd_le_m : d ≤ m := Nat.le_of_dvd hm0 (Nat.mem_divisors.mp hd).1
  have hset :
      ((S ×ˢ S).filter (fun pq => pq.1 + pq.2 = d)) =
      (((Finset.Icc 3 d).filter (fun p => p.Prime ∧ Odd p) ×ˢ
        (Finset.Icc 3 d).filter (fun p => p.Prime ∧ Odd p)).filter
          (fun pq => pq.1 + pq.2 = d)) := by
    ext ⟨p, q⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, S]
    constructor
    · rintro ⟨⟨⟨⟨_, _⟩, hp, hpo⟩, ⟨⟨_, _⟩, hq, hqo⟩⟩, hpq⟩
      have hp3 : 3 ≤ p := by
        have h2 := hp.two_le
        rcases hpo with ⟨a, rfl⟩
        omega
      have hq3 : 3 ≤ q := by
        have h2 := hq.two_le
        rcases hqo with ⟨b, rfl⟩
        omega
      exact ⟨⟨⟨⟨hp3, by omega⟩, hp, hpo⟩, ⟨⟨hq3, by omega⟩, hq, hqo⟩⟩, hpq⟩
    · rintro ⟨⟨⟨⟨hp3, hpd⟩, hp, hpo⟩, ⟨⟨hq3, hqd⟩, hq, hqo⟩⟩, hpq⟩
      exact ⟨⟨⟨⟨by omega, by omega⟩, hp, hpo⟩, ⟨⟨by omega, by omega⟩, hq, hqo⟩⟩, hpq⟩
  rw [← Finset.sum_product', ← Finset.sum_filter, hset, Finset.sum_const, nsmul_eq_mul, mul_one]
