import Mathlib

open Finset
namespace Z03

private def f (p : ℕ) : ℚ := 1 - (p : ℚ)⁻¹

private lemma mono {a b : ℕ} (ha : 0 < a) (h : a ≤ b) : f a ≤ f b :=
  by
    unfold f
    exact sub_le_sub_left (by
      rw [← one_div, ← one_div]
      apply one_div_le_one_div_of_le <;> exact_mod_cast ‹_›) _

private lemma pos (p : ℕ) (h : 0 < p) : 0 ≤ f p :=
  calc
    0 = f 1 := by norm_num [f]
    _ ≤ f p := mono (by decide) h

private lemma compare (S T : Finset ℕ) (m : ℕ) (hm : 0 < m)
    (ht : ∀ p ∈ T, 0 < p ∧ p ≤ m)
    (hs : ∀ p ∈ S, p < m → p ∈ T) (hc : S.card ≤ T.card) :
    ∏ p ∈ T, f p ≤ ∏ p ∈ S, f p := by
  have hd : (S \ T).card ≤ (T \ S).card := by
    have := card_sdiff_add_card_inter S T
    have hh := card_sdiff_add_card_inter T S
    rw [inter_comm] at hh
    omega
  have hx : ∏ p ∈ T \ S, f p ≤ ∏ p ∈ S \ T, f p := by
    calc
      _ ≤ ∏ _p ∈ T \ S, f m := by
        apply prod_le_prod₀
        · exact fun p hp => pos p (ht p (mem_sdiff.mp hp).1).1
        · intro p hp
          obtain ⟨h1,h2⟩ := ht p (mem_sdiff.mp hp).1
          exact mono h1 h2
      _ ≤ ∏ _p ∈ S \ T, f m := by
        rw [prod_const,prod_const]
        exact pow_le_pow_of_le_one (pos _ hm) (by unfold f; simp) hd
      _ ≤ _ := by
        apply prod_le_prod₀ (fun _ _ => pos _ hm)
        intro p hp
        obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
        exact mono hm (le_of_not_gt fun h => hn (hs p hp h))
  have h := mul_le_mul_of_nonneg_left hx (show 0 ≤ ∏ p ∈ T ∩ S, f p from
    prod_nonneg fun p hp => pos _ (ht p (mem_inter.mp hp).1).1)
  rw [prod_inter_mul_prod_sdiff,inter_comm,prod_inter_mul_prod_sdiff] at h
  exact h

private lemma example_eleven :
    ∃ R : ℕ, (1 < R ∧ Odd R ∧ Squarefree R ∧ (¬ 3 ∣ R) ∧ Nat.Coprime R R.totient ∧
      2 * R.totient < R) ∧ R.primeFactors.card = 11 := by
  let U : Finset ℕ := {5,7,13,17,19,23,37,59,67,73,83}
  let R := ∏ p ∈ U, p
  have hp : ∀ p ∈ U, Nat.Prime p := by decide
  have he : R.primeFactors = U := Nat.primeFactors_prod hp
  have hpos : 1 < R := by decide
  have hsq := Nat.squarefree_prod_primeFactors R
  rw [he] at hsq
  have hφ : R.totient = ∏ p ∈ U, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,he,Nat.div_self (by omega : 0 < R),one_mul]
  refine ⟨R,⟨hpos,?_,hsq,?_,?_,?_⟩,?_⟩
  · rw [Nat.odd_iff]; decide
  · decide
  · rw [hφ]; decide
  · rw [hφ]; decide
  · rw [he]; decide

set_option maxHeartbeats 800000 in
private lemma table0 :
    (∀ p ∈ range 41, 5 ≤ p → Nat.Prime p → p ≠ 5 →
      p ∈ ({7,11,13,17,19,23,29,31,37,41} : Finset ℕ)) ∧
    (1:ℚ)/2 ≤ ∏ p ∈ ({7,11,13,17,19,23,29,31,37,41} : Finset ℕ), f p := by
  constructor
  · decide +kernel
  · norm_num [f,Finset.prod_insert]

set_option maxHeartbeats 800000 in
private lemma table1 :
    (∀ p ∈ range 53, 5 ≤ p → Nat.Prime p → p ≠ 7 →
      ¬ 5 ∣ p-1 → p ∈ ({5,13,17,19,23,29,37,43,47,53} : Finset ℕ)) ∧
    (1:ℚ)/2 ≤ ∏ p ∈ ({5,13,17,19,23,29,37,43,47,53} : Finset ℕ), f p := by
  constructor
  · decide +kernel
  · norm_num [f,Finset.prod_insert]

set_option maxHeartbeats 800000 in
private lemma table2 :
    (∀ p ∈ range 67, 5 ≤ p → Nat.Prime p → p ≠ 13 →
      ¬ 5 ∣ p-1 → ¬ 7 ∣ p-1 → p ∈ ({5,7,17,19,23,37,47,53,59,67} : Finset ℕ)) ∧
    (1:ℚ)/2 ≤ ∏ p ∈ ({5,7,17,19,23,37,47,53,59,67} : Finset ℕ), f p := by
  constructor
  · decide +kernel
  · norm_num [f,Finset.prod_insert]

set_option maxHeartbeats 800000 in
private lemma table3 :
    (∀ p ∈ range 73, 5 ≤ p → Nat.Prime p → p ≠ 23 →
      ¬ 5 ∣ p-1 → ¬ 7 ∣ p-1 → ¬ 13 ∣ p-1 → p ∈ ({5,7,13,17,19,37,47,59,67,73} : Finset ℕ)) ∧
    (1:ℚ)/2 ≤ ∏ p ∈ ({5,7,13,17,19,37,47,59,67,73} : Finset ℕ), f p := by
  constructor
  · decide +kernel
  · norm_num [f,Finset.prod_insert]

set_option maxHeartbeats 800000 in
private lemma table4 :
    (∀ p ∈ range 73, 5 ≤ p → Nat.Prime p →
      ¬ 5 ∣ p-1 → ¬ 7 ∣ p-1 → ¬ 13 ∣ p-1 → ¬ 23 ∣ p-1 → p ∈ ({5,7,13,17,19,23,37,59,67,73} : Finset ℕ)) ∧
    (1:ℚ)/2 ≤ ∏ p ∈ ({5,7,13,17,19,23,37,59,67,73} : Finset ℕ), f p := by
  constructor
  · decide +kernel
  · norm_num [f,Finset.prod_insert]

set_option maxHeartbeats 800000 in
/-- In a coprime prime support, a prime q rules out all primes 1 modulo q.
    The ten smallest remaining candidates minimize the Euler product. -/
private lemma lower (R : ℕ) (ho : Odd R) (h3 : ¬ 3 ∣ R)
    (hco : Nat.Coprime R R.totient) (hc : R.primeFactors.card ≤ 10) :
    (1:ℚ)/2 ≤ ∏ p ∈ R.primeFactors, f p := by
  have small (p : ℕ) (hp : p ∈ R.primeFactors) : 5 ≤ p := by
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
    have h2 : p ≠ 2 := by
      rintro rfl
      exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr hd)
    have hne : p ≠ 3 := fun he => h3 (he ▸ hd)
    have h4 : p ≠ 4 := fun he => (by decide : ¬Nat.Prime 4) (he ▸ hpr)
    have := hpr.two_le
    omega
  have excl {q p : ℕ} (hq : q ∈ R.primeFactors) (hp : p ∈ R.primeFactors) :
      ¬ q ∣ p - 1 := by
    intro h
    have hg := Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)
    rw [Nat.totient_prime (Nat.prime_of_mem_primeFactors hp)] at hg
    exact (Nat.prime_of_mem_primeFactors hq).ne_one
      ((hco.of_dvd_left (Nat.dvd_of_mem_primeFactors hq)).eq_one_of_dvd (h.trans hg))
  by_cases h5 : 5 ∉ R.primeFactors
  · refine table0.2.trans (compare R.primeFactors
      ({7,11,13,17,19,23,29,31,37,41} : Finset ℕ) 41 (by decide)
      (by decide +kernel) ?_ (hc.trans (by decide)))
    intro p hp hm
    exact table0.1 p (mem_range.mpr hm) (small p hp) (Nat.prime_of_mem_primeFactors hp)
      (fun he => h5 (he ▸ hp))
  replace h5 : 5 ∈ R.primeFactors := not_not.mp h5
  by_cases h7 : 7 ∉ R.primeFactors
  · refine table1.2.trans (compare R.primeFactors
      ({5,13,17,19,23,29,37,43,47,53} : Finset ℕ) 53 (by decide)
      (by decide +kernel) ?_ (hc.trans (by decide)))
    intro p hp hm
    exact table1.1 p (mem_range.mpr hm) (small p hp) (Nat.prime_of_mem_primeFactors hp)
      (fun he => h7 (he ▸ hp))
      (excl h5 hp)
  replace h7 : 7 ∈ R.primeFactors := not_not.mp h7
  by_cases h13 : 13 ∉ R.primeFactors
  · refine table2.2.trans (compare R.primeFactors
      ({5,7,17,19,23,37,47,53,59,67} : Finset ℕ) 67 (by decide)
      (by decide +kernel) ?_ (hc.trans (by decide)))
    intro p hp hm
    exact table2.1 p (mem_range.mpr hm) (small p hp) (Nat.prime_of_mem_primeFactors hp)
      (fun he => h13 (he ▸ hp))
      (excl h5 hp) (excl h7 hp)
  replace h13 : 13 ∈ R.primeFactors := not_not.mp h13
  by_cases h23 : 23 ∉ R.primeFactors
  · refine table3.2.trans (compare R.primeFactors
      ({5,7,13,17,19,37,47,59,67,73} : Finset ℕ) 73 (by decide)
      (by decide +kernel) ?_ (hc.trans (by decide)))
    intro p hp hm
    exact table3.1 p (mem_range.mpr hm) (small p hp) (Nat.prime_of_mem_primeFactors hp)
      (fun he => h23 (he ▸ hp))
      (excl h5 hp) (excl h7 hp) (excl h13 hp)
  replace h23 : 23 ∈ R.primeFactors := not_not.mp h23
  refine table4.2.trans (compare R.primeFactors
    ({5,7,13,17,19,23,37,59,67,73} : Finset ℕ) 73 (by decide)
    (by decide +kernel) ?_ (hc.trans (by decide)))
  intro p hp hm
  exact table4.1 p (mem_range.mpr hm) (small p hp) (Nat.prime_of_mem_primeFactors hp)
    (excl h5 hp) (excl h7 hp) (excl h13 hp) (excl h23 hp)

end Z03

theorem Conjectures.OddPerfect.ZelinskyZ03 : (open scoped Classical in
let ok := fun R : ℕ => 1 < R ∧ Odd R ∧ Squarefree R ∧
 (¬ 3 ∣ R) ∧ Nat.Coprime R R.totient ∧ 2*R.totient < R
(∀ R, ok R → 11 ≤ R.primeFactors.card) ∧
∃ R, ok R ∧ R.primeFactors.card = 11) := by
  constructor
  · rintro R ⟨hr,ho,_,h3,hco,hφ⟩
    by_contra! h
    have he := Z03.lower R ho h3 hco (by omega)
    have hh : (2:ℚ) * R.totient < (R:ℚ) := by exact_mod_cast hφ
    rw [Nat.totient_eq_mul_prod_factors] at hh
    unfold Z03.f at he
    have hr' : 0 < (R:ℚ) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left he hr'.le]
  · exact Z03.example_eleven
