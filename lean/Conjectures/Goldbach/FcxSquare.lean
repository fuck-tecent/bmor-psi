import Mathlib

private lemma not_high_of_prime_dvd {n p : ℕ} (hp : p.Prime) (hd1 : p ∣ n) (hd3 : ¬ p ^ 3 ∣ n) :
    ¬ ∃ x a : ℕ, 0 < x ∧ 3 ≤ a ∧ x ^ a = n := by
  rintro ⟨x, a, _, ha, rfl⟩
  have hpx : p ∣ x := hp.dvd_of_dvd_pow hd1
  exact hd3 ((pow_dvd_pow p ha).trans (pow_dvd_pow_of_dvd hpx a))

theorem Conjectures.Goldbach.FcxSquare : (by
  classical
  exact
    let table : Finset (ℕ × ℕ × ℕ) := {(1, 8, 9), (32, 49, 81), (169, 343, 512), (128, 4913, 5041), (243, 14641, 14884), (410338673, 443688652450511, 443689062789184), (2827145944, 4899400744681, 4902227890625), (794537372728, 234466010672089, 235260548044817), (11688200277601, 890888060733048, 902576261010649), (1406408618241, 2399506333156, 3805914951397)}
    let high := fun n : ℕ => ∃ x a : ℕ, 0 < x ∧ 3 ≤ a ∧ x^a = n
    ∀ t ∈ table, ¬ (high t.1 ∧ high t.2.1 ∧ high t.2.2)) := by
  classical
  intro table high t ht ⟨h1, h2, h3⟩
  simp only [table, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact not_high_of_prime_dvd (p := 3) (by norm_num) (by norm_num) (by norm_num) h3
  · exact not_high_of_prime_dvd (p := 7) (by norm_num) (by norm_num) (by norm_num) h2
  · exact not_high_of_prime_dvd (p := 13) (by norm_num) (by norm_num) (by norm_num) h1
  · exact not_high_of_prime_dvd (p := 71) (by norm_num) (by norm_num) (by norm_num) h3
  · exact not_high_of_prime_dvd (p := 2) (by norm_num) (by norm_num) (by norm_num) h3
  · exact not_high_of_prime_dvd (p := 79) (by norm_num) (by norm_num) (by norm_num) h3
  · exact not_high_of_prime_dvd (p := 479) (by norm_num) (by norm_num) (by norm_num) h2
  · exact not_high_of_prime_dvd (p := 7) (by norm_num) (by norm_num) (by norm_num) h2
  · exact not_high_of_prime_dvd (p := 109) (by norm_num) (by norm_num) (by norm_num) h3
  · exact not_high_of_prime_dvd (p := 2) (by norm_num) (by norm_num) (by norm_num) h2
