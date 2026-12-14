import Mathlib
import Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions

namespace Stormer1897

/-- A positive integer whose prime factors lie in `S` is a divisor of `(∏ S)^2` times a cube. -/
theorem cube_decomp (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    ∀ m : ℕ, 0 < m → (∀ p : ℕ, Nat.Prime p → p ∣ m → p ∈ S) →
      ∃ d w : ℕ, d ∣ (∏ p ∈ S, p) ^ 2 ∧ m = d * w ^ 3 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hsm
    by_cases h : ∃ p : ℕ, Nat.Prime p ∧ p ^ 3 ∣ m
    · obtain ⟨p, hp, k, hk⟩ := h
      have hk0 : 0 < k := by
        rcases Nat.eq_zero_or_pos k with h0 | h0
        · subst h0; simp at hk; omega
        · exact h0
      have hp3 : 1 < p ^ 3 := Nat.one_lt_pow (by norm_num) hp.one_lt
      have hklt : k < m := by
        rw [hk]; nlinarith
      obtain ⟨d, w, hd, hw⟩ := ih k hklt hk0
        (fun q hq hqk => hsm q hq (hk ▸ Dvd.dvd.mul_left hqk _))
      exact ⟨d, p * w, hd, by rw [hk, hw]; ring⟩
    · refine ⟨m, 1, ?_, by simp⟩
      push Not at h
      have hP0 : (∏ p ∈ S, p) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).ne_zero)
      rw [← Nat.factorization_le_iff_dvd hm.ne' (pow_ne_zero 2 hP0)]
      intro q
      by_cases hq : q.Prime
      · by_cases hqm : q ∣ m
        · have hqS := hsm q hq hqm
          have h1 : m.factorization q ≤ 2 := by
            by_contra hc
            push Not at hc
            exact h q hq ((hq.pow_dvd_iff_le_factorization hm.ne').mpr hc)
          have h2 : 1 ≤ (∏ p ∈ S, p).factorization q :=
            (hq.dvd_iff_one_le_factorization hP0).mp (Finset.dvd_prod_of_mem _ hqS)
          rw [Nat.factorization_pow]
          simp only [Finsupp.smul_apply, smul_eq_mul]
          omega
        · rw [Nat.factorization_eq_zero_of_not_dvd hqm]; exact Nat.zero_le _
      · rw [Nat.factorization_eq_zero_of_not_prime m hq]; exact Nat.zero_le _

/-- Størmer finiteness from finiteness of integer points on Mordell curves. -/
theorem main
    (hM : ∀ k : ℤ, k ≠ 0 → Set.Finite {xy : ℤ × ℤ | xy.2 ^ 2 = xy.1 ^ 3 + k})
    (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Set.Finite {n : ℕ | 0 < n ∧ ∀ p : ℕ, Nat.Prime p → p ∣ n * (n + 1) → p ∈ S} := by
  classical
  set P : ℕ := ∏ p ∈ S, p with hPdef
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).ne_zero)
  let D : Finset ℕ := (P ^ 2).divisors
  let A : ℕ → Set (ℤ × ℤ) := fun d => {xy : ℤ × ℤ | xy.2 ^ 2 = xy.1 ^ 3 + 16 * (d : ℤ) ^ 2}
  let f : ℕ → ℤ × ℤ → ℕ := fun d xy => ((xy.2 / (4 * (d : ℤ)) - 1) / 2).toNat
  have hfin : Set.Finite (⋃ d ∈ (D : Set ℕ), f d '' A d) := by
    refine Set.Finite.biUnion D.finite_toSet (fun d hd => Set.Finite.image _ ?_)
    have hd0 : d ≠ 0 := by
      intro h0
      have : d ∈ D := hd
      rw [Nat.mem_divisors] at this
      exact absurd (h0 ▸ this.1) (by simpa using pow_ne_zero 2 hP0)
    have hk : (16 * (d : ℤ) ^ 2) ≠ 0 := by
      have : (d : ℤ) ≠ 0 := by exact_mod_cast hd0
      positivity
    exact hM _ hk
  refine hfin.subset ?_
  intro n hn
  obtain ⟨hn0, hsm⟩ := hn
  obtain ⟨d, w, hd, hw⟩ := cube_decomp S hS (n * (n + 1)) (by positivity) hsm
  have hdD : d ∈ D := Nat.mem_divisors.mpr ⟨hd, pow_ne_zero 2 hP0⟩
  have hd0 : d ≠ 0 := by
    rintro rfl
    simp at hw
    omega
  have hdz : (4 * (d : ℤ)) ≠ 0 := by
    have : (d : ℤ) ≠ 0 := by exact_mod_cast hd0
    positivity
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
  refine ⟨d, hdD, (4 * (d : ℤ) * (w : ℤ), 4 * (d : ℤ) * (2 * (n : ℤ) + 1)), ?_, ?_⟩
  · show (4 * (d : ℤ) * (2 * (n : ℤ) + 1)) ^ 2 = (4 * (d : ℤ) * (w : ℤ)) ^ 3 + 16 * (d : ℤ) ^ 2
    have hwz : (n : ℤ) * ((n : ℤ) + 1) = (d : ℤ) * (w : ℤ) ^ 3 := by exact_mod_cast hw
    linear_combination (64 * (d : ℤ) ^ 2) * hwz
  · show ((4 * (d : ℤ) * (2 * (n : ℤ) + 1) / (4 * (d : ℤ)) - 1) / 2).toNat = n
    rw [Int.mul_ediv_cancel_left _ hdz]
    have : (2 * (n : ℤ) + 1 - 1) / 2 = (n : ℤ) := by omega
    rw [this]
    simp

end Stormer1897

theorem Conjectures.Goldbach.Stormer1897ConsecutiveSmoothIntegersFiniteness : (letI := Classical.propDecidable;
∀ (S : Finset ℕ), (∀ p ∈ S, Nat.Prime p) →
  Set.Finite {n : ℕ | 0 < n ∧ ∀ p : ℕ, Nat.Prime p → p ∣ n * (n + 1) → p ∈ S}) := by
  intro S hS
  exact Stormer1897.main Conjectures.Goldbach.Siegel1929MordellEquationFinitelyManySolutions S hS
