import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

-- L-erdos-smooth-triples-centered-large-prime-identity
-- The large-prime decomposition follows the exact density note by lXiaoSel1.
-- https://github.com/lXiaoSel1/two-point-local-limit-notes/blob/9c4f1e249c4166af9ad739db46807ac317e93a2b/three-consecutive-smooth/exact-density/exact-square-root-triples-reduction.zh.md#L21-L34
theorem Conjectures.Erdos.SmoothTriplesCenteredLargePrimeIdentity : (by
      classical
      exact ∀ (N : ℕ), 3 ≤ N → ∀ (B : ℕ → ℝ),
        let I := Finset.Icc 2 (N - 1)
        let P := (Finset.Icc 2 N).filter (fun p : ℕ => p.Prime ∧ N < p ^ 2)
        let A := fun m : ℕ => if ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ≤ N then (1 : ℝ) else 0
        let avg := fun g : ℕ → ℝ => (∑ m ∈ I, g m) / (N : ℝ)
        let H := ∑ p ∈ P, (p : ℝ)⁻¹
        let D := ∑ p ∈ P, avg (fun m =>
          ((if p ∣ m then (1 : ℝ) else 0) - (p : ℝ)⁻¹) * B m)
        avg (fun m => (A m - (1 - Real.log 2)) * B m) =
          -D + (Real.log 2 - H) * avg B) := by
  classical
  intro N _hN B I P A avg H D
  -- Two different large prime divisors would have product greater than N.
  have indicator (m : ℕ) (hm : m ∈ I) :
      A m = 1 - ∑ p ∈ P, (if p ∣ m then (1 : ℝ) else 0) := by
    obtain ⟨hmin, hmax⟩ := Finset.mem_Icc.mp hm
    have hmpos : 0 < m := lt_of_lt_of_le (by decide : 0 < 2) hmin
    have hmN : m ≤ N := hmax.trans (Nat.sub_le N 1)
    dsimp only [A]
    by_cases small : ∀ p : ℕ, p.Prime → p ∣ m → p ^ 2 ≤ N
    · rw [ite_eq_left small]
      have zero : (∑ p ∈ P, (if p ∣ m then (1 : ℝ) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        obtain ⟨_, hpprime, hpbig⟩ := Finset.mem_filter.mp hp
        exact ite_eq_right (fun hd => hpbig.not_ge (small p hpprime hd))
      rw [zero, sub_zero]
    rw [ite_eq_right small]
    push Not at small
    obtain ⟨p, hp, hpd, hpbig⟩ := small
    have hP : p ∈ P := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.two_le, (Nat.le_of_dvd hmpos hpd).trans hmN⟩, hp, hpbig⟩
    rw [Finset.sum_eq_single_of_mem p hP, ite_eq_left hpd, sub_self]
    intro q hq hne
    refine ite_eq_right fun hqd => ?_
    obtain ⟨_, hqprime, hqbig⟩ := Finset.mem_filter.mp hq
    have coprime := (Nat.coprime_primes hp hqprime).mpr (Ne.symm hne)
    have hdvd := coprime.mul_dvd_of_dvd_of_dvd hpd hqd
    have hprod : p * q ≤ N := (Nat.le_of_dvd hmpos hdvd).trans hmN
    rcases le_total p q with h | h
    · rw [pow_two] at hpbig
      exact hpbig.not_ge ((Nat.mul_le_mul_left p h).trans hprod)
    · rw [pow_two] at hqbig
      exact hqbig.not_ge ((Nat.mul_le_mul_right q h).trans hprod)

  -- Subtract each reciprocal inside the sum and collect their contribution in H.
  have split_sum :
      (∑ m ∈ I, (A m - (1 - Real.log 2)) * B m) =
      ∑ m ∈ I, (-(∑ p ∈ P, ((if p ∣ m then (1 : ℝ) else 0) - (p : ℝ)⁻¹) * B m) +
        (Real.log 2 - H) * B m) := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [indicator m hm, ← Finset.sum_mul, Finset.sum_sub_distrib]
    dsimp only [H]
    ring
  dsimp only [D, avg]
  rw [split_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    Finset.sum_comm (s := I) (t := P), ← Finset.mul_sum]
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  ring
