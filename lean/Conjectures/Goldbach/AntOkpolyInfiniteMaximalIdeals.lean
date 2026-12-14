import Mathlib

theorem Conjectures.Goldbach.AntOkpolyInfiniteMaximalIdeals : (by
  classical
  exact ∀ (K : Type) [Field K] [NumberField K],
    ∃ M : ℕ → Ideal (NumberField.RingOfIntegers K),
      (∀ k : ℕ, (M k).IsMaximal) ∧ Function.Injective M) := by
  intro K _ _
  have hp : ∀ k : ℕ, (Nat.nth Nat.Prime k).Prime := fun k =>
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
  have key : ∀ k : ℕ, ∃ Q : Ideal (NumberField.RingOfIntegers K), Q.IsMaximal ∧
      Q.comap (algebraMap ℤ (NumberField.RingOfIntegers K)) =
        Ideal.span {((Nat.nth Nat.Prime k : ℕ) : ℤ)} := by
    intro k
    have : (Ideal.span {((Nat.nth Nat.Prime k : ℕ) : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible
        (Nat.prime_iff_prime_int.mp (hp k)).irreducible
    refine Ideal.exists_ideal_over_maximal_of_isIntegral _ ?_
    rw [(RingHom.injective_iff_ker_eq_bot _).mp
      (FaithfulSMul.algebraMap_injective ℤ (NumberField.RingOfIntegers K))]
    exact bot_le
  choose M hM hMc using key
  refine ⟨M, hM, ?_⟩
  intro j k hjk
  have h1 : Ideal.span {((Nat.nth Nat.Prime j : ℕ) : ℤ)} =
      Ideal.span {((Nat.nth Nat.Prime k : ℕ) : ℤ)} := by
    rw [← hMc j, ← hMc k, hjk]
  have h2 : ((Nat.nth Nat.Prime j : ℕ) : ℤ) ∈
      Ideal.span {((Nat.nth Nat.Prime k : ℕ) : ℤ)} := by
    rw [← h1]; exact Ideal.mem_span_singleton_self _
  rw [Ideal.mem_span_singleton, Int.natCast_dvd_natCast] at h2
  have h3 := (Nat.prime_dvd_prime_iff_eq (hp k) (hp j)).mp h2
  exact (Nat.nth_injective Nat.infinite_setOfPred_prime h3).symm
