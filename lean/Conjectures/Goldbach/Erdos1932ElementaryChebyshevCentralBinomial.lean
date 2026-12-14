import Mathlib

open Finset


theorem Conjectures.Goldbach.Erdos1932ElementaryChebyshevCentralBinomial : (letI := Classical.propDecidable;
∀ (n : ℕ), 1 ≤ n →
  (∀ (p a : ℕ), Nat.Prime p → p ^ a ∣ Nat.choose (2 * n) n → p ^ a ≤ 2 * n) ∧
  ((∏ p ∈ (Finset.Ioc n (2 * n)).filter Nat.Prime, p) ∣ Nat.choose (2 * n) n) ∧
  Nat.choose (2 * n) n < 4 ^ n) := by
  classical
  letI : DecidablePred Nat.Prime := fun _ => Classical.propDecidable _
  intro n hn
  refine ⟨?_,?_,Nat.centralBinom_lt_four_pow (by omega)⟩
  · intro p a hp h
    have ha := (hp.pow_dvd_iff_le_factorization
      (Nat.choose_pos (show n ≤ 2*n by omega)).ne').mp h
    exact (Nat.pow_le_pow_right hp.pos ha).trans
      (Nat.pow_factorization_choose_le (by omega))
  · apply Finset.prod_primes_dvd
    · exact fun p hp => (Finset.mem_filter.mp hp).2.prime
    · intro p hp
      obtain ⟨hi,hp⟩ := Finset.mem_filter.mp hp
      obtain ⟨hlo,hhi⟩ := Finset.mem_Ioc.mp hi
      simpa only [two_mul] using hp.dvd_choose_add hlo hlo (by omega : p ≤ n+n)
