import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.Core

open Finset
namespace Slim

/-- The squarefree product of primes up to the cutoff that divide the argument. -/
def smallPart (y u : ℕ) : ℕ :=
  ∏ p ∈ (Nat.primesLE y).filter (fun p => p ∣ u), p

theorem primeFactors_smallPart (y u : ℕ) :
    (smallPart y u).primeFactors = (Nat.primesLE y).filter (fun p => p ∣ u) :=
  Nat.primeFactors_prod fun _ hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2

theorem smallPart_sq (y u : ℕ) : Squarefree (smallPart y u) := by
  have hs := Nat.squarefree_prod_primeFactors (smallPart y u)
  rw [primeFactors_smallPart] at hs
  exact hs

theorem smallPart_pos (y u : ℕ) : 0 < smallPart y u :=
  Nat.pos_of_ne_zero (smallPart_sq y u).ne_zero

theorem smallPart_dvd (y u : ℕ) : smallPart y u ∣ u := by
  by_cases hu : u = 0
  · rw [hu]
    exact dvd_zero _
  refine dvd_trans (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) ?_) (Nat.prod_primeFactors_dvd u)
  intro p hp
  obtain ⟨hp, hpu⟩ := mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hp).2, hpu, hu⟩

theorem smallPart_cardFactors (y u : ℕ) :
    ArithmeticFunction.cardFactors (smallPart y u) =
      ((Nat.primesLE y).filter (fun p => p ∣ u)).card := by
  rw [← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree
      (smallPart_pos y u).ne').mpr (smallPart_sq y u),
    ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors, primeFactors_smallPart]

end Slim
