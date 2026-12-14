import Conjectures.Goldbach.LiouvilleMovingIntervalPrimeEnergy.Masks
import Conjectures.Goldbach.LiouvilleMovingIntervalPrimeEnergy.Fourier
import Conjectures.Goldbach.LiouvilleMovingIntervalPrimeEnergy.Grid
import Conjectures.Goldbach.LiouvilleMovingIntervalPrimeEnergy.Rate

namespace MovingPrime
open Finset Filter

theorem transfer (C x₀ : ℝ) (hc : 0 < C)
    (bound : ∀ x α : ℝ, x₀ ≤ x →
      ‖∑ m ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.liouville m:ℝ):ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((m:ℝ)*α:ℝ):ℂ))‖ ≤
        C*x^(3/4:ℝ)*Real.log x^(3/4:ℝ)) : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∀ a : ℕ → ℂ, (∀ p : ℕ, Nat.Prime p → ‖a p‖ ≤ 1) →
      ∀ l h : ℕ → ℕ,
      let S := fun n : ℕ =>
        ∑ p ∈ (Finset.Ioc (X/2) X).filter (fun p => Nat.Prime p ∧
            l n < p ∧ p ≤ h n ∧ p < n ∧ n-p ≤ X),
          a p * (-1 : ℂ)^(n-p).primeFactorsList.length
      Real.log (X : ℝ)^2 * (∑ n ∈ Finset.Icc 1 (2*X), ‖S n‖^2) ≤ ε * (X : ℝ)^3) := by
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((rate C ε hc he).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop x₀)))
  refine ⟨N,?_⟩
  intro X hX a ha l h
  obtain ⟨⟨K,M,hm,hk,hr⟩,hx⟩ := hN X hX
  let B : ℝ := C*(X:ℝ)^(3/4:ℝ)*Real.log (X:ℝ)^(3/4:ℝ)
  have hg (α : ℝ) : ‖∑ m ∈ Icc 1 X, wave m *
      Complex.exp (2 * Real.pi * Complex.I * (((m:ℝ)*α:ℝ):ℂ))‖ ≤ B := by
    have u := bound X α hx
    rw [Nat.floor_natCast] at u
    refine le_trans (le_of_eq (congrArg (fun z : ℂ => ‖z‖) (sum_congr rfl ?_))) u
    intro m hm
    rw [wave_eq _ (Nat.ne_of_gt (mem_Icc.mp hm).1)]
  have hpre (t : ℕ) : (∑ n ∈ Icc 1 (2*X), ‖part X (entry X a) n t‖^2) ≤ (X:ℝ) * B^2 := by
    simp only [part,to_initialWeight]
    exact fourier X (initialWeight X a t) wave (initialWeight_le X a ha t) B hg
  have u := grid X K M hm hk (entry X a) (entry_le X a ha) l h _ hpre
  dsimp only
  simp only [to_moving]
  exact (mul_le_mul_of_nonneg_left u (sq_nonneg _)).trans hr

end MovingPrime

