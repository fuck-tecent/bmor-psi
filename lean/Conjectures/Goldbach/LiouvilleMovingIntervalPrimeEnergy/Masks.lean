import Mathlib

namespace MovingPrime
open Finset

noncomputable def wave (m : ℕ) : ℂ := (-1 : ℂ)^m.primeFactorsList.length

noncomputable def entry (X : ℕ) (a : ℕ → ℂ) (n p : ℕ) : ℂ :=
  if X/2 < p ∧ Nat.Prime p ∧ p < n ∧ n-p ≤ X then a p * wave (n-p) else 0

noncomputable def initialWeight (X : ℕ) (a : ℕ → ℂ) (t p : ℕ) : ℂ :=
  if X/2 < p ∧ Nat.Prime p ∧ p ≤ t then a p else 0

theorem entry_le (X : ℕ) (a : ℕ → ℂ) (ha : ∀ p, Nat.Prime p → ‖a p‖ ≤ 1) (n p : ℕ) :
    ‖entry X a n p‖ ≤ 1 := by
  unfold entry
  split
  next u => simpa [wave,norm_mul] using ha p u.2.1
  next => simp

theorem initialWeight_le (X : ℕ) (a : ℕ → ℂ) (ha : ∀ p, Nat.Prime p → ‖a p‖ ≤ 1) (t p : ℕ) :
    ‖initialWeight X a t p‖ ≤ 1 := by
  unfold initialWeight
  split
  next u => exact ha p u.2.1
  next => simp

theorem to_initialWeight (X : ℕ) (a : ℕ → ℂ) (n t : ℕ) :
    (∑ p ∈ (Icc 1 X).filter (fun p => p ≤ t), entry X a n p) =
      ∑ p ∈ (Icc 1 X).filter (fun p => p < n ∧ n-p ≤ X), initialWeight X a t p * wave (n-p) := by
  rw [sum_filter,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  unfold entry initialWeight
  split_ifs <;> first | rfl | exact (zero_mul _).symm | tauto

theorem to_moving (X : ℕ) (a : ℕ → ℂ) (n l h : ℕ) :
    (∑ p ∈ (Ioc (X/2) X).filter (fun p => Nat.Prime p ∧
        l < p ∧ p ≤ h ∧ p < n ∧ n-p ≤ X), a p * (-1 : ℂ)^(n-p).primeFactorsList.length) =
      ∑ p ∈ (Icc 1 X).filter (fun p => l < p ∧ p ≤ h), entry X a n p := by
  unfold entry
  rw [← sum_filter,filter_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [mem_filter,mem_Icc,mem_Ioc]
  constructor
  · rintro ⟨⟨u,v⟩,pr,b,c,d,e⟩
    exact ⟨⟨by omega,v⟩,⟨b,c⟩,u,pr,d,e⟩
  · rintro ⟨⟨_,v⟩,⟨b,c⟩,u,pr,d,e⟩
    exact ⟨⟨u,v⟩,pr,b,c,d,e⟩

theorem wave_eq (m : ℕ) (hm : m ≠ 0) :
    wave m = ((ArithmeticFunction.liouville m:ℝ):ℂ) := by
  simp [ArithmeticFunction.liouville_apply hm,ArithmeticFunction.cardFactors_apply,wave]

end MovingPrime

