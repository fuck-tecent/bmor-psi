import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27AP

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25Shift.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).

namespace Q27
open Finset
open scoped Classical
noncomputable section

variable {m : ℕ} [NeZero m]

def charWindow (X H : ℕ) (k : ℤ) : Finset ℕ :=
  (Finset.Icc 1 (4 * X)).filter (fun n : ℕ => k < (n : ℤ) ∧ (n : ℤ) ≤ k + (H : ℤ))

lemma charWindow_eq {X H : ℕ} {k : ℤ}
    (hk : k ∈ Finset.Icc ((X / 4 : ℕ) : ℤ) ((2 * X - 1 : ℕ) : ℤ))
    (hH : H ≤ X / 100) :
    charWindow X H k = Finset.Ioc k.toNat (k.toNat + H) := by
  rw [Finset.mem_Icc] at hk
  ext n
  simp only [charWindow, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  omega

lemma shiftedSelberg {ι : Type*} (I : Finset ι) (X H : ℕ) (w : ℕ → ℝ)
    (k : ι → ℤ) (a : ι → ZMod m) (hH : H ≤ X / 100)
    (ha : ∀ i ∈ I, IsUnit (a i)) (hk : Set.InjOn k I)
    (hr : ∀ i ∈ I, k i ∈ Finset.Icc ((X / 4 : ℕ) : ℤ) ((2 * X - 1 : ℕ) : ℤ))
    (B : ℝ) (hB : ∀ χ : DirichletCharacter ℂ m,
      ∑ j ∈ Finset.Icc ((X / 4 : ℕ) : ℤ) ((2 * X - 1 : ℕ) : ℤ),
        ‖∑ n ∈ (Finset.Icc 1 (4 * X)).filter (fun n : ℕ => j < (n : ℤ) ∧ (n : ℤ) ≤ j + (H : ℤ)),
          (χ (n : ZMod m) * (w n : ℂ) - (if χ = 1 then (1 : ℂ) else 0))‖ ^ 2 ≤ B) :
    ∑ i ∈ I, ((∑ n ∈ (Finset.Ioc (k i).toNat ((k i).toNat + H)).filter
      (fun n : ℕ => (n : ZMod m) = a i), w n) - (H:ℝ)/m.totient)^2 ≤ B := by
  have hE := moving_win_energy I (fun i => charWindow X H (k i)) w a ha B
  have hch (χ : DirichletCharacter ℂ m) :
      ∑ i ∈ I, ‖twistedWin (charWindow X H (k i)) w χ‖^2 ≤ B := by
    have hsub : I.image k ⊆ Finset.Icc ((X / 4 : ℕ) : ℤ) ((2 * X - 1 : ℕ) : ℤ) := by
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact hr i hi
    have hle : (∑ j ∈ I.image k, ‖twistedWin (charWindow X H j) w χ‖ ^ 2) ≤ B := by
      refine le_trans ?_ (hB χ)
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
    rwa [Finset.sum_image hk] at hle
  refine le_trans (le_of_eq ?_) (hE hch)
  apply Finset.sum_congr rfl
  intro i hi
  simp only [winErr, charWindow_eq (hr i hi) hH, Nat.card_Ioc, Nat.add_sub_cancel_left]

end
end Q27
