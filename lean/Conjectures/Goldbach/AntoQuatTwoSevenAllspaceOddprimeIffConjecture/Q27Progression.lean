import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Reindex
import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Shift

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25Progression.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).

namespace Q27
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} {q r H X : ℕ} [NeZero q] [NeZero (r * q)]

lemma progressionEnergy (I : Finset ι) (hr : 0 < r) (j : ℕ) (b : ι → ℤ)
    (w : ℕ → ℝ) (hb : ∀ i ∈ I, 0 ≤ b i - (r:ℤ)*(H+1)) (hi : Set.InjOn b I)
    (ha : ∀ i ∈ I, IsUnit ((b i - (r:ℤ)*j : ℤ) : ZMod (r*q)))
    (hH : r * H ≤ X / 100)
    (hc : ∀ i ∈ I, b i - (r:ℤ)*(H+1) ∈
      Finset.Icc ((X / 4 : ℕ) : ℤ) ((2 * X - 1 : ℕ) : ℤ))
    (B : ℝ) (hB : ∀ χ : DirichletCharacter ℂ (r*q),
      ∑ j ∈ Finset.Icc ((X / 4 : ℕ) : ℤ) ((2 * X - 1 : ℕ) : ℤ),
        ‖∑ n ∈ charWindow X (r*H) j,
          (χ (n : ZMod (r*q)) * (w n : ℂ) - (if χ = 1 then (1 : ℂ) else 0))‖ ^ 2 ≤ B) :
    ∑ i ∈ I, ((∑ t ∈ (Icc 1 H).filter (fun t : ℕ => (t : ZMod q) = j),
       w (b i - (r:ℤ)*t).toNat) - (↑(r*H) : ℝ)/(r*q).totient)^2 ≤ B := by
  let k := fun i => b i - (r:ℤ)*(H+1)
  let a := fun i => ((b i - (r:ℤ)*j : ℤ) : ZMod (r*q))
  have hk : Set.InjOn k I := by
    intro i hi' l hl' hil
    apply hi hi' hl'
    exact sub_left_inj.mp hil
  refine le_trans (le_of_eq ?_) (shiftedSelberg I X (r*H) w k a hH ha hk hc B hB)
  apply Finset.sum_congr rfl
  intro i hi'
  rw [apShift hr j (b i) (hb i hi') w]

lemma weightedError (I : Finset ι) (g : ι → ℂ) (e : ι → ℝ) (B : ℝ)
    (hB : ∑ i ∈ I, (e i)^2 ≤ B) :
    ‖∑ i ∈ I, g i * (e i : ℂ)‖^2 ≤ (∑ i ∈ I, ‖g i‖^2) * B := by
  have ht := norm_sum_le I (fun i => g i * (e i : ℂ))
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at ht
  have hs := Finset.sum_mul_sq_le_sq_mul_sq I (fun i => ‖g i‖) (fun i => |e i|)
  simp only [sq_abs] at hs
  exact (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    (hs.trans (mul_le_mul_of_nonneg_left hB (by positivity)))
end
end Q27
