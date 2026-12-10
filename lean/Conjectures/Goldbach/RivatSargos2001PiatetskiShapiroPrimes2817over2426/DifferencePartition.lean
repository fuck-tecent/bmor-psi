import Conjectures.Goldbach.RivatSargos2001PiatetskiShapiroPrimes2817over2426.Difference

namespace RivatSargos2001

open Finset
open scoped ComplexConjugate
noncomputable section

private def gap (γ : ℝ) (h k n r : ℕ) : ℝ :=
  typeIFrequency γ h n - typeIFrequency γ k r

def weightedGapTerm (K : Finset ℕ) (γ ξ W : ℝ) (h k n r : ℕ) : ℂ :=
  ((max 0 (1 - |gap γ h k n r| / W) : ℝ) : ℂ) *
    ∑ m ∈ K, typeIPhase (gap γ h k n r * (m : ℝ)^γ + ((n : ℝ)-r)*ξ)

/-- Select a set of signed frequency gaps while retaining the complete m-sums. -/
def signedGapBlock (K B : Finset ℕ) (γ ξ W : ℝ) (h k : ℕ) (P : ℝ → Prop)
    [DecidablePred P] : ℂ :=
  ∑ n ∈ B, ∑ r ∈ B, if P (gap γ h k n r) then weightedGapTerm K γ ξ W h k n r else 0

private theorem conj_phase (t : ℝ) : conj (typeIPhase t) = typeIPhase (-t) := by
  unfold typeIPhase
  rw [← Complex.exp_conj]
  congr 1
  push_cast
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

private theorem weightedGapTerm_conj (K : Finset ℕ) (γ ξ W : ℝ) (h k n r : ℕ) :
    conj (weightedGapTerm K γ ξ W k h r n) = weightedGapTerm K γ ξ W h k n r := by
  have hgap : gap γ k h r n = -(gap γ h k n r) := by unfold gap; ring
  unfold weightedGapTerm
  rw [map_mul, Complex.conj_ofReal, map_sum, hgap, abs_neg]
  apply congrArg (fun z : ℂ => ((max 0 (1 - |gap γ h k n r| / W) : ℝ) : ℂ) * z)
  apply sum_congr rfl
  intro m _
  rw [conj_phase]
  congr 1
  ring

private theorem split_gap (x W D : ℝ) (hD : 0 ≤ D) (z : ℂ) :
    (if |x| < W then z else 0) =
      (if |x| < W ∧ |x| ≤ D then z else 0) + (if D < x ∧ x < W then z else 0) +
      (if D < -x ∧ -x < W then z else 0) := by
  by_cases hx : 0 ≤ x
  · have hf : ¬ D < -x := by linarith
    simp only [abs_of_nonneg hx, hf, false_and, ite_false, add_zero]
    by_cases hw : x < W <;> by_cases hd : x ≤ D <;>
      simp_all [← not_le]
  · have hf : ¬ D < x := by linarith
    simp only [abs_of_neg (lt_of_not_ge hx), hf, false_and, ite_false, add_zero]
    by_cases hw : -x < W <;> by_cases hd : -x ≤ D <;>
      simp_all [← not_le]

theorem differenceBlock_partition (K B : Finset ℕ) (γ ξ W D : ℝ) (h k : ℕ) (hD : 0 ≤ D) :
    typeIDifferenceBlock K B γ ξ W h k =
      signedGapBlock K B γ ξ W h k (fun u => |u| < W ∧ |u| ≤ D) +
      signedGapBlock K B γ ξ W h k (fun u => D < u ∧ u < W) +
      conj (signedGapBlock K B γ ξ W k h (fun u => D < u ∧ u < W)) := by
  classical
  unfold signedGapBlock typeIDifferenceBlock
  rw [sum_comm (s := B) (t := B) (f := fun n r =>
    if D < gap γ k h n r ∧ gap γ k h n r < W then weightedGapTerm K γ ξ W k h n r else 0)]
  simp only [map_sum]
  simp_rw [← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  rw [sum_filter]
  apply sum_congr rfl
  intro r _
  change (if |gap γ h k n r| < W then weightedGapTerm K γ ξ W h k n r else 0) = _
  have hneg : gap γ k h r n = -(gap γ h k n r) := by unfold gap; ring
  rw [apply_ite conj, weightedGapTerm_conj, map_zero, hneg]
  exact split_gap _ _ _ hD _

/-- Only the positive off-diagonal block remains after summation over ordered h pairs. -/
theorem differenceBlock_norm_partition (K A B : Finset ℕ) (γ ξ W D : ℝ) (hD : 0 ≤ D) :
    ∑ h ∈ A, ∑ k ∈ A, ‖typeIDifferenceBlock K B γ ξ W h k‖ ≤
      (∑ h ∈ A, ∑ k ∈ A, ‖signedGapBlock K B γ ξ W h k (fun u => |u| < W ∧ |u| ≤ D)‖) +
      2 * ∑ h ∈ A, ∑ k ∈ A, ‖signedGapBlock K B γ ξ W h k (fun u => D < u ∧ u < W)‖ := by
  let P := fun h k => signedGapBlock K B γ ξ W h k (fun u => D < u ∧ u < W)
  let T := fun h k => signedGapBlock K B γ ξ W h k (fun u => |u| < W ∧ |u| ≤ D)
  have he (h k : ℕ) := differenceBlock_partition K B γ ξ W D h k hD
  calc
    _ ≤ ∑ h ∈ A, ∑ k ∈ A, (‖T h k‖ + ‖P h k‖ + ‖P k h‖) := by
      apply sum_le_sum; intro h _
      apply sum_le_sum; intro k _
      rw [he]
      exact (norm_add_le _ _).trans (by
        rw [Complex.norm_conj]; exact add_le_add_left (norm_add_le (T h k) (P h k)) _)
    _ = _ := by
      simp only [sum_add_distrib]
      rw [sum_comm (f := fun h k => ‖P k h‖)]
      dsimp [T, P]
      ring

end
end RivatSargos2001

