import Conjectures.TriangleLogSaving.Am114.Expense
import Conjectures.TriangleLogSaving.Am114.Expansion
namespace MEdge
open Finset Real MeasureTheory
noncomputable section

theorem split_matrix (S : Finset ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ i j, f i j = f j i) :
    (∑ i ∈ S, ∑ j ∈ S, f i j) =
      (∑ i ∈ S, f i i) + 2*∑ p ∈ (S ×ˢ S).filter (fun p => p.1 < p.2), f p.1 p.2 := by
  have hh (i j : ℕ) :
      f i j = (if i=j then f i i else 0) + (if i < j then f i j else 0) +
      (if j < i then f j i else 0) := by
    rcases lt_trichotomy i j with h|rfl|h
    · simp [h,h.ne,h.not_gt]
    · simp
    · simp [h,h.ne',h.not_gt,hf i j]
  conv_lhs => arg 2; ext i; arg 2; ext j; rw [hh]
  simp only [sum_add_distrib,sum_ite_eq, sum_filter, sum_product]
  rw [sum_comm (f:= fun i j => if j < i then f j i else 0)]
  have hd : (∑ i ∈ S, if i∈S then f i i else 0) = ∑ i ∈ S, f i i :=
    sum_congr rfl (fun i hi => by simp [hi])
  rw [hd]; ring

theorem cos_expansion (x t : ℝ) :
    ‖primes x t‖^2 =
      diag x + 2*∑ p ∈ pairs x, qwt x p*Real.cos (gap p * t) := by
  rw [primes,sq_expand]
  simp_rw [scaled_cross]
  have hc (i j : ℕ) : coeff x i*coeff x j*cos ((log i-log j)*t) =
      coeff x i*coeff x j*cos ((log j-log i)*t) := by
    rw [show (log j-log i)*t = -((log i-log j)*t) by ring,Real.cos_neg]
  have hf (i j : ℕ) : coeff x i*coeff x j*cos ((log i-log j)*t) =
      coeff x j*coeff x i*cos ((log j-log i)*t) := by rw [hc i j,mul_comm (coeff x i)]
  rw [split_matrix _ _ hf]
  refine congrArg₂ (· + ·) ?_ ?_
  · simp [diag,sq]
  · exact congrArg (fun y:ℝ => 2*y) (sum_congr rfl (fun p _ => hc p.1 p.2))

end
end MEdge
