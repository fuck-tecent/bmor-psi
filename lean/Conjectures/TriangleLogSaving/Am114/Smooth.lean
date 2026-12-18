import Conjectures.TriangleLogSaving.Am114.Matrix
import Conjectures.TriangleLogSaving.Am114.Weight
namespace MEdge
open Finset Real MeasureTheory
noncomputable section

theorem linear_int {ι : Type} (S : Finset ι) (a b y : ℝ) (w : ι → ℝ)
    (f : ι → ℝ → ℝ) (hf : ∀ p, Continuous (f p)) :
    (∫ t in a..b, y+2*∑ p ∈ S, w p*f p t) =
      (b-a)*y+2*∑ p ∈ S, w p*∫ t in a..b, f p t := by
  have hi (p : ι) : Continuous (fun t => w p * f p t) := (continuous_const (y:=w p)).mul (hf p)
  have hsum : Continuous (fun t => (2:ℝ)*∑ p ∈ S, w p*f p t) := by
    apply continuous_const.mul
    exact continuous_finsetSum S (fun p _ => hi p)
  rw [intervalIntegral.integral_add intervalIntegrable_const (hsum.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun p _ => (hi p).intervalIntegrable _ _)]
  simp_rw [intervalIntegral.integral_const_mul]

def sm (x a b u : ℝ) := (b-a)*diag x+2*∑ p ∈ pairs x, qwt x p*osc (gap p) a b u

theorem sm_cont (x a b : ℝ) : Continuous (sm x a b) := by
  unfold sm osc
  fun_prop

theorem sm_eq (x a b u : ℝ) :
    sm x a b u = ∫ t in a+u..b+u, ‖primes x t‖^2 := by
  simp_rw [cos_expansion]
  rw [linear_int (pairs x) (a+u) (b+u) (diag x) (qwt x)
    (fun p t => cos (gap p*t)) (fun _ => by fun_prop),
    show b+u-(a+u)=b-a by ring, sm]
  refine congrArg (fun y:ℝ => (b-a)*diag x+2*y) (sum_congr rfl ?_)
  intro p hp
  rw [osc_eq (gap_pos hp)]

theorem sm_bound {r a b T : ℝ} (x : ℝ) (ht : 0 < T) (hr : 0 < r)
    (hr1 : r < 1) (hab : a ≤ b) (hlen : b-a ≤ 2*T) :
    |(∫ u in (0:ℝ)..r*T, sm x a b u) - r*T*((b-a)*diag x)| ≤
      8*T*expense x T := by
  unfold sm
  rw [linear_int (pairs x) 0 (r*T) ((b-a)*diag x) (qwt x)
    (fun p => osc (gap p) a b) (fun _ => by unfold osc; fun_prop),
    sub_zero,add_sub_cancel_left,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hsum := Finset.abs_sum_le_sum_abs (fun p => qwt x p*∫ u in (0:ℝ)..r*T,
    osc (gap p) a b u) (pairs x)
  apply (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [mul_sum,expense,mul_sum]
  apply sum_le_sum
  intro p hp
  rw [abs_mul,abs_of_nonneg (qwt_nn x p)]
  have hh := osc_bound (gap_pos hp) ht hr hr1 hab hlen
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (qwt_nn x p))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq
  ring

end
end MEdge
