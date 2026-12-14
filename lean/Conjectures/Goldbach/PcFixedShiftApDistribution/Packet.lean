import Conjectures.Goldbach.PcFixedShiftApDistribution.SumBound
import Conjectures.Goldbach.PcFixedShiftApDistribution.Fourier

noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

structure Packet (b D u : ℕ) (a : ℤ) where
  w : Finset ℕ
  v : ℕ → ℕ
  l : ℕ → ℂ
  sub : w ⊆ Icc 1 D
  cop : ∀ d ∈ w, d.Coprime b
  lt : ∀ d ∈ w, v d < b*d
  unit : ∀ d ∈ w, (v d).Coprime (b*d)
  spec : ∀ d ∈ w, ∀ n, Nat.ModEq (b*d) n (v d) ↔
    Nat.ModEq b n u ∧ (d:ℤ) ∣ (n:ℤ)-a
  small : ∀ d ∈ w, ‖l d‖ ≤ 1

def arc (b X Y j r : ℕ) (t : ℤ) :=
  120 * logs X ^ 3 * X * arcWt b Y j r t * (r.divisors.card:ℝ) * (r:ℝ)⁻¹

namespace Packet
variable {b X D Y j u : ℕ} {U C : ℝ} {a : ℤ} (P : Packet b D u a)

def f (n : ℕ) := ∑ d ∈ P.w, P.l d * ap (b*d) (P.v d) pw n
def mean := ∑ d ∈ P.w, P.l d / (↑(b*d).totient : ℂ)

theorem four_eq (X : ℕ) (θ : ℝ) :
    four X P.f θ = ∑ d ∈ P.w, P.l d * four X (ap (b*d) (P.v d) pw) θ := by
  unfold four f
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem zero (s : Scale b X D U) (hc : 0 < C) (h : Usable C) :
    ‖four X P.f 0 - X * P.mean‖ ≤ errAll X U C := by
  rw [P.four_eq,mean,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (err_sum_le s hc P.w P.sub))
  intro d hd
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp (P.sub hd)
  rw [← mul_div_assoc,mul_comm (X:ℂ),mul_div_assoc,← mul_sub,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (P.small d hd)).trans
    (row_zero s h hd1 hd2 (P.lt d hd) (P.unit d hd))

theorem nonzero (s : Scale b X D U) (hc : 0 < C) (h : Usable C) (hX : X = b*Y)
    (hj : 0 < j) (hj' : j < Y) (c : Center U ((j:ℝ)/Y)) :
    ‖four X P.f ((j:ℝ)/X)‖ ≤ errAll X U C + arc b X Y j c.r c.t := by
  let F := 60 * logs X ^ 2 * X * arcWt b Y j c.r c.t
  have hf : 0 ≤ F := mul_nonneg (by positivity) (arcWt_nn _ _ _ _ _)
  rw [P.four_eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ d ∈ P.w, (errRow b X U C d + F * (↑(c.r.lcm d):ℝ)⁻¹) := by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd1,hd2⟩ := mem_Icc.mp (P.sub hd)
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (P.small d hd)).trans
        (row_nonzero s h hX hj hj' c hd1 hd2 (P.cop d hd) (P.lt d hd) (P.unit d hd))
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      apply add_le_add (err_sum_le s hc P.w P.sub)
      refine (mul_le_mul_of_nonneg_left (lcm_row c.pos D P.w P.sub) hf).trans ?_
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (harm_logs s.ten s.dX)
        (by positivity)) hf).trans_eq ?_
      unfold arc F
      ring

end Packet
end PCDist
