import Conjectures.Goldbach.PcFixedShiftApDistribution.Estimate

noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

theorem conj_ee (x : ℝ) : conj (ee x) = ee (-x) := by
  rw [← ee_spec,← ee_spec,← Complex.exp_conj]
  simp [map_ofNat]

theorem grid_ortho {X : ℕ} (hx : 0 < X) (m n : ℕ) :
    ∑ j ∈ range X, ee ((j:ℝ)/X*m) * conj (ee ((j:ℝ)/X*n)) =
      if Nat.ModEq X n m then (X:ℂ) else 0 := by
  simp only [Nat.modEq_iff_dvd]
  rw [← geom_ortho hx]
  refine sum_congr rfl fun j _ => ?_
  rw [conj_ee,← ee_add]
  congr 1
  push_cast
  ring

theorem parse (f : ℕ → ℂ) {X : ℕ} (hx : 0 < X) :
    ∑ j ∈ range X, ‖four X f ((j:ℝ)/X)‖^2 = X * ∑ n ∈ range X, ‖f n‖^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_natCast]
  simp only [← Complex.normSq_eq_norm_sq,← Complex.mul_conj,four,map_sum,map_mul,sum_mul_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm]
  calc
    _ = ∑ n ∈ range X, (if n = m then (X:ℂ) else 0) * (f m * conj (f n)) := by
      refine sum_congr rfl fun n hn => ?_
      have he : Nat.ModEq X n m ↔ n = m :=
        ⟨fun h => h.eq_of_lt_of_lt (mem_range.mp hn) (mem_range.mp hm),fun h => h ▸ .rfl⟩
      simp only [← he]
      rw [← grid_ortho hx,sum_mul]
      exact sum_congr rfl fun j _ => by ring
    _ = _ := by simp [ite_mul,hm]

end PCDist
