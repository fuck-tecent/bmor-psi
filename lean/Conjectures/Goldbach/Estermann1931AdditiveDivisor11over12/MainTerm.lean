import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.DensityPolynomial
import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.DensitySum
import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.Audit

open Finset
namespace Estermann

theorem main_power {f : ℕ} (hf : 0 < f) :
    ∃ b c C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M →
      |model f M-poly f b c M| ≤ C*(M:ℝ)^(3/4:ℝ) := by
  obtain ⟨b,c,hbc⟩ := density_polynomial f
  obtain ⟨A,hA,hA'⟩ := model_log_density f hf
  obtain ⟨B,hB,hB'⟩ := sum_log_polynomial (lead f) b c
  refine ⟨b-2*lead f,c-b+2*lead f,A+B,add_pos hA hB,fun M hM => ?_⟩
  let S := ∑ n ∈ Icc 1 M, (lead f*(Real.log n)^2+b*Real.log n+c)
  have hsum : 4*(∑ n ∈ Icc 1 M, ∑ g ∈ f.divisors, 1/(g:ℝ)*logDensity (Real.sqrt n/g)) = S := by
    rw [mul_sum]
    exact sum_congr rfl fun n hn => hbc n (mem_Icc.mp hn).1
  have hm := hA' M hM
  rw [hsum] at hm
  have h2 := hB' M (by omega)
  exact (abs_sub_le (model f M) S (poly f (b-2*lead f) (c-b+2*lead f) M)).trans
    ((add_le_add hm h2).trans_eq (add_mul ..).symm)

theorem main_proved : MainBound := by
  intro f hf ε hε
  obtain ⟨b,c,B,hB,h⟩ := main_power hf
  refine ⟨b,c,B,hB,fun M hM => (h M hM).trans (mul_le_mul_of_nonneg_left ?_ hB.le)⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ M by omega)) (by linarith)

end Estermann
