import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.SquareCorrection
import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.MassBridge
import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.TotalStrip
import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.Audit

open Finset
namespace Estermann

private theorem four_sum_difference (s : Finset ℕ) (P W : ℕ → ℝ) :
    |4*(∑ q ∈ s, P q) - 4*(∑ q ∈ s, W q)| ≤ 4*(∑ q ∈ s, |P q-W q|) := by
  rw [← mul_sub,abs_mul,← sum_sub_distrib,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs (fun q => P q-W q) s) (by norm_num)

private theorem assemble_remainder {s p w m A B C X : ℝ}
    (hs : |s-p| ≤ A*X) (hp : |p-w| ≤ 4*(B*X)) (hw : |w-m| ≤ C*X) :
    |s-m| ≤ (A+4*B+C)*X := by
  calc
    _ ≤ |s-p| + (|p-w|+|w-m|) :=
      (abs_sub_le s p m).trans (add_le_add_right (abs_sub_le p w m) _)
    _ ≤ A*X+(4*(B*X)+C*X) := add_le_add hs (add_le_add hp hw)
    _ = _ := by ring

theorem remainder_power (f : ℕ) (hf : 0 < f) :
    ∃ D : ℝ, 0 < D ∧ ∀ M : ℕ, 2 ≤ M →
      |correlation f M - model f M| ≤ D*(M:ℝ)^(29/32:ℝ) := by
  obtain ⟨A,hA,hS⟩ := square_correction f
  obtain ⟨B,hB,hT⟩ := total_strip f hf
  obtain ⟨C,hC,hW⟩ := mass_model_bound f hf
  refine ⟨A+4*B+C,by positivity,fun M hM => ?_⟩
  have hm : 1 ≤ M := by omega
  have hpow := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm : 1 ≤ (M:ℝ))
    (by norm_num : (3/4:ℝ) ≤ 29/32)
  have hI : Ioc 0 M.sqrt = Icc 1 M.sqrt := by ext q; simp only [mem_Ioc,mem_Icc]; omega
  have hw := hW M hM
  rw [hI] at hw
  have hp := four_sum_difference (Icc 1 M.sqrt) (fun q => (points q f M:ℝ)) (fun q => mass q f M)
  exact assemble_remainder
    ((hS M hm).trans (mul_le_mul_of_nonneg_left hpow hA.le))
    (hp.trans (mul_le_mul_of_nonneg_left (hT M hM) (by norm_num : (0:ℝ) ≤ 4)))
    (hw.trans (mul_le_mul_of_nonneg_left hpow hC.le))

theorem remainder_proved : RemainderBound := by
  intro f hf ε hε
  obtain ⟨A,hA,h⟩ := remainder_power f hf
  refine ⟨A,hA,fun M hM => (h M hM).trans (mul_le_mul_of_nonneg_left ?_ hA.le)⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ M by omega)) (by linarith)

end Estermann
