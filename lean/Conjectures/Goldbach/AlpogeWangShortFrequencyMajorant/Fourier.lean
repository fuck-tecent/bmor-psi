import Mathlib
open Finset ComplexConjugate

namespace ShortFrequency
noncomputable def phase (t:ℝ) (n:ℤ) : ℂ := Complex.exp (((2*Real.pi*n*t:ℝ):ℂ)*Complex.I)
noncomputable def poly (t:ℝ) := Finsupp.linearCombination ℝ (phase t)
lemma poly_apply (w:ℤ →₀ ℝ) (t:ℝ) : poly t w = ∑ n ∈ w.support, (w n:ℂ)*phase t n := by
  simp only [poly,Finsupp.linearCombination_apply,Finsupp.sum,Complex.real_smul]
lemma poly_zero (w:ℤ →₀ ℝ) : poly 0 w = ((∑ n ∈ w.support,w n:ℝ):ℂ) := by
  rw [poly_apply]
  simp [phase]
lemma poly_norm_le (w:ℤ →₀ ℝ) (hw:∀ n, 0 ≤ w n) (t:ℝ) : ‖poly t w‖ ≤ ∑ n ∈ w.support,w n := by
  rw [poly_apply]
  apply (norm_sum_le _ _).trans_eq
  apply sum_congr rfl
  intro n _
  rw [norm_mul,Complex.norm_of_nonneg (hw n),show ‖phase t n‖=1 from Complex.norm_exp_ofReal_mul_I _,mul_one]
lemma phase_sub (t:ℝ) (n m:ℤ) : phase t (n-m) = phase t n * conj (phase t m) := by
  simp only [phase,←Complex.exp_conj,←Complex.exp_add]
  congr 1
  push_cast
  simp only [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,map_intCast]
  ring
lemma double_poly (w:ℤ →₀ ℝ) (t:ℝ) :
    poly t (∑ n ∈ w.support, ∑ m ∈ w.support, Finsupp.single (n-m) (w n*w m)) = ((‖poly t w‖^2:ℝ):ℂ) := by
  rw [Complex.ofReal_pow,←Complex.mul_conj']
  rw [poly_apply w t,map_sum]
  simp only [map_mul,Complex.conj_ofReal,sum_mul,mul_sum,map_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  simp only [poly,Finsupp.linearCombination_single,Complex.real_smul,Complex.ofReal_mul,phase_sub]
  ring
end ShortFrequency