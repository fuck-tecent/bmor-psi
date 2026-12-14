import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.RCutToGrid

/-! Finite Fourier inversion for a reflected correlation averaged over three shifts.
Uses the cyclic Fourier system of BlueLinnikSubpowerTripleVariance.FiberFourier. -/

noncomputable section
open Finset GBLin.Fiber
open scoped BigOperators ComplexConjugate

namespace Five
variable {T m : ℕ} [NeZero T]

private theorem reflect_sum (f g : ZMod T → ℂ) (z : ZMod T) :
    (𝔼 t, f t * g (z-t)) = ∑ j, coef f j * coef g j * phase z j := by
  conv_lhs => rw [← synth_coef g]
  simp only [GBLin.CP.synth, mul_sum, expect_sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [show coef f j = 𝔼 t, f t * conj (phase t j) from rfl, expect_mul, expect_mul]
  refine expect_congr rfl fun t _ => ?_
  rw [phase_waves.sub]
  ring

private def shifted_coeff (v : Fin m → ZMod T) (j : ZMod T) : ℂ :=
  𝔼 i, conj (phase (v i) j)

private theorem shifted_norm (v : Fin m → ZMod T) (j : ZMod T) :
    ‖shifted_coeff v j‖ = ‖𝔼 i, phase j (v i)‖ := by
  rw [← Complex.norm_conj (𝔼 i, phase j (v i))]
  unfold shifted_coeff
  simp only [Fintype.expect_eq_sum_div_card, map_div₀, map_natCast, map_sum, phase_comm j]

private theorem corr_formula (f g : ZMod T → ℂ) (v₁ v₂ v₃ : Fin m → ZMod T)
    (b : ZMod T) :
    (𝔼 i, 𝔼 k, 𝔼 l, 𝔼 t, f t * g (b - v₁ i - v₂ k - v₃ l - t)) =
    ∑ j, coef f j * coef g j * phase b j *
      (shifted_coeff v₁ j * shifted_coeff v₂ j * shifted_coeff v₃ j) := by
  simp only [reflect_sum, expect_sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [phase_waves.sub, shifted_coeff, ← mul_assoc, ← mul_expect, ← expect_mul]

/-- Only the nonzero modes can lower the product of the two means. -/
theorem corr_le [NeZero m] (f g : ZMod T → ℝ) (v₁ v₂ v₃ : Fin m → ZMod T) (b : ZMod T) :
    (𝔼 t, f t) * (𝔼 t, g t) -
      (∑ j ∈ univ.erase (0 : ZMod T),
        ‖coef (fun t => (f t : ℂ)) j‖ * ‖coef (fun t => (g t : ℂ)) j‖ *
          (‖𝔼 i, phase j (v₁ i)‖ * ‖𝔼 i, phase j (v₂ i)‖ * ‖𝔼 i, phase j (v₃ i)‖)) ≤
      𝔼 i, 𝔼 k, 𝔼 l, 𝔼 t, f t * g (b - v₁ i - v₂ k - v₃ l - t) := by
  let c := fun j : ZMod T =>
    coef (fun t => (f t : ℂ)) j * coef (fun t => (g t : ℂ)) j * phase b j *
      (shifted_coeff v₁ j * shifted_coeff v₂ j * shifted_coeff v₃ j)
  have hs : ((𝔼 i, 𝔼 k, 𝔼 l, 𝔼 t, f t * g (b - v₁ i - v₂ k - v₃ l - t) : ℝ) : ℂ) =
      ∑ j, c j := by
    simp only [Complex.ofReal_expect, Complex.ofReal_mul]
    exact corr_formula (fun t => (f t:ℂ)) (fun t => (g t:ℂ)) v₁ v₂ v₃ b
  have hz : c 0 = ((𝔼 t, f t) * (𝔼 t, g t) : ℝ) := by
    simp only [c, coef, shifted_coeff, phase_char, mul_zero, AddChar.map_zero_eq_one,
      map_one, mul_one, Fintype.expect_const, Complex.ofReal_mul, Complex.ofReal_expect]
  rw [← add_sum_erase _ _ (mem_univ (0 : ZMod T)), hz] at hs
  have he := congrArg Complex.re hs
  rw [Complex.ofReal_re, Complex.add_re, Complex.ofReal_re] at he
  rw [he, sub_eq_add_neg]
  apply add_le_add_right
  have hn := norm_sum_le (univ.erase (0 : ZMod T)) c
  refine le_trans ?_ (abs_le.mp (Complex.abs_re_le_norm _)).1
  apply neg_le_neg
  exact hn.trans_eq (sum_congr rfl fun j _ => by
    simp only [c, norm_mul, phase_waves.unit, mul_one, shifted_norm])

end Five
