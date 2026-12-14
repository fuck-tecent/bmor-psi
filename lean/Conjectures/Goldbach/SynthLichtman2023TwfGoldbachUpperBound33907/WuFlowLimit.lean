import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlow

/-!
SPDX-License-Identifier: Apache-2.0
Continuity of a perturbed tree layer as the mesh width tends to zero.
The maximum with the lower endpoint extends the integrand continuously
to all real parameter values. It is inactive on the actual intervals.
Original proof by Tazocin with Codex assistance.
-/
noncomputable section
namespace WuChen.Flow
open Filter Set
open scoped Topology

theorem major_limit {a b : ℝ} {B f : ℝ → ℝ} (j r : ℕ)
    (ha : 2 ≤ a) (hab : a ≤ b) (hf : Tail.Regular a f) (hg : Tail.Regular a B) :
    Tendsto (fun n : ℕ => (1 + err n) *
      (∫ u in a..(b + 1250 * err n), major n j f u / (u - 1 + r) * B u))
      atTop (𝓝 (∫ u in a..b, f u / (u - 1 + r) * B u)) := by
  let F : ℝ → ℝ → ℝ := fun t u =>
    (1+t)^(j^2) * f (max a (u+j*t)) / (max a u - 1 + r) * B (max a u)
  have h₁ : Continuous (fun p : ℝ × ℝ => f (max a (p.2+j*p.1))) :=
    hf.cont.comp_continuous
      (show Continuous (fun p : ℝ × ℝ => max a (p.2+j*p.1)) by fun_prop)
      (fun p => le_max_left a (p.2+j*p.1))
  have h₂ : Continuous (fun p : ℝ × ℝ => B (max a p.2)) :=
    hg.cont.comp_continuous
      (show Continuous (fun p : ℝ × ℝ => max a p.2) by fun_prop)
      (fun p => le_max_left a p.2)
  have hc : Continuous (Function.uncurry F) := by
    have h₃ : Continuous (fun p : ℝ × ℝ => (1+p.1)^(j^2)) := by fun_prop
    have h₄ : Continuous (fun p : ℝ × ℝ => max a p.2 - 1 + r) := by fun_prop
    exact ((h₃.mul h₁).div h₄ (fun p =>
      (Tail.weight_pos ha (Nat.cast_nonneg r) (le_max_left a p.2)).ne')).mul h₂
  let I : ℝ → ℝ := fun t => ∫ u in a..(b + 1250*t), F t u
  have hi : Continuous I :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := F)
      hc (show Continuous (fun t : ℝ => b + 1250*t) by fun_prop)
  have he : I 0 = ∫ u in a..b, f u / (u - 1 + r) * B u := by
    simp only [I,mul_zero,add_zero]
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hab] at hu
    simp [F,max_eq_right hu.1]
  have hn : Tendsto (fun n => 1+err n) atTop (𝓝 1) := by
    simpa only [add_zero] using err_zero.const_add 1
  rw [← he,← one_mul (I 0)]
  refine (hn.mul (hi.continuousAt.tendsto.comp err_zero)).congr' ?_
  refine Eventually.of_forall fun n => ?_
  change (1+err n)*I (err n) = _
  refine congrArg (fun x => (1+err n)*x) ?_
  apply intervalIntegral.integral_congr
  intro u hu
  have hp := err_pos n
  rw [uIcc_of_le (show a ≤ b + 1250*err n by linarith)] at hu
  have hl : a ≤ u + j * err n := hu.1.trans (le_add_of_nonneg_right (by positivity))
  simp only [F,major,max_eq_right hu.1,max_eq_right hl]

end WuChen.Flow
end
