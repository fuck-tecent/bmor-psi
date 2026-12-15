import Conjectures.Goldbach.Anon16Fermat5p29.Part2HeckeGrowth
import Conjectures.Goldbach.Anon16Fermat5p29.Part2CompletedStrip

noncomputable section
open NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.CFT
open scoped Classical
namespace Fermat529.HalfPlane
namespace Completed
variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K)

def size (z : ℂ) : ℝ := 1 + ‖z‖ ^ (3/2 : ℝ)

lemma size_one (z : ℂ) : 1 ≤ size z := by
  exact le_add_of_nonneg_right (by positivity)

lemma size_norm (z : ℂ) : ‖z‖ ≤ size z := by
  rcases le_total ‖z‖ 1 with h | h
  · exact h.trans (size_one z)
  exact le_add_of_nonneg_of_le zero_le_one (Real.self_le_rpow_of_one_le h (by norm_num))

lemma size_flip (z : ℂ) : size (1-z) ≤ 5 * size z := by
  have h : ‖1-z‖ ≤ 2 * max 1 ‖z‖ := by
    have hm := norm_sub_le (1:ℂ) z
    rw [norm_one] at hm
    linarith [le_max_left (1:ℝ) ‖z‖, le_max_right (1:ℝ) ‖z‖]
  have h2 : (2:ℝ) ^ (3/2:ℝ) ≤ 4 := by
    refine le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (show (3/2 : ℝ) ≤ 2 by norm_num)) ?_
    rw [Real.rpow_two]; norm_num
  have h3 : max 1 ‖z‖ ^ (3/2:ℝ) ≤ size z := by
    rcases le_total 1 ‖z‖ with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left zero_le_one
    · rw [max_eq_left h,Real.one_rpow]
      exact size_one z
  have h4 := Real.rpow_le_rpow (norm_nonneg _) h (by norm_num : (0:ℝ) ≤ 3/2)
  rw [Real.mul_rpow (by norm_num) (by positivity)] at h4
  exact (add_le_add (size_one z) (h4.trans (mul_le_mul h2 h3 (by positivity) (by norm_num)))).trans
    (by linarith)

lemma disc_bound (z : ℂ) :
    ‖disc K z‖ ≤ Real.exp (|Real.log (|(NumberField.discr K : ℝ)|)| * size z) := by
  have hd : 0 < |(NumberField.discr K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
  rw [disc,Complex.norm_cpow_eq_rpow_re_of_pos hd,Real.rpow_def_of_pos hd,Real.exp_le_exp]
  refine le_trans (le_abs_self _) ?_
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  apply (Complex.abs_re_le_norm _).trans
  rw [norm_div,Complex.norm_ofNat]
  linarith [size_norm z,norm_nonneg z]

lemma lexp (x : ℝ) : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]

lemma on_side (he : ∃ C > (0:ℝ), ∀ z : ℂ, 3/2 ≤ z.re →
      ‖Thesis.Z ψ.standard ψ z‖ ≤ Real.exp (C * size z)) :
    ∃ C > (0:ℝ), ∀ z : ℂ, -1 / 2 ≤ z.re →
      ‖disc K z * reg ψ z‖ ≤ Real.exp (C * size z) := by
  obtain ⟨A,hA,ha⟩ := he
  obtain ⟨M,hM,hm⟩ := strip ψ
  refine ⟨|Real.log (|(NumberField.discr K : ℝ)|)| + (26 + (M + A)),by positivity,fun z hz => ?_⟩
  have hB : ‖reg ψ z‖ ≤ (‖z‖+12)^2 * Real.exp ((M + A) * size z) := by
    rcases le_total z.re (3/2) with h | h
    · apply (hm z hz h).trans
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ((le_trans (by linarith : M ≤ M+A)
        (le_mul_of_one_le_right (by linarith : 0 ≤ M+A) (size_one z))).trans
        (lexp _)) (by positivity)
    · have h0 : z ≠ 0 := by rintro rfl; norm_num at h
      have h1 : z ≠ 1 := by rintro rfl; norm_num at h
      rw [reg_eq ψ z (fun _ => ⟨h0,h1⟩),norm_mul]
      refine mul_le_mul ((poly_norm ψ z).trans
        (pow_le_pow_left₀ (by positivity) (by linarith) _)) ((ha z h).trans
        (Real.exp_le_exp.mpr ?_)) (norm_nonneg _) (by positivity)
      exact mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans (size_one z))
  have hP : (‖z‖+12)^2 ≤ Real.exp (26 * size z) := by
    have h : ‖z‖ + 12 ≤ Real.exp (13 * size z) :=
      (show ‖z‖+12 ≤ 13 * size z by linarith [size_norm z,size_one z]).trans (lexp _)
    refine (pow_le_pow_left₀ (by positivity) h 2).trans_eq ?_
    rw [sq, ← Real.exp_add]
    ring_nf
  rw [norm_mul, add_mul,Real.exp_add,add_mul,Real.exp_add]
  exact mul_le_mul (disc_bound z) (hB.trans (mul_le_mul_of_nonneg_right hP
    (Real.exp_pos _).le)) (norm_nonneg _) (Real.exp_pos _).le

lemma growth (hu : ∀ w, ψ.Unramified w) (hp : ∀ w, ψ.parityBit w = 0)
    (hi : ψ⁻¹ = ψ)
    (he : ∃ C > (0:ℝ), ∀ z : ℂ, 3/2 ≤ z.re →
      ‖Thesis.Z ψ.standard ψ z‖ ≤ Real.exp (C * size z)) :
    ∃ C > (0:ℝ), ∀ z : ℂ, ‖disc K z * reg ψ z‖ ≤ Real.exp (C * size z) := by
  obtain ⟨C,hC,h⟩ := on_side ψ he
  refine ⟨5*C,by positivity,fun z => ?_⟩
  rcases le_total (-1/2) z.re with hz | hz
  · apply (h z hz).trans
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (zero_le_one.trans (size_one z)))
  · rw [← reflection ψ hu hp hi z]
    apply (h (1-z) (by rw [Complex.sub_re,Complex.one_re]; linarith)).trans
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (size_flip z) hC.le).trans_eq (by ring))

end Completed

open Completed in
theorem completed_exists {K : Type} [Field K] [NumberField K] (ψ : Hecke K)
    (hu : ∀ w, ψ.Unramified w) (hp : ∀ w, ψ.parityBit w = 0) (hi : ψ⁻¹ = ψ)
    :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧ (∀ z, ‖H (1-z)‖ = ‖H z‖) ∧
      (∃ C > (0:ℝ), ∀ z : ℂ, ‖H z‖ ≤ Real.exp (C * (1 + ‖z‖ ^ (3/2 : ℝ)))) ∧
      ∀ z : ℂ, (ψ = 1 → z ≠ 0 ∧ z ≠ 1) → H z = (if ψ = 1 then z * (z-1) else 1) *
        (((|(NumberField.discr K : ℝ)| : ℝ) : ℂ) ^ (z/2)) * Thesis.Z ψ.standard ψ z := by
  refine ⟨fun z => disc K z * reg ψ z, disc_entire.mul (reg_entire ψ),
    reflection ψ hu hp hi, growth ψ hu hp hi (edge K ψ hu hp), fun z hz => ?_⟩
  dsimp only
  rw [reg_eq ψ z hz,←mul_assoc,mul_comm (disc K z)]
  rfl

end Fermat529.HalfPlane
end
