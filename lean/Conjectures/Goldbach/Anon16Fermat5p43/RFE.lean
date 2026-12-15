import Conjectures.Goldbach.Anon16Fermat5p43.Bounds
/- Extend Anon16Fermat5p29.Part2CompletedFE to inverse pairs of class characters. -/
noncomputable section
open MeasureTheory Metric Set Filter Topology NumberField
open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Transcendence.Arith.CFT
open OAI.NumberTheory.Transcendence.Arith.Thesis
open scoped Classical BigOperators ENNReal NNReal Pointwise
open Fermat529.HalfPlane Fermat529.HalfPlane.Completed
namespace Fermat543.Analytic
namespace Completed
variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K)
set_option maxHeartbeats 300000 in
lemma reflect_pair (hu : ∀ w, ψ.Unramified w) (hp : ∀ w, ψ.parityBit w = 0)
    (z : ℂ) :
    ‖disc K (1-z) * reg ψ (1-z)‖ = ‖disc K z * reg ψ⁻¹ z‖ := by
  obtain ⟨c,hc,he⟩ := global_ratio ψ⁻¹ (fun v => by rw [Hecke.unramified_inv]; exact hu v) (fun w => by rw [Hecke.parityBit_inv,hp])
  have eq : (fun z : ℂ => disc K (1-z) * reg ψ (1-z)) =
      fun z : ℂ => c * (disc K z * reg ψ⁻¹ z) := by
    have hd : Differentiable ℂ (disc K) := disc_entire
    have hr := reg_entire ψ
    have hr2 := reg_entire ψ⁻¹
    have ha : Differentiable ℂ (fun z : ℂ => disc K (1-z) * reg ψ (1-z)) := (hd.mul hr).comp ((differentiable_const (1:ℂ)).sub differentiable_id)
    have hb : Differentiable ℂ (fun z : ℂ => c * (disc K z * reg ψ⁻¹ z)) := (differentiable_const c).mul (hd.mul hr2)
    refine AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (z₀ := 2)
      (fun s _ => ha.analyticAt s) (fun s _ => hb.analyticAt s) ?_
    filter_upwards [Complex.continuous_re.continuousAt.eventually_const_lt
      (show 1 < (2:ℂ).re by norm_num)] with s hs
    have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
    have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
    have hpoly : poly ψ (1-s) = poly ψ⁻¹ s := by unfold poly; by_cases h : ψ = 1 <;> simp only [inv_eq_one, h, ite_true, ite_false] <;> ring
    have hd0 : ((|(NumberField.discr K : ℝ)| : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)))
    rw [reg_eq ψ⁻¹ s (fun _ => ⟨h0,h1⟩),reg_eq ψ (1-s)
      (fun _ => ⟨sub_ne_zero.mpr (Ne.symm h1),by simpa using h0⟩),hpoly,
      ψ.test_standard.Z_fe,sub_sub_cancel]
    have hstd : ψ.standard = (ψ⁻¹).standard := by
      rw [standard_eq ψ hu hp,standard_eq ψ⁻¹ (fun v => by rw [Hecke.unramified_inv]; exact hu v) (fun w => by rw [Hecke.parityBit_inv,hp])]
    rw [hstd, he s hs]
    have hd' : disc K (1-s) * ((|(NumberField.discr K : ℝ)| : ℝ) : ℂ) ^ (s - 1/2) =
        disc K s := by
      unfold disc
      rw [← Complex.cpow_add _ _ hd0]
      congr 1
      ring
    rw [←hd']
    ring
  have h := congrArg norm (congrFun eq z)

  rwa [norm_mul c,hc,one_mul] at h


def H (z : ℂ) := disc K z * reg ψ z

lemma entire : Differentiable ℂ (H ψ) := disc_entire.mul (reg_entire ψ)

lemma value (z : ℂ) (hz : ψ = 1 → z ≠ 0 ∧ z ≠ 1) :
    H ψ z = (if ψ = 1 then z * (z-1) else 1) *
        (((|(NumberField.discr K : ℝ)| : ℝ) : ℂ) ^ (z/2)) * Thesis.Z ψ.standard ψ z := by
  rw [H,reg_eq ψ z hz,←mul_assoc,mul_comm (disc K z)]
  rfl

lemma bound (hu : ∀ w, ψ.Unramified w) (hp : ∀ w, ψ.parityBit w = 0) :
    ∃ C > (0:ℝ), ∀ z : ℂ, ‖H ψ z‖ ≤ Real.exp (C * size z) := by
  obtain ⟨C,hC,h⟩ := on_side ψ (edge K ψ hu hp)
  obtain ⟨D,hD,g⟩ := on_side ψ⁻¹ (edge K ψ⁻¹ (fun v => by rw [Hecke.unramified_inv]; exact hu v)
    (fun w => by rw [Hecke.parityBit_inv,hp]))
  refine ⟨C+5*D,by positivity,fun z => ?_⟩
  rcases le_total (-1/2) z.re with hz | hz
  · exact (h z hz).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith)
      (zero_le_one.trans (size_one z))))
  · rw [H,← sub_sub_cancel (1:ℂ) z,reflect_pair ψ hu hp,sub_sub_cancel]
    apply (g (1-z) (by rw [Complex.sub_re,Complex.one_re]; linarith)).trans
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (size_flip z) hD.le
    nlinarith [size_one z]

end Completed
end Fermat543.Analytic
end
