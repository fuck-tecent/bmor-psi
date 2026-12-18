import Conjectures.TriangleLogSaving.Am114.Outside
namespace MEdge
open MeasureTheory Set AM110Seed AnalyticNumberTheory.RiemannZeta
noncomputable section

theorem energy_step (a b : ℂ) {r : ℝ} (hr : 0 < r) :
    |‖b‖^2-‖a‖^2| ≤ r*‖a‖^2+(1+1/r)*‖a+b‖^2 := by
  have hd : |‖b‖-‖a‖| ≤ ‖a+b‖ := by
    simpa [sub_neg_eq_add,add_comm] using abs_norm_sub_norm_le b (-a)
  have hb : ‖b‖ ≤ ‖a‖+‖a+b‖ := by linarith [(abs_le.mp hd).2]
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ‖b‖+‖a‖),mul_comm (‖b‖+‖a‖)]
  calc
    _ ≤ ‖a+b‖ * (‖a+b‖ + 2*‖a‖) := mul_le_mul hd (by linarith) (by positivity) (by positivity)
    _ ≤ _ := by
      field_simp
      nlinarith [sq_nonneg (r*‖a‖-‖a+b‖)]

theorem energy_int {a b : ℝ → ℂ} {k : ℝ → ℝ}
    (ha : Integrable (fun s => ‖a s‖^2)) (hb : Integrable (fun s => ‖b s‖^2))
    (hk : Integrable k) {r : ℝ} (hr : 0 < r) (h : ∀ s, ‖a s+b s‖^2 ≤ k s) :
    |(∫ s, ‖b s‖^2)-(∫ s, ‖a s‖^2)| ≤
      r*(∫ s, ‖a s‖^2)+(1+1/r)*(∫ s, k s) := by
  rw [←integral_sub hb ha,←Real.norm_eq_abs,←integral_const_mul,←integral_const_mul,
    ←integral_add (ha.const_mul r) (hk.const_mul (1+1/r))]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (hb.sub ha).norm ((ha.const_mul _).add (hk.const_mul _))
  intro s
  simp only [Pi.sub_apply,Pi.add_apply]
  rw [Real.norm_eq_abs]
  exact (energy_step _ _ hr).trans (add_le_add (le_refl _)
    (mul_le_mul_of_nonneg_left (h s) (by positivity)))

theorem bridge (rh : RiemannHypothesis) {r : ℝ} (hr : 0 < r) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 3 ≤ T →
    ∃ Γ : Finset ℝ, (∀ y, y ∈ Γ ↔ y ∈ Ioc 0 T ∧ 0 < ord y) ∧
    ∀ x : ℝ, T ≤ x →
      |2*Real.pi*pair Γ x-mean x T| ≤ r*mean x T+C*x := by
  obtain ⟨Z,_⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨K,hK,hk⟩ := all_estimate Z rh
  refine ⟨(1+1/r)*K*(1+4*Real.pi),by positivity,?_⟩
  intro T ht
  refine ⟨positiveOrdinates rh T, positiveOrdinates_spec rh T,?_⟩
  intro x hx
  have hh := energy_int (a:=localPrime x T) (b:=cut Z (Real.log x) T)
    (local_int x T) (cut_sq_int Z (Real.log x) T) ((tax_int x T).const_mul K)
    hr (hk T x ht hx)
  rw [local_integral,cut_integral Z rh (positiveOrdinates_spec rh T),
    integral_const_mul] at hh
  apply hh.trans
  apply add_le_add (le_refl _)
  calc
    _ ≤ (1+1/r)*(K*((1+4*Real.pi)*x)) := by
      gcongr
      exact tax_integral (by linarith) hx
    _ = _ := by ring

end
end MEdge
