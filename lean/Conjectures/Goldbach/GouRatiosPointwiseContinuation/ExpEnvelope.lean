import Mathlib
import Conjectures.Goldbach.GouRatiosPointwiseContinuation.SmoothedLine
open scoped Topology
open Real Set MeasureTheory
namespace GouExpEnvelope
noncomputable section

theorem power_bound (n:ℕ) {d:ℝ} (hd:0<d) : ∃K:ℝ,0<K ∧ ∀x:ℝ,0 ≤ x →
    (1+x)^n ≤ K*Real.exp (d*x) := by
  refine ⟨(n.factorial:ℝ)/d^n*Real.exp d,by positivity,?_⟩
  intro x hx
  have hh:=Real.pow_div_factorial_le_exp (d*(1+x)) (by positivity) n
  rw [mul_pow] at hh
  have hfac:0<(n.factorial:ℝ):=by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hfac] at hh
  calc
    _ ≤ Real.exp (d*(1+x))*(n.factorial:ℝ)/d^n := (le_div_iff₀ (pow_pos hd n)).mpr (by nlinarith only [hh])
    _ = _ := by rw [show d*(1+x)=d+d*x by ring,Real.exp_add]; ring

theorem polynomial_decay (n:ℕ) {c b:ℝ} (hcb:b<c) : ∃K:ℝ,0<K ∧ ∀x:ℝ,0 ≤ x →
    (1+x)^n*Real.exp (-c*x) ≤ K*Real.exp (-b*x) := by
  obtain ⟨K,hK,hb⟩:=power_bound n (sub_pos.mpr hcb)
  refine ⟨K,hK,?_⟩
  intro x hx
  calc
    _ ≤ K*Real.exp ((c-b)*x)*Real.exp (-c*x) := mul_le_mul_of_nonneg_right (hb x hx) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2 <;> ring

theorem pair_decay (n:ℕ) {c b:ℝ} (hcb:b<c) : ∃K:ℝ,0<K ∧ ∀u v:ℝ,
    (1+|u|)^n*(1+|v|)^n*Real.exp (-c*(|u|+|v|)) ≤ K*Real.exp (-b*(|u|+|v|)) := by
  obtain ⟨K,hK,hb⟩:=polynomial_decay n hcb
  refine ⟨K^2,by positivity,?_⟩
  intro u v
  have he (a:ℝ):Real.exp (-a*(|u|+|v|))=Real.exp (-a*|u|)*Real.exp (-a*|v|):=by rw [← Real.exp_add]; congr 1; ring
  rw [he,he]
  calc
    _ = ((1+|u|)^n*Real.exp (-c*|u|))*((1+|v|)^n*Real.exp (-c*|v|)) := by ring
    _ ≤ (K*Real.exp (-b*|u|))*(K*Real.exp (-b*|v|)) :=
      mul_le_mul (hb _ (abs_nonneg _)) (hb _ (abs_nonneg _)) (by positivity) (by positivity)
    _ = _ := by ring

theorem pair_integrable {c:ℝ} (hc:0<c) : Integrable (fun p:ℝ×ℝ=>Real.exp (-c*(|p.1|+|p.2|))) := by
  have hh:=(GouSmoothedLine.exp_abs_integrable hc).mul_prod (GouSmoothedLine.exp_abs_integrable hc)
  convert hh using 1
  funext p
  rw [← Real.exp_add]
  congr 1
  ring

end
end GouExpEnvelope
