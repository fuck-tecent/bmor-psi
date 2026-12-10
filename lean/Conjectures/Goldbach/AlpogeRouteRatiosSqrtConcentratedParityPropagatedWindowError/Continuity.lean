import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic.Ring
namespace WindowPropagation
open MeasureTheory Set
noncomputable section
def phase (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)
lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma phase_cont : Continuous phase := by unfold phase; fun_prop
lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase, add_mul, Complex.exp_add]

lemma continuous_transform (μ : Measure ℝ) (h : ℝ → ℂ) (v : ℝ → ℝ) (hv : Continuous v)
    :
    Continuous (fun t : ℝ => ∫ u, h u * phase (t*v u) ∂μ) := by
  classical
  by_cases hex : ∃ t : ℝ, Integrable (fun u => h u * phase (t*v u)) μ
  · obtain ⟨s,hs⟩ := hex
    let g := fun u => h u * phase (s*v u)
    have eqn (t u : ℝ) : h u * phase (t*v u) = g u * phase ((t-s)*v u) := by
      dsimp [g]; rw [mul_assoc, ← phase_add]; congr 2; ring
    simp_rw [eqn]
    apply continuous_of_dominated (bound:=fun u => ‖g u‖)
    · intro t
      exact hs.aestronglyMeasurable.mul ((phase_cont.comp (continuous_const.mul hv)).aestronglyMeasurable)
    · intro t; exact Filter.Eventually.of_forall fun u => by rw [norm_mul,phase_norm,mul_one]
    · exact hs.norm
    · apply Filter.Eventually.of_forall
      intro u
      exact continuous_const.mul (phase_cont.comp ((continuous_id.sub continuous_const).mul continuous_const))
  · have hzero (t : ℝ) : (∫ u, h u * phase (t*v u) ∂μ) = 0 :=
      integral_undef (fun ht => hex ⟨t,ht⟩)
    simp_rw [hzero]; exact continuous_const

lemma actual_continuous (F : ℝ → ℂ) (x : ℝ → ℝ) (hx : Continuous x) :
    Continuous (fun θ : ℝ => ∫ u in Ioi (0:ℝ),
      F u * Complex.exp ((-84+2*(Real.pi:ℂ)*(θ:ℂ)*Complex.I)*(x u : ℂ))) := by
  let base := fun u => F u * Complex.exp (-84*(x u : ℂ))
  have eqn (θ u : ℝ) :
      F u * Complex.exp ((-84+2*(Real.pi:ℂ)*(θ:ℂ)*Complex.I)*(x u : ℂ)) =
      base u * phase (θ*(2*Real.pi*x u)) := by
    dsimp [base,phase]; rw [mul_assoc (F u) _ _, ← Complex.exp_add]; congr 2; push_cast; ring
  simp_rw [eqn]
  exact continuous_transform _ base (fun u => 2*Real.pi*x u) (by fun_prop)
end
end WindowPropagation


