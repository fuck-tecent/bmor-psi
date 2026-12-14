import Conjectures.Tfc.Tf077.Equation
import Conjectures.Tfc.Tf077.InverseBranch
import Conjectures.Tfc.Tf077.Capture
import Conjectures.Tfc.Tf077.Profile

namespace Tf77

open TfcRoute251 MeasureTheory Filter
open scoped Topology

def Centered (q : ℝ) (u : X3 → ℝ) : Prop := Nearby.State q u ∧ Q4C.Center u

def HasField (z : Field) (u : X3 → ℝ) : Prop :=
  ∀ᵐ x ∂volume, u x = (vfFun x * Real.exp (z (tpFun x))) ^ 2

private lemma residual_of_lift {q : ℝ} (hq : 3 ≤ q) (z S : Field)
    (hs : ∀ t, S t = 5 * vI t * Real.exp (3 * z t))
    (he : ∀ t, KzonalCLM S t =
      Real.exp (z t) + vI t ^ (2*q-4) * Real.exp ((2*q-3)*z t)) :
    residualQ (q,z) = 0 := by
  have hS : S = charge z := ContinuousMap.ext fun t => (hs t).trans (charge_apply z t).symm
  subst S
  exact sub_eq_zero.mpr (ContinuousMap.ext fun t => (leftSide_apply hq z t).trans (he t).symm)

/-- Every centered ground state is represented by the same analytic
logarithmic amplitude in a neighborhood of the quartic exponent. -/
theorem coordinates (hp : AnalyticAt ℝ pfield 4) :
    ∃ f : ℝ → Field, AnalyticAt ℝ f 4 ∧
      ∀ᶠ q : ℝ in 𝓝 4, (∃ u, Centered q u) ∧
        (∀ u, Centered q u → HasField (f q) u) := by
  obtain ⟨f, hf, _, hlocal⟩ :=
    analytic_branch (residual_analytic hp) residual_base residual_derivative
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hlocal
  obtain ⟨d, hd, hlift⟩ := lifted hr
  refine ⟨f, hf, ?_⟩
  filter_upwards [centered_near hd, Metric.ball_mem_nhds (4:ℝ) hr,
    Metric.ball_mem_nhds (4:ℝ) hd, lt_mem_nhds (show (3:ℝ) < 4 by norm_num)] with q hn hqr hqd hq
  refine ⟨hn.1, ?_⟩
  rintro u ⟨hu, hc⟩
  have hqd' : |q-4| < d := by simpa only [Metric.mem_ball, Real.dist_eq] using hqd
  obtain ⟨z, hz, he, S, hs, hres⟩ := hlift hqd' hu hc (hn.2 u hu hc)
  have hpq : dist (q,z) (4,zStar) < r := by
    rw [Prod.dist_eq]
    exact max_lt hqr (by simpa only [dist_eq_norm] using hz)
  have eq : z = f q := hball hpq (residual_of_lift hq.le z S hs hres)
  exact eq ▸ he

end Tf77
