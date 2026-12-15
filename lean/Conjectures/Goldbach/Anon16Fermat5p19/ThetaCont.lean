import Conjectures.Goldbach.Anon16Fermat5p19.ClassAngle
import Mathlib.Analysis.Normed.Group.FunctionSeries

namespace Fermat519.Mixed
noncomputable section
open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
open scoped nonZeroDivisors Classical Real Topology
open Filter Set
variable {K : Type*} [Field K] [NumberField K]

def sqWt (t : InfinitePlace K → ℝ) (z : K) :=
   ∑ v : InfinitePlace K, (v.mult:ℝ) * (t v * v z)^2

lemma archTerm_norm (t : InfinitePlace K → ℝ) (z : K) :
    ‖archTerm t z‖ = Real.exp (-π * sqWt t z) := by
  rw [archTerm,←Complex.ofReal_neg,←Complex.ofReal_mul,Complex.norm_exp,Complex.ofReal_re]
  rfl

lemma sqWt_mono {s t : InfinitePlace K → ℝ} (hs : ∀ v, 0 ≤ s v)
    (ht : ∀ v, s v ≤ t v) (z : K) : sqWt s z ≤ sqWt t z := by
  refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [mul_pow,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hs v) (ht v) 2) (sq_nonneg _)

lemma sqWt_scale (s : InfinitePlace K → ℝ) (r : ℝ) (z : K) :
    sqWt (fun v => r * s v) z = r^2 * sqWt s z := by
  unfold sqWt
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by ring

lemma idealTheta_continuousAt (I : Frac K) {s : InfinitePlace K → ℝ} (hs : ∀ v, 0 < s v) :
    ContinuousAt (idealTheta I) s := by
  let t : InfinitePlace K → ℝ := fun v => s v / 2
  have ht : ∀ v, 0 < t v := fun v => half_pos (hs v)
  let U := {x : InfinitePlace K → ℝ | ∀ v, t v ≤ x v}
  have hU : U ∈ 𝓝 s := by
    show ∀ᶠ x in 𝓝 s, ∀ v, t v ≤ x v
    refine eventually_all.mpr fun v => ?_
    exact (continuous_apply v).continuousAt.eventually (le_mem_nhds (half_lt_self (hs v)))
  have hc : ContinuousOn (idealTheta I) U := by
    unfold idealTheta
    refine continuousOn_tsum (f:=fun z : (I : Submodule (𝓞 K) K) =>
      fun x => archTerm x z.val) ?_ (idealTheta_sum I ht).norm ?_
    · intro z
      unfold archTerm
      fun_prop
    · intro z x hx
      rw [archTerm_norm,archTerm_norm]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left
        (sqWt_mono (fun v => (ht v).le) hx _) (neg_nonpos.mpr Real.pi_pos.le))
  exact hc.continuousAt hU

lemma coneTheta_continuous (I : Frac K) (y : ℝ) : Continuous (coneTheta I y) := by
  refine continuous_iff_continuousAt.mpr fun x =>
    (idealTheta_continuousAt I (scal_pos (Real.log y - Real.log (cNorm I)) x)).comp ?_
  refine (continuous_pi fun v => ?_).continuousAt
  exact (continuous_const.add ((coord_cont v).div_const _)).rexp

lemma coneTheta_joint (I : Frac K) :
    ContinuousOn (Function.uncurry (coneTheta I)) (Ioi (0:ℝ) ×ˢ Set.univ) := by
  intro p hp
  have hc : ContinuousAt (fun q : ℝ × logSpace K => scal (Real.log q.1 - Real.log (cNorm I)) q.2) p := by
    refine continuousAt_pi.mpr fun v => ?_
    apply ContinuousAt.rexp
    exact (((continuousAt_fst.log (ne_of_gt hp.1)).sub continuousAt_const).div_const _).add
      (((coord_cont v).comp continuous_snd).continuousAt.div_const _)
  exact ((idealTheta_continuousAt I (scal_pos _ _)).comp (f:=fun q : ℝ × logSpace K => scal (Real.log q.1 - Real.log (cNorm I)) q.2) hc).continuousWithinAt

lemma fracTheta_cont (I : Frac K) : ContinuousOn (fracTheta I) (Ioi 0) :=
  Angle.avg_continuousOn (coneTheta_joint I)

end
end Fermat519.Mixed
