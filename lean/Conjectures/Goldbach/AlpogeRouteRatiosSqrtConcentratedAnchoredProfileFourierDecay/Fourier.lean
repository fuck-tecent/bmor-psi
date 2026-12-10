import Mathlib

open MeasureTheory Set Filter
open scoped Topology
namespace AnchoredDecay
noncomputable section

def osc (γ u : ℝ) := Complex.exp (((γ*u : ℝ):ℂ)*Complex.I)
theorem osc_norm (γ u : ℝ) : ‖osc γ u‖=1 := by simp [osc,Complex.norm_exp,Complex.mul_re]
theorem osc_deriv (γ u : ℝ) : HasDerivAt (osc γ) (osc γ u*((γ:ℂ)*Complex.I)) u := by
  unfold osc
  convert (((((hasDerivAt_id u).const_mul γ).ofReal_comp).mul_const Complex.I).cexp) using 1 <;> simp
theorem osc_int {g : ℝ → ℂ} (hg : IntegrableOn g (Ioi (0:ℝ))) (γ : ℝ) :
    IntegrableOn (fun u => g u*osc γ u) (Ioi (0:ℝ)) := by
  have h : Continuous (osc γ) := continuous_iff_continuousAt.mpr fun t => (osc_deriv _ t).continuousAt
  apply hg.norm.mono' (hg.aestronglyMeasurable.mul h.aestronglyMeasurable)
  exact .of_forall fun t => by simp [osc_norm]

def FT (γ : ℝ) (g : ℝ → ℂ) := ∫ u in Ioi (0:ℝ), g u*osc γ u

theorem ibp {g v : ℝ → ℂ} (hd : ∀ u, HasDerivAt g (v u) u)
    (hg : IntegrableOn g (Ioi (0:ℝ))) (hv : IntegrableOn v (Ioi (0:ℝ))) (γ : ℝ) :
    FT γ v + FT γ g*((γ:ℂ)*Complex.I) = -g 0 := by
  let b := (γ:ℂ)*Complex.I
  let F := fun u => g u*osc γ u
  let D := fun u => v u*osc γ u + (g u*osc γ u)*b
  have hD (u : ℝ) : HasDerivAt F (D u) u := by
    convert (hd u).mul (osc_deriv γ u) using 1; dsimp [D,b]; ring
  have hFi : IntegrableOn F (Ioi 0) := osc_int hg γ
  have hvi := osc_int hv γ
  have hDi : IntegrableOn D (Ioi 0) := hvi.add (hFi.mul_const b)
  have hlim := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a:=(0:ℝ)) (fun u _ => hD u) hDi hFi
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=(0:ℝ)) (fun u _ => hD u) hDi hlim
  change (∫ u in Ioi (0:ℝ), v u*osc γ u+F u*b) = _ at h
  rw [integral_add hvi (hFi.mul_const b),integral_mul_const] at h
  simpa [FT,F,osc,b] using h

theorem twice {g v a : ℝ → ℂ} (hd : ∀ u, HasDerivAt g (v u) u)
    (hd' : ∀ u, HasDerivAt v (a u) u) (hg : IntegrableOn g (Ioi (0:ℝ)))
    (hv : IntegrableOn v (Ioi (0:ℝ))) (ha : IntegrableOn a (Ioi (0:ℝ)))
    (h0 : g 0=0) {γ : ℝ} (hγ : γ ≠ 0) :
    ‖FT γ g‖ ≤ (‖v 0‖ + ∫ u in Ioi (0:ℝ), ‖a u‖)/γ^2 := by
  have h1 := ibp hd hg hv γ
  rw [h0,neg_zero] at h1
  have h2 := ibp hd' hv ha γ
  have he : FT γ g * (((γ:ℂ)*Complex.I)^2) = v 0+FT γ a := by
    linear_combination ((γ:ℂ)*Complex.I)*h1 - h2
  have hn := congrArg norm he
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,sq_abs] at hn
  apply (le_div_iff₀ (sq_pos_of_ne_zero hγ)).mpr
  rw [hn]
  apply (norm_add_le _ _).trans
  refine add_le_add le_rfl ?_
  exact (norm_integral_le_integral_norm _).trans_eq (by simp [osc_norm])
end
end AnchoredDecay
