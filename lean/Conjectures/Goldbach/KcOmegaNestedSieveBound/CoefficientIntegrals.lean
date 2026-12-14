import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

namespace KcNestedSieve

open Filter Set MeasureTheory intervalIntegral
open scoped Interval

noncomputable section

private lemma log_cubic_upper {u : ℝ} (hu : 0 ≤ u) :
    Real.log (1 + u) ≤ u - u ^ 2 / 2 + u ^ 3 / 3 := by
  let f (x : ℝ) := x - x ^ 2 / 2 + x ^ 3 / 3 - Real.log (1 + x)
  have hf (x : ℝ) (hx : 0 ≤ x) : HasDerivAt f (x ^ 3 / (1 + x)) x := by
    have h0 : 1 + x ≠ 0 := by linarith
    have hId : HasDerivAt (fun y : ℝ => y) 1 x := hasDerivAt_id x
    have hLog := (Real.hasDerivAt_log h0).comp x ((hasDerivAt_const x (1 : ℝ)).add hId)
    convert (((hId.sub ((hId.pow 2).div_const 2)).add ((hId.pow 3).div_const 3)).sub hLog)
      using 1
    all_goals first | rfl | (try simp only [id_eq, zero_add, mul_one]; field_simp; ring)
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
    · exact fun x hx => (hf x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hf x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : 0 ≤ x := interior_subset hx
      rw [(hf x hx').deriv]
      positivity
  have h0 : (0 : ℝ) ∈ Ici 0 := Set.mem_Ici.mpr le_rfl
  have h := hm h0 hu hu
  simpa [f, sub_nonneg] using h

private lemma log_quadratic_lower {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  refine le_trans ?_ (Real.le_log_one_add_of_nonneg hu)
  apply (le_div_iff₀ (by linarith : 0 < u + 2)).mpr
  nlinarith [pow_nonneg hu 3]

lemma upper_integral_rational :
    (∫ u : ℝ in 0..(1 / 4 : ℝ), Real.log (1 + u) / (2 + u)) ≤ 39521 / 2949120 := by
  let F (u : ℝ) := u ^ 6 / 144 - 7 * u ^ 5 / 240 + 5 * u ^ 4 / 48 - u ^ 3 / 6 + u ^ 2 / 4
  let f (u : ℝ) := (u - u ^ 2 / 2 + u ^ 3 / 3) * (1 / 2 - u / 4 + u ^ 2 / 8)
  have h₀ : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hg (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (1 / 4)) : 0 < 2 + u := by linarith [hu.1]
  have hcont :
      ContinuousOn (fun u : ℝ => Real.log (1 + u) / (2 + u)) (Icc (0 : ℝ) (1 / 4)) := by
    refine (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) ?_).div
      (continuousOn_const.add continuousOn_id) (fun u hu => (hg u hu).ne')
    intro u hu
    show 1 + u ≠ 0
    linarith [hu.1]
  have hf : Continuous f := by unfold f; fun_prop
  have hprim : ∀ u : ℝ, HasDerivAt F (f u) u := by
    intro u
    have h := hasDerivAt_id u
    convert (((((h.pow 6).div_const 144).sub (((h.pow 5).const_mul 7).div_const 240)).add
      (((h.pow 4).const_mul 5).div_const 48)).sub ((h.pow 3).div_const 6)).add
      ((h.pow 2).div_const 4) using 1
    all_goals first | rfl | (simp only [f, id_eq]; ring)
  have hFin := integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1 / 4)
    (fun u _ => hprim u) (hf.intervalIntegrable _ _)
  calc
    _ ≤ ∫ u : ℝ in 0..(1 / 4 : ℝ), f u := by
      refine integral_mono_on h₀ (hcont.intervalIntegrable_of_Icc h₀) (hf.intervalIntegrable _ _) ?_
      intro u hu
      have hlog := log_cubic_upper hu.1
      have hp : 0 ≤ u - u ^ 2 / 2 + u ^ 3 / 3 :=
        (Real.log_nonneg (by linarith [hu.1])).trans hlog
      have hrec : (2 + u)⁻¹ ≤ 1 / 2 - u / 4 + u ^ 2 / 8 := by
        apply (inv_le_iff_one_le_mul₀ (hg u hu)).mpr
        nlinarith [pow_nonneg hu.1 3]
      unfold f
      rw [div_eq_mul_inv]
      exact mul_le_mul hlog hrec (inv_nonneg.mpr (hg u hu).le) hp
    _ = F (1 / 4) - F 0 := hFin
    _ = _ := by norm_num [F]

def lowerKernel (u : ℝ) : ℝ :=
  (13 / 8) * Real.log (1 + u) / ((2 + u) * (5 / 4 - u))

lemma lower_integral_rational :
    (11377 / 624624 : ℝ) ≤ ∫ u : ℝ in (3 / 44 : ℝ)..(1 / 4 : ℝ), lowerKernel u := by
  let F (u : ℝ) := -3993 * u ^ 4 / 132496 - 121 * u ^ 3 / 4368 + 42955 * u ^ 2 / 132496
  let f (u : ℝ) := (13 / 8) * (u - u ^ 2 / 2) *
    ((1183 / 484 : ℝ)⁻¹ + (39 / 44) * (u - 3 / 44) / (1183 / 484 : ℝ) ^ 2)
  let V (u : ℝ) := (2 + u) * (5 / 4 - u)
  have h₀ : (3 / 44 : ℝ) ≤ 1 / 4 := by norm_num
  have hv (u : ℝ) (hu : u ∈ Icc (3 / 44 : ℝ) (1 / 4)) : 0 < V u := by
    unfold V
    exact mul_pos (by linarith [hu.1]) (by linarith [hu.2])
  have hcont : ContinuousOn lowerKernel (Icc (3 / 44 : ℝ) (1 / 4)) := by
    unfold lowerKernel
    refine (continuousOn_const.mul (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id) ?_)).div
      (by fun_prop) (fun u hu => (hv u hu).ne')
    intro u hu
    show 1 + u ≠ 0
    linarith [hu.1]
  have hf : Continuous f := by unfold f; fun_prop
  have hprim : ∀ u : ℝ, HasDerivAt F (f u) u := by
    intro u
    have h := hasDerivAt_id u
    convert ((((h.pow 4).const_mul (-3993)).div_const 132496).sub
      (((h.pow 3).const_mul 121).div_const 4368)).add (((h.pow 2).const_mul 42955).div_const 132496) using 1
    all_goals first | rfl | (simp only [f, id_eq]; ring)
  have hFin := integral_eq_sub_of_hasDerivAt (a := (3 / 44 : ℝ)) (b := 1 / 4)
    (fun u _ => hprim u) (hf.intervalIntegrable _ _)
  calc
    _ = F (1 / 4) - F (3 / 44) := by norm_num [F]
    _ = ∫ u : ℝ in (3 / 44 : ℝ)..(1 / 4 : ℝ), f u := hFin.symm
    _ ≤ _ := by
      refine integral_mono_on h₀ (hf.intervalIntegrable _ _) (hcont.intervalIntegrable_of_Icc h₀) ?_
      intro u hu
      have hu₀ : 0 ≤ u := by linarith [hu.1]
      have hpoly : 0 ≤ u - u ^ 2 / 2 := by nlinarith [mul_nonneg hu₀ (show 0 ≤ 2 - u by linarith [hu.2])]
      have hV : (39 / 44) * (u - 3 / 44) ≤ 1183 / 484 - V u := by
        unfold V
        nlinarith [sq_nonneg (u - 3 / 44)]
      have hC : 0 < (1183 / 484 : ℝ) := by norm_num
      have hVpos := hv u hu
      have hW : 0 ≤ (39 / 44) * (u - 3 / 44) := by exact mul_nonneg (by norm_num) (sub_nonneg.mpr hu.1)
      have hInv : (1183 / 484 : ℝ)⁻¹ ≤ (V u)⁻¹ := by
        exact inv_anti₀ hVpos (by linarith)
      have hInv' : (1183 / 484 : ℝ)⁻¹ + (39 / 44) * (u - 3 / 44) / (1183 / 484 : ℝ) ^ 2 ≤ (V u)⁻¹ := by
        calc
          _ = (1183 / 484 : ℝ)⁻¹ + (39 / 44) * (u - 3 / 44) *
              ((1183 / 484 : ℝ)⁻¹ * (1183 / 484 : ℝ)⁻¹) := by ring
          _ ≤ (1183 / 484 : ℝ)⁻¹ + ((1183 / 484 : ℝ) - V u) *
              ((1183 / 484 : ℝ)⁻¹ * (V u)⁻¹) := by
            apply add_le_add le_rfl
            exact mul_le_mul hV (mul_le_mul_of_nonneg_left hInv (inv_nonneg.mpr hC.le))
              (by positivity) (hW.trans hV)
          _ = _ := by field_simp [hVpos.ne']; ring
      change f u ≤ (13 / 8) * Real.log (1 + u) / V u
      unfold f
      rw [div_eq_mul_inv]
      have hscale : 0 ≤ (13 / 8 : ℝ) := by norm_num
      exact mul_le_mul (mul_le_mul_of_nonneg_left (log_quadratic_lower hu₀) hscale)
        hInv' (by positivity) (mul_nonneg hscale (Real.log_nonneg (by linarith)))

lemma pair_constant_with_slack :
    (2 / (4999 / 10000 : ℝ) * (1 + 39521 / 2949120 - 11377 / 624624) +
      (10001 / 10000) * (21 / 5) * (13 / (3993 * (4999 / 10000))) / 2 + 1 / 10000) /
        (1 - 1 / 20000) < 3997 / 1000 := by
  norm_num

end
end KcNestedSieve

