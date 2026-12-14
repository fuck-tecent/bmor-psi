import Conjectures.Tfc.Tf029.AlphaZeroStrictScalar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Adapted from the Goldbach Proofs TFC v4.32.1 reference archive.
-- Archive SHA-256 b1f082414b94cc6c0210d0cf51048eb5cbfed47415b2aca43a0674907a70a9e0.


/-!
# Actual threshold profile error controlled by the source deficit

F040, strict shape-proof Section 2. The threshold is literally 1/2. The
pointwise near-one estimate is combined with the already-proved global
coercivity; neither an Lp error bound nor a measure bound is a premise.
The actual infinite-volume integral consumer proves both error integrands
integrable and controls the sum of their L2 and Lq integral errors. No
pointwise-measurable representative is required: the threshold map is
composed with the original a.e.-measurable profile.
-/

noncomputable section
open MeasureTheory Filter

namespace TfcTf000.AlphaZero

def phaseStep (v : ℝ) : ℝ := if (1 / 2 : ℝ) < v then 1 else 0

def phaseProfile {N : ℕ} (w : Profile N) : Profile N := fun x => phaseStep (w x)

def phaseError (q v : ℝ) : ℝ := |v - phaseStep v| ^ 2 + |v - phaseStep v| ^ q

def phaseErrorConstant (q : ℝ) : ℝ := 9 + (3 : ℝ) ^ q

theorem phaseStep_measurable : Measurable phaseStep :=
  Measurable.ite measurableSet_Ioi measurable_const measurable_const

theorem phaseError_measurable (q : ℝ) : Measurable (phaseError q) := by
  have he : Measurable (fun v : ℝ => v - phaseStep v) := measurable_id.sub phaseStep_measurable
  exact (he.abs.pow_const (2 : ℕ)).add (he.abs.pow measurable_const)

theorem phaseProfile_aestronglyMeasurable {N : ℕ} {w : Profile N}
    (hw : AEStronglyMeasurable w (lebesgue N)) :
    AEStronglyMeasurable (phaseProfile w) (lebesgue N) :=
  (phaseStep_measurable.comp_aemeasurable' hw.aemeasurable).aestronglyMeasurable

theorem phaseError_nonneg (q v : ℝ) : 0 ≤ phaseError q v := by
  exact add_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) q)

theorem phaseErrorConstant_pos (q : ℝ) : 0 < phaseErrorConstant q := by
  exact add_pos_of_pos_of_nonneg (by norm_num : (0 : ℝ) < 9) (Real.rpow_nonneg (by norm_num) q)

theorem phase_distance_le_three_mul {v : ℝ} (hv : 0 ≤ v) : |v - phaseStep v| ≤ 3 * v := by
  by_cases hvh : (1 / 2 : ℝ) < v
  · rw [phaseStep, if_pos hvh]
    calc
      |v - 1| ≤ |v| + |(1 : ℝ)| := abs_sub _ _
      _ ≤ 3 * v := by rw [abs_of_nonneg hv, abs_one]; linarith
  · rw [phaseStep, if_neg hvh, sub_zero, abs_of_nonneg hv]
    linarith

theorem phaseError_weight_bound {q v : ℝ} (hq : 2 ≤ q) (hv : 0 ≤ v) :
    phaseError q v ≤ phaseErrorConstant q * (v ^ 2 + v ^ q) := by
  have hd := phase_distance_le_three_mul hv
  have h2 : |v - phaseStep v| ^ 2 ≤ 9 * v ^ 2 := by
    nlinarith [mul_self_le_mul_self (abs_nonneg (v - phaseStep v)) hd]
  have hq0 : 0 ≤ q := (by norm_num : (0 : ℝ) ≤ 2).trans hq
  have hp : |v - phaseStep v| ^ q ≤ (3 : ℝ) ^ q * v ^ q := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hv]
    exact Real.rpow_le_rpow (abs_nonneg _) hd hq0
  have hvq := Real.rpow_nonneg hv q
  have hcq := Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) q
  unfold phaseError phaseErrorConstant
  nlinarith [mul_nonneg hcq (sq_nonneg v)]

/-- Close to one, the Lq error is at most the squared error. A mass weight
pays the near-one region's size on the actual infinite Euclidean measure. -/
theorem phaseError_near_one {q v delta : ℝ} (hq : 2 ≤ q) (hv : 0 ≤ v)
    (hd : 0 < delta) (hdhalf : delta < (1 / 2 : ℝ)) (hnear : |v - 1| < delta) :
    phaseError q v ≤ 8 * delta ^ 2 * v ^ 2 := by
  have hvh : (1 / 2 : ℝ) < v := by
    have hl := (abs_lt.mp hnear).1
    linarith
  have hstep : phaseStep v = 1 := by simp only [phaseStep, if_pos hvh]
  have habs1 : |v - 1| ≤ 1 := by linarith
  have hp : |v - 1| ^ q ≤ |v - 1| ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) habs1 (by norm_num) hq
  have hsq : |v - 1| ^ 2 ≤ delta ^ 2 := by nlinarith [abs_nonneg (v - 1)]
  have hvweight : 0 ≤ delta ^ 2 * (4 * v ^ 2 - 1) := by
    apply mul_nonneg (sq_nonneg delta)
    nlinarith
  unfold phaseError
  rw [hstep]
  nlinarith

/-- The constant is derived from genuine scalar coercivity at this delta. -/
theorem phaseError_deficit_bound {q s delta : ℝ} (hs : 2 < s) (hsq : s < q)
    (hd : 0 < delta) (hdhalf : delta < (1 / 2 : ℝ)) :
    ∃ C > 0, ∀ v : ℝ, 0 ≤ v →
      phaseError q v ≤ 8 * delta ^ 2 * v ^ 2 + C * scalarDeficit q s v := by
  obtain ⟨c, hc, hcoerce⟩ := scalarDeficit_coercive_away_one hs hsq hd
  have hq : 2 < q := hs.trans hsq
  have hK := phaseErrorConstant_pos q
  refine ⟨phaseErrorConstant q / c, div_pos hK hc, ?_⟩
  intro v hv
  have hPhi := scalarDeficit_nonneg hq hs.le hsq.le hv
  by_cases hn : |v - 1| < delta
  · have hnear := phaseError_near_one hq.le hv hd hdhalf hn
    exact hnear.trans (le_add_of_nonneg_right (mul_nonneg (div_pos hK hc).le hPhi))
  · have hweights : v ^ 2 + v ^ q ≤ scalarDeficit q s v / c :=
      (le_div_iff₀ hc).2 (by nlinarith [hcoerce v hv (le_of_not_gt hn)])
    have hfar := (phaseError_weight_bound hq.le hv).trans (mul_le_mul_of_nonneg_left hweights hK.le)
    have hmass : 0 ≤ 8 * delta ^ 2 * v ^ 2 := by positivity
    calc
      phaseError q v ≤ phaseErrorConstant q * (scalarDeficit q s v / c) := hfar
      _ = (phaseErrorConstant q / c) * scalarDeficit q s v := by ring
      _ ≤ _ := le_add_of_nonneg_left hmass

private theorem phase_error_integral_bound_of_scalar {params : Parameters}
    (hp : params.IsAdmissible) {w : Profile params.N}
    (hw : AdmissibleFunction params w) (hwn : NonnegativeAE w) {s delta C : ℝ}
    (hs : 2 < s) (hsq : s < params.q) (hA : massL2 w = 1)
    (hscalar : ∀ v : ℝ, 0 ≤ v → phaseError params.q v ≤
      8 * delta ^ 2 * v ^ 2 + C * scalarDeficit params.q s v) :
    Integrable (fun x => |(w - phaseProfile w) x| ^ 2) (lebesgue params.N) ∧
      Integrable (absPow params.q (w - phaseProfile w)) (lebesgue params.N) ∧
      massL2 (w - phaseProfile w) + localLq params.q (w - phaseProfile w) ≤
        8 * delta ^ 2 + C * (∫ x, scalarDeficit params.q s |w x| ∂lebesgue params.N) := by
  have hPhi := scalarDeficit_integrable hp hw hs.le hsq.le
  have hmass := hw.massL2_integrable
  have hmajor : Integrable (fun x => 8 * delta ^ 2 * |w x| ^ 2 +
      C * scalarDeficit params.q s |w x|) (lebesgue params.N) :=
    ((hmass.const_mul (8 * delta ^ 2)).add (hPhi.const_mul C)).congr
      (Eventually.of_forall fun x => rfl)
  have hmeas : AEStronglyMeasurable (fun x => phaseError params.q (w x)) (lebesgue params.N) :=
    ((phaseError_measurable params.q).comp_aemeasurable' hw.1.aemeasurable).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂lebesgue params.N, phaseError params.q (w x) ≤
      8 * delta ^ 2 * |w x| ^ 2 + C * scalarDeficit params.q s |w x| := by
    filter_upwards [hwn] with x hx
    simpa only [abs_of_nonneg hx] using hscalar (w x) hx
  have hEI : Integrable (fun x => phaseError params.q (w x)) (lebesgue params.N) := by
    apply hmajor.mono' hmeas
    filter_upwards [hbound] with x hx
    change ‖phaseError params.q (w x)‖ ≤ 8 * delta ^ 2 * |w x| ^ 2 + C * scalarDeficit params.q s |w x|
    simpa only [Real.norm_eq_abs, abs_of_nonneg (phaseError_nonneg params.q (w x))] using hx
  have hdiff : AEStronglyMeasurable (w - phaseProfile w) (lebesgue params.N) :=
    hw.1.aestronglyMeasurable.sub (phaseProfile_aestronglyMeasurable hw.1.aestronglyMeasurable)
  have h2I : Integrable (fun x => |(w - phaseProfile w) x| ^ 2) (lebesgue params.N) := by
    have hm : AEStronglyMeasurable (fun x => |(w - phaseProfile w) x| ^ 2) (lebesgue params.N) :=
      (hdiff.aemeasurable.abs.pow_const (2 : ℕ)).aestronglyMeasurable
    apply hEI.mono' hm
    exact Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs, abs_pow, abs_abs, phaseError, Pi.sub_apply, phaseProfile]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) params.q)
  have hqI : Integrable (absPow params.q (w - phaseProfile w)) (lebesgue params.N) := by
    have hm : AEStronglyMeasurable (absPow params.q (w - phaseProfile w)) (lebesgue params.N) :=
      (hdiff.aemeasurable.abs.pow_const params.q).aestronglyMeasurable
    apply hEI.mono' hm
    exact Eventually.of_forall fun x => by
      simp only [Real.norm_eq_abs, absPow, phaseError, Pi.sub_apply, phaseProfile,
        abs_of_nonneg (Real.rpow_nonneg (abs_nonneg (w x - phaseStep (w x))) params.q)]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have hle := integral_mono_ae hEI hmajor hbound
  have herr : (∫ x, phaseError params.q (w x) ∂lebesgue params.N) =
      massL2 (w - phaseProfile w) + localLq params.q (w - phaseProfile w) := by
    have h2I' : Integrable (fun x => |w x - phaseStep (w x)| ^ 2) (lebesgue params.N) :=
      h2I.congr (Eventually.of_forall fun x => rfl)
    have hqI' : Integrable (fun x => |w x - phaseStep (w x)| ^ params.q) (lebesgue params.N) :=
      hqI.congr (Eventually.of_forall fun x => rfl)
    rw [show (fun x => phaseError params.q (w x)) = fun x => |w x - phaseStep (w x)| ^ 2 +
      |w x - phaseStep (w x)| ^ params.q from rfl, integral_add h2I' hqI']
    rfl
  rw [herr, integral_add (hmass.const_mul (8 * delta ^ 2)) (hPhi.const_mul C),
    integral_const_mul, integral_const_mul] at hle
  change massL2 (w - phaseProfile w) + localLq params.q (w - phaseProfile w) ≤
    8 * delta ^ 2 * massL2 w + C * (∫ x, scalarDeficit params.q s |w x| ∂lebesgue params.N) at hle
  rw [hA, mul_one] at hle
  exact ⟨h2I, hqI, hle⟩

/-- Actual integral errors are finite, and their common bound is derived
from the source deficit; no threshold-set volume input is inserted. -/
theorem normalized_phase_error_bound {params : Parameters} (hp : params.IsAdmissible)
    {w : Profile params.N} (hw : AdmissibleFunction params w) (hwn : NonnegativeAE w)
    {s delta : ℝ} (hs : 2 < s) (hsq : s < params.q)
    (hA : massL2 w = 1) (hd : 0 < delta) (hdhalf : delta < (1 / 2 : ℝ)) :
    ∃ C > 0,
      Integrable (fun x => |(w - phaseProfile w) x| ^ 2) (lebesgue params.N) ∧
      Integrable (absPow params.q (w - phaseProfile w)) (lebesgue params.N) ∧
      massL2 (w - phaseProfile w) + localLq params.q (w - phaseProfile w) ≤
        8 * delta ^ 2 + C * (∫ x, scalarDeficit params.q s |w x| ∂lebesgue params.N) := by
  obtain ⟨C, hC, hscalar⟩ := phaseError_deficit_bound hs hsq hd hdhalf
  exact ⟨C, hC, phase_error_integral_bound_of_scalar hp hw hwn hs hsq hA hscalar⟩

/-- One scalar constant controls every original Euclidean dimension,
parameter tuple with this q, and admissible normalized nonnegative profile.
The constant is obtained before any parameter/profile is selected. -/
theorem normalized_phase_error_bound_uniform {q s delta : ℝ} (hs : 2 < s)
    (hsq : s < q) (hd : 0 < delta) (hdhalf : delta < (1 / 2 : ℝ)) :
    ∃ C > 0, ∀ params : Parameters, params.q = q → params.IsAdmissible →
      ∀ w : Profile params.N, AdmissibleFunction params w → NonnegativeAE w → massL2 w = 1 →
        Integrable (fun x => |(w - phaseProfile w) x| ^ 2) (lebesgue params.N) ∧
        Integrable (absPow q (w - phaseProfile w)) (lebesgue params.N) ∧
        massL2 (w - phaseProfile w) + localLq q (w - phaseProfile w) ≤
          8 * delta ^ 2 + C * (∫ x, scalarDeficit q s |w x| ∂lebesgue params.N) := by
  obtain ⟨C, hC, hscalar⟩ := phaseError_deficit_bound hs hsq hd hdhalf
  refine ⟨C, hC, ?_⟩
  intro params hqeq hp w hw hwn hA
  have hsqP : s < params.q := by simpa only [hqeq] using hsq
  have hscalarP : ∀ v : ℝ, 0 ≤ v → phaseError params.q v ≤
      8 * delta ^ 2 * v ^ 2 + C * scalarDeficit params.q s v := by
    simpa only [hqeq] using hscalar
  simpa only [hqeq] using phase_error_integral_bound_of_scalar hp hw hwn hs hsqP hA hscalarP

end TfcTf000.AlphaZero
