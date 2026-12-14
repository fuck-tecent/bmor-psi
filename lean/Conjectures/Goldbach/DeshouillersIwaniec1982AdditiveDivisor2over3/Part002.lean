import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part001
import Conjectures.Goldbach.Ingham1926FourthMomentRiemannZeta.ExponentialSumsVanDerCorput

section
namespace DiAdditiveResearch.Stationary
open Set Real Complex MeasureTheory
noncomputable section

/-- Substitute the positive stationary coordinate into the reciprocal-linear phase.
The logarithmic measure dr/r becomes exactly 2 dy/sqrt(4+y²). -/
theorem stationary_integral {r₀ : ℝ} (hr : 0 < r₀) (lam a b : ℝ)
    (w : ℝ → ℂ) (hw : Continuous w) :
    (∫ r in radius r₀ a..radius r₀ b, (r⁻¹:ℝ) • w r *
      Complex.exp ((((lam*r₀/r + (lam/r₀)*r : ℝ):ℂ))*I)) =
    Complex.exp (((2*lam:ℝ):ℂ)*I) *
      ∫ y in a..b, ((2/rad y:ℝ) • w (radius r₀ y)) * Complex.exp (((lam*y^2:ℝ):ℂ)*I) := by
  let G (r : ℝ) := (r⁻¹:ℝ) • w r * Complex.exp (((lam*r₀/r+(lam/r₀)*r:ℝ):ℂ)*I)
  have hG : ContinuousOn G ((radius r₀) '' uIcc a b) := by
    rintro _ ⟨y,_,rfl⟩
    have hpos := (radius_pos hr y).ne'
    apply ContinuousAt.continuousWithinAt
    unfold G
    fun_prop (disch := assumption)
  have hc : ContinuousOn (fun y => 2*radius r₀ y / rad y) (uIcc a b) := by
    apply Continuous.continuousOn
    exact (continuous_const.mul (continuous_iff_continuousAt.mpr fun y => (radius_hasDerivAt r₀ y).continuousAt)).div
      (continuous_iff_continuousAt.mpr fun y => (rad_hasDerivAt y).continuousAt) fun y => (rad_pos y).ne'
  have hh := intervalIntegral.integral_deriv_smul_comp' (f := radius r₀)
    (f' := fun y => 2*radius r₀ y/rad y) (g := G) (a:=a) (b:=b)
    (fun y _ => radius_hasDerivAt r₀ y) hc hG
  change (∫ r in radius r₀ a..radius r₀ b, G r) = _
  rw [← hh,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ => ?_
  have harg := phase_in_chart hr lam y
  simp only [Function.comp_apply,G]
  rw [harg]
  simp only [Complex.ofReal_add,add_mul,Complex.exp_add,Complex.real_smul]
  push_cast
  have hn : (radius r₀ y:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (radius_pos hr y).ne'
  field_simp [hn]
  <;> ring

/-- The formula at actual positive endpoints, including the endpoints of the unit box. -/
theorem stationary_interval {r₀ lo hi : ℝ} (hr : 0 < r₀) (hl : 0 < lo) (hh : 0 < hi)
    (lam : ℝ) (w : ℝ → ℂ) (hw : Continuous w) :
    (∫ r in lo..hi, (r⁻¹:ℝ) • w r * Complex.exp (((lam*r₀/r+(lam/r₀)*r:ℝ):ℂ)*I)) =
    Complex.exp (((2*lam:ℝ):ℂ)*I) *
      ∫ y in ordinate r₀ lo..ordinate r₀ hi,
        ((2/rad y:ℝ) • w (radius r₀ y))*Complex.exp (((lam*y^2:ℝ):ℂ)*I) := by
  simpa only [radius_ordinate hr hl,radius_ordinate hr hh] using
    stationary_integral hr lam (ordinate r₀ lo) (ordinate r₀ hi) w hw
end
end DiAdditiveResearch.Stationary
end

section
namespace DiAdditiveResearch.Stationary
open Set Real Complex MeasureTheory HeathBrown1979
noncomputable section

def quadraticProfile (w : ℝ → ℂ) (r₀ lam : ℝ) : ℂ :=
  ∫ y in ordinate r₀ (1/2)..ordinate r₀ 4,
    ((2/rad y:ℝ) • w (radius r₀ y))*Complex.exp (((lam*y^2:ℝ):ℂ)*I)

/-- The stationary ray in the actual arithmetic Poisson kernel, with its
oscillation extracted before taking a norm. Both signs are covered. -/
theorem weilBox_stationary_form (F : ℝ → ℝ → ℂ) (hF : Continuous (Function.uncurry F))
    (c p s : ℝ) (hps : 0 < p/s) :
    weilBoxKernel F c p s =
      ∫ x in (1/2:ℝ)..4, let r₀ := Real.sqrt (p*x/s)
        Complex.exp (((c/x+2*s*r₀:ℝ):ℂ)*I) * quadraticProfile (F x) r₀ (s*r₀) := by
  let G (x r : ℝ) := ((r⁻¹:ℝ):ℂ)*F x r*Complex.exp (((c/x+p*x/r+s*r:ℝ):ℂ)*I)
  have hj : ContinuousOn (Function.uncurry G) (Icc (1/2:ℝ) 4 ×ˢ Icc (1/2:ℝ) 4) := by
    intro t ht
    have hx : t.1 ≠ 0 := by linarith [ht.1.1]
    have hr : t.2 ≠ 0 := by linarith [ht.2.1]
    have hFF : ContinuousAt (fun u : ℝ × ℝ => F u.1 u.2) t := hF.continuousAt
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun u : ℝ × ℝ => ((u.2⁻¹:ℝ):ℂ)*F u.1 u.2 *
      Complex.exp (((c/u.1+p*u.1/u.2+s*u.2:ℝ):ℂ)*I)) t
    fun_prop (disch := assumption)
  change (∫ r in (1/2:ℝ)..4, ∫ x in (1/2:ℝ)..4, G x r) = _
  rw [intervalIntegral_swap_of_continuousOn (by norm_num) (by norm_num) hj]
  refine intervalIntegral.integral_congr fun x hx => ?_
  rw [uIcc_of_le (by norm_num)] at hx
  have hx' : 0 < x := by linarith [hx.1]
  have hR : 0 < p*x/s := by rw [show p*x/s = (p/s)*x by ring]; exact mul_pos hps hx'
  let R := Real.sqrt (p*x/s)
  have hr : 0 < R := Real.sqrt_pos.mpr hR
  have hs : s ≠ 0 := fun hs => by simp [hs] at hps
  have hsq : R^2 = p*x/s := Real.sq_sqrt hR.le
  have hA : s*R*R = p*x := by
    calc s*R*R = R^2*s := by ring
         _ = _ := by rw [hsq,div_mul_cancel₀ _ hs]
  have hB : s*R/R = s := by field_simp
  have hw : Continuous (F x) := hF.comp (continuous_const.prodMk continuous_id)
  have hinner := stationary_interval hr (lo:=1/2) (hi:=4) (by norm_num) (by norm_num) (s*R) (F x) hw
  rw [hA,hB] at hinner
  change (∫ r in (1/2:ℝ)..4, G x r) =
    Complex.exp (((c/x+2*s*R:ℝ):ℂ)*I) * quadraticProfile (F x) R (s*R)
  calc _ = Complex.exp (((c/x:ℝ):ℂ)*I) *
           ∫ r in (1/2:ℝ)..4, (r⁻¹:ℝ) • F x r * Complex.exp (((p*x/r+s*r:ℝ):ℂ)*I) := by
             rw [← intervalIntegral.integral_const_mul]
             refine intervalIntegral.integral_congr fun r _ => ?_
             simp only [G,Complex.real_smul,Complex.ofReal_add,add_mul,Complex.exp_add]
             ring
       _ = _ := by
          rw [hinner]
          simp only [quadraticProfile,Complex.ofReal_add,add_mul,Complex.exp_add]
          push_cast
          ring_nf
end
end DiAdditiveResearch.Stationary
end

section
namespace DiAdditiveResearch
open MeasureTheory Complex Set
open scoped Topology
noncomputable section

/-- Uniform primitive estimate for the log-linear phase in the resonant
Bessel-transform integral (Deshouillers-Iwaniec, JLMS 1982, Lemma 6). -/
theorem log_linear_primitive {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 8*a)
    (v r : ℝ) (hr : r ≠ 0) :
    ‖∫ t in a..b, Complex.exp (((v*t+r*Real.log t : ℝ):ℂ)*I)‖ ≤
      64*a/Real.sqrt |r| := by
  let F' (t : ℝ) := v + r/t
  let F'' (t : ℝ) := -r/t^2
  have hpos (t : ℝ) (ht : t ∈ Icc a b) : 0 < t := ha.trans_le ht.1
  have hg := AnalyticNumberTheory.ExponentialSums.vanDerCorput_integral_second_deriv
    (F:=fun t => v*t+r*Real.log t) (F':=F') (F'':=F'') hab (r:=|r|/(8*a)^2)
    (by positivity)
    (fun t ht => by
      have h := ((hasDerivAt_id t).const_mul v).add ((Real.hasDerivAt_log (hpos t ht).ne').const_mul r)
      convert h using 1 <;> simp [F',id_eq,div_eq_mul_inv,Pi.add_def])
    (fun t ht => by
      have h := ((hasDerivAt_const t r).div (hasDerivAt_id t) (hpos t ht).ne').const_add v
      simpa [F',F'',id_eq] using h)
    (by
      unfold F''
      exact continuousOn_const.div (continuous_id.continuousOn.pow 2) (fun t ht => pow_ne_zero 2 (hpos t ht).ne'))
    (fun t ht => by
      dsimp [F'']
      rw [abs_div,abs_neg,abs_of_nonneg (sq_nonneg t)]
      apply div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos (hpos t ht))
      exact pow_le_pow_left₀ (hpos t ht).le (ht.2.trans hb) 2)
  refine hg.trans (le_of_eq ?_)
  rw [Real.sqrt_div (abs_nonneg _),Real.sqrt_sq (by positivity),div_div_eq_mul_div]
  ring

/-- Partial summation transfers the primitive estimate to complex amplitudes.
W bounds the endpoint and D bounds the first derivative on the interval. -/
theorem weighted_log_linear {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 8*a)
    (v r : ℝ) (hr : r ≠ 0) (w w' : ℝ → ℂ)
    (hw : ∀ t ∈ Icc a b, HasDerivAt w (w' t) t) (hc : ContinuousOn w' (Icc a b))
    {W D : ℝ} (hW : ‖w b‖ ≤ W) (hD : ∀ t ∈ Icc a b, ‖w' t‖ ≤ D) :
    ‖∫ t in a..b, w t * Complex.exp (((v*t+r*Real.log t:ℝ):ℂ)*I)‖ ≤
      (W+(b-a)*D) * (64*a/Real.sqrt |r|) := by
  let E (t:ℝ) := Complex.exp (((v*t+r*Real.log t:ℝ):ℂ)*I)
  let P (t:ℝ) := ∫ u in a..t, E u
  let B := 64*a/Real.sqrt |r|
  have he (t:ℝ) (ht:t ∈ Icc a b) : ContinuousAt E t := by
    have ht0 : t ≠ 0 := (ha.trans_le ht.1).ne'
    unfold E
    fun_prop (disch := assumption)
  have hcont : ContinuousOn E (Icc a b) := fun t ht => (he t ht).continuousWithinAt
  have hp (t:ℝ) (ht:t ∈ Icc a b) : HasDerivAt P (E t) t := by
    apply intervalIntegral.integral_hasDerivAt_right
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le ht.1]
      exact hcont.mono (Icc_subset_Icc_right ht.2)
    · exact (by unfold E; fun_prop : Measurable E).stronglyMeasurable.stronglyMeasurableAtFilter
    · exact he t ht
  have hpB (t:ℝ) (ht:t ∈ Icc a b) : ‖P t‖ ≤ B :=
    log_linear_primitive ha ht.1 (ht.2.trans hb) v r hr
  have hw1 (t:ℝ) (ht:t ∈ uIcc a b) := hw t (by rwa [uIcc_of_le hab] at ht)
  have hp1 (t:ℝ) (ht:t ∈ uIcc a b) := hp t (by rwa [uIcc_of_le hab] at ht)
  have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (fun x hx => (hw1 x hx).hasDerivWithinAt) (fun x hx => (hp1 x hx).hasDerivWithinAt)
    ((show ContinuousOn w' (uIcc a b) by rwa [uIcc_of_le hab]).intervalIntegrable)
    ((show ContinuousOn E (uIcc a b) by rwa [uIcc_of_le hab]).intervalIntegrable)
  change ‖∫ t in a..b, w t * E t‖ ≤ _
  rw [parts,show P a = 0 by simp [P],mul_zero,sub_zero]
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD b (right_mem_Icc.mpr hab))
  have htail : ‖∫ t in a..b, w' t * P t‖ ≤ D*B*(b-a) := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (C:=D*B)
      (f:=fun t => w' t * P t) (fun t ht => by
        rw [uIoc_of_le hab] at ht
        exact (norm_mul _ _).le.trans (mul_le_mul (hD t ⟨ht.1.le,ht.2⟩) (hpB t ⟨ht.1.le,ht.2⟩)
          (norm_nonneg _) hD0))
    simpa [abs_of_nonneg (sub_nonneg.mpr hab),mul_comm] using h
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  calc _ ≤ W*B + D*B*(b-a) := add_le_add (mul_le_mul hW (hpB b (right_mem_Icc.mpr hab)) (norm_nonneg _)
        ((norm_nonneg _).trans hW)) htail
       _ = _ := by dsimp [B]; ring

end
end DiAdditiveResearch
end
