import Conjectures.Goldbach.DeshouillersIwaniec1982AdditiveDivisor2over3.Part002

section
namespace DiAdditiveResearch.Stationary
open MeasureTheory Complex Set
open scoped Topology
noncomputable section

theorem quadratic_primitive {a b : ℝ} (hab : a ≤ b) (v : ℝ) (hv : v ≠ 0) :
    ‖∫ t in a..b, Complex.exp (((v*t^2:ℝ):ℂ)*I)‖ ≤ 8/Real.sqrt |v| := by
  apply AnalyticNumberTheory.ExponentialSums.vanDerCorput_integral_second_deriv
    (F:= fun t => v*t^2) (F':= fun t => (2*v)*t) (F'':=fun _ => 2*v) hab (abs_pos.mpr hv)
  · intro t _
    convert (hasDerivAt_pow 2 t).const_mul v using 1 <;> norm_num <;> ring
  · intro t _
    simpa using (hasDerivAt_id t).const_mul (2*v)
  · exact continuousOn_const
  · intro t _
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [abs_nonneg v]

theorem weighted_quadratic {a b : ℝ} (hab : a ≤ b)
    (v : ℝ) (hv : v ≠ 0) (w w' : ℝ → ℂ)
    (hw : ∀ t ∈ Icc a b, HasDerivAt w (w' t) t) (hc : ContinuousOn w' (Icc a b))
    {W D : ℝ} (hW : ‖w b‖ ≤ W) (hD : ∀ t ∈ Icc a b, ‖w' t‖ ≤ D) :
    ‖∫ t in a..b, w t * Complex.exp (((v*t^2:ℝ):ℂ)*I)‖ ≤
      (W+(b-a)*D) * (8/Real.sqrt |v|) := by
  let E (t:ℝ) := Complex.exp (((v*t^2:ℝ):ℂ)*I)
  let P (t:ℝ) := ∫ u in a..t, E u
  let B := 8/Real.sqrt |v|
  have he (t:ℝ) (ht:t ∈ Icc a b) : ContinuousAt E t := by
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
    quadratic_primitive ht.1 v hv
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
end DiAdditiveResearch.Stationary
end

section
namespace DiAdditiveResearch.Stationary
open Set MeasureTheory Complex Filter
open scoped Topology ContDiff
noncomputable section

set_option maxHeartbeats 850000 in
def wave (v y : ℝ) := Complex.exp (((v*y^2:ℝ):ℂ)*I)
set_option maxHeartbeats 850000 in
def moment (a b v : ℝ) (j : ℕ) (w : ℝ → ℂ) :=
  ∫ y in a..b, (y:ℂ)^(2*j)*w y*wave v y
set_option maxHeartbeats 850000 in
def lowerWeight (j : ℕ) (w : ℝ → ℂ) (y : ℝ) : ℂ :=
  ((2*j+1:ℕ):ℂ)*w y+(y:ℂ)*deriv w y

set_option maxHeartbeats 850000 in
theorem wave_hasDerivAt (v y : ℝ) :
    HasDerivAt (wave v) ((2*I*v)*(y:ℂ)*wave v y) y := by
  have hd := (((hasDerivAt_pow 2 y).const_mul v).ofReal_comp.mul_const I).cexp
  change HasDerivAt (wave v) _ y at hd
  convert hd using 1 <;> simp [wave] <;> push_cast <;> ring
set_option maxHeartbeats 850000 in
theorem lowerWeight_smooth (j : ℕ) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (lowerWeight j w) := by
  unfold lowerWeight
  exact (contDiff_const.mul hw).add (Complex.ofRealCLM.contDiff.mul (contDiff_infty_iff_deriv.mp hw).2)
set_option maxHeartbeats 850000 in
theorem lowerWeight_zero {u : ℝ} (j : ℕ) {w : ℝ → ℂ} (hw : w =ᶠ[𝓝 u] 0) :
    lowerWeight j w =ᶠ[𝓝 u] 0 := by
  have hd := hw.deriv
  filter_upwards [hw,hd] with y hy hdy
  simp [lowerWeight,hy,hdy]

set_option maxHeartbeats 850000 in
/-- One reduction of an even quadratic moment, without division at the critical point. -/
theorem moment_step (a b v : ℝ) (j : ℕ) (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w)
    (ha : w a = 0) (hb : w b = 0) :
    (2*I*v)*moment a b v (j+1) w = -moment a b v j (lowerWeight j w) := by
  let U (y : ℝ) := (y:ℂ)^(2*j+1)*w y
  have hU (y : ℝ) : HasDerivAt U ((y:ℂ)^(2*j)*lowerWeight j w y) y := by
    have hd := ((Complex.ofRealCLM.hasDerivAt (x:=y)).pow (2*j+1)).mul
      ((hw.differentiable (by simp) y).hasDerivAt)
    change HasDerivAt U _ y at hd
    convert hd using 1
    simp only [lowerWeight,Pi.pow_apply,Nat.add_sub_cancel,pow_succ,Complex.ofRealCLM_apply]
    push_cast
    ring
  have hC : Continuous (wave v) := continuous_iff_continuousAt.mpr fun y => (wave_hasDerivAt v y).continuousAt
  have hL := (lowerWeight_smooth j hw).continuous
  have hInt := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt
    (fun y (_ : y ∈ uIcc a b) => (hU y).hasDerivWithinAt)
    (fun y (_ : y ∈ uIcc a b) => (wave_hasDerivAt v y).hasDerivWithinAt)
    (((Complex.continuous_ofReal.pow (2*j)).mul hL).intervalIntegrable a b)
    (((continuous_const.mul Complex.continuous_ofReal).mul hC).intervalIntegrable a b)
  have hu : U a = 0 := by simp [U,ha]
  have hv : U b = 0 := by simp [U,hb]
  rw [hu,hv,zero_mul,zero_mul,sub_zero,zero_sub] at hInt
  calc _ = ∫ y in a..b, U y*((2*I*v)*(y:ℂ)*wave v y) := by
             unfold moment
             rw [← intervalIntegral.integral_const_mul]
             apply intervalIntegral.integral_congr
             intro y _
             dsimp [U]
             rw [show 2*(j+1) = 2*j+1+1 by omega,pow_succ]
             ring
       _ = _ := hInt

set_option maxHeartbeats 850000 in
def lowerAll : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, w => w
  | j+1,w => lowerAll j (lowerWeight j w)

set_option maxHeartbeats 850000 in
theorem moment_identity (a b v : ℝ) (j : ℕ) (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w)
    (ha : w =ᶠ[𝓝 a] 0) (hb : w =ᶠ[𝓝 b] 0) :
    (-(2*I*v))^j * moment a b v j w = moment a b v 0 (lowerAll j w) := by
  induction j generalizing w with
  | zero => simp [lowerAll]
  | succ j ih =>
    rw [lowerAll, ← ih _ (lowerWeight_smooth j hw) (lowerWeight_zero j ha) (lowerWeight_zero j hb)]
    have h := moment_step a b v j w hw ha.eq_of_nhds hb.eq_of_nhds
    rw [pow_succ,mul_assoc,neg_mul,h,neg_neg]
end
end DiAdditiveResearch.Stationary
end

section
namespace DiAdditiveResearch.Stationary
open Complex MeasureTheory Filter Set
open scoped ContDiff Topology
noncomputable section

theorem moment_frequency_derivative (a b v : ℝ) (j : ℕ) {w : ℝ → ℂ} (hw : Continuous w) :
    HasDerivAt (fun u => moment a b u j w) (I * moment a b v (j+1) w) v := by
  let A (y : ℝ) := (y:ℂ)^(2*j)*w y
  let B (y : ℝ) := I*(y:ℂ)^(2*(j+1))*w y
  have ha : Continuous A := (Complex.continuous_ofReal.pow _).mul hw
  have hb : Continuous B := (continuous_const.mul (Complex.continuous_ofReal.pow _)).mul hw
  have hc (u : ℝ) : Continuous (wave u) := continuous_iff_continuousAt.mpr fun y => (wave_hasDerivAt u y).continuousAt
  have hd (u y : ℝ) : HasDerivAt (fun t => A y*wave t y) (B y*wave u y) u := by
    have he := (((((hasDerivAt_id u).mul_const (y^2)).ofReal_comp).mul_const I).cexp).const_mul (A y)
    change HasDerivAt (fun t => A y*wave t y) _ u at he
    convert he using 1
    simp [A,B,wave,id_eq,show 2*(j+1) = 2*j+2 by omega,pow_add]
    <;> ring
  have hD := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (F:=fun u y => A y*wave u y) (F':=fun u y => B y*wave u y) (a:=a) (b:=b)
    (s:=Set.univ) (bound:=fun y => ‖B y‖) (x₀:=v) Filter.univ_mem
    (Eventually.of_forall fun u => (ha.mul (hc u)).aestronglyMeasurable)
    ((ha.mul (hc v)).intervalIntegrable _ _) ((hb.mul (hc v)).aestronglyMeasurable)
    (Eventually.of_forall fun y _ u _ => by
      simp only [norm_mul,wave,Complex.norm_exp_ofReal_mul_I,mul_one,le_refl])
    (hb.norm.intervalIntegrable a b)
    (Eventually.of_forall fun y _ u _ => hd u y)).2
  change HasDerivAt (fun u => moment a b u j w) _ v at hD
  convert hD using 1
  unfold moment
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only [B]
  ring

theorem quadratic_frequency_jets (a b : ℝ) (j : ℕ) {w : ℝ → ℂ} (hw : Continuous w) :
    iteratedDeriv j (fun v => moment a b v 0 w) = fun v => Complex.I^j * moment a b v j w := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    funext v
    rw [((moment_frequency_derivative a b v j hw).const_mul (Complex.I^j)).deriv,pow_succ]
    ring

theorem lowerAll_smooth (j : ℕ) {w : ℝ → ℂ} (hw : ContDiff ℝ ∞ w) :
    ContDiff ℝ ∞ (lowerAll j w) := by
  induction j generalizing w with
  | zero => exact hw
  | succ j ih => exact ih (lowerWeight_smooth j hw)

/-- A smooth compact amplitude on a fixed integration interval yields a quadratic
stationary-phase symbol: every derivative in v gains one power of |v|. -/
theorem quadratic_symbol_bound {a b : ℝ} (hab : a ≤ b) (j : ℕ) (w : ℝ → ℂ) (hw : ContDiff ℝ ∞ w)
    (ha : w =ᶠ[𝓝 a] 0) (hb : w =ᶠ[𝓝 b] 0) {D : ℝ}
    (hD : ∀ t ∈ Icc a b, ‖deriv (lowerAll j w) t‖ ≤ D) (v : ℝ) (hv : v ≠ 0) :
    (2*|v|)^j * ‖iteratedDeriv j (fun u => moment a b u 0 w) v‖ ≤
    (‖lowerAll j w b‖+(b-a)*D)*(8/Real.sqrt |v|) := by
  have h := congrArg norm (moment_identity a b v j w hw ha hb)
  have hn : ‖-(2*I*(v:ℂ))‖ = 2*|v| := by simp [norm_mul,Real.norm_eq_abs]
  simp only [norm_mul,norm_pow,hn] at h
  rw [quadratic_frequency_jets a b j hw.continuous,norm_mul,norm_pow,Complex.norm_I,one_pow,one_mul,h]
  have hsm := lowerAll_smooth j hw
  have hw' (t : ℝ) (_ : t ∈ Icc a b) := (hsm.differentiable (by simp) t).hasDerivAt
  have hh := weighted_quadratic hab v hv _ _ hw'
    (contDiff_infty_iff_deriv.mp hsm).2.continuous.continuousOn (le_refl _) hD
  simpa only [moment,Nat.mul_zero,pow_zero,one_mul,wave] using hh
end
end DiAdditiveResearch.Stationary
end
