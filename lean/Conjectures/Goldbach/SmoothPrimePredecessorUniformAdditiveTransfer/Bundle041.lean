import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle037
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle038
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle039
import Conjectures.Goldbach.SmoothPrimePredecessorUniformAdditiveTransfer.Bundle040

section
namespace SmoothPred.M1ShiftFibre

open MeasureTheory Set intervalIntegral SmoothPred.M1Fibre SmoothPred.M1Oscillation
  SmoothPred.M2DetBridge SmoothPred.M1Amplitude SmoothPred.M1Operator

noncomputable section

def translated (x : X) (u : ℝ) : X := (x.1,x.2-u)

def shiftedWeight (w : X→X→ℂ) (p : Vec) (τ u : ℝ) (x y : X) : ℂ :=
  actualWeight w p τ (translated x u) y

def shiftAngular (h k p : Vec) (y y' u τ z : ℝ) : ℝ :=
  (2*Real.pi)*τ * dot p (fibre h k y y' z) *
    (dot p h/(y-u)-dot p k/(y'-u)-(dot p h-dot p k)/z)

def shiftLinear (h k p : Vec) (y y' u τ : ℝ) : ℝ :=
  τ*c1 h k p*(dot p h/(y-u)-dot p k/(y'-u))

def shiftConstant (h k p : Vec) (y y' u τ : ℝ) : ℝ :=
  τ*(c0 h k p y y'*(dot p h/(y-u)-dot p k/(y'-u))-c1 h k p*(dot p h-dot p k))

theorem shift_angular_normal (h k p : Vec) (y y' u τ z : ℝ) (hz : z ≠ 0) :
    shiftAngular h k p y y' u τ z =
      normalPhase ((2*Real.pi)*shiftLinear h k p y y' u τ)
        ((2*Real.pi)*shiftConstant h k p y y' u τ)
        ((2*Real.pi)*phaseInverse h k p y y' τ) z := by
  unfold shiftAngular normalPhase
  rw [fibre_affine]
  unfold shiftLinear shiftConstant phaseInverse
  simp only [div_eq_mul_inv]
  field_simp [hz]
  ring

theorem osc_add (u v : ℝ) : osc (u+v) = osc u*osc v := by
  unfold osc
  rw [Complex.ofReal_add,mul_add,Complex.exp_add]

theorem osc_star (u : ℝ) : star (osc u) = osc (-u) := by
  unfold osc
  change (starRingEnd ℂ) (Complex.exp (Complex.I*(u:ℂ))) =
    Complex.exp (Complex.I*((-u:ℝ):ℂ))
  rw [← Complex.exp_conj, map_mul,Complex.conj_I, Complex.conj_ofReal,Complex.ofReal_neg,neg_mul,mul_neg]

theorem shifted_fibre_product (w : X→X→ℂ) (p : Vec) (τ u : ℝ) (x x' : X) (z : ℝ) :
    shiftedWeight w p τ u x (chart x.1 x'.1 x.2 x'.2 z) *
      star (shiftedWeight w p τ u x' (chart x.1 x'.1 x.2 x'.2 z)) =
      amp x.1 x'.1 x.2 x'.2 (w (translated x u)) (w (translated x' u)) z *
        osc (shiftAngular x.1 x'.1 p x.2 x'.2 u τ z) := by
  unfold shiftedWeight actualWeight amp
  rw [star_mul,osc_star]
  simp only [chart,translated]
  rw [show shiftAngular x.1 x'.1 p x.2 x'.2 u τ z =
    (2*Real.pi)*τ*dot p x.1*dot p (fibre x.1 x'.1 x.2 x'.2 z)*((x.2-u)⁻¹-z⁻¹) +
    -((2*Real.pi)*τ*dot p x'.1*dot p (fibre x.1 x'.1 x.2 x'.2 z)*((x'.2-u)⁻¹-z⁻¹)) by
    unfold shiftAngular
    simp only [div_eq_mul_inv]
    ring,osc_add]
  ring



theorem shift_fibre_integral_bound (h k p : Vec) (y y' u τ a b ε B Z M V : ℝ)
    (ha : 0<a) (hab : a≤b) (hZ : b≤Z) (hτ : τ≠0)
    (hΔ : det h k≠0) (hB : |det h k|≤ B)
    (hε : 0<ε) (h₁ : ε^2 ≤ |dot p k*y-dot p h*y'|) (h₂ : ε ≤ |dot p h-dot p k|)
    (f f' : ℝ → ℂ) (hM : 0≤M) (hV0 : 0≤V)
    (hf : ∀ z ∈ Icc a b, HasDerivAt f (f' z) z)
    (hfc : ContinuousOn f' (Icc a b)) (hF : ∀ z ∈ Icc a b, ‖f z‖≤M)
    (hV : (∫ z in a..b, ‖f' z‖)≤V) :
    ‖∫ z in a..b, f z*osc (shiftAngular h k p y y' u τ z)‖ / |det h k| ≤
      (10*M+2*V)/Real.sqrt ((2*Real.pi)*(2*|τ| * ε^3/(B*Z^3))) / |det h k| := by
  let A := (2*Real.pi)*shiftLinear h k p y y' u τ
  let C := (2*Real.pi)*phaseInverse h k p y y' τ
  let E := (2*Real.pi)*shiftConstant h k p y y' u τ
  let Lam := (2*Real.pi)*(2*|τ| * ε^3/(B*Z^3))
  have hZ0 : 0<Z := ha.trans_le (hab.trans hZ)
  have hB0 : 0<B := (abs_pos.mpr hΔ).trans_le hB
  have hT0 : 0 < |τ| := abs_pos.mpr hτ
  have hLam : 0<Lam := by unfold Lam; positivity
  have hlower (z : ℝ) (hz : z ∈ Icc a b) : Lam ≤ |normalSecond C z| := by
    have hz0 : 0<z := ha.trans_le hz.1
    have hh := phase_second_lower h k p y y' τ z ε B Z hz0 (hz.2.trans hZ) hΔ hB hε.le h₁ h₂
    rw [phase_second_on_positive h k p y y' τ z hz0] at hh
    have he : normalSecond C z = (2*Real.pi)*normalSecond (phaseInverse h k p y y' τ) z := by
      unfold C normalSecond
      ring
    rw [he,abs_mul,abs_of_nonneg (by positivity : 0≤2*Real.pi)]
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hsgn : (∀ z ∈ Icc a b, Lam ≤ normalSecond C z) ∨
      (∀ z ∈ Icc a b, normalSecond C z ≤ -Lam) := by
    by_cases hC : 0≤C
    · left
      intro z hz
      have hs : 0≤normalSecond C z := by
        unfold normalSecond
        exact div_nonneg (mul_nonneg (by norm_num) hC) (pow_nonneg (ha.trans_le hz.1).le _)
      simpa only [abs_of_nonneg hs] using hlower z hz
    · right
      intro z hz
      have hs : normalSecond C z ≤ 0 := by
        unfold normalSecond
        exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (le_of_not_ge hC)) (pow_nonneg (ha.trans_le hz.1).le _)
      have hh := hlower z hz
      rw [abs_of_nonpos hs] at hh
      linarith
  have hCon : ContinuousOn (normalSecond C) (Icc a b) := by
    unfold normalSecond
    have hp : ContinuousOn (fun z : ℝ => z^3) (Icc a b) := (continuous_id.pow 3).continuousOn
    exact continuousOn_const.div hp (fun z hz => pow_ne_zero 3 (ha.trans_le hz.1).ne')
  have hbound := second_derivative_test hab hM hV0 hLam f f'
    (normalPhase A E C) (normalDeriv A C) (normalSecond C)
    hf
    (fun z hz => normalPhase_hasDeriv A E C z (ha.trans_le hz.1).ne')
    (fun z hz => normalDeriv_hasDeriv A C z (ha.trans_le hz.1).ne')
    hfc hCon hF hV hsgn
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  have hEq : (∫ z in a..b, f z*osc (shiftAngular h k p y y' u τ z)) =
      ∫ z in a..b, f z*osc (normalPhase A E C z) := by
    apply integral_congr
    rw [uIcc_of_le hab]
    intro z hz
    simp only [shift_angular_normal h k p y y' u τ z (ha.trans_le hz.1).ne',A,E,C]
  rw [hEq]
  exact hbound

theorem shift_fibre_scaled_bound (h k p : Vec) (y y' u τ a b ε B Z M V : ℝ)
    (ha : 0<a) (hab : a≤b) (hZ : b≤Z) (hτ : τ≠0)
    (hΔ : 0<ε) (hΔ' : ε≤ |det h k|) (hB : |det h k|≤ B) (hε : ε≤1)
    (h₁ : ε^2 ≤ |dot p k*y-dot p h*y'|) (h₂ : ε ≤ |dot p h-dot p k|)
    (f f' : ℝ → ℂ) (hM : 0≤M) (hV0 : 0≤V)
    (hf : ∀ z ∈ Icc a b, HasDerivAt f (f' z) z)
    (hfc : ContinuousOn f' (Icc a b)) (hF : ∀ z ∈ Icc a b, ‖f z‖≤M)
    (hV : (∫ z in a..b, ‖f' z‖)≤V/ε) :
    ‖∫ z in a..b, f z*osc (shiftAngular h k p y y' u τ z)‖ / |det h k| ≤
      (10*M+2*V)/(ε^2 * Real.sqrt ((2*Real.pi)*(2*|τ| * ε^3/(B*Z^3)))) := by
  let Lam := (2*Real.pi)*(2*|τ| * ε^3/(B*Z^3))
  have hτp : 0 < |τ| := abs_pos.mpr hτ
  have hZp : 0<Z := ha.trans_le (hab.trans hZ)
  have hDp : 0 < |det h k| := hΔ.trans_le hΔ'
  have hBp : 0<B := hDp.trans_le hB
  have hLam : 0<Lam := by unfold Lam; positivity
  have hS : 0 < Real.sqrt Lam := Real.sqrt_pos.mpr hLam
  have hzero := abs_pos.mp hDp
  have he := shift_fibre_integral_bound h k p y y' u τ a b ε B Z M (V/ε)
    ha hab hZ hτ hzero hB hΔ h₁ h₂ f f' hM (div_nonneg hV0 hΔ.le) hf hfc hF hV
  have hM' : M ≤ M/ε :=
    (le_div_iff₀ hΔ).mpr (by simpa using mul_le_mul_of_nonneg_left hε hM)
  calc
    _ ≤ (10*M+2*(V/ε))/Real.sqrt Lam/|det h k| := he
    _ ≤ (10*M+2*(V/ε))/Real.sqrt Lam/ε :=
      div_le_div_of_nonneg_left (show 0≤(10*M+2*(V/ε))/Real.sqrt Lam by positivity) hΔ hΔ'
    _ ≤ (10*(M/ε)+2*(V/ε))/Real.sqrt Lam/ε := by
      have h10 : (10 : ℝ)*M ≤ 10*(M/ε) := mul_le_mul_of_nonneg_left hM' (by norm_num)
      have hh : 10*M+2*(V/ε) ≤ 10*(M/ε)+2*(V/ε) := add_le_add h10 le_rfl
      exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hh hS.le) hΔ.le
    _ = _ := by
      change (10*(M/ε)+2*(V/ε))/Real.sqrt Lam/ε = (10*M+2*V)/(ε^2*Real.sqrt Lam)
      field_simp [hΔ.ne',hS.ne']




theorem weighted_shift_fibre_size (h k p : Vec) (y y' u τ a b R ε M C B Z : ℝ)
    (ha : 0<a) (hab : a≤b) (hZ : b≤Z) (hτ : τ≠0)
    (hR : 0≤R) (hM : 0≤M) (hC : 0≤C)
    (hh : ‖h‖≤R) (hk : ‖k‖≤R) (hε : 0<ε) (he : ε≤1)
    (hΔ : ε≤ |det h k|) (hB : |det h k|≤ B)
    (h₁ : ε^2 ≤ |dot p k*y-dot p h*y'|) (h₂ : ε ≤ |dot p h-dot p k|)
    (w v : Chart → ℂ) (W V : ℝ → Chart →L[ℝ] ℂ)
    (hw : ∀ z ∈ Icc a b, HasFDerivAt w (W z) (chart h k y y' z))
    (hv : ∀ z ∈ Icc a b, HasFDerivAt v (V z) (chart h k y y' z))
    (hW : ContinuousOn W (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (hww : ∀ z ∈ Icc a b, ‖w (chart h k y y' z)‖≤M ∧ ‖v (chart h k y y' z)‖≤M)
    (hWV : ∀ z ∈ Icc a b, ‖W z‖≤C ∧ ‖V z‖≤C) :
    ‖∫ z in a..b, amp h k y y' w v z *
        M1Oscillation.osc (shiftAngular h k p y y' u τ z)‖ / |det h k| ≤
      (10*M^2+2*(2*M*C*(1+2*R)*Z)) /
        (ε^2 * Real.sqrt ((2*Real.pi)*(2*|τ| * ε^3/(B*Z^3)))) := by
  have hZ' : b-a ≤ Z := by linarith
  obtain ⟨hd,hcont,hF,hTV⟩ := chart_amplitude_variation h k y y' a b R ε M C Z
    hab hZ' hR hM hC hh hk hε he hΔ w v W V hw hv hW hV hww hWV
  have hZ0 : 0≤Z := (ha.trans_le (hab.trans hZ)).le
  exact shift_fibre_scaled_bound h k p y y' u τ a b ε B Z (M^2)
    (2*M*C*(1+2*R)*Z) ha hab hZ hτ hε hΔ hB he h₁ h₂ _ _ (sq_nonneg _)
    (by positivity) hd hcont hF hTV



end
end SmoothPred.M1ShiftFibre

end


section
namespace SmoothPred.M1ShiftDensity

open MeasureTheory Set intervalIntegral SmoothPred.M1Energy SmoothPred.M1Operator
  SmoothPred.M1Fibre SmoothPred.M1BadTubes SmoothPred.M2DetBridge SmoothPred.M1GoodForm
  SmoothPred.M1ShiftFibre SmoothPred.M1Amplitude SmoothPred.M1BadForm
open SmoothPred.M1Oscillation

noncomputable section

set_option maxHeartbeats 1500000 in
theorem translated_measurable (u : ℝ) : Measurable (fun x : X => translated x u) := by
  unfold translated
  fun_prop

set_option maxHeartbeats 1500000 in
theorem shiftedWeight_measurable (w : X→X→ℂ) (p : Vec) (τ u : ℝ)
    (hW : Measurable (Function.uncurry w)) :
    Measurable (Function.uncurry (shiftedWeight w p τ u)) := by
  let E (r : X×X) : X×X := (translated r.1 u,r.2)
  have hE : Measurable E := ((translated_measurable u).comp measurable_fst).prodMk measurable_snd
  change Measurable (Function.uncurry (actualWeight w p τ) ∘ E)
  exact (actualWeight_measurable w p τ hW).comp hE

set_option maxHeartbeats 1500000 in
theorem shiftedWeight_norm (w : X→X→ℂ) (p : Vec) (τ u : ℝ) (x y : X) :
    ‖shiftedWeight w p τ u x y‖ = ‖w (translated x u) y‖ :=
  actualWeight_norm w p τ _ _

set_option maxHeartbeats 1500000 in
theorem shiftedWeight_ne_zero (w : X→X→ℂ) (p : Vec) (τ u : ℝ) (x y : X)
    (h : shiftedWeight w p τ u x y ≠ 0) : w (translated x u) y≠0 := by
  intro h0
  exact h (by simp [shiftedWeight,actualWeight,h0])

set_option maxHeartbeats 1500000 in
theorem det_bound_on_box (h k : Vec) (R : ℝ) (hR : 0≤R) (hh : ‖h‖≤R) (hk : ‖k‖≤R) :
    |det h k|≤2*R^2 := by
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs] at hh hk
  unfold det
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,pow_two]
  have h₁ : |h.1| * |k.2| ≤ R*R := mul_le_mul ((le_max_left _ _).trans hh)
    ((le_max_right _ _).trans hk) (abs_nonneg _) hR
  have h₂ : |h.2| * |k.1| ≤ R*R := mul_le_mul ((le_max_right _ _).trans hh)
    ((le_max_left _ _).trans hk) (abs_nonneg _) hR
  linarith

set_option maxHeartbeats 1500000 in
def goodBudget (R b ε M C τ : ℝ) : ℝ :=
  (10*M^2+2*(2*M*C*(1+2*R)*b)) /
    (ε^2 * Real.sqrt ((2*Real.pi)*(2*|τ| * ε^3/((2*R^2)*b^3))))

set_option maxHeartbeats 1500000 in
theorem goodBudget_nonneg (R b ε M C τ : ℝ)
    (hR : 0≤R) (hb : 0≤b) (hM : 0≤M) (hC : 0≤C) :
    0≤goodBudget R b ε M C τ := by unfold goodBudget; positivity

set_option maxHeartbeats 1500000 in
theorem goodDensity_shift_bound (w : X→X→ℂ) (p : Vec) (τ u R a b ε M C : ℝ)
    (ha : 0<a) (hab : a≤b) (hR : 0<R) (hε : 0<ε) (hε1 : ε≤1)
    (hτ : τ≠0) (hM : 0≤M) (hC : 0≤C)
    (hw₁ : ∀ x, ContDiff ℝ 1 (w x))
    (hw₀ : ∀ x y, ‖w x y‖≤M)
    (hwD : ∀ x y, ‖fderiv ℝ (w x) y‖≤C)
    (hs : ∀ x y, w x y≠0 → x.1∈box R ∧ y.2∈Icc a b) (x x' : X) :
    ‖goodDensity (shiftedWeight w p τ u) ε p x x'‖ ≤ goodBudget R b ε M C τ := by
  classical
  let A := shiftedWeight w p τ u
  by_cases hg : goodDensity A ε p x x'=0
  · rw [hg,norm_zero]
    exact goodBudget_nonneg R b ε M C τ hR.le (ha.trans_le hab).le hM hC
  have hBox := goodDensity_support A ε p {x | x.1∈box R}
    (fun t y hn => (hs _ _ (shiftedWeight_ne_zero w p τ u t y hn)).1) x x' hg
  have hh : ‖x.1‖≤R := norm_in_box _ _ hBox.1
  have hk : ‖x'.1‖≤R := norm_in_box _ _ hBox.2
  have hGood : (x,x')∈goodSet ε p := by
    by_contra hn
    exact hg (indicator_of_notMem hn _)
  have hδ : good ε p x x' := hGood
  let c (z : ℝ) := chart x.1 x'.1 x.2 x'.2 z
  let W (z : ℝ) := fderiv ℝ (w (translated x u)) (c z)
  let V (z : ℝ) := fderiv ℝ (w (translated x' u)) (c z)
  have hc : Continuous c := continuous_iff_continuousAt.mpr (fun z => (chart_hasDeriv _ _ _ _ z).continuousAt)
  have hW : Continuous W := ((hw₁ (translated x u)).continuous_fderiv (by norm_num)).comp hc
  have hV : Continuous V := ((hw₁ (translated x' u)).continuous_fderiv (by norm_num)).comp hc
  have hBound := weighted_shift_fibre_size x.1 x'.1 p x.2 x'.2 u τ a b R ε M C (2*R^2) b
    ha hab le_rfl hτ hR.le hM hC hh hk hε hε1 hδ.1 (det_bound_on_box _ _ R hR.le hh hk)
    hδ.2.2 hδ.2.1 (w (translated x u)) (w (translated x' u)) W V
    (fun z _ => (hw₁ (translated x u)).differentiable_one _ |>.hasFDerivAt)
    (fun z _ => (hw₁ (translated x' u)).differentiable_one _ |>.hasFDerivAt)
    hW.continuousOn hV.continuousOn (fun z _ => ⟨hw₀ _ _,hw₀ _ _⟩)
    (fun z _ => ⟨hwD _ _,hwD _ _⟩)
  have hIcc : (∫ z : ℝ, A x (chartPt x x' z)*star (A x' (chartPt x x' z))) =
      ∫ z in a..b, A x (chartPt x x' z)*star (A x' (chartPt x x' z)) := by
    rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have h0 : A x (chartPt x x' z)=0 := by
      by_contra hn
      exact hz (hs _ _ (shiftedWeight_ne_zero w p τ u x (chartPt x x' z) hn)).2
    rw [h0,zero_mul]
  have hf : (∫ z in a..b, A x (chartPt x x' z)*star (A x' (chartPt x x' z))) =
      ∫ z in a..b, amp x.1 x'.1 x.2 x'.2 (w (translated x u)) (w (translated x' u)) z *
        osc (shiftAngular x.1 x'.1 p x.2 x'.2 u τ z) := by
    apply intervalIntegral.integral_congr
    intro z _
    exact shifted_fibre_product w p τ u x x' z
  change ‖goodDensity A ε p x x'‖≤_
  rw [goodDensity,indicator_of_mem hGood,hIcc,hf,norm_smul,Real.norm_eq_abs,abs_inv,
    abs_abs,← div_eq_inv_mul]
  exact hBound


end
end SmoothPred.M1ShiftDensity

end


section
namespace SmoothPred.M1ShiftNorm

open MeasureTheory Set SmoothPred.M1Energy SmoothPred.M1Operator SmoothPred.M1Fibre
  SmoothPred.M1ForwardNorm SmoothPred.M1FormClosure SmoothPred.M1ShiftDensity SmoothPred.M1ShiftFibre
  SmoothPred.M1Symmetry SmoothPred.M1BadForm SmoothPred.M1BadTubes SmoothPred.M2DetBridge
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1400000 in
def translatePlus (u : ℝ) : X ≃ᵐ X :=
  translateOver (MeasurableEquiv.refl Vec) (f := fun _ => u) measurable_const

set_option maxHeartbeats 1400000 in
theorem translatePlus_mp (u : ℝ) : MeasurePreserving (translatePlus u) :=
  translateOver_mp _ (MeasurePreserving.id _) _

set_option maxHeartbeats 1400000 in
theorem energy_translatePlus (u : ℝ) (F : X→ℂ) :
    energy (fun x => F (x.1,x.2+u)) = energy F :=
  (translatePlus_mp u).integral_comp (translatePlus u).measurableEmbedding (fun x => ‖F x‖^2)

set_option maxHeartbeats 1400000 in
theorem shifted_as_translated_forward (w : X→X→ℂ) (p : Vec) (τ u : ℝ)
    (F : X→ℂ) (x : X) :
    (∫ j : Vec, actualWeight w p τ x (j,x.2-det x.1 j+u)*F (j,x.2-det x.1 j+u)) =
      forward (shiftedWeight w p τ u) F (x.1,x.2+u) := by
  unfold forward
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun j => by
    have h1 : toInput (x.1,x.2+u) j = (j,x.2-det x.1 j+u) := by unfold toInput; congr 1; ring
    have h2 : translated (x.1,x.2+u) u = x := by rcases x with ⟨h,y⟩; simp [translated]
    change _ = shiftedWeight w p τ u (x.1,x.2+u) (toInput (x.1,x.2+u) j)*F (toInput (x.1,x.2+u) j)
    unfold shiftedWeight
    rw [h1,h2])

set_option maxHeartbeats 1400000 in
theorem goodDensity_positive_support_budget (w : X→X→ℂ) (p : Vec)
    (τ u U R a b η : ℝ) (hu : |u|≤U)
    (hs : ∀ x y, w x y≠0 → x∈rect R a b ∧ y∈rect R a b ∧ η≤|dot p x.1|) :
    ∀ x y, shiftedWeight w p τ u x y ≠ 0 →
      x∈rect R (a-U) (b+U) ∧ y∈rect R (a-U) (b+U) ∧ η≤|dot p x.1| := by
  have hU := (abs_nonneg u).trans hu
  have hue := abs_le.mp hu
  intro x y hn
  obtain ⟨hx,hy,hp⟩ := hs _ _ (shiftedWeight_ne_zero _ _ _ _ _ _ hn)
  change (x.1∈box R ∧ x.2-u ∈ Icc a b) at hx
  exact ⟨⟨hx.1,by constructor <;> linarith [hx.2.1,hx.2.2,hue.1,hue.2]⟩,
    ⟨hy.1,by constructor <;> linarith [hy.2.1,hy.2.2]⟩,hp⟩

set_option maxHeartbeats 1400000 in
theorem badBudget_nonneg (R P η ε M : ℝ) (hR : 0≤R) (hP : 0≤P) (hη : 0≤η)
    (hε : 0≤ε) : 0≤badBudget R P η ε M := by
  unfold badBudget
  positivity

set_option maxHeartbeats 1400000 in
theorem shifted_actual_energy (w : X→X→ℂ) (p : Vec) (F : X→ℂ)
    (τ u U R a b P η ε M C N : ℝ) (hu : |u| ≤ U)
    (ha : 0<a) (hab : a≤b) (hR : 0<R) (hP : 0<P) (hη : 0<η)
    (hε : 0<ε) (hε1 : ε≤1) (hτ : τ≠0) (hM : 0≤M) (hC : 0≤C)
    (hp : ‖p‖≤P) (hw : Measurable (Function.uncurry w))
    (hw₁ : ∀ x, ContDiff ℝ 1 (w x)) (hw₀ : ∀ x y, ‖w x y‖≤M)
    (hwD : ∀ x y, ‖fderiv ℝ (w x) y‖≤C)
    (hs : ∀ x y, w x y≠0 → x∈rect R a b ∧ y∈rect R a b ∧ η≤|dot p x.1|)
    (hF : Measurable F) (hFN : ∀ x, ‖F x‖≤N) (hsF : ∀ x ∉ rect R a b, F x=0) :
    energy (fun x => ∫ j : Vec, actualWeight w p τ x (j,x.2-det x.1 j+u)*
      F (j,x.2-det x.1 j+u)) ≤
      (badBudget R P η ε M +
        (volume : Measure X).real (rect R (a-U) (b+U))*goodBudget R b ε M C τ)*energy F := by
  let A := shiftedWeight w p τ u
  let S := rect R (a-U) (b+U)
  let L := goodBudget R b ε M C τ
  let B := badBudget R P η ε M + (volume : Measure X).real S*L
  have hL : 0≤L := goodBudget_nonneg R b ε M C τ hR.le (ha.trans_le hab).le hM hC
  have hB : 0≤B := add_nonneg (badBudget_nonneg R P η ε M hR.le hP.le hη.le hε.le)
    (mul_nonneg ENNReal.toReal_nonneg hL)
  have hU := (abs_nonneg u).trans hu
  have hAM := shiftedWeight_measurable w p τ u hw
  have hbA (x y : X) : ‖A x y‖≤M := (shiftedWeight_norm w p τ u x y).trans_le (hw₀ _ _)
  have hsA := goodDensity_positive_support_budget w p τ u U R a b η hu hs
  have hS (x y : X) (h : A x y≠0) : x∈S ∧ y∈S := ⟨(hsA x y h).1,(hsA x y h).2.1⟩
  have hsF' (x : X) (hx : x∉S) : F x=0 := by
    apply hsF x
    intro h
    exact hx ⟨h.1,by constructor <;> linarith [h.2.1,h.2.2]⟩
  have hGood := goodDensity_shift_bound w p τ u R a b ε M C ha hab hR hε hε1 hτ hM hC hw₁ hw₀ hwD
    (fun x y hn => ⟨(hs x y hn).1.1,(hs x y hn).2.1.2⟩)
  have hAdj (G : X→ℂ) (N_G : ℝ) (hG : Measurable G) (hbG : ∀ x, ‖G x‖≤N_G)
      (hsG : ∀ x ∉ S, G x=0) : energy (adjoint A G) ≤ B*energy G :=
    actual_adjoint_energy_from_density A G R (a-U) (b+U) P η ε M N_G L p hAM hG
      hR hP hη hε hM hL hp hbA hbG hGood hsA hsG
  simp_rw [shifted_as_translated_forward w p τ u F]
  rw [energy_translatePlus]
  exact forward_energy_from_adjoint A F hAM hF R (a-U) (b+U) M N B hR.le hM hB hbA hFN hS hsF' hAdj

set_option maxHeartbeats 1400000 in
def curvatureScale (R b : ℝ) : ℝ := (2*Real.pi)*2/((2*R^2)*b^3)

set_option maxHeartbeats 1400000 in
def goodPrefactor (R b M C : ℝ) : ℝ :=
  (10*M^2+2*(2*M*C*(1+2*R)*b))/Real.sqrt (curvatureScale R b)

set_option maxHeartbeats 1400000 in
theorem good_budget_le_linear (R b ε M C τ : ℝ) (hR : 0<R) (hb : 0<b)
    (hε : 0<ε) (hM : 0≤M) (hC : 0≤C)
    (hτ : 1≤|τ| *ε^9) :
    goodBudget R b ε M C τ ≤ goodPrefactor R b M C*ε := by
  let d := curvatureScale R b
  let a := |τ| *ε^3
  let n := (10*M^2+2*(2*M*C*(1+2*R)*b))
  have hd : 0<d := by unfold d curvatureScale; positivity
  have ha : 0<a := by
    have ht : 0 < |τ| := by
      by_contra! h
      have h0 : |τ|=0 := le_antisymm h (abs_nonneg _)
      rw [h0,zero_mul] at hτ
      norm_num at hτ
    dsimp [a]
    positivity
  have he : (2*Real.pi)*(2*|τ| * ε^3/((2*R^2)*b^3)) = d*a := by
    unfold d curvatureScale a
    ring
  have hn : 0≤n := by unfold n; positivity
  have ht : 1≤ε^3*Real.sqrt a := by
    apply (sq_le_sq₀ (by norm_num : (0:ℝ)≤1) (by positivity : 0≤ε^3*Real.sqrt a)).mp
    rw [one_pow,mul_pow,Real.sq_sqrt ha.le]
    exact hτ.trans_eq (by unfold a; ring)
  have hs : 0<Real.sqrt d := Real.sqrt_pos.mpr hd
  have hsa : 0<Real.sqrt a := Real.sqrt_pos.mpr ha
  have hden : 0<ε^2*(Real.sqrt d*Real.sqrt a) := by positivity
  unfold goodBudget goodPrefactor
  rw [he,Real.sqrt_mul hd.le]
  change n/(ε^2*(Real.sqrt d*Real.sqrt a)) ≤ (n/Real.sqrt d)*ε
  apply (div_le_iff₀ hden).mpr
  calc
    n = n*1 := by ring
    _ ≤ n*(ε^3*Real.sqrt a) := mul_le_mul_of_nonneg_left ht hn
    _ = (n/Real.sqrt d)*ε*(ε^2*(Real.sqrt d*Real.sqrt a)) := by field_simp <;> ring

set_option maxHeartbeats 1400000 in
def m1Decay (τ : ℝ) : ℝ := |τ| ^(-(1/10:ℝ))

set_option maxHeartbeats 1400000 in
theorem m1Decay_parameters (τ : ℝ) (hτ : 1≤|τ|) :
    0 < m1Decay τ ∧ m1Decay τ≤1 ∧ 1≤|τ| *(m1Decay τ)^9 := by
  have hp : 0 < |τ| := zero_lt_one.trans_le hτ
  refine ⟨Real.rpow_pos_of_pos hp _,Real.rpow_le_one_of_one_le_of_nonpos hτ (by norm_num),?_⟩
  have he : |τ| *(m1Decay τ)^9=|τ| ^(1/10:ℝ) := by
    unfold m1Decay
    calc
      _ = |τ| ^(1:ℝ)*(|τ| ^(-(1/10:ℝ)))^9 := by rw [Real.rpow_one]
      _ = |τ| ^(1+(-(1/10:ℝ))*9) := by
        rw [← Real.rpow_natCast _ 9,← Real.rpow_mul hp.le,← Real.rpow_add hp]
        norm_num
      _ = _ := by norm_num
  rw [he]
  exact Real.one_le_rpow hτ (by norm_num)

set_option maxHeartbeats 1400000 in
def decayPrefactor (R a b U P η M C : ℝ) : ℝ :=
  (volume : Measure Vec).real (box R) * (8*R*(2*P+R)/η)*M^2 +
    (volume : Measure X).real (rect R (a-U) (b+U))*goodPrefactor R b M C



set_option maxHeartbeats 1400000 in
theorem shifted_actual_decay (w : X→X→ℂ) (p : Vec) (F : X→ℂ)
    (τ u U R a b P η M C N : ℝ) (hu : |u| ≤ U)
    (ha : 0<a) (hab : a≤b) (hR : 0<R) (hP : 0<P) (hη : 0<η)
    (hτ : 1≤|τ|) (hM : 0≤M) (hC : 0≤C)
    (hp : ‖p‖≤P) (hw : Measurable (Function.uncurry w))
    (hw₁ : ∀ x, ContDiff ℝ 1 (w x)) (hw₀ : ∀ x y, ‖w x y‖≤M)
    (hwD : ∀ x y, ‖fderiv ℝ (w x) y‖≤C)
    (hs : ∀ x y, w x y≠0 → x∈rect R a b ∧ y∈rect R a b ∧ η≤|dot p x.1|)
    (hF : Measurable F) (hFN : ∀ x, ‖F x‖≤N) (hsF : ∀ x ∉ rect R a b, F x=0) :
    energy (fun x => ∫ j : Vec, actualWeight w p τ x (j,x.2-det x.1 j+u)*
      F (j,x.2-det x.1 j+u)) ≤
      decayPrefactor R a b U P η M C * m1Decay τ * energy F := by
  obtain ⟨he₀,he₁,he₉⟩ := m1Decay_parameters τ hτ
  have hτ0 : τ≠0 := abs_pos.mp (zero_lt_one.trans_le hτ)
  apply (shifted_actual_energy w p F τ u U R a b P η (m1Decay τ) M C N hu
    ha hab hR hP hη he₀ he₁ hτ0 hM hC hp hw hw₁ hw₀ hwD hs hF hFN hsF).trans
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg F)
  rw [badBudget_simplify R P η (m1Decay τ) M hR hP hη he₀]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (good_budget_le_linear R b (m1Decay τ) M C τ hR (ha.trans_le hab) he₀ hM hC he₉)
      ENNReal.toReal_nonneg)).trans_eq ?_
  unfold decayPrefactor
  simp only [measureReal_def]
  ring



end
end SmoothPred.M1ShiftNorm

end


section
namespace SmoothPred.M1Trivial

open MeasureTheory Set SmoothPred.M1Energy SmoothPred.M1Form SmoothPred.M1Symmetry
  SmoothPred.M1Operator SmoothPred.M1Fibre SmoothPred.M1BadTubes SmoothPred.M1BadForm
  SmoothPred.M1FormClosure SmoothPred.M1ForwardNorm SmoothPred.M1ShiftNorm SmoothPred.M1ShiftFibre
  SmoothPred.M1ShiftDensity SmoothPred.M2DetBridge
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1200000 in
def trivialBudget (R M : ℝ) : ℝ := ((volume : Measure Vec).real (box R))^2*M^2

set_option maxHeartbeats 1200000 in
theorem trivial_budget_nonneg (R M : ℝ) : 0≤trivialBudget R M :=
  mul_nonneg (sq_nonneg _) (sq_nonneg _)

set_option maxHeartbeats 1200000 in
theorem adjoint_trivial_energy (A : X→X→ℂ) (G : X→ℂ)
    (hA : Measurable (Function.uncurry A)) (hG : Measurable G)
    (R a b M N : ℝ) (hR : 0≤R) (hM : 0≤M)
    (hbA : ∀ x y, ‖A x y‖≤M) (hbG : ∀ x, ‖G x‖≤N)
    (hs : ∀ x y, A x y≠0 → x∈rect R a b ∧ y∈rect R a b)
    (hsG : ∀ x ∉ rect R a b, G x=0) :
    energy (adjoint A G) ≤ trivialBudget R M*energy G := by
  let m (r : Row) := ‖rowWeight A r‖
  let g : Row→ℝ := fun r => ‖G r.1‖
  let h : Row→ℝ := fun r => ‖G (next r)‖
  have hm : Measurable m := (rowWeight_measurable A hA).norm
  have hg : Measurable g := (hG.comp measurable_fst).norm
  have hMb (r : Row) : m r≤M^2 := by
    unfold m rowWeight
    rw [norm_mul,norm_star,pow_two]
    exact mul_le_mul (hbA _ _) (hbA _ _) (norm_nonneg _) hM
  have hI : Integrable (fun r => m r*g r^2) volume := by
    refine bounded_supported_integrable (formDomain_measurable R a b) (formDomain_finite R a b hR)
      (hm.mul (hg.pow_const 2)).stronglyMeasurable (M^2*N^2) ?_ ?_
    · intro r
      change ‖m r*g r^2‖ ≤ _
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
      exact mul_le_mul (hMb _) (pow_le_pow_left₀ (norm_nonneg _) (hbG _) _) (sq_nonneg _) (sq_nonneg _)
    · intro r hr
      have hz : rowWeight A r=0 := by by_contra hn; exact hr (rowWeight_ne_zero_domain A R a b hs r hn)
      change ‖rowWeight A r‖*g r^2=0
      rw [hz,norm_zero,zero_mul]
  have hsym : (fun r => m r*g r^2) ∘ rowFlip = fun r => m r*h r^2 := by
    funext r
    change ‖rowWeight A (rowFlip r)‖*‖G (rowFlip r).1‖^2 =
      ‖rowWeight A r‖*‖G (next r)‖^2
    rw [rowWeight_norm_symm,rowFlip_start]
  have hmajor (r : Row) : ‖fullIntegrand A G r‖ ≤ m r*(g r*h r) := by
    unfold fullIntegrand m g h
    rw [norm_mul,norm_mul,norm_star]
    exact le_of_eq (by ring)
  have hRow (x : X) : (∫ u : Vec×Vec, m (x,u))≤trivialBudget R M := by
    let S := box R ×ˢ box R
    have hh : (volume : Measure (Vec×Vec)) S ≠ ∞ := by
      unfold S
      rw [Measure.volume_eq_prod,Measure.prod_prod]
      exact ENNReal.mul_ne_top (box_finite R hR) (box_finite R hR)
    have hS := (box_measurable R).prod (box_measurable R)
    have hMh : Measurable (fun u : Vec×Vec => m (x,u)) :=
      hm.comp (measurable_const.prodMk measurable_id)
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (bounded_integral_norm hS hh hMh.stronglyMeasurable (M^2)
      (fun u => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hMb _)
      (fun u hu => ?_)).trans ?_
    · have hz : rowWeight A (x,u)=0 := by
        by_contra hn
        have hr := rowWeight_ne_zero_domain A R a b hs (x,u) hn
        exact hu hr.2
      change ‖rowWeight A (x,u)‖=0
      rw [hz,norm_zero]
    · unfold trivialBudget
      rw [measureReal_def,Measure.volume_eq_prod,Measure.prod_prod,ENNReal.toReal_mul,pow_two]
      simp only [measureReal_def,pow_two]
      exact le_rfl
  have hSbound := symmetric_form_bound rowFlip rowFlip_mp (fullIntegrand A G) m g h
    (fullIntegrand_measurable A G hA hG).stronglyMeasurable (fun _ => norm_nonneg _) hmajor hsym hI
  have hAbound := hSbound.trans (budget_by_rows (fun x u => m (x,u)) (fun x => ‖G x‖) _
    hI (formEnergy_integrable G R a b N hR hG hbG hsG) hRow)
  rw [← actual_ttstar_form A G hA hG R a b M N hR hM hbA hbG hs,
    Complex.norm_real,Real.norm_of_nonneg (energy_nonneg _)] at hAbound
  exact hAbound

set_option maxHeartbeats 1200000 in
theorem forward_trivial_energy (A : X→X→ℂ) (F : X→ℂ)
    (hA : Measurable (Function.uncurry A)) (hF : Measurable F)
    (R a b M N : ℝ) (hR : 0≤R) (hM : 0≤M)
    (hbA : ∀ x y, ‖A x y‖≤M) (hbF : ∀ x, ‖F x‖≤N)
    (hs : ∀ x y, A x y≠0 → x∈rect R a b ∧ y∈rect R a b)
    (hsF : ∀ x ∉ rect R a b, F x=0) :
    energy (forward A F)≤trivialBudget R M*energy F :=
  forward_energy_from_adjoint A F hA hF R a b M N _ hR hM (trivial_budget_nonneg R M) hbA hbF hs hsF
    (fun G N_G hG hbG hsG => adjoint_trivial_energy A G hA hG R a b M N_G hR hM hbA hbG hs hsG)

set_option maxHeartbeats 1200000 in
theorem shifted_trivial_energy (w : X→X→ℂ) (p : Vec) (F : X→ℂ)
    (τ u U R a b M N : ℝ) (hu : |u|≤U) (hR : 0≤R) (hM : 0≤M)
    (hw : Measurable (Function.uncurry w)) (hw₀ : ∀ x y, ‖w x y‖≤M)
    (hs : ∀ x y, w x y≠0 → x∈rect R a b ∧ y∈rect R a b)
    (hF : Measurable F) (hFN : ∀ x, ‖F x‖≤N) (hsF : ∀ x ∉ rect R a b, F x=0) :
    energy (fun x => ∫ j : Vec, actualWeight w p τ x (j,x.2-det x.1 j+u)*
      F (j,x.2-det x.1 j+u)) ≤ trivialBudget R M*energy F := by
  let A := shiftedWeight w p τ u
  let S := rect R (a-U) (b+U)
  have hU := (abs_nonneg u).trans hu
  have hbA (x y : X) : ‖A x y‖≤M := (shiftedWeight_norm w p τ u x y).trans_le (hw₀ _ _)
  have hsA := goodDensity_positive_support_budget w p τ u U R a b 0 hu
    (fun x y hn => ⟨(hs x y hn).1,(hs x y hn).2,abs_nonneg _⟩)
  have hS (x y : X) (h : A x y≠0) : x∈S ∧ y∈S := ⟨(hsA x y h).1,(hsA x y h).2.1⟩
  have hsF' (x : X) (hx : x∉S) : F x=0 := by
    apply hsF x
    intro h
    exact hx ⟨h.1,by constructor <;> linarith [h.2.1,h.2.2]⟩
  simp_rw [shifted_as_translated_forward w p τ u F]
  rw [energy_translatePlus]
  exact forward_trivial_energy A F (shiftedWeight_measurable w p τ u hw) hF
    R (a-U) (b+U) M N hR hM hbA hFN hS hsF'



end
end SmoothPred.M1Trivial

end


section
namespace SmoothPred.M1InputClip

open MeasureTheory Set SmoothPred.M1Energy SmoothPred.M1Operator SmoothPred.M1Fibre
  SmoothPred.M1ShiftNorm SmoothPred.M1Trivial SmoothPred.M2DetBridge

noncomputable section

def clip (R a b : ℝ) (F : X→ℂ) : X→ℂ := (rect R a b).indicator F

theorem clip_measurable (R a b : ℝ) (F : X→ℂ) (hF : Measurable F) :
    Measurable (clip R a b F) := hF.indicator (rect_measurable R a b)

theorem clip_bound (R a b N : ℝ) (F : X→ℂ) (hF : ∀ x, ‖F x‖≤N) :
    ∀ x, ‖clip R a b F x‖≤N := by
  intro x
  unfold clip
  by_cases hx : x ∈ rect R a b
  · rw [indicator_of_mem hx]
    exact hF x
  · rw [indicator_of_notMem hx,norm_zero]
    exact (norm_nonneg _).trans (hF x)

theorem clip_support (R a b : ℝ) (F : X→ℂ) :
    ∀ x ∉ rect R a b, clip R a b F x=0 := fun _ hx => indicator_of_notMem hx _

theorem clip_energy (R a b : ℝ) (F : X→ℂ) (hFi : Integrable (fun x => ‖F x‖^2) volume) :
    energy (clip R a b F)≤energy F := by
  have h : (fun x => ‖clip R a b F x‖^2) =
      (rect R a b).indicator (fun x => ‖F x‖^2) := by
    funext x
    unfold clip
    by_cases hx : x∈rect R a b <;> simp [hx]
  unfold energy
  rw [h]
  exact integral_mono (hFi.indicator (rect_measurable R a b)) hFi
    (fun x => by by_cases hx : x∈rect R a b <;> simp [hx])

theorem actual_ne_zero (w : X→X→ℂ) (p : Vec) (τ : ℝ) (x y : X)
    (hn : actualWeight w p τ x y≠0) : w x y≠0 := by
  intro hz
  exact hn (by simp [actualWeight,hz])

theorem shifted_clip_eq (w : X→X→ℂ) (p : Vec) (F : X→ℂ) (τ u R a b : ℝ)
    (hs : ∀ x y, w x y≠0 → y∈rect R a b) :
    (fun x => ∫ j : Vec, actualWeight w p τ x (j,x.2-det x.1 j+u) * F (j,x.2-det x.1 j+u)) =
    (fun x => ∫ j : Vec, actualWeight w p τ x (j,x.2-det x.1 j+u) * clip R a b F (j,x.2-det x.1 j+u)) := by
  funext x
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun j => by
    let y : X := (j,x.2-det x.1 j+u)
    change actualWeight w p τ x y*F y = actualWeight w p τ x y*clip R a b F y
    by_cases hy : y∈rect R a b
    · rw [clip,indicator_of_mem hy]
    · have hz : actualWeight w p τ x y=0 := by
        by_contra hn
        exact hy (hs _ _ (actual_ne_zero w p τ _ _ hn))
      rw [hz,zero_mul,zero_mul])

theorem shifted_trivial_energy_integrable (w : X→X→ℂ) (p : Vec) (F : X→ℂ)
    (τ u U R a b M N : ℝ) (hu : |u|≤U) (hR : 0≤R) (hM : 0≤M)
    (hw : Measurable (Function.uncurry w)) (hw₀ : ∀ x y, ‖w x y‖≤M)
    (hs : ∀ x y, w x y≠0 → x∈rect R a b ∧ y∈rect R a b)
    (hF : Measurable F) (hFN : ∀ x, ‖F x‖≤N)
    (hFi : Integrable (fun x => ‖F x‖^2) volume) :
    energy (fun x => ∫ j : Vec, actualWeight w p τ x (j,x.2-det x.1 j+u)*
      F (j,x.2-det x.1 j+u)) ≤ trivialBudget R M*energy F := by
  rw [shifted_clip_eq w p F τ u R a b (fun x y hn => (hs x y hn).2)]
  refine (shifted_trivial_energy w p (clip R a b F) τ u U R a b M N hu hR hM hw hw₀ hs
    (clip_measurable R a b F hF) (clip_bound R a b N F hFN) (clip_support R a b F)).trans ?_
  exact mul_le_mul_of_nonneg_left (clip_energy R a b F hFi) (trivial_budget_nonneg R M)

theorem decayPrefactor_nonneg (R a b U P η M C : ℝ)
    (hR : 0≤R) (hb : 0≤b) (hP : 0≤P) (hη : 0≤η) (hM : 0≤M) (hC : 0≤C) :
    0≤decayPrefactor R a b U P η M C := by
  unfold decayPrefactor goodPrefactor curvatureScale
  positivity

theorem shifted_decay_energy_integrable (w : X→X→ℂ) (p : Vec) (F : X→ℂ)
    (τ u U R a b P η M C N : ℝ) (hu : |u| ≤ U)
    (ha : 0<a) (hab : a≤b) (hR : 0<R) (hP : 0<P) (hη : 0<η)
    (hτ : 1≤|τ|) (hM : 0≤M) (hC : 0≤C)
    (hp : ‖p‖≤P) (hw : Measurable (Function.uncurry w))
    (hw₁ : ∀ x, ContDiff ℝ 1 (w x)) (hw₀ : ∀ x y, ‖w x y‖≤M)
    (hwD : ∀ x y, ‖fderiv ℝ (w x) y‖≤C)
    (hs : ∀ x y, w x y≠0 → x∈rect R a b ∧ y∈rect R a b ∧ η≤|dot p x.1|)
    (hF : Measurable F) (hFN : ∀ x, ‖F x‖≤N)
    (hFi : Integrable (fun x => ‖F x‖^2) volume) :
    energy (fun x => ∫ j : Vec, actualWeight w p τ x (j,x.2-det x.1 j+u)*
      F (j,x.2-det x.1 j+u)) ≤ decayPrefactor R a b U P η M C * m1Decay τ * energy F := by
  rw [shifted_clip_eq w p F τ u R a b (fun x y hn => (hs x y hn).2.1)]
  refine (shifted_actual_decay w p (clip R a b F) τ u U R a b P η M C N hu ha hab hR hP hη hτ hM hC
    hp hw hw₁ hw₀ hwD hs (clip_measurable R a b F hF) (clip_bound R a b N F hFN)
    (clip_support R a b F)).trans ?_
  refine mul_le_mul_of_nonneg_left (clip_energy R a b F hFi) ?_
  exact mul_nonneg (decayPrefactor_nonneg R a b U P η M C hR.le (ha.trans_le hab).le hP.le hη.le hM hC)
    (m1Decay_parameters τ hτ).1.le



end
end SmoothPred.M1InputClip

end


section
namespace SmoothPred.M1Sharp
open SmoothPred.D5 SmoothPred.M3 MeasureTheory Set Real
open scoped Interval NNReal

noncomputable def sharp (P u : ℝ) : ℂ :=
  ∫ ξ in -P..P, e (ξ*u)

theorem sharp_continuous {P : ℝ} (hP : 0 ≤ P) : Continuous (sharp P) := by
  let C : ℝ≥0 := ⟨4*π*P^2, by positivity⟩
  suffices h : LipschitzWith C (sharp P) from h.continuous
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro a b
  rw [dist_eq_norm, Real.dist_eq]
  exact intWave_lipschitz hP

theorem sharp_norm_flat {P u : ℝ} (hP : 0 ≤ P) : ‖sharp P u‖ ≤ 2*P :=
  intWave_bound hP

theorem sharp_norm_recip (P : ℝ) {u : ℝ} (hu : u ≠ 0) :
    ‖sharp P u‖ ≤ 1/|u| := by
  let c : ℂ := Complex.I * (((2*π*u : ℝ):ℂ))
  have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (mul_ne_zero (by positivity) hu))
  have he (x : ℝ) : e (x*u) = Complex.exp (c * (x:ℂ)) := by unfold e c; push_cast; ring_nf
  have hh (x : ℝ) : ‖Complex.exp (c*(x:ℂ))‖ = 1 := by rw [← he, e_norm]
  unfold sharp
  simp_rw [he]
  rw [integral_exp_mul_complex hc, norm_div]
  have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
  refine (div_le_div_of_nonneg_right ((norm_sub_le _ _).trans_eq (by rw [hh,hh])) hcn.le).trans ?_
  have H : ‖c‖ = (2*π)*|u| := by
    dsimp only [c]
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (by positivity : (0:ℝ)≤ 2*π)]
  rw [H]
  have hu' : 0 < |u| := abs_pos.mpr hu
  apply (div_le_div_iff₀ (by positivity : 0 < 2*π*|u|) hu').mpr
  have h := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ Real.pi by linarith [Real.pi_gt_three]) hu'.le
  nlinarith only [h]




theorem sharp_norm_integral {P U : ℝ} (hP : 1 ≤ P) (hU : 1 ≤ U) :
    (∫ u in -U..U, ‖sharp P u‖) ≤ 4 + 2*Real.log (U*P) := by
  have p : 0 < P := zero_lt_one.trans_le hP
  have u : 0 < U := zero_lt_one.trans_le hU
  have a : 0 < P⁻¹ := inv_pos.mpr p
  have ha : P⁻¹ ≤ U := (inv_le_one_of_one_le₀ hP).trans hU
  have hn : -U ≤ -(P⁻¹) := neg_le_neg ha
  have hmid : -(P⁻¹) ≤ P⁻¹ := by linarith
  let F := fun x => ‖sharp P x‖
  have hF : Continuous F := (sharp_continuous p.le).norm
  have hright : (∫ x in P⁻¹..U, F x) ≤ Real.log (U*P) := by
    have hrec : IntervalIntegrable (fun x : ℝ => x⁻¹) volume (P⁻¹) U :=
      ContinuousOn.intervalIntegrable_of_Icc ha
        (continuous_id.continuousOn.inv₀ (fun x hx => (a.trans_le hx.1).ne'))
    have h := intervalIntegral.integral_mono_on ha (hF.intervalIntegrable _ _) hrec
      (fun x hx => by
        have hxp : 0 < x := a.trans_le hx.1
        simpa [F,abs_of_pos hxp,one_div] using (sharp_norm_recip P hxp.ne'))
    rw [integral_inv_of_pos a u,div_inv_eq_mul] at h
    exact h
  have hleft : (∫ x in -U..-(P⁻¹), F x) ≤ Real.log (U*P) := by
    have e1 : -U < 0 := neg_lt_zero.mpr u
    have e2 : -(P⁻¹) < 0 := neg_lt_zero.mpr a
    have hrec : IntervalIntegrable (fun x : ℝ => -x⁻¹) volume (-U) (-(P⁻¹)) :=
      (ContinuousOn.intervalIntegrable_of_Icc hn
        (continuous_id.continuousOn.inv₀ (fun x hx => (hx.2.trans_lt e2).ne))).neg
    have h := intervalIntegral.integral_mono_on hn (hF.intervalIntegrable _ _) hrec
      (fun x hx => by
        have hxp : x < 0 := hx.2.trans_lt e2
        simpa [F,abs_of_neg hxp,one_div] using (sharp_norm_recip P hxp.ne))
    rw [intervalIntegral.integral_neg,integral_inv_of_neg e1 e2, neg_div_neg_eq,
      ← Real.log_inv,inv_div,div_inv_eq_mul] at h
    exact h
  have hcentral : (∫ x in -(P⁻¹)..P⁻¹, F x) ≤ 4 := by
    have hcst : IntervalIntegrable (fun _ : ℝ => 2*P) volume (-(P⁻¹)) P⁻¹ :=
      continuous_const.intervalIntegrable _ _
    have h := intervalIntegral.integral_mono_on hmid (hF.intervalIntegrable _ _)
      hcst (fun x _ => sharp_norm_flat (u:=x) p.le)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    refine h.trans_eq ?_
    field_simp
    <;> ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable (-U) (-(P⁻¹)))
    (hF.intervalIntegrable (-(P⁻¹)) U),
    ← intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable (-(P⁻¹)) P⁻¹)
      (hF.intervalIntegrable P⁻¹ U)]
  linarith only [hleft,hcentral,hright]

end SmoothPred.M1Sharp

end


section
namespace SmoothPred.M1Sharp
open SmoothPred.D5 SmoothPred.M1Operator SmoothPred.M1Fibre SmoothPred.M3
open MeasureTheory Set Real
open scoped Interval

noncomputable section

def baseScalar (x : X) (j : Vec) : ℝ :=
  x.2 - SmoothPred.M2DetBridge.det x.1 j

def gap (x y : X) : ℝ := y.2 - baseScalar x y.1

def shiftForward (u : ℝ) (A : X → X → ℂ) (F : X → ℂ) (x : X) : ℂ :=
  ∫ j : Vec, A x (j,baseScalar x j + u) * F (j,baseScalar x j + u)

def sharpAction (P : ℝ) (A : X → X → ℂ) (F : X → ℂ) (x : X) : ℂ :=
  ∫ y : X, (A x y * F y) * sharp P (gap x y)




theorem sharpAction_average (P U : ℝ) (hU : 0 ≤ U)
    (A : X → X → ℂ) (F : X → ℂ) (x : X)
    (hbounded : ∀ y, A x y ≠ 0 → |gap x y| < U)
    (hprod : Integrable (fun y => (A x y * F y) * sharp P (gap x y))
      ((volume : Measure Vec).prod volume))
    (hFubini : Integrable (fun p : Vec × ℝ =>
      (A x (p.1,baseScalar x p.1 + p.2) * F (p.1,baseScalar x p.1 + p.2)) * sharp P p.2)
      ((volume : Measure Vec).prod (volume.restrict (Ioc (-U) U)))) :
    sharpAction P A F x = ∫ u in -U..U, sharp P u * shiftForward u A F x := by
  have hU' : -U ≤ U := by linarith
  unfold sharpAction
  change ∫ y, (A x y * F y) * sharp P (gap x y) ∂((volume : Measure Vec).prod volume) = _
  rw [integral_prod _ hprod]
  have h1 (j : Vec) :
      (∫ z, (A x (j,z) * F (j,z)) * sharp P (gap x (j,z))) =
        ∫ u in -U..U, (A x (j,baseScalar x j + u) * F (j,baseScalar x j + u)) * sharp P u := by
    let f (z : ℝ) := (A x (j,z) * F (j,z)) * sharp P (gap x (j,z))
    have hsupport : Function.support f ⊆ Ioc (baseScalar x j + (-U)) (baseScalar x j + U) := by
      intro z hz
      have hn : A x (j,z) ≠ 0 := fun h0 => hz (by simp [f,h0])
      obtain ⟨hl,hu⟩ := abs_lt.mp (hbounded (j,z) hn)
      exact ⟨by unfold gap at hl; dsimp only at hl; linarith,
        by unfold gap at hu; dsimp only at hu; linarith⟩
    rw [← intervalIntegral.integral_eq_integral_of_support_subset hsupport]
    rw [add_comm (baseScalar x j) (-U), add_comm (baseScalar x j) U,
      ← intervalIntegral.integral_comp_add_right f (baseScalar x j)]
    apply intervalIntegral.integral_congr
    intro u _
    simp only [f,gap,Prod.snd,Prod.fst,add_comm u (baseScalar x j),add_sub_cancel_left]
  simp_rw [h1, intervalIntegral.integral_of_le hU']
  rw [integral_integral_swap hFubini]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun u => by
    dsimp only
    unfold shiftForward
    rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun j => mul_comm _ _))

def toReal3 : X ≃ᵐ Real3 := MeasurableEquiv.prodAssoc

theorem toReal3_measurePreserving : MeasurePreserving toReal3 :=
  volume_preserving_prodAssoc

theorem toReal3_arg (x y : X) : correlArg (toReal3 x) (toReal3 y) = gap x y := by
  unfold correlArg gap baseScalar toReal3 SmoothPred.M2DetBridge.det
  change x.1.1*y.1.2-x.1.2*y.1.1-x.2+y.2 = y.2-(x.2-(x.1.1*y.1.2-x.1.2*y.1.1))
  ring

theorem realAct_eq_sharpAction (P : ℝ) (W : Real3 → Real3 → ℂ) (F : Real3 → ℂ) (x : X) :
    realAct volume (realWindow P W) F (toReal3 x) =
      sharpAction P (fun i j => W (toReal3 i) (toReal3 j)) (F ∘ toReal3) x := by
  unfold realAct sharpAction realWindow sharp
  rw [← toReal3_measurePreserving.integral_comp toReal3.measurableEmbedding]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun y => by dsimp only [Function.comp_apply]; rw [toReal3_arg]; ring)


end
end SmoothPred.M1Sharp

end


section
namespace SmoothPred.M1Sharp
open MeasureTheory Set Real
open SmoothPred.M1Operator SmoothPred.M3
open scoped ENNReal Interval

noncomputable section

variable {α : Type*} [MeasurableSpace α]



theorem weighted_int_sq {μ : Measure α} (D G : α → ℂ)
    (hD : Measurable D) (hG : Measurable G)
    (hD1 : Integrable (fun s => ‖D s‖) μ)
    (hG2 : Integrable (fun s => ‖D s‖*‖G s‖^2) μ) :
    ‖∫ s, D s * G s ∂μ‖^2 ≤
      (∫ s, ‖D s‖ ∂μ) * (∫ s, ‖D s‖*‖G s‖^2 ∂μ) := by
  let f (s : α) := sqrt ‖D s‖
  let g (s : α) := sqrt ‖D s‖ * ‖G s‖
  have hf : MemLp f 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm ((hD.norm.sqrt).aestronglyMeasurable)).mpr
    simpa only [Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),sq_sqrt (norm_nonneg _)] using hD1
  have hg : MemLp g 2 μ := by
    have hm : Measurable g := hD.norm.sqrt.mul hG.norm
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    have he : (fun s => ‖g s‖ ^ 2) = fun s => ‖D s‖ * ‖G s‖ ^ 2 := by
      funext s
      dsimp only [g]
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_pow,sq_sqrt (norm_nonneg _)]
    rw [he]
    exact hG2
  have hp : (2:ℝ).HolderConjugate 2 := by rw [Real.holderConjugate_iff]; norm_num
  have hh := integral_mul_norm_le_Lp_mul_Lq hp
    (show MemLp f (ENNReal.ofReal 2) μ by simpa using hf)
    (show MemLp g (ENNReal.ofReal 2) μ by simpa using hg)
  have h₁ (s : α) : ‖f s‖ * ‖g s‖ = ‖D s*G s‖ := by
    dsimp only [f,g]
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),
      abs_of_nonneg (by positivity), ← mul_assoc,← pow_two, sq_sqrt (norm_nonneg _), norm_mul]
  have h₂ (s : α) : ‖f s‖ ^ (2:ℝ) = ‖D s‖ := by
    dsimp only [f]
    rw [rpow_two,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _),sq_sqrt (norm_nonneg _)]
  have h₃ (s : α) : ‖g s‖ ^ (2:ℝ) = ‖D s‖*‖G s‖^2 := by
    dsimp only [g]
    rw [rpow_two,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_pow,sq_sqrt (norm_nonneg _)]
  simp_rw [h₁,h₂,h₃,← Real.sqrt_eq_rpow] at hh
  have hn1 : 0 ≤ ∫ s, ‖D s‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  have hn2 : 0 ≤ ∫ s, ‖D s‖*‖G s‖^2 ∂μ := integral_nonneg fun _ => by positivity
  calc
    _ ≤ (sqrt (∫ s, ‖D s‖ ∂μ) * sqrt (∫ s, ‖D s‖*‖G s‖^2 ∂μ))^2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm _).trans hh) _
    _ = _ := by rw [mul_pow,sq_sqrt hn1,sq_sqrt hn2]

variable {Y : Type*} [MeasurableSpace Y]

theorem energy_of_weighted_average {μ : Measure α} {ν : Measure Y}
    [SFinite μ] [SFinite ν]
    (D : α → ℂ) (G : α → Y → ℂ) (cap : ℝ) (hcap : 0 ≤ cap)
    (hD : Measurable D) (hD1 : Integrable (fun s => ‖D s‖) μ)
    (hG : Measurable (Function.uncurry G))
    (hprod : Integrable (fun p : Y × α => ‖D p.2‖ * ‖G p.2 p.1‖^2) (ν.prod μ))
    (hsection : ∀ y, Integrable (fun s => ‖D s‖ * ‖G s y‖^2) μ)
    (hbound : ∀ᵐ s ∂μ, l2Energy ν (G s) ≤ cap) :
    l2Energy ν (fun y => ∫ s, D s*G s y ∂μ) ≤
      (∫ s, ‖D s‖ ∂μ)^2 * cap := by
  let M := ∫ s, ‖D s‖ ∂μ
  have hMn : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  let H (y : Y) (s : α) := ‖D s‖ * ‖G s y‖^2
  have hH : Integrable (Function.uncurry H) (ν.prod μ) := hprod
  have hf (y : Y) :
      ‖∫ s, D s * G s y ∂μ‖^2 ≤ M * ∫ s, H y s ∂μ :=
    weighted_int_sq D (fun s => G s y) hD
      (hG.comp (measurable_id.prodMk measurable_const)) hD1 (hsection y)
  have hG0 : Measurable (fun y => ∫ s, D s * G s y ∂μ) :=
    (((hD.comp measurable_snd).mul (hG.comp measurable_swap)).stronglyMeasurable.integral_prod_right').measurable
  have hI : Integrable (fun y => ‖∫ s, D s * G s y ∂μ‖^2) ν := by
    refine Integrable.mono' (hH.integral_prod_left.const_mul M)
      ((hG0.norm.pow_const 2).aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall (fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hf y)
  calc
    _ ≤ ∫ y, M * ∫ s, H y s ∂μ ∂ν :=
      integral_mono hI (hH.integral_prod_left.const_mul M) hf
    _ = M * ∫ s, ‖D s‖ * l2Energy ν (G s) ∂μ := by
      rw [integral_const_mul,integral_integral_swap hH]
      simp only [H,l2Energy,integral_const_mul]
    _ ≤ M * ∫ s, ‖D s‖ * cap ∂μ := by
      refine mul_le_mul_of_nonneg_left ?_ hMn
      apply integral_mono_ae
      · convert hH.integral_prod_right using 1
        funext s
        simp only [Function.comp_apply,Function.uncurry,Prod.fst_swap,Prod.snd_swap,H,l2Energy,integral_const_mul]
      · exact hD1.mul_const cap
      · exact hbound.mono fun s h => mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := by rw [integral_mul_const]; unfold M; ring


end
end SmoothPred.M1Sharp

end


section
namespace SmoothPred.M1Sharp
open MeasureTheory Set SmoothPred.M1Operator SmoothPred.M1BadTubes SmoothPred.M1Fibre
open scoped ENNReal Interval

noncomputable section

theorem bounded_support_integrable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {V : Measure Ω} {f : Ω → E} {S : Set Ω}
    (hm : Measurable f) (hs : MeasurableSet S) (hfinite : V S ≠ ⊤)
    (B : ℝ) (hB : ∀ q, ‖f q‖ ≤ B) (hz : ∀ q ∉ S, f q = 0) :
    Integrable f V := by
  have hG : Integrable (S.indicator (fun _ => B)) V :=
    (integrable_indicator_iff hs).mpr (integrableOn_const hfinite)
  apply hG.mono' hm.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun q => by
    by_cases h : q ∈ S
    · simpa [h] using hB q
    · simp [h,hz q h])

def supportBox (R : ℝ) : Set X := box R ×ˢ Icc (-R) R

theorem supportBox_measurable (R : ℝ) : MeasurableSet (supportBox R) :=
  (box_measurable R).prod measurableSet_Icc

theorem supportBox_finite (R : ℝ) (hR : 0 ≤ R) : (volume : Measure X) (supportBox R) ≠ ⊤ := by
  change ((volume : Measure Vec).prod volume) (box R ×ˢ Icc (-R) R) ≠ _
  simp only [Measure.prod_prod,box_volume R hR,Real.volume_Icc]
  finiteness

theorem shiftInput_measurable :
    Measurable (fun p : (ℝ × X) × Vec => (p.2,baseScalar p.1.2 p.2 + p.1.1)) := by
  unfold baseScalar SmoothPred.M2DetBridge.det
  fun_prop

theorem shiftForward_measurable (A : X → X → ℂ) (F : X → ℂ)
    (hA : Measurable (Function.uncurry A)) (hF : Measurable F) :
    Measurable (Function.uncurry (fun u x => shiftForward u A F x)) := by
  have h1 : Measurable (fun p : (ℝ × X) × Vec => p.1.2) := measurable_snd.comp measurable_fst
  exact (((hA.comp (h1.prodMk shiftInput_measurable)).mul
    (hF.comp shiftInput_measurable)).stronglyMeasurable.integral_prod_right').measurable

theorem shiftForward_norm (A : X → X → ℂ) (F : X → ℂ)
    (R M N : ℝ) (hR : 0 ≤ R) (hM : 0 ≤ M)
    (ha : ∀ x y, ‖A x y‖ ≤ M) (hf : ∀ x, ‖F x‖ ≤ N)
    (hs : ∀ x y, A x y ≠ 0 → y ∈ supportBox R)
    (u : ℝ) (x : X) :
    ‖shiftForward u A F x‖ ≤ (2*R)^2 * (M*N) := by
  let f (j : Vec) := A x (j,baseScalar x j + u)*F (j,baseScalar x j + u)
  have hZ : Function.support f ⊆ box R := by
    intro j hj
    exact (hs x (j,baseScalar x j + u) (fun hz => hj (by simp [f,hz]))).1
  have h1 : (∫ j, f j) = ∫ j in box R, f j :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun j hj => by
      by_contra hne; exact hj (hZ hne))).symm
  change ‖∫ j, f j‖ ≤ _
  rw [h1]
  have hm (j : Vec) : ‖f j‖ ≤ M*N := by
    dsimp only [f]
    rw [norm_mul]
    exact mul_le_mul (ha _ _) (hf _) (norm_nonneg _) hM
  have hfinite : (volume : Measure Vec) (box R) < ⊤ := by
    rw [box_volume _ hR]
    finiteness
  refine (norm_setIntegral_le_of_norm_le_const hfinite (fun j hj => hm j)).trans_eq ?_
  rw [measureReal_def,box_volume R hR,ENNReal.toReal_ofReal (by positivity)]
  ring

theorem sharp_gap_support {R U : ℝ}
    (hR : 0 ≤ R) (hU : 2*R^2+2*R < U)
    {x y : X} (hx : x ∈ supportBox R) (hy : y ∈ supportBox R) :
    |gap x y| < U := by
  unfold gap baseScalar SmoothPred.M2DetBridge.det
  have h₁ : |x.1.1 * y.1.2| ≤ R^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (abs_le.mpr hx.1.1) (abs_le.mpr hy.1.2) (abs_nonneg _) hR
  have h₂ : |x.1.2 * y.1.1| ≤ R^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (abs_le.mpr hx.1.2) (abs_le.mpr hy.1.1) (abs_nonneg _) hR
  have hy' := abs_le.mpr hy.2
  have hx' := abs_le.mpr hx.2
  have hm := (abs_sub _ _).trans (add_le_add h₁ h₂)
  have hl := (abs_sub _ _).trans (add_le_add hx' hm)
  linarith only [(abs_sub y.2 (x.2-(x.1.1*y.1.2-x.1.2*y.1.1))).trans (add_le_add hy' hl),hU]



end
end SmoothPred.M1Sharp

end


section
namespace SmoothPred.M1Sharp
open MeasureTheory Set Real
open SmoothPred.M1Operator SmoothPred.M1BadTubes SmoothPred.M1Fibre SmoothPred.M3
open scoped ENNReal Interval

noncomputable section

set_option maxHeartbeats 4200000 in
theorem sharp_energy_of_shifted (R U P M N σ : ℝ)
    (hR : 0 ≤ R) (hU : 1 ≤ U) (hUbig : 2*R^2+2*R < U)
    (hP : 1 ≤ P) (hM : 0 ≤ M) (hN : 0 ≤ N) (hσ : 0 ≤ σ)
    (A : X → X → ℂ) (F : X → ℂ)
    (hA : Measurable (Function.uncurry A)) (hF : Measurable F)
    (hAb : ∀ x y, ‖A x y‖ ≤ M) (hFb : ∀ y, ‖F y‖ ≤ N)
    (hS : ∀ x y, A x y ≠ 0 → x ∈ supportBox R ∧ y ∈ supportBox R)
    (hshift : ∀ u ∈ Icc (-U) U, l2Energy volume (shiftForward u A F) ≤ σ^2*l2Energy volume F) :
    l2Energy volume (sharpAction P A F) ≤
      ((4+2*log (U*P))*σ)^2 * l2Energy volume F := by
  let μ := (volume : Measure ℝ).restrict (Ioc (-U) U)
  let G := fun u => shiftForward u A F
  have hm : μ Set.univ < ⊤ := by
    unfold μ
    rw [Measure.restrict_apply_univ,Real.volume_Ioc]
    finiteness
  letI : IsFiniteMeasure μ := ⟨hm⟩
  have hu : -U ≤ U := by linarith
  have hp : 0 ≤ P := by linarith
  have hD := (sharp_continuous hp).measurable
  have hG := shiftForward_measurable A F hA hF
  have hGB (u x) : ‖G u x‖ ≤ (2*R)^2*(M*N) :=
    shiftForward_norm A F R M N hR hM hAb hFb (fun i j hh => (hS i j hh).2) u x
  have hGzero (u x) (hx : x ∉ supportBox R) : G u x = 0 := by
    have Hz (j : Vec) : A x (j,baseScalar x j+u) = 0 := by
      by_contra hc
      exact hx (hS _ _ hc).1
    simp [G,shiftForward,Hz]
  have hD1 : Integrable (fun u => ‖sharp P u‖) μ := by
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hu).mp ((sharp_continuous hp).norm.intervalIntegrable (-U) U)
  have hpJ : Measurable (fun p : X × ℝ => ‖sharp P p.2‖*‖G p.2 p.1‖^2) :=
    (hD.norm.comp measurable_snd).mul ((hG.comp measurable_swap).norm.pow_const 2)
  let C := (2*P) * ((2*R)^2*(M*N))^2
  have hprod : Integrable (fun p : X × ℝ => ‖sharp P p.2‖*‖G p.2 p.1‖^2)
      ((volume : Measure X).prod μ) := by
    refine bounded_support_integrable hpJ ((supportBox_measurable R).prod MeasurableSet.univ)
      ?_ C ?_ ?_
    · rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top (supportBox_finite R hR) (ne_of_lt hm)
    · intro p
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul (sharp_norm_flat hp) (pow_le_pow_left₀ (norm_nonneg _) (hGB p.2 p.1) _)
        (sq_nonneg _) (by positivity)
    · intro p hpn
      have hx : p.1 ∉ supportBox R := fun hh => hpn ⟨hh,mem_univ _⟩
      simp [hGzero p.2 p.1 hx]
  have hsec (x : X) : Integrable (fun u => ‖sharp P u‖ * ‖G u x‖^2) μ := by
    have hme : Measurable (fun u : ℝ => ‖sharp P u‖ * ‖shiftForward u A F x‖^2) :=
      hD.norm.mul ((hG.comp (measurable_id.prodMk measurable_const)).norm.pow_const 2)
    have hcint : Integrable (fun _ : ℝ => C) μ := integrable_const C
    refine Integrable.mono' hcint hme.aestronglyMeasurable (Filter.Eventually.of_forall ?_)
    intro u
    change ‖‖sharp P u‖ * ‖G u x‖^2‖ ≤ C
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (sq_nonneg _))]
    exact mul_le_mul (sharp_norm_flat hp) (pow_le_pow_left₀ (norm_nonneg _) (hGB u x) _)
      (sq_nonneg _) (by positivity)
  have hsh : ∀ᵐ u ∂μ, l2Energy volume (G u) ≤ σ^2*l2Energy volume F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc (μ:=volume) (s:=Ioc (-U) U)] with u h
    exact hshift u ⟨h.1.le,h.2⟩
  have hmod := energy_of_weighted_average (μ:=μ) (ν:=(volume : Measure X)) (sharp P)
    G (σ^2*l2Energy volume F) (mul_nonneg (sq_nonneg _) (l2Energy_nonneg _ _))
    hD hD1 hG hprod hsec hsh
  have hAeq (x) : sharpAction P A F x = ∫ u, sharp P u * G u x ∂μ := by
    rw [← intervalIntegral.integral_of_le hu]
    apply sharpAction_average P U (by linarith) A F x
      (fun y hy => sharp_gap_support hR hUbig (hS _ _ hy).1 (hS _ _ hy).2)
    · have Hm : Measurable (fun y : X => (A x y * F y) * sharp P (gap x y)) :=
        ((hA.comp (measurable_const.prodMk measurable_id)).mul hF).mul
          (hD.comp (by unfold gap baseScalar SmoothPred.M2DetBridge.det; fun_prop))
      refine bounded_support_integrable Hm (supportBox_measurable R) (supportBox_finite R hR)
        (M*N*(2*P)) ?_ ?_
      · intro y
        rw [norm_mul,norm_mul]
        exact mul_le_mul (mul_le_mul (hAb _ _) (hFb _) (norm_nonneg _) hM)
          (sharp_norm_flat hp) (norm_nonneg _) (mul_nonneg hM hN)
      · intro y hy
        have hz : A x y = 0 := by by_contra hc; exact hy (hS _ _ hc).2
        simp [hz]
    · let F' (p : Vec × ℝ) : X := (p.1,baseScalar x p.1+p.2)
      have hF' : Measurable F' := by
        unfold F' baseScalar SmoothPred.M2DetBridge.det
        fun_prop
      have Hm : Measurable (fun p : Vec × ℝ => (A x (F' p)*F (F' p))*sharp P p.2) :=
        (((hA.comp (measurable_const.prodMk hF')).mul (hF.comp hF'))).mul (hD.comp measurable_snd)
      refine bounded_support_integrable Hm ((box_measurable R).prod MeasurableSet.univ) ?_
        (M*N*(2*P)) ?_ ?_
      · rw [Measure.prod_prod,box_volume _ hR]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ne_of_lt hm)
      · intro p
        rw [norm_mul,norm_mul]
        exact mul_le_mul (mul_le_mul (hAb _ _) (hFb _) (norm_nonneg _) hM)
          (sharp_norm_flat hp) (norm_nonneg _) (mul_nonneg hM hN)
      · intro p hpn
        have hz : A x (F' p) = 0 := by
          by_contra hc
          exact hpn ⟨(hS _ _ hc).2.1,mem_univ _⟩
        change (A x (F' p)*F (F' p))*sharp P p.2 = 0
        simp [hz]
  have hcap : (∫ u, ‖sharp P u‖ ∂μ) ≤ 4+2*log (U*P) := by
    unfold μ
    rw [← intervalIntegral.integral_of_le hu]
    exact sharp_norm_integral hP hU
  simp_rw [← hAeq] at hmod
  refine hmod.trans ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) hcap _) (mul_nonneg (sq_nonneg σ) (l2Energy_nonneg _ _))

end
end SmoothPred.M1Sharp

end


section
namespace SmoothPred.M1SharpPhysical

open MeasureTheory Set Real SmoothPred.M1Energy SmoothPred.M1Operator SmoothPred.M1Fibre
  SmoothPred.M1BadTubes SmoothPred.M1BadForm SmoothPred.M1ShiftNorm SmoothPred.M1InputClip
  SmoothPred.M1Trivial SmoothPred.M1Sharp SmoothPred.M3
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1200000 in
theorem rect_subset_supportBox (R R₀ a b : ℝ) (hR : R≤R₀) (ha : 0<a) (hb : b≤R₀) :
    rect R a b ⊆ supportBox R₀ := by
  intro x hx
  refine ⟨⟨⟨?_,?_⟩,⟨?_,?_⟩⟩,⟨?_,hx.2.2.trans hb⟩⟩
  · linarith [hx.1.1.1]
  · linarith [hx.1.1.2]
  · linarith [hx.1.2.1]
  · linarith [hx.1.2.2]
  · linarith [hx.2.1,hx.2.2]

set_option maxHeartbeats 1200000 in
theorem sharpAction_measurable (P : ℝ) (hP : 0≤P) (A : X→X→ℂ) (F : X→ℂ)
    (hA : Measurable (Function.uncurry A)) (hF : Measurable F) :
    Measurable (sharpAction P A F) := by
  have hg : Measurable (Function.uncurry gap) := by
    unfold gap baseScalar Function.uncurry SmoothPred.M2DetBridge.det
    fun_prop
  let g (p : X×X) := (A p.1 p.2*F p.2)*sharp P (gap p.1 p.2)
  have hm : Measurable g := (hA.mul (hF.comp measurable_snd)).mul
    ((sharp_continuous hP).measurable.comp hg)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

set_option maxHeartbeats 1200000 in
theorem sharpAction_compact_memLp (P R M N : ℝ) (hP : 0≤P) (hR : 0≤R) (hM : 0≤M)
    (A : X→X→ℂ) (F : X→ℂ) (hA : Measurable (Function.uncurry A)) (hF : Measurable F)
    (hbA : ∀ x y, ‖A x y‖≤M) (hbF : ∀ x, ‖F x‖≤N)
    (hs : ∀ x y, A x y≠0 → x∈supportBox R ∧ y∈supportBox R) :
    MemLp (sharpAction P A F) 2 (volume : Measure X) := by
  have hN : 0≤N := (norm_nonneg _).trans (hbF (0,0))
  have hm := sharpAction_measurable P hP A F hA hF
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr ?_
  have hb (x : X) : ‖sharpAction P A F x‖≤(volume : Measure X).real (supportBox R)*(M*N*(2*P)) := by
    have hp (y : X) : ‖(A x y*F y)*sharp P (gap x y)‖≤M*N*(2*P) := by
      rw [norm_mul,norm_mul]
      exact mul_le_mul (mul_le_mul (hbA _ _) (hbF _) (norm_nonneg _) hM)
        (sharp_norm_flat hP) (norm_nonneg _) (mul_nonneg hM hN)
    have harg : Measurable (gap x) := by unfold gap baseScalar SmoothPred.M2DetBridge.det; fun_prop
    have hf : Measurable (fun y => (A x y*F y)*sharp P (gap x y)) :=
      ((hA.comp (measurable_const.prodMk measurable_id)).mul hF).mul
        ((sharp_continuous hP).measurable.comp harg)
    apply bounded_integral_norm (supportBox_measurable R) (supportBox_finite R hR) hf.stronglyMeasurable _ hp
    intro y hy
    have hz : A x y=0 := by by_contra hn; exact hy (hs x y hn).2
    rw [hz,zero_mul,zero_mul]
  have hz (x : X) (hx : x∉supportBox R) : sharpAction P A F x=0 := by
    have h0 (y : X) : A x y=0 := by by_contra hn; exact hx (hs x y hn).1
    unfold sharpAction
    simp_rw [h0,zero_mul,integral_zero]
  exact formEnergy_integrable (sharpAction P A F) R (-R) R _ hR hm hb hz

set_option maxHeartbeats 1200000 in
theorem actual_support_sharp (w : X→X→ℂ) (p : Vec) (τ R R₀ a b : ℝ)
    (hR : R≤R₀) (ha : 0<a) (hb : b≤R₀)
    (hs : ∀ x y, w x y ≠ 0 → x∈rect R a b ∧ y∈rect R a b) :
    ∀ x y, actualWeight w p τ x y ≠ 0 → x∈supportBox R₀ ∧ y∈supportBox R₀ := by
  intro x y hn
  obtain ⟨hx,hy⟩ := hs _ _ (actual_ne_zero w p τ _ _ hn)
  exact ⟨rect_subset_supportBox R R₀ a b hR ha hb hx,rect_subset_supportBox R R₀ a b hR ha hb hy⟩

set_option maxHeartbeats 1200000 in
def sharpFactor (U P : ℝ) : ℝ := 4+2*Real.log (U*P)

set_option maxHeartbeats 1200000 in
theorem sharpFactor_nonneg (U P : ℝ) (hU : 1≤U) (hP : 1≤P) :
    0 ≤ sharpFactor U P := by
  have hh : 1≤U*P := by nlinarith
  unfold sharpFactor
  linarith [Real.log_nonneg hh]

set_option maxHeartbeats 1200000 in
theorem actual_sharp_low (w : X→X→ℂ) (p : Vec) (F : X→ℂ)
    (τ R R₀ U P a b M N : ℝ)
    (ha : 0<a) (hR : 0≤R) (hRR : R≤R₀) (hb : b≤R₀)
    (hU : 1≤U) (hUbig : 2*R₀^2+2*R₀<U) (hP : 1≤P) (hM : 0≤M)
    (hw : Measurable (Function.uncurry w)) (hw₀ : ∀ x y, ‖w x y‖≤M)
    (hs : ∀ x y, w x y≠0 → x∈rect R a b ∧ y∈rect R a b)
    (hF : Measurable F) (hFN : ∀ x, ‖F x‖≤N) (hF2 : MemLp F 2 (volume : Measure X)) :
    let A := actualWeight w p τ
    l2Energy volume (sharpAction P A F) ≤
      (sharpFactor U P*Real.sqrt (trivialBudget R M))^2 * l2Energy volume F ∧
      MemLp (sharpAction P A F) 2 (volume : Measure X) := by
  let A := actualWeight w p τ
  let σ := Real.sqrt (trivialBudget R M)
  have hσ : 0≤σ := Real.sqrt_nonneg _
  have hσ2 : σ^2=trivialBudget R M := Real.sq_sqrt (trivial_budget_nonneg R M)
  have hA := actualWeight_measurable w p τ hw
  have hbA (x y : X) : ‖A x y‖≤M := (actualWeight_norm w p τ x y).trans_le (hw₀ x y)
  have hsA := actual_support_sharp w p τ R R₀ a b hRR ha hb hs
  have hN : 0≤N := (norm_nonneg _).trans (hFN (0,0))
  have hFi := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF2
  have hShift (u : ℝ) (hu : u∈Icc (-U) U) :
      l2Energy volume (shiftForward u A F) ≤ σ^2*l2Energy volume F := by
    rw [hσ2]
    exact shifted_trivial_energy_integrable w p F τ u U R a b M N (abs_le.mpr hu)
      hR hM hw hw₀ hs hF hFN hFi
  exact ⟨sharp_energy_of_shifted R₀ U P M N σ (hR.trans hRR) hU hUbig hP hM hN hσ A F hA hF hbA hFN hsA hShift,
    sharpAction_compact_memLp P R₀ M N (zero_le_one.trans hP) (hR.trans hRR) hM A F hA hF hbA hFN hsA⟩

set_option maxHeartbeats 1200000 in
theorem actual_sharp_high (w : X→X→ℂ) (p : Vec) (F : X→ℂ)
    (τ R R₀ U P a b P₀ η M C N : ℝ)
    (ha : 0<a) (hab : a≤b) (hR : 0<R) (hRR : R≤R₀) (hb : b≤R₀)
    (hU : 1≤U) (hUbig : 2*R₀^2+2*R₀<U) (hP : 1≤P)
    (hP₀ : 0<P₀) (hη : 0<η) (hτ : 1≤|τ|) (hM : 0≤M) (hC : 0≤C) (hp : ‖p‖≤P₀)
    (hw : Measurable (Function.uncurry w)) (hw₁ : ∀ x, ContDiff ℝ 1 (w x))
    (hw₀ : ∀ x y, ‖w x y‖≤M) (hwD : ∀ x y, ‖fderiv ℝ (w x) y‖≤C)
    (hs : ∀ x y, w x y≠0 → x∈rect R a b ∧ y∈rect R a b ∧ η≤|dot p x.1|)
    (hF : Measurable F) (hFN : ∀ x, ‖F x‖≤N) (hF2 : MemLp F 2 (volume : Measure X)) :
    let A := actualWeight w p τ
    l2Energy volume (sharpAction P A F) ≤
      (sharpFactor U P*Real.sqrt (decayPrefactor R a b U P₀ η M C*m1Decay τ))^2 * l2Energy volume F ∧
      MemLp (sharpAction P A F) 2 (volume : Measure X) := by
  let A := actualWeight w p τ
  let Q := decayPrefactor R a b U P₀ η M C*m1Decay τ
  let σ := Real.sqrt Q
  have hQ : 0≤Q := mul_nonneg
    (decayPrefactor_nonneg R a b U P₀ η M C hR.le (ha.trans_le hab).le hP₀.le hη.le hM hC)
    (m1Decay_parameters τ hτ).1.le
  have hσ : 0≤σ := Real.sqrt_nonneg _
  have hσ2 : σ^2=Q := Real.sq_sqrt hQ
  have hA := actualWeight_measurable w p τ hw
  have hbA (x y : X) : ‖A x y‖≤M := (actualWeight_norm w p τ x y).trans_le (hw₀ x y)
  have hsA := actual_support_sharp w p τ R R₀ a b hRR ha hb (fun x y hn => ⟨(hs x y hn).1,(hs x y hn).2.1⟩)
  have hN : 0≤N := (norm_nonneg _).trans (hFN (0,0))
  have hFi := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF2
  have hShift (u : ℝ) (hu : u∈Icc (-U) U) :
      l2Energy volume (shiftForward u A F) ≤ σ^2*l2Energy volume F := by
    rw [hσ2]
    exact shifted_decay_energy_integrable w p F τ u U R a b P₀ η M C N (abs_le.mpr hu)
      ha hab hR hP₀ hη hτ hM hC hp hw hw₁ hw₀ hwD hs hF hFN hFi
  exact ⟨sharp_energy_of_shifted R₀ U P M N σ (hR.le.trans hRR) hU hUbig hP hM hN hσ A F hA hF hbA hFN hsA hShift,
    sharpAction_compact_memLp P R₀ M N (zero_le_one.trans hP) (hR.le.trans hRR) hM A F hA hF hbA hFN hsA⟩



end
end SmoothPred.M1SharpPhysical

end


section
namespace SmoothPred.M3
open Finset Set MeasureTheory Real
open scoped ENNReal NNReal BigOperators Interval Classical
noncomputable section

set_option maxHeartbeats 1000000 in
def gridClosure (R : ℕ) (A C B : ℝ) (p : Pos3) : Set Real3 :=
  Icc ((p.1:ℝ)/A) (((p.1:ℝ)+R)/A) ×ˢ
    Icc ((p.2.1:ℝ)/C) (((p.2.1:ℝ)+R)/C) ×ˢ
    Icc ((p.2.2:ℝ)/B) (((p.2.2:ℝ)+R)/B)

set_option maxHeartbeats 1000000 in
theorem gridClosure_compact (R : ℕ) (A C B : ℝ) (p : Pos3) :
    IsCompact (gridClosure R A C B p) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

set_option maxHeartbeats 1000000 in
theorem gridCell_le_closure (R : ℕ) (A C B : ℝ) (p : Pos3) :
    gridCell R A C B p ⊆ gridClosure R A C B p :=
  prod_mono Ioc_subset_Icc_self (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

set_option maxHeartbeats 1000000 in
theorem continuous_realWindow {P : ℝ} (hP : 0≤P) {W : Real3 → Real3 → ℂ}
    (hW : Continuous (Function.uncurry W)) : Continuous (Function.uncurry (realWindow P W)) := by
  let F (a : ℝ) := ∫ ξ in -P..P, SmoothPred.D5.e (ξ*a)
  have hf : Continuous F := by
    let C : ℝ≥0 := ⟨4*Real.pi*P^2,by positivity⟩
    have hL : LipschitzWith C F := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      rw [dist_eq_norm,Real.dist_eq]
      exact intWave_lipschitz hP
    exact hL.continuous
  have harg : Continuous (Function.uncurry correlArg) := by
    unfold correlArg Function.uncurry
    fun_prop
  exact hW.mul (hf.comp harg)

set_option maxHeartbeats 1000000 in
theorem cell_integrable_inner {K : Real3 → Real3 → ℂ}
    (hK : Continuous (Function.uncurry K)) (R : ℕ) (A C B : ℝ) (x : Real3) (q : Pos3) :
    IntegrableOn (K x) (gridCell R A C B q) volume := by
  have h : Continuous (K x) := by
    have h' : Continuous (fun y : Real3 => (x,y)) := by fun_prop
    simpa only [Function.comp_def,Function.uncurry] using hK.comp h'
  exact (h.continuousOn.integrableOn_compact (gridClosure_compact R A C B q)).mono_set (gridCell_le_closure R A C B q)

set_option maxHeartbeats 1000000 in
theorem cell_integral_continuous {K : Real3 → Real3 → ℂ}
    (hK : Continuous (Function.uncurry K)) (R : ℕ) (A C B : ℝ) (q : Pos3) :
    Continuous (fun x => ∫ y in gridCell R A C B q, K x y ∂volume) := by
  let ν := (volume : Measure Real3).restrict (gridCell R A C B q)
  have hν : IsLocallyFiniteMeasure ν :=
    inferInstanceAs (IsLocallyFiniteMeasure ((volume : Measure Real3).restrict _))
  have hh := continuous_parametric_integral_of_continuous (μ:=ν) hK
    (gridClosure_compact R A C B q)
  convert hh using 1
  funext x
  dsimp only [ν]
  rw [Measure.restrict_restrict (gridClosure_compact R A C B q).isClosed.measurableSet,
    Set.inter_eq_right.mpr (gridCell_le_closure R A C B q)]

set_option maxHeartbeats 1000000 in
theorem cell_integrable_outer {K : Real3 → Real3 → ℂ}
    (hK : Continuous (Function.uncurry K)) (R : ℕ) (A C B : ℝ) (p q : Pos3) :
    IntegrableOn (fun x => ∫ y in gridCell R A C B q, K x y ∂volume)
      (gridCell R A C B p) volume :=
  ((cell_integral_continuous hK R A C B q).continuousOn.integrableOn_compact
    (gridClosure_compact R A C B p)).mono_set (gridCell_le_closure R A C B p)



set_option maxHeartbeats 1000000 in
theorem window_cell_regularity {P : ℝ} (hP : 0≤P) {W : Real3 → Real3 → ℂ}
    (hW : Continuous (Function.uncurry W)) (R : ℕ) (A C B : ℝ) :
    (∀ x q, IntegrableOn (realWindow P W x) (gridCell R A C B q) volume) ∧
    (∀ p q, IntegrableOn (fun x => ∫ y in gridCell R A C B q, realWindow P W x y ∂volume)
      (gridCell R A C B p) volume) :=
  ⟨cell_integrable_inner (continuous_realWindow hP hW) R A C B,
    cell_integrable_outer (continuous_realWindow hP hW) R A C B⟩


end
end SmoothPred.M3

end


section
namespace SmoothPred.M1WindowBound

open MeasureTheory Set Real SmoothPred.M1Energy SmoothPred.M1Operator SmoothPred.M1Fibre
  SmoothPred.M1Sharp SmoothPred.M1SharpPhysical SmoothPred.M1ShiftNorm SmoothPred.M1Trivial
  SmoothPred.M1Oscillation SmoothPred.M3
open scoped ENNReal

noncomputable section

set_option maxHeartbeats 1400000 in
def physicalW (w : X→X→ℂ) (p : Vec) (τ : ℝ) (x y : Real3) : ℂ :=
  actualWeight w p τ (toReal3.symm x) (toReal3.symm y)

set_option maxHeartbeats 1400000 in
theorem physicalW_roundtrip (w : X→X→ℂ) (p : Vec) (τ : ℝ) :
    (fun i j => physicalW w p τ (toReal3 i) (toReal3 j)) = actualWeight w p τ := by
  funext i j
  simp [physicalW]

set_option maxHeartbeats 1400000 in
theorem transfer_sharp_window (P σ : ℝ) (A : X→X→ℂ) (W : Real3→Real3→ℂ) (F : Real3→ℂ)
    (hW : (fun i j => W (toReal3 i) (toReal3 j))=A)
    (h : l2Energy volume (sharpAction P A (F ∘ toReal3))≤σ^2*l2Energy volume (F ∘ toReal3) ∧
      MemLp (sharpAction P A (F ∘ toReal3)) 2 (volume : Measure X)) :
    l2Energy volume (realAct volume (realWindow P W) F)≤σ^2*l2Energy volume F ∧
      MemLp (realAct volume (realWindow P W) F) 2 (volume : Measure Real3) := by
  have hmp := toReal3_measurePreserving.symm toReal3
  have hval (x : Real3) : realAct volume (realWindow P W) F x =
      sharpAction P A (F∘toReal3) (toReal3.symm x) := by
    have h0 := realAct_eq_sharpAction P W F (toReal3.symm x)
    rw [hW,MeasurableEquiv.apply_symm_apply] at h0
    exact h0
  have heq : realAct volume (realWindow P W) F = sharpAction P A (F∘toReal3) ∘ toReal3.symm := funext hval
  have hEin : l2Energy volume (F∘toReal3)=l2Energy volume F :=
    toReal3_measurePreserving.integral_comp toReal3.measurableEmbedding (fun x => ‖F x‖^2)
  have hEout : l2Energy volume (realAct volume (realWindow P W) F) =
      l2Energy volume (sharpAction P A (F∘toReal3)) := by
    rw [heq]
    exact hmp.integral_comp toReal3.symm.measurableEmbedding (fun x => ‖sharpAction P A (F∘toReal3) x‖^2)
  refine ⟨?_,?_⟩
  · rw [hEout,← hEin]
    exact h.1
  · rw [heq]
    exact h.2.comp_measurePreserving hmp

set_option maxHeartbeats 1400000 in
theorem window_energy_low (w : X→X→ℂ) (p : Vec) (F : Real3→ℂ)
    (τ R R₀ U P a b M N : ℝ)
    (ha : 0<a) (hR : 0≤R) (hRR : R≤R₀) (hb : b≤R₀)
    (hU : 1≤U) (hUbig : 2*R₀^2+2*R₀<U) (hP : 1≤P) (hM : 0≤M)
    (hw : Measurable (Function.uncurry w)) (hw₀ : ∀ x y, ‖w x y‖≤M)
    (hs : ∀ x y, w x y≠0 → x∈rect R a b ∧ y∈rect R a b)
    (hF : Measurable F) (hFN : ∀ x, ‖F x‖≤N) (hF2 : MemLp F 2 (volume : Measure Real3)) :
    let W := physicalW w p τ
    l2Energy volume (realAct volume (realWindow P W) F) ≤
      (sharpFactor U P*Real.sqrt (trivialBudget R M))^2 * l2Energy volume F ∧
      MemLp (realAct volume (realWindow P W) F) 2 (volume : Measure Real3) :=
  transfer_sharp_window P _ _ _ _ (physicalW_roundtrip w p τ)
    (actual_sharp_low w p (F∘toReal3) τ R R₀ U P a b M N ha hR hRR hb hU hUbig hP hM hw hw₀ hs
      (hF.comp toReal3.measurable) (fun x => hFN (toReal3 x))
      (hF2.comp_measurePreserving toReal3_measurePreserving))

set_option maxHeartbeats 1400000 in
theorem window_energy_high (w : X→X→ℂ) (p : Vec) (F : Real3→ℂ)
    (τ R R₀ U P a b P₀ η M C N : ℝ)
    (ha : 0<a) (hab : a≤b) (hR : 0<R) (hRR : R≤R₀) (hb : b≤R₀)
    (hU : 1≤U) (hUbig : 2*R₀^2+2*R₀<U) (hP : 1≤P)
    (hP₀ : 0<P₀) (hη : 0<η) (hτ : 1≤|τ|) (hM : 0≤M) (hC : 0≤C) (hp : ‖p‖≤P₀)
    (hw : Measurable (Function.uncurry w)) (hw₁ : ∀ x, ContDiff ℝ 1 (w x))
    (hw₀ : ∀ x y, ‖w x y‖≤M) (hwD : ∀ x y, ‖fderiv ℝ (w x) y‖≤C)
    (hs : ∀ x y, w x y≠0 → x∈rect R a b ∧ y∈rect R a b ∧ η≤|dot p x.1|)
    (hF : Measurable F) (hFN : ∀ x, ‖F x‖≤N) (hF2 : MemLp F 2 (volume : Measure Real3)) :
    let W := physicalW w p τ
    l2Energy volume (realAct volume (realWindow P W) F) ≤
      (sharpFactor U P*Real.sqrt (decayPrefactor R a b U P₀ η M C*m1Decay τ))^2 * l2Energy volume F ∧
      MemLp (realAct volume (realWindow P W) F) 2 (volume : Measure Real3) :=
  transfer_sharp_window P _ _ _ _ (physicalW_roundtrip w p τ)
    (actual_sharp_high w p (F∘toReal3) τ R R₀ U P a b P₀ η M C N ha hab hR hRR hb hU hUbig hP
      hP₀ hη hτ hM hC hp hw hw₁ hw₀ hwD hs
      (hF.comp toReal3.measurable) (fun x => hFN (toReal3 x))
      (hF2.comp_measurePreserving toReal3_measurePreserving))



end
end SmoothPred.M1WindowBound

end


section
open Finset Set Real
open scoped Classical
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V2.Intrinsic
open SmoothPred.V5 SmoothPred.V2.Count SmoothPred.M3
open SmoothPred.M2PhysicalBridge SmoothPred.M2DetBridge SmoothPred.M2GateFibre
open SmoothPred.M1WindowBound SmoothPred.M1Operator SmoothPred.M1SharpPhysical SmoothPred.M1Sharp
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K d D W q : ℕ} [NeZero q] {m : MarkBox K} {ρ : ℝ}
variable {S T : Finset (Repeat.Node (Fin K))} (C : ChartEnvelope m d D W q ρ S T)

def ChartEnvelope.windowPoint (u : ↥(S∪T)) : SmoothPred.M1Operator.X :=
  toReal3.symm (anchor C.A₁ C.A₂ (m.B:ℝ) (C.sample u))

def ChartEnvelope.windowLinear : SmoothPred.M1Fibre.Vec :=
  (C.linear.choose,C.linear.choose_spec.choose)

theorem ChartEnvelope.markUnit (u : ↥(S∪T)) : IsUnit ((C.sample u).2.2 : ZMod q) := by
  simpa only [ChartEnvelope.sample,Int.cast_natCast] using
    (ZMod.isUnit_iff_coprime (tagProductNat u.val.2) q).mpr (C.markCoprime _ u.property)

theorem ChartEnvelope.windowPoint_linear (u : ↥(S∪T)) :
    SmoothPred.M1Fibre.dot C.windowLinear (C.windowPoint u).1 = tau ρ u.val.1 :=
  (C.linearAt_placed u).symm

theorem ChartEnvelope.principal_physical_window
    (β U V s t : ℝ) (a : ℤ) (γ : (DetOneRows (ZMod q))) (w : SmoothPred.M1Operator.X→SmoothPred.M1Operator.X→ℂ)
    (u v : ↥(S∪T)) (hw : w (C.windowPoint u) (C.windowPoint v)=1) :
    let x := C.sample u
    let y := C.sample v
    let τ := β*(U*s)*(V*t)/((D:ℝ)*m.B)
    let W := physicalW w C.windowLinear τ
    C.principalKernel β U V s t a γ u v =
      if markGap x y=0 then
        ((m.B:ℂ)⁻¹)*W (anchor C.A₁ C.A₂ m.B x) (anchor C.A₁ C.A₂ m.B y)*
          physicalResidue (a:ZMod q) (scaledRootColumn γ D C.C₁) (scaledRootColumn γ D C.C₂) x y
      else 0 := by
  dsimp only
  let x := C.sample u
  let y := C.sample v
  let cu := scaledRootColumn γ D C.C₁
  let cv := scaledRootColumn γ D C.C₂
  have e1 : SmoothPred.M2DetBridge.det (C.coord u) (C.coord v)=x.2.2-y.2.2 ↔ markGap x y=0 := by
    change _ ↔ SmoothPred.M2DetBridge.det (C.coord u) (C.coord v)-x.2.2+y.2.2=0
    constructor <;> intro h <;> linear_combination h
  have hm : SmoothPred.M2DetBridge.det cu cv=1 := C.modular_columns_det_one γ
  have hphase : ∀ z : ℝ, e z=SmoothPred.M1Oscillation.osc ((2*Real.pi)*z) := fun _ => rfl
  unfold ChartEnvelope.principalKernel
  dsimp only
  by_cases hg : SmoothPred.M2DetBridge.det (C.coord u) (C.coord v)=x.2.2-y.2.2
  · have hh := e1.mp hg
    have hd' : SmoothPred.M2DetBridge.det (rotatedPoint γ D C.C₁ C.C₂ (C.coord u)) (rotatedPoint γ D C.C₁ C.C₂ (C.coord v)) =
        (x.2.2:ZMod q)-(y.2.2:ZMod q) := by
      unfold rotatedPoint
      rw [det_lin_pair,hm,mul_one]
      simpa only [SmoothPred.M2DetBridge.det,Int.cast_mul,Int.cast_sub] using congrArg (fun z : ℤ => (z:ZMod q)) hg
    have hgate : (y.2.2:ZMod q)=(x.2.2:ZMod q)-
        SmoothPred.M2DetBridge.det (rotatedPoint γ D C.C₁ C.C₂ (C.coord u)) (rotatedPoint γ D C.C₁ C.C₂ (C.coord v)) := by
      rw [hd']; ring
    change (if SmoothPred.M2DetBridge.det (C.coord u) (C.coord v) = x.2.2 - y.2.2 then _ else 0) =
      (if markGap x y=0 then _ else 0)
    rw [ite_eq_left hg,ite_eq_left hh]
    unfold physicalResidue SmoothPred.M2GramSupport.determinantWeight
    change _ = _ * (if (y.2.2:ZMod q)=(x.2.2:ZMod q)-SmoothPred.M2DetBridge.det
        (rotatedPoint γ D C.C₁ C.C₂ (C.coord u)) (rotatedPoint γ D C.C₁ C.C₂ (C.coord v)) ∧
        IsUnit (x.2.2:ZMod q) ∧ IsUnit (y.2.2:ZMod q) then _ else 0)
    rw [ite_eq_left ⟨hgate,C.markUnit u,C.markUnit v⟩,hphase]
    unfold physicalW actualWeight
    change _ = _ * (w (C.windowPoint u) (C.windowPoint v)*_) * _
    rw [hw,one_mul]
    congr 2
    have hF (z : ↥(S∪T)) :
        SmoothPred.M1Fibre.dot C.windowLinear (toReal3.symm (anchor C.A₁ C.A₂ (m.B:ℝ) (C.sample z))).1 =
        C.linearAt ((C.sample z).1/C.A₁) ((C.sample z).2.1/C.A₂) := rfl
    have hY (z : ↥(S∪T)) :
        (toReal3.symm (anchor C.A₁ C.A₂ (m.B:ℝ) (C.sample z))).2=((C.sample z).2.2:ℝ)/(m.B:ℝ) := rfl
    rw [hF u,hF v,hY u,hY v]
    congr 1
    ring
  · have hh : ¬ markGap x y=0 := fun hz => hg (e1.mpr hz)
    change (if SmoothPred.M2DetBridge.det (C.coord u) (C.coord v) = x.2.2 - y.2.2 then _ else 0) =
      (if markGap x y=0 then _ else 0)
    rw [ite_eq_right hg,ite_eq_right hh]

end SmoothPred.V4.Actual
end

end


section
namespace SmoothPred.M3
open Finset Set MeasureTheory Real SmoothPred.D5 SmoothPred.M6Elimination
open SmoothPred.M2DetBridge SmoothPred.M2GramSupport SmoothPred.M2GateFibre
open scoped BigOperators Interval ENNReal Matrix Classical
noncomputable section

variable {V : Type*} {N q : ℕ} [NeZero N] [NeZero q]

set_option maxHeartbeats 1800000 in
def cyclePos (geo : V → ℤ×ℤ) (x : V×ZMod N) : Pos3 :=
  ((geo x.1).1,(geo x.1).2,x.2.valMinAbs)

set_option maxHeartbeats 1800000 in
def cycleWeight (geo : V → ℤ×ℤ) (A C B : ℝ) (W : Real3 → Real3 → ℂ)
    (x y : V×ZMod N) : ℂ :=
  W (anchor A C B (cyclePos geo x)) (anchor A C B (cyclePos geo y))

set_option maxHeartbeats 1800000 in
def cycleResidue (geo : V → ℤ×ℤ) (c : ZMod q) (u v : Vec q)
    (x y : V) (b a : ZMod q) : ℂ :=
  determinantWeight c
    (lin u v ((geo x).1:ZMod q) ((geo x).2:ZMod q),b)
    (lin u v ((geo y).1:ZMod q) ((geo y).2:ZMod q),a)

set_option maxHeartbeats 1800000 in
def cycleDet (geo : V → ℤ×ℤ) (x y : V) : ℤ := det (geo x) (geo y)

set_option maxHeartbeats 1800000 in
theorem cycleRes_eq {d : ℕ} (hN : N=q*d) (geo : V → ℤ×ℤ) (c : ZMod q) (u v : Vec q)
    (x y : V×ZMod N) :
    cycleResidue geo c u v x.1 y.1 (ZMod.cast x.2) (ZMod.cast y.2) =
      physicalResidue c u v (cyclePos geo x) (cyclePos geo y) := by
  have hd : q∣N := ⟨d,hN⟩
  have h (z : ZMod N) : (ZMod.cast z : ZMod q)=(z.valMinAbs:ZMod q) := by
    conv_lhs => rw [← ZMod.coe_valMinAbs z]
    rw [ZMod.cast_intCast hd]
  rw [h x.2,h y.2]
  rfl

set_option maxHeartbeats 1800000 in
theorem cycleMarkGap (geo : V → ℤ×ℤ) (x y : V×ZMod N) :
    markGap (cyclePos geo x) (cyclePos geo y) =
      cycleDet geo x.1 y.1-x.2.valMinAbs+y.2.valMinAbs := rfl

set_option maxHeartbeats 1800000 in
theorem cyclePos_cast (geo : V → ℤ×ℤ) (x : V) (a : ℤ)
    (ha : 2*a∈Set.Ioc (-(N:ℤ)) (N:ℤ)) :
    cyclePos geo (x,(a:ZMod N))=((geo x).1,(geo x).2,a) := by
  unfold cyclePos
  rw [(ZMod.valMinAbs_spec (a:ZMod N) a).mpr ⟨rfl,by simpa only [mul_comm] using ha⟩]

set_option maxHeartbeats 1800000 in
theorem cycle_true_eq {d m r : ℕ} {R : ℕ} [NeZero R] (hN : N=q*d) (hR : R=q*m)
    (geo : V → ℤ×ℤ) (c : ZMod q) (u v : Vec q) (huv : det u v=1)
    (A C B P : ℝ) (hA : 0<A) (hC : 0<C) (hB : A*C=B)
    (W : Real3 → Real3 → ℂ) (x y : V×ZMod N) :
    (B:ℂ)⁻¹*cycleWeight geo A C B W x y*
      cycleResidue geo c u v x.1 y.1 (ZMod.cast x.2) (ZMod.cast y.2)*
      realGroup q m r (P/B) (cycleDet geo x.1 y.1-x.2.valMinAbs+y.2.valMinAbs) =
      ((1:ℂ)/(B:ℂ)^2)*rawRotated c (r:ZMod R) u v (fun _=>True) (fun _=>True)
        (ringRow R (cyclePos geo x)) (ringRow R (cyclePos geo y)) *
        realWindow P W (anchor A C B (cyclePos geo x)) (anchor A C B (cyclePos geo y)) := by
  rw [cycleRes_eq hN,← cycleMarkGap]
  simpa only [cycleWeight,true_and,ite_true] using
    (real_group_eq_m2_window hR r c u v huv (fun _=>True) (fun _=>True)
      A C B P hA hC hB W (cyclePos geo x) (cyclePos geo y))

set_option maxHeartbeats 1800000 in
theorem cycle_residue_bound (geo : V → ℤ×ℤ) (c : ZMod q) (u v : Vec q)
    (x y : V) (b a : ZMod q) : ‖cycleResidue geo c u v x y b a‖≤1 := by
  unfold cycleResidue determinantWeight
  split
  · rw [norm_wave]
  · rw [norm_zero]; norm_num





end
end SmoothPred.M3

end


section
open Finset Set Real
open scoped Classical
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V2.Intrinsic
open SmoothPred.V5 SmoothPred.V2.Count SmoothPred.M3
open SmoothPred.M2PhysicalBridge
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K d D W q : ℕ} [NeZero q] {m : MarkBox K} {ρ : ℝ}
variable {S T : Finset (Repeat.Node (Fin K))} (C : ChartEnvelope m d D W q ρ S T)

def ChartEnvelope.geoFin : Finset (ℤ×ℤ) :=
  univ.image (fun u : ↥(S∪T) => ((C.sample u).1,(C.sample u).2.1))

def ChartEnvelope.toCycle (N : ℕ) (u : ↥(S∪T)) :
    ↥C.geoFin × ZMod N :=
  (⟨((C.sample u).1,(C.sample u).2.1),mem_image.mpr ⟨u,mem_univ u,rfl⟩⟩,(C.sample u).2.2)

theorem ChartEnvelope.cyclePos_toCycle {N : ℕ} [NeZero N]
    (hN : (4:ℝ)*m.B≤N) (u : ↥(S∪T)) :
    cyclePos Subtype.val (C.toCycle N u)=C.sample u := by
  obtain ⟨_,_,_,hb,hb'⟩ := C.sample_domain u
  have hn : (4:ℤ)*m.B≤N := by exact_mod_cast hN
  have hcast : 2*(C.sample u).2.2∈Set.Ioc (-(N:ℤ)) (N:ℤ) := by
    constructor
    · have hN₀ : (0:ℤ)<N := Nat.cast_pos.mpr (NeZero.pos N)
      have hB : (0:ℤ) ≤ m.B := by positivity
      linarith
    · linarith
  have h := cyclePos_cast (V := ↥C.geoFin) (N:=N) Subtype.val
    (C.toCycle N u).1 (C.sample u).2.2 hcast
  exact h.trans (by simp only [ChartEnvelope.toCycle])

theorem ChartEnvelope.toCycle_injective {N : ℕ} [NeZero N]
    (hN : (4:ℝ)*m.B≤N) (hd : m.disjoint) :
    Function.Injective (C.toCycle N) := by
  intro u v h
  apply C.sample_injective hd
  rw [← C.cyclePos_toCycle hN u,← C.cyclePos_toCycle hN v,h]

theorem ChartEnvelope.toCycle_det_gate {N : ℕ} [NeZero N]
    (hN : (500000000000:ℝ)*m.B<N) (u v : ↥(S∪T)) :
    ((cycleDet Subtype.val (C.toCycle N u).1 (C.toCycle N v).1 : ℤ):ZMod N)
        -(C.toCycle N u).2+(C.toCycle N v).2=0 ↔
      markGap (C.sample u) (C.sample v)=0 := by
  have hB : (0:ℝ) ≤ m.B := by positivity
  have hsmall : (4:ℝ)*m.B≤N := by linarith
  have hh := C.markGap_cast_zero_iff u v hN
  rw [← C.cyclePos_toCycle hsmall u,← C.cyclePos_toCycle hsmall v,cycleMarkGap] at hh
  push_cast at hh
  rw [←C.cyclePos_toCycle hsmall u,←C.cyclePos_toCycle hsmall v,cycleMarkGap]
  simpa only [ZMod.coe_valMinAbs] using hh

end SmoothPred.V4.Actual
end

end


section
open Finset Set Real
open scoped Classical
noncomputable section
namespace SmoothPred.V4.Actual
open SmoothPred.D2 SmoothPred.D5 SmoothPred.D6 SmoothPred.V2.Intrinsic
open SmoothPred.V5 SmoothPred.V2.Count SmoothPred.M3
open SmoothPred.M2PhysicalBridge SmoothPred.M2GoodGram SmoothPred.M2SL2Lift
open SmoothPred.V2.PhaseBV
open SmoothPred.TransitionMarkFibre SmoothPred.TransitionMarkFibre.MarkBox

variable {K d D W q : ℕ} [NeZero q] {m : MarkBox K} {ρ : ℝ}
variable {S T : Finset (Repeat.Node (Fin K))} (C : ChartEnvelope m d D W q ρ S T)

theorem ChartEnvelope.geo_primitive {R : ℕ} [NeZero R] (w : ↥C.geoFin) :
    jointlyCoprime R (pointCast (q:=R) w.val) := by
  obtain ⟨z,_,hz⟩ := mem_image.mp w.property
  have h : IsCoprime (C.coord z).1 (C.coord z).2 :=
    (C.sample_domain z).1
  let v := smallCompanion (C.coord z)
  have hv : unitRow (C.coord z) v := (smallCompanion_spec h).1
  have hD : SmoothPred.M2DetBridge.det (C.coord z) v=1 := by
    simpa only [unitRow,SmoothPred.M2DetBridge.det,mul_comm] using hv
  have hw : C.coord z = w.val := hz
  rw [←hw]
  apply jointlyCoprime_of_companion _ (pointCast (q:=R) v)
  simpa only [pointCast,SmoothPred.M2DetBridge.det,Int.cast_sub,Int.cast_mul,Int.cast_one] using
    congrArg (fun x : ℤ => (x:ZMod R)) hD

theorem ChartEnvelope.cycle_primitive {R N : ℕ} [NeZero R] [NeZero N] (w : ↥C.geoFin × ZMod N) :
    jointlyCoprime R (ringRow R (cyclePos Subtype.val w)).1 :=
  C.geo_primitive w.1

end SmoothPred.V4.Actual
end

end


section
namespace SmoothPred.M3
open Finset Set Real SmoothPred.M6Elimination
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate Classical
noncomputable section

variable {N : ℕ} [NeZero N] {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 750000 in
def fourierScale (N : ℕ) : ℂ := ((sqrt (N:ℝ):ℝ):ℂ)⁻¹

set_option maxHeartbeats 750000 in
private theorem fourierScale_star (N : ℕ) : star (fourierScale N)=fourierScale N := by
  simp [fourierScale]

set_option maxHeartbeats 750000 in
theorem fourierScale_sq (N : ℕ) : fourierScale N * fourierScale N = (N:ℂ)⁻¹ := by
  unfold fourierScale
  rw [← mul_inv,← Complex.ofReal_mul,← sq,sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]

set_option maxHeartbeats 750000 in
def scalarU (s : ZMod N) : Matrix (V×ZMod N) (V×ZMod N) ℂ :=
  fun x y => if x.1=y.1 then fourierScale N*wave (s*x.2*y.2) else 0

set_option maxHeartbeats 750000 in
theorem scalarU_star (s : ZMod N) :
    (scalarU (V:=V) s).conjTranspose = scalarU (-s) := by
  ext x y
  simp only [Matrix.conjTranspose_apply,scalarU]
  by_cases h : x.1=y.1
  · rw [ite_eq_left h,ite_eq_left h.symm,star_mul',fourierScale_star,star_wave]
    congr 1
    ring
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h),star_zero]

set_option maxHeartbeats 750000 in
private theorem scalarU_unit (s : (ZMod N)ˣ) :
    scalarU (V:=V) (s:ZMod N) * scalarU (-(s:ZMod N)) = 1 := by
  ext x y
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  by_cases h : x.1=y.1
  · have hxy (w : V) (k : ZMod N) :
        scalarU (s:ZMod N) x (w,k)*scalarU (-(s:ZMod N)) (w,k) y =
          if w=x.1 then (N:ℂ)⁻¹ * wave (k*((s:ZMod N)*(x.2-y.2))) else 0 := by
      by_cases h' : w=x.1
      · simp only [scalarU,h',h,ite_true]
        calc
          _ = (fourierScale N*fourierScale N)*
            (wave ((s:ZMod N)*x.2*k)*wave (-(s:ZMod N)*k*y.2)) := by ring
          _ = _ := by rw [fourierScale_sq,← wave_add]; congr 1; ring
      · have h'' : ¬ x.1=w := Ne.symm h'
        simp [scalarU,h',h'']
    rw [sum_eq_single x.1]
    · simp only [hxy,ite_true,← mul_sum,wave_sum_mul]
      have hs : (s:ZMod N)*(x.2-y.2)=0 ↔ x.2=y.2 := by
        constructor
        · intro hZ
          apply sub_eq_zero.mp
          have hz := congrArg (fun u : ZMod N => (↑s⁻¹:ZMod N)*u) hZ
          simpa only [mul_zero,← mul_assoc,Units.inv_mul,one_mul] using hz
        · intro hZ; rw [hZ,sub_self,mul_zero]
      rw [Matrix.one_apply]
      by_cases hk : x.2=y.2
      · have hx : x=y := Prod.ext h hk
        rw [ite_eq_left hx,ite_eq_left (hs.mpr hk)]
        exact inv_mul_cancel₀ (by exact_mod_cast NeZero.ne N)
      · rw [ite_eq_right (fun he => hk (congrArg Prod.snd he)),ite_eq_right (fun he => hk (hs.mp he)),mul_zero]
    · intro z _ hz
      simp [hxy,hz]
    · simp
  · have hxy (w : V) (k : ZMod N) :
        scalarU (s:ZMod N) x (w,k)*scalarU (-(s:ZMod N)) (w,k) y=0 := by
      by_cases h' : x.1=w
      · have h'' : ¬ w=y.1 := fun hw => h (h'.trans hw)
        simp [scalarU,h',h'']
      · simp [scalarU,h']
    simp_rw [hxy,sum_const_zero,Matrix.one_apply,
      show x≠y from fun p => h (congrArg Prod.fst p),ite_false]

set_option maxHeartbeats 750000 in
theorem scalarU_unitary :
    scalarU (V:=V) (-1 : ZMod N) * (scalarU (V:=V) (-1 : ZMod N)).conjTranspose = 1 ∧
    (scalarU (V:=V) (-1 : ZMod N)).conjTranspose * scalarU (V:=V) (-1 : ZMod N) = 1 := by
  rw [scalarU_star,neg_neg]
  constructor
  · simpa only [Units.val_neg,Units.val_one,neg_neg] using
      (scalarU_unit (V:=V) (-1 : (ZMod N)ˣ))
  · simpa only [Units.val_one] using (scalarU_unit (V:=V) (1 : (ZMod N)ˣ))

end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set Real SmoothPred.M6Elimination
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexConjugate Classical
noncomputable section

variable {N : ℕ} [NeZero N] {V : Type*} [Fintype V] [DecidableEq V]



set_option maxHeartbeats 1000000 in
theorem scalarFourierKernel_matrix (A : Matrix (V×ZMod N) (V×ZMod N) ℂ) :
    scalarFourierKernel A =
      scalarU (-1 : ZMod N)*A*(scalarU (-1 : ZMod N)).conjTranspose := by
  classical
  rw [scalarU_star,neg_neg]
  ext x y
  have hm (a : ZMod N) :
      (scalarU (V:=V) (-1 : ZMod N)*A) x (y.1,a) =
      ∑ b : ZMod N, (fourierScale N*wave (-x.2*b))*A (x.1,b) (y.1,a) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    rw [sum_eq_single x.1]
    · simp [scalarU]
    · intro p _ hp
      simp [scalarU,Ne.symm hp]
    · simp
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rw [sum_eq_single y.1]
  · unfold scalarFourierKernel
    rw [sum_comm,Finset.sum_div]
    apply sum_congr rfl
    intro a _
    rw [hm,scalarU,ite_eq_left rfl,sum_mul,Finset.sum_div]
    apply sum_congr rfl
    intro b _
    have hh : (fourierScale N)^2 = (N:ℂ)⁻¹ := by rw [pow_two,fourierScale_sq]
    have hab : a*y.2 = y.2*a := mul_comm _ _
    simp only [Prod.snd,one_mul]
    rw [hab,div_eq_mul_inv,← hh]
    ring
  · intro p _ hp
    simp [scalarU,hp]
  · simp



set_option maxHeartbeats 1000000 in
theorem scalarFourier_norm_invariant (A : Matrix (V×ZMod N) (V×ZMod N) ℂ) :
    ‖scalarFourierKernel A‖ = ‖A‖ := by
  let U : Matrix (V×ZMod N) (V×ZMod N) ℂ := scalarU (-1 : ZMod N)
  have hu : U*U.conjTranspose=1 := (scalarU_unitary (V:=V) (N:=N)).1
  have hv : U.conjTranspose*U=1 := (scalarU_unitary (V:=V) (N:=N)).2
  have hU : ‖U‖ ≤ 1 := by
    apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [pow_two,← Matrix.l2_opNorm_conjTranspose_mul_self,hv,one_pow]
    change ‖Matrix.toEuclideanCLM (𝕜:=ℂ) (1 : Matrix (V×ZMod N) (V×ZMod N) ℂ)‖ ≤ 1
    rw [map_one]
    exact ContinuousLinearMap.norm_id_le
  have hs : ‖U.conjTranspose‖ ≤ 1 := by rwa [Matrix.l2_opNorm_conjTranspose]
  have hnorm (X Y Z : Matrix (V×ZMod N) (V×ZMod N) ℂ)
      (hx : ‖X‖≤1) (hz : ‖Z‖≤1) : ‖X*Y*Z‖ ≤ ‖Y‖ := by
    apply (Matrix.l2_opNorm_mul _ _).trans
    apply (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans
    exact (mul_le_of_le_one_right (by positivity) hz).trans
      (mul_le_of_le_one_left (norm_nonneg _) hx)
  rw [scalarFourierKernel_matrix]
  change ‖U*A*U.conjTranspose‖=‖A‖
  refine le_antisymm (hnorm _ _ _ hU hs) ?_
  have he : U.conjTranspose*(U*A*U.conjTranspose)*U=A := by
    calc
      _ = (U.conjTranspose*U)*A*(U.conjTranspose*U) := by simp only [mul_assoc]
      _ = _ := by rw [hv,one_mul,mul_one]
  calc
    ‖A‖ = ‖U.conjTranspose*(U*A*U.conjTranspose)*U‖ := congrArg norm he.symm
    _ ≤ ‖U*A*U.conjTranspose‖ := hnorm _ _ _ hs hU


end
end SmoothPred.M3

end


section
namespace SmoothPred.M3
open Finset Set Real SmoothPred.M6Elimination
open scoped BigOperators Matrix Matrix.Norms.L2Operator Classical
noncomputable section
variable {N q : ℕ} [NeZero N] [NeZero q]





theorem true_groups_norm {I V : Type*} [Fintype I] [Fintype V]
    {d : ℕ} (hN : N=q*d) (m r : I → ℕ)
    (hm : ∀ i, 0 < m i) (hr : ∀ i, r i < m i)
    (hdistinct : ∀ i j, i≠j → (r i:ℝ)/m i ≠ (r j:ℝ)/m j)
    {D E : ℝ} (hD : 0≤D)
    (hgap : ∀ i j, i≠j → 2*(D+E)<1/((q:ℝ)*m i*m j))
    (T : ℕ) (hcut : (T:ℝ)/(N:ℝ)≤E)
    (W : V → V → ZMod N → ZMod N → ℂ)
    (G : V → V → ZMod q → ZMod q → ℂ)
    (phase : ZMod N → V → V → ℂ)
    (physical uncut : I → Matrix (V×ZMod N) (V×ZMod N) ℂ)
    (ε εgrid εtail : ℝ) (h0 : 0≤ε) (hg : 0≤εgrid) (ht : 0≤εtail)
    (hphys : ∀ i, ‖physical i‖ ≤ ε)
    (hgrid : ∀ i, ‖physical i - uncut i‖ ≤ εgrid)
    (htail : ∀ i, ‖uncut i -
      arcPolynomial d (sampledGroup N q (m i) (r i) D) T W G phase‖ ≤ εtail) :
    ‖∑ i, physical i‖ ≤ ε + (1+(Fintype.card I:ℝ))*(εgrid+εtail) := by
  let Q : I → Matrix (V×ZMod N) (V×ZMod N) ℂ :=
    fun i => arcPolynomial d (sampledGroup N q (m i) (r i) D) T W G phase
  have err (i : I) : ‖physical i - Q i‖ ≤ εgrid+εtail := by
    calc
      _ = ‖(physical i-uncut i)+(uncut i-Q i)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖physical i-uncut i‖+‖uncut i-Q i‖ := norm_add_le _ _
      _ ≤ _ := add_le_add (hgrid i) (htail i)
  have hQ (i : I) : ‖Q i‖ ≤ ε+(εgrid+εtail) := by
    calc
      ‖Q i‖ = ‖physical i-(physical i-Q i)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖physical i‖+‖physical i-Q i‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (hphys _) (err _)
  have H : ‖∑ i, Q i‖ ≤ ε+(εgrid+εtail) := by
    rw [← scalarFourier_norm_invariant]
    exact sampled_groups_norm hN m r hm hr hdistinct hD hgap T hcut W G phase _
      (by linarith) (fun i => by rw [scalarFourier_norm_invariant]; exact hQ i)
  have hsum : ‖∑ i, (physical i-Q i)‖ ≤ (Fintype.card I:ℝ)*(εgrid+εtail) :=
    (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => err i)).trans_eq (by simp only [sum_const,nsmul_eq_mul,card_univ]))
  calc
    _ = ‖(∑ i, Q i) + ∑ i, (physical i-Q i)‖ := by rw [sum_sub_distrib]; congr 1; abel
    _ ≤ ‖∑ i, Q i‖ + ‖∑ i, (physical i-Q i)‖ := norm_add_le _ _
    _ ≤ _ := (add_le_add H hsum).trans_eq (by ring)

end
end SmoothPred.M3

end
