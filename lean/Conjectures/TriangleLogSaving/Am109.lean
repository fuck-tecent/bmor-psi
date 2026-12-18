import Mathlib

noncomputable section
open MeasureTheory Set

namespace Sample109

def E (u : ℝ) : ℂ := Complex.exp (Complex.I * (u:ℂ))
def transform (f : ℝ → ℂ) (t : ℝ) := ∫ x : ℝ, f x * E (x*t)
def mult (f : ℝ → ℂ) (x : ℝ) : ℂ := f x * (Complex.I * (x:ℂ))

theorem compact {f : ℝ → ℂ} {Ω : ℝ} (hs : ∀ x, Ω < |x| → f x = 0) :
    HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a:=-Ω) (b:=Ω)) ?_
  intro x hx
  exact abs_le.mp (le_of_not_gt (fun h => hx (hs x h)))

lemma derivE (x t : ℝ) : HasDerivAt (fun r => E (x*r)) (Complex.I * (x:ℂ) * E (x*t)) t := by
  unfold E
  simp_rw [Complex.ofReal_mul,← mul_assoc]
  convert (((hasDerivAt_id' t).ofReal_comp).const_mul (Complex.I * (x:ℂ))).cexp using 1
  push_cast
  ring

theorem derivative {f : ℝ → ℂ} (hc : Continuous f) (hs : HasCompactSupport f) (t : ℝ) :
    HasDerivAt (transform f) (transform (mult f) t) t := by
  have hmc : Continuous (mult f) := by unfold mult; fun_prop
  have hms : HasCompactSupport (mult f) := hs.mul_right
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s:=Set.univ)
    (F:=fun r x : ℝ => f x * E (x*r)) (F':=fun r x : ℝ => mult f x * E (x*r))
    (bound:=fun x => ‖mult f x‖) (x₀:=t) Filter.univ_mem
    (Filter.Eventually.of_forall fun r =>
      (show Continuous (fun x : ℝ => f x * E (x*r)) by unfold E; fun_prop).aestronglyMeasurable)
    (Continuous.integrable_of_hasCompactSupport (by unfold E; fun_prop) hs.mul_right)
    (Continuous.aestronglyMeasurable (by unfold E; fun_prop)) ?_
    (hmc.integrable_of_hasCompactSupport hms).norm ?_).2
  · exact ae_of_all _ (fun x r _ => by rw [norm_mul, E,Complex.norm_exp_I_mul_ofReal,mul_one])
  · exact ae_of_all _ (fun x r _ => by rw [mult,mul_assoc (f x)]; exact (derivE x r).const_mul _)

theorem cont {f : ℝ → ℂ} (hc : Continuous f) (hs : HasCompactSupport f) :
    Continuous (transform f) :=
  (show Differentiable ℝ (transform f) from fun t => (derivative hc hs t).differentiableAt).continuous

theorem period {D : ℝ → ℝ} (hc : Continuous D) (hp : ∀ x, 0 ≤ D x)
    {h : ℝ} (hh : 0 < h) (r : ℝ)
    (ha : ∀ t : ℝ, HasSum (fun k : ℤ => D ((k:ℝ)*h+t)) r) :
    Integrable D ∧ (∫ t : ℝ, D t) = h*r := by
  have fd : IsAddFundamentalDomain (AddSubgroup.zmultiples h) (Ioc 0 h) volume := by
    simpa using isAddFundamentalDomain_Ioc hh 0
  let b : ℤ → AddSubgroup.zmultiples h :=
    fun k => ⟨(k:ℝ)*h, AddSubgroup.mem_zmultiples_iff.mpr ⟨k, zsmul_eq_mul h k⟩⟩
  have hb : Function.Bijective b := by
    constructor
    · intro k l hkl
      have e : (k:ℝ)*h = (l:ℝ)*h := congrArg Subtype.val hkl
      exact_mod_cast mul_right_cancel₀ hh.ne' e
    · intro z
      obtain ⟨k,hk⟩ := AddSubgroup.mem_zmultiples_iff.mp z.property
      exact ⟨k, Subtype.ext ((zsmul_eq_mul h k).symm.trans hk)⟩
  have hval : (∫⁻ x, ENNReal.ofReal (D x)) = ENNReal.ofReal r * ENNReal.ofReal h := by
    rw [fd.lintegral_eq_tsum'' (fun x => ENNReal.ofReal (D x)),
      ← (Equiv.ofBijective b hb).tsum_eq]
    let g (k : ℤ) (x : ℝ) := ENNReal.ofReal (D ((k:ℝ)*h+x))
    change (∑' k : ℤ, ∫⁻ x in Ioc 0 h, g k x) = _
    have he (x : ℝ) : (∑' k : ℤ, g k x) = ENNReal.ofReal r := by
      rw [← (ha x).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => hp _) (ha x).summable]
    have hg (k : ℤ) : AEMeasurable (g k) (volume.restrict (Ioc 0 h)) :=
      ((hc.comp (continuous_const.add continuous_id)).measurable.ennreal_ofReal).aemeasurable
    rw [← lintegral_tsum hg]
    simp_rw [he]
    rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
  have hpn : 0 ≤ᵐ[volume] D := ae_of_all _ hp
  refine ⟨⟨hc.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hpn).mpr ?_⟩,?_⟩
  · rw [hval]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · have hr : 0 ≤ r := by
      rw [← (ha 0).tsum_eq]
      exact tsum_nonneg (fun _ => hp _)
    rw [integral_eq_lintegral_of_nonneg_ae hpn hc.aestronglyMeasurable,hval,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal hh.le,mul_comm]

lemma discrete {f : ℝ → ℂ} (hc : Continuous f) {Ω L : ℝ} (hΩ : 0 < Ω) (hl : 2*Ω < L)
    (hs : ∀ x, Ω < |x| → f x = 0) (t : ℝ) :
    HasSum (fun k : ℤ => ‖transform f ((k:ℝ)*(2*Real.pi/L)+t)‖^2)
      (L * ∫ x in -L/2..L/2, ‖f x‖^2) := by
  have hL : 0 < L := by linarith
  have hab : -L/2 < L/2 := by linarith
  have heq : L/2- -L/2 = L := by ring
  let g := fun x : ℝ => f x * E (x*t)
  have hgc : Continuous g := by unfold g E; fun_prop
  have hgs : HasCompactSupport g := (compact hs).mul_right
  have hgl : MemLp g 2 (volume.restrict (Ioc (-L/2) (L/2))) :=
    (hgc.memLp_of_hasCompactSupport (μ:=volume) hgs).restrict _
  have h (k : ℤ) : fourierCoeffOn hab g (-k) =
      (1/L:ℝ) • transform f ((k:ℝ)*(2*Real.pi/L)+t) := by
    rw [fourierCoeffOn_eq_integral,neg_neg,intervalIntegral.integral_of_le hab.le]
    have hw (x : ℝ) : (fourier k (x:AddCircle (L/2- -L/2))) • g x =
        f x * E (x*((k:ℝ)*(2*Real.pi/L)+t)) := by
      rw [fourier_coe_apply,smul_eq_mul]
      unfold g E
      rw [mul_left_comm,← Complex.exp_add]
      rw [heq]
      congr 2
      push_cast
      ring
    simp_rw [hw]
    rw [heq,setIntegral_eq_integral_of_forall_compl_eq_zero]
    · rfl
    intro x hx
    have hxo : Ω < |x| := by
      by_contra! hn
      exact hx (show x ∈ Ioc (-L/2) (L/2) by
        constructor <;> linarith [(abs_le.mp hn).1,(abs_le.mp hn).2])
    rw [hs x hxo,zero_mul]
  have hh := ((Equiv.neg ℤ).hasSum_iff.mpr (hasSum_sq_fourierCoeffOn hab hgl)).mul_left (L^2)
  have hh' (x : ℝ) : ‖g x‖ = ‖f x‖ := by
    rw [show g x = f x * E (x*t) by rfl, norm_mul,E, Complex.norm_exp_I_mul_ofReal,mul_one]
  have hsq (k : ℤ) : L^2 * ‖fourierCoeffOn hab g (-k)‖^2 =
      ‖transform f ((k:ℝ)*(2*Real.pi/L)+t)‖^2 := by
    rw [h, norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < 1/L)]
    field_simp
  simp only [Function.comp_apply, Equiv.neg_apply, hsq, hh', heq, smul_eq_mul] at hh
  simpa only [← mul_assoc, sq, mul_inv_cancel_right₀ hL.ne'] using hh

end Sample109

end

open Sample109

theorem Conjectures.TriangleLogSaving.Am109 : open MeasureTheory in
open scoped Classical in
let e := fun u : ℝ => Complex.exp (Complex.I*u)

∀ Ω L c : ℝ, 0 < Ω → 2*Ω < L →
 ∀ f : ℝ → ℂ, Continuous f → (∀ x, Ω < |x| → f x = 0) →
 let F := fun t : ℝ => ∫ x : ℝ, f x * e (x*t)
 let h := 2*Real.pi/L
 let v := fun j : ℤ => h*((j:ℝ)+c)
 let D := fun t : ℝ => ‖deriv F t‖^2
 Differentiable ℝ F ∧ Integrable D ∧
 HasSum (fun j => h*D (v j)) (∫ t, D t) ∧
 ∀ Z : Finset ℤ, (∀ j ∈ Z, F (v j) = 0) →
 h*(∑ j ∈ Z, D (v j)) ≤ ∫ t, D t := by
  intro e Ω L c hΩ hl f hc hs F h v D
  have hL : 0 < L := by linarith
  have hh : 0 < h := by unfold h; positivity
  have hmf : Continuous (mult f) := by unfold mult; fun_prop
  have hms : ∀ x, Ω < |x| → mult f x = 0 := fun x hx => by rw [mult,hs x hx,zero_mul]
  have hd : ∀ t, HasDerivAt F (transform (mult f) t) t := derivative hc (compact hs)
  have he : D = fun t => ‖transform (mult f) t‖^2 := by
    funext t
    unfold D
    rw [(hd t).deriv]
  let r := L * ∫ x in -L/2..L/2, ‖mult f x‖^2
  have ha : ∀ t : ℝ, HasSum (fun k : ℤ => D ((k:ℝ)*h+t)) r := by
    rw [he]
    exact discrete hmf hΩ hl hms
  have hdc : Continuous D := by rw [he]; exact (cont hmf (compact hms)).norm.pow 2
  have hdp : ∀ x : ℝ, 0 ≤ D x := fun _ => sq_nonneg _
  obtain ⟨hi,hi'⟩ := period hdc hdp hh r ha
  have sum : HasSum (fun j => h*D (v j)) (∫ t, D t) := by
    rw [hi']
    have hv (j : ℤ) : v j = (j:ℝ)*h+h*c := by unfold v; ring
    simp_rw [hv]
    exact (ha (h*c)).mul_left h
  refine ⟨fun x => (hd x).differentiableAt, hi, sum, ?_⟩
  intro Z _
  rw [Finset.mul_sum,← sum.tsum_eq]
  exact sum.summable.sum_le_tsum Z (fun j _ => mul_nonneg hh.le (hdp _))
