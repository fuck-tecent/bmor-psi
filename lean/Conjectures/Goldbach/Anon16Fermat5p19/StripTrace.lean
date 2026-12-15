import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral

section
/- Strip interpolation by a holomorphic majorant of a boundary logarithm.
The proof needs neither a logarithm of the function in the interior nor a zero sum. -/
namespace Fermat519.Strip
open Complex Set Filter Asymptotics
open scoped Real Topology Filter

def closedStrip (a : ℝ) : Set ℂ := re ⁻¹' Icc (-a) a

structure Barrier (a : ℝ) (f J : ℂ → ℂ) : Prop where
  width : 0 < a
  holo : DifferentiableOn ℂ f (closedStrip a)
  major : DifferentiableOn ℂ J (closedStrip a)
  bounded : ∃ B : ℝ, ∀ z ∈ closedStrip a, ‖f z‖ ≤ B
  growth : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedStrip a, -(J z).re ≤ C * (1+z.im^2)
  wall : ∀ z : ℂ, |z.re| = a → ‖f z‖ ≤ Real.exp (J z).re

variable {a : ℝ} {f J : ℂ → ℂ}

private theorem bound_exp {c : ℝ} (hc : 0 < c) (x : ℝ) :
    1+x^2 ≤ (1+2/c^2)*Real.exp (c*|x|) := by
  have h := Real.sum_le_exp_of_nonneg (mul_nonneg hc.le (abs_nonneg x)) 3
  norm_num [Finset.sum_range_succ, Nat.factorial, mul_pow, sq_abs] at h
  have h0 : 0 ≤ c * |x| := mul_nonneg hc.le (abs_nonneg x)
  have h1 : 1 ≤ Real.exp (c*|x|) := Real.one_le_exp h0
  have h2 : x^2 ≤ 2/c^2 * Real.exp (c*|x|) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    nlinarith
  nlinarith

theorem Barrier.le_exp (h : Barrier a f J) {z : ℂ} (hz : z ∈ closedStrip a) :
    ‖f z‖ ≤ Real.exp (J z).re := by
  let g : ℂ → ℂ := fun w => f w * Complex.exp (-J w)
  have hg (w : ℂ) : ‖g w‖ ≤ 1 ↔ ‖f w‖ ≤ Real.exp (J w).re := by
    simp only [g,norm_mul,Complex.norm_exp,neg_re,Real.exp_neg,←div_eq_mul_inv]
    rw [div_le_iff₀ (Real.exp_pos _),one_mul]
  apply (hg z).mp
  refine PhragmenLindelof.vertical_strip (a := -a) (b := a) ?_ ?_ ?_ ?_ hz.1 hz.2
  · have hcl : closure (re ⁻¹' Ioo (-a) a) ⊆ closedStrip a :=
      closure_minimal (preimage_mono Ioo_subset_Icc_self) (isClosed_Icc.preimage continuous_re)
    exact ((h.holo.mul h.major.neg.cexp).mono hcl).diffContOnCl
  · let c := (π/(a- -a))/2
    have ha := h.width
    have hp : 0 < π/(a- -a) := div_pos Real.pi_pos (by linarith)
    have hc : 0 < c := by unfold c; linarith
    obtain ⟨B,hB⟩ := h.bounded
    obtain ⟨C,hC0,hC⟩ := h.growth
    refine ⟨c,by unfold c; linarith,C*(1+2/c^2),IsBigO.of_bound B ?_⟩
    rw [eventually_inf_principal]
    refine Eventually.of_forall fun w hw => ?_
    have hcl : w ∈ closedStrip a := Ioo_subset_Icc_self hw
    simp only [g,norm_mul,Complex.norm_exp,neg_re,Real.norm_eq_abs,Real.abs_exp]
    exact mul_le_mul (hB w hcl) (Real.exp_le_exp.mpr ((hC w hcl).trans
      (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (bound_exp hc _) hC0)))
      (Real.exp_pos _).le ((norm_nonneg _).trans (hB w hcl))
  · exact fun w hw => (hg w).mpr (h.wall w (by rw [hw,abs_neg,abs_of_pos h.width]))
  · exact fun w hw => (hg w).mpr (h.wall w (by rw [hw,abs_of_pos h.width]))

def atHeight (t x : ℝ) : ℂ := ↑x + ↑t*I
@[simp] theorem atHeight_re (t x : ℝ) : (atHeight t x).re = x := by simp [atHeight]

noncomputable def error (f J : ℂ → ℂ) (t x : ℝ) :=
  Real.log ‖f (atHeight t x)‖ - (J (atHeight t x)).re

theorem Barrier.deriv_nonneg (h : Barrier a f J) {t d : ℝ}
    (he : ‖f (atHeight t a)‖ = Real.exp (J (atHeight t a)).re)
    (hd : HasDerivAt (error f J t) d a) : 0 ≤ d := by
  have ha := h.width
  have ha' : atHeight t a ∈ closedStrip a := by
    simp only [closedStrip,mem_preimage,mem_Icc,atHeight_re];exact ⟨by linarith,le_rfl⟩
  have hh : ∀ᶠ u : ℝ in 𝓝[<] 0, atHeight t (a+u) ∈ closedStrip a := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (show -a < (0:ℝ) by linarith))] with u hu hv
    simp only [closedStrip,mem_preimage,mem_Icc,atHeight_re]
    change u < 0 at hu
    change -a < u at hv
    constructor <;> linarith
  have hu : Tendsto (fun u : ℝ => atHeight t (a+u)) (𝓝[<] 0) (𝓝[closedStrip a] (atHeight t a)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,hh⟩
    have h' : Continuous (fun u : ℝ => atHeight t (a+u)) := by unfold atHeight; fun_prop
    simpa only [add_zero] using (h'.continuousWithinAt (x:=0) (s:=Iio 0)).tendsto
  have ht := (h.holo.continuousOn _ ha').norm.tendsto.comp hu
  have hp := ht.eventually (lt_mem_nhds (show 0 < ‖f (atHeight t a)‖ by rw [he]; positivity))
  have h0 : error f J t a = 0 := by rw [error,he,Real.log_exp,sub_self]
  apply ge_of_tendsto hd.tendsto_slope_zero_left
  filter_upwards [hh,hp,self_mem_nhdsWithin] with u hum hup hul
  rw [h0,sub_zero,smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (le_of_lt hul))
    (sub_nonpos.mpr ((Real.log_le_iff_le_exp hup).mpr (h.le_exp hum)))

end Fermat519.Strip
end

section
namespace Fermat519.Strip
open Complex

noncomputable def atom (a x : ℝ) (z : ℂ) := Complex.cosh (z*x) / ↑(Real.cosh (a*x))

variable {a x : ℝ} {z : ℂ}

theorem atom_re (a x : ℝ) (z : ℂ) :
    (atom a x z).re = Real.cosh (z.re*x) * Real.cos (z.im*x) / Real.cosh (a*x) := by
  rw [atom,div_ofReal_re,Complex.cosh,Real.cosh_eq (z.re*x),←Complex.ofReal_ofNat (n:=2),div_ofReal_re]
  simp only [add_re,exp_re,neg_re,neg_im,mul_re,mul_im,ofReal_re,ofReal_im,mul_zero,
    sub_zero,Real.cos_neg]
  ring

theorem atom_im (a x : ℝ) (z : ℂ) :
    (atom a x z).im = Real.sinh (z.re*x) * Real.sin (z.im*x) / Real.cosh (a*x) := by
  rw [atom,div_ofReal_im,Complex.cosh,Real.sinh_eq,←Complex.ofReal_ofNat (n:=2),div_ofReal_im]
  simp only [add_im,exp_im,neg_re,neg_im,mul_re,mul_im,ofReal_re,ofReal_im,mul_zero,
    sub_zero,Real.sin_neg]
  ring

theorem atom_re_boundary (x : ℝ) (h : |z.re| = a) :
    (atom a x z).re = Real.cos (z.im*x) := by
  have h1 : Real.cosh (z.re*x) = Real.cosh (a*x) := by
    rw [← Real.cosh_abs (z.re*x),abs_mul,h,← Real.cosh_abs (a*x),abs_mul,
      abs_of_nonneg (show 0 ≤ a by rw [←h];exact abs_nonneg _)]
  rw [atom_re,h1,mul_comm,mul_div_cancel_right₀ _ (Real.cosh_pos _).ne']

theorem atom_deriv (a x : ℝ) (z : ℂ) :
    HasDerivAt (atom a x) (Complex.sinh (z*x)*x / ↑(Real.cosh (a*x))) z := by
  have hm := (hasDerivAt_id' z).mul_const (x:ℂ)
  convert ((hm.cexp.add hm.neg.cexp).div_const 2).div_const (Real.cosh (a*x) : ℂ) using 1
  · rfl
  · simp only [Complex.sinh, Pi.neg_apply]; ring

@[simp] theorem atHeight_im (t u : ℝ) : (atHeight t u).im = t := by simp [atHeight]

theorem atom_re_deriv (a x t : ℝ) :
    HasDerivAt (fun u => (atom a x (atHeight t u)).re)
      (x * Real.tanh (a*x) * Real.cos (t*x)) a := by
  simp only [atom_re,atHeight_re,atHeight_im,Real.cosh_eq,Real.tanh_eq_sinh_div_cosh,
    Real.sinh_eq]
  have hm := (hasDerivAt_id' a).mul_const x
  convert ((((hm.exp.add hm.neg.exp).div_const 2).mul_const (Real.cos (t*x))).div_const
    ((Real.exp (a*x) + Real.exp (-(a*x)))/2)) using 1
  simp only [Pi.neg_apply] <;> ring

private theorem cosh_mono {u v : ℝ} (h : |u| ≤ |v|) : Real.cosh u ≤ Real.cosh v := by
  rw [←Real.cosh_abs u,←Real.cosh_abs v,Real.cosh_eq,Real.cosh_eq,Real.exp_neg,Real.exp_neg]
  have hu : 1 ≤ Real.exp |u| := Real.one_le_exp (abs_nonneg _)
  have hv : 1 ≤ Real.exp |v| := Real.one_le_exp (abs_nonneg _)
  have h1 : 0 ≤ (Real.exp |v| - Real.exp |u|)*(Real.exp |u| *Real.exp |v| - 1) :=
    mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)) (sub_nonneg.mpr (one_le_mul_of_one_le_of_one_le hu hv))
  have h2 := Real.exp_pos |u|
  have h3 := Real.exp_pos |v|
  field_simp
  nlinarith

private theorem cosh_one (u : ℝ) : 1 ≤ Real.cosh u := by
  simpa using (cosh_mono (u:=0) (v:=u) (by simp))

private theorem cosh_strip (hz : z ∈ closedStrip a) (x : ℝ) :
    Real.cosh (z.re*x) ≤ Real.cosh (a*x) := by
  apply cosh_mono
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right ((abs_le.mpr hz).trans (le_abs_self _)) (abs_nonneg _)

theorem atom_norm (hz : z ∈ closedStrip a) (x : ℝ) : ‖atom a x z‖ ≤ 1 := by
  rw [atom,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.cosh_pos _),
    div_le_iff₀ (Real.cosh_pos _),one_mul]
  refine le_trans ?_ (cosh_strip hz x)
  rw [Complex.cosh,norm_div,Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  simp only [Complex.norm_exp,neg_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,Real.cosh_eq,le_refl]

private theorem sech_tail (u : ℝ) : 1 - 1/Real.cosh u ≤ u^2 := by
  suffices ∀ y : ℝ, 0 ≤ y → 1 - 1/Real.cosh y ≤ y^2 by
    simpa only [Real.cosh_abs,sq_abs] using this |u| (abs_nonneg u)
  intro y hy
  have hh : 1 - Real.exp (-y) ≤ y := by linarith [Real.add_one_le_exp (-y)]
  have hp : 0 ≤ 1 - Real.exp (-y) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have he : Real.exp y * Real.exp (-y) = 1 := by rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hx : 2*(Real.cosh y-1)=Real.exp y*(1-Real.exp (-y))^2 := by
    rw [Real.cosh_eq]
    linear_combination (2-Real.exp (-y))*he
  have h1 : Real.exp y ≤ 2*Real.cosh y := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-y)]
  have h2 := mul_le_mul h1 (pow_le_pow_left₀ hp hh 2) (sq_nonneg _) (by positivity)
  rw [←hx] at h2
  have h3 := Real.cosh_pos y
  field_simp
  nlinarith

private theorem cos_tail (u : ℝ) : 1-Real.cos u ≤ u^2/2 := by
  rw [←show 2*(u/2)=u by ring,Real.cos_two_mul']
  nlinarith [Real.sin_sq_le_sq (x:=u/2),Real.sin_sq_add_cos_sq (u/2)]

theorem atom_re_lower (hz : z ∈ closedStrip a) (x : ℝ) :
    1-(atom a x z).re ≤ (a^2+z.im^2/2)*x^2 := by
  let r := Real.cosh (z.re*x)/Real.cosh (a*x)
  have h1 : r ≤ 1 := (div_le_one (Real.cosh_pos _)).mpr (cosh_strip hz _)
  have h2 : 1-r ≤ (a*x)^2 := (sub_le_sub_left
    (div_le_div_of_nonneg_right (cosh_one (z.re*x)) (Real.cosh_pos _).le) 1).trans (sech_tail _)
  have h3 : r*(1-Real.cos (z.im*x)) ≤ (z.im*x)^2/2 :=
    (mul_le_of_le_one_left (sub_nonneg.mpr (Real.cos_le_one _)) h1).trans (cos_tail _)
  rw [atom_re,←div_mul_eq_mul_div]
  change 1-r*Real.cos (z.im*x) ≤ _
  nlinarith

end Fermat519.Strip
end

section
namespace Fermat519.Strip
open Complex
variable {a x r : ℝ} {z : ℂ}

theorem strip_convex (a : ℝ) : Convex ℝ (closedStrip a) :=
  (convex_Icc (-a) a).linear_preimage Complex.reLm

theorem atom_norm_wide (hz : z ∈ closedStrip (a+r)) (hx : 0 ≤ x) :
    ‖atom a x z‖ ≤ 2*Real.exp (r*x) := by
  rw [atom,norm_div,Complex.norm_real, Real.norm_eq_abs,abs_of_pos (Real.cosh_pos _),
      div_le_iff₀ (Real.cosh_pos _),Complex.cosh,norm_div,Complex.norm_ofNat]
  have h₁ : z.re*x ≤ (a+r)*x := mul_le_mul_of_nonneg_right hz.2 hx
  have h₂ : -(z.re*x) ≤ (a+r)*x := by
    rw [←neg_mul]
    exact mul_le_mul_of_nonneg_right (neg_le.mp hz.1) hx
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  simp only [Complex.norm_exp,neg_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  have hb := add_le_add (Real.exp_le_exp.mpr h₁) (Real.exp_le_exp.mpr h₂)
  rw [add_mul, Real.exp_add] at hb
  rw [Real.cosh_eq]
  nlinarith [mul_pos (Real.exp_pos (r*x)) (Real.exp_pos (-(a*x)))]

noncomputable def dAtom (a x : ℝ) (z : ℂ) :=
  Complex.sinh (z*x)*x / ↑(Real.cosh (a*x))

theorem dAtom_deriv (a x : ℝ) (z : ℂ) :
    HasDerivAt (dAtom a x) (atom a x z * (x:ℂ)^2) z := by
  have hm := (hasDerivAt_id' z).mul_const (x:ℂ)
  convert (((hm.cexp.sub hm.neg.cexp).div_const 2).mul_const (x:ℂ)).div_const
    (Real.cosh (a*x) : ℂ) using 1
  · rfl
  · simp only [atom,Complex.cosh,Pi.neg_apply];ring

theorem dAtom_norm (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hz : z ∈ closedStrip (a+r)) (hx : 0 ≤ x) :
    ‖dAtom a x z‖ ≤ 2*Real.exp (r*x)*x^2 * ‖z‖ := by
  have h0 : (0:ℂ) ∈ closedStrip (a+r) := by
    simp only [closedStrip,Set.mem_preimage,Set.mem_Icc,zero_re]; constructor <;> linarith
  have hb (w : ℂ) (hw : w ∈ closedStrip (a+r)) :
      ‖atom a x w * (x:ℂ)^2‖ ≤ 2*Real.exp (r*x)*x^2 := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact mul_le_mul_of_nonneg_right (atom_norm_wide hw hx) (sq_nonneg _)
  have h := (strip_convex _).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun w _ => (dAtom_deriv a x w).hasDerivWithinAt) hb h0 hz
  have ht : dAtom a x 0 = 0 := by simp [dAtom]
  rwa [ht,sub_zero,sub_zero] at h

theorem atom_sub_one_norm (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hz : z ∈ closedStrip (a+r)) (hx : 0 ≤ x) :
    ‖atom a x z - 1‖ ≤ 2*Real.exp (r*x)*x^2 * (a+‖z‖)^2 := by
  let S := closedStrip (a+r) ∩ Metric.closedBall (0:ℂ) (a+‖z‖)
  have hs : Convex ℝ S := (strip_convex _).inter (convex_closedBall _ _)
  have h0 : (a:ℂ) ∈ S := by
    simp only [S,Set.mem_inter_iff,closedStrip,Set.mem_preimage,Set.mem_Icc,ofReal_re,
      Metric.mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
    exact ⟨⟨by linarith,by linarith⟩,le_add_of_nonneg_right (norm_nonneg _)⟩
  have hz' : z ∈ S := ⟨hz,by rw [Metric.mem_closedBall,dist_zero_right];exact le_add_of_nonneg_left ha⟩
  let C := 2*Real.exp (r*x)*x^2
  have hC : 0 ≤ C := by unfold C; positivity
  have hb (w : ℂ) (hw : w ∈ S) :
      ‖dAtom a x w‖ ≤ C*(a+‖z‖) := by
    have hh := hw.2
    rw [Metric.mem_closedBall,dist_zero_right] at hh
    exact (dAtom_norm ha hr hw.1 hx).trans (mul_le_mul_of_nonneg_left hh hC)
  have h := hs.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':= dAtom a x) (fun w _ => (atom_deriv a x w).hasDerivWithinAt) hb h0 hz'
  have h1 : atom a x a = 1 := by
    rw [atom,←Complex.ofReal_mul,←Complex.ofReal_cosh,div_self]
    exact_mod_cast (Real.cosh_pos _).ne'
  have h2 : ‖z - ↑a‖ ≤ a+‖z‖ := by
    simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,add_comm] using norm_sub_le z (a:ℂ)
  rw [h1] at h
  rw [sq (a+‖z‖),←mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left h2 (mul_nonneg hC (add_nonneg ha (norm_nonneg z))))

end Fermat519.Strip
end

section
namespace Fermat519.Strip
open Complex MeasureTheory Filter Set Metric
open scoped Topology

/-- Boundary value and right normal derivative of a holomorphic strip majorant. -/
def Trace (a : ℝ) (U V : ℝ → ℝ) : Prop :=
  ∃ J : ℂ → ℂ, DifferentiableOn ℂ J (closedStrip a) ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedStrip a, -(J z).re ≤ C * (1+z.im^2)) ∧
    (∀ z : ℂ, |z.re| = a → (J z).re = U z.im) ∧
    ∀ t : ℝ, HasDerivAt (fun x => (J (atHeight t x)).re) (V t) a

variable {a : ℝ} {U V U' V' : ℝ → ℝ}

theorem trace_const (a c : ℝ) : Trace a (fun _ => c) (fun _ => 0) := by
  refine ⟨fun _ => ↑c,differentiableOn_const _,⟨|c|,abs_nonneg _,?_⟩,fun _ _ => rfl,?_⟩
  · exact fun z _ => (neg_le_abs c).trans (le_mul_of_one_le_right (abs_nonneg _)
      (le_add_of_nonneg_right (sq_nonneg _)))
  · exact fun _ => hasDerivAt_const _ _

theorem Trace.add (h : Trace a U V) (h' : Trace a U' V') :
    Trace a (fun t => U t + U' t) (fun t => V t + V' t) := by
  obtain ⟨J,hJ,⟨C,hC,hc⟩,hw,hd⟩ := h
  obtain ⟨K,hK,⟨D,hD,hd'⟩,hv,he⟩ := h'
  refine ⟨fun z => J z + K z,hJ.add hK,⟨C+D,add_nonneg hC hD,?_⟩,?_,?_⟩
  · intro z hz
    rw [add_re,neg_add,add_mul]
    exact add_le_add (hc z hz) (hd' z hz)
  · intro z hz
    rw [add_re,hw z hz,hv z hz]
  · exact fun t => (hd t).add (he t)

theorem Trace.minorize (h : Trace a U V) (ha : 0 < a)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f (closedStrip a))
    (hb : ∃ B : ℝ, ∀ z ∈ closedStrip a, ‖f z‖ ≤ B)
    (hbdy : ∀ z : ℂ, |z.re| = a → ‖f z‖ = Real.exp (U z.im))
    {d t : ℝ} (hd : HasDerivAt (fun x => Real.log ‖f (atHeight t x)‖) d a) :
    V t ≤ d := by
  obtain ⟨J,hJ,hC,hw,he⟩ := h
  have hwall (z : ℂ) (hz : |z.re| = a) : ‖f z‖ = Real.exp (J z).re :=
    (hbdy z hz).trans (congrArg _ (hw z hz).symm)
  have hl : Barrier a f J := ⟨ha,hf,hJ,hb,hC,fun z hz => (hwall z hz).le⟩
  exact sub_nonneg.mp (hl.deriv_nonneg
    (hwall (atHeight t a) (by rw [atHeight_re,abs_of_pos ha])) (hd.sub (he t)))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X W : Ω → ℝ} {r : ℝ}

structure Moment (μ : Measure Ω) (X W : Ω → ℝ) (r : ℝ) : Prop where
  radius : 0 < r
  freq : Measurable X
  weight : Measurable W
  nonneg : ∀ᵐ i ∂μ, 0 ≤ X i
  integrable : Integrable (fun i => |W i| * (2 * Real.exp (r * X i) * X i^2)) μ

noncomputable def wave (a : ℝ) (X W : Ω → ℝ) (z : ℂ) (i : Ω) :=
  (W i : ℂ) * (atom a (X i) z - 1)

noncomputable def slopeWave (a : ℝ) (X W : Ω → ℝ) (z : ℂ) (i : Ω) :=
  (W i : ℂ) * dAtom a (X i) z

noncomputable def interp (μ : Measure Ω) (a : ℝ) (X W : Ω → ℝ) (z : ℂ) :=
  ∫ i, wave a X W z i ∂μ

theorem Moment.wave_meas (h : Moment μ X W r) (a : ℝ) (z : ℂ) :
    AEStronglyMeasurable (wave a X W z) μ := by
  have hc : Measurable (fun x => atom a x z) := by
    have hn : Continuous (fun x : ℝ => Complex.cosh (z*x)) :=
      Complex.continuous_cosh.comp (continuous_const.mul Complex.continuous_ofReal)
    have hd : Continuous (fun x : ℝ => (Real.cosh (a*x) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_cosh.comp (continuous_const.mul continuous_id'))
    exact hn.measurable.div hd.measurable
  exact (((Complex.continuous_ofReal.measurable.comp h.weight).mul
    ((hc.comp h.freq).sub measurable_const))).aestronglyMeasurable

theorem Moment.slope_meas (h : Moment μ X W r) (a : ℝ) (z : ℂ) :
    AEStronglyMeasurable (slopeWave a X W z) μ := by
  have hc : Measurable (fun x => dAtom a x z) := by
    have hn : Continuous (fun x : ℝ => Complex.sinh (z*x)*x) :=
      (Complex.continuous_sinh.comp (continuous_const.mul Complex.continuous_ofReal)).mul Complex.continuous_ofReal
    have hd : Continuous (fun x : ℝ => (Real.cosh (a*x) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_cosh.comp (continuous_const.mul continuous_id'))
    exact hn.measurable.div hd.measurable
  exact ((Complex.continuous_ofReal.measurable.comp h.weight).mul
    (hc.comp h.freq)).aestronglyMeasurable

theorem Moment.wave_bound (h : Moment μ X W r) (ha : 0 ≤ a) {z : ℂ}
    (hz : z ∈ closedStrip a) :
    ∀ᵐ i ∂μ, ‖wave a X W z i‖ ≤ |W i| * (2 * Real.exp (r * X i) * X i^2) * (a+‖z‖)^2 := by
  filter_upwards [h.nonneg] with i hi
  have hr := h.radius
  have ht : z ∈ closedStrip (a+r) :=
    ⟨le_trans (by linarith) hz.1,le_trans hz.2 (by linarith)⟩
  rw [wave,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
  exact mul_le_mul_of_nonneg_left (atom_sub_one_norm ha hr.le ht hi) (abs_nonneg _)

theorem Moment.wave_int (h : Moment μ X W r) (ha : 0 ≤ a) {z : ℂ}
    (hz : z ∈ closedStrip a) : Integrable (wave a X W z) μ :=
  (h.integrable.mul_const _).mono' (h.wave_meas a z) (h.wave_bound ha hz)

theorem Moment.deriv (h : Moment μ X W r) (ha : 0 ≤ a) {z : ℂ}
    (hz : z ∈ closedStrip a) :
    Integrable (slopeWave a X W z) μ ∧
    HasDerivAt (interp μ a X W) (∫ i, slopeWave a X W z i ∂μ) z := by
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:= wave a X W) (F':= slopeWave a X W) (ball_mem_nhds z h.radius)
    (.of_forall fun y => h.wave_meas a y) (h.wave_int ha hz) (h.slope_meas a z)
    ?_ (h.integrable.mul_const (‖z‖+r)) ?_
  · filter_upwards [h.nonneg] with i hi
    intro y hy
    have hy' : ‖y-z‖ < r := by rwa [←dist_eq_norm]
    have ht : y ∈ closedStrip (a+r) := by
      have h1 := (abs_re_le_norm (y-z)).trans hy'.le
      rw [sub_re,abs_le] at h1
      obtain ⟨h2,h3⟩ := hz
      constructor <;> linarith
    have hny : ‖y‖ ≤ ‖z‖+r := by linarith [norm_sub_norm_le y z]
    rw [slopeWave,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((dAtom_norm ha h.radius.le ht hi).trans
      (mul_le_mul_of_nonneg_left hny (by positivity))) (abs_nonneg _)
  · exact .of_forall fun i y _ => ((atom_deriv a (X i) y).sub_const 1).const_mul _

end Fermat519.Strip
end

section
namespace Fermat519.Strip
open Complex MeasureTheory Filter Set Metric
open scoped Topology
variable {a : ℝ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X W : Ω → ℝ} {r : ℝ}

theorem Moment.growth (h : Moment μ X W r) (ha : 0 ≤ a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ closedStrip a, -(interp μ a X W z).re ≤ C * (1+z.im^2) := by
  let M := ∫ i, |W i| * (2 * Real.exp (r * X i) * X i^2) ∂μ
  have h0 : 0 ≤ M := integral_nonneg fun _ => by positivity
  refine ⟨M*(4*a^2+2), by positivity,?_⟩
  intro z hz
  have hn : ‖interp μ a X W z‖ ≤ M * (a+‖z‖)^2 := by
    have hn := norm_integral_le_of_norm_le
      (h.integrable.mul_const _) (h.wave_bound ha hz)
    rwa [integral_mul_const] at hn
  refine ((neg_le_abs _).trans (abs_re_le_norm _)).trans (hn.trans ?_)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ h0
  have hc := Complex.sq_norm z
  rw [Complex.normSq_apply] at hc
  have h1 : z.re^2 ≤ a^2 := sq_le_sq.mpr ((abs_le.mpr hz).trans (le_abs_self a))
  nlinarith [sq_nonneg (a-‖z‖),sq_nonneg (a*z.im)]

theorem re_height {F : ℂ → ℂ} {d : ℂ} {a t : ℝ}
    (h : HasDerivAt F d (atHeight t a)) :
    HasDerivAt (fun u => (F (atHeight t u)).re) d.re a := by
  have h' := (hasDerivAt_id' (a:ℂ)).add_const ((t:ℂ)*I)
  have hh := (h.comp (a:ℂ) h').real_of_complex
  simpa only [Function.comp_def,atHeight,mul_one] using hh

theorem dAtom_re (a x t : ℝ) :
    (dAtom a x (atHeight t a)).re = x * Real.tanh (a*x) * Real.cos (t*x) :=
  (re_height (atom_deriv a x (atHeight t a))).unique (atom_re_deriv a x t)

theorem Moment.trace (h : Moment μ X W r) (ha : 0 ≤ a) :
    Trace a (fun t => ∫ i, W i * (Real.cos (t * X i) - 1) ∂μ)
      (fun t => ∫ i, W i * (X i * Real.tanh (a*X i) * Real.cos (t * X i)) ∂μ) := by
  refine ⟨interp μ a X W,fun z hz => (h.deriv ha hz).2.differentiableAt.differentiableWithinAt,
    h.growth ha,?_,?_⟩
  · intro z hz
    have hm : z ∈ closedStrip a := abs_le.mp hz.le
    change RCLike.re (∫ i, wave a X W z i ∂μ) = _
    rw [←integral_re (h.wave_int ha hm)]
    apply integral_congr_ae
    exact .of_forall fun i => by
      change (wave a X W z i).re = _
      rw [wave,re_ofReal_mul,sub_re,atom_re_boundary _ hz,one_re]
  · intro t
    have hm : atHeight t a ∈ closedStrip a := by
      simp only [closedStrip,mem_preimage,mem_Icc,atHeight_re]
      exact ⟨by linarith, le_rfl⟩
    obtain ⟨hi,hd⟩ := h.deriv ha hm
    have he : (∫ i, slopeWave a X W (atHeight t a) i ∂μ).re =
        ∫ i, W i * (X i * Real.tanh (a*X i) * Real.cos (t * X i)) ∂μ := by
      change RCLike.re (∫ i, slopeWave a X W (atHeight t a) i ∂μ) = _
      rw [←integral_re hi]
      apply integral_congr_ae
      exact .of_forall fun i => by
        change (slopeWave a X W (atHeight t a) i).re = _
        rw [slopeWave,re_ofReal_mul,dAtom_re]
    have hd' := re_height hd
    rw [he] at hd'
    exact hd'

theorem Moment.trace_cos (h : Moment μ X W r) (ha : 0 ≤ a) (hw : Integrable W μ) :
    Trace a (fun t => ∫ i, W i * Real.cos (t * X i) ∂μ)
      (fun t => ∫ i, W i * (X i * Real.tanh (a*X i) * Real.cos (t * X i)) ∂μ) := by
  have ht := (h.trace ha).add (trace_const a (∫ i, W i ∂μ))
  have he (t : ℝ) : ∫ i, W i * (Real.cos (t * X i) - 1) ∂μ =
      (∫ i, W i * Real.cos (t * X i) ∂μ) - ∫ i, W i ∂μ := by
    have hint : Integrable (fun i => W i * Real.cos (t * X i)) μ := by
      apply hw.norm.mono'
      · exact (h.weight.mul ((Real.continuous_cos.measurable.comp
          (measurable_const.mul h.freq)))).aestronglyMeasurable
      · exact .of_forall fun i => by
          rw [norm_mul,Real.norm_eq_abs (Real.cos _)]
          exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
    simp only [mul_sub,mul_one]
    exact integral_sub hint hw
  simpa only [he,sub_add_cancel,add_zero] using ht

end Fermat519.Strip
end
