import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-
Rotate the variable by z ↦ t + i z. The two extreme terms bound the logarithm
of the norm outside a fixed vertical strip by log K times the positive part of
the real component, up to bounded error. Jensen controls the mean deficiency
inside the strip, where the weight in the first harmonic moment is small.

To compute that moment on a circle, factor out the finitely many zeros in the
closed disk. Differentiate the harmonic Poisson formula at the center for
the nonvanishing factor. Each removed linear factor contributes an explicit
moment, obtained by reflecting its zero in the circle; boundary zeros are
treated using the boundary logarithm formula. This yields an exact relation
between the circle moment and the finite multiplicity-weighted sum.

Jensen's linear counting bound and the fixed strip width give a uniform
dyadic estimate for arbitrary finite subsets of the tail. Consequently the
result is an unordered sum, not a symmetric truncation or a principal value.
-/

noncomputable section
namespace StripZeros
open MeasureTheory Filter Real Metric InnerProductSpace
open scoped Topology Classical ComplexConjugate

def moment (R : ℝ) (u : ℂ → ℝ) : ℝ :=
  circleAverage (fun z => (2*z.re/R^2)*u z) 0 R

def Hext (R : ℝ) (u : ℂ → ℝ) (w : ℂ) :=
  circleAverage (fun z => herglotzRieszKernel 0 w z • (u z:ℂ)) 0 R

variable {R : ℝ} {f g : ℂ → ℂ} {u v : ℂ → ℝ} {a : ℂ}

lemma not_on (hR : 0 < R) {z : ℂ} (hz : z ∈ ball (0:ℂ) R) :
    z ∉ sphere 0 |R| := by
  rw [abs_of_pos hR]
  exact fun h => (mem_ball.mp hz).ne (mem_sphere.mp h)

lemma moment_deriv (hR : 0 < R) (hu : CircleIntegrable u 0 R) :
    HasDerivAt (fun x : ℝ => (Hext R u x).re) (moment R u) 0 := by
  have hc : CircleIntegrable (fun z => (u z:ℂ)) 0 R := by
    simp only [CircleIntegrable, intervalIntegrable_iff] at hu ⊢
    exact Complex.ofRealCLM.integrable_comp hu
  have hn : (0:ℂ) ∉ sphere 0 |R| := not_on hR (mem_ball_self hR)
  have hd := hasDerivAt_circleAverage_herglotzRieszKernel_smul hc hn
  have hdc : HasDerivAt (Hext R u)
      (circleAverage (fun z => (2*z/(z-0)^2) • (u z:ℂ)) 0 R) (↑(0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]
    exact hd
  have hi : CircleIntegrable (fun z : ℂ => (2*z/(z-0)^2) • (u z:ℂ)) 0 R := by
    have hnz : ∀ z ∈ sphere (0:ℂ) |R|, z-0 ≠ 0 := by
      intro z hz
      exact sub_ne_zero.mpr (fun he => hn (he ▸ hz))
    have hc' : ContinuousOn (fun z : ℂ => 2*z/(z-0)^2) (sphere 0 |R|) := by
      fun_prop (disch := simp_all)
    simpa only [smul_eq_mul, Pi.mul_def] using hc.continuousOn_mul hc'
  have hm : (circleAverage (fun z => (2*z/(z-0)^2) • (u z:ℂ)) 0 R).re = moment R u := by
    change Complex.reCLM (circleAverage (fun z => (2*z/(z-0)^2) • (u z:ℂ)) 0 R) = _
    rw [← Complex.reCLM.circleAverage_comp_comm hi]
    apply circleAverage_congr_sphere
    intro z hz
    have hnz : z ≠ 0 := fun he => hn (he ▸ hz)
    have hs : Complex.normSq z = R^2 := by
      rw [Complex.normSq_eq_norm_sq,mem_sphere_zero_iff_norm.mp hz,sq_abs]
    simp only [Function.comp_apply,Complex.reCLM_apply,smul_eq_mul,sub_zero,
      show 2*z/z^2 = 2*z⁻¹ by field_simp,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.inv_re,show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num,hs]
    ring
  rw [← hm]
  exact hdc.real_of_complex

lemma moment_of_poisson (hR : 0 < R) (hu : CircleIntegrable u 0 R)
    (hp : ∀ w ∈ ball (0:ℂ) R,
      circleAverage ((Complex.re ∘ herglotzRieszKernel 0 w) • u) 0 R = v w) :
    HasDerivAt (fun x : ℝ => v x) (moment R u) 0 := by
  apply (moment_deriv hR hu).congr_of_eventuallyEq
  have hh : ∀ᶠ x : ℝ in 𝓝 0, (x:ℂ) ∈ ball (0:ℂ) R :=
    (Complex.continuous_ofReal.continuousAt).eventually
      (by rw [Complex.ofReal_zero]; exact ball_mem_nhds _ hR)
  filter_upwards [hh] with x hx
  exact ((re_circleAverage_herglotzRieszKernel_smul hu (not_on hR hx)).trans (hp _ hx)).symm

lemma deriv_log_norm (hf : DifferentiableAt ℂ f 0) (h0 : f 0 ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.log ‖f x‖) (deriv f 0 / f 0).re 0 := by
  let g := fun z => f z / f 0
  have hg : HasDerivAt g (deriv f 0 / f 0) 0 := hf.hasDerivAt.div_const _
  have hs : g 0 ∈ Complex.slitPlane := by simp [g,h0]
  have hd : HasDerivAt (fun z => Complex.log (g z)) (deriv f 0 / f 0) (↑(0:ℝ):ℂ) := by
    rw [Complex.ofReal_zero]
    simpa [show g 0 = 1 by simp [g,h0],Function.comp_def] using
      (Complex.hasDerivAt_log hs).comp 0 hg
  apply (hd.real_of_complex.add_const (Real.log ‖f 0‖)).congr_of_eventuallyEq
  have hn : ∀ᶠ x : ℝ in 𝓝 0, f (x:ℂ) ≠ 0 :=
    (hf.continuousAt.comp_of_eq Complex.continuous_ofReal.continuousAt
      Complex.ofReal_zero).eventually_ne (by simpa)
  filter_upwards [hn] with x hx
  simp only [g,Complex.log_re,norm_div,Real.log_div (norm_ne_zero_iff.mpr hx)
    (norm_ne_zero_iff.mpr h0),sub_add_cancel]

end StripZeros
end

noncomputable section
namespace StripZeros
open MeasureTheory Filter Real Metric InnerProductSpace
open scoped Topology Classical ComplexConjugate

def lg (f : ℂ → ℂ) (z : ℂ) := Real.log ‖f z‖
def pole (a z : ℂ) := Real.log ‖z-a‖
def line (R : ℝ) (a z : ℂ) := ((R:ℂ)^2-conj a*z)/R

variable {R : ℝ} {f g : ℂ → ℂ} {u v : ℂ → ℝ} {a : ℂ}

lemma int_lg (hf : AnalyticOnNhd ℂ f (closedBall (0:ℂ) R)) (hR : 0 < R) :
    CircleIntegrable (lg f) 0 R := by
  have hc : AnalyticOnNhd ℂ f (sphere (0:ℂ) |R|) := by
    rw [abs_of_pos hR]
    exact hf.mono sphere_subset_closedBall
  exact hc.meromorphicOn.circleIntegrable_log_norm

lemma int_pole (a : ℂ) : CircleIntegrable (pole a) 0 R :=
  MeromorphicOn.circleIntegrable_log_norm (f := fun z => z-a) (fun _ _ => by fun_prop)

lemma moment_lg (hR : 0 < R) (hf : AnalyticOnNhd ℂ f (closedBall 0 R))
    (hne : ∀ z ∈ closedBall (0:ℂ) R, f z ≠ 0) :
    moment R (lg f) = (deriv f 0 / f 0).re := by
  have h : HarmonicOnNhd (lg f) (closedBall (0:ℂ) R) :=
    fun x hx => (hf x hx).harmonicAt_log_norm (hne x hx)
  have hd := moment_of_poisson (v := lg f) hR (int_lg hf hR)
    (fun _ hw => h.circleAverage_re_herglotzRieszKernel_smul hw)
  have hm := mem_closedBall_self (x := (0:ℂ)) hR.le
  exact hd.unique (deriv_log_norm (hf 0 hm).differentiableAt (hne 0 hm))

lemma pole_deriv (ha : a ≠ 0) :
    HasDerivAt (fun x : ℝ => pole a x) (-a.re/‖a‖^2) 0 := by
  have hd := (hasDerivAt_id' (0:ℂ)).sub_const a
  have hh := deriv_log_norm hd.differentiableAt (by simp [ha])
  rw [hd.deriv,zero_sub,one_div,inv_neg,Complex.neg_re,Complex.inv_re,
    Complex.normSq_eq_norm_sq,← neg_div] at hh
  exact hh

lemma line_ne (hR : 0 < R) (ha : ‖a‖ < R) (z : ℂ) (hz : z ∈ closedBall (0:ℂ) R) :
    line R a z ≠ 0 := by
  unfold line
  refine div_ne_zero (sub_ne_zero.mpr ?_) (by exact_mod_cast hR.ne')
  have ht : ‖conj a*z‖ < ‖(R:ℂ)^2‖ := by
    rw [norm_mul,Complex.norm_conj,norm_pow,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos hR,sq]
    exact (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hz) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right ha hR)
  exact fun he => ht.ne (congrArg norm he.symm)

lemma line_pole (hR : 0 < R) (a z : ℂ) (hz : z ∈ sphere (0:ℂ) |R|) :
    lg (line R a) z = pole a z := by
  have hs : ‖z‖ = R := (mem_sphere_zero_iff_norm.mp hz).trans (abs_of_pos hR)
  have he : (R:ℂ)^2-conj a*z = z*conj (z-a) := by
    rw [map_sub,mul_sub,Complex.mul_conj,Complex.normSq_eq_norm_sq,hs]
    push_cast
    ring
  unfold lg line pole
  rw [he,norm_div,norm_mul,Complex.norm_conj,hs,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hR,mul_div_cancel_left₀ _ hR.ne']

lemma moment_pole (hR : 0 < R) (ha : ‖a‖ ≤ R) :
    moment R (pole a) = -a.re/R^2 := by
  rcases ha.eq_or_lt with h | h
  · have hd := moment_of_poisson (v := pole a) hR (int_pole a)
      (fun _ hw => circleAverage_re_herglotzRieszKernel_mul_log
        (mem_sphere_zero_iff_norm.mpr h) hw)
    nth_rw 2 [← h]
    exact hd.unique (pole_deriv (norm_pos_iff.mp (h ▸ hR)))
  · have hh : moment R (pole a) = moment R (lg (line R a)) :=
      circleAverage_congr_sphere (fun z hz => by rw [line_pole hR a z hz])
    have hd : HasDerivAt (line R a) (-conj a/R) 0 := by
      have hu := ((((hasDerivAt_id' (0:ℂ)).const_mul (conj a)).const_sub ((R:ℂ)^2)).div_const (R:ℂ))
      rw [mul_one] at hu
      exact hu
    have hz : line R a 0 = R := by
      unfold line
      have hR' : (R:ℂ) ≠ 0 := by exact_mod_cast hR.ne'
      field_simp
      ring
    rw [hh,moment_lg hR (by unfold line; fun_prop) (line_ne hR h),hd.deriv,hz]
    rw [Complex.div_ofReal_re,Complex.div_ofReal_re,Complex.neg_re,Complex.conj_re,div_div,sq]

end StripZeros
end

noncomputable section
namespace StripZeros
open Filter Real Metric MeromorphicOn
open scoped Topology Classical

structure Regular (f : ℂ → ℂ) : Prop where
  an : ∀ z, AnalyticAt ℂ f z
  nz : f 0 ≠ 0

def zs (f : ℂ → ℂ) (R : ℝ) :=
  ((divisor f (closedBall (0:ℂ) R)).finiteSupport (isCompact_closedBall ..)).toFinset

def mult (f : ℂ → ℂ) (a : ℂ) : ℝ := analyticOrderNatAt f a

variable {f g : ℂ → ℂ} {R : ℝ} {a : ℂ}

lemma mult_nn (f : ℂ → ℂ) (a : ℂ) : 0 ≤ mult f a := by unfold mult; positivity

lemma Regular.anOn (h : Regular f) (s : Set ℂ) : AnalyticOnNhd ℂ f s := fun z _ => h.an z

lemma Regular.ord_finite (h : Regular f) (a : ℂ) : analyticOrderAt f a ≠ ⊤ := by
  apply (h.anOn Set.univ).analyticOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ a)
  rw [(h.an 0).analyticOrderAt_eq_zero.mpr h.nz]
  simp

lemma Regular.mero_finite (h : Regular f) (a : ℂ) : meromorphicOrderAt f a ≠ ⊤ := by
  rw [(h.an a).meromorphicOrderAt_eq]
  lift analyticOrderAt f a to ℕ using h.ord_finite a with n hn
  simp

lemma Regular.ord_eq (h : Regular f) (ha : a ∈ closedBall (0:ℂ) R) :
    divisor f (closedBall 0 R) a = (analyticOrderNatAt f a:ℤ) := by
  rw [(h.anOn _).divisor_apply ha,analyticOrderNatAt]
  lift analyticOrderAt f a to ℕ using h.ord_finite a with n hn
  simp

lemma Regular.mult_iff (h : Regular f) (a : ℂ) : mult f a ≠ 0 ↔ f a = 0 := by
  unfold mult analyticOrderNatAt
  rw [Nat.cast_ne_zero, ← not_iff_not,not_ne_iff]
  change _ ↔ f a ≠ 0
  rw [← (h.an a).analyticOrderAt_eq_zero]
  lift analyticOrderAt f a to ℕ using h.ord_finite a with n hn
  simp

lemma mem_zs (f : ℂ → ℂ) (R : ℝ) (a : ℂ) :
    a ∈ zs f R ↔ divisor f (closedBall 0 R) a ≠ 0 := by
  simp [zs, Function.mem_support]

lemma Regular.mem_zs_iff (h : Regular f) :
    a ∈ zs f R ↔ ‖a‖ ≤ R ∧ f a = 0 := by
  rw [mem_zs]
  by_cases ha : a ∈ closedBall (0:ℂ) R
  · rw [h.ord_eq ha,Nat.cast_ne_zero,← h.mult_iff]
    simp [mult,mem_closedBall_zero_iff.mp ha]
  · simp [ha,← mem_closedBall_zero_iff]

lemma Regular.not_zero (h : Regular f) (ha : a ∈ zs f R) : a ≠ 0 :=
  fun e => h.nz (e ▸ (h.mem_zs_iff.mp ha).2)

lemma Regular.cast_zs (h : Regular f) (ha : a ∈ zs f R) :
    (divisor f (closedBall 0 R) a:ℝ) = mult f a := by
  rw [h.ord_eq (mem_closedBall_zero_iff.mpr (h.mem_zs_iff.mp ha).1)]
  simp [mult]

lemma Regular.cast_sum (h : Regular f) (R : ℝ) :
    ((∑ᶠ a, divisor f (closedBall 0 R) a : ℤ):ℝ) = ∑ a ∈ zs f R, mult f a := by
  rw [finsum_eq_sum_of_support_subset (s := zs f R) _
    (fun a ha => (mem_zs f R a).mpr ha),Int.cast_sum]
  exact Finset.sum_congr rfl (fun _ ha => h.cast_zs ha)

end StripZeros
end

noncomputable section
namespace StripZeros
open MeasureTheory Filter Real Metric MeromorphicOn
open scoped Topology Classical

def poles (f : ℂ → ℂ) (R : ℝ) := ∑ a ∈ zs f R, mult f a • pole a

def ker (f : ℂ → ℂ) (z : ℂ) := mult f z*z.re/‖z‖^2

variable {R : ℝ} {f g : ℂ → ℂ} {u v : ℂ → ℝ} {a : ℂ}

lemma int_weight (hu : CircleIntegrable u 0 R) :
    CircleIntegrable ((fun z : ℂ => 2*z.re/R^2)*u) 0 R :=
  hu.continuousOn_mul (by fun_prop)

lemma moment_pi (u : ℂ → ℝ) (R : ℝ) :
    moment R u = circleAverage ((fun z : ℂ => 2*z.re/R^2)*u) 0 R := by
  rw [Pi.mul_def]
  rfl

lemma moment_add (hu : CircleIntegrable u 0 R) (hv : CircleIntegrable v 0 R) :
    moment R (u+v) = moment R u + moment R v := by
  rw [moment_pi,moment_pi,moment_pi,mul_add,
    circleAverage_add (int_weight hu) (int_weight hv)]

lemma moment_sum {ι : Type*} (s : Finset ι) (G : ι → ℂ → ℝ)
    (hi : ∀ i ∈ s, CircleIntegrable (G i) 0 R) :
    moment R (∑ i ∈ s, G i) = ∑ i ∈ s, moment R (G i) := by
  simp only [moment_pi,Finset.mul_sum]
  exact circleAverage_sum (f := fun i => (fun z : ℂ => 2*z.re/R^2) * G i)
    (fun i h => int_weight (hi i h))

lemma moment_smul (c : ℝ) (u : ℂ → ℝ) : moment R (c • u) = c * moment R u := by
  rw [moment_pi,moment_pi,mul_smul_comm,circleAverage_smul,smul_eq_mul]

lemma int_poles (f : ℂ → ℂ) (R : ℝ) : CircleIntegrable (poles f R) 0 R :=
  CircleIntegrable.sum _ (fun a _ => (int_pole a).const_smul)

lemma Regular.moment_poles (h : Regular f) (hR : 0 < R) :
    moment R (poles f R) = -(∑ a ∈ zs f R, mult f a*a.re)/R^2 := by
  rw [poles,moment_sum _ _ (fun a _ => (int_pole a).const_smul),← Finset.sum_neg_distrib,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun a ha => by
    rw [moment_smul,moment_pole hR (h.mem_zs_iff.mp ha).1]
    ring

lemma Regular.poles_deriv (h : Regular f) (R : ℝ) :
    HasDerivAt (fun x : ℝ => poles f R x) (-(∑ a ∈ zs f R, ker f a)) 0 := by
  simp only [poles,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum ?_
  intro a ha
  rw [ker,show -(mult f a*a.re/‖a‖^2) = mult f a*(-a.re/‖a‖^2) by ring]
  exact (pole_deriv (h.not_zero ha)).const_mul _

lemma Regular.extract (h : Regular f) (R : ℝ) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall (0:ℂ) R) ∧
      (∀ z ∈ closedBall (0:ℂ) R, g z ≠ 0) ∧
      lg f =ᶠ[codiscreteWithin (closedBall 0 R)] poles f R + lg g := by
  let d := divisor f (closedBall (0:ℂ) R)
  obtain ⟨g,hg,h0,hfg⟩ := (h.anOn (closedBall (0:ℂ) R)).meromorphicOn.extract_zeros_poles
    (fun z => h.mero_finite z) (d.finiteSupport (isCompact_closedBall ..))
  refine ⟨g,hg,fun z hz => h0 ⟨z,hz⟩,?_⟩
  have he := MeromorphicOn.extract_zeros_poles_log h0 hfg
  have hu : ∑ᶠ a, (fun z : ℂ => (d a:ℝ) * Real.log ‖z-a‖) = poles f R := by
    rw [finsum_eq_sum_of_support_subset (s := zs f R)]
    · unfold poles
      refine Finset.sum_congr rfl (fun a ha => ?_)
      rw [show (d a:ℝ) = mult f a from h.cast_zs ha]
      rfl
    · intro a ha
      apply (mem_zs f R a).mpr
      change d a ≠ 0
      intro hd
      apply ha
      ext z
      simp [hd]
  rw [hu] at he
  exact he

lemma eq_near (hR : 0 < R)
    (he : u =ᶠ[codiscreteWithin (closedBall (0:ℂ) R)] v)
    (hu : ContinuousAt (fun x : ℝ => u x) 0) (hv : ContinuousAt (fun x : ℝ => v x) 0) :
    (fun x : ℝ => u x) =ᶠ[𝓝 0] (fun x : ℝ => v x) := by
  have h := eventuallyEq_codiscreteWithin_iff_forall_eventually_nhdsNE.mp he 0
    (mem_closedBall_self hR.le)
  rw [eventually_nhdsWithin_iff] at h
  have h1 : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto
  have h2 : ∀ᶠ x : ℝ in 𝓝 0, x ≠ 0 → u x = v x := by
    filter_upwards [h1.eventually h,h1.eventually (closedBall_mem_nhds _ hR)] with x hx hm
    exact fun hn => hx (by simpa) hm
  have hne : (fun x : ℝ => u x) =ᶠ[𝓝[≠] 0] (fun x : ℝ => v x) :=
    eventually_nhdsWithin_iff.mpr h2
  have h0 := tendsto_nhds_unique_of_eventuallyEq
    (hu.tendsto.mono_left nhdsWithin_le_nhds) (hv.tendsto.mono_left nhdsWithin_le_nhds) hne
  filter_upwards [h2] with x hx
  exact (eq_or_ne x 0).elim (by rintro rfl; exact h0) hx

lemma Regular.formula (h : Regular f) (hR : 0 < R) :
    ∑ a ∈ zs f R, ker f a =
      moment R (lg f) - (deriv f 0 / f 0).re + (∑ a ∈ zs f R, mult f a*a.re)/R^2 := by
  obtain ⟨g,hg,h0,he⟩ := h.extract R
  have hm := mem_closedBall_self (x := (0:ℂ)) hR.le
  have hd := deriv_log_norm (h.an 0).differentiableAt h.nz
  have hp := (h.poles_deriv R).add (deriv_log_norm (hg 0 hm).differentiableAt (h0 0 hm))
  have heq := eq_near hR he hd.continuousAt hp.continuousAt
  have hder := hd.unique (hp.congr_of_eventuallyEq heq)
  have hw : moment R (lg f) = moment R (poles f R + lg g) := by
    apply circleAverage_congr_codiscreteWithin _ hR.ne'
    have hs : sphere (0:ℂ) |R| ⊆ closedBall 0 R := by
      rw [abs_of_pos hR]
      exact sphere_subset_closedBall
    filter_upwards [he.filter_mono (codiscreteWithin_mono hs)] with z hz
    exact congrArg (fun t => 2*z.re/R^2*t) hz
  rw [moment_add (int_poles _ _) (int_lg hg hR),h.moment_poles hR,moment_lg hR hg h0] at hw
  rw [hw,hder]
  ring

end StripZeros
end

noncomputable section
namespace StripZeros
open Filter Real Metric MeromorphicOn
open scoped Topology Classical

def profile (S : ℝ) (z : ℂ) := S*max z.re 0

structure Bounds (f : ℂ → ℂ) (S A : ℝ) : Prop extends Regular f where
  hs : 0 ≤ S
  ha : 1 ≤ A
  upper : ∀ z, ‖f z‖ ≤ Real.exp (A+profile S z)
  lower : ∀ z : ℂ, A < |z.re| → Real.exp (-A+profile S z) ≤ ‖f z‖

variable {S A R : ℝ} {f : ℂ → ℂ} {a : ℂ}

lemma Bounds.ap (h : Bounds f S A) : 0 < A := lt_of_lt_of_le one_pos h.ha

lemma Bounds.strip (h : Bounds f S A) (ha : f a = 0) : |a.re| ≤ A := by
  by_contra! hh
  have hn := h.lower a hh
  rw [ha,norm_zero] at hn
  exact (Real.exp_pos _).not_ge hn

lemma Bounds.prof (h : Bounds f S A) (z : ℂ) : profile S z ≤ S*‖z‖ :=
  mul_le_mul_of_nonneg_left (max_le (Complex.re_le_norm z) (norm_nonneg z)) h.hs

def cost (f : ℂ → ℂ) (S A : ℝ) :=
  (A+2*S+|Real.log ‖f 0‖|) / Real.log 2

lemma Bounds.cost_pos (h : Bounds f S A) : 0 < cost f S A := by
  have hs := h.hs
  have ha := h.ap
  unfold cost
  exact div_pos (by positivity) (Real.log_pos (by norm_num))

lemma Bounds.count (h : Bounds f S A) (hR : 1 ≤ R) :
    ∑ a ∈ zs f R, mult f a ≤ cost f S A * R := by
  have hp := lt_of_lt_of_le one_pos hR
  have hs := h.hs
  have ha := h.ap
  have hb : ∀ z ∈ sphere (0:ℂ) |2*R|, ‖f z‖ ≤ Real.exp (A+S*(2*R)) := by
    intro z hz
    apply (h.upper z).trans
    apply Real.exp_le_exp.mpr
    apply add_le_add_right
    have he : ‖z‖ = 2*R := (mem_sphere_zero_iff_norm.mp hz).trans (abs_of_pos (by positivity))
    simpa only [he] using h.prof z
  have hc := (h.toRegular.anOn _).sum_divisor_le
    (r := R) (R := 2*R) (c := 0) (abs_pos.mpr hp.ne')
    (by rw [abs_of_pos hp,abs_of_pos (by positivity)]; linarith)
    (Real.one_le_exp_iff.mpr (by positivity)) h.nz hb
  rw [abs_of_pos hp,h.toRegular.cast_sum,Real.log_div (Real.exp_pos _).ne'
    (norm_ne_zero_iff.mpr h.nz),Real.log_exp,mul_div_cancel_right₀ _ hp.ne'] at hc
  apply hc.trans
  rw [cost,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Real.log_pos (show (1:ℝ) < 2 by norm_num)).le
  nlinarith only [mul_le_mul_of_nonneg_left hR ha.le,
    mul_le_mul_of_nonneg_left hR (abs_nonneg (Real.log ‖f 0‖)),neg_le_abs (Real.log ‖f 0‖)]

lemma Bounds.bias (h : Bounds f S A) (hR : 1 ≤ R) :
    |(∑ a ∈ zs f R, mult f a*a.re)/R^2| ≤ (cost f S A*A)/R := by
  have hp := lt_of_lt_of_le one_pos hR
  rw [abs_div,abs_of_pos (sq_pos_of_pos hp)]
  apply le_trans (b := ((∑ a ∈ zs f R, mult f a)*A)/R^2)
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rw [Finset.sum_mul]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun a ha => ?_
    rw [abs_mul,abs_of_nonneg (mult_nn _ _)]
    exact mul_le_mul_of_nonneg_left (h.strip (h.toRegular.mem_zs_iff.mp ha).2) (mult_nn _ _)
  · apply le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h.count hR) h.ap.le) (sq_nonneg R))
    exact le_of_eq (by field_simp)

end StripZeros
end

noncomputable section
namespace StripZeros
open Filter MeasureTheory Real Metric InnerProductSpace MeromorphicOn
open scoped Topology Classical

variable {f : ℂ → ℂ} {u v : ℂ → ℝ} {S A R : ℝ}

lemma profile_int (S R : ℝ) : CircleIntegrable (profile S) 0 R :=
  (show Continuous (profile S) from by unfold profile; fun_prop).continuousOn.circleIntegrable'

lemma moment_re (hR : 0 < R) : moment R Complex.re = 1 := by
  have h : HarmonicOnNhd Complex.re (closedBall (0:ℂ) R) :=
    fun _ _ => (analyticAt_id (𝕜 := ℂ)).harmonicAt_re
  have hi : CircleIntegrable Complex.re 0 R :=
    Complex.continuous_re.continuousOn.circleIntegrable'
  have hd := moment_of_poisson (v := Complex.re) hR hi
    (fun _ hw => h.circleAverage_re_herglotzRieszKernel_smul hw)
  exact hd.unique (by simpa using hasDerivAt_id' (0:ℝ))

lemma flip (u : ℂ → ℝ) (R : ℝ) :
    circleAverage (fun z => u (-z)) 0 R = circleAverage u 0 R := by
  have h : ∀ x, circleMap (0:ℂ) (-R) x = -circleMap (0:ℂ) R x := by
    intro x; simp [circleMap]
  conv => rhs; rw [← circleAverage_neg_radius]
  simp only [circleAverage_def,h]

lemma moment_even (h : ∀ z, u (-z) = u z) (R : ℝ) : moment R u = 0 := by
  let v := fun z : ℂ => (2*z.re/R^2)*u z
  have he : (fun z => v (-z)) = (-1:ℝ) • v := by
    funext z
    simp [v,h]
    ring
  have hg := flip v R
  rw [he,circleAverage_smul,smul_eq_mul] at hg
  change circleAverage v 0 R = 0
  linarith

lemma moment_profile (hR : 0 < R) (S : ℝ) : moment R (profile S) = S/2 := by
  let v := fun z : ℂ => |z.re|
  have hv : CircleIntegrable v 0 R :=
    (show Continuous v by unfold v; fun_prop).continuousOn.circleIntegrable'
  have hu : CircleIntegrable Complex.re 0 R :=
    Complex.continuous_re.continuousOn.circleIntegrable'
  have he : profile S = (S/2) • (Complex.re+v) := by
    funext z
    simp only [profile,v,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    rcases le_total z.re 0 with h|h
    · rw [max_eq_right h,abs_of_nonpos h]; ring
    · rw [max_eq_left h,abs_of_nonneg h]; ring
  rw [he,moment_smul,moment_add hu hv,moment_re hR,moment_even (u := v) (by simp [v])]
  ring

lemma Regular.mean_lb (h : Regular f) (hR : 0 < R) :
    Real.log ‖f 0‖ ≤ circleAverage (lg f) 0 R := by
  have hh := (h.anOn (closedBall (0:ℂ) |R|)).circleAverage_log_norm h.nz
  rw [abs_of_pos hR] at hh
  unfold lg
  rw [hh]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro z
  by_cases hz : z ∈ zs f R
  · have ht := h.mem_zs_iff.mp hz
    have hp := norm_pos_iff.mpr (h.not_zero hz)
    rw [h.cast_zs hz,zero_sub,norm_neg,← div_eq_mul_inv]
    exact mul_nonneg (mult_nn _ _) (Real.log_nonneg ((one_le_div hp).mpr ht.1))
  · rw [not_iff_not.mpr (mem_zs f R z),not_ne_iff] at hz
    simp [hz]

lemma moment_diff_bound {B : ℝ} (hu : CircleIntegrable u 0 R) (hv : CircleIntegrable v 0 R)
    (hd : ∀ z ∈ sphere (0:ℂ) |R|, |(2*z.re/R^2)*(u z-v z)| ≤
      A + S*(B-u z)) :
    |moment R u-moment R v| ≤ A + S*(B-circleAverage u 0 R) := by
  let W := fun z : ℂ => 2*z.re/R^2
  let c := fun _ : ℂ => B
  let d := fun _ : ℂ => A
  have hc : CircleIntegrable c 0 R := circleIntegrable_const .. 
  have hj : CircleIntegrable d 0 R := circleIntegrable_const ..
  have hb := (hc.sub hu).const_smul (a := S)
  have h1 : moment R u-moment R v = circleAverage (W*(u-v)) 0 R := by
    unfold W
    rw [moment_pi,moment_pi,mul_sub,circleAverage_sub (int_weight hu) (int_weight hv)]
  rw [h1]
  apply abs_circleAverage_le_circleAverage_abs.trans
  apply (circleAverage_mono (int_weight (hu.sub hv)).abs (hj.add hb) hd).trans
  rw [circleAverage_add hj hb,circleAverage_smul,circleAverage_sub hc hu,smul_eq_mul]
  unfold d c
  rw [circleAverage_const,circleAverage_const]

end StripZeros
end

noncomputable section
namespace StripZeros
open Filter Real Metric Finset
open scoped Topology Classical

variable {f : ℂ → ℂ} {S A R : ℝ} {a : ℂ} {t : Finset ℂ}

lemma Bounds.abs_ker (h : Bounds f S A) (hR : 1 ≤ R) (ht : R < ‖a‖) :
    |ker f a| ≤ mult f a * A/R^2 := by
  by_cases ha : f a = 0
  · rw [ker,abs_div,abs_mul,abs_of_nonneg (mult_nn _ _),abs_of_nonneg (sq_nonneg ‖a‖)]
    have hp := lt_of_lt_of_le one_pos hR
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h.strip ha) (mult_nn f a))
      (sq_nonneg ‖a‖)).trans (div_le_div_of_nonneg_left (mul_nonneg (mult_nn _ _) h.ap.le)
        (sq_pos_of_pos hp) (pow_le_pow_left₀ hp.le ht.le 2))
  · have hz := not_ne_iff.mp (mt (h.toRegular.mult_iff a).mp ha)
    simp [ker,hz]

lemma Bounds.ring_bound (h : Bounds f S A) (hR : 1 ≤ R)
    (ht : ∀ a ∈ t, R < ‖a‖ ∧ ‖a‖ ≤ 2*R) :
    (∑ a ∈ t, |ker f a|) ≤ (2*cost f S A*A)/R := by
  have hp := lt_of_lt_of_le one_pos hR
  have hsub : ∑ a ∈ t, mult f a ≤ ∑ a ∈ zs f (2*R), mult f a := by
    have he : ∑ a ∈ t, mult f a = ∑ a ∈ t.filter (fun a => f a = 0), mult f a := by
      symm
      refine sum_subset (filter_subset _ _) ?_
      intro a ha hh
      rw [mem_filter, and_iff_right ha] at hh
      exact not_ne_iff.mp (mt (h.toRegular.mult_iff a).mp hh)
    rw [he]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun a _ _ => mult_nn f a)
    intro a ha
    exact h.toRegular.mem_zs_iff.mpr ⟨(ht a (mem_filter.mp ha).1).2,(mem_filter.mp ha).2⟩
  apply (sum_le_sum (fun a ha => h.abs_ker hR (ht a ha).1)).trans
  rw [← sum_div,← sum_mul]
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hsub.trans (h.count (by linarith))) h.ap.le) (sq_nonneg R)).trans
  exact le_of_eq (by field_simp)

lemma Bounds.dyadic (h : Bounds f S A) (N : ℕ) (hR : 1 ≤ R)
    (ht : ∀ a ∈ t, R < ‖a‖ ∧ ‖a‖ ≤ 2^N*R) :
    (∑ a ∈ t, |ker f a|) ≤ 4*cost f S A*A/R := by
  have hc := h.cost_pos
  have hp := h.ap
  induction N generalizing t R with
  | zero =>
    have he : t = ∅ := by
      apply eq_empty_of_forall_notMem
      intro a ha
      have hh := ht a ha
      rw [pow_zero,one_mul] at hh
      exact hh.1.not_ge hh.2
    rw [he,sum_empty]
    positivity
  | succ N ih =>
    rw [← sum_filter_add_sum_filter_not t (fun a => ‖a‖ ≤ 2*R)]
    have h1 := h.ring_bound (t := t.filter (fun a => ‖a‖ ≤ 2*R)) hR (fun a ha =>
      ⟨(ht a (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩)
    have h2 := ih (t := t.filter (fun a => ¬ ‖a‖ ≤ 2*R)) (R := 2*R) (by linarith)
      (fun a ha => by
        refine ⟨lt_of_not_ge (mem_filter.mp ha).2,?_⟩
        rw [← mul_assoc,← pow_succ]
        exact (ht a (mem_filter.mp ha).1).2)
    exact (add_le_add h1 h2).trans (le_of_eq (by ring))

lemma Bounds.tail (h : Bounds f S A) (hR : 1 ≤ R) (ht : zs f R ⊆ t) :
    |(∑ a ∈ t, ker f a) - ∑ a ∈ zs f R, ker f a| ≤ 4*cost f S A*A/R := by
  let s := (t \ zs f R).filter (fun a => f a = 0)
  have he : ∑ a ∈ t \ zs f R, ker f a = ∑ a ∈ s, ker f a := by
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro a ha hh
    simp only [s,mem_filter,ha,true_and] at hh
    have hz := not_ne_iff.mp (mt (h.toRegular.mult_iff a).mp hh)
    simp [ker,hz]
  rw [← sum_sdiff_eq_sub ht,he]
  apply (abs_sum_le_sum_abs _ _).trans
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (∑ a ∈ s, ‖a‖) (show (1:ℝ)<2 by norm_num)
  apply h.dyadic N hR
  intro a ha
  have hh := mem_filter.mp ha
  refine ⟨lt_of_not_ge (fun had => (mem_sdiff.mp hh.1).2
    (h.toRegular.mem_zs_iff.mpr ⟨had,hh.2⟩)),?_⟩
  exact (single_le_sum (f := fun z : ℂ => ‖z‖) (fun _ _ => norm_nonneg _) ha).trans
    (hN.le.trans (le_mul_of_one_le_right (by positivity) hR))

end StripZeros
end

noncomputable section
namespace StripZeros
open Filter Real Metric Finset
open scoped Topology Classical

variable {f : ℂ → ℂ} {S A R : ℝ} {a : ℂ}

lemma Bounds.log_upper (h : Bounds f S A) (z : ℂ) : lg f z ≤ A+profile S z := by
  by_cases hz : f z = 0
  · rw [lg,hz,norm_zero,Real.log_zero]
    exact add_nonneg h.ap.le (mul_nonneg h.hs (le_max_right _ _))
  · exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hz)).mpr (h.upper z)

lemma Bounds.log_lower (h : Bounds f S A) {z : ℂ} (hz : A < |z.re|) :
    -A+profile S z ≤ lg f z := by
  have hp := h.lower z hz
  exact (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hp)).mpr hp

lemma Bounds.pointwise (h : Bounds f S A) (hR : 0 < R) {z : ℂ} (hz : z ∈ sphere 0 |R|) :
    |(2*z.re/R^2)*(lg f z-profile S z)| ≤ 2*A/R + (2*A/R^2)*(A+S*R-lg f z) := by
  have hnorm : ‖z‖ = R := (mem_sphere_zero_iff_norm.mp hz).trans (abs_of_pos hR)
  have htop := h.log_upper z
  have hprof := h.prof z
  rw [hnorm] at hprof
  have hd : 0 ≤ A+S*R-lg f z := by linarith
  have ha := h.ap
  rw [abs_mul,abs_div,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num),
    abs_of_pos (sq_pos_of_pos hR)]
  by_cases hb : A < |z.re|
  · have hx : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hnorm.le
    have he : |lg f z-profile S z| ≤ A := by
      rw [abs_le]
      constructor <;> linarith [h.log_lower hb]
    apply (mul_le_mul (div_le_div_of_nonneg_right (by linarith : 2*|z.re| ≤ 2*R)
      (sq_nonneg R)) he (abs_nonneg _) (by positivity)).trans
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) hd)
    exact le_of_eq (by field_simp)
  · have hx := le_of_not_gt hb
    have he : |lg f z-profile S z| ≤ R + (A+S*R-lg f z) ∨
        |lg f z-profile S z| ≤ A := by
      rcases le_total (lg f z) (profile S z) with hh|hh
      · left; rw [abs_of_nonpos (sub_nonpos.mpr hh)]; linarith
      · right; rw [abs_of_nonneg (sub_nonneg.mpr hh)]; linarith
    rcases he with he|he
    · apply (mul_le_mul (div_le_div_of_nonneg_right (by linarith : 2*|z.re| ≤ 2*A)
        (sq_nonneg R)) he (abs_nonneg _) (by positivity)).trans
      rw [mul_add,div_mul_eq_mul_div]
      exact add_le_add_left (le_of_eq (by field_simp)) _
    · have hv : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hnorm.le
      apply (mul_le_mul (div_le_div_of_nonneg_right (by linarith : 2*|z.re| ≤ 2*R)
        (sq_nonneg R)) he (abs_nonneg _) (by positivity)).trans
      apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) hd)
      exact le_of_eq (by field_simp)

def fee (f : ℂ → ℂ) (S A : ℝ) :=
  2*A+2*A*(A+S+|Real.log ‖f 0‖|)

lemma Bounds.moment_bound (h : Bounds f S A) (hR : 1 ≤ R) :
    |moment R (lg f) - S/2| ≤ fee f S A/R := by
  have hp := lt_of_lt_of_le one_pos hR
  have ha := h.ap
  have hc := moment_diff_bound (int_lg (h.toRegular.anOn _) hp) (profile_int S R)
    (A := 2*A/R) (S := 2*A/R^2) (B := A+S*R) (fun _ hz => h.pointwise hp hz)
  rw [moment_profile hp] at hc
  have hi : A+S*R-circleAverage (lg f) 0 R ≤ (A+S+|Real.log ‖f 0‖|)*R := by
    nlinarith only [h.toRegular.mean_lb hp,mul_le_mul_of_nonneg_left hR ha.le,
      neg_le_abs (Real.log ‖f 0‖),mul_le_mul_of_nonneg_left hR (abs_nonneg (Real.log ‖f 0‖))]
  apply (hc.trans (add_le_add_right (mul_le_mul_of_nonneg_left hi (by positivity
    : 0 ≤ 2*A/R^2)) _)).trans
  exact le_of_eq (by unfold fee; field_simp)

end StripZeros
end

noncomputable section
namespace StripZeros
open Filter Real Metric Finset
open scoped Topology Classical

variable {f : ℂ → ℂ} {S A R : ℝ} {a : ℂ} {t : Finset ℂ}

lemma Bounds.uniform (h : Bounds f S A) (hR : 1 ≤ R) (ht : zs f R ⊆ t) :
    |(∑ a ∈ t, ker f a) - (S/2 - (deriv f 0 / f 0).re)| ≤
      (5*cost f S A*A + fee f S A)/R := by
  have he : (∑ a ∈ t, ker f a) - (S/2 - (deriv f 0 / f 0).re) =
      ((∑ a ∈ t, ker f a) - ∑ a ∈ zs f R, ker f a) +
      ((moment R (lg f) - S/2) + (∑ a ∈ zs f R, mult f a*a.re)/R^2) := by
    rw [h.toRegular.formula (one_pos.trans_le hR)]
    ring
  rw [he]
  apply (abs_add_le _ _).trans
  apply (add_le_add (h.tail hR ht)
    ((abs_add_le _ _).trans (add_le_add (h.moment_bound hR) (h.bias hR)))).trans
  exact le_of_eq (by ring)

lemma Bounds.hasSum (h : Bounds f S A) :
    HasSum (ker f) (S/2 - (deriv f 0 / f 0).re) := by
  change Tendsto (fun t : Finset ℂ => ∑ a ∈ t, ker f a) atTop (𝓝 _)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C := 5*cost f S A*A + fee f S A
  let R := max 1 (C/ε+1)
  have hR : 1 ≤ R := le_max_left _ _
  have h1 : C/ε < R := lt_max_of_lt_right (lt_add_one _)
  have h2 : C/R < ε :=
    (div_lt_iff₀ (one_pos.trans_le hR)).mpr (by simpa [mul_comm] using (div_lt_iff₀ hε).mp h1)
  filter_upwards [eventually_ge_atTop (zs f R)] with t ht
  rw [Real.dist_eq]
  exact (h.uniform hR ht).trans_lt h2

end StripZeros
end

noncomputable section
namespace StripZeros
open Finset Real
open scoped Classical

def term (b : ℕ → ℂ) (z : ℂ) (n : ℕ) :=
  b n * Complex.exp (-Complex.I*z*(Real.log n:ℂ))/(Real.sqrt n:ℂ)
def series (K : ℕ) (b : ℕ → ℂ) (z : ℂ) := ∑ n ∈ Icc 1 K, term b z n

def axis (t : ℝ) : ℂ ≃ ℂ where
  toFun z := t + Complex.I*z
  invFun w := -(Complex.I*(w-t))
  left_inv z := by simp [← mul_assoc]
  right_inv w := by simp [← mul_assoc]

def cap (K : ℕ) := 2*(K:ℝ)*Real.sqrt K

structure Coeff (K : ℕ) (b : ℕ → ℂ) : Prop where
  hk : 2 ≤ K
  hu : ∀ n ∈ Icc 1 K, ‖b n‖ = 1

variable {b : ℕ → ℂ} {n K : ℕ} {t : ℝ} {z : ℂ} {A δ : ℝ}

lemma axis_apply (t : ℝ) (z : ℂ) : axis t z = t + Complex.I*z := rfl
lemma axis_zero (t : ℝ) : axis t 0 = t := by simp [axis_apply]

lemma series_an (K : ℕ) (b : ℕ → ℂ) (z : ℂ) :
    AnalyticAt ℂ (series K b) z := by
  unfold series term
  apply Finset.analyticAt_fun_sum
  intro n hn
  by_cases hz : (Real.sqrt n:ℂ) = 0
  · simp only [hz,div_zero]
    exact analyticAt_const
  · fun_prop (disch := exact hz)

lemma Coeff.k1 (h : Coeff K b) : 1 ≤ (K:ℝ) := by exact_mod_cast (one_le_two.trans h.hk)
lemma Coeff.kp (h : Coeff K b) : 0 < (K:ℝ) := one_pos.trans_le h.k1
lemma Coeff.root (h : Coeff K b) : 1 ≤ Real.sqrt K := Real.le_sqrt_of_sq_le (by simpa using h.k1)
lemma Coeff.cap_ge (h : Coeff K b) : (K:ℝ) ≤ cap K := by
  unfold cap
  have hk := h.kp
  nlinarith [h.root]
lemma Coeff.cap_ge_root (h : Coeff K b) : 2*Real.sqrt K ≤ cap K := by
  unfold cap
  have hk := h.k1
  nlinarith [Real.sqrt_nonneg (K:ℝ)]
lemma Coeff.cap_pos (h : Coeff K b) : 0 < cap K := h.kp.trans_le h.cap_ge

lemma Coeff.term_norm (h : Coeff K b) (hn : n ∈ Icc 1 K) (t : ℝ) (z : ℂ) :
    ‖term b (axis t z) n‖ = Real.exp (z.re*Real.log n)/Real.sqrt n := by
  rw [term,norm_div,norm_mul,h.hu n hn,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Complex.norm_exp,axis_apply]
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
  ring_nf

lemma Coeff.term_le (h : Coeff K b) (hn : n ∈ Icc 1 K) (t : ℝ) (z : ℂ) :
    ‖term b (axis t z) n‖ ≤ Real.exp (z.re*Real.log n) := by
  rw [h.term_norm hn]
  apply div_le_self (Real.exp_pos _).le
  have hp : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
  exact Real.le_sqrt_of_sq_le (by simpa using hp)

lemma Coeff.le_profile (_h : Coeff K b) (hn : n ∈ Icc 1 K) (z : ℂ) :
    z.re*Real.log n ≤ profile (Real.log K) z := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp hn).1
  rw [profile,mul_comm z.re]
  have hl := Real.log_le_log (one_pos.trans_le hp)
    (show (n:ℝ) ≤ K by exact_mod_cast (mem_Icc.mp hn).2)
  exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) (Real.log_nonneg hp)).trans
    (mul_le_mul_of_nonneg_right hl (le_max_right _ _))

lemma Coeff.gap (h : Coeff K b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n ∈ Icc 1 K,
      (n ≠ 1 → δ ≤ Real.log n) ∧ (n ≠ K → δ ≤ Real.log K-Real.log n) := by
  have hk := h.hk
  have hp : 0 < ((K-1:ℕ):ℝ) := by exact_mod_cast (show 0 < K-1 by omega)
  have hl : Real.log ((K-1:ℕ):ℝ) < Real.log K :=
    Real.log_lt_log hp (by exact_mod_cast (show K-1 < K by omega))
  refine ⟨min (Real.log 2) (Real.log K-Real.log ((K-1:ℕ):ℝ)),
    lt_min (Real.log_pos (by norm_num)) (sub_pos.mpr hl),?_⟩
  intro n hn
  obtain ⟨h1,h2⟩ := mem_Icc.mp hn
  constructor
  · intro hne
    exact (min_le_left _ _).trans (Real.log_le_log (by norm_num)
      (by exact_mod_cast (show 2 ≤ n by omega)))
  · intro hne
    apply (min_le_right _ _).trans
    exact sub_le_sub_left (Real.log_le_log
      (by exact_mod_cast (show 0 < n by omega))
      (by exact_mod_cast (show n ≤ K-1 by omega))) _

lemma Coeff.choose (h : Coeff K b) (hd : 0 < δ) :
    ∃ A : ℝ, 1 ≤ A ∧ cap K ≤ Real.exp A ∧ cap K ≤ Real.exp (A*δ) := by
  let X := Real.log (cap K)
  let A := max 1 (max X (X/δ))
  have hs : max X (X/δ) ≤ A := le_max_right _ _
  refine ⟨A,le_max_left _ _,(Real.log_le_iff_le_exp h.cap_pos).mp
    ((le_max_left _ _).trans hs),(Real.log_le_iff_le_exp h.cap_pos).mp ?_⟩
  exact (div_le_iff₀ hd).mp ((le_max_right _ _).trans hs)

lemma total_bound {s : Finset ℕ} (hs : s ⊆ Icc 1 K)
    {g : ℕ → ℂ} {X : ℝ} (hX : 0 ≤ X) (hg : ∀ n ∈ s, ‖g n‖ ≤ X) :
    ‖∑ n ∈ s, g n‖ ≤ K*X := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum hg).trans
  rw [sum_const,nsmul_eq_mul]
  have hh : s.card ≤ K := (card_le_card hs).trans (by simp)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) hX

end StripZeros
end

noncomputable section
namespace StripZeros
open Finset Real
open scoped Classical

variable {b : ℕ → ℂ} {n K : ℕ} {t : ℝ} {z : ℂ} {A δ : ℝ}

lemma Coeff.dominant (h : Coeff K b) (_ha : 1 ≤ A) (hz : A < |z.re|)
    (hd : 0 < δ) (hg : ∀ n ∈ Icc 1 K, (n ≠ 1 → δ ≤ Real.log n) ∧
      (n ≠ K → δ ≤ Real.log K-Real.log n)) :
    ∃ m ∈ Icc 1 K, z.re*Real.log m = profile (Real.log K) z ∧
      ∀ n ∈ Icc 1 K, n ≠ m → z.re*Real.log n ≤ profile (Real.log K) z - A*δ := by
  have hk := h.hk
  rcases le_total z.re 0 with hh|hh
  · rw [abs_of_nonpos hh] at hz
    rw [profile,max_eq_right hh,mul_zero]
    refine ⟨1,mem_Icc.mpr ⟨le_rfl,by omega⟩,by simp,?_⟩
    intro n hn hne
    have hu := (hg n hn).1 hne
    nlinarith only [mul_le_mul_of_nonpos_left hu hh,mul_le_mul_of_nonneg_right hz.le hd.le]
  · rw [abs_of_nonneg hh] at hz
    rw [profile,max_eq_left hh]
    refine ⟨K,mem_Icc.mpr ⟨by omega,le_rfl⟩,mul_comm _ _,?_⟩
    intro n hn hne
    have hu := (hg n hn).2 hne
    nlinarith only [mul_le_mul_of_nonneg_left hu hh,mul_le_mul_of_nonneg_right hz.le hd.le]

lemma Coeff.bound_upper (h : Coeff K b) (hc : cap K ≤ Real.exp A) (t : ℝ) (z : ℂ) :
    ‖(series K b ∘ axis t) z‖ ≤ Real.exp (A + profile (Real.log K) z) := by
  rw [Function.comp_apply,series,Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.cap_ge.trans hc) (Real.exp_pos _).le)
  exact total_bound (Finset.Subset.refl _) (Real.exp_pos _).le
    (fun _ hn => (h.term_le hn _ _).trans (Real.exp_le_exp.mpr (h.le_profile hn z)))

lemma Coeff.bound_lower (h : Coeff K b) (ha : 1 ≤ A) (hc : cap K ≤ Real.exp A)
    (hc' : cap K ≤ Real.exp (A*δ)) (hd : 0 < δ)
    (hg : ∀ n ∈ Icc 1 K, (n ≠ 1 → δ ≤ Real.log n) ∧ (n ≠ K → δ ≤ Real.log K-Real.log n))
    (t : ℝ) (hz : A < |z.re|) :
    Real.exp (-A+profile (Real.log K) z) ≤ ‖(series K b ∘ axis t) z‖ := by
  obtain ⟨m,hm,he,ht⟩ := h.dominant ha hz hd hg
  let Y := Real.exp (profile (Real.log K) z)
  let V := term b (axis t z)
  have hy : 0 < Y := Real.exp_pos _
  have hk := h.kp
  have hs : 0 < Real.sqrt K := Real.sqrt_pos_of_pos hk
  have hn : Y/Real.sqrt K ≤ ‖V m‖ := by
    unfold V
    rw [h.term_norm hm,he]
    have hp : 0 < (m:ℝ) := by exact_mod_cast (mem_Icc.mp hm).1
    exact div_le_div_of_nonneg_left hy.le (Real.sqrt_pos_of_pos hp)
      (Real.sqrt_le_sqrt (by exact_mod_cast (mem_Icc.mp hm).2))
  have hb : ‖∑ n ∈ (Icc 1 K).erase m, V n‖ ≤ Y/(2*Real.sqrt K) := by
    have hw : ∀ n ∈ (Icc 1 K).erase m, ‖V n‖ ≤ Y/cap K := by
      intro n hn
      obtain ⟨hne,hmn⟩ := mem_erase.mp hn
      apply (h.term_le hmn t z).trans
      apply (Real.exp_le_exp.mpr (ht n hmn hne)).trans
      rw [Real.exp_sub]
      exact div_le_div_of_nonneg_left hy.le h.cap_pos hc'
    apply (total_bound (erase_subset _ _) (div_nonneg hy.le h.cap_pos.le) hw).trans
    exact le_of_eq (by unfold cap; field_simp)
  have hh := norm_sub_norm_le (V m) (∑ n ∈ Icc 1 K, V n)
  rw [norm_sub_rev,← sum_erase_eq_sub hm] at hh
  have hl : Y/(2*Real.sqrt K) ≤ ‖∑ n ∈ Icc 1 K, V n‖ := by
    have heq : Y/Real.sqrt K = Y/(2*Real.sqrt K)+Y/(2*Real.sqrt K) := by field_simp; ring
    linarith only [hb,hh,hn,heq]
  apply le_trans _ hl
  rw [add_comm,Real.exp_add,Real.exp_neg,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hy.le (by positivity) (h.cap_ge_root.trans hc)

lemma Coeff.bounds (h : Coeff K b) (hn : series K b t ≠ 0) :
    ∃ A : ℝ, Bounds (series K b ∘ axis t) (Real.log K) A := by
  obtain ⟨δ,hd,hg⟩ := h.gap
  obtain ⟨A,ha,hc,hc'⟩ := h.choose hd
  refine ⟨A,⟨⟨?_,?_⟩,Real.log_nonneg h.k1,ha,h.bound_upper hc t,
    fun z hz => h.bound_lower ha hc hc' hd hg t hz⟩⟩
  · intro z
    apply (series_an K b (axis t z)).comp
    change AnalyticAt ℂ (fun x : ℂ => (t:ℂ)+Complex.I*x) z
    fun_prop
  · simpa only [Function.comp_apply,axis_zero] using hn

end StripZeros
end

noncomputable section
namespace StripZeros
open Finset Real
open scoped Classical

def realKer (t : ℝ) (f : ℂ → ℂ) (z : ℂ) :=
  if f z = 0 then
    (analyticOrderNatAt f z:ℝ)*z.im/((t-z.re)^2+z.im^2) else 0

variable {b : ℕ → ℂ} {K : ℕ} {t : ℝ} {z : ℂ}

lemma axis_an (t : ℝ) (z : ℂ) : AnalyticAt ℂ (axis t) z := by
  change AnalyticAt ℂ (fun x : ℂ => (t:ℂ)+Complex.I*x) z
  fun_prop

lemma axis_deriv (t : ℝ) (z : ℂ) : HasDerivAt (axis t) Complex.I z := by
  have hh := ((hasDerivAt_id' z).const_mul Complex.I).const_add (t:ℂ)
  rw [mul_one] at hh
  exact hh

lemma realKer_comp {f : ℂ → ℂ} (hf : ∀ z, AnalyticAt ℂ f z) (t : ℝ) :
    realKer t f ∘ axis t = ker (f ∘ axis t) := by
  funext z
  rw [Function.comp_apply,realKer,ker,mult,analyticOrderNatAt,analyticOrderNatAt,
    analyticOrderAt_comp_of_deriv_ne_zero (axis_an t z)
      (by rw [(axis_deriv t z).deriv]; exact Complex.I_ne_zero)]
  by_cases hn : f (axis t z) = 0
  · rw [ite_eq_left hn]
    have hm : (axis t z).im = z.re := by simp [axis_apply]
    have hr : t-(axis t z).re = z.im := by simp [axis_apply]
    rw [hr,hm,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  · rw [ite_eq_right hn,(hf _).analyticOrderAt_eq_zero.mpr hn]
    simp

lemma axis_comp_deriv {f : ℂ → ℂ} (hf : ∀ z, AnalyticAt ℂ f z) (t : ℝ) :
    (deriv (f ∘ axis t) 0 / (f ∘ axis t) 0).re = -(deriv f t / f t).im := by
  have hd := (hf (axis t 0)).differentiableAt.hasDerivAt.comp 0 (axis_deriv t 0)
  rw [hd.deriv,Function.comp_apply,axis_zero,
    show deriv f t*Complex.I/f t = (deriv f t/f t)*Complex.I by ring]
  simp [Complex.mul_re]

lemma solve (K : ℕ) (a : ℕ → ℂ) (hk : 2 ≤ K) (hu : ∀ n ∈ Finset.Icc 1 K, ‖a n‖ = 1)
    (t : ℝ) (hn : series K a t ≠ 0) :
    HasSum (realKer t (series K a)) ((deriv (series K a) t / series K a t).im + Real.log K / 2) := by
  have h : Coeff K a := ⟨hk,hu⟩
  obtain ⟨A,hA⟩ := h.bounds hn
  have H := hA.hasSum
  rw [axis_comp_deriv (series_an K a),sub_neg_eq_add,add_comm] at H
  rw [← (axis t).hasSum_iff,realKer_comp (series_an K a)]
  exact H

end StripZeros
end

theorem Conjectures.TriangleLogSaving.Am94 : (
open MeasureTheory in
open scoped Classical in
∀ (K : ℕ) (a : ℕ → ℂ), 2 ≤ K → (∀ n ∈ Finset.Icc 1 K, ‖a n‖ = 1) →
 let F := fun z : ℂ => ∑ n ∈ Finset.Icc 1 K,
   a n * Complex.exp (-Complex.I*z*(Real.log n:ℂ))/(Real.sqrt n:ℂ)
 ∀ t : ℝ, F t ≠ 0 →
 let L := fun z : ℂ => if F z = 0 then
   (analyticOrderNatAt F z:ℝ)*z.im/((t-z.re)^2+z.im^2) else 0
 HasSum L ((deriv F t / F t).im + Real.log K / 2)
) := by
  exact StripZeros.solve

