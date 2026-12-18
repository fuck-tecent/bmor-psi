import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Conjectures.QuantumProblems.SicAllDimensions.P022

/- Upstream marozols SIC-existence commit 91e3a438beb8dd4f580fd56195479981f0db49bd Apache-2.0 -/

section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace SIC
theorem integral_horizontal_eq_of_vertical_tendsto_zero (g : ℂ → ℂ)
    (a b : ℝ) (A B : ℂ) (hab : a ≤ b)
    (hg : DifferentiableOn ℂ g {z : ℂ | a ≤ z.im ∧ z.im ≤ b})
    (hv : Tendsto (fun x : ℝ => ∫ y : ℝ in a..b, g (x + y * I))
      (cocompact ℝ) (𝓝 0))
    (ha : Tendsto (fun X : ℝ => ∫ x : ℝ in -X..X, g (x + a * I)) atTop (𝓝 A))
    (hb : Tendsto (fun X : ℝ => ∫ x : ℝ in -X..X, g (x + b * I)) atTop (𝓝 B)) :
    A = B := by
  have hrect (X : ℝ) :
      (∫ x : ℝ in -X..X, g (x + a * I)) - (∫ x : ℝ in -X..X, g (x + b * I)) +
        I * (∫ y : ℝ in a..b, g (X + y * I)) -
        I * (∫ y : ℝ in a..b, g (-X + y * I)) = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
      (⟨-X, a⟩ : ℂ) (⟨X, b⟩ : ℂ) (hg.mono (by
        intro z hz
        simpa only [uIcc_of_le hab, mem_preimage, mem_ofPred_eq, mem_Icc] using hz.2))
    simpa only [smul_eq_mul, ofReal_neg] using h
  have ht := ((ha.sub hb).add ((hv.mono_left atTop_le_cocompact).const_mul I)).sub
    ((hv.comp (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)).const_mul I)
  have he : A - B + I * 0 - I * 0 = 0 := by
    apply tendsto_nhds_unique ht
    convert (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0)) using 1
    ext X
    simpa only [Function.comp_apply, ofReal_neg] using hrect X
  simpa only [mul_zero, sub_zero, add_zero, sub_eq_zero] using he
theorem integral_horizontal_eq_of_integrable (g : ℂ → ℂ) (a b : ℝ) (hab : a ≤ b)
    (hg : DifferentiableOn ℂ g {z : ℂ | a ≤ z.im ∧ z.im ≤ b})
    (hv : Tendsto (fun x : ℝ => ∫ y : ℝ in a..b, g (x + y * I))
      (cocompact ℝ) (𝓝 0))
    (ha : Integrable (fun x : ℝ => g (x + a * I)))
    (hb : Integrable (fun x : ℝ => g (x + b * I))) :
    ∫ x : ℝ, g (x + a * I) = ∫ x : ℝ, g (x + b * I) := by
  exact integral_horizontal_eq_of_vertical_tendsto_zero g a b _ _ hab hg hv
    (intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id)
    (intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id)
theorem tendsto_integral_vertical_of_norm_le (g : ℂ → ℂ) (a b : ℝ) (h : ℝ → ℝ)
    (hh : Tendsto h (cocompact ℝ) (𝓝 0))
    (hbound : ∀ᶠ x : ℝ in cocompact ℝ, ∀ y ∈ uIcc a b, ‖g ((x : ℂ) + (y : ℂ) * I)‖ ≤ h x) :
    Tendsto (fun x : ℝ => ∫ y : ℝ in a..b, g (x + y * I)) (cocompact ℝ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
    (hbound.mono (fun x hx => intervalIntegral.norm_integral_le_of_norm_le_const
      (fun y hy => hx y (uIoc_subset_uIcc hy))))
  simpa using hh.mul_const |b - a|
end SIC
end
end

section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace SIC
private lemma integrableOn_Ioi_of_norm_le_mul_exp_neg_abs
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f)
    {C d T R : ℝ} (hd : 0 < d) (hR : 0 < R) (hTR : T ≤ R)
    (hbound : ∀ x : ℝ, T ≤ |x| → ‖f x‖ ≤ C * Real.exp (-d * |x|)) :
    IntegrableOn f (Ioi R) := by
  apply Integrable.mono'
    ((integrableOn_exp_mul_Ioi (a := -d) (by linarith) R).const_mul C)
    hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : 0 < x := hR.trans hx
  have hxR : R ≤ |x| := by rw [abs_of_pos hxpos]; exact hx.le
  have hb := hbound x (hTR.trans hxR)
  rw [abs_of_pos hxpos] at hb
  simpa only [neg_mul] using hb
private lemma integrableOn_Iic_of_norm_le_mul_exp_neg_abs
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f)
    {C d T R : ℝ} (hd : 0 < d) (hR : 0 < R) (hTR : T ≤ R)
    (hbound : ∀ x : ℝ, T ≤ |x| → ‖f x‖ ≤ C * Real.exp (-d * |x|)) :
    IntegrableOn f (Iic (-R)) := by
  apply Integrable.mono'
    ((integrableOn_exp_mul_Iic (a := d) hd (-R)).const_mul C)
    hf.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
  have hx' : x ≤ -R := hx
  have hxnonpos : x ≤ 0 := hx'.trans (neg_nonpos.mpr hR.le)
  have hxR : R ≤ |x| := by
    rw [abs_of_nonpos hxnonpos]
    simpa using neg_le_neg hx'
  have hb := hbound x (hTR.trans hxR)
  rw [abs_of_nonpos hxnonpos] at hb
  convert hb using 1
  congr 2
  ring
theorem integrable_of_continuous_norm_le_mul_exp_neg_abs
    {E : Type*} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f)
    {C d T : ℝ} (hd : 0 < d)
    (hbound : ∀ x : ℝ, T ≤ |x| → ‖f x‖ ≤ C * Real.exp (-d * |x|)) :
    Integrable f := by
  let R := max 1 T
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 T)
  have hTR : T ≤ R := le_max_right 1 T
  have hright := integrableOn_Ioi_of_norm_le_mul_exp_neg_abs
    hf hd hR0 hTR hbound
  have hleft := integrableOn_Iic_of_norm_le_mul_exp_neg_abs
    hf hd hR0 hTR hbound
  have hmid : IntegrableOn f (Icc (-R) R) := hf.integrableOn_Icc
  have hcover : Iic (-R) ∪ Icc (-R) R ∪ Ioi R = univ := by
    ext x
    simp only [mem_union, mem_Iic, mem_Icc, mem_Ioi, mem_univ, iff_true]
    rcases le_total x (-R) with hx | hx
    · exact Or.inl (Or.inl hx)
    · rcases lt_or_ge R x with hx' | hx'
      · exact Or.inr hx'
      · exact Or.inl (Or.inr ⟨hx, hx'⟩)
  simpa [hcover] using (hleft.union hmid).union hright
private lemma nonneg_coefficient_of_norm_le_mul_exp {E : Type*} [NormedAddCommGroup E]
    {w : E} {C t : ℝ} (h : ‖w‖ ≤ C * Real.exp t) : 0 ≤ C := by
  exact nonneg_of_mul_nonneg_left ((norm_nonneg w).trans h) (Real.exp_pos t)
private lemma continuous_horizontal_of_differentiableOn_strip {J : ℂ → ℂ} {r s : ℝ}
    (hJ : DifferentiableOn ℂ J {w : ℂ | 0 ≤ w.im ∧ w.im ≤ r})
    (hs : s ∈ Icc 0 r) :
    Continuous (fun u : ℝ => J (u + s * I)) := by
  have hline : Continuous (fun u : ℝ => (u : ℂ) + (s : ℂ) * I) := by fun_prop
  simpa only [Function.comp_def] using
    hJ.continuousOn.comp_continuous hline (fun u => by
      simpa [Complex.add_im, Complex.mul_im] using hs)
private lemma norm_exp_fourier_horizontal (u s : ℝ) (z : ℂ) :
    ‖Complex.exp (2 * I * ((u : ℂ) + s * I) * z)‖ =
      Real.exp (-2 * s * z.re - 2 * u * z.im) := by
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
private lemma norm_exp_fourier_real_le (u : ℝ) (z : ℂ) :
    ‖Complex.exp (2 * I * (u : ℂ) * z)‖ ≤ Real.exp (2 * |z.im| * |u|) := by
  have hprod : -(u * z.im) ≤ |u| * |z.im| := by
    simpa [abs_mul] using (neg_le_abs (u * z.im))
  rw [show ‖Complex.exp (2 * I * (u : ℂ) * z)‖ = Real.exp (-2 * u * z.im) by
    simpa using norm_exp_fourier_horizontal u 0 z]
  exact Real.exp_le_exp.mpr (by nlinarith)
theorem integrable_fourier_shift_of_exp_decay
    (J : ℂ → ℂ) {C d T s : ℝ}
    (hJ : Continuous (fun u : ℝ => J (u + s * I)))
    (hbound : ∀ x : ℝ, T ≤ |x| →
      ‖J (x + s * I)‖ ≤ C * Real.exp (-d * |x|))
    {z : ℂ} (hz : 2 * |z.im| < d) :
    Integrable (fun u : ℝ => J (u + s * I) * Complex.exp (2 * I * u * z)) := by
  have hC : 0 ≤ C :=
    nonneg_coefficient_of_norm_le_mul_exp (hbound T (le_abs_self T))
  have hcont : Continuous (fun u : ℝ =>
      J (u + s * I) * Complex.exp (2 * I * u * z)) :=
    hJ.mul (by fun_prop)
  refine integrable_of_continuous_norm_le_mul_exp_neg_abs (C := C) (T := T) hcont
    (show 0 < d - 2 * |z.im| by linarith) ?_
  intro u hu
  have hJbound := hbound u hu
  have hexp := norm_exp_fourier_real_le u z
  rw [norm_mul]
  calc
    ‖J (u + s * I)‖ * ‖Complex.exp (2 * I * (u : ℂ) * z)‖ ≤
        C * Real.exp (-d * |u|) * Real.exp (2 * |z.im| * |u|) :=
      mul_le_mul hJbound hexp (norm_nonneg _) (mul_nonneg hC (Real.exp_pos _).le)
    _ = C * Real.exp (-(d - 2 * |z.im|) * |u|) := by
      rw [show -(d - 2 * |z.im|) * |u| =
          -d * |u| + 2 * |z.im| * |u| by ring, Real.exp_add]
      ring
private lemma integrable_fourier_horizontal_of_uniform_exp_decay
    (J : ℂ → ℂ) {r C d T : ℝ}
    (hJ : DifferentiableOn ℂ J {w : ℂ | 0 ≤ w.im ∧ w.im ≤ r})
    (hbound : ∀ x : ℝ, T ≤ |x| → ∀ s ∈ Icc 0 r,
      ‖J (x + s * I)‖ ≤ C * Real.exp (-d * |x|))
    {s : ℝ} (hs : s ∈ Icc 0 r) {z : ℂ} (hz : 2 * |z.im| < d) :
    Integrable (fun u : ℝ =>
      J (u + s * I) * Complex.exp (2 * I * (u + s * I) * z)) := by
  have hbase := integrable_fourier_shift_of_exp_decay J
    (continuous_horizontal_of_differentiableOn_strip hJ hs)
    (fun x hx => hbound x hx s hs) hz
  have hexp (u : ℝ) : Complex.exp (2 * I * (u + s * I) * z) =
      Complex.exp (-2 * s * z) * Complex.exp (2 * I * u * z) := by
    rw [← Complex.exp_add]
    congr 1
    ring_nf
    simp
    ring
  apply (hbase.const_mul (Complex.exp (-2 * s * z))).congr
  filter_upwards [] with u
  rw [hexp]
  ring
private lemma integral_eq_Ioi_sub_of_reflect {F G : ℝ → ℂ}
    (hF : Integrable F) (hG : Integrable G) (hreflect : ∀ u, F (-u) = -G u) :
    (∫ u : ℝ, F u) = ∫ u in Ioi (0 : ℝ), F u - G u := by
  have hleft : ∫ u in Iic (0 : ℝ), F u = -∫ u in Ioi (0 : ℝ), G u := by
    calc
      _ = ∫ u in Ioi (0 : ℝ), F (-u) := by
        simpa only [neg_zero] using (integral_comp_neg_Ioi 0 F).symm
      _ = ∫ u in Ioi (0 : ℝ), -G u :=
        setIntegral_congr_fun measurableSet_Ioi (fun u _ => hreflect u)
      _ = _ := by rw [integral_neg]
  rw [← intervalIntegral.integral_Iic_add_Ioi hF.integrableOn hF.integrableOn,
    hleft, integral_sub hF.integrableOn hG.integrableOn]
  ring
private lemma fourier_sub_eq_sin (J : ℂ → ℂ) (u : ℝ) (z : ℂ) :
    J u * Complex.exp (2 * I * u * z) -
      J u * Complex.exp (2 * I * u * (-z)) =
        (2 * I) * (J u * Complex.sin (2 * u * z)) := by
  simp only [Complex.sin]
  ring_nf
  simp
  ring
private lemma integral_mul_sin_eq_integral_of_odd
    (J : ℂ → ℂ) {C d T : ℝ}
    (hJ : Continuous (fun u : ℝ => J u))
    (hodd : ∀ w : ℂ, J (-w) = -J w)
    (hbound : ∀ x : ℝ, T ≤ |x| → ‖J x‖ ≤ C * Real.exp (-d * |x|))
    {z : ℂ} (hz : 2 * |z.im| < d) :
    2 * I * (∫ u in Ioi (0 : ℝ), J u * Complex.sin (2 * u * z)) =
      ∫ u : ℝ, J u * Complex.exp (2 * I * u * z) := by
  let F (u : ℝ) : ℂ := J u * Complex.exp (2 * I * u * z)
  let G (u : ℝ) : ℂ := J u * Complex.exp (2 * I * u * (-z))
  have hF : Integrable F := by
    simpa [F] using integrable_fourier_shift_of_exp_decay (s := 0) J
      (by simpa using hJ) (fun x hx => by simpa using hbound x hx) hz
  have hzneg : 2 * |(-z).im| < d := by simpa using hz
  have hG : Integrable G := by
    simpa [G] using integrable_fourier_shift_of_exp_decay (s := 0) J
      (by simpa using hJ) (fun x hx => by simpa using hbound x hx) hzneg
  have hreflect (u : ℝ) : F (-u) = -G u := by
    dsimp [F, G]
    push_cast
    rw [hodd]
    rw [show 2 * I * (-(u : ℂ)) * z = 2 * I * (u : ℂ) * (-z) by ring]
    ring
  have hfull := integral_eq_Ioi_sub_of_reflect hF hG hreflect
  rw [show (∫ u : ℝ, J u * Complex.exp (2 * I * u * z)) =
      (∫ u : ℝ, F u) from rfl, hfull]
  rw [show (∫ u in Ioi (0 : ℝ), F u - G u) =
      ∫ u in Ioi (0 : ℝ), (2 * I) * (J u * Complex.sin (2 * u * z)) from
    setIntegral_congr_fun measurableSet_Ioi (fun u _ =>
      show F u - G u = _ from fourier_sub_eq_sin J u z)]
  rw [integral_const_mul]
private lemma exp_fourier_vertical_le {r x s : ℝ} {z : ℂ} (hs : s ∈ Icc 0 r) :
    Real.exp (-2 * s * z.re - 2 * x * z.im) ≤
      Real.exp (2 * r * |z.re| + 2 * |z.im| * |x|) := by
  have hsr : -(s * z.re) ≤ r * |z.re| := by
    calc
      _ = s * (-z.re) := by ring
      _ ≤ s * |z.re| := mul_le_mul_of_nonneg_left (neg_le_abs z.re) hs.1
      _ ≤ r * |z.re| := mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)
  have hxr : -(x * z.im) ≤ |x| * |z.im| := by
    simpa [abs_mul] using (neg_le_abs (x * z.im))
  exact Real.exp_le_exp.mpr (by nlinarith)
private lemma fourier_vertical_decay_factor (C d r x : ℝ) (z : ℂ) :
    C * Real.exp (-d * |x|) *
        Real.exp (2 * r * |z.re| + 2 * |z.im| * |x|) =
      C * Real.exp (2 * r * |z.re|) *
        Real.exp (-(d - 2 * |z.im|) * |x|) := by
  calc
    _ = C * Real.exp (-d * |x| +
        (2 * r * |z.re| + 2 * |z.im| * |x|)) := by rw [mul_assoc, ← Real.exp_add]
    _ = C * Real.exp (2 * r * |z.re| +
        -(d - 2 * |z.im|) * |x|) := by congr 1; ring_nf
    _ = _ := by rw [Real.exp_add]; ring
private lemma norm_fourier_vertical_le
    (J : ℂ → ℂ) {r C d T : ℝ}
    (hbound : ∀ x : ℝ, T ≤ |x| → ∀ s ∈ Icc 0 r,
      ‖J (x + s * I)‖ ≤ C * Real.exp (-d * |x|))
    {z : ℂ} {x s : ℝ} (hx : T ≤ |x|) (hs : s ∈ Icc 0 r) :
    ‖J (x + s * I) * Complex.exp (2 * I * (x + s * I) * z)‖ ≤
      C * Real.exp (2 * r * |z.re|) *
        Real.exp (-(d - 2 * |z.im|) * |x|) := by
  have hJx := hbound x hx s hs
  have hC : 0 ≤ C := nonneg_coefficient_of_norm_le_mul_exp hJx
  have he : Real.exp (-2 * s * z.re - 2 * x * z.im) ≤
      Real.exp (2 * r * |z.re| + 2 * |z.im| * |x|) :=
    exp_fourier_vertical_le hs
  calc
    ‖J (x + s * I) * Complex.exp (2 * I * (x + s * I) * z)‖ =
        ‖J (x + s * I)‖ * Real.exp (-2 * s * z.re - 2 * x * z.im) := by
      rw [norm_mul, norm_exp_fourier_horizontal]
    _ ≤ C * Real.exp (-d * |x|) *
        Real.exp (-2 * s * z.re - 2 * x * z.im) :=
      mul_le_mul_of_nonneg_right hJx (Real.exp_pos _).le
    _ ≤ C * Real.exp (-d * |x|) *
        Real.exp (2 * r * |z.re| + 2 * |z.im| * |x|) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg hC (Real.exp_pos _).le)
    _ = C * Real.exp (2 * r * |z.re|) *
        Real.exp (-(d - 2 * |z.im|) * |x|) :=
      fourier_vertical_decay_factor C d r x z
private lemma tendsto_fourier_vertical
    (J : ℂ → ℂ) {r C d T : ℝ} (hr : 0 < r)
    (hbound : ∀ x : ℝ, T ≤ |x| → ∀ s ∈ Icc 0 r,
      ‖J (x + s * I)‖ ≤ C * Real.exp (-d * |x|))
    {z : ℂ} (hz : 2 * |z.im| < d) :
    Tendsto (fun x : ℝ => ∫ s : ℝ in 0..r,
      J (x + s * I) * Complex.exp (2 * I * (x + s * I) * z))
      (cocompact ℝ) (𝓝 0) := by
  have hrate : 0 < d - 2 * |z.im| := by linarith
  let A := C * Real.exp (2 * r * |z.re|)
  have habs : Tendsto (fun x : ℝ => |x|) (cocompact ℝ) atTop := by
    convert (tendsto_norm_cocompact_atTop (E := ℝ)) using 1
  have hh : Tendsto (fun x : ℝ => A * Real.exp (-(d - 2 * |z.im|) * |x|))
      (cocompact ℝ) (𝓝 0) := by
    have hdecay := Real.tendsto_exp_atBot.comp
      (habs.const_mul_atTop_of_neg (by linarith : -(d - 2 * |z.im|) < 0))
    simpa only [Function.comp_apply, mul_zero] using hdecay.const_mul A
  have hfar : ∀ᶠ x : ℝ in cocompact ℝ, T ≤ |x| :=
    habs.eventually (eventually_ge_atTop T)
  apply tendsto_integral_vertical_of_norm_le
    (fun w => J w * Complex.exp (2 * I * w * z)) 0 r
    (fun x => A * Real.exp (-(d - 2 * |z.im|) * |x|)) hh
  filter_upwards [hfar] with x hx
  intro s hs
  have hs' : s ∈ Icc 0 r := by simpa only [uIcc_of_le hr.le] using hs
  exact norm_fourier_vertical_le J hbound hx hs'
private lemma fourier_integral_shift_of_uniform_exp_decay
    (J : ℂ → ℂ) {r C d T : ℝ} (hr : 0 < r)
    (hJ : DifferentiableOn ℂ J {w : ℂ | 0 ≤ w.im ∧ w.im ≤ r})
    (hbound : ∀ x : ℝ, T ≤ |x| → ∀ s ∈ Icc 0 r,
      ‖J (x + s * I)‖ ≤ C * Real.exp (-d * |x|))
    {z : ℂ} (hz : 2 * |z.im| < d) :
    (∫ u : ℝ, J u * Complex.exp (2 * I * u * z)) =
      ∫ u : ℝ, J (u + r * I) * Complex.exp (2 * I * (u + r * I) * z) := by
  have hs₀ : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr.le⟩
  have hsr : r ∈ Icc 0 r := ⟨hr.le, le_rfl⟩
  have hg : DifferentiableOn ℂ (fun w => J w * Complex.exp (2 * I * w * z))
      {w : ℂ | 0 ≤ w.im ∧ w.im ≤ r} := hJ.mul (by fun_prop)
  have h₀ : Integrable (fun u : ℝ =>
      J (u + (0 : ℝ) * I) * Complex.exp (2 * I * (u + (0 : ℝ) * I) * z)) :=
    integrable_fourier_horizontal_of_uniform_exp_decay J hJ hbound hs₀ hz
  have hR : Integrable (fun u : ℝ =>
      J (u + r * I) * Complex.exp (2 * I * (u + r * I) * z)) :=
    integrable_fourier_horizontal_of_uniform_exp_decay J hJ hbound hsr hz
  have hshift := integral_horizontal_eq_of_integrable
    (fun w => J w * Complex.exp (2 * I * w * z)) 0 r hr.le hg
    (tendsto_fourier_vertical J hr hbound hz) h₀ hR
  simpa using hshift
theorem integral_mul_sin_eq_exp_mul_integral_of_odd
    (J : ℂ → ℂ) {r C d T : ℝ} (hr : 0 < r)
    (hJ : DifferentiableOn ℂ J {w : ℂ | 0 ≤ w.im ∧ w.im ≤ r})
    (hodd : ∀ w : ℂ, J (-w) = -J w)
    (hbound : ∀ x : ℝ, T ≤ |x| → ∀ s ∈ Icc 0 r,
      ‖J (x + s * I)‖ ≤ C * Real.exp (-d * |x|))
    {z : ℂ} (hz : 2 * |z.im| < d) :
    2 * I * (∫ u in Ioi (0 : ℝ), J u * Complex.sin (2 * u * z)) =
      Complex.exp (-2 * r * z) *
        ∫ u : ℝ, J (u + r * I) * Complex.exp (2 * I * u * z) := by
  have hs₀ : (0 : ℝ) ∈ Icc 0 r := ⟨le_rfl, hr.le⟩
  have hJ₀ : Continuous (fun u : ℝ => J u) := by
    simpa using continuous_horizontal_of_differentiableOn_strip hJ hs₀
  have hexp (u : ℝ) : Complex.exp (2 * I * (u + r * I) * z) =
      Complex.exp (-2 * r * z) * Complex.exp (2 * I * u * z) := by
    rw [← Complex.exp_add]
    congr 1
    ring_nf
    simp
    ring
  calc
    2 * I * (∫ u in Ioi (0 : ℝ), J u * Complex.sin (2 * u * z)) =
        ∫ u : ℝ, J u * Complex.exp (2 * I * u * z) :=
      integral_mul_sin_eq_integral_of_odd J hJ₀ hodd
        (fun x hx => by simpa using hbound x hx 0 hs₀) hz
    _ = ∫ u : ℝ, J (u + r * I) * Complex.exp (2 * I * (u + r * I) * z) :=
      fourier_integral_shift_of_uniform_exp_decay J hr hJ hbound hz
    _ = Complex.exp (-2 * r * z) *
        ∫ u : ℝ, J (u + r * I) * Complex.exp (2 * I * u * z) := by
      simp_rw [hexp]
      rw [← integral_const_mul]
      congr 1
      funext u
      ring
private lemma norm_shifted_fourier_integrand_le
    (J : ℂ → ℂ) (r c : ℝ) {W : ℝ → ℝ}
    (hW : ∀ u : ℝ, ‖J (u + r * I)‖ * Real.exp (2 * c * |u|) ≤ W u)
    {z : ℂ} (hz : |z.im| ≤ c) (u : ℝ) :
    ‖J (u + r * I) * Complex.exp (2 * I * u * z)‖ ≤ W u := by
  have he : Real.exp (2 * |z.im| * |u|) ≤ Real.exp (2 * c * |u|) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hz (by norm_num)) (abs_nonneg u))
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left ((norm_exp_fourier_real_le u z).trans he)
    (norm_nonneg _)).trans (hW u)
theorem norm_integral_mul_sin_le_of_integrable_majorant
    (J : ℂ → ℂ) (r c : ℝ) (W : ℝ → ℝ) (hWint : Integrable W)
    (hW : ∀ u : ℝ, ‖J (u + r * I)‖ * Real.exp (2 * c * |u|) ≤ W u)
    {z : ℂ} (hz : |z.im| ≤ c)
    (hidentity : 2 * I * (∫ u in Ioi (0 : ℝ), J u * Complex.sin (2 * u * z)) =
      Complex.exp (-2 * r * z) *
        ∫ u : ℝ, J (u + r * I) * Complex.exp (2 * I * u * z)) :
      ‖∫ u in Ioi (0 : ℝ), J u * Complex.sin (2 * u * z)‖ ≤
        (∫ u : ℝ, W u) / 2 * Real.exp (-2 * r * z.re) := by
  have hInt : ‖∫ u : ℝ, J (u + r * I) * Complex.exp (2 * I * u * z)‖ ≤
      ∫ u : ℝ, W u :=
    norm_integral_le_of_norm_le hWint
      (Eventually.of_forall (norm_shifted_fourier_integrand_le J r c hW hz))
  have hnorm : 2 * ‖∫ u in Ioi (0 : ℝ), J u * Complex.sin (2 * u * z)‖ =
      Real.exp (-2 * r * z.re) *
        ‖∫ u : ℝ, J (u + r * I) * Complex.exp (2 * I * u * z)‖ := by
    have h := congrArg norm hidentity
    simpa [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.mul_im] using h
  calc
    ‖∫ u in Ioi (0 : ℝ), J u * Complex.sin (2 * u * z)‖ =
        (Real.exp (-2 * r * z.re) *
          ‖∫ u : ℝ, J (u + r * I) * Complex.exp (2 * I * u * z)‖) / 2 := by
      linarith [hnorm]
    _ ≤ (Real.exp (-2 * r * z.re) * ∫ u : ℝ, W u) / 2 := by
      gcongr
    _ = (∫ u : ℝ, W u) / 2 * Real.exp (-2 * r * z.re) := by ring
end SIC
end
end

section
noncomputable section
open Complex MeasureTheory Set
namespace SIC
noncomputable def hyperbolicGammaLogIntegrand (a₁ a₂ : ℝ) (z : ℂ) (y : ℝ) : ℂ :=
  (Complex.sin (2 * y * z) / (2 * Complex.sinh (a₁ * y) * Complex.sinh (a₂ * y)) -
    z / (a₁ * a₂ * y)) / y
noncomputable def hyperbolicGammaLog (a₁ a₂ : ℝ) (z : ℂ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), hyperbolicGammaLogIntegrand a₁ a₂ z y
private lemma hyperbolicGammaLogIntegrand_mul (a₁ a₂ : ℝ) (z : ℂ) {c : ℝ}
    (hc : 0 < c) (y : ℝ) :
    hyperbolicGammaLogIntegrand (c * a₁) (c * a₂) (c * z) y =
      c * hyperbolicGammaLogIntegrand a₁ a₂ z (c * y) := by
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  unfold hyperbolicGammaLogIntegrand
  push_cast
  rw [show 2 * (y : ℂ) * ((c : ℂ) * z) = 2 * ((c : ℂ) * y) * z by ring,
    show (c : ℂ) * a₁ * y = (a₁ : ℂ) * ((c : ℂ) * y) by ring,
    show (c : ℂ) * a₂ * y = (a₂ : ℂ) * ((c : ℂ) * y) by ring]
  by_cases hy : y = 0
  · subst y; simp
  have hyC : (y : ℂ) ≠ 0 := by exact_mod_cast hy
  field_simp [hcC, hyC]
theorem hyperbolicGammaLog_mul (a₁ a₂ : ℝ) (z : ℂ) {c : ℝ} (hc : 0 < c) :
    hyperbolicGammaLog (c * a₁) (c * a₂) (c * z) = hyperbolicGammaLog a₁ a₂ z := by
  unfold hyperbolicGammaLog
  calc
    _ = ∫ y in Ioi (0 : ℝ), (c : ℂ) * hyperbolicGammaLogIntegrand a₁ a₂ z (c * y) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro y _
      exact hyperbolicGammaLogIntegrand_mul a₁ a₂ z hc y
    _ = (c : ℂ) * ∫ y in Ioi (0 : ℝ), hyperbolicGammaLogIntegrand a₁ a₂ z (c * y) :=
      integral_const_mul _ _
    _ = _ := by
      rw [integral_comp_mul_left_Ioi (hyperbolicGammaLogIntegrand a₁ a₂ z) 0 hc]
      simp [hc.ne']
theorem mul_I_div_two_doubleSineComplexKernel_eq (τ w : ℂ) (t : ℝ) :
    I / 2 * doubleSineComplexKernel ((τ + 1) / 2 + I * w) τ t =
      (Complex.sin (2 * t * w) /
          (2 * Complex.sinh (τ * t) * Complex.sinh t) - w / (τ * t)) / t := by
  unfold doubleSineComplexKernel
  have harg :
      ((τ + 1 - 2 * ((τ + 1) / 2 + I * w)) * (t : ℂ)) =
        -((2 * (t : ℂ) * w) * I) := by ring
  rw [harg, Complex.sinh_neg, Complex.sinh_mul_I]
  field_simp
  ring_nf
  simp [I_sq]
private lemma logIntegrand_eq_doubleSineComplexKernel
    (τ : ℝ) (w : ℂ) (t : ℝ) :
    hyperbolicGammaLogIntegrand τ 1 w t =
      I / 2 * doubleSineComplexKernel ((τ + 1) / 2 + I * w) τ t := by
  simpa [hyperbolicGammaLogIntegrand] using
    (mul_I_div_two_doubleSineComplexKernel_eq (τ : ℂ) w t).symm
theorem hyperbolicGammaLog_eq_doubleSineComplexLogIntegral (τ : ℝ) (w : ℂ) :
    hyperbolicGammaLog τ 1 w =
      I / 2 * doubleSineComplexLogIntegral ((τ + 1) / 2 + I * w) τ := by
  unfold hyperbolicGammaLog doubleSineComplexLogIntegral
  simp_rw [logIntegrand_eq_doubleSineComplexKernel]
  exact integral_const_mul _ _
private lemma hyperbolicGammaLog_mem_doubleSineChamber {a₁ a₂ : ℝ} (h₂ : 0 < a₂)
    {z : ℂ} (hz : |z.im| < (a₁ + a₂) / 2) :
    0 < ((((a₁ / a₂ : ℝ) : ℂ) + 1) / 2 + I * (z / a₂)).re ∧
      ((((a₁ / a₂ : ℝ) : ℂ) + 1) / 2 + I * (z / a₂)).re < a₁ / a₂ + 1 := by
  have hmid : (a₁ / a₂ + 1) / 2 = ((a₁ + a₂) / 2) / a₂ := by
    field_simp [h₂.ne']
  have hsum : a₁ / a₂ + 1 = (a₁ + a₂) / a₂ := by
    field_simp [h₂.ne']
  have hRe :
      ((((a₁ / a₂ : ℝ) : ℂ) + 1) / 2 + I * (z / a₂)).re =
        ((a₁ + a₂) / 2 - z.im) / a₂ := by
    simp only [Complex.add_re, Complex.div_ofNat_re, Complex.ofReal_re,
      Complex.I_mul_re, Complex.div_ofReal_im, Complex.one_re]
    rw [hmid, sub_div]
    ring
  rw [hRe, hsum]
  obtain ⟨hzLower, hzUpper⟩ := abs_lt.mp hz
  constructor
  · exact div_pos (sub_pos.mpr hzUpper) h₂
  · apply div_lt_div_of_pos_right _ h₂
    linarith
private lemma integrableOn_logIntegrand_normalized {a₁ a₂ : ℝ}
    (h₁ : 0 < a₁) (h₂ : 0 < a₂) {z : ℂ} (hz : |z.im| < (a₁ + a₂) / 2) :
    IntegrableOn (hyperbolicGammaLogIntegrand (a₁ / a₂) 1 (z / a₂)) (Ioi 0) := by
  have hτ : 0 < a₁ / a₂ := div_pos h₁ h₂
  have hchamber := hyperbolicGammaLog_mem_doubleSineChamber h₂ hz
  have hkernel : IntegrableOn
      (doubleSineComplexKernel
        ((((a₁ / a₂ : ℝ) : ℂ) + 1) / 2 + I * (z / a₂)) ((a₁ / a₂ : ℝ) : ℂ))
      (Ioi 0) := by
    apply doubleSineComplexKernel_integrableOn
    · simpa using hτ
    · exact hchamber.1
    · simpa using hchamber.2
  change Integrable (hyperbolicGammaLogIntegrand (a₁ / a₂) 1 (z / a₂))
    (volume.restrict (Ioi 0))
  convert hkernel.const_mul (I / 2) using 1
  funext y
  exact logIntegrand_eq_doubleSineComplexKernel _ _ _
theorem integrableOn_hyperbolicGammaLogIntegrand {a₁ a₂ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂)
    {z : ℂ} (hz : |z.im| < (a₁ + a₂) / 2) :
    IntegrableOn (hyperbolicGammaLogIntegrand a₁ a₂ z) (Ioi 0) := by
  have hcomp : IntegrableOn
      (fun y => hyperbolicGammaLogIntegrand (a₁ / a₂) 1 (z / a₂) (a₂ * y))
      (Ioi 0) := by
    exact (integrableOn_Ioi_comp_mul_left_iff _ 0 h₂).2
      (by simpa using integrableOn_logIntegrand_normalized h₁ h₂ hz)
  have hscaled : IntegrableOn
      (fun y => (a₂ : ℂ) *
        hyperbolicGammaLogIntegrand (a₁ / a₂) 1 (z / a₂) (a₂ * y)) (Ioi 0) :=
    hcomp.const_mul (a₂ : ℂ)
  have hpoint (y : ℝ) :
      hyperbolicGammaLogIntegrand a₁ a₂ z y =
        (a₂ : ℂ) * hyperbolicGammaLogIntegrand (a₁ / a₂) 1 (z / a₂) (a₂ * y) := by
    convert hyperbolicGammaLogIntegrand_mul (a₁ / a₂) 1 (z / a₂) h₂ y using 1
    field_simp [h₂.ne']
  convert hscaled using 1
  funext y
  exact hpoint y
theorem differentiableOn_hyperbolicGammaLog {a₁ a₂ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) :
    DifferentiableOn ℂ (hyperbolicGammaLog a₁ a₂) {z : ℂ | |z.im| < (a₁ + a₂) / 2} := by
  have hτ : 0 < a₁ / a₂ := div_pos h₁ h₂
  have hformula (z : ℂ) :
      hyperbolicGammaLog a₁ a₂ z = I / 2 *
        doubleSineComplexLogIntegral
          ((((a₁ / a₂ : ℝ) : ℂ) + 1) / 2 + I * (z / a₂))
          ((a₁ / a₂ : ℝ) : ℂ) := by
    have hscale := hyperbolicGammaLog_mul (a₁ / a₂) 1 (z / a₂) h₂
    have hscale' : hyperbolicGammaLog a₁ a₂ z =
        hyperbolicGammaLog (a₁ / a₂) 1 (z / a₂) := by
      have hp1 : a₂ * (a₁ / a₂) = a₁ := by field_simp [h₂.ne']
      have hpz : (a₂ : ℂ) * (z / a₂) = z := by field_simp [h₂.ne']
      simpa [hp1, hpz] using hscale
    rw [hscale', hyperbolicGammaLog_eq_doubleSineComplexLogIntegral]
  have hcomp := (differentiableOn_doubleSineComplexLogIntegral
    ((a₁ / a₂ : ℝ) : ℂ) (by simpa using hτ)).comp
    (s := {z : ℂ | |z.im| < (a₁ + a₂) / 2})
    (f := fun z : ℂ => (((a₁ / a₂ : ℝ) : ℂ) + 1) / 2 + I * (z / a₂))
    (by fun_prop)
    (by
      intro z hz
      exact hyperbolicGammaLog_mem_doubleSineChamber h₂ hz)
  convert hcomp.const_mul (I / 2) using 1
  funext z
  exact hformula z
theorem shintaniDoubleSineGamma_eq_exp_hyperbolicGammaLog (z : ℂ) (τ : ℝ) (hτ : 0 < τ)
    (hz : 0 < z.re) (hzUpper : z.re < τ + 1) :
    shintaniDoubleSineGamma z τ =
      Complex.exp (I * hyperbolicGammaLog τ 1 (-I * (z - (τ + 1) / 2))) := by
  rw [shintaniDoubleSineGamma_eq_integral_ofReal z τ hτ hz hzUpper,
    hyperbolicGammaLog_eq_doubleSineComplexLogIntegral]
  unfold doubleSineComplexIntegral
  have harg : (τ + 1) / 2 + I * (-I * (z - (τ + 1) / 2)) = z := by
    ring_nf
    simp [I_sq]
  rw [harg]
  ring_nf
  simp [I_sq]
  ring_nf
noncomputable def hyperbolicGammaLogRemainder (a₁ a₂ : ℝ) (z : ℂ) : ℂ :=
  hyperbolicGammaLog a₁ a₂ z + Real.pi * z ^ 2 / (2 * a₁ * a₂) +
    Real.pi / 24 * (a₁ / a₂ + a₂ / a₁)
noncomputable def doubleSineComplexLogRemainder (z τ : ℂ) : ℂ :=
  I / 2 * doubleSineComplexLogIntegral ((τ + 1) / 2 + I * z) τ +
    Real.pi * z ^ 2 / (2 * τ) + Real.pi / 24 * (τ + τ⁻¹)
theorem hyperbolicGammaLogRemainder_self (a : ℝ) (z : ℂ) (ha : a ≠ 0) :
    hyperbolicGammaLogRemainder a a z =
      hyperbolicGammaLog a a z + Real.pi * z ^ 2 / (2 * (a : ℂ) ^ 2) +
        Real.pi / 12 := by
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  unfold hyperbolicGammaLogRemainder
  field_simp [ha0]
  ring
end SIC
end
end

section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace SIC
noncomputable def complexComparisonKernel (a₁ a₂ : ℂ) (a b : ℝ) (α β : ℂ)
    (y : ℂ) : ℂ :=
  1 / (2 * y) *
    (a₁ * a₂ / (Complex.sinh (a₁ * y) * Complex.sinh (a₂ * y)) -
      α * (a : ℂ) ^ 2 / Complex.sinh (a * y) ^ 2 -
      β * (b : ℂ) ^ 2 / Complex.sinh (b * y) ^ 2)
theorem complexComparisonKernel_neg (a₁ a₂ : ℂ) (a b : ℝ) (α β y : ℂ) :
    complexComparisonKernel a₁ a₂ a b α β (-y) =
      -complexComparisonKernel a₁ a₂ a b α β y := by
  simp [complexComparisonKernel, mul_neg, sinh_neg, neg_mul]
private lemma exists_analytic_complex_sinh_remainder :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ ∀ w : ℂ,
      Complex.sinh w = w + w ^ 3 / 6 + w ^ 5 * R w := by
  obtain ⟨R, hRa, hR⟩ :=
    (Complex.analyticAt_sinh (x := 0)).exists_eq_sum_add_pow_mul 5
  refine ⟨R, hRa, ?_⟩
  intro w
  simpa [Finset.sum_range_succ, Nat.factorial,
    Complex.iteratedDeriv_even_sinh, Complex.iteratedDeriv_odd_sinh] using hR w
private def sinhQuadraticCoeff (c : ℂ) : ℂ := c ^ 2 / 6
private def complexComparisonQ (R : ℂ → ℂ) (c y : ℂ) : ℂ :=
  c ^ 4 * R (c * y)
private def complexComparisonS (R : ℂ → ℂ) (c y : ℂ) : ℂ :=
  1 + sinhQuadraticCoeff c * y ^ 2 + complexComparisonQ R c y * y ^ 4
private def complexComparisonPairQuadraticCoeff (p q : ℂ) : ℂ :=
  sinhQuadraticCoeff p + sinhQuadraticCoeff q
private def complexComparisonPairRemainder (R : ℂ → ℂ) (p q y : ℂ) : ℂ :=
  complexComparisonQ R p y + complexComparisonQ R q y +
    sinhQuadraticCoeff p * sinhQuadraticCoeff q +
    y ^ 2 * (sinhQuadraticCoeff p * complexComparisonQ R q y +
      sinhQuadraticCoeff q * complexComparisonQ R p y) +
    y ^ 4 * (complexComparisonQ R p y * complexComparisonQ R q y)
private def complexComparisonFourRemainder (R : ℂ → ℂ)
    (p q r s y : ℂ) : ℂ :=
  let B₁ := complexComparisonPairQuadraticCoeff p q
  let B₂ := complexComparisonPairQuadraticCoeff r s
  let P₁ := complexComparisonPairRemainder R p q y
  let P₂ := complexComparisonPairRemainder R r s y
  P₁ + P₂ + B₁ * B₂ + y ^ 2 * (B₁ * P₂ + B₂ * P₁) + y ^ 4 * (P₁ * P₂)
private def complexComparisonRemainder (R : ℂ → ℂ) (a₁ a₂ : ℂ) (a b : ℝ)
    (α β y : ℂ) : ℂ :=
  complexComparisonFourRemainder R a a b b y -
    α * complexComparisonFourRemainder R a₁ a₂ b b y -
    β * complexComparisonFourRemainder R a₁ a₂ a a y
private lemma sinh_eq_mul_complexComparisonS (R : ℂ → ℂ)
    (hR : ∀ w : ℂ, Complex.sinh w = w + w ^ 3 / 6 + w ^ 5 * R w)
    (c y : ℂ) : Complex.sinh (c * y) = (c * y) * complexComparisonS R c y := by
  dsimp [complexComparisonS, complexComparisonQ, sinhQuadraticCoeff]
  rw [hR (c * y)]
  ring
private lemma complexComparisonS_mul (R : ℂ → ℂ) (p q y : ℂ) :
    complexComparisonS R p y * complexComparisonS R q y =
      1 + complexComparisonPairQuadraticCoeff p q * y ^ 2 +
        complexComparisonPairRemainder R p q y * y ^ 4 := by
  simp only [complexComparisonS, complexComparisonPairQuadraticCoeff,
    complexComparisonPairRemainder]
  ring
private lemma complexComparisonS_mul_four (R : ℂ → ℂ) (p q r s y : ℂ) :
    complexComparisonS R p y * complexComparisonS R q y *
        (complexComparisonS R r y * complexComparisonS R s y) =
      1 + (complexComparisonPairQuadraticCoeff p q +
        complexComparisonPairQuadraticCoeff r s) * y ^ 2 +
        complexComparisonFourRemainder R p q r s y * y ^ 4 := by
  rw [complexComparisonS_mul, complexComparisonS_mul]
  simp only [complexComparisonFourRemainder]
  ring
private lemma complexComparisonPairQuadraticCoeff_cancel {a₁ a₂ α β : ℂ} {a b : ℝ}
    (hsum : α + β = 1)
    (hquad : α * (a : ℂ) ^ 2 + β * (b : ℂ) ^ 2 = (a₁ ^ 2 + a₂ ^ 2) / 2) :
    complexComparisonPairQuadraticCoeff a a + complexComparisonPairQuadraticCoeff b b -
        α * (complexComparisonPairQuadraticCoeff a₁ a₂ +
          complexComparisonPairQuadraticCoeff b b) -
        β * (complexComparisonPairQuadraticCoeff a₁ a₂ +
          complexComparisonPairQuadraticCoeff a a) = 0 := by
  simp only [complexComparisonPairQuadraticCoeff, sinhQuadraticCoeff]
  linear_combination (1 / 3 : ℂ) * hquad -
    ((2 * (a : ℂ) ^ 2 + 2 * (b : ℂ) ^ 2 + a₁ ^ 2 + a₂ ^ 2) / 6) * hsum
private lemma complex_comparison_common_numerator {a₁ a₂ α β y : ℂ} {a b : ℝ}
    (R : ℂ → ℂ) (hsum : α + β = 1)
    (hquad : α * (a : ℂ) ^ 2 + β * (b : ℂ) ^ 2 = (a₁ ^ 2 + a₂ ^ 2) / 2) :
    (complexComparisonS R a y ^ 2 * complexComparisonS R b y ^ 2 -
      α * (complexComparisonS R a₁ y * complexComparisonS R a₂ y *
        complexComparisonS R b y ^ 2) -
      β * (complexComparisonS R a₁ y * complexComparisonS R a₂ y *
        complexComparisonS R a y ^ 2)) =
      y ^ 4 * complexComparisonRemainder R a₁ a₂ a b α β y := by
  have hA := complexComparisonS_mul_four R a a b b y
  have hB := complexComparisonS_mul_four R a₁ a₂ b b y
  have hC := complexComparisonS_mul_four R a₁ a₂ a a y
  have hcancel := complexComparisonPairQuadraticCoeff_cancel hsum hquad
  rw [show complexComparisonS R a y ^ 2 * complexComparisonS R b y ^ 2 =
      complexComparisonS R a y * complexComparisonS R a y *
        (complexComparisonS R b y * complexComparisonS R b y) by ring,
    hA]
  rw [show complexComparisonS R a₁ y * complexComparisonS R a₂ y *
      complexComparisonS R b y ^ 2 =
        complexComparisonS R a₁ y * complexComparisonS R a₂ y *
          (complexComparisonS R b y * complexComparisonS R b y) by ring,
    hB]
  rw [show complexComparisonS R a₁ y * complexComparisonS R a₂ y *
      complexComparisonS R a y ^ 2 =
        complexComparisonS R a₁ y * complexComparisonS R a₂ y *
          (complexComparisonS R a y * complexComparisonS R a y) by ring,
    hC]
  dsimp [complexComparisonRemainder]
  have hconst : 1 - α - β = 0 := by linear_combination -hsum
  linear_combination hconst + y ^ 2 * hcancel
private lemma analyticAt_complexComparisonQ (R : ℂ → ℂ) (hR : AnalyticAt ℂ R 0) (c : ℂ) :
    AnalyticAt ℂ (complexComparisonQ R c) 0 := by
  have hlin : AnalyticAt ℂ (fun y : ℂ => c * y) 0 := by fun_prop
  have hcomp : AnalyticAt ℂ (fun y : ℂ => R (c * y)) 0 := by
    have hRc : AnalyticAt ℂ R (c * (0 : ℂ)) := by simpa using hR
    simpa [Function.comp_def] using hRc.comp (f := fun y : ℂ => c * y) hlin
  exact analyticAt_const.mul hcomp
private lemma analyticAt_complexComparisonS (R : ℂ → ℂ) (hR : AnalyticAt ℂ R 0) (c : ℂ) :
    AnalyticAt ℂ (complexComparisonS R c) 0 := by
  unfold complexComparisonS
  exact (analyticAt_const.add (analyticAt_const.mul (by fun_prop))).add
    ((analyticAt_complexComparisonQ R hR c).mul (by fun_prop))
private lemma analyticAt_complexComparisonPairRemainder (R : ℂ → ℂ)
    (hR : AnalyticAt ℂ R 0) (p q : ℂ) :
    AnalyticAt ℂ (complexComparisonPairRemainder R p q) 0 := by
  have hp := analyticAt_complexComparisonQ R hR p
  have hq := analyticAt_complexComparisonQ R hR q
  unfold complexComparisonPairRemainder
  fun_prop
private lemma analyticAt_complexComparisonFourRemainder (R : ℂ → ℂ)
    (hR : AnalyticAt ℂ R 0) (p q r s : ℂ) :
    AnalyticAt ℂ (complexComparisonFourRemainder R p q r s) 0 := by
  have h₁ := analyticAt_complexComparisonPairRemainder R hR p q
  have h₂ := analyticAt_complexComparisonPairRemainder R hR r s
  unfold complexComparisonFourRemainder
  exact (((h₁.add h₂).add (analyticAt_const.mul analyticAt_const)).add
    ((by fun_prop : AnalyticAt ℂ (fun y : ℂ => y ^ 2) 0).mul
      ((analyticAt_const.mul h₂).add (analyticAt_const.mul h₁)))).add
        ((by fun_prop : AnalyticAt ℂ (fun y : ℂ => y ^ 4) 0).mul (h₁.mul h₂))
private lemma analyticAt_complexComparisonRemainder (R : ℂ → ℂ)
    (hR : AnalyticAt ℂ R 0) (a₁ a₂ : ℂ) (a b : ℝ) (α β : ℂ) :
    AnalyticAt ℂ (complexComparisonRemainder R a₁ a₂ a b α β) 0 := by
  have h₀ := analyticAt_complexComparisonFourRemainder R hR (a : ℂ) a b b
  have h₁ := analyticAt_complexComparisonFourRemainder R hR a₁ a₂ b b
  have h₂ := analyticAt_complexComparisonFourRemainder R hR a₁ a₂ a a
  exact (h₀.sub ((analyticAt_const (v := α)).mul h₁)).sub
    ((analyticAt_const (v := β)).mul h₂)
private lemma kernel_eventuallyEq_model
    {a₁ a₂ α β : ℂ} {a b : ℝ} (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (R : ℂ → ℂ) (hR : AnalyticAt ℂ R 0)
    (hTaylor : ∀ w : ℂ, Complex.sinh w = w + w ^ 3 / 6 + w ^ 5 * R w)
    (hsum : α + β = 1)
    (hquad : α * (a : ℂ) ^ 2 + β * (b : ℂ) ^ 2 = (a₁ ^ 2 + a₂ ^ 2) / 2) :
    complexComparisonKernel a₁ a₂ a b α β =ᶠ[𝓝 (0 : ℂ)]
      fun y => y * complexComparisonRemainder R a₁ a₂ a b α β y /
        (2 * complexComparisonS R a₁ y * complexComparisonS R a₂ y *
          complexComparisonS R a y ^ 2 * complexComparisonS R b y ^ 2) := by
  have hS (c : ℂ) := analyticAt_complexComparisonS R hR c
  have hS0 (c : ℂ) : complexComparisonS R c 0 = 1 := by simp [complexComparisonS]
  filter_upwards [(hS a₁).continuousAt.eventually_ne
      (show complexComparisonS R a₁ 0 ≠ 0 by simp [hS0]),
    (hS a₂).continuousAt.eventually_ne
      (show complexComparisonS R a₂ 0 ≠ 0 by simp [hS0]),
    (hS a).continuousAt.eventually_ne
      (show complexComparisonS R a 0 ≠ 0 by simp [hS0]),
    (hS b).continuousAt.eventually_ne
      (show complexComparisonS R b 0 ≠ 0 by simp [hS0])]
      with y hs₁ hs₂ hsa hsb
  by_cases hy : y = 0
  · subst y
    simp [complexComparisonKernel]
  · have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha
    have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
    rw [complexComparisonKernel,
      sinh_eq_mul_complexComparisonS R hTaylor a₁ y,
      sinh_eq_mul_complexComparisonS R hTaylor a₂ y,
      sinh_eq_mul_complexComparisonS R hTaylor a y,
      sinh_eq_mul_complexComparisonS R hTaylor b y]
    field_simp
    have hcommon := complex_comparison_common_numerator (y := y) R hsum hquad
    linear_combination hcommon
theorem analyticAt_complexComparisonKernel_zero
    {a₁ a₂ α β : ℂ} {a b : ℝ} (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hsum : α + β = 1)
    (hquad : α * (a : ℂ) ^ 2 + β * (b : ℂ) ^ 2 = (a₁ ^ 2 + a₂ ^ 2) / 2) :
    AnalyticAt ℂ (complexComparisonKernel a₁ a₂ a b α β) 0 := by
  obtain ⟨R, hR, hTaylor⟩ := exists_analytic_complex_sinh_remainder
  have hnum : AnalyticAt ℂ
      (fun y => y * complexComparisonRemainder R a₁ a₂ a b α β y) 0 :=
    analyticAt_id.mul (analyticAt_complexComparisonRemainder R hR a₁ a₂ a b α β)
  have hden : AnalyticAt ℂ (fun y =>
      (2 : ℂ) * complexComparisonS R a₁ y * complexComparisonS R a₂ y *
        complexComparisonS R a y ^ 2 * complexComparisonS R b y ^ 2) 0 := by
    have hS (c : ℂ) := analyticAt_complexComparisonS R hR c
    fun_prop
  have hden0 : (2 : ℂ) * complexComparisonS R a₁ 0 * complexComparisonS R a₂ 0 *
      complexComparisonS R a 0 ^ 2 * complexComparisonS R b 0 ^ 2 ≠ 0 := by
    simp [complexComparisonS]
  have hmodel := hnum.div hden hden0
  exact hmodel.congr (kernel_eventuallyEq_model
    h₁ h₂ ha hb R hR hTaylor hsum hquad).symm
theorem continuousAt_complexComparisonKernel_zero
    {a₁ a₂ α β : ℂ} {a b : ℝ} (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hsum : α + β = 1)
    (hquad : α * (a : ℂ) ^ 2 + β * (b : ℂ) ^ 2 = (a₁ ^ 2 + a₂ ^ 2) / 2) :
    ContinuousAt (complexComparisonKernel a₁ a₂ a b α β) 0 :=
  (analyticAt_complexComparisonKernel_zero
    h₁ h₂ ha hb hsum hquad).continuousAt
theorem doubleSineComplexKernel_comparison
    {τ z α β : ℂ} {a b t : ℝ} (hτ : 0 < τ.re) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (hsum : α + β = 1) :
    τ * (I / 2 * doubleSineComplexKernel ((τ + 1) / 2 + I * z) τ t) =
      α * (a : ℂ) ^ 2 * hyperbolicGammaLogIntegrand a a z t +
        β * (b : ℂ) ^ 2 * hyperbolicGammaLogIntegrand b b z t +
          complexComparisonKernel τ 1 a b α β t *
            Complex.sin (2 * t * z) := by
  rw [mul_I_div_two_doubleSineComplexKernel_eq]
  have hτs : Complex.sinh (τ * t) ≠ 0 :=
    sinh_mul_ofReal_ne_zero_of_re_pos τ hτ ht
  have has : Complex.sinh ((a : ℂ) * t) ≠ 0 :=
    sinh_mul_ofReal_ne_zero_of_re_pos a (by simpa using ha) ht
  have hbs : Complex.sinh ((b : ℂ) * t) ≠ 0 :=
    sinh_mul_ofReal_ne_zero_of_re_pos b (by simpa using hb) ht
  have hts : Complex.sinh (t : ℂ) ≠ 0 := sinh_ofReal_ne_zero ht.ne'
  have hτ0 : τ ≠ 0 := fun h => by simpa [h] using hτ.ne'
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  unfold hyperbolicGammaLogIntegrand complexComparisonKernel
  field_simp
  have hβ : β = 1 - α := by linear_combination hsum
  rw [hβ]
  ring
private lemma complex_comparison_sine_integrand_eq
    {τ z α β : ℂ} {a b t : ℝ} (hτ : 0 < τ.re) (ha : 0 < a) (hb : 0 < b)
    (ht : 0 < t) (hsum : α + β = 1) :
    complexComparisonKernel τ 1 a b α β t * Complex.sin (2 * t * z) =
      τ * (I / 2 * doubleSineComplexKernel ((τ + 1) / 2 + I * z) τ t) -
        α * (a : ℂ) ^ 2 * hyperbolicGammaLogIntegrand a a z t -
          β * (b : ℂ) ^ 2 * hyperbolicGammaLogIntegrand b b z t := by
  have hpoint := doubleSineComplexKernel_comparison
    (τ := τ) (z := z) (α := α) (β := β) hτ ha hb ht hsum
  linear_combination -hpoint
noncomputable def complexComparisonIntegral
    (τ : ℂ) (a b : ℝ) (α β z : ℂ) : ℂ :=
  ∫ t in Ioi (0 : ℝ),
    complexComparisonKernel τ 1 a b α β t * Complex.sin (2 * t * z)
private lemma complex_comparison_mem_double_sine_chamber {τ z : ℂ}
    (hz : |z.im| < (τ.re + 1) / 2) :
    0 < (((τ + 1) / 2 + I * z).re) ∧
      (((τ + 1) / 2 + I * z).re) < τ.re + 1 := by
  obtain ⟨hzLower, hzUpper⟩ := abs_lt.mp hz
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.one_re, Complex.I_mul_re]
  constructor <;> linarith
private lemma integral_sub_sub_on_Ioi {f g h : ℝ → ℂ}
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (hh : IntegrableOn h (Ioi 0)) :
    (∫ t in Ioi (0 : ℝ), f t - g t - h t) =
      (∫ t in Ioi (0 : ℝ), f t) - (∫ t in Ioi (0 : ℝ), g t) -
        ∫ t in Ioi (0 : ℝ), h t := by
  change (∫ t in Ioi (0 : ℝ), (f - g - h) t) = _
  calc
    _ = (∫ t in Ioi (0 : ℝ), (f - g) t) - ∫ t in Ioi (0 : ℝ), h t :=
      integral_sub (hf.sub hg) hh
    _ = _ := by
      congr 1
      exact integral_sub hf hg
private lemma complexComparisonIntegral_eq_sub
    {τ z α β : ℂ} {a b : ℝ} (hτ : 0 < τ.re)
    (hzτ : |z.im| < (τ.re + 1) / 2) (hza : |z.im| < a) (hzb : |z.im| < b)
    (hsum : α + β = 1) :
    complexComparisonIntegral τ a b α β z =
      τ * (I / 2 * doubleSineComplexLogIntegral ((τ + 1) / 2 + I * z) τ) -
        α * (a : ℂ) ^ 2 * hyperbolicGammaLog a a z -
          β * (b : ℂ) ^ 2 * hyperbolicGammaLog b b z := by
  have ha : 0 < a := (abs_nonneg z.im).trans_lt hza
  have hb : 0 < b := (abs_nonneg z.im).trans_lt hzb
  have hchamber := complex_comparison_mem_double_sine_chamber hzτ
  have hK := doubleSineComplexKernel_integrableOn
    ((τ + 1) / 2 + I * z) τ hτ hchamber.1 hchamber.2
  have hGa := integrableOn_hyperbolicGammaLogIntegrand ha ha (by simpa using hza)
  have hGb := integrableOn_hyperbolicGammaLogIntegrand hb hb (by simpa using hzb)
  unfold complexComparisonIntegral doubleSineComplexLogIntegral hyperbolicGammaLog
  calc
    _ = ∫ t in Ioi (0 : ℝ),
        (τ * (I / 2 * doubleSineComplexKernel ((τ + 1) / 2 + I * z) τ t) -
          α * (a : ℂ) ^ 2 * hyperbolicGammaLogIntegrand a a z t -
            β * (b : ℂ) ^ 2 * hyperbolicGammaLogIntegrand b b z t) :=
      setIntegral_congr_fun measurableSet_Ioi (fun _ ht =>
        complex_comparison_sine_integrand_eq hτ ha hb ht hsum)
    _ = (∫ t in Ioi (0 : ℝ),
          τ * (I / 2 * doubleSineComplexKernel ((τ + 1) / 2 + I * z) τ t)) -
        (∫ t in Ioi (0 : ℝ),
          α * (a : ℂ) ^ 2 * hyperbolicGammaLogIntegrand a a z t) -
        ∫ t in Ioi (0 : ℝ),
          β * (b : ℂ) ^ 2 * hyperbolicGammaLogIntegrand b b z t :=
      integral_sub_sub_on_Ioi ((hK.const_mul (I / 2)).const_mul τ)
        (hGa.const_mul (α * (a : ℂ) ^ 2)) (hGb.const_mul (β * (b : ℂ) ^ 2))
    _ = _ := by
      rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
theorem doubleSineComplexLogIntegral_comparison
    {τ z α β : ℂ} {a b : ℝ} (hτ : 0 < τ.re)
    (hzτ : |z.im| < (τ.re + 1) / 2) (hza : |z.im| < a) (hzb : |z.im| < b)
    (hsum : α + β = 1) :
    τ * (I / 2 * doubleSineComplexLogIntegral ((τ + 1) / 2 + I * z) τ) =
      α * (a : ℂ) ^ 2 * hyperbolicGammaLog a a z +
        β * (b : ℂ) ^ 2 * hyperbolicGammaLog b b z +
          complexComparisonIntegral τ a b α β z := by
  have hD := complexComparisonIntegral_eq_sub
    hτ hzτ hza hzb hsum
  linear_combination -hD
private lemma weighted_mul_div_two_mul_self {v u c : ℂ} (hc : c ≠ 0) :
    v * c * (u / (2 * c)) = v * (u / 2) := by
  field_simp
theorem doubleSineComplexLogRemainder_comparison
    {τ z α β : ℂ} {a b : ℝ} (hτ : 0 < τ.re)
    (hzτ : |z.im| < (τ.re + 1) / 2) (hza : |z.im| < a) (hzb : |z.im| < b)
    (hsum : α + β = 1)
    (hquad : α * (a : ℂ) ^ 2 + β * (b : ℂ) ^ 2 = (τ ^ 2 + 1) / 2) :
    τ * doubleSineComplexLogRemainder z τ =
      α * (a : ℂ) ^ 2 * hyperbolicGammaLogRemainder a a z +
        β * (b : ℂ) ^ 2 * hyperbolicGammaLogRemainder b b z +
        complexComparisonIntegral τ a b α β z := by
  have ha : 0 < a := (abs_nonneg z.im).trans_lt hza
  have hb : 0 < b := (abs_nonneg z.im).trans_lt hzb
  have hcomparison := doubleSineComplexLogIntegral_comparison
    hτ hzτ hza hzb hsum
  have hτ0 : τ ≠ 0 := fun h => by simpa [h] using hτ.ne'
  have ha0 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have hτquad :
      τ * (Real.pi * z ^ 2 / (2 * τ)) = Real.pi * z ^ 2 / 2 := by
    simpa using weighted_mul_div_two_mul_self (v := 1) (u := Real.pi * z ^ 2) hτ0
  have hτconst :
      τ * (Real.pi / 24 * (τ + τ⁻¹)) = Real.pi / 24 * (τ ^ 2 + 1) := by
    field_simp [hτ0]
  rw [hyperbolicGammaLogRemainder_self a z ha.ne',
    hyperbolicGammaLogRemainder_self b z hb.ne']
  unfold doubleSineComplexLogRemainder
  rw [mul_add, mul_add, hτquad, hτconst]
  simp only [mul_add]
  rw [weighted_mul_div_two_mul_self (v := α) (pow_ne_zero 2 ha0),
    weighted_mul_div_two_mul_self (v := β) (pow_ne_zero 2 hb0)]
  rw [hcomparison]
  linear_combination
    -(Real.pi * z ^ 2 / 2) * hsum - (Real.pi / 12) * hquad
theorem differentiableOn_complexComparisonKernel
    {a₁ a₂ α β : ℂ} {a b : ℝ} (h₁ : a₁ ≠ 0) (h₂ : a₂ ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hsum : α + β = 1)
    (hquad : α * (a : ℂ) ^ 2 + β * (b : ℂ) ^ 2 = (a₁ ^ 2 + a₂ ^ 2) / 2)
    {s : Set ℂ}
    (hz₁ : ∀ y ∈ s, y ≠ 0 → Complex.sinh (a₁ * y) ≠ 0)
    (hz₂ : ∀ y ∈ s, y ≠ 0 → Complex.sinh (a₂ * y) ≠ 0)
    (hza : ∀ y ∈ s, y ≠ 0 → Complex.sinh (a * y) ≠ 0)
    (hzb : ∀ y ∈ s, y ≠ 0 → Complex.sinh (b * y) ≠ 0) :
    DifferentiableOn ℂ (complexComparisonKernel a₁ a₂ a b α β) s := by
  intro y hy
  by_cases hy0 : y = 0
  · subst y
    exact (analyticAt_complexComparisonKernel_zero
      h₁ h₂ ha hb hsum hquad).differentiableAt.differentiableWithinAt
  · have htwo : (2 : ℂ) * y ≠ 0 := mul_ne_zero (by norm_num) hy0
    have hprod : Complex.sinh (a₁ * y) * Complex.sinh (a₂ * y) ≠ 0 :=
      mul_ne_zero (hz₁ y hy hy0) (hz₂ y hy hy0)
    have hpa : Complex.sinh (a * y) ^ 2 ≠ 0 := pow_ne_zero _ (hza y hy hy0)
    have hpb : Complex.sinh (b * y) ^ 2 ≠ 0 := pow_ne_zero _ (hzb y hy hy0)
    apply DifferentiableAt.differentiableWithinAt
    unfold complexComparisonKernel
    fun_prop (disch := assumption)
private lemma sinh_real_mul_ne_zero_of_abs_im_lt {c r : ℝ} (hc : 0 < c)
    (hrc : r < Real.pi / c) {y : ℂ} (hy : |y.im| < r) (hy0 : y ≠ 0) :
    Complex.sinh ((c : ℂ) * y) ≠ 0 := by
  apply sinh_mul_ne_zero_of_abs_im_mul_normSq_lt (by simpa using hc) hy0
  have hrc' : r * c < Real.pi := (lt_div_iff₀ hc).mp hrc
  have him : |y.im| * c < Real.pi :=
    (mul_lt_mul_of_pos_right hy hc).trans hrc'
  have himc := mul_lt_mul_of_pos_right him hc
  simpa [Complex.normSq_apply, mul_assoc] using himc
theorem eventually_differentiableOn_complexComparisonKernel
    {τ₀ r a b : ℝ} (hτ₀ : 0 < τ₀) (ha : 0 < a) (hb : 0 < b)
    (hrτ : r < Real.pi / τ₀) (hrOne : r < Real.pi)
    (hra : r < Real.pi / a) (hrb : r < Real.pi / b) :
    ∀ᶠ τ : ℂ in 𝓝 (τ₀ : ℂ),
      ∀ α β : ℂ, α + β = 1 →
        α * (a : ℂ) ^ 2 + β * (b : ℂ) ^ 2 = (τ ^ 2 + 1) / 2 →
          DifferentiableOn ℂ
            (complexComparisonKernel τ 1 a b α β)
            {y : ℂ | |y.im| < r} := by
  have hτzero := eventually_sinh_mul_ne_zero_of_abs_im_le hτ₀ hrτ
  have hτpos : ∀ᶠ τ : ℂ in 𝓝 (τ₀ : ℂ), 0 < τ.re :=
    continuousAt_const.eventually_lt Complex.continuous_re.continuousAt (by simpa using hτ₀)
  filter_upwards [hτzero, hτpos] with τ hzero hpos
  intro α β hsum hquad
  apply differentiableOn_complexComparisonKernel
    (fun h => by simpa [h] using hpos.ne') (by norm_num) ha.ne' hb.ne'
    hsum (by simpa using hquad)
  · intro y hy hy0
    exact hzero y hy0 hy.le
  · intro y hy hy0
    exact sinh_real_mul_ne_zero_of_abs_im_lt (c := 1) (by norm_num)
      (by simpa using hrOne) hy hy0
  · intro y hy hy0
    exact sinh_real_mul_ne_zero_of_abs_im_lt ha hra hy hy0
  · intro y hy hy0
    exact sinh_real_mul_ne_zero_of_abs_im_lt hb hrb hy hy0
end SIC
end
end

section
noncomputable section
open Complex Filter MeasureTheory Set
open scoped Topology
namespace SIC
noncomputable def hyperbolicComparisonPeriod (a₁ a₂ : ℝ) : ℝ :=
  Real.sqrt ((a₁ ^ 2 + a₂ ^ 2) / 2)
theorem sq_hyperbolicComparisonPeriod (a₁ a₂ : ℝ) :
    hyperbolicComparisonPeriod a₁ a₂ ^ 2 = (a₁ ^ 2 + a₂ ^ 2) / 2 := by
  unfold hyperbolicComparisonPeriod
  exact Real.sq_sqrt (by positivity)
theorem hyperbolicComparisonPeriod_pos {a₁ a₂ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) :
    0 < hyperbolicComparisonPeriod a₁ a₂ := by
  unfold hyperbolicComparisonPeriod
  apply Real.sqrt_pos.2
  positivity
theorem add_div_two_le_hyperbolicComparisonPeriod (a₁ a₂ : ℝ) :
    (a₁ + a₂) / 2 ≤ hyperbolicComparisonPeriod a₁ a₂ := by
  unfold hyperbolicComparisonPeriod
  by_cases h : 0 ≤ (a₁ + a₂) / 2
  · rw [Real.le_sqrt h (by positivity)]
    nlinarith [sq_nonneg (a₁ - a₂)]
  · exact (le_of_lt (lt_of_not_ge h)).trans (Real.sqrt_nonneg _)
theorem hyperbolicComparisonPeriod_le_max {a₁ a₂ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) :
    hyperbolicComparisonPeriod a₁ a₂ ≤ max a₁ a₂ := by
  unfold hyperbolicComparisonPeriod
  rw [Real.sqrt_le_iff]
  constructor
  · exact le_trans h₁.le (le_max_left _ _)
  · have hmax₁ : a₁ ≤ max a₁ a₂ := le_max_left _ _
    have hmax₂ : a₂ ≤ max a₁ a₂ := le_max_right _ _
    nlinarith [sq_nonneg (max a₁ a₂ - a₁), sq_nonneg (max a₁ a₂ - a₂),
      mul_nonneg h₁.le (sub_nonneg.mpr hmax₁),
      mul_nonneg h₂.le (sub_nonneg.mpr hmax₂)]
noncomputable def hyperbolicComparisonKernel (a₁ a₂ : ℝ) (y : ℂ) : ℂ :=
  1 / (2 * y) * (a₁ * a₂ / (Complex.sinh (a₁ * y) * Complex.sinh (a₂ * y)) -
    (hyperbolicComparisonPeriod a₁ a₂ : ℂ) ^ 2 /
      Complex.sinh (hyperbolicComparisonPeriod a₁ a₂ * y) ^ 2)
theorem hyperbolicComparisonKernel_neg (a₁ a₂ : ℝ) (y : ℂ) :
    hyperbolicComparisonKernel a₁ a₂ (-y) = -hyperbolicComparisonKernel a₁ a₂ y := by
  simp [hyperbolicComparisonKernel, mul_neg, sinh_neg, neg_mul]
private lemma sinh_ne_zero_of_strip {b M : ℝ} (hb : 0 < b) (hbM : b ≤ M)
    {y : ℂ} (hy : |y.im| < Real.pi / M) (hy0 : y ≠ 0) :
    Complex.sinh (b * y) ≠ 0 := by
  apply sinh_mul_ne_zero_of_abs_im_mul_normSq_lt (by simpa using hb) hy0
  have hM : 0 < M := hb.trans_le hbM
  have hMim : M * |y.im| < Real.pi := by
    simpa [mul_comm] using (lt_div_iff₀ hM).mp hy
  have hbim : b * |y.im| < Real.pi :=
    (mul_le_mul_of_nonneg_right hbM (abs_nonneg _)).trans_lt hMim
  have := mul_lt_mul_of_pos_left hbim hb
  simpa [Complex.normSq_apply, mul_assoc, mul_comm, mul_left_comm] using this
private lemma continuousAt_hyperbolicComparisonKernel_zero {a₁ a₂ : ℝ}
    (h₁ : 0 < a₁) (h₂ : 0 < a₂) :
    ContinuousAt (hyperbolicComparisonKernel a₁ a₂) 0 := by
  let a := hyperbolicComparisonPeriod a₁ a₂
  have ha : 0 < a := hyperbolicComparisonPeriod_pos h₁ h₂
  have hquad : (1 : ℂ) * (a : ℂ) ^ 2 + 0 * (a : ℂ) ^ 2 =
      ((a₁ : ℂ) ^ 2 + (a₂ : ℂ) ^ 2) / 2 := by
    rw [one_mul, zero_mul, add_zero]
    exact_mod_cast sq_hyperbolicComparisonPeriod a₁ a₂
  have h := continuousAt_complexComparisonKernel_zero
    (by exact_mod_cast h₁.ne') (by exact_mod_cast h₂.ne') ha.ne' ha.ne'
    (by norm_num) hquad
  have hfun :
      complexComparisonKernel (a₁ : ℂ) (a₂ : ℂ) a a 1 0 =
        hyperbolicComparisonKernel a₁ a₂ := by
    funext y
    simp [a, complexComparisonKernel, hyperbolicComparisonKernel]
  rw [hfun] at h
  exact h
theorem differentiableOn_hyperbolicComparisonKernel {a₁ a₂ : ℝ} (h₁ : 0 < a₁)
    (h₂ : 0 < a₂) :
    DifferentiableOn ℂ (hyperbolicComparisonKernel a₁ a₂)
      {y : ℂ | |y.im| < Real.pi / max a₁ a₂} := by
  have hM : 0 < max a₁ a₂ := h₁.trans_le (le_max_left _ _)
  have hs : {y : ℂ | |y.im| < Real.pi / max a₁ a₂} ∈ 𝓝 (0 : ℂ) := by
    have hopen : IsOpen {y : ℂ | |y.im| < Real.pi / max a₁ a₂} := by
      exact isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
    apply hopen.mem_nhds
    simp [div_pos Real.pi_pos hM]
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).mp
  constructor
  · intro y hy
    have hy0 : y ≠ 0 := by simpa using hy.2
    have hystrip : |y.im| < Real.pi / max a₁ a₂ := hy.1
    have h₁ne : Complex.sinh (a₁ * y) ≠ 0 :=
      sinh_ne_zero_of_strip h₁ (le_max_left _ _) hystrip hy0
    have h₂ne : Complex.sinh (a₂ * y) ≠ 0 :=
      sinh_ne_zero_of_strip h₂ (le_max_right _ _) hystrip hy0
    have hane : Complex.sinh (hyperbolicComparisonPeriod a₁ a₂ * y) ≠ 0 :=
      sinh_ne_zero_of_strip (hyperbolicComparisonPeriod_pos h₁ h₂)
        (hyperbolicComparisonPeriod_le_max h₁ h₂) hystrip hy0
    have htwo : (2 : ℂ) * y ≠ 0 := mul_ne_zero (by norm_num) hy0
    have hprod : Complex.sinh (a₁ * y) * Complex.sinh (a₂ * y) ≠ 0 :=
      mul_ne_zero h₁ne h₂ne
    have hsq : Complex.sinh (hyperbolicComparisonPeriod a₁ a₂ * y) ^ 2 ≠ 0 :=
      pow_ne_zero _ hane
    apply DifferentiableAt.differentiableWithinAt
    unfold hyperbolicComparisonKernel
    fun_prop (disch := assumption)
  · exact continuousAt_hyperbolicComparisonKernel_zero h₁ h₂
private lemma one_sub_exp_neg_two_pos {b : ℝ} (hb : 0 < b) :
    0 < 1 - Real.exp (-2 * b) := by
  have : -2 * b < 0 := by linarith
  exact sub_pos.mpr (Real.exp_lt_one_iff.mpr this)
private def comparisonExpConstant (b : ℝ) : ℝ := 2 / (1 - Real.exp (-2 * b))
private lemma comparisonExpConstant_pos {b : ℝ} (hb : 0 < b) :
    0 < comparisonExpConstant b :=
  div_pos (by norm_num) (one_sub_exp_neg_two_pos hb)
private lemma norm_inv_sinh_le_exp {a : ℝ} (ha : 0 < a) {y : ℂ}
    (hy : 1 ≤ |y.re|) :
    ‖(Complex.sinh (a * y))⁻¹‖ ≤
      comparisonExpConstant a * Real.exp (-a * |y.re|) := by
  have habs : |(a * y).re| = a * |y.re| := by
    simp [Complex.mul_re, abs_mul, abs_of_pos ha]
  have hbound : a ≤ |(a * y).re| := by
    rw [habs]
    calc
      a = a * 1 := by ring
      _ ≤ a * |y.re| := mul_le_mul_of_nonneg_left hy ha.le
  simpa only [comparisonExpConstant, habs, neg_mul] using
    (norm_inv_sinh_le_exp_of_abs_re (w := a * y) (d := a) ha hbound)
private lemma norm_comparisonKernel_prefactor_le {y : ℂ} (hy : 1 ≤ |y.re|) :
    ‖(1 : ℂ) / (2 * y)‖ ≤ 1 := by
  have hnormy : 1 ≤ ‖y‖ := hy.trans (Complex.abs_re_le_norm y)
  rw [norm_div, norm_one, norm_mul]
  norm_num at *
  have hinv : ‖y‖⁻¹ ≤ 1 := by
    simpa [one_div] using
      (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1) hnormy)
  nlinarith
private lemma norm_comparisonKernel_mixed_le {a₁ a₂ : ℝ}
    (h₁ : 0 < a₁) (h₂ : 0 < a₂) {y : ℂ} (hy : 1 ≤ |y.re|) :
    ‖(a₁ * a₂ : ℂ) / (Complex.sinh (a₁ * y) * Complex.sinh (a₂ * y))‖ ≤
      (a₁ * a₂ * comparisonExpConstant a₁ * comparisonExpConstant a₂) *
        Real.exp (-(a₁ + a₂) * |y.re|) := by
  have hsin₁ := norm_inv_sinh_le_exp h₁ hy
  have hsin₂ := norm_inv_sinh_le_exp h₂ hy
  have hK₁ : 0 ≤ comparisonExpConstant a₁ := (comparisonExpConstant_pos h₁).le
  calc
    _ = (a₁ * a₂) * ‖(Complex.sinh (a₁ * y))⁻¹‖ *
        ‖(Complex.sinh (a₂ * y))⁻¹‖ := by
          simp [div_eq_mul_inv, mul_inv_rev, Complex.norm_real,
            abs_of_pos h₁, abs_of_pos h₂]
          ring
    _ ≤ (a₁ * a₂) * (comparisonExpConstant a₁ * Real.exp (-a₁ * |y.re|)) *
        (comparisonExpConstant a₂ * Real.exp (-a₂ * |y.re|)) := by gcongr
    _ = _ := by
      rw [show -(a₁ + a₂) * |y.re| = -a₁ * |y.re| + -a₂ * |y.re| by ring,
        Real.exp_add]
      ring
private lemma norm_comparisonKernel_equal_le {a₁ a₂ : ℝ}
    (h₁ : 0 < a₁) (h₂ : 0 < a₂) {y : ℂ} (hy : 1 ≤ |y.re|) :
    let a := hyperbolicComparisonPeriod a₁ a₂
    ‖(a : ℂ) ^ 2 / Complex.sinh (a * y) ^ 2‖ ≤
      (a ^ 2 * comparisonExpConstant a ^ 2) *
        Real.exp (-(a₁ + a₂) * |y.re|) := by
  dsimp only
  let a := hyperbolicComparisonPeriod a₁ a₂
  have ha : 0 < a := hyperbolicComparisonPeriod_pos h₁ h₂
  have hsum : a₁ + a₂ ≤ 2 * a := by
    have := add_div_two_le_hyperbolicComparisonPeriod a₁ a₂
    dsimp [a]
    linarith
  have hsina := norm_inv_sinh_le_exp ha hy
  calc
    _ = a ^ 2 * ‖(Complex.sinh (a * y))⁻¹‖ ^ 2 := by
      simp [a, div_eq_mul_inv, norm_pow, Complex.norm_real]
    _ ≤ a ^ 2 * (comparisonExpConstant a * Real.exp (-a * |y.re|)) ^ 2 := by gcongr
    _ = (a ^ 2 * comparisonExpConstant a ^ 2) * Real.exp (-(2 * a) * |y.re|) := by
      rw [show -(2 * a) * |y.re| = -a * |y.re| + -a * |y.re| by ring, Real.exp_add]
      ring
    _ ≤ (a ^ 2 * comparisonExpConstant a ^ 2) *
        Real.exp (-(a₁ + a₂) * |y.re|) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hsum) (abs_nonneg y.re)]
theorem norm_hyperbolicComparisonKernel_le {a₁ a₂ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) :
    ∃ C : ℝ, ∀ y : ℂ, 1 ≤ |y.re| →
      ‖hyperbolicComparisonKernel a₁ a₂ y‖ ≤ C * Real.exp (-(a₁ + a₂) * |y.re|) := by
  let a := hyperbolicComparisonPeriod a₁ a₂
  refine ⟨a₁ * a₂ * comparisonExpConstant a₁ * comparisonExpConstant a₂ +
    a ^ 2 * comparisonExpConstant a ^ 2, ?_⟩
  intro y hy
  have hfirst := norm_comparisonKernel_mixed_le h₁ h₂ hy
  have hsecond := norm_comparisonKernel_equal_le h₁ h₂ hy
  calc
    ‖hyperbolicComparisonKernel a₁ a₂ y‖ ≤
        ‖(a₁ * a₂ : ℂ) / (Complex.sinh (a₁ * y) * Complex.sinh (a₂ * y))‖ +
          ‖(a : ℂ) ^ 2 / Complex.sinh (a * y) ^ 2‖ := by
      unfold hyperbolicComparisonKernel
      rw [norm_mul]
      calc
        _ ≤ 1 * ‖(a₁ * a₂ : ℂ) /
            (Complex.sinh (a₁ * y) * Complex.sinh (a₂ * y)) -
              (a : ℂ) ^ 2 / Complex.sinh (a * y) ^ 2‖ := by
            gcongr
            exact norm_comparisonKernel_prefactor_le hy
        _ ≤ _ := by simpa only [one_mul] using (norm_sub_le _ _)
    _ ≤ (a₁ * a₂ * comparisonExpConstant a₁ * comparisonExpConstant a₂) *
          Real.exp (-(a₁ + a₂) * |y.re|) +
        (a ^ 2 * comparisonExpConstant a ^ 2) *
          Real.exp (-(a₁ + a₂) * |y.re|) := add_le_add hfirst hsecond
    _ = _ := by ring
noncomputable def hyperbolicComparisonIntegral (a₁ a₂ : ℝ) (z : ℂ) : ℂ :=
  ∫ y in Ioi (0 : ℝ), hyperbolicComparisonKernel a₁ a₂ y * Complex.sin (2 * y * z)
private lemma comparison_integrand_eq {a₁ a₂ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂)
    (z : ℂ) {y : ℝ} (hy : 0 < y) :
    hyperbolicComparisonKernel a₁ a₂ y * Complex.sin (2 * y * z) =
      (a₁ * a₂ : ℂ) * hyperbolicGammaLogIntegrand a₁ a₂ z y -
        (hyperbolicComparisonPeriod a₁ a₂ : ℂ) ^ 2 *
          hyperbolicGammaLogIntegrand (hyperbolicComparisonPeriod a₁ a₂)
            (hyperbolicComparisonPeriod a₁ a₂) z y := by
  have ha : 0 < hyperbolicComparisonPeriod a₁ a₂ :=
    hyperbolicComparisonPeriod_pos h₁ h₂
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have h₁0 : (a₁ : ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
  have h₂0 : (a₂ : ℂ) ≠ 0 := by exact_mod_cast h₂.ne'
  have ha0 : (hyperbolicComparisonPeriod a₁ a₂ : ℂ) ≠ 0 := by
    exact_mod_cast ha.ne'
  have hs₁ : Complex.sinh ((a₁ : ℂ) * y) ≠ 0 := by
    simpa [← Complex.ofReal_mul] using
      sinh_ofReal_ne_zero (mul_ne_zero h₁.ne' hy.ne')
  have hs₂ : Complex.sinh ((a₂ : ℂ) * y) ≠ 0 := by
    simpa [← Complex.ofReal_mul] using
      sinh_ofReal_ne_zero (mul_ne_zero h₂.ne' hy.ne')
  have hsa : Complex.sinh ((hyperbolicComparisonPeriod a₁ a₂ : ℂ) * y) ≠ 0 := by
    simpa [← Complex.ofReal_mul] using
      sinh_ofReal_ne_zero (mul_ne_zero ha.ne' hy.ne')
  unfold hyperbolicComparisonKernel hyperbolicGammaLogIntegrand
  field_simp
  ring
theorem hyperbolicGammaLog_comparison {a₁ a₂ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) {z : ℂ}
    (hz : |z.im| < (a₁ + a₂) / 2) :
    a₁ * a₂ * hyperbolicGammaLog a₁ a₂ z =
      (hyperbolicComparisonPeriod a₁ a₂ : ℂ) ^ 2 *
          hyperbolicGammaLog (hyperbolicComparisonPeriod a₁ a₂)
            (hyperbolicComparisonPeriod a₁ a₂) z +
        hyperbolicComparisonIntegral a₁ a₂ z := by
  have ha := hyperbolicComparisonPeriod_pos h₁ h₂
  have hz' : |z.im| <
      (hyperbolicComparisonPeriod a₁ a₂ + hyperbolicComparisonPeriod a₁ a₂) / 2 := by
    have hle := add_div_two_le_hyperbolicComparisonPeriod a₁ a₂
    linarith
  have hG := integrableOn_hyperbolicGammaLogIntegrand h₁ h₂ hz
  have hG' := integrableOn_hyperbolicGammaLogIntegrand ha ha hz'
  have hD : hyperbolicComparisonIntegral a₁ a₂ z =
      (a₁ * a₂ : ℂ) * hyperbolicGammaLog a₁ a₂ z -
        (hyperbolicComparisonPeriod a₁ a₂ : ℂ) ^ 2 *
          hyperbolicGammaLog (hyperbolicComparisonPeriod a₁ a₂)
            (hyperbolicComparisonPeriod a₁ a₂) z := by
    unfold hyperbolicComparisonIntegral hyperbolicGammaLog
    rw [show (∫ y in Ioi (0 : ℝ),
        hyperbolicComparisonKernel a₁ a₂ y * Complex.sin (2 * y * z)) =
        ∫ y in Ioi (0 : ℝ),
          (a₁ * a₂ : ℂ) * hyperbolicGammaLogIntegrand a₁ a₂ z y -
            (hyperbolicComparisonPeriod a₁ a₂ : ℂ) ^ 2 *
              hyperbolicGammaLogIntegrand (hyperbolicComparisonPeriod a₁ a₂)
                (hyperbolicComparisonPeriod a₁ a₂) z y from
      setIntegral_congr_fun measurableSet_Ioi (fun y hy =>
        comparison_integrand_eq h₁ h₂ z hy)]
    rw [integral_sub (hG.const_mul _) (hG'.const_mul _), integral_const_mul,
      integral_const_mul]
  linear_combination -hD
private lemma continuous_hyperbolicComparisonKernel_horizontal {a₁ a₂ : ℝ}
    (h₁ : 0 < a₁) (h₂ : 0 < a₂) {s : ℝ}
    (hs : |s| < Real.pi / max a₁ a₂) :
    Continuous (fun u : ℝ => hyperbolicComparisonKernel a₁ a₂ (u + s * I)) := by
  have hopen : IsOpen {y : ℂ | |y.im| < Real.pi / max a₁ a₂} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hline : Continuous (fun u : ℝ => (u : ℂ) + (s : ℂ) * I) := by fun_prop
  have hmem (u : ℝ) : ((u : ℂ) + (s : ℂ) * I) ∈
      {y : ℂ | |y.im| < Real.pi / max a₁ a₂} := by
    simpa [Complex.add_im, Complex.mul_im] using hs
  have hcomp := ContinuousOn.comp_continuous
    (differentiableOn_hyperbolicComparisonKernel h₁ h₂).continuousOn hline hmem
  simpa only [Function.comp_def] using hcomp
private lemma integrable_weighted_hyperbolicComparisonKernel {a₁ a₂ : ℝ}
    (h₁ : 0 < a₁) (h₂ : 0 < a₂) {s c : ℝ}
    (hs : |s| < Real.pi / max a₁ a₂) (hc : 2 * c < a₁ + a₂) :
    Integrable (fun u : ℝ =>
      ‖hyperbolicComparisonKernel a₁ a₂ (u + s * I)‖ * Real.exp (2 * c * |u|)) := by
  obtain ⟨C, hC⟩ := norm_hyperbolicComparisonKernel_le h₁ h₂
  have hcont : Continuous (fun u : ℝ =>
      ‖hyperbolicComparisonKernel a₁ a₂ (u + s * I)‖ * Real.exp (2 * c * |u|)) :=
    (continuous_hyperbolicComparisonKernel_horizontal h₁ h₂ hs).norm.mul (by fun_prop)
  refine integrable_of_continuous_norm_le_mul_exp_neg_abs
    (C := C) (T := 1) hcont (show 0 < a₁ + a₂ - 2 * c by linarith) ?_
  intro u hu
  have hu' : 1 ≤ |(u + s * I : ℂ).re| := by
    simpa [Complex.add_re, Complex.mul_re] using hu
  have hb := hC (u + s * I) hu'
  have hb' := mul_le_mul_of_nonneg_right hb (Real.exp_pos (2 * c * |u|)).le
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
  calc
    ‖hyperbolicComparisonKernel a₁ a₂ (u + s * I)‖ * Real.exp (2 * c * |u|) ≤
        C * Real.exp (-(a₁ + a₂) * |u|) * Real.exp (2 * c * |u|) := by
      simpa [Complex.add_re, Complex.mul_re] using hb'
    _ = C * Real.exp (-(a₁ + a₂ - 2 * c) * |u|) := by
      rw [show -(a₁ + a₂ - 2 * c) * |u| =
          -(a₁ + a₂) * |u| + 2 * c * |u| by ring, Real.exp_add]
      ring
theorem two_mul_I_mul_hyperbolicComparisonIntegral {a₁ a₂ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂)
    {z : ℂ} (hz : |z.im| < (a₁ + a₂) / 2) {r : ℝ} (hr : 0 < r)
    (hrπ : r < Real.pi / max a₁ a₂) :
    2 * I * hyperbolicComparisonIntegral a₁ a₂ z =
      Complex.exp (-2 * r * z) *
        ∫ u : ℝ, hyperbolicComparisonKernel a₁ a₂ (u + r * I) * Complex.exp (2 * I * u * z) := by
  obtain ⟨C, hC⟩ := norm_hyperbolicComparisonKernel_le h₁ h₂
  have hsubset : {w : ℂ | 0 ≤ w.im ∧ w.im ≤ r} ⊆
      {w : ℂ | |w.im| < Real.pi / max a₁ a₂} := by
    intro w hw
    change |w.im| < Real.pi / max a₁ a₂
    rw [abs_of_nonneg hw.1]
    exact hw.2.trans_lt hrπ
  have hJ := (differentiableOn_hyperbolicComparisonKernel h₁ h₂).mono hsubset
  have hbound : ∀ x : ℝ, 1 ≤ |x| → ∀ s ∈ Icc 0 r,
      ‖hyperbolicComparisonKernel a₁ a₂ (x + s * I)‖ ≤
        C * Real.exp (-(a₁ + a₂) * |x|) := by
    intro x hx s _hs
    have hx' : 1 ≤ |(x + s * I : ℂ).re| := by
      simpa [Complex.add_re, Complex.mul_re] using hx
    simpa [Complex.add_re, Complex.mul_re] using hC (x + s * I) hx'
  simpa [hyperbolicComparisonIntegral] using
    integral_mul_sin_eq_exp_mul_integral_of_odd
      (hyperbolicComparisonKernel a₁ a₂) hr hJ
      (hyperbolicComparisonKernel_neg a₁ a₂) hbound
      (show 2 * |z.im| < a₁ + a₂ by linarith)
theorem norm_hyperbolicComparisonIntegral_le {a₁ a₂ : ℝ} (h₁ : 0 < a₁) (h₂ : 0 < a₂) {c : ℝ}
    (hc : c < (a₁ + a₂) / 2) {r : ℝ} (hr : 0 < r) (hrπ : r < Real.pi / max a₁ a₂) :
    ∃ C : ℝ, ∀ z : ℂ, |z.im| ≤ c →
      ‖hyperbolicComparisonIntegral a₁ a₂ z‖ ≤ C * Real.exp (-2 * r * z.re) := by
  have hsr : |r| < Real.pi / max a₁ a₂ := by simpa [abs_of_pos hr] using hrπ
  let W (u : ℝ) : ℝ :=
    ‖hyperbolicComparisonKernel a₁ a₂ (u + r * I)‖ * Real.exp (2 * c * |u|)
  have hW : Integrable W :=
    integrable_weighted_hyperbolicComparisonKernel h₁ h₂ hsr (by linarith)
  refine ⟨(∫ u : ℝ, W u) / 2, ?_⟩
  intro z hz
  have hidentity : 2 * I * (∫ u in Ioi (0 : ℝ),
      hyperbolicComparisonKernel a₁ a₂ u * Complex.sin (2 * u * z)) =
      Complex.exp (-2 * r * z) *
        ∫ u : ℝ, hyperbolicComparisonKernel a₁ a₂ (u + r * I) *
          Complex.exp (2 * I * u * z) := by
    simpa [hyperbolicComparisonIntegral] using
      two_mul_I_mul_hyperbolicComparisonIntegral h₁ h₂ (hz.trans_lt hc) hr hrπ
  simpa [hyperbolicComparisonIntegral, W] using
    norm_integral_mul_sin_le_of_integrable_majorant
      (hyperbolicComparisonKernel a₁ a₂) r c W hW (fun _ => le_rfl) hz hidentity
end SIC
end
end
