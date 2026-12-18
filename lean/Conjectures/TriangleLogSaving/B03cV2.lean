import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Set Filter MeasureTheory
open scoped Topology
noncomputable section

namespace B03cAnalytic

def kern (D : ℝ → ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  (D x : ℂ) * (x : ℂ) ^ (-s-1)

def slope (D : ℝ → ℝ) (s : ℂ) (x : ℝ) : ℂ :=
  kern D s x * (- (Real.log x : ℂ))

def bound (C δ x : ℝ) : ℝ :=
  C * (1 + (δ/4)⁻¹)^2 * x ^ (-1 - δ/2)

theorem bound_integrable (C δ : ℝ) (hδ : 0 < δ) :
    IntegrableOn (bound C δ) (Ici (2 : ℝ)) volume := by
  have h := integrableOn_Ioi_rpow_of_lt (a := -1 - δ/2) (c := 2)
    (by linarith) (by norm_num)
  exact (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi h).const_mul _

theorem log_envelope {C δ x : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hx : 2 ≤ x) :
    C * (1 + Real.log x)^2 * x^(-δ-1) ≤ bound C δ x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hε : 0 < δ/4 := by positivity
  have hpow : 1 ≤ x^(δ/4) := Real.one_le_rpow hx1 hε.le
  have hlog' := Real.log_le_rpow_div hx0.le hε
  have hline : 1 + Real.log x ≤ (1 + (δ/4)⁻¹) * x^(δ/4) := by
    rw [add_mul, one_mul, mul_comm (δ/4)⁻¹, ← div_eq_mul_inv]
    linarith
  calc
    _ ≤ C * ((1 + (δ/4)⁻¹) * x^(δ/4))^2 * x^(-δ-1) := by gcongr
    _ = bound C δ x := by
      unfold bound
      rw [mul_pow, ← Real.rpow_mul_natCast hx0.le]
      rw [← mul_assoc C, mul_assoc (C * _), ← Real.rpow_add hx0]
      congr 2
      ring

theorem kern_meas {D : ℝ → ℝ} (hD : Measurable D) (s : ℂ) :
    AEStronglyMeasurable (kern D s) (volume.restrict (Ici (2 : ℝ))) := by
  refine (Complex.continuous_ofReal.measurable.comp hD).aestronglyMeasurable.mul ?_
  refine (continuousOn_of_forall_continuousAt ?_).aestronglyMeasurable measurableSet_Ici
  intro x hx
  exact Complex.continuousAt_ofReal_cpow_const x _ (Or.inr (show x ≠ 0 by linarith [mem_Ici.mp hx]))

theorem slope_meas {D : ℝ → ℝ} (hD : Measurable D) (s : ℂ) :
    AEStronglyMeasurable (slope D s) (volume.restrict (Ici (2 : ℝ))) :=
  (kern_meas hD s).mul ((Complex.continuous_ofReal.measurable.comp Real.measurable_log).neg.aestronglyMeasurable)

theorem kern_norm (D : ℝ → ℝ) (s : ℂ) {x : ℝ} (hx : 0 < x) :
    ‖kern D s x‖ = |D x| * x ^ (-s.re-1) := by
  simp only [kern, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos hx, Complex.sub_re, Complex.neg_re, Complex.one_re]

theorem kern_bound {D : ℝ → ℝ} {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hD : ∀ x : ℝ, 2 ≤ x → |D x| ≤ C*(1+Real.log x))
    {s : ℂ} (hs : δ ≤ s.re) {x : ℝ} (hx : 2 ≤ x) :
    ‖kern D s x‖ ≤ bound C δ x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hr : x ^ (-s.re-1) ≤ x ^ (-δ-1) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hprod : |D x| ≤ C*(1+Real.log x)^2 :=
    (hD x hx).trans (mul_le_mul_of_nonneg_left (by nlinarith) hC)
  rw [kern_norm D s hx0]
  refine (mul_le_mul hprod hr (by positivity) ?_).trans (log_envelope hC hδ hx)
  positivity

theorem slope_bound {D : ℝ → ℝ} {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hD : ∀ x : ℝ, 2 ≤ x → |D x| ≤ C*(1+Real.log x))
    {s : ℂ} (hs : δ ≤ s.re) {x : ℝ} (hx : 2 ≤ x) :
    ‖slope D s x‖ ≤ bound C δ x := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hr : x ^ (-s.re-1) ≤ x ^ (-δ-1) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hprod : |D x| * Real.log x ≤ C*(1+Real.log x)^2 := by
    refine (mul_le_mul_of_nonneg_right (hD x hx) hlog).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hC
  simp only [slope, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hlog, kern_norm D s hx0]
  rw [mul_right_comm (|D x|)]
  refine (mul_le_mul hprod hr (by positivity) ?_).trans (log_envelope hC hδ hx)
  positivity

theorem kern_integrable {D : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hDm : Measurable D)
    (hD : ∀ x : ℝ, 2 ≤ x → |D x| ≤ C*(1+Real.log x))
    (s : ℂ) (hs : 0 < s.re) : IntegrableOn (kern D s) (Ici (2 : ℝ)) volume := by
  exact (bound_integrable C s.re hs).mono' (kern_meas hDm s)
    ((ae_restrict_mem measurableSet_Ici).mono (fun x hx => kern_bound hC hs hD le_rfl hx))

theorem kern_hasDerivAt (D : ℝ → ℝ) (s : ℂ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun z : ℂ => kern D z x) (slope D s x) s := by
  have hexp : HasDerivAt (fun z : ℂ => -z-1) (-1) s :=
    (hasDerivAt_id s).neg.sub_const 1
  have h := (hexp.const_cpow (c := (x : ℂ)) (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).const_mul
    (D x : ℂ)
  rw [← Complex.ofReal_log hx.le] at h
  simpa only [kern, slope, id_eq, mul_neg, mul_one, mul_assoc] using h

theorem integral_hasDerivAt {D : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hDm : Measurable D)
    (hD : ∀ x : ℝ, 2 ≤ x → |D x| ≤ C*(1+Real.log x))
    (s : ℂ) (hs : 0 < s.re) :
    HasDerivAt (fun z : ℂ => ∫ x in Ici (2 : ℝ), kern D z x)
      (∫ x in Ici (2 : ℝ), slope D s x) s := by
  let δ : ℝ := s.re/2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδs : δ < s.re := by dsimp [δ]; linarith
  let S : Set ℂ := Complex.re ⁻¹' Ioi δ
  have hS : S ∈ 𝓝 s := (isOpen_Ioi.preimage Complex.continuous_re).mem_nhds hδs
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kern D) (F' := slope D) (bound := bound C δ) hS
    (.of_forall (kern_meas hDm)) (kern_integrable hC hDm hD s hs) (slope_meas hDm s)
    ((ae_restrict_mem measurableSet_Ici).mono (fun x hx z hz =>
      slope_bound hC hδ hD (le_of_lt hz) hx))
    (bound_integrable C δ hδ)
    ((ae_restrict_mem measurableSet_Ici).mono (fun x hx z _ =>
      kern_hasDerivAt D z (by linarith [mem_Ici.mp hx])))).2

theorem first_claim (D : ℝ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hDm : Measurable D)
    (hD : ∀ x : ℝ, 2 ≤ x → |D x| ≤ C*(1+Real.log x)) :
    ∀ s : ℂ, 0 < s.re →
      IntegrableOn (fun x : ℝ => (D x : ℂ) * (x : ℂ) ^ (-s-1)) (Ici (2 : ℝ)) volume ∧
      AnalyticAt ℂ (fun z : ℂ => Complex.exp (z * ∫ x in Ici (2 : ℝ),
        (D x : ℂ) * (x : ℂ) ^ (-z-1))) s ∧
      Complex.exp (s * ∫ x in Ici (2 : ℝ), (D x : ℂ) * (x : ℂ) ^ (-s-1)) ≠ 0 := by
  intro s hs
  let R : Set ℂ := Complex.re ⁻¹' Ioi 0
  have hR : R ∈ 𝓝 s := (isOpen_Ioi.preimage Complex.continuous_re).mem_nhds hs
  have hDiff : DifferentiableOn ℂ (fun z : ℂ => Complex.exp
      (z * ∫ x in Ici (2 : ℝ), kern D z x)) R := by
    intro z hz
    have h := ((hasDerivAt_id z).mul (integral_hasDerivAt hC hDm hD z hz)).cexp
    exact h.differentiableAt.differentiableWithinAt
  exact ⟨kern_integrable hC hDm hD s hs, hDiff.analyticAt hR, Complex.exp_ne_zero _⟩

end B03cAnalytic

open Set MeasureTheory Filter
noncomputable section
namespace B03cFinite

def win (X : ℝ) : Set ℝ := Icc 2 X
def cum (m : Measure ℝ) (x : ℝ) : ℝ := (m (win x)).toReal
def tri : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
def kern : ℝ × ℝ → ℝ := tri.indicator (fun p ↦ p.1⁻¹)

theorem tri_measurable : MeasurableSet tri :=
  (isClosed_le continuous_snd continuous_fst).measurableSet

theorem inv_int (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    (∫ x in Icc a b, x⁻¹) = Real.log b - Real.log a := by
  have hb : 0 < b := ha.trans_le hab
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    integral_inv_of_pos ha hb, Real.log_div hb.ne' ha.ne']

theorem inv_integrable (X : ℝ) :
    IntegrableOn (fun x : ℝ ↦ x⁻¹) (win X) volume := by
  refine ContinuousOn.integrableOn_Icc ?_
  exact continuousOn_inv₀.mono (fun x hx ↦
    Set.mem_compl_singleton_iff.mpr (by have h := hx.1; linarith))

theorem integrable_kern (m : Measure ℝ) (X : ℝ) (hm : m (win X) ≠ ⊤) :
    Integrable kern ((volume.restrict (win X)).prod (m.restrict (win X))) := by
  have hvol : volume (win X) ≠ ⊤ := by
    rw [win, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have := isFiniteMeasure_restrict.2 hm
  have := isFiniteMeasure_restrict.2 hvol
  have hmeas : Measurable kern := measurable_fst.inv.indicator tri_measurable
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 ?_
  have hrect : ∀ᵐ p ∂((volume.restrict (win X)).prod (m.restrict (win X))),
      p.1 ∈ win X := (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (win X)) (ν := m.restrict (win X))).ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [hrect] with p hp
  by_cases h : p ∈ tri
  · rw [kern, Set.indicator_of_mem h, Real.norm_eq_abs]
    have hp1 : 1 ≤ p.1 := by have hh := hp.1; linarith
    rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ hp1
  · simp [kern, Set.indicator_of_notMem h]

theorem slice_m (m : Measure ℝ) (X : ℝ) {x : ℝ} (hx : x ∈ win X) :
    (∫ y, kern (x,y) ∂(m.restrict (win X))) = cum m x * x⁻¹ := by
  have e : (fun y : ℝ ↦ kern (x,y)) = (Iic x).indicator (fun _ ↦ x⁻¹) := by
    ext y
    classical
    simp only [kern, indicator_apply, tri, mem_ofPred_eq, mem_Iic]
  have hs : Iic x ∩ win X = win x := by
    ext y
    change (y ≤ x ∧ 2 ≤ y ∧ y ≤ X) ↔ 2 ≤ y ∧ y ≤ x
    exact ⟨fun ⟨h,k,_⟩ ↦ ⟨k,h⟩, fun ⟨k,h⟩ ↦ ⟨h,k,h.trans hx.2⟩⟩
  rw [e, integral_indicator_const _ measurableSet_Iic, measureReal_def,
    Measure.restrict_apply measurableSet_Iic, hs, smul_eq_mul, cum]

theorem slice_vol (X : ℝ) {y : ℝ} (hy : y ∈ win X) :
    (∫ x, kern (x,y) ∂(volume.restrict (win X))) = Real.log X - Real.log y := by
  have e : (fun x : ℝ ↦ kern (x,y)) = (Ici y).indicator (fun x ↦ x⁻¹) := by
    ext x
    classical
    simp only [kern, indicator_apply, tri, mem_ofPred_eq, mem_Ici]
  have hs : Ici y ∩ win X = Icc y X := by
    ext x
    change (y ≤ x ∧ 2 ≤ x ∧ x ≤ X) ↔ y ≤ x ∧ x ≤ X
    exact ⟨fun ⟨h,_,k⟩ ↦ ⟨h,k⟩, fun ⟨h,k⟩ ↦ ⟨h,hy.1.trans h,k⟩⟩
  rw [e, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici, hs]
  exact inv_int y X (by have h := hy.1; linarith) hy.2

theorem moment_id (m : Measure ℝ) (X : ℝ) (hm : m (win X) ≠ ⊤) :
    (∫ x in win X, Real.log x ∂m) =
      cum m X * Real.log X - ∫ x in win X, cum m x * x⁻¹ := by
  have := isFiniteMeasure_restrict.2 hm
  have : IsFiniteMeasure (volume.restrict (win X)) := by
    apply isFiniteMeasure_restrict.2
    rw [win, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hI := integrable_kern m X hm
  have heq :
      (∫ x in win X, cum m x * x⁻¹) = ∫ y in win X, Real.log X - Real.log y ∂m := by
    calc
      _ = ∫ x, ∫ y, kern (x,y) ∂(m.restrict (win X)) ∂(volume.restrict (win X)) :=
        integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono (fun _ hx ↦ (slice_m m X hx).symm))
      _ = ∫ y, ∫ x, kern (x,y) ∂(volume.restrict (win X)) ∂(m.restrict (win X)) :=
        integral_integral_swap (f := fun x y ↦ kern (x,y)) hI
      _ = _ := integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono (fun _ hy ↦ slice_vol X hy))
  have hl : IntegrableOn Real.log (win X) m := by
    refine Integrable.of_bound Real.measurable_log.aestronglyMeasurable (Real.log X) ?_
    refine (ae_restrict_mem measurableSet_Icc).mono (fun x hx ↦ ?_)
    have hx0 : 0 < x := by have h := hx.1; linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by have h := hx.1; linarith))]
    exact Real.log_le_log hx0 hx.2
  rw [heq, integral_sub (integrable_const _) hl, integral_const, measureReal_restrict_apply_univ,
    smul_eq_mul, measureReal_def]
  unfold cum
  ring

theorem weighted_int (m : Measure ℝ) (X : ℝ) (hm : m (win X) ≠ ⊤) :
    IntegrableOn (fun x : ℝ ↦ cum m x * x⁻¹) (win X) volume := by
  have := isFiniteMeasure_restrict.2 hm
  have heq : (fun x ↦ ∫ y, kern (x,y) ∂(m.restrict (win X))) =ᵐ[volume.restrict (win X)]
      fun x ↦ cum m x * x⁻¹ :=
    (ae_restrict_mem measurableSet_Icc).mono (fun _ hx ↦ slice_m m X hx)
  exact (integrable_congr heq).1 (integrable_kern m X hm).integral_prod_left

theorem finite_claim (μ ν : Measure ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x : ℝ, 2 ≤ x → μ (Set.Icc 2 x) ≠ ⊤ ∧ ν (Set.Icc 2 x) ≠ ⊤ ∧
      |(μ (Set.Icc 2 x)).toReal - (ν (Set.Icc 2 x)).toReal| ≤ C*(1+Real.log x)) :
    ∀ X : ℝ, 2 ≤ X →
      |(∫ x in Set.Icc (2:ℝ) X, Real.log x ∂μ) - (∫ x in Set.Icc (2:ℝ) X, Real.log x ∂ν)| ≤
        2*C*(1+Real.log X)*Real.log X := by
  intro X hX
  obtain ⟨hm,hn,hD⟩ := h X hX
  let M := C*(1+Real.log X)
  have hlog : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hM : 0 ≤ M := mul_nonneg hC (by linarith)
  have hb : IntegrableOn (fun x : ℝ ↦ M*x⁻¹) (win X) volume := (inv_integrable X).const_mul M
  have hg : ∀ᵐ x ∂(volume.restrict (win X)),
      ‖cum μ x * x⁻¹ - cum ν x * x⁻¹‖ ≤ M*x⁻¹ := by
    refine (ae_restrict_mem measurableSet_Icc).mono (fun x hx ↦ ?_)
    have hxx : 0 < x := by have h0 := hx.1; linarith
    have hd := (h x hx.1).2.2
    have hmon := Real.log_le_log hxx hx.2
    change |cum μ x - cum ν x| ≤ _ at hd
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hxx.le)]
    exact mul_le_mul_of_nonneg_right (hd.trans (mul_le_mul_of_nonneg_left (by linarith) hC)) (inv_nonneg.mpr hxx.le)
  have hI : |∫ x in win X, cum μ x * x⁻¹ - cum ν x * x⁻¹| ≤ M * Real.log X := by
    have ht := norm_integral_le_of_norm_le hb hg
    rw [Real.norm_eq_abs, integral_const_mul, show (∫ x in win X, x⁻¹) = Real.log X - Real.log 2 from inv_int 2 X (by norm_num) hX] at ht
    exact ht.trans (mul_le_mul_of_nonneg_left (by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]) hM)
  change |(∫ x in win X, Real.log x ∂μ) - (∫ x in win X, Real.log x ∂ν)| ≤ _
  rw [moment_id μ X hm, moment_id ν X hn]
  rw [show (cum μ X*Real.log X-(∫ x in win X, cum μ x*x⁻¹)) -
      (cum ν X*Real.log X-(∫ x in win X, cum ν x*x⁻¹)) = (cum μ X-cum ν X)*Real.log X -
      ((∫ x in win X, cum μ x*x⁻¹) - ∫ x in win X, cum ν x*x⁻¹) by ring]
  rw [← integral_sub (weighted_int μ X hm) (weighted_int ν X hn)]
  have hboundary : |(cum μ X-cum ν X)*Real.log X| ≤ M*Real.log X := by
    rw [abs_mul, abs_of_nonneg hlog]
    exact mul_le_mul_of_nonneg_right hD hlog
  calc
    _ ≤ _ := abs_sub _ _
    _ ≤ M*Real.log X + M*Real.log X := add_le_add hboundary hI
    _ = _ := by dsimp [M]; ring

end B03cFinite

open Set Filter MeasureTheory
noncomputable section

namespace B03cInfinite

def cdf (m : Measure ℝ) (x : ℝ) : ℝ := (m (Icc 2 x)).toReal

def tail (s : ℂ) (x : ℝ) : ℂ := (x : ℂ)^(-s-1)

def power (s : ℂ) (x : ℝ) : ℂ := (x : ℂ)^(-s)

def cone : Set (ℝ × ℝ) := {p | p.1 ≤ p.2}

def kernel (s : ℂ) : ℝ × ℝ → ℂ := cone.indicator (fun p => tail s p.2)

theorem restrict_iic (m : Measure ℝ) (x : ℝ) :
    m.restrict (Ici 2) (Iic x) = m (Icc 2 x) := by
  rw [Measure.restrict_apply measurableSet_Iic]
  congr 1
  ext y
  simp [and_comm]

theorem sigma_restrict (m : Measure ℝ) (hm : ∀ x : ℝ, 2 ≤ x → m (Icc 2 x) ≠ ⊤) :
    SigmaFinite (m.restrict (Ici 2)) := by
  refine ⟨⟨⟨fun n : ℕ => Iic ((n : ℝ)+2), fun _ => trivial, ?_, ?_⟩⟩⟩
  · intro n
    rw [restrict_iic]
    exact lt_top_iff_ne_top.mpr (hm _ (by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]))
  · rw [eq_univ_iff_forall]
    intro x
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact mem_iUnion.mpr ⟨n, mem_Iic.mpr (by linarith)⟩

theorem kernel_meas (s : ℂ) : Measurable (kernel s) := by
  have hpow : Measurable (tail s) := by
    unfold tail
    simp_rw [Complex.cpow_def]
    exact Measurable.ite (measurableSet_singleton (0:ℂ) |>.preimage
      Complex.continuous_ofReal.measurable) measurable_const
      (Complex.measurable_exp.comp ((Complex.measurable_log.comp
        Complex.continuous_ofReal.measurable).mul_const _))
  exact (hpow.comp measurable_snd).indicator (measurableSet_le measurable_fst measurable_snd)

theorem left_eq (s : ℂ) (y : ℝ) :
    (fun x => kernel s (y,x)) = (Ici y).indicator (tail s) := by
  funext x
  rfl

theorem right_eq (s : ℂ) (x : ℝ) :
    (fun y => kernel s (y,x)) = (Iic x).indicator (fun _ => tail s x) := by
  funext y
  rfl

theorem left_integrable (s : ℂ) (hs : 0 < s.re) {y : ℝ} (hy : 2 ≤ y) :
    Integrable (fun x => kernel s (y,x)) (volume.restrict (Ici 2)) := by
  rw [left_eq, integrable_indicator_iff measurableSet_Ici, IntegrableOn,
    Measure.restrict_restrict_of_subset (Ici_subset_Ici.mpr hy)]
  exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
    (integrableOn_Ioi_cpow_of_lt (by simp; linarith : (-s-1).re < -1) (by linarith : 0 < y))

theorem left_norm_integral (s : ℂ) (hs : 0 < s.re) {y : ℝ} (hy : 2 ≤ y) :
    (∫ x, ‖kernel s (y,x)‖ ∂volume.restrict (Ici 2)) = ‖power s y‖ / s.re := by
  have hleft : (fun x => ‖kernel s (y,x)‖) = (Ici y).indicator (fun x => ‖tail s x‖) := by
    funext x
    rw [congrFun (left_eq s y) x]
    by_cases hx : x ∈ Ici y <;> simp [hx]
  rw [hleft, integral_indicator measurableSet_Ici,
    Measure.restrict_restrict_of_subset (Ici_subset_Ici.mpr hy)]
  unfold power tail
  rw [integral_Ici_eq_integral_Ioi, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0 < y)]
  calc
    (∫ x in Ioi y, ‖(x : ℂ) ^ (-s - 1)‖) =
        ∫ x in Ioi y, x ^ (-s.re - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [mem_Ioi.mp hx])]
      simp
    _ = _ := by
      rw [integral_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) (by linarith : 0 < y)]
      simp

theorem left_integral (s : ℂ) (hs : 0 < s.re) {y : ℝ} (hy : 2 ≤ y) :
    (∫ x, kernel s (y,x) ∂volume.restrict (Ici 2)) = power s y / s := by
  rw [left_eq, integral_indicator measurableSet_Ici,
    Measure.restrict_restrict_of_subset (Ici_subset_Ici.mpr hy)]
  unfold power tail
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_cpow_of_lt (by simp; linarith : (-s-1).re < -1) (by linarith : 0 < y)]
  simp

theorem right_integral (m : Measure ℝ) (s : ℂ) (x : ℝ) :
    (∫ y, kernel s (y,x) ∂m.restrict (Ici 2)) = (cdf m x : ℂ) * tail s x := by
  rw [right_eq, integral_indicator measurableSet_Iic, setIntegral_const]
  simp only [cdf, Measure.real, restrict_iic, Complex.real_smul]

theorem infinite_moment (m : Measure ℝ) (hm : ∀ x : ℝ, 2 ≤ x → m (Icc 2 x) ≠ ⊤)
    (s : ℂ) (hs : 0 < s.re) (hpow : IntegrableOn (power s) (Ici 2) m) :
    IntegrableOn (fun x => (cdf m x : ℂ) * tail s x) (Ici 2) volume ∧
    s * (∫ x in Ici (2 : ℝ), (cdf m x : ℂ) * tail s x) = ∫ x in Ici (2 : ℝ), power s x ∂m := by
  let _ : SigmaFinite (m.restrict (Ici 2)) := sigma_restrict m hm
  have hμ := (ae_restrict_mem (μ := m) (s := Ici (2 : ℝ)) measurableSet_Ici)
  have hK : Integrable (kernel s) ((m.restrict (Ici 2)).prod (volume.restrict (Ici 2))) := by
    refine (integrable_prod_iff (kernel_meas s).aestronglyMeasurable).mpr
      ⟨hμ.mono (fun y hy => left_integrable s hs hy), ?_⟩
    exact (hpow.norm.div_const s.re).congr (hμ.mono (fun y hy => (left_norm_integral s hs hy).symm))
  have hright : (fun x => ∫ y, kernel s (y,x) ∂m.restrict (Ici 2)) =
      (fun x => (cdf m x : ℂ) * tail s x) := funext (right_integral m s)
  have hswap : (∫ y, ∫ x, kernel s (y,x) ∂volume.restrict (Ici 2) ∂m.restrict (Ici 2)) =
      ∫ x, ∫ y, kernel s (y,x) ∂m.restrict (Ici 2) ∂volume.restrict (Ici 2) :=
    integral_integral_swap hK
  refine ⟨hright ▸ hK.integral_prod_right, ?_⟩
  rw [← hright, ← hswap, integral_congr_ae (hμ.mono (fun y hy => left_integral s hs hy))]
  rw [integral_div]
  have hsn : s ≠ 0 := by intro h; subst s; simp at hs
  field_simp

theorem exp_ratio (μ ν : Measure ℝ)
    (hμ : ∀ x : ℝ, 2 ≤ x → μ (Icc 2 x) ≠ ⊤)
    (hν : ∀ x : ℝ, 2 ≤ x → ν (Icc 2 x) ≠ ⊤)
    (s : ℂ) (hs : 0 < s.re)
    (hp : IntegrableOn (fun x : ℝ => (x : ℂ)^(-s)) (Ici 2) μ)
    (hq : IntegrableOn (fun x : ℝ => (x : ℂ)^(-s)) (Ici 2) ν) :
    Complex.exp (s * ∫ x in Ici (2 : ℝ),
      (((μ (Icc 2 x)).toReal - (ν (Icc 2 x)).toReal : ℝ) : ℂ) * (x : ℂ)^(-s-1)) =
    Complex.exp (∫ x in Ici (2 : ℝ), (x : ℂ)^(-s) ∂μ) /
      Complex.exp (∫ x in Ici (2 : ℝ), (x : ℂ)^(-s) ∂ν) := by
  obtain ⟨hinμ, hvalμ⟩ := infinite_moment μ hμ s hs hp
  obtain ⟨hinν, hvalν⟩ := infinite_moment ν hν s hs hq
  change Complex.exp (s * ∫ x in Ici (2 : ℝ),
    ((cdf μ x-cdf ν x : ℝ) : ℂ) * tail s x) =
    Complex.exp (∫ x in Ici (2 : ℝ), power s x ∂μ) /
      Complex.exp (∫ x in Ici (2 : ℝ), power s x ∂ν)
  simp_rw [Complex.ofReal_sub, sub_mul]
  rw [integral_sub hinμ hinν, mul_sub, hvalμ, hvalν, Complex.exp_sub]

end B03cInfinite

open Set MeasureTheory

namespace B03cClosing

theorem measureCdf_meas (m : Measure ℝ) :
    Measurable (fun x : ℝ => (m (Set.Icc 2 x)).toReal) := by
  have hm : Monotone (fun x : ℝ => m (Set.Icc 2 x)) := by
    intro a b hab
    exact measure_mono (Set.Icc_subset_Icc_right hab)
  exact hm.measurable.ennreal_toReal

theorem complete : ∀ (μ ν : MeasureTheory.Measure ℝ) (C : ℝ), 0 ≤ C →
  let D : ℝ → ℝ := fun x => (μ (Set.Icc 2 x)).toReal - (ν (Set.Icc 2 x)).toReal
  let I := Set.Ici (2:ℝ)
  let P : ℂ → ℝ → ℂ := fun s x => (x:ℂ) ^ (-s)
  (∀ x : ℝ, 2 ≤ x → μ (Set.Icc 2 x) ≠ ⊤ ∧ ν (Set.Icc 2 x) ≠ ⊤ ∧ |D x| ≤ C*(1+Real.log x)) →
  (∀ s : ℂ, 1 < s.re → MeasureTheory.IntegrableOn (P s) I μ ∧ MeasureTheory.IntegrableOn (P s) I ν) →
  let G : ℂ → ℝ → ℂ := fun s x => (D x:ℂ) * (x:ℂ)^(-s-1)
  let H : ℂ → ℂ := fun s => Complex.exp (s * ∫ x in I, G s x)
  (∀ s : ℂ, 0 < s.re → MeasureTheory.IntegrableOn (G s) I MeasureTheory.volume ∧
    AnalyticAt ℂ H s ∧ H s ≠ 0) ∧
  (∀ s : ℂ, 1 < s.re → H s =
    Complex.exp (∫ x in I, P s x ∂μ) / Complex.exp (∫ x in I, P s x ∂ν)) ∧
  (∀ X : ℝ, 2 ≤ X →
    |(∫ x in Set.Icc (2:ℝ) X, Real.log x ∂μ) - (∫ x in Set.Icc (2:ℝ) X, Real.log x ∂ν)| ≤
      2*C*(1+Real.log X)*Real.log X) := by
  intro μ ν C hC
  dsimp only
  intro h hP
  let D : ℝ → ℝ := fun x => (μ (Set.Icc 2 x)).toReal - (ν (Set.Icc 2 x)).toReal
  have hDm : Measurable D := (measureCdf_meas μ).sub (measureCdf_meas ν)
  refine ⟨B03cAnalytic.first_claim D C hC hDm (fun x hx => (h x hx).2.2), ?_, ?_⟩
  · intro s hs
    obtain ⟨hPμ,hPν⟩ := hP s hs
    exact B03cInfinite.exp_ratio μ ν (fun x hx => (h x hx).1)
      (fun x hx => (h x hx).2.1) s (by linarith) hPμ hPν
  · exact B03cFinite.finite_claim μ ν C hC h

end B03cClosing

theorem Conjectures.TriangleLogSaving.B03cV2 : ∀ (μ ν : MeasureTheory.Measure ℝ) (C : ℝ), 0 ≤ C →
  let D : ℝ → ℝ := fun x => (μ (Set.Icc 2 x)).toReal - (ν (Set.Icc 2 x)).toReal
  let I := Set.Ici (2:ℝ)
  let P : ℂ → ℝ → ℂ := fun s x => (x:ℂ) ^ (-s)
  (∀ x : ℝ, 2 ≤ x → μ (Set.Icc 2 x) ≠ ⊤ ∧ ν (Set.Icc 2 x) ≠ ⊤ ∧ |D x| ≤ C*(1+Real.log x)) →
  (∀ s : ℂ, 1 < s.re → MeasureTheory.IntegrableOn (P s) I μ ∧ MeasureTheory.IntegrableOn (P s) I ν) →
  let G : ℂ → ℝ → ℂ := fun s x => (D x:ℂ) * (x:ℂ)^(-s-1)
  let H : ℂ → ℂ := fun s => Complex.exp (s * ∫ x in I, G s x)
  (∀ s : ℂ, 0 < s.re → MeasureTheory.IntegrableOn (G s) I MeasureTheory.volume ∧
    AnalyticAt ℂ H s ∧ H s ≠ 0) ∧
  (∀ s : ℂ, 1 < s.re → H s =
    Complex.exp (∫ x in I, P s x ∂μ) / Complex.exp (∫ x in I, P s x ∂ν)) ∧
  (∀ X : ℝ, 2 ≤ X →
    |(∫ x in Set.Icc (2:ℝ) X, Real.log x ∂μ) - (∫ x in Set.Icc (2:ℝ) X, Real.log x ∂ν)| ≤
      2*C*(1+Real.log X)*Real.log X) := B03cClosing.complete
