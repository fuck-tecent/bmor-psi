import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart083

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3ElementaryGate

namespace Wu2008DoubleSieve.Omega3ElementaryGate

open Set LiLiuPrereqBuchstab

theorem argument_ge {s φ a b c : ℝ} (hs : 19/8 ≤ s) (hφ : 2 ≤ φ)
    (ha : a ≤ 1/s) (hb : b ≤ 1/s) (hc : c ≤ 1/s) (hb0 : 0 < b) :
    7/4 ≤ (φ-a-b-c)/b := by
  have hs0 : 0 < s := by linarith
  have hcap : (19/4 : ℝ) * (1/s) ≤ 2 := by
    rw [mul_one_div]
    apply (div_le_iff₀ hs0).mpr
    linarith
  apply (le_div_iff₀ hb0).mpr
  linarith

theorem kernel_le {s φ a b c : ℝ} (hs : 19/8 ≤ s) (hφ : 2 ≤ φ)
    (ha : a ≤ 1/s) (hb : b ≤ 1/s) (hc : c ≤ 1/s)
    (ha0 : 0 < a) (hb0 : 0 < b) (hc0 : 0 < c) :
    omega3XIntegralKernel φ a b c ≤ (4/7) * (1/(a*b^2*c)) := by
  have h := SecondFunctionalFourSevenths.buchstab_le_four_sevenths
    (argument_ge hs hφ ha hb hc hb0)
  unfold omega3XIntegralKernel
  calc
    _ ≤ (4/7)/(a*b^2*c) := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by ring

end Wu2008DoubleSieve.Omega3ElementaryGate

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3ElementaryMass

namespace Wu2008DoubleSieve.Omega3ElementaryMass

open Set MeasureTheory SecondFunctionalGeometricMass SecondFunctionalJointTail

open SecondFunctionalGeometricMass.SelectedFibres

open scoped BigOperators

theorem domain_cons {n : ℕ} (l h x : ℝ) (t : Fin n → ℝ) :
    Fin.cons x t ∈ orderedDomain (n+1) l h ↔
      x ∈ Icc l h ∧ t ∈ orderedDomain n x h := by
  constructor
  · rintro ⟨hb,hm⟩
    refine ⟨by simpa using hb 0, ?_, ?_⟩
    · intro i
      exact ⟨by simpa using hm (Fin.zero_le i.succ), by simpa using (hb i.succ).2⟩
    · intro i j hij
      simpa using hm (Fin.succ_le_succ_iff.mpr hij)
  · rintro ⟨hx,ht,hm⟩
    constructor
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hx
      · simpa using And.intro (hx.1.trans (ht j).1) (ht j).2
    · intro i j hij
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact le_rfl
        | succ j => simpa using (ht j).1
      | succ i =>
        cases j using Fin.cases with
        | zero => simp at hij
        | succ j => simpa using hm (Fin.succ_le_succ_iff.mp hij)

theorem weight_cons {n : ℕ} (j : Fin n) (x : ℝ) (t : Fin n → ℝ) :
    geometricWeight j.succ (Fin.cons x t) = (1/x) * geometricWeight j t := by
  simp only [geometricWeight, continuousDensity, Fin.prod_univ_succ,
    Fin.cons_zero, Fin.cons_succ]
  ring

theorem selected_succ {n : ℕ} (j : Fin n) {l h : ℝ} (hl : 0 < l) (hlh : l ≤ h) :
    selectedOrderedMass j.succ l h =
      ∫ x in l..h, (1/x) * selectedOrderedMass j x h := by
  classical
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  have he (p : ℝ × (Fin n → ℝ)) : e p = Fin.cons p.1 p.2 := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hp : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
  let f := (orderedDomain (n+1) l h).indicator (geometricWeight j.succ)
  have hi : Integrable f := (selected_integrable j.succ (b := h) hl).integrable_indicator
    (orderedDomain_measurable _ l h)
  have hc := (hp.integrable_comp_emb e.measurableEmbedding).mpr hi
  have hind (x : ℝ) (t : Fin n → ℝ) : f (Fin.cons x t) =
      (Icc l h).indicator (fun x => (1/x) *
        (orderedDomain n x h).indicator (geometricWeight j) t) x := by
    by_cases hx : x ∈ Icc l h
    · by_cases ht : t ∈ orderedDomain n x h
      · simp [f, domain_cons, hx, ht, weight_cons]
      · simp [f, domain_cons, hx, ht]
    · simp [f, domain_cons, hx]
  change (∫ t in orderedDomain (n+1) l h, geometricWeight j.succ t) = _
  rw [← integral_indicator (orderedDomain_measurable _ l h)]
  change (∫ t, f t) = _
  rw [← hp.integral_comp' f]
  change (∫ p, (f ∘ e) p) = _
  rw [show (volume : Measure (ℝ × (Fin n → ℝ))) = volume.prod volume from rfl,
    integral_prod _ hc]
  simp only [Function.comp_apply]
  simp_rw [he, hind]
  calc
    _ = ∫ x : ℝ, (Icc l h).indicator
        (fun x => (1/x) * selectedOrderedMass j x h) x := by
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ Icc l h
      · simp only [indicator_of_mem hx]
        rw [integral_const_mul, integral_indicator (orderedDomain_measurable n x h)]
        rfl
      · simp [hx]
    _ = _ := by
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le hlh]

theorem inner_eq {a b h : ℝ} (hb : 0 < b) (hbh : b ≤ h) :
    (∫ c in b..h, (1 : ℝ)/(a*b^2*c)) = (1/a) * (Real.log (h/b)/b^2) := by
  calc
    _ = (1/(a*b^2)) * (∫ c in b..h, 1/c) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro c _
      dsimp
      ring
    _ = _ := by rw [integral_one_div_of_pos hb (hb.trans_le hbh)]; ring

theorem nested_eq_selected {l h : ℝ} (hl : 0 < l) (hlh : l ≤ h) :
    (∫ a in l..h, ∫ b in a..h, ∫ c in b..h, (1 : ℝ)/(a*b^2*c)) =
      selectedOrderedMass (1 : Fin 3) l h := by
  rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, selected_succ _ hl hlh]
  apply intervalIntegral.integral_congr
  intro a ha
  rw [uIcc_of_le hlh] at ha
  have ha0 := hl.trans_le ha.1
  dsimp only
  rw [selectedOrderedMass_fibre (0 : Fin 2) ha0 ha.2]
  simp only [Fin.val_zero, show 2-1=1 from rfl, pure_zero, one_mul]
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro b hb
  rw [uIcc_of_le ha.2] at hb
  have hb0 := ha0.trans_le hb.1
  dsimp only
  rw [OrderedPure.pureOrderedMass_eq_log 1 hb0 hb.2]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  exact inner_eq hb0 hb.2

theorem nested_eq_elementary {l h : ℝ} (hl : 0 < l) (hlh : l ≤ h) :
    (∫ a in l..h, ∫ b in a..h, ∫ c in b..h, (1 : ℝ)/(a*b^2*c)) =
      Elementary.elementaryMomentOne 1 l h := by
  rw [nested_eq_selected hl hlh, FullReduction.selectedOrderedMass_eq_log (1 : Fin 3) hl hlh]
  norm_num only [Fin.val_one, Nat.factorial, Nat.reduceSub, Nat.cast_one, mul_one, div_one]
  exact Elementary.logMoment_one_eq 1 hl hlh

end Wu2008DoubleSieve.Omega3ElementaryMass

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3ElementaryRegularity

namespace Wu2008DoubleSieve.Omega3ElementaryRegularity

open Set MeasureTheory

noncomputable def extension (a b c : ℝ) : ℝ :=
  1 / (max (1/10) a * (max (1/10) b)^2 * max (1/10) c)

theorem extension_continuous : Continuous (fun p : ℝ × ℝ × ℝ =>
    extension p.1 p.2.1 p.2.2) := by
  unfold extension
  fun_prop (disch := intro p; positivity)

theorem extension_eq {a b c : ℝ} (ha : 1/10 ≤ a) (hb : 1/10 ≤ b) (hc : 1/10 ≤ c) :
    extension a b c = 1/(a*b^2*c) := by
  simp only [extension, max_eq_right ha, max_eq_right hb, max_eq_right hc]

theorem continuous_moving {X : Type*} [TopologicalSpace X]
    {f : X → ℝ → ℝ} {l h : X → ℝ}
    (hf : Continuous f.uncurry) (hl : Continuous l) (hh : Continuous h) :
    Continuous (fun x => ∫ v in l x..h x, f x v) := by
  have hhi := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hf hh
  have hlo := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := 0) hf hl
  convert hhi.sub hlo using 1
  ext x
  exact (intervalIntegral.integral_interval_sub_left
    ((hf.uncurry_left x).intervalIntegrable 0 (h x))
    ((hf.uncurry_left x).intervalIntegrable 0 (l x))).symm

set_option maxHeartbeats 800000 in

theorem inner_continuous (h : ℝ) :
    Continuous (fun p : ℝ × ℝ => ∫ c in p.2..h, extension p.1 p.2 c) := by
  have hreorder : Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1, p.1.2, p.2)) :=
    continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)
  have hkernel : Continuous (fun p : (ℝ × ℝ) × ℝ => extension p.1.1 p.1.2 p.2) :=
    extension_continuous.comp hreorder
  exact continuous_moving (f := fun (p : ℝ × ℝ) c => extension p.1 p.2 c)
    (l := Prod.snd) (h := fun _ => h) hkernel continuous_snd continuous_const

theorem middle_continuous (h : ℝ) :
    Continuous (fun a : ℝ => ∫ b in a..h, ∫ c in b..h, extension a b c) := by
  apply continuous_moving
  · exact inner_continuous h
  · fun_prop
  · fun_prop

theorem inner_eq {a b h : ℝ} (ha : 1/10 ≤ a) (hb : 1/10 ≤ b) (hbh : b ≤ h) :
    (∫ c in b..h, extension a b c) = ∫ c in b..h, 1/(a*b^2*c) := by
  apply intervalIntegral.integral_congr
  intro c hc
  rw [uIcc_of_le hbh] at hc
  exact extension_eq ha hb (hb.trans hc.1)

theorem middle_eq {a h : ℝ} (ha : 1/10 ≤ a) (hah : a ≤ h) :
    (∫ b in a..h, ∫ c in b..h, extension a b c) =
      ∫ b in a..h, ∫ c in b..h, 1/(a*b^2*c) := by
  apply intervalIntegral.integral_congr
  intro b hb
  rw [uIcc_of_le hah] at hb
  exact inner_eq ha (ha.trans hb.1) hb.2

theorem kernel_integrable {a b h : ℝ} (ha : 1/10 ≤ a) (hb : 1/10 ≤ b) (hbh : b ≤ h) :
    IntervalIntegrable (fun c => (1 : ℝ)/(a*b^2*c)) volume b h := by
  apply ContinuousOn.intervalIntegrable
  have hc := extension_continuous.comp
    (show Continuous (fun c : ℝ => (a,b,c)) by fun_prop)
  apply hc.continuousOn.congr
  intro c hc
  rw [uIcc_of_le hbh] at hc
  exact (extension_eq ha hb (hb.trans hc.1)).symm

theorem inner_integrable {a h : ℝ} (ha : 1/10 ≤ a) (hah : a ≤ h) :
    IntervalIntegrable (fun b => ∫ c in b..h, (1 : ℝ)/(a*b^2*c)) volume a h := by
  apply ContinuousOn.intervalIntegrable
  have hc := (inner_continuous h).comp
    (show Continuous (fun b : ℝ => (a,b)) by fun_prop)
  apply hc.continuousOn.congr
  intro b hb
  rw [uIcc_of_le hah] at hb
  exact (inner_eq ha (ha.trans hb.1) hb.2).symm

theorem middle_integrable {l h : ℝ} (hl : 1/10 ≤ l) (hlh : l ≤ h) :
    IntervalIntegrable (fun a => ∫ b in a..h, ∫ c in b..h, (1 : ℝ)/(a*b^2*c)) volume l h := by
  apply ContinuousOn.intervalIntegrable
  apply (middle_continuous h).continuousOn.congr
  intro a ha
  rw [uIcc_of_le hlh] at ha
  exact (middle_eq (hl.trans ha.1) ha.2).symm

end Wu2008DoubleSieve.Omega3ElementaryRegularity

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3ElementaryEnvelope

namespace Wu2008DoubleSieve.Omega3ElementaryEnvelope

open Set MeasureTheory SecondFunctionalGeometricMass

theorem integral_le {s t φ : ℝ} (hs : 19/8 ≤ s) (hst : s ≤ t) (ht : t ≤ 10)
    (hφ : 2 ≤ φ) :
    omega3XIntegral s t φ ≤ (4/7) * Elementary.elementaryMomentOne 1 (1/t) (1/s) := by
  have hs0 : 0 < s := by linarith
  have ht0 := hs0.trans_le hst
  have hl : (1/10 : ℝ) ≤ 1/t := one_div_le_one_div_of_le ht0 ht
  have hl0 : (0 : ℝ) < 1/t := by positivity
  have hlh := one_div_le_one_div_of_le hs0 hst
  have hinner (a : ℝ) (ha : a ∈ Icc (1/t) (1/s))
      (b : ℝ) (hb : b ∈ Icc a (1/s)) :
      (∫ c in b..(1/s), omega3XIntegralKernel φ a b c) ≤
        (4/7) * (∫ c in b..(1/s), (1 : ℝ)/(a*b^2*c)) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hb.2
      (omega3XIntegralKernel_intervalIntegrable (hl.trans ha.1)
        ((hl.trans ha.1).trans hb.1) hb.2)
      ((Omega3ElementaryRegularity.kernel_integrable (hl.trans ha.1)
        ((hl.trans ha.1).trans hb.1) hb.2).const_mul _)
    intro c hc
    exact Omega3ElementaryGate.kernel_le hs hφ ha.2 hb.2 hc.2
      (hl0.trans_le ha.1) ((hl0.trans_le ha.1).trans_le hb.1)
      (((hl0.trans_le ha.1).trans_le hb.1).trans_le hc.1)
  have hmiddle (a : ℝ) (ha : a ∈ Icc (1/t) (1/s)) :
      (∫ b in a..(1/s), ∫ c in b..(1/s), omega3XIntegralKernel φ a b c) ≤
        (4/7) * (∫ b in a..(1/s), ∫ c in b..(1/s), (1 : ℝ)/(a*b^2*c)) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ha.2
      (omega3XIntegral_inner_intervalIntegrable (hl.trans ha.1) ha.2)
      ((Omega3ElementaryRegularity.inner_integrable (hl.trans ha.1) ha.2).const_mul _)
      (hinner a ha)
  calc
    _ ≤ (4/7) * (∫ a in (1/t)..(1/s), ∫ b in a..(1/s), ∫ c in b..(1/s),
        (1 : ℝ)/(a*b^2*c)) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on hlh
        (omega3XIntegral_middle_intervalIntegrable hl hlh)
        ((Omega3ElementaryRegularity.middle_integrable hl hlh).const_mul _) hmiddle
    _ = _ := by rw [Omega3ElementaryMass.nested_eq_elementary hl0 hlh]

theorem envelope_le {s t : ℝ} (hs : 19/8 ≤ s) (hst : s ≤ t) (ht : t ≤ 10) :
    omega3XIntegralEnvelope s t ≤ (4/7) * Elementary.elementaryMomentOne 1 (1/t) (1/s) := by
  apply csSup_le
  · exact ⟨omega3XIntegral s t 2, mem_image_of_mem _ (show (2 : ℝ) ∈ Ici 2 by simp)⟩
  · rintro y ⟨φ,hφ,rfl⟩
    exact integral_le hs hst ht hφ

end Wu2008DoubleSieve.Omega3ElementaryEnvelope

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.Omega3ElementaryFeedback

namespace Wu2008DoubleSieve.Omega3ElementaryFeedback

open MotherPair FourthRowPhiOmega2 SecondFunctionalPositive ActualMatrixInverse

open SecondFunctionalGeometricMass SecondFunctionalFourSevenths

open SecondFunctionalParameters

theorem original_gates (i : Fin 4) :
    19/8 ≤ (parameters i).kappa3 ∧
    (parameters i).kappa3 ≤ (parameters i).kappa1 ∧ (parameters i).kappa1 ≤ 10 := by
  revert i
  simp only [parameters, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num [row1, row2, row3, row4]

noncomputable def omegaCost (p : SecondFunctionalParameters) : ℝ :=
  (4/7) * Elementary.elementaryMomentOne 1 (1/p.kappa1) (1/p.kappa3)

theorem original_envelope_le (i : Fin 4) :
    omega3XIntegralEnvelope (parameters i).kappa3 (parameters i).kappa1 ≤
      omegaCost (parameters i) :=
  Omega3ElementaryEnvelope.envelope_le (original_gates i).1
    (original_gates i).2.1 (original_gates i).2.2

noncomputable def cost (p : SecondFunctionalParameters) (δ : ℝ) : ℝ :=
  4 * wuUpperCoefficient p.S + wuUpperCoefficient p.kappa1 +
    SecondFunctionalCoupledFeedback.classical p + (2/(1-2*δ)) *
      (omegaCost p + elementaryCap p)

noncomputable def source (p : SecondFunctionalParameters) (δ : ℝ) : ℝ :=
  wuUpperCoefficient p.s +
    (4 * wuImprovementLimit true δ p.S + wuImprovementLimit true δ p.kappa1 +
      J δ p.s p.S + J δ p.kappa2 p.S + J δ p.kappa3 p.S - cost p δ)/5

theorem elementary_cost_le (i : Fin 4) {δ : ℝ} (hδhi : δ ≤ 1/10) :
    elementaryAnalyticCost (parameters i) δ ≤ cost (parameters i) δ := by
  have h := mul_le_mul_of_nonneg_left (original_envelope_le i)
    (show 0 ≤ 2/(1-2*δ) by apply div_nonneg (by norm_num); linarith)
  unfold elementaryAnalyticCost cost
  linarith only [h]

theorem original_cost_le (i : Fin 4) {δ : ℝ} (hδhi : δ ≤ 1/10) :
    SecondFunctionalCoupledFeedback.cost (parameters i) δ ≤ cost (parameters i) δ := by
  have h := SecondFunctionalFourSevenths.original_cost_le i hδhi
  have he : analyticCost (parameters i) δ = elementaryAnalyticCost (parameters i) δ := by
    unfold analyticCost elementaryAnalyticCost
    rw [analyticCap_eq_elementary _ (original_mother i) (original_s_ge_two i)]
  exact (h.trans_eq he).trans (elementary_cost_le i hδhi)

theorem original_actual_limit (i : Fin 4) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/10) :
    wuUpperCoefficient (parameters i).s +
      (SecondFunctionalCoupledFeedback.gain (parameters i) δ - cost (parameters i) δ)/5 ≤
      wuImprovementLimit true δ (parameters i).s := by
  have h := SecondFunctionalCoupledFeedback.actual_limit (parameters i) (parameters_analytic i) hδ hδhi
  have hc := original_cost_le i hδhi
  linarith only [h,hc]

end Wu2008DoubleSieve.Omega3ElementaryFeedback

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalSignedRectangles

namespace Wu2008DoubleSieve.SecondFunctionalSignedCore

open Set MeasureTheory MotherPair SecondFunctionalPositive

open scoped Interval

theorem classical_eq_triangles {p : SecondFunctionalParameters} (hp : AnalyticParameters p) :
    SecondFunctionalCoupledFeedback.classical p =
      fourthRowClassicalTriangle p.S p.kappa2 + fourthRowClassicalTriangle p.S p.kappa3 -
        fourthRowClassicalTriangle p.kappa1 p.kappa3 := by
  unfold SecondFunctionalCoupledFeedback.classical
  have h5 := classical_gammaFive_triangle hp
  have h678 := classical_gammaSixSevenEight_triangles hp
  linarith only [h5,h678]

theorem original_classical_eq_triangles (i : Fin 4) :
    SecondFunctionalCoupledFeedback.classical (parameters i) =
      fourthRowClassicalTriangle (parameters i).S (parameters i).kappa2 +
      fourthRowClassicalTriangle (parameters i).S (parameters i).kappa3 -
      fourthRowClassicalTriangle (parameters i).kappa1 (parameters i).kappa3 :=
  classical_eq_triangles (parameters_analytic i)

end Wu2008DoubleSieve.SecondFunctionalSignedCore

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalSignedSource

namespace Wu2008DoubleSieve.SecondFunctionalSignedCore

open Set MeasureTheory MotherPair SecondFunctionalPositive SecondFunctionalParameters

open FourthRowPhiOmega2

open scoped Interval

noncomputable def lowerGain (δ a b : ℝ) : ℝ :=
  ∫ u in (1-1/a)..(1-1/b), wuImprovementLimit false δ (b*u)/(u*(1-u))

theorem J_split {δ a b : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2)
    (ha : 2 ≤ a) (hab : a ≤ b) (hb : 3 ≤ b) (hb5 : b ≤ 5)
    (hr : 2 ≤ b-b/a) :
    J δ a b = fourthRowClassicalJ a b + lowerGain δ a b := by
  rw [J_eq_log ha hab hb5 hr]
  simp only [add_div]
  exact intervalIntegral.integral_add
    (firstFunctionalGain_log_intervalIntegrable ha hab hb hb5 hr)
    (firstFunctionalGain_limit_intervalIntegrable hδ hδhi ha hab hb hb5)

noncomputable def actualGainRemainder (p : SecondFunctionalParameters) (δ : ℝ) : ℝ :=
  (4 * wuImprovementLimit true δ p.S + wuImprovementLimit true δ p.kappa1 +
    lowerGain δ p.s p.S + lowerGain δ p.kappa2 p.S + lowerGain δ p.kappa3 p.S)/5

noncomputable def D (p : SecondFunctionalParameters) (δ : ℝ) : ℝ :=
  fourthRowClassicalJ p.s p.S + fourthRowClassicalJ p.kappa3 p.kappa1 -
    2*fourthRowClassicalL p.S - 2*fourthRowClassicalL p.kappa1 -
    fourthRowClassicalL p.kappa2 - (2/(1-2*δ))*
      (Omega3ElementaryFeedback.omegaCost p + SecondFunctionalFourSevenths.elementaryCap p)

theorem original_log_domains (i : Fin 4) :
    3 ≤ (parameters i).kappa1 ∧
    2 ≤ (parameters i).S - (parameters i).S/(parameters i).s ∧
    2 ≤ (parameters i).S - (parameters i).S/(parameters i).kappa2 ∧
    2 ≤ (parameters i).S - (parameters i).S/(parameters i).kappa3 := by
  revert i
  simp only [parameters, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  norm_num [row1, row2, row3, row4]

theorem original_source_eq (i : Fin 4) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/10) :
    Omega3ElementaryFeedback.source (parameters i) δ =
      D (parameters i) δ/5 + actualGainRemainder (parameters i) δ := by
  have hp := parameters_analytic i
  have hg := original_log_domains i
  have he := hp.mother.s_le_kappa3
  have hc := hp.mother.kappa3_lt_kappa2.le
  have hb := hp.mother.kappa2_lt_kappa1.le
  have hS := hp.mother.kappa1_le_S
  have hδhalf : δ < 1/2 := by linarith
  have hsS := he.trans (hc.trans (hb.trans hS))
  have h2S := hb.trans hS
  have h3S := hc.trans h2S
  have hjs := J_split hδ hδhalf hp.two_lt_s.le hsS hp.three_le_S hp.S_le_five hg.2.1
  have hj2 := J_split hδ hδhalf (hp.two_lt_s.le.trans (he.trans hc)) h2S
    hp.three_le_S hp.S_le_five hg.2.2.1
  have hj3 := J_split hδ hδhalf (hp.two_lt_s.le.trans he) h3S
    hp.three_le_S hp.S_le_five hg.2.2.2
  have hclassic := SecondFunctionalClassicalAlgebra.coefficient_eq hp.two_lt_s.le
    hp.s_le_three hg.1 hS hp.S_le_five (hp.two_lt_s.trans_le (he.trans hc)) h2S
    (hp.two_lt_s.trans_le he) (hc.trans hb)
  unfold Omega3ElementaryFeedback.source Omega3ElementaryFeedback.cost
  rw [hjs, hj2, hj3, original_classical_eq_triangles]
  unfold D actualGainRemainder
  linarith only [hclassic]

theorem original_remainder_nonneg (i : Fin 4) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) :
    0 ≤ actualGainRemainder (parameters i) δ := by
  have hp := parameters_analytic i
  have he := hp.mother.s_le_kappa3
  have hc := hp.mother.kappa3_lt_kappa2.le
  have hb := hp.mother.kappa2_lt_kappa1.le
  have hS := hp.mother.kappa1_le_S
  have hδhalf : δ < 1/2 := by linarith
  have huS := wuImprovementLimit_nonneg true hδ hδhalf
    (show 1 ≤ (parameters i).S by linarith [hp.three_le_S]) hp.mother.S_le_ten
  have huB := wuImprovementLimit_nonneg true hδ hδhalf
    (show 1 ≤ (parameters i).kappa1 by linarith [(original_log_domains i).1])
    (hS.trans hp.mother.S_le_ten)
  have hs := firstFunctionalGain_integral_nonneg hδ hδhalf hp.two_lt_s.le
    (he.trans (hc.trans (hb.trans hS))) hp.three_le_S hp.S_le_five
  have h2 := firstFunctionalGain_integral_nonneg hδ hδhalf
    (hp.two_lt_s.le.trans (he.trans hc)) (hb.trans hS) hp.three_le_S hp.S_le_five
  have h3 := firstFunctionalGain_integral_nonneg hδ hδhalf
    (hp.two_lt_s.le.trans he) (hc.trans (hb.trans hS)) hp.three_le_S hp.S_le_five
  unfold actualGainRemainder lowerGain
  positivity

end Wu2008DoubleSieve.SecondFunctionalSignedCore

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalSignedConsumers

namespace Wu2008DoubleSieve.SecondFunctionalSignedCore

open MeasureTheory SecondFunctionalPositive ActualMatrixInverse

open scoped Interval

theorem original_H_with_feedback (i : Fin 4) {δ : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1/10) :
    D (parameters i) δ/5 + actualGainRemainder (parameters i) δ +
      (∫ v in (1:ℝ)..3, wuImprovementLimit true δ v *
        SecondFunctionalCoupledFeedback.density (parameters i) v)/5 ≤
      wuImprovementLimit true δ (parameters i).s := by
  rw [← original_source_eq i hδ hδhi]
  have h := Omega3ElementaryFeedback.original_actual_limit i hδ hδhi
  unfold Omega3ElementaryFeedback.source SecondFunctionalCoupledFeedback.gain at *
  linarith only [h]

end Wu2008DoubleSieve.SecondFunctionalSignedCore

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalMomentUpper

namespace Wu2008DoubleSieve.SecondFunctionalRationalCost

open Set MeasureTheory SecondFunctionalGeometricMass

open SecondFunctionalGeometricMass.Elementary

theorem log_ratio_upper {A B : ℝ} (hB : 0 < B) (hAB : B ≤ A) :
    0 ≤ Real.log (A/B) ∧ Real.log (A/B) ≤ (A-B)/B := by
  have hA := hB.trans_le hAB
  constructor
  · exact Real.log_nonneg ((one_le_div hB).mpr hAB)
  · convert Real.log_le_sub_one_of_pos (div_pos hA hB) using 1; field_simp

theorem reciprocal_geometry {A B t : ℝ} (hB : 0 < B) (hAB : B ≤ A)
    (ht : t ∈ Icc (1/A) (1/B)) :
    0 < t ∧ B ≤ 1/t ∧ 1/t ≤ A := by
  have hA := hB.trans_le hAB
  have ht0 : 0 < t := (one_div_pos.mpr hA).trans_le ht.1
  refine ⟨ht0, ?_, ?_⟩
  · exact (le_div_iff₀ ht0).mpr (by
      have hh := (le_div_iff₀ hB).mp ht.2
      nlinarith only [hh])
  · exact (div_le_iff₀ ht0).mpr (by
      have hh := (div_le_iff₀ hA).mp ht.1
      nlinarith only [hh])

theorem log_kernel_upper (n : ℕ) {A B t : ℝ} (hB : 0 < B) (hAB : B ≤ A)
    (ht : t ∈ Icc (1/A) (1/B)) :
    Real.log (t/(1/A))^n * Real.log ((1/B)/t) / t^2 ≤
      ((A-1/t)^n * (1/t-B) / B^(n+1)) / t^2 := by
  obtain ⟨ht0,hBt,htA⟩ := reciprocal_geometry hB hAB ht
  have hx : 0 < 1/t := one_div_pos.mpr ht0
  obtain ⟨hl0,hl⟩ := log_ratio_upper hx htA
  obtain ⟨hr0,hr⟩ := log_ratio_upper hB hBt
  have hleft : Real.log (A/(1/t)) ≤ (A-1/t)/B := hl.trans
    (div_le_div_of_nonneg_left (sub_nonneg.mpr htA) hB hBt)
  have he1 : t/(1/A) = A/(1/t) := by field_simp
  have he2 : (1/B)/t = (1/t)/B := by ring
  rw [he1,he2]
  apply div_le_div_of_nonneg_right _ (sq_nonneg t)
  calc
    _ ≤ ((A-1/t)/B)^n * ((1/t-B)/B) :=
      mul_le_mul (pow_le_pow_left₀ hl0 hleft n) hr hr0
        (pow_nonneg (div_nonneg (sub_nonneg.mpr htA) hB.le) n)
    _ = _ := by rw [div_pow, pow_succ]; ring

noncomputable def reciprocalPrimitive (n : ℕ) (A B t : ℝ) : ℝ :=
  ((A-B)*(A-1/t)^(n+1)/(n+1) - (A-1/t)^(n+2)/(n+2))/B^(n+1)

theorem reciprocalPrimitive_deriv (n : ℕ) {A B t : ℝ} (ht : 0 < t) :
    HasDerivAt (reciprocalPrimitive n A B)
      (((A-1/t)^n*(1/t-B)/B^(n+1))/t^2) t := by
  have hy : HasDerivAt (fun t : ℝ => A-1/t) (1/t^2) t := by
    convert! ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) ht.ne').const_sub A using 1
    simp only [id_eq]
    ring
  have hn1 : (n+1 : ℝ) ≠ 0 := by positivity
  have hn2 : (n+2 : ℝ) ≠ 0 := by positivity
  convert! ((((hy.pow (n+1)).const_mul (A-B)).div_const (n+1)).sub
    ((hy.pow (n+2)).div_const (n+2))).div_const (B^(n+1)) using 1
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.add_sub_cancel,
    show n+2-1=n+1 by omega]
  rw [pow_succ (A-1/t) n]
  field_simp
  ring

theorem momentOne_upper (n : ℕ) {A B : ℝ} (hB : 0 < B) (hAB : B ≤ A) :
    elementaryMomentOne n (1/A) (1/B) ≤
      (A-B)^(n+2)/((n+1)*(n+2)*B^(n+1)) := by
  have hA := hB.trans_le hAB
  have hab : 1/A ≤ 1/B := one_div_le_one_div_of_le hB hAB
  have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (FullReduction.logMoment_integrable n 1 (b := 1/B) (one_div_pos.mpr hA))
  have hg : ContinuousOn
      (fun t : ℝ => ((A-1/t)^n*(1/t-B)/B^(n+1))/t^2) (Icc (1/A) (1/B)) := by
    apply ContinuousOn.div
    · apply ContinuousOn.div_const
      apply ContinuousOn.mul
      · apply ContinuousOn.pow
        apply ContinuousOn.sub continuousOn_const
        exact continuousOn_const.div continuousOn_id (fun t ht => (reciprocal_geometry hB hAB ht).1.ne')
      · exact (continuousOn_const.div continuousOn_id
          (fun t ht => (reciprocal_geometry hB hAB ht).1.ne')).sub continuousOn_const
    · exact continuousOn_id.pow 2
    · intro t ht
      change t ^ 2 ≠ 0
      exact pow_ne_zero 2 (reciprocal_geometry hB hAB ht).1.ne'
  rw [← logMoment_one_eq n (one_div_pos.mpr hA) hab]
  unfold FullReduction.logMoment
  simp only [pow_one] at hi ⊢
  have hm := intervalIntegral.integral_mono_on (μ := volume) hab hi
    (hg.intervalIntegrable_of_Icc hab) (fun t ht => log_kernel_upper n hB hAB ht)
  apply hm.trans_eq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => reciprocalPrimitive_deriv n
      (reciprocal_geometry hB hAB (by rwa [uIcc_of_le hab] at ht)).1)
    (hg.intervalIntegrable_of_Icc hab)]
  simp only [reciprocalPrimitive, one_div_one_div, sub_self, zero_pow (by omega : n+1 ≠ 0),
    zero_pow (by omega : n+2 ≠ 0), mul_zero, zero_div, sub_zero]
  rw [show n+2 = (n+1)+1 by omega, pow_succ]
  field_simp
  ring

theorem momentZero_upper (n : ℕ) {A B : ℝ} (hB : 0 < B) (hAB : B ≤ A) :
    elementaryMomentZero n (1/A) (1/B) ≤ (A-B)^(n+1)/((n+1)*B^n) := by
  have hA := hB.trans_le hAB
  have hab : 1/A ≤ 1/B := one_div_le_one_div_of_le hB hAB
  have hg : ContinuousOn (fun t : ℝ => ((A-1/t)^n/B^n)/t^2)
      (Icc (1/A) (1/B)) := by
    apply ContinuousOn.div
    · exact ((continuousOn_const.sub (continuousOn_const.div continuousOn_id
        (fun t ht => (reciprocal_geometry hB hAB ht).1.ne'))).pow n).div_const _
    · exact continuousOn_id.pow 2
    · intro t ht
      change t ^ 2 ≠ 0
      exact pow_ne_zero 2 (reciprocal_geometry hB hAB ht).1.ne'
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt
      (fun t : ℝ => (A-1/t)^(n+1)/((n+1)*B^n)) (((A-1/t)^n/B^n)/t^2) t := by
    have hy : HasDerivAt (fun t : ℝ => A-1/t) (1/t^2) t := by
      convert! ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) ht.ne').const_sub A using 1
      simp only [id_eq]
      ring
    have hn : (n+1 : ℝ) ≠ 0 := by positivity
    convert! (hy.pow (n+1)).div_const ((n+1)*B^n) using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
    field_simp
  rw [← logMoment_zero_eq n (one_div_pos.mpr hA) hab]
  unfold FullReduction.logMoment
  simp only [pow_zero, mul_one]
  have hm : (∫ t in (1/A)..(1/B), Real.log (t/(1/A))^n/t^2) ≤
      ∫ t in (1/A)..(1/B), ((A-1/t)^n/B^n)/t^2 := by
    apply intervalIntegral.integral_mono_on hab
      (logPower_intervalIntegrable n (one_div_pos.mpr hA) hab)
      (hg.intervalIntegrable_of_Icc hab)
    intro t ht
    obtain ⟨ht0,hBt,htA⟩ := reciprocal_geometry hB hAB ht
    obtain ⟨hl0,hl⟩ := log_ratio_upper (one_div_pos.mpr ht0) htA
    have he : t/(1/A) = A/(1/t) := by field_simp
    rw [he, ← div_pow]
    apply div_le_div_of_nonneg_right _ (sq_nonneg t)
    exact pow_le_pow_left₀ hl0 (hl.trans
      (div_le_div_of_nonneg_left (sub_nonneg.mpr htA) hB hBt)) n
  apply hm.trans_eq
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (reciprocal_geometry hB hAB (by rwa [uIcc_of_le hab] at ht)).1)
    (hg.intervalIntegrable_of_Icc hab)]
  simp only [one_div_one_div, sub_self, zero_pow (by omega : n+1 ≠ 0), zero_div, sub_zero]

end Wu2008DoubleSieve.SecondFunctionalRationalCost

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalDirectedLUpper

namespace Wu2008DoubleSieve.SecondFunctionalRationalCost

open Set MeasureTheory

theorem directedL_upper {c : ℝ} (hc : 2 < c) (hc3 : c < 3) :
    fourthRowClassicalL c ≤ (3-c)^2 / (2*(c-2)*(c-1)) := by
  have hab : c-1 ≤ 2 := by linarith
  have hd : 0 < (c-2)*(c-1) := mul_pos (by linarith) (by linarith)
  have hf : ContinuousOn (fun v : ℝ => -Real.log (v-1)/v) (Icc (c-1) 2) := by
    apply ContinuousOn.div
    · apply ContinuousOn.neg
      apply ContinuousOn.log (continuousOn_id.sub continuousOn_const)
      intro v hv
      exact ne_of_gt (show 0 < v-1 by linarith [hv.1])
    · exact continuousOn_id
    · intro v hv
      exact ne_of_gt (by linarith [hv.1])
  have hg : Continuous (fun v : ℝ => (2-v)/((c-2)*(c-1))) :=
    (continuous_const.sub continuous_id).div_const _
  have hpoint (v : ℝ) (hv : v ∈ Icc (c-1) 2) :
      -Real.log (v-1)/v ≤ (2-v)/((c-2)*(c-1)) := by
    have hv0 : 0 < v := by linarith [hv.1]
    have hv1 : 0 < v-1 := by linarith [hv.1]
    have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hv1)
    rw [Real.log_inv] at hl
    have hlog : -Real.log (v-1) ≤ (2-v)/(v-1) := by
      convert hl using 1; field_simp; ring
    have hden : (c-2)*(c-1) ≤ (v-1)*v := by
      nlinarith [hv.1]
    calc
      _ ≤ ((2-v)/(v-1))/v := div_le_div_of_nonneg_right hlog hv0.le
      _ = (2-v)/((v-1)*v) := by rw [div_div]
      _ ≤ _ := div_le_div_of_nonneg_left (by linarith [hv.2]) hd hden
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
    (hf.intervalIntegrable_of_Icc hab) (hg.intervalIntegrable _ _) hpoint
  have heval : (∫ v in (c-1)..2, (2-v)/((c-2)*(c-1))) =
      (3-c)^2/(2*(c-2)*(c-1)) := by
    have hdv (v : ℝ) : HasDerivAt
        (fun v : ℝ => (2*v-v^2/2)/((c-2)*(c-1)))
        ((2-v)/((c-2)*(c-1))) v := by
      convert! (((hasDerivAt_id v).const_mul 2).sub
        (((hasDerivAt_id v).pow 2).div_const 2)).div_const ((c-2)*(c-1)) using 1; simp only [id_eq]; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hdv v)
      (hg.intervalIntegrable _ _)]
    field_simp
   ; ring
  rw [heval] at hmono
  unfold fourthRowClassicalL
  rw [intervalIntegral.integral_symm]
  convert hmono using 1
  rw [← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro v _
  dsimp only
  ring

end Wu2008DoubleSieve.SecondFunctionalRationalCost

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalRationalCost

namespace Wu2008DoubleSieve.SecondFunctionalRationalCost

open SecondFunctionalGeometricMass SecondFunctionalGeometricMass.Elementary

open SecondFunctionalFourSevenths Omega3ElementaryFeedback

theorem cost_equal_end (p : SecondFunctionalParameters) (hs : 0 < p.s)
    (hr : p.kappa3 = p.s) :
    omegaCost p + elementaryCap p =
      (4/7)*(elementaryMomentOne 1 (1/p.kappa1) (1/p.s) +
        Real.log ((1/p.s)/(1/p.kappa2))*elementaryMomentZero 1 (1/p.kappa1) (1/p.kappa2) +
        Real.log ((1/p.kappa2)/(1/p.kappa1))*elementaryMomentOne 0 (1/p.kappa2) (1/p.s) +
        lowerThreeLog p +
        Real.log ((1/p.kappa1)/(1/p.S))*elementaryMomentOne 0 (1/p.kappa2) (1/p.s)) +
      elementaryMomentOne 2 (1/p.kappa2) (1/p.s)/2 := by
  have hi : 0 < 1/p.s := one_div_pos.mpr hs
  unfold omegaCost elementaryCap elementaryMass elementaryLowerMass lowerFiveLog
    HighUnitSource.unitLogCap20 HighUnitSource.unitLogCap21
  simp only [hr, elementaryMomentOne_self _ hi, div_self hi.ne', Real.log_one,
    zero_mul, mul_zero, zero_div, add_zero, zero_add, zero_pow (by decide : 3 ≠ 0),
    zero_pow (by decide : 5 ≠ 0)]
  ring

theorem reciprocal_ratio (A B : ℝ) : (1/B)/(1/A) = A/B := by
  simp only [one_div, div_inv_eq_mul]
  ring

noncomputable def rationalCost (S k c s : ℝ) : ℝ :=
  (4/7)*((k-s)^3/(6*s^2) +
    ((c-s)/s)*((k-c)^2/(2*c)) +
    ((k-c)/c)*((c-s)^2/(2*s)) +
    ((S-k)/k)*(k-c)*((c-s)/s) +
    ((S-k)/k)*((c-s)^2/(2*s))) + (c-s)^4/(24*s^3)

theorem cost_upper (p : SecondFunctionalParameters) (hs : 0 < p.s)
    (hsc : p.s ≤ p.kappa2) (hck : p.kappa2 ≤ p.kappa1)
    (hkS : p.kappa1 ≤ p.S) (hr : p.kappa3 = p.s) :
    omegaCost p + elementaryCap p ≤ rationalCost p.S p.kappa1 p.kappa2 p.s := by
  have hc := hs.trans_le hsc
  have hk := hc.trans_le hck
  obtain ⟨hcs0,hcs⟩ := log_ratio_upper hs hsc
  obtain ⟨hkc0,hkc⟩ := log_ratio_upper hc hck
  obtain ⟨hSk0,hSk⟩ := log_ratio_upper hk hkS
  have h01 := momentOne_upper 0 hs hsc
  have h11 := momentOne_upper 1 hs (hsc.trans hck)
  have h21 := momentOne_upper 2 hs hsc
  have h10 := momentZero_upper 1 hc hck
  norm_num only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add,
    pow_one, one_mul] at h01 h11 h21 h10
  have h01cap : 0 ≤ (p.kappa2-p.s)^2/(2*p.s) := by positivity
  have h10cap : 0 ≤ (p.kappa1-p.kappa2)^2/(2*p.kappa2) := by positivity
  have h1 := mul_le_mul h10 hcs hcs0 h10cap
  have h2 := mul_le_mul h01 hkc hkc0 h01cap
  have h4 := mul_le_mul h01 hSk hSk0 h01cap
  have h3a := mul_le_mul_of_nonneg_right hSk (sub_nonneg.mpr hck)
  have h3 := mul_le_mul h3a hcs hcs0
    (mul_nonneg (div_nonneg (sub_nonneg.mpr hkS) hk.le) (sub_nonneg.mpr hck))
  have h21half : elementaryMomentOne 2 (1/p.kappa2) (1/p.s)/2 ≤
      (p.kappa2-p.s)^4/(24*p.s^3) := by
    convert! div_le_div_of_nonneg_right h21 (by norm_num : 0 ≤ (2 : ℝ)) using 1
    field_simp
    ring
  rw [cost_equal_end p hs hr]
  simp only [reciprocal_ratio, lowerThreeLog, one_div_one_div]
  unfold rationalCost
  nlinarith only [h11,h21half,h1,h2,h3,h4]

theorem row4_cost_upper : omegaCost SecondFunctionalParameters.row4 +
    elementaryCap SecondFunctionalParameters.row4 ≤ 31667784024997/755387500000000 := by
  have h := cost_upper SecondFunctionalParameters.row4
    (by norm_num [SecondFunctionalParameters.row4])
    (by norm_num [SecondFunctionalParameters.row4])
    (by norm_num [SecondFunctionalParameters.row4])
    (by norm_num [SecondFunctionalParameters.row4]) rfl
  norm_num [rationalCost, SecondFunctionalParameters.row4] at h ⊢
  exact h

end Wu2008DoubleSieve.SecondFunctionalRationalCost

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalStrictMargins

namespace Wu2008DoubleSieve.SecondFunctionalStrictMargins

open Set MeasureTheory SecondFunctionalParameters SecondFunctionalSignedCore

open SecondFunctionalRationalCost

open scoped Interval

theorem row4_D_fixed : (1/60 : ℝ) < D row4 (1/1000) := by
  have hS := positiveKernel_original_strict_lower (a := row4.s) (b := row4.S)
    (by norm_num [row4]) (by norm_num [row4])
    (by norm_num [row4]) (by norm_num [row4])
  have hk := positiveKernel_original_strict_lower (a := row4.kappa3) (b := row4.kappa1)
    (by norm_num [row4]) (by norm_num [row4])
    (by norm_num [row4]) (by norm_num [row4])
  have hl := directedL_upper (c := row4.kappa2)
    (by norm_num [row4]) (by norm_num [row4])
  have hc := row4_cost_upper
  norm_num only [row4] at hS hk hl hc
  dsimp only [D, row4]
  norm_num at hS hk hl ⊢
  linarith only [hS, hk, hl, hc]

theorem actual_core_lower (i : Fin 4) {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/10) :
    D (SecondFunctionalPositive.parameters i) δ/5 ≤
      wuImprovementLimit true δ (SecondFunctionalPositive.parameters i).s := by
  have h := original_H_with_feedback i hδ hδhi
  have hr := original_remainder_nonneg i hδ hδhi
  have hi : 0 ≤ ∫ v in (1:ℝ)..3, wuImprovementLimit true δ v *
      SecondFunctionalCoupledFeedback.density (SecondFunctionalPositive.parameters i) v := by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro v hv
    exact mul_nonneg ((wuImprovementLimit_bounds hδ (by linarith) hv.1 (by linarith [hv.2])).1)
      (SecondFunctionalCoupledFeedback.density_nonnegative _
        (SecondFunctionalPositive.parameters_analytic i) v)
  linarith only [h, hr, hi]

theorem row4_H_positive : (1/300 : ℝ) < wuImprovementLimit true (1/1000) row4.s := by
  have h := actual_core_lower (3 : Fin 4) (δ := (1/1000 : ℝ)) (by norm_num) (by norm_num)
  change D row4 (1/1000)/5 ≤ wuImprovementLimit true (1/1000) row4.s at h
  linarith only [h, row4_D_fixed]

end Wu2008DoubleSieve.SecondFunctionalStrictMargins

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalPositiveFinite

namespace Wu2008DoubleSieve.SecondFunctionalPositiveFinite

open SecondFunctionalParameters SecondFunctionalPositive

theorem H_strict {s : ℝ} (hs : 1 ≤ s) (hsHi : s ≤ 5/2) :
    (1/300 : ℝ) < wuImprovementLimit true (1/1000) s := by
  have hmono := wuImprovementLimit_upper_antitone_initial
    (δ := (1/1000 : ℝ)) (by norm_num) (by norm_num)
    (show s ∈ Set.Icc 1 3 from ⟨hs, by linarith only [hsHi]⟩)
    (show row4.s ∈ Set.Icc 1 3 by norm_num [row4])
    (show s ≤ row4.s by norm_num only [row4]; linarith only [hsHi])
  exact SecondFunctionalStrictMargins.row4_H_positive.trans_le hmono

end Wu2008DoubleSieve.SecondFunctionalPositiveFinite

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalLowerPositive

namespace Wu2008DoubleSieve.SecondFunctionalLowerPositive

open Set MeasureTheory

open scoped Interval

theorem actual_kernel_integrable {s : ℝ} (hs : 2 ≤ s) (ht : s ≤ 7/2) :
    IntervalIntegrable (fun u => wuImprovementLimit true (1/1000) u / u)
      volume (s-1) (5/2) :=
  wuImprovementLimit_div_intervalIntegrable true (by norm_num) (by norm_num)
    (by linarith) (by linarith) (by norm_num)

theorem reciprocal_integral_strict {s : ℝ} (hs : 2 ≤ s) (ht : s < 7/2) :
    (7/2-s)*(2/5) < ∫ u in (s-1)..(5/2 : ℝ), 1/u := by
  have hab : s-1 < (5/2 : ℝ) := by linarith
  have hc : ContinuousOn (fun u : ℝ => 1/u) (Icc (s-1) (5/2)) :=
    continuousOn_const.div continuousOn_id (fun u hu => by change u ≠ 0; linarith [hu.1])
  have hi := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    hab (continuousOn_const : ContinuousOn (fun _ : ℝ => (2/5 : ℝ)) _)
    hc (fun u hu => by
      apply (le_div_iff₀ (show 0 < u by linarith [hu.1])).2
      linarith [hu.2])
    ⟨s-1, ⟨le_rfl, hab.le⟩, by
      apply (lt_div_iff₀ (show 0 < s-1 by linarith)).2
      linarith⟩
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hi
  linarith only [hi]

theorem h_strict {s : ℝ} (hs : 2 ≤ s) (ht : s < 7/2) :
    (7/2-s)/750 < wuImprovementLimit false (1/1000) s := by
  have hab : s-1 ≤ (5/2 : ℝ) := by linarith
  have hc : ContinuousOn (fun u : ℝ => (1/300 : ℝ)/u) (Icc (s-1) (5/2)) :=
    continuousOn_const.div continuousOn_id (fun u hu => by change u ≠ 0; linarith [hu.1])
  have hi := intervalIntegral.integral_mono_on hab
    (hc.intervalIntegrable_of_Icc hab) (actual_kernel_integrable hs ht.le)
    (fun u hu => div_le_div_of_nonneg_right
      (SecondFunctionalPositiveFinite.H_strict (by linarith [hu.1]) hu.2).le
      (by linarith [hu.1]))
  have he : (∫ u in (s-1)..(5/2 : ℝ), (1/300 : ℝ)/u) =
      (1/300 : ℝ) * ∫ u in (s-1)..(5/2 : ℝ), 1/u := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    ring
  rw [he] at hi
  have hr := reciprocal_integral_strict hs ht
  have hn := wuImprovementLimit_nonneg false (δ := (1/1000 : ℝ)) (s := (7/2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx := wuImprovementLimit_lower_cross (δ := (1/1000 : ℝ)) (s := s)
    (t := (7/2 : ℝ)) (by norm_num) (by norm_num) hs ht.le (by norm_num)
  norm_num only at hx
  linarith

theorem h_interval_strict {s : ℝ} (hs : 2 ≤ s) (ht : s ≤ 3) :
    (1/1500 : ℝ) < wuImprovementLimit false (1/1000) s := by
  have h := h_strict hs (by linarith)
  linarith

end Wu2008DoubleSieve.SecondFunctionalLowerPositive

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthPositiveGain

namespace Wu2008DoubleSieve.TruncatedSixthPositiveGain

open Set Real MeasureTheory

open scoped Classical

theorem rectangle_geometry {x y : ℝ} (hx : x ∈ Icc (1/10 : ℝ) (11/100))
    (hy : y ∈ Icc (1/5 : ℝ) (21/100)) :
    truncatedSixthLowerAdmissibleRegion (1/1000) x y ∧
      truncatedSixthLowerS (1/1000) x y ∈ Icc (2 : ℝ) 3 := by
  rcases hx with ⟨hx0, hx1⟩
  rcases hy with ⟨hy0, hy1⟩
  constructor
  · unfold truncatedSixthLowerAdmissibleRegion truncatedSixthLowerRegion
      truncatedSixthLowerAlpha truncatedSixthLowerBeta truncatedSixthLowerSigma
      truncatedSixthLowerC
    norm_num [truncatedSixthLowerAlpha]
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
      by linarith⟩
  · unfold truncatedSixthLowerS truncatedSixthLowerC truncatedSixthLowerAlpha
    constructor <;> norm_num <;> linarith

theorem rectangle_denominator {x y : ℝ} (hx : x ∈ Icc (1/10 : ℝ) (11/100))
    (hy : y ∈ Icc (1/5 : ℝ) (21/100)) :
    0 < x * y * (truncatedSixthLowerC (1/1000) - x - y) ∧
    x * y * (truncatedSixthLowerC (1/1000) - x - y) ≤
      (11/100 : ℝ) * (21/100) * (199/1000) := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hy0 : 0 < y := by linarith [hy.1]
  have hz0 : 0 < truncatedSixthLowerC (1/1000) - x - y := by
    unfold truncatedSixthLowerC
    linarith [hx.2, hy.2]
  have hz1 : truncatedSixthLowerC (1/1000) - x - y ≤ (199/1000 : ℝ) := by
    unfold truncatedSixthLowerC
    linarith [hx.1, hy.1]
  exact ⟨mul_pos (mul_pos hx0 hy0) hz0,
    mul_le_mul (mul_le_mul hx.2 hy.2 hy0.le (by norm_num)) hz1 hz0.le
      (by norm_num)⟩

theorem rectangle_kernel_lower {x y : ℝ} (hx : x ∈ Icc (1/10 : ℝ) (11/100))
    (hy : y ∈ Icc (1/5 : ℝ) (21/100)) :
    (1/1500 : ℝ) / ((11/100) * (21/100) * (199/1000)) ≤
      truncatedSixthMassHKernel (1/1000) (x,y) := by
  obtain ⟨ha, hs⟩ := rectangle_geometry hx hy
  obtain ⟨hd0, hd1⟩ := rectangle_denominator hx hy
  rw [truncatedSixthMassHKernel, ite_eq_left ha]
  have hh := (SecondFunctionalLowerPositive.h_interval_strict hs.1 hs.2).le
  exact div_le_div₀ (by linarith) hh hd0 hd1

theorem rectangle_area :
    volume.real (Icc (1/10 : ℝ) (11/100) ×ˢ Icc (1/5 : ℝ) (21/100)) =
      (1/10000 : ℝ) := by
  rw [measureReal_def]
  change ((volume.prod volume) _).toReal = _
  rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul]
  norm_num

theorem rectangle_integral_lower :
    (1/10000 : ℝ) * ((1/1500) / ((11/100) * (21/100) * (199/1000))) ≤
      ∫ v : ℝ × ℝ, truncatedSixthMassHKernel (1/1000) v := by
  let R : Set (ℝ × ℝ) := Icc (1/10 : ℝ) (11/100) ×ˢ Icc (1/5 : ℝ) (21/100)
  have hR : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hfin : volume R ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hi := (truncatedSixthMass_kernels_integrable
    (δ := (1/1000 : ℝ)) (by norm_num) (by norm_num)).2
  have hc : IntegrableOn (fun _ : ℝ × ℝ =>
      (1/1500 : ℝ) / ((11/100) * (21/100) * (199/1000))) R :=
    integrableOn_const hfin
  have hsub := setIntegral_mono_on hc hi.integrableOn hR
    (fun v hv => rectangle_kernel_lower hv.1 hv.2)
  have hnonneg : ∀ v : ℝ × ℝ, 0 ≤ truncatedSixthMassHKernel (1/1000) v :=
    fun v => (truncatedSixthMass_kernels_bounds (by norm_num) (by norm_num) v).2.1
  have hwhole := setIntegral_le_integral (s := R) hi (Filter.Eventually.of_forall hnonneg)
  rw [setIntegral_const, smul_eq_mul] at hsub
  change volume.real (Icc (1/10 : ℝ) (11/100) ×ˢ Icc (1/5 : ℝ) (21/100)) * _ ≤ _ at hsub
  rw [rectangle_area] at hsub
  exact hsub.trans hwhole

theorem hadmdelta_lower :
    (8/137907 : ℝ) ≤ truncatedSixthLowerHadmdelta (1/1000) := by
  rw [(truncatedSixthMass_literal_integrals (by norm_num) (by norm_num)).2]
  have h := mul_le_mul_of_nonneg_left rectangle_integral_lower (by norm_num : (0 : ℝ) ≤ 4)
  norm_num at h ⊢
  exact h

theorem actual_count_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (truncatedSixthLowerFdelta (1/1000) + 8/137907 - ε) *
        wuSingularSeries N * N / log N ^ (2 : ℕ) ≤
      (truncatedSixthMass N ((N : ℝ) ^ truncatedSixthLowerAlpha)
        ((N : ℝ) ^ truncatedSixthLowerBeta) ((N : ℝ) ^ truncatedSixthLowerSigma)
        ((N : ℝ) ^ truncatedSixthLowerLambda) : ℝ) := by
  obtain ⟨T, hT4, hT⟩ := truncatedSixthClosure_actual_lower
    (δ := (1/1000 : ℝ)) (by norm_num) (by norm_num) hε
  refine ⟨T, hT4, ?_⟩
  intro N hN he
  have hc : truncatedSixthLowerFdelta (1/1000) + 8/137907 - ε ≤
      truncatedSixthLowerFdelta (1/1000) + truncatedSixthLowerHadmdelta (1/1000) - ε := by
    linarith [hadmdelta_lower]
  have hs := truncatedSixthClosure_scale_nonneg (hT4.trans hN)
  have h := mul_le_mul_of_nonneg_right hc hs
  have hmain : (truncatedSixthLowerFdelta (1/1000) + 8/137907 - ε) *
      wuSingularSeries N * N / log N ^ (2 : ℕ) ≤
      (truncatedSixthLowerFdelta (1/1000) + truncatedSixthLowerHadmdelta (1/1000) - ε) *
        wuSingularSeries N * N / log N ^ (2 : ℕ) := by
    simpa only [truncatedSixthMassScale, mul_div_assoc, mul_assoc] using h
  exact hmain.trans (hT N hN he)

end Wu2008DoubleSieve.TruncatedSixthPositiveGain

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SecondFunctionalSmallDelta

namespace Wu2008DoubleSieve.SecondFunctionalSmallDelta

open Set MeasureTheory SecondFunctionalParameters SecondFunctionalSignedCore

open SecondFunctionalRationalCost

open scoped Interval

theorem row4_D_strict {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/1000) :
    (1/60 : ℝ) < D row4 δ := by
  have hd : 0 < 1 - 2*δ := by linarith

  have hS := positiveKernel_original_strict_lower (a := row4.s) (b := row4.S)
    (by norm_num [row4]) (by norm_num [row4])
    (by norm_num [row4]) (by norm_num [row4])
  have hk := positiveKernel_original_strict_lower (a := row4.kappa3) (b := row4.kappa1)
    (by norm_num [row4]) (by norm_num [row4])
    (by norm_num [row4]) (by norm_num [row4])
  have hl := directedL_upper (c := row4.kappa2)
    (by norm_num [row4]) (by norm_num [row4])
  have hc := row4_cost_upper
  have hp0 : 0 ≤ 2 / (1 - 2*δ) := by positivity
  have hp1 : 2 / (1 - 2*δ) ≤ (2 : ℝ) / (1 - 2*(1/1000)) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have hcost := (mul_le_mul_of_nonneg_left hc hp0).trans
    (mul_le_mul_of_nonneg_right hp1 (by norm_num : (0 : ℝ) ≤ 31667784024997/755387500000000))
  norm_num only [row4] at hS hk hl hcost
  dsimp only [D, row4]
  norm_num at hS hk hl ⊢
  linarith only [hS, hk, hl, hcost]

theorem row4_H_strict {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/1000) :
    (1/300 : ℝ) < wuImprovementLimit true δ (5/2) := by
  have h := SecondFunctionalStrictMargins.actual_core_lower (3 : Fin 4) hδ (by linarith)
  change D row4 δ / 5 ≤ wuImprovementLimit true δ row4.s at h
  rw [(show row4.s = (5/2 : ℝ) by norm_num [row4])] at h
  linarith only [h, row4_D_strict hδ hδhi]

theorem H_strict {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/1000)
    (hs : 1 ≤ s) (hsHi : s ≤ 5/2) :
    (1/300 : ℝ) < wuImprovementLimit true δ s := by
  have hm := wuImprovementLimit_upper_antitone_initial hδ (by linarith)
    (show s ∈ Icc 1 3 from ⟨hs, by linarith⟩)
    (show (5/2 : ℝ) ∈ Icc 1 3 by norm_num) hsHi
  exact (row4_H_strict hδ hδhi).trans_le hm

theorem actual_kernel_integrable {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/1000) (hs : 2 ≤ s) (ht : s ≤ 7/2) :
    IntervalIntegrable (fun u => wuImprovementLimit true δ u / u)
      volume (s-1) (5/2) :=
  wuImprovementLimit_div_intervalIntegrable true hδ (by linarith)
    (by linarith) (by linarith) (by norm_num)

theorem h_strict {δ s : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/1000) (hs : 2 ≤ s) (ht : s < 7/2) :
    (7/2-s)/750 < wuImprovementLimit false δ s := by
  have hab : s-1 ≤ (5/2 : ℝ) := by linarith
  have hc : ContinuousOn (fun u : ℝ => (1/300 : ℝ)/u) (Icc (s-1) (5/2)) :=
    continuousOn_const.div continuousOn_id (fun u hu => by change u ≠ 0; linarith [hu.1])
  have hi := intervalIntegral.integral_mono_on hab
    (hc.intervalIntegrable_of_Icc hab) (actual_kernel_integrable hδ hδhi hs ht.le)
    (fun u hu => div_le_div_of_nonneg_right
      (H_strict hδ hδhi (by linarith [hu.1]) hu.2).le
      (by linarith [hu.1]))
  have he : (∫ u in (s-1)..(5/2 : ℝ), (1/300 : ℝ)/u) =
      (1/300 : ℝ) * ∫ u in (s-1)..(5/2 : ℝ), 1/u := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext u
    ring
  rw [he] at hi
  have hr := SecondFunctionalLowerPositive.reciprocal_integral_strict hs ht
  have hn := wuImprovementLimit_nonneg false (δ := δ) (s := (7/2 : ℝ))
    hδ (by linarith) (by norm_num) (by norm_num)
  have hx := wuImprovementLimit_lower_cross (δ := δ) (s := s)
    (t := (7/2 : ℝ)) hδ (by linarith) hs ht.le (by norm_num)
  norm_num only at hx
  linarith

end Wu2008DoubleSieve.SecondFunctionalSmallDelta

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthSmallDeltaGain

namespace Wu2008DoubleSieve.TruncatedSixthSmallDeltaGain

open Set Real MeasureTheory

open scoped Classical

theorem rectangle_geometry {δ x y : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/1000) (hx : x ∈ Icc (1/10 : ℝ) (11/100))
    (hy : y ∈ Icc (1/5 : ℝ) (21/100)) :
    truncatedSixthLowerAdmissibleRegion δ x y ∧
      truncatedSixthLowerS δ x y ∈ Icc (2 : ℝ) (1327/500) := by
  rcases hx with ⟨hx0, hx1⟩
  rcases hy with ⟨hy0, hy1⟩
  constructor
  · unfold truncatedSixthLowerAdmissibleRegion truncatedSixthLowerRegion
      truncatedSixthLowerAlpha truncatedSixthLowerBeta truncatedSixthLowerSigma
      truncatedSixthLowerC
    norm_num [truncatedSixthLowerAlpha]
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩,
      by linarith⟩
  · unfold truncatedSixthLowerS truncatedSixthLowerC truncatedSixthLowerAlpha
    constructor <;> norm_num <;> linarith

theorem rectangle_denominator {δ x y : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/1000) (hx : x ∈ Icc (1/10 : ℝ) (11/100))
    (hy : y ∈ Icc (1/5 : ℝ) (21/100)) :
    0 < x * y * (truncatedSixthLowerC δ - x - y) ∧
    x * y * (truncatedSixthLowerC δ - x - y) ≤
      (11/100 : ℝ) * (21/100) * (1/5) := by
  have hx0 : 0 < x := by linarith [hx.1]
  have hy0 : 0 < y := by linarith [hy.1]
  have hz0 : 0 < truncatedSixthLowerC δ - x - y := by
    unfold truncatedSixthLowerC
    linarith [hx.2, hy.2]
  have hz1 : truncatedSixthLowerC δ - x - y ≤ (1/5 : ℝ) := by
    unfold truncatedSixthLowerC
    linarith [hx.1, hy.1]
  exact ⟨mul_pos (mul_pos hx0 hy0) hz0,
    mul_le_mul (mul_le_mul hx.2 hy.2 hy0.le (by norm_num)) hz1 hz0.le
      (by norm_num)⟩

theorem rectangle_kernel_lower {δ x y : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/1000) (hx : x ∈ Icc (1/10 : ℝ) (11/100))
    (hy : y ∈ Icc (1/5 : ℝ) (21/100)) :
    (141/125000 : ℝ) / ((11/100) * (21/100) * (1/5)) ≤
      truncatedSixthMassHKernel δ (x,y) := by
  obtain ⟨ha, hs⟩ := rectangle_geometry hδ hδhi hx hy
  obtain ⟨hd0, hd1⟩ := rectangle_denominator hδ hδhi hx hy
  rw [truncatedSixthMassHKernel, ite_eq_left ha]
  have hsHi : truncatedSixthLowerS δ x y < (7/2 : ℝ) := by linarith [hs.2]
  have hh0 := SecondFunctionalSmallDelta.h_strict hδ hδhi hs.1 hsHi
  have hh : (141/125000 : ℝ) ≤ wuImprovementLimit false δ (truncatedSixthLowerS δ x y) := by
    linarith [hs.2]
  exact div_le_div₀ (by linarith) hh hd0 hd1

theorem rectangle_integral_lower {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/1000) :
    (1/10000 : ℝ) * ((141/125000) / ((11/100) * (21/100) * (1/5))) ≤
      ∫ v : ℝ × ℝ, truncatedSixthMassHKernel δ v := by
  let R : Set (ℝ × ℝ) := Icc (1/10 : ℝ) (11/100) ×ˢ Icc (1/5 : ℝ) (21/100)
  have hR : MeasurableSet R := measurableSet_Icc.prod measurableSet_Icc
  have hfin : volume R ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have hi := (truncatedSixthMass_kernels_integrable
    (δ := δ) hδ (by linarith)).2
  have hc : IntegrableOn (fun _ : ℝ × ℝ =>
      (141/125000 : ℝ) / ((11/100) * (21/100) * (1/5))) R :=
    integrableOn_const hfin
  have hsub := setIntegral_mono_on hc hi.integrableOn hR
    (fun v hv => rectangle_kernel_lower hδ hδhi hv.1 hv.2)
  have hnonneg : ∀ v : ℝ × ℝ, 0 ≤ truncatedSixthMassHKernel δ v :=
    fun v => (truncatedSixthMass_kernels_bounds hδ (by linarith) v).2.1
  have hwhole := setIntegral_le_integral (s := R) hi (Filter.Eventually.of_forall hnonneg)
  rw [setIntegral_const, smul_eq_mul] at hsub
  change volume.real (Icc (1/10 : ℝ) (11/100) ×ˢ Icc (1/5 : ℝ) (21/100)) * _ ≤ _ at hsub
  rw [TruncatedSixthPositiveGain.rectangle_area] at hsub
  exact hsub.trans hwhole

theorem hadmdelta_lower {δ : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/1000) :
    (47/481250 : ℝ) ≤ truncatedSixthLowerHadmdelta δ := by
  rw [(truncatedSixthMass_literal_integrals hδ (by linarith)).2]
  have h := mul_le_mul_of_nonneg_left (rectangle_integral_lower hδ hδhi) (by norm_num : (0 : ℝ) ≤ 4)
  norm_num at h ⊢
  exact h

end Wu2008DoubleSieve.TruncatedSixthSmallDeltaGain

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.TruncatedSixthSmallDeltaEndpoint

namespace Wu2008DoubleSieve.TruncatedSixthSmallDeltaGain

open Real

open scoped Classical

theorem actual_count_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (truncatedSixthLowerF6lin + 47/481250 - ε) *
        wuSingularSeries N * N / log N ^ (2 : ℕ) ≤
      (truncatedSixthMass N ((N : ℝ) ^ truncatedSixthLowerAlpha)
        ((N : ℝ) ^ truncatedSixthLowerBeta) ((N : ℝ) ^ truncatedSixthLowerSigma)
        ((N : ℝ) ^ truncatedSixthLowerLambda) : ℝ) := by
  obtain ⟨δ0, hδ0, _hδ0hi, hcount⟩ := truncatedSixthZeroDelta_actual_lower hε
  let δ : ℝ := min (δ0/2) (1/1000)
  have hδ : 0 < δ := lt_min (half_pos hδ0) (by norm_num)
  have hδhi : δ ≤ 1/1000 := min_le_right _ _
  have hδsmall : δ < δ0 := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨T, hT4, hT⟩ := hcount δ hδ hδsmall
  refine ⟨T, hT4, ?_⟩
  intro N hN he
  have hc : truncatedSixthLowerF6lin + 47/481250 - ε ≤
      truncatedSixthLowerF6lin + truncatedSixthLowerHadmdelta δ - ε := by
    linarith [hadmdelta_lower hδ hδhi]
  have hmain := mul_le_mul_of_nonneg_right hc
    (truncatedSixthClosure_scale_nonneg (hT4.trans hN))
  have hmain' : (truncatedSixthLowerF6lin + 47/481250 - ε) *
      wuSingularSeries N * N / log N ^ (2 : ℕ) ≤
      (truncatedSixthLowerF6lin + truncatedSixthLowerHadmdelta δ - ε) *
        wuSingularSeries N * N / log N ^ (2 : ℕ) := by
    simpa only [truncatedSixthMassScale, mul_div_assoc, mul_assoc] using hmain
  exact hmain'.trans (hT N hN he)

end Wu2008DoubleSieve.TruncatedSixthSmallDeltaGain

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.BaseLowerCounts

namespace Wu2008DoubleSieve.BaseLowerCounts

open Finset Set Filter Real

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem source_count_one (N : ℕ) (z : ℝ) :
    sourceSieveCount N 1 N z = sieveCount N 1 N z := by
  unfold sourceSieveCount sieveCount
  rw [sourceSieveCarrier_of_dvd_modulus N (one_dvd N)]

theorem phi_zero (N : ℕ) (δ s : ℝ) (W : Fin 0 → Finset ℕ) :
    wuBoxPhi N δ W s = (sieveCount N 1 N (wuLocalCutoff N δ 1 s) : ℝ) := by
  rw [wuBoxPhi_eq_tuple_sum]
  simp [Fintype.piFinset_of_isEmpty, Fin.prod_univ_zero, source_count_one]

theorem cutoff_exact {N : ℕ} {δ κ : ℝ} (hN : 0 < N)
    (hδ : δ < 1/2) :
    wuLocalCutoff N δ 1 ((1/2-δ)/κ) = (N : ℝ)^κ := by
  unfold wuLocalCutoff
  simp only [Nat.cast_one, div_one]
  rw [← rpow_mul (by positivity)]
  congr 1
  have hc : (1/2 : ℝ)-δ ≠ 0 := ne_of_gt (by linarith)
  rw [one_div_div]
  exact mul_div_cancel₀ κ hc

theorem fixed_delta_li {δ κ η : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hs : 1 ≤ (1/2-δ)/κ) (hs10 : (1/2-δ)/κ ≤ 10)
    (hη : 0 < η) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (wuLowerCoefficient ((1/2-δ)/κ) - η) *
        (4 * logarithmicIntegral N * wuSingularSeries N / ((1/2-δ)*log N)) ≤
      (sieveCount N 1 N ((N : ℝ)^κ) : ℝ) := by
  obtain ⟨T, hT⟩ := wuEventualImprovements_neg_mem false 1 le_rfl hδ hδhi hs hs10 hη
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN he
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hNT : T ≤ N := (le_max_right _ _).trans hN
  have h := hT N hNT hN4 he 0 (1 + log (N : ℝ)^(-4 : ℝ)) Fin.elim0
    (wuSourceBox_zero_depth 1 N δ hN4)
  change (wuLowerCoefficient ((1/2-δ)/κ) + -η) * _ ≤ _ at h
  rw [boxTheta_zero_depth, phi_zero, cutoff_exact (by omega) hδhi,
    log_rpow (by positivity : (0 : ℝ) < N)] at h
  simpa only [sub_eq_add_neg] using h

theorem trueLi_full_lower {N : ℕ} (hN : 4 ≤ N) :
    ((N : ℝ)-2)/log N ≤ logarithmicIntegral N := by
  have hli := box_trueLi_sub_lower (show (2 : ℝ) ≤ 2 by norm_num)
    (show (2 : ℝ) ≤ N by exact_mod_cast (show 2 ≤ N by omega))
  have hli2 : 0 ≤ logarithmicIntegral 2 :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 le_rfl (by norm_num)
  linarith

theorem normalized_li_lower {N : ℕ} {c b : ℝ} (hN : 4 ≤ N)
    (hc : 0 < c) (hb : 0 ≤ b) :
    (4*b/c)*(1-2/(N : ℝ))*wuSingularSeries N*N/log N^2 ≤
      b * (4*logarithmicIntegral N*wuSingularSeries N/(c*log N)) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hl : 0 < log (N : ℝ) :=
    log_pos (by exact_mod_cast (show 1 < N by omega))
  have hC := (wuSingularSeries_pos N (by omega)).le
  have h := mul_le_mul_of_nonneg_left (trueLi_full_lower hN)
    (show 0 ≤ b*4*wuSingularSeries N/(c*log N) by positivity)
  calc
    _ = b*4*wuSingularSeries N/(c*log N) * (((N : ℝ)-2)/log N) := by
      field_simp
    _ ≤ _ := h
    _ = _ := by ring

theorem coefficient_continuous {κ : ℝ} (hκ : 0 < κ) :
    ContinuousAt (fun δ : ℝ => 4 * wuLowerCoefficient ((1/2-δ)/κ) / (1/2-δ)) 0 := by
  have ha : ContinuousAt wuLowerCoefficient ((1/2-0)/κ) :=
    continuousOn_wuLowerCoefficient.continuousAt
      (isOpen_Ioi.mem_nhds (by change 0 < (1/2-0)/κ; positivity))
  have hd : ContinuousAt (fun δ : ℝ => 1 / 2 - δ) 0 :=
    continuousAt_const.sub continuousAt_id
  have hg : ContinuousAt (fun δ : ℝ => (1 / 2 - δ) / κ) 0 := hd.div_const κ
  have hn : ContinuousAt (fun δ : ℝ => 4 * wuLowerCoefficient ((1 / 2 - δ) / κ)) 0 :=
    continuousAt_const.mul (ha.comp (f := fun δ : ℝ => (1 / 2 - δ) / κ) hg)
  exact hn.div hd (by norm_num : (1 / 2 : ℝ) - 0 ≠ 0)

theorem choose_parameters {κ ε : ℝ} (hκlo : 1/20 ≤ κ) (hκhi : κ ≤ 1/4)
    (hε : 0 < ε) :
    ∃ δ η : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧ 0 < η ∧
      1 ≤ (1/2-δ)/κ ∧ (1/2-δ)/κ ≤ 10 ∧
      8*wuLowerCoefficient (1/(2*κ))-ε/2 <
        4*(wuLowerCoefficient ((1/2-δ)/κ)-η)/(1/2-δ) := by
  have hκ : 0 < κ := by linarith
  obtain ⟨r, hr, hnear⟩ := Metric.continuousAt_iff.mp (coefficient_continuous hκ)
    (ε/4) (by positivity)
  let δ : ℝ := min (r/2) (1/1000)
  have hδ : 0 < δ := lt_min (half_pos hr) (by norm_num)
  have hδhi : δ ≤ 1/1000 := min_le_right _ _
  have hδr : δ < r := (min_le_left _ _).trans_lt (by linarith)
  have hc : 0 < (1/2 : ℝ)-δ := by linarith
  have hd : dist δ 0 < r := by simpa [Real.dist_eq, abs_of_pos hδ] using hδr
  have hn := hnear hd
  rw [Real.dist_eq, abs_lt] at hn
  simp only [sub_zero] at hn
  have hf : 8*wuLowerCoefficient (1/(2*κ))-ε/4 <
      4*wuLowerCoefficient ((1/2-δ)/κ)/(1/2-δ) := by
    have he : 4*wuLowerCoefficient ((1/2 : ℝ)/κ)/(1/2) =
        8*wuLowerCoefficient (1/(2*κ)) := by
      rw [show (1/2 : ℝ)/κ = 1/(2*κ) by ring]
      ring
    linarith [he]
  refine ⟨δ, ε*(1/2-δ)/16, hδ, hδhi, by positivity, ?_, ?_, ?_⟩
  · apply (le_div_iff₀ hκ).mpr
    linarith
  · apply (div_le_iff₀ hκ).mpr
    linarith
  · have he : 4*(wuLowerCoefficient ((1/2-δ)/κ)-ε*(1/2-δ)/16)/(1/2-δ) =
        4*wuLowerCoefficient ((1/2-δ)/κ)/(1/2-δ)-ε/4 := by
      rw [mul_sub, sub_div]
      congr 1
      apply (div_eq_iff (ne_of_gt hc)).mpr
      ring
    rw [he]
    linarith

theorem actual_count_lower {κ ε : ℝ} (hκlo : 1/20 ≤ κ) (hκhi : κ ≤ 1/4)
    (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (8*wuLowerCoefficient (1/(2*κ))-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
        (sieveCount N 1 N ((N : ℝ)^κ) : ℝ) := by
  by_cases hzero : 8*wuLowerCoefficient (1/(2*κ))-ε ≤ 0
  · refine ⟨4, le_rfl, ?_⟩
    intro N hN _he
    have hs : 0 ≤ wuSingularSeries N * N / log N^(2 : ℕ) :=
      truncatedSixthClosure_scale_nonneg hN
    have h := mul_nonpos_of_nonpos_of_nonneg hzero hs
    have hn : (0 : ℝ) ≤ sieveCount N 1 N ((N : ℝ)^κ) := by
      unfold sieveCount
      positivity
    have h' : (8*wuLowerCoefficient (1/(2*κ))-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤ 0 := by
      simpa only [mul_div_assoc, mul_assoc] using h
    exact h'.trans hn
  · have htarget : 0 < 8*wuLowerCoefficient (1/(2*κ))-ε := lt_of_not_ge hzero
    obtain ⟨δ, η, hδ, hδhi, hη, hs, hs10, hclose⟩ := choose_parameters hκlo hκhi hε
    have hc : 0 < (1/2 : ℝ)-δ := by linarith
    let b := wuLowerCoefficient ((1/2-δ)/κ)-η
    let B := 4*b/(1/2-δ)
    have hB : 0 < B := by dsimp [B, b]; linarith
    have hb : 0 ≤ b := by
      have h := (lt_div_iff₀ hc).mp hB
      nlinarith
    obtain ⟨T, hT4, hT⟩ := fixed_delta_li hδ (by linarith) hs hs10 hη
    obtain ⟨M, hM⟩ := exists_nat_ge (4*B/ε)
    refine ⟨max T M, hT4.trans (le_max_left _ _), ?_⟩
    intro N hN he
    have hNT : T ≤ N := (le_max_left _ _).trans hN
    have hN4 : 4 ≤ N := hT4.trans hNT
    have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hMN : (M : ℝ) ≤ N := by exact_mod_cast ((le_max_right T M).trans hN)
    have hbudget : 4*B ≤ (N : ℝ)*ε := (div_le_iff₀ hε).mp (hM.trans hMN)
    have hsmall : B*(2/(N : ℝ)) ≤ ε/2 := by
      rw [← mul_div_assoc]
      apply (div_le_iff₀ hNr).mpr
      nlinarith
    have hcoef : 8*wuLowerCoefficient (1/(2*κ))-ε ≤ B*(1-2/(N : ℝ)) := by
      change 8*wuLowerCoefficient (1/(2*κ))-ε/2 < B at hclose
      nlinarith
    have hscale : 0 ≤ wuSingularSeries N * N / log N^(2 : ℕ) :=
      truncatedSixthClosure_scale_nonneg hN4
    have hmain := mul_le_mul_of_nonneg_right hcoef hscale
    have hmain' : (8*wuLowerCoefficient (1/(2*κ))-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
        B*(1-2/(N : ℝ))*wuSingularSeries N*N/log N^(2 : ℕ) := by
      simpa only [mul_div_assoc, mul_assoc] using hmain
    exact hmain'.trans ((normalized_li_lower hN4 hc hb).trans (hT N hNT he))

end Wu2008DoubleSieve.BaseLowerCounts

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.BaseLowerAssembly

namespace Wu2008DoubleSieve.BaseLowerCounts

open Real

open scoped Classical

theorem original_exponents :
    (1/20 : ℝ) ≤ truncatedSixthLowerAlpha ∧ truncatedSixthLowerAlpha ≤ 1/4 ∧
    (1/20 : ℝ) ≤ truncatedSixthLowerBeta ∧ truncatedSixthLowerBeta ≤ 1/4 := by
  norm_num [truncatedSixthLowerAlpha, truncatedSixthLowerBeta]

theorem first_second_actual_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta))-ε)*
        wuSingularSeries N*N/log N^(2 : ℕ) ≤
      3*(sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ) +
        (sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerBeta) : ℝ) := by
  obtain ⟨Tα, hTα4, hTα⟩ := actual_count_lower original_exponents.1
    original_exponents.2.1 (show 0 < ε/4 by positivity)
  obtain ⟨Tβ, _hTβ4, hTβ⟩ := actual_count_lower original_exponents.2.2.1
    original_exponents.2.2.2 (show 0 < ε/4 by positivity)
  refine ⟨max Tα Tβ, hTα4.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have hα := hTα N ((le_max_left _ _).trans hN) he
  have hβ := hTβ N ((le_max_right _ _).trans hN) he
  calc
    _ = 3*((8*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha))-ε/4)*
        wuSingularSeries N*N/log N^(2 : ℕ)) +
        (8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta))-ε/4)*
        wuSingularSeries N*N/log N^(2 : ℕ) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hα (by norm_num)) hβ

theorem first_second_sixth_actual_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta)) +
        truncatedSixthLowerF6lin + 47/481250-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
      3*(sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ) +
        (sieveCount N 1 N ((N : ℝ)^truncatedSixthLowerBeta) : ℝ) +
        (truncatedSixthMass N ((N : ℝ)^truncatedSixthLowerAlpha)
          ((N : ℝ)^truncatedSixthLowerBeta) ((N : ℝ)^truncatedSixthLowerSigma)
          ((N : ℝ)^truncatedSixthLowerLambda) : ℝ) := by
  obtain ⟨T12, hT124, hT12⟩ := first_second_actual_lower (show 0 < ε/2 by positivity)
  obtain ⟨T6, _hT64, hT6⟩ := TruncatedSixthSmallDeltaGain.actual_count_lower
    (show 0 < ε/2 by positivity)
  refine ⟨max T12 T6, hT124.trans (le_max_left _ _), ?_⟩
  intro N hN he
  have h12 := hT12 N ((le_max_left _ _).trans hN) he
  have h6 := hT6 N ((le_max_right _ _).trans hN) he
  calc
    _ = (24*wuLowerCoefficient (1/(2*truncatedSixthLowerAlpha)) +
        8*wuLowerCoefficient (1/(2*truncatedSixthLowerBeta))-ε/2)*
        wuSingularSeries N*N/log N^(2 : ℕ) +
        (truncatedSixthLowerF6lin+47/481250-ε/2)*
        wuSingularSeries N*N/log N^(2 : ℕ) := by ring
    _ ≤ _ := add_le_add h12 h6

end Wu2008DoubleSieve.BaseLowerCounts

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperCounts

namespace Wu2008DoubleSieve.SingleUpperCounts

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem sifted_selected_modulus {N p n : ℕ} {z : ℝ}
    (hp : p.Prime) (hz : z ≤ (p : ℝ)) :
    Sifted (p * N) n z ↔ Sifted N n z := by
  constructor
  · intro h q hq hc hqz
    apply h q hq (Nat.coprime_mul_iff_right.mpr ⟨?_, hc⟩) hqz
    exact (Nat.coprime_primes hq hp).mpr (by
      intro he
      subst q
      exact (not_lt_of_ge hz) hqz)
  · intro h q hq hc hqz
    exact h q hq (Nat.coprime_mul_iff_right.mp hc).2 hqz

theorem source_carrier {N p : ℕ} {z : ℝ} (hp : p.Prime) (hz : z ≤ (p : ℝ)) :
    sourceSieveCarrier N p (p * N) z = sieveCarrier N p N z := by
  rw [sourceSieveCarrier_of_dvd_modulus N (dvd_mul_right p N)]
  ext q
  simp only [sieveCarrier, mem_filter, sifted_selected_modulus hp hz]

theorem source_count {N p : ℕ} {z : ℝ} (hp : p.Prime) (hz : z ≤ (p : ℝ)) :
    sourceSieveCount N p (p * N) z = sieveCount N p N z := by
  unfold sourceSieveCount sieveCount
  rw [source_carrier hp hz]

theorem single_coeff (P : Finset ℕ) (d : ℕ) :
    convolutionCoeff (fun _ : Fin 1 => P) d = if d ∈ P then 1 else 0 := by
  have he : (Fintype.piFinset (fun _ : Fin 1 => P)).filter
      (fun t => ∏ j, t j = d) = if d ∈ P then {fun _ : Fin 1 => d} else ∅ := by
    ext t
    simp only [mem_filter, Fintype.mem_piFinset, Fin.prod_univ_one]
    by_cases hd : d ∈ P
    · simp only [ite_eq_left hd, mem_singleton]
      constructor
      · intro ht
        funext j
        have hj : j = 0 := Subsingleton.elim _ _
        simpa only [hj] using ht.2
      · rintro rfl
        exact ⟨fun _ => hd, rfl⟩
    · simp only [ite_eq_right hd, notMem_empty, iff_false, not_and]
      intro ht heq
      exact hd (heq ▸ ht 0)
  simp only [convolutionCoeff, he]
  split <;> simp

theorem single_support (P : Finset ℕ) :
    (Fintype.piFinset (fun _ : Fin 1 => P)).image (fun t => ∏ j, t j) = P := by
  ext d
  constructor
  · rintro hd
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
    simpa only [Fin.prod_univ_one] using Fintype.mem_piFinset.mp ht 0
  · intro hd
    exact mem_image.mpr ⟨fun _ => d, Fintype.mem_piFinset.mpr (fun _ => hd), by simp⟩

theorem single_weighted_sum (P : Finset ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ (Fintype.piFinset (fun _ : Fin 1 => P)).image (fun t => ∏ j, t j),
      (convolutionCoeff (fun _ : Fin 1 => P) d : ℝ) * f d) = ∑ p ∈ P, f p := by
  rw [single_support]
  apply sum_congr rfl
  intro d hd
  simp only [single_coeff, ite_eq_left hd, Nat.cast_one, one_mul]

noncomputable def U (N : ℕ) (r : ℝ) : ℤ :=
  ∑ p ∈ primeWindow N ((N : ℝ)^truncatedSixthLowerAlpha) ((N : ℝ)^r),
    sieveCount N p N ((N : ℝ)^truncatedSixthLowerAlpha)

noncomputable def main (N : ℕ) (δ r : ℝ) : ℝ :=
  ∑ p ∈ primeWindow N ((N : ℝ)^truncatedSixthLowerAlpha) ((N : ℝ)^r),
    (logarithmicIntegral N / (Nat.totient p : ℝ)) *
      ordinaryRosserMainSum true N p (wuVariableRosserLevel N δ p)
        ((N : ℝ)^truncatedSixthLowerAlpha)

noncomputable def remainder (N : ℕ) (δ r : ℝ) : ℝ :=
  ∑ p ∈ primeWindow N ((N : ℝ)^truncatedSixthLowerAlpha) ((N : ℝ)^r),
    ordinaryRosserRemainder true N p (wuVariableRosserLevel N δ p)
      ((N : ℝ)^truncatedSixthLowerAlpha)

theorem full_level_geometry {N p : ℕ} {δ r : ℝ}
    (hN : 2 ≤ N) (hδ : δ ≤ 1/100) (hr : r ≤ 1/3)
    (hp : p ∈ primeWindow N ((N : ℝ)^truncatedSixthLowerAlpha) ((N : ℝ)^r)) :
    1 < wuVariableRosserLevel N δ p ∧
      ((N : ℝ)^truncatedSixthLowerAlpha)^2 ≤ (N : ℝ)^(1/2-δ)/(p : ℝ) ∧
      (N : ℝ)^truncatedSixthLowerAlpha ≤ (wuVariableRosserLevel N δ p : ℝ) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by positivity
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_primeWindow.mp hp).1.pos
  have ha : 0 < truncatedSixthLowerAlpha := by norm_num [truncatedSixthLowerAlpha]
  have hz1 : 1 < (N : ℝ)^truncatedSixthLowerAlpha := one_lt_rpow hN1 ha
  have hpup := (mem_primeWindow.mp hp).2.2.2.le
  have he : 2*truncatedSixthLowerAlpha + r ≤ (1/2 : ℝ)-δ := by
    norm_num [truncatedSixthLowerAlpha] at *
    linarith
  have hzz : ((N : ℝ)^truncatedSixthLowerAlpha)^2 ≤ (N : ℝ)^(1/2-δ)/(p : ℝ) := by
    apply (le_div_iff₀ hp0).mpr
    calc
      _ ≤ ((N : ℝ)^truncatedSixthLowerAlpha)^2 * (N : ℝ)^r :=
        mul_le_mul_of_nonneg_left hpup (by positivity)
      _ = (N : ℝ)^(2*truncatedSixthLowerAlpha+r) := by
        rw [pow_two, ← rpow_add hN0, ← rpow_add hN0]
        congr 1
        ring
      _ ≤ _ := rpow_le_rpow_of_exponent_le hN1.le he
  have hzq : (N : ℝ)^truncatedSixthLowerAlpha ≤ (N : ℝ)^(1/2-δ)/(p : ℝ) :=
    (show (N : ℝ)^truncatedSixthLowerAlpha ≤ ((N : ℝ)^truncatedSixthLowerAlpha)^2 by nlinarith).trans hzz
  have hfloor : (N : ℝ)^(1/2-δ)/(p : ℝ) < (wuVariableRosserLevel N δ p : ℝ) := by
    unfold wuVariableRosserLevel
    exact_mod_cast Nat.lt_floor_add_one ((N : ℝ)^(1/2-δ)/(p : ℝ))
  refine ⟨?_, hzz, hzq.trans hfloor.le⟩
  exact_mod_cast hz1.trans (hzq.trans_lt hfloor)

theorem global_signed_bv {α δ A : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, ∀ N : ℕ, T ≤ N →
      ∀ P : Finset ℕ,
        (∀ p ∈ P, p.Prime ∧ p.Coprime N ∧ (N : ℝ)^α ≤ (p : ℝ)) →
      ∀ upper : Bool, ∀ D : ℕ → ℕ, ∀ z : ℕ → ℝ,
        (∀ p ∈ P, D p ≤ convolutionModulusCutoff N δ / p + 1) →
        |∑ p ∈ P, ordinaryRosserRemainder upper N p (D p) (z p)| ≤
          C * N / log (N : ℝ)^A := by
  obtain ⟨C, hC, T, hBV⟩ := convolution_bombieri_vinogradov 1 hα hδ hA
  refine ⟨C, hC, T, ?_⟩
  intro N hN P hP upper D z hD
  have hb := hBV N hN 1 le_rfl (fun _ => P) (fun _ p hp => hP p hp)
  have hs := convolutionRosserRemainder_le_AP (N := N) (Q := convolutionModulusCutoff N δ)
    (fun _ : Fin 1 => P) upper D z (by simpa only [single_support] using hD)
  rw [convolutionRosserRemainder, single_weighted_sum] at hs
  exact hs.trans hb

end Wu2008DoubleSieve.SingleUpperCounts

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperHighDensity

namespace Wu2008DoubleSieve.SingleUpperCounts

open Finset Real Filter

open scoped Classical Topology

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem primeWindow_selected_modulus {N p : ℕ} {z : ℝ}
    (hp : p.Prime) (hz : z ≤ (p : ℝ)) :
    primeWindow (p * N) 0 z = primeWindow N 0 z := by
  ext q
  simp only [mem_primeWindow]
  constructor
  · rintro ⟨hq, hc, hq0, hqz⟩
    exact ⟨hq, (Nat.coprime_mul_iff_right.mp hc).2, hq0, hqz⟩
  · rintro ⟨hq, hc, hq0, hqz⟩
    refine ⟨hq, Nat.coprime_mul_iff_right.mpr ⟨?_, hc⟩, hq0, hqz⟩
    exact (Nat.coprime_primes hq hp).mpr (by
      intro he
      subst q
      exact (not_lt_of_ge hz) hqz)

theorem localProduct_selected_modulus {N p : ℕ} {z : ℝ}
    (hp : p.Prime) (hz : z ≤ (p : ℝ)) :
    localSieveProduct (p*N) z = localSieveProduct N z := by
  simp only [localSieveProduct, localSievePrimes_eq_primeWindow,
    primeWindow_selected_modulus hp hz]

theorem prime_s_exact {N p : ℕ} {δ : ℝ} (hN : 2 ≤ N) (hp : 0 < p) :
    log ((N : ℝ)^(1/2-δ)/(p : ℝ)) /
        log ((N : ℝ)^truncatedSixthLowerAlpha) =
      ((1/2-δ)-log (p : ℝ)/log (N : ℝ))/truncatedSixthLowerAlpha := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hlog : log (N : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hN)).ne'
  have ha : truncatedSixthLowerAlpha ≠ 0 := by norm_num [truncatedSixthLowerAlpha]
  rw [log_div (rpow_pos_of_pos hN0 _).ne' hp0.ne', log_rpow hN0, log_rpow hN0]
  field_simp

theorem high_prime_s_bounds {N p : ℕ} {δ r : ℝ}
    (hN : 2 ≤ N) (hδ : 0 ≤ δ) (hδhi : δ ≤ 1/100) (hr : r ≤ 1/3)
    (hp : p ∈ primeWindow N ((N : ℝ)^truncatedSixthLowerAlpha) ((N : ℝ)^r))
    (hhigh : (N : ℝ)^((1/2-δ)/2) ≤ (p : ℝ)) :
    3/2 ≤ ((1/2-δ)-log (p : ℝ)/log (N : ℝ))/truncatedSixthLowerAlpha ∧
      ((1/2-δ)-log (p : ℝ)/log (N : ℝ))/truncatedSixthLowerAlpha ≤ 4 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_primeWindow.mp hp).1.pos
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  have ha : 0 < truncatedSixthLowerAlpha := by norm_num [truncatedSixthLowerAlpha]
  have hup : log (p : ℝ)/log (N : ℝ) ≤ r := by
    apply (div_le_iff₀ hlog).mpr
    have h := log_le_log hp0 (mem_primeWindow.mp hp).2.2.2.le
    rwa [log_rpow hN0] at h
  have hlo : (1/2-δ)/2 ≤ log (p : ℝ)/log (N : ℝ) := by
    apply (le_div_iff₀ hlog).mpr
    have h := log_le_log (rpow_pos_of_pos hN0 _) hhigh
    rwa [log_rpow hN0] at h
  constructor
  · apply (le_div_iff₀ ha).mpr
    norm_num [truncatedSixthLowerAlpha] at *
    linarith
  · apply (div_le_iff₀ ha).mpr
    norm_num [truncatedSixthLowerAlpha] at *
    linarith

theorem high_prime_density {δ ρ : ℝ}
    (hδ : 0 ≤ δ) (hδhi : δ ≤ 1/100) (hρ : 0 < ρ) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ r : ℝ, r ≤ 1/3 →
      ∀ p ∈ primeWindow N ((N : ℝ)^truncatedSixthLowerAlpha) ((N : ℝ)^r),
        (N : ℝ)^((1/2-δ)/2) ≤ (p : ℝ) →
        ordinaryRosserMainSum true N p (wuVariableRosserLevel N δ p)
            ((N : ℝ)^truncatedSixthLowerAlpha) ≤
          (jr1965F (((1/2-δ)-log (p : ℝ)/log (N : ℝ))/truncatedSixthLowerAlpha)+ρ) *
            localSieveProduct N ((N : ℝ)^truncatedSixthLowerAlpha) := by
  obtain ⟨Z, hZ⟩ := ordinaryRosser_upper_density_canonical_extended_local hρ
  have ha : 0 < truncatedSixthLowerAlpha := by norm_num [truncatedSixthLowerAlpha]
  have ht : Tendsto (fun N : ℕ => (N : ℝ)^truncatedSixthLowerAlpha) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  obtain ⟨T, hT⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (max Z 2)))
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN he r hr p hp hhigh
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hz := hT N ((le_max_right _ _).trans hN)
  have hp0 := (mem_primeWindow.mp hp).1.pos
  have hs := high_prime_s_bounds (by omega) hδ hδhi hr hp hhigh
  have hlevel : 0 < (N : ℝ)^(1/2-δ)/(p : ℝ) := by positivity
  have hb := hZ N p he ((N : ℝ)^truncatedSixthLowerAlpha)
    ((N : ℝ)^(1/2-δ)/(p : ℝ))
    (((1/2-δ)-log (p : ℝ)/log (N : ℝ))/truncatedSixthLowerAlpha)
    ((le_max_left _ _).trans hz) ((le_max_right _ _).trans hz)
    hlevel (prime_s_exact (by omega) hp0).symm hs.1 hs.2
  rw [localProduct_selected_modulus (mem_primeWindow.mp hp).1 (mem_primeWindow.mp hp).2.2.1] at hb
  exact hb

end Wu2008DoubleSieve.SingleUpperCounts

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperSplice

namespace Wu2008DoubleSieve.SingleUpperSplice

open Finset Real Filter SingleUpperCounts

open scoped Classical Topology

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

noncomputable def lowPrimes (N : ℕ) (δ r : ℝ) : Finset ℕ :=
  (primeWindow N ((N : ℝ)^truncatedSixthLowerAlpha) ((N : ℝ)^r)).filter
    (fun p => (p : ℝ) < (N : ℝ)^((1/2-δ)/2))

noncomputable def highPrimes (N : ℕ) (δ r : ℝ) : Finset ℕ :=
  (primeWindow N ((N : ℝ)^truncatedSixthLowerAlpha) ((N : ℝ)^r)).filter
    (fun p => (N : ℝ)^((1/2-δ)/2) ≤ (p : ℝ))

noncomputable def lowCount (N : ℕ) (δ r : ℝ) : ℝ :=
  ∑ p ∈ lowPrimes N δ r, (sieveCount N p N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ)

noncomputable def highDensityMass (N : ℕ) (δ ρ r : ℝ) : ℝ :=
  ∑ p ∈ highPrimes N δ r,
    (logarithmicIntegral N / (Nat.totient p : ℝ)) *
      ((jr1965F (((1/2-δ)-log (p : ℝ)/log (N : ℝ))/truncatedSixthLowerAlpha)+ρ) *
        localSieveProduct N ((N : ℝ)^truncatedSixthLowerAlpha))

theorem count_split (N : ℕ) (δ r : ℝ) :
    (U N r : ℝ) = lowCount N δ r +
      ∑ p ∈ highPrimes N δ r,
        (sieveCount N p N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ) := by
  unfold U lowCount lowPrimes highPrimes
  rw [Int.cast_sum]
  simpa only [not_lt] using (sum_filter_add_sum_filter_not
    (primeWindow N ((N : ℝ)^truncatedSixthLowerAlpha) ((N : ℝ)^r))
    (fun p => (p : ℝ) < (N : ℝ)^((1/2-δ)/2))
    (fun p => (sieveCount N p N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ))).symm

theorem masked_remainder_small {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ P : Finset ℕ,
      (∀ p ∈ P, p.Prime ∧ p.Coprime N ∧
        (N : ℝ)^truncatedSixthLowerAlpha ≤ (p : ℝ)) →
      |∑ p ∈ P, ordinaryRosserRemainder true N p (wuVariableRosserLevel N δ p)
        ((N : ℝ)^truncatedSixthLowerAlpha)| ≤ ε * truncatedSixthMassScale N := by
  have ha : 0 < truncatedSixthLowerAlpha := by norm_num [truncatedSixthLowerAlpha]
  obtain ⟨C, hC, T, hBV⟩ := global_signed_bv ha hδ (show (0 : ℝ) < 3 by norm_num)
  have hC1 := wuSingularSeries_pos 1 (by norm_num)
  have ht : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (ht.eventually (eventually_ge_atTop (C/(ε*wuSingularSeries 1))))
  refine ⟨max 4 (max T M), le_max_left _ _, ?_⟩
  intro N hN P hP
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hNT : T ≤ N := (le_max_left T M).trans ((le_max_right _ _).trans hN)
  have hNM : M ≤ N := (le_max_right T M).trans ((le_max_right _ _).trans hN)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hseries : wuSingularSeries 1 ≤ wuSingularSeries N :=
    wuSingularSeries_le_of_dvd (by norm_num) (by omega) (one_dvd N)
  have hbudget : C / log (N : ℝ) ≤ ε * wuSingularSeries N := by
    apply (div_le_iff₀ hlog).mpr
    have h := (div_le_iff₀ (mul_pos hε hC1)).mp (hM N hNM)
    have hs := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hseries hε.le) hlog.le
    nlinarith
  have hb := hBV N hNT P hP true (wuVariableRosserLevel N δ)
    (fun _ => (N : ℝ)^truncatedSixthLowerAlpha)
    (fun p _ => (wuVariableRosserLevel_eq_combined N p δ).le)
  have hb' : |∑ p ∈ P, ordinaryRosserRemainder true N p (wuVariableRosserLevel N δ p)
      ((N : ℝ)^truncatedSixthLowerAlpha)| ≤ C * N / log (N : ℝ)^(3 : ℕ) := by
    convert hb using 1
    norm_num
  calc
    _ ≤ C * N / log (N : ℝ)^(3 : ℕ) := hb'
    _ = (C / log (N : ℝ)) * ((N : ℝ)/log (N : ℝ)^(2 : ℕ)) := by ring
    _ ≤ (ε * wuSingularSeries N) * ((N : ℝ)/log (N : ℝ)^(2 : ℕ)) :=
      mul_le_mul_of_nonneg_right hbudget (by positivity)
    _ = _ := by unfold truncatedSixthMassScale; ring

theorem high_finite_upper {N : ℕ} {δ r : ℝ}
    (hN : 2 ≤ N) (hδ : δ ≤ 1/100) (hr : r ≤ 1/3) :
    (∑ p ∈ highPrimes N δ r,
      (sieveCount N p N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ)) ≤
    (∑ p ∈ highPrimes N δ r,
      (logarithmicIntegral N / (Nat.totient p : ℝ)) *
        ordinaryRosserMainSum true N p (wuVariableRosserLevel N δ p)
          ((N : ℝ)^truncatedSixthLowerAlpha)) +
    ∑ p ∈ highPrimes N δ r,
      ordinaryRosserRemainder true N p (wuVariableRosserLevel N δ p)
        ((N : ℝ)^truncatedSixthLowerAlpha) := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hpw := (mem_filter.mp hp).1
  have hg := full_level_geometry hN hδ hr hpw
  rw [← source_count (mem_primeWindow.mp hpw).1 (mem_primeWindow.mp hpw).2.2.1]
  exact ordinaryRosser_upper_finite hg.1 hg.2.2

theorem actual_low_high_upper {δ ρ ε : ℝ} (hδ : 0 < δ)
    (hδhi : δ ≤ 1/100) (hρ : 0 < ρ) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ r : ℝ, r ≤ 1/3 →
      (U N r : ℝ) ≤ lowCount N δ r + highDensityMass N δ ρ r +
        ε * truncatedSixthMassScale N := by
  obtain ⟨TB, hTB4, hBV⟩ := masked_remainder_small hδ hε
  obtain ⟨TD, _, hD⟩ := high_prime_density hδ.le hδhi hρ
  refine ⟨max TB TD, hTB4.trans (le_max_left _ _), ?_⟩
  intro N hN he r hr
  have hNB : TB ≤ N := (le_max_left _ _).trans hN
  have hND : TD ≤ N := (le_max_right _ _).trans hN
  have hN4 := hTB4.trans hNB
  have hli : 0 ≤ logarithmicIntegral N :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0 le_rfl
      (by exact_mod_cast (show 2 ≤ N by omega))
  have hmain : (∑ p ∈ highPrimes N δ r,
      (logarithmicIntegral N / (Nat.totient p : ℝ)) *
        ordinaryRosserMainSum true N p (wuVariableRosserLevel N δ p)
          ((N : ℝ)^truncatedSixthLowerAlpha)) ≤ highDensityMass N δ ρ r := by
    apply sum_le_sum
    intro p hp
    exact mul_le_mul_of_nonneg_left
      (hD N hND he r hr p (mem_filter.mp hp).1 (mem_filter.mp hp).2)
      (div_nonneg hli (Nat.cast_nonneg _))
  have hrem := hBV N hNB (highPrimes N δ r) (fun p hp =>
    ⟨(mem_primeWindow.mp (mem_filter.mp hp).1).1,
     (mem_primeWindow.mp (mem_filter.mp hp).1).2.1,
     (mem_primeWindow.mp (mem_filter.mp hp).1).2.2.1⟩)
  have hf := high_finite_upper (δ := δ) (r := r) (by omega : 2 ≤ N) hδhi hr
  rw [count_split N δ r]
  linarith [le_abs_self (∑ p ∈ highPrimes N δ r,
    ordinaryRosserRemainder true N p (wuVariableRosserLevel N δ p)
      ((N : ℝ)^truncatedSixthLowerAlpha))]

end Wu2008DoubleSieve.SingleUpperSplice

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.SingleUpperLowPacking

namespace Wu2008DoubleSieve.SingleUpperLowPacking

open Finset Real Filter SingleUpperCounts SingleUpperSplice

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem count_le_source (N p : ℕ) (z : ℝ) :
    (sieveCount N p N z : ℝ) ≤ (sourceSieveCount N p (p*N) z : ℝ) := by
  unfold sieveCount sourceSieveCount
  rw [sourceSieveCarrier_of_dvd_modulus N (dvd_mul_right p N)]
  apply Int.cast_le.mpr
  apply Int.ofNat_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hnc, hs⟩ := mem_filter.mp hn
  apply mem_filter.mpr
  refine ⟨hnc, hs.1, hs.2.1, ?_⟩
  intro q hq hc hqz
  exact hs.2.2 q hq (Nat.coprime_mul_iff_right.mp hc).2 hqz

theorem phi_single (N : ℕ) (δ s : ℝ) (P : Finset ℕ) :
    wuBoxPhi N δ (fun _ : Fin 1 => P) s =
      ∑ p ∈ P, (sourceSieveCount N p (p*N) (wuLocalCutoff N δ p s) : ℝ) := by
  unfold wuBoxPhi convolutionSieveCount
  exact single_weighted_sum P _

theorem cell_cutoff_le {N p : ℕ} {δ a : ℝ}
    (hN : 2 ≤ N) (hp : 0 < p) (ha : a < 1/2-δ)
    (hpa : (N : ℝ)^a ≤ (p : ℝ)) :
    wuLocalCutoff N δ p (((1/2-δ)-a)/truncatedSixthLowerAlpha) ≤
      (N : ℝ)^truncatedSixthLowerAlpha := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have ha0 : 0 < truncatedSixthLowerAlpha := by norm_num [truncatedSixthLowerAlpha]
  have hs : 0 < ((1/2-δ)-a)/truncatedSixthLowerAlpha := div_pos (sub_pos.mpr ha) ha0
  have hquot : (N : ℝ)^(1/2-δ)/(p : ℝ) ≤ (N : ℝ)^((1/2-δ)-a) := by
    calc
      _ ≤ (N : ℝ)^(1/2-δ)/(N : ℝ)^a :=
        div_le_div_of_nonneg_left (rpow_nonneg hN0.le _) (rpow_pos_of_pos hN0 _) hpa
      _ = _ := (rpow_sub hN0 _ _).symm
  unfold wuLocalCutoff
  calc
    _ ≤ ((N : ℝ)^((1/2-δ)-a))^(1/(((1/2-δ)-a)/truncatedSixthLowerAlpha)) :=
      rpow_le_rpow (by positivity) hquot (by positivity)
    _ = _ := by
      rw [← rpow_mul hN0.le]
      congr 1
      rw [one_div_div, mul_div_cancel₀ _ (sub_pos.mpr ha).ne']

theorem cell_upper {δ η : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hη : 0 < η) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ Δ : ℝ, 1 + log (N : ℝ)^(-4 : ℝ) ≤ Δ →
        Δ < 1 + 2*log (N : ℝ)^(-4 : ℝ) →
      ∀ a b : ℝ, truncatedSixthLowerAlpha/2 ≤ a → a ≤ b → b ≤ (1/2-δ)/2 →
        (N : ℝ)^b / Δ = (N : ℝ)^a →
      (∑ p ∈ primeWindow N ((N : ℝ)^a) ((N : ℝ)^b),
        (sieveCount N p N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ)) ≤
      (wuUpperCoefficient (((1/2-δ)-a)/truncatedSixthLowerAlpha)+η) *
        boxTheta N ((N : ℝ)^(1/2-δ))
          (convolutionWuWindows N Δ (fun _ : Fin 1 => (N : ℝ)^b)) := by
  obtain ⟨T, hT⟩ := wu_boxPhi_upper_source_bounded 1 le_rfl hδ (by linarith) hη
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN he Δ hΔlo hΔhi a b ha hab hb hcell
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hNT : T ≤ N := (le_max_right _ _).trans hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have has : a < 1/2-δ := by linarith
  have hs : 1 ≤ ((1/2-δ)-a)/truncatedSixthLowerAlpha := by
    apply (le_div_iff₀ (by norm_num [truncatedSixthLowerAlpha])).mpr
    norm_num [truncatedSixthLowerAlpha] at *
    linarith
  have hs10 : ((1/2-δ)-a)/truncatedSixthLowerAlpha ≤ 10 := by
    apply (div_le_iff₀ (by norm_num [truncatedSixthLowerAlpha])).mpr
    norm_num [truncatedSixthLowerAlpha] at *
    linarith
  have hv : ∀ _j : Fin 1, (N : ℝ)^(δ^(1+1)) ≤ (N : ℝ)^b := by
    intro _j
    apply rpow_le_rpow_of_exponent_le hN1
    have hd : δ^2 ≤ (1/100 : ℝ)^2 := pow_le_pow_left₀ hδ.le hδhi 2
    norm_num [truncatedSixthLowerAlpha] at *
    linarith
  have hpref : boxSquaredPrefixes ((N : ℝ)^(1/2-δ)) (fun _ : Fin 1 => (N : ℝ)^b) := by
    intro j
    have hj : j = 0 := Subsingleton.elim _ _
    subst j
    simp
    rw [pow_two, ← rpow_add hN0]
    exact rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hbox := (hT N hNT he 1 le_rfl Δ hΔlo hΔhi
    (fun _ => (N : ℝ)^b) (fun _ _ _ => le_rfl) hv hpref
    (((1/2-δ)-a)/truncatedSixthLowerAlpha) hs hs10).1
  have hw : convolutionWuWindows N Δ (fun _ : Fin 1 => (N : ℝ)^b) =
      (fun _ : Fin 1 => primeWindow N ((N : ℝ)^a) ((N : ℝ)^b)) := by
    funext j
    simp only [convolutionWuWindows, hcell]
  change _ ≤ (wuUpperCoefficient (((1/2-δ)-a)/truncatedSixthLowerAlpha)+η)*_ at hbox
  apply le_trans _ hbox
  rw [hw, phi_single]
  apply sum_le_sum
  intro p hp
  exact (count_le_source N p _).trans (by
    exact_mod_cast sourceSieveCount_antitone N p (p*N)
      (cell_cutoff_le (by omega) (mem_primeWindow.mp hp).1.pos has (mem_primeWindow.mp hp).2.2.1))

noncomputable def packingMass (N : ℕ) (δ η Δ a : ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n,
    (wuUpperCoefficient (((1/2-δ)-gamma5GainPoint N Δ a j)/truncatedSixthLowerAlpha)+η) *
      boxTheta N ((N : ℝ)^(1/2-δ))
        (convolutionWuWindows N Δ (fun _ : Fin 1 => gamma5GainEnd N Δ a j))

theorem grid_sum {N : ℕ} {Δ : ℝ} (hN : 2 ≤ N) (hΔ : 1 < Δ)
    (a : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ primeWindow N ((N : ℝ)^a) ((N : ℝ)^gamma5GainPoint N Δ a n), f p) =
      ∑ j ∈ range n, ∑ p ∈ primeWindow N
        ((N : ℝ)^gamma5GainPoint N Δ a j)
        ((N : ℝ)^gamma5GainPoint N Δ a (j+1)), f p := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  simp_rw [gamma5Gain_point_power hNr hΔ]
  have h := reboxingAlpha_sum_partition (rpow_pos_of_pos (by linarith : (0 : ℝ) < N) a)
    hΔ N n f (t := 1)
  simpa only [reboxingAlpha_zero, div_one, rpow_one, Nat.cast_add, Nat.cast_one] using h

theorem grid_upper {δ η : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hη : 0 < η) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ Δ : ℝ, 1 + log (N : ℝ)^(-4 : ℝ) ≤ Δ →
        Δ < 1 + 2*log (N : ℝ)^(-4 : ℝ) →
      ∀ a : ℝ, ∀ n : ℕ, truncatedSixthLowerAlpha/2 ≤ a →
        gamma5GainPoint N Δ a n ≤ (1/2-δ)/2 →
      (∑ p ∈ primeWindow N ((N : ℝ)^a) ((N : ℝ)^gamma5GainPoint N Δ a n),
        (sieveCount N p N ((N : ℝ)^truncatedSixthLowerAlpha) : ℝ)) ≤
        packingMass N δ η Δ a n := by
  obtain ⟨T, hT4, hT⟩ := cell_upper hδ hδhi hη
  refine ⟨T, hT4, ?_⟩
  intro N hN he Δ hΔlo hΔhi a n ha hn
  have hN4 := hT4.trans hN
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 2 ≤ N by omega)
  have hΔ : 1 < Δ := by
    have hp : 0 < log (N : ℝ)^(-4 : ℝ) := rpow_pos_of_pos (log_pos hNr) _
    linarith
  have hm := (gamma5Gain_point_strictMono hNr hΔ a).monotone
  rw [grid_sum (by omega) hΔ]
  apply sum_le_sum
  intro j hj
  have hjn : j+1 ≤ n := by have := mem_range.mp hj; omega
  have haj : a ≤ gamma5GainPoint N Δ a j := by
    simpa only [gamma5GainPoint, Nat.cast_zero, zero_mul, add_zero] using hm (Nat.zero_le j)
  exact hT N hN he Δ hΔlo hΔhi _ _ (ha.trans haj) (hm (by omega))
    ((hm hjn).trans hn) (gamma5Gain_end_lower hNr hΔ a j)

noncomputable def packingSize (N : ℕ) (δ Δ : ℝ) : ℕ :=
  ⌊(((1/2-δ)/2-truncatedSixthLowerAlpha)/gamma5GainStep N Δ)⌋₊ + 1

noncomputable def packingStart (N : ℕ) (δ Δ : ℝ) : ℝ :=
  (1/2-δ)/2 - (packingSize N δ Δ : ℝ)*gamma5GainStep N Δ

theorem packing_endpoint (N : ℕ) (δ Δ : ℝ) :
    gamma5GainPoint N Δ (packingStart N δ Δ) (packingSize N δ Δ) = (1/2-δ)/2 := by
  unfold gamma5GainPoint packingStart
  ring

theorem packing_start_bounds {N : ℕ} {δ Δ : ℝ}
    (hN : 2 ≤ N) (hδ : δ ≤ 1/100) (hΔ : 1 < Δ) :
    truncatedSixthLowerAlpha-gamma5GainStep N Δ ≤ packingStart N δ Δ ∧
      packingStart N δ Δ < truncatedSixthLowerAlpha := by
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN
  have hs := gamma5Gain_step_pos hNr hΔ
  have hl : 0 ≤ (1/2-δ)/2-truncatedSixthLowerAlpha := by
    norm_num [truncatedSixthLowerAlpha] at *
    linarith
  have hf := (le_div_iff₀ hs).mp (Nat.floor_le (div_nonneg hl hs.le))
  have hc := (div_lt_iff₀ hs).mp
    (Nat.lt_floor_add_one (((1/2-δ)/2-truncatedSixthLowerAlpha)/gamma5GainStep N Δ))
  unfold packingStart packingSize
  push_cast
  constructor <;> linarith

theorem mesh_small {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ Δ : ℝ, 1 + log (N : ℝ)^(-4 : ℝ) ≤ Δ →
        Δ < 1 + 2*log (N : ℝ)^(-4 : ℝ) →
        gamma5GainStep N Δ ≤ ε := by
  have ht : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (ht.eventually (eventually_ge_atTop (max 1 (3/ε))))
  refine ⟨max 4 M, le_max_left _ _, ?_⟩
  intro N hN Δ hΔlo hΔhi
  have hl := hM N ((le_max_right _ _).trans hN)
  have hl1 : 1 ≤ log (N : ℝ) := (le_max_left _ _).trans hl
  have hsmall := rpow_le_one_of_one_le_of_nonpos hl1 (by norm_num : (-4 : ℝ) ≤ 0)
  have hΔ0 : 0 < Δ := by
    have hp := rpow_nonneg (le_trans (by norm_num) hl1) (-4 : ℝ)
    linarith
  have hlogΔ : log Δ ≤ 3 := (log_le_sub_one_of_pos hΔ0).trans (by linarith)
  unfold gamma5GainStep
  apply (div_le_iff₀ (by linarith : 0 < log (N : ℝ))).mpr
  have hb := (div_le_iff₀ hε).mp ((le_max_right _ _).trans hl)
  nlinarith

theorem low_packing_upper {δ η : ℝ} (hδ : 0 < δ) (hδhi : δ ≤ 1/100) (hη : 0 < η) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ Δ : ℝ, 1 + log (N : ℝ)^(-4 : ℝ) ≤ Δ →
        Δ < 1 + 2*log (N : ℝ)^(-4 : ℝ) → ∀ r : ℝ,
      lowCount N δ r ≤
        packingMass N δ η Δ (packingStart N δ Δ) (packingSize N δ Δ) := by
  obtain ⟨TG, hTG4, hG⟩ := grid_upper hδ hδhi hη
  obtain ⟨TM, _, hM⟩ := mesh_small (show 0 < truncatedSixthLowerAlpha/2 by
    norm_num [truncatedSixthLowerAlpha])
  refine ⟨max TG TM, hTG4.trans (le_max_left _ _), ?_⟩
  intro N hN he Δ hΔlo hΔhi r
  have hNG : TG ≤ N := (le_max_left _ _).trans hN
  have hNM : TM ≤ N := (le_max_right _ _).trans hN
  have hN4 := hTG4.trans hNG
  have hNr : (1 : ℝ) < N := by exact_mod_cast (show 2 ≤ N by omega)
  have hΔ : 1 < Δ := by
    have hp : 0 < log (N : ℝ)^(-4 : ℝ) := rpow_pos_of_pos (log_pos hNr) _
    linarith
  have hb := packing_start_bounds (by omega : 2 ≤ N) hδhi hΔ
  have hm := hM N hNM Δ hΔlo hΔhi
  have hg := hG N hNG he Δ hΔlo hΔhi (packingStart N δ Δ) (packingSize N δ Δ)
    (by linarith) ((packing_endpoint N δ Δ).le)
  rw [packing_endpoint] at hg
  apply le_trans _ hg
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    have hw := mem_primeWindow.mp (mem_filter.mp hp).1
    exact mem_primeWindow.mpr ⟨hw.1, hw.2.1,
      (rpow_le_rpow_of_exponent_le hNr.le hb.2.le).trans hw.2.2.1,
      (mem_filter.mp hp).2⟩
  · intro p _ _
    unfold sieveCount
    positivity

end Wu2008DoubleSieve.SingleUpperLowPacking

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FifthPairGeometry

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

noncomputable def fifthPairLabels (N : ℕ) : Finset (ℕ × ℕ) :=
  ((primeWindow N ((N : ℝ) ^ truncatedSixthLowerAlpha)
    ((N : ℝ) ^ truncatedSixthLowerBeta)) ×ˢ
   (primeWindow N ((N : ℝ) ^ truncatedSixthLowerAlpha)
    ((N : ℝ) ^ truncatedSixthLowerBeta))).filter (fun t => t.1 < t.2)

noncomputable def fifthPairCount (N : ℕ) : ℤ :=
  ∑ q ∈ primeWindow N ((N : ℝ) ^ truncatedSixthLowerAlpha)
    ((N : ℝ) ^ truncatedSixthLowerBeta),
    ∑ p ∈ primeWindow N ((N : ℝ) ^ truncatedSixthLowerAlpha) (q : ℝ),
      sieveCount N (p * q) N ((N : ℝ) ^ truncatedSixthLowerAlpha)

noncomputable def fifthPairFdelta (δ : ℝ) : ℝ :=
  4 * ∫ y in truncatedSixthLowerAlpha..truncatedSixthLowerBeta,
    ∫ x in truncatedSixthLowerAlpha..y,
      wuLowerCoefficient (truncatedSixthLowerS δ x y) /
        (x * y * (truncatedSixthLowerC δ - x - y))

noncomputable def fifthPairFlin : ℝ := fifthPairFdelta 0

theorem fifthPair_sum_eq (N : ℕ) (f : ℕ × ℕ → ℝ) :
    (∑ t ∈ fifthPairLabels N, f t) =
    ∑ q ∈ primeWindow N ((N : ℝ) ^ truncatedSixthLowerAlpha)
      ((N : ℝ) ^ truncatedSixthLowerBeta),
      ∑ p ∈ primeWindow N ((N : ℝ) ^ truncatedSixthLowerAlpha) (q : ℝ), f (p,q) := by
  unfold fifthPairLabels
  rw [sum_filter, sum_product, sum_comm]
  apply sum_congr rfl
  intro q hq
  have hwin : (primeWindow N ((N : ℝ) ^ truncatedSixthLowerAlpha)
      ((N : ℝ) ^ truncatedSixthLowerBeta)).filter (fun p => p < q) =
      primeWindow N ((N : ℝ) ^ truncatedSixthLowerAlpha) (q : ℝ) := by
    ext p
    simp only [mem_filter, mem_primeWindow]
    constructor
    · rintro ⟨⟨hp, hc, hlo, _⟩, hpq⟩
      exact ⟨hp, hc, hlo, by exact_mod_cast hpq⟩
    · rintro ⟨hp, hc, hlo, hpq⟩
      exact ⟨⟨hp, hc, hlo, hpq.trans (mem_primeWindow.mp hq).2.2.2⟩,
        by exact_mod_cast hpq⟩
  rw [← hwin, sum_filter]

theorem fifthPair_count_eq (N : ℕ) :
    (fifthPairCount N : ℝ) = ∑ t ∈ fifthPairLabels N,
      (sieveCount N (t.1 * t.2) N ((N : ℝ) ^ truncatedSixthLowerAlpha) : ℝ) := by
  rw [fifthPair_sum_eq]
  simp only [fifthPairCount, Int.cast_sum]

theorem fifthPair_triangle_bounds {δ x y : ℝ}
    (hδ : 0 ≤ δ) (hδhi : δ ≤ 1 / 1000)
    (hx : truncatedSixthLowerAlpha ≤ x) (hxy : x ≤ y)
    (hy : y ≤ truncatedSixthLowerBeta) :
    0 < x ∧ 0 < y ∧ 2 ≤ truncatedSixthLowerS δ x y ∧
      truncatedSixthLowerS δ x y ≤ 5 ∧
      x + 2 * y ≤ 3 * truncatedSixthLowerBeta ∧
      3 * truncatedSixthLowerBeta < truncatedSixthLowerC δ := by
  have hα := truncatedSixthLower_parameters.1
  refine ⟨hα.trans_le hx, hα.trans_le (hx.trans hxy), ?_, ?_, by linarith, ?_⟩
  · apply (le_div_iff₀ hα).mpr
    norm_num [truncatedSixthLowerC, truncatedSixthLowerAlpha, truncatedSixthLowerBeta] at *
    linarith
  · apply (div_le_iff₀ hα).mpr
    norm_num [truncatedSixthLowerC, truncatedSixthLowerAlpha, truncatedSixthLowerBeta] at *
    linarith
  · norm_num [truncatedSixthLowerC, truncatedSixthLowerBeta] at *
    linarith

theorem fifthPair_prime_s_eq {N : ℕ} {δ : ℝ} {t : ℕ × ℕ}
    (hN : 1 < N) (ht : t ∈ fifthPairLabels N) :
    truncatedSixthLowerPrimeS N δ t =
      truncatedSixthLowerS δ (log (t.1 : ℝ) / log N) (log (t.2 : ℝ) / log N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast hN)
  obtain ⟨hp, hq⟩ := mem_product.mp (mem_filter.mp ht).1
  have hp0 : (0 : ℝ) < t.1 := by exact_mod_cast (mem_primeWindow.mp hp).1.pos
  have hq0 : (0 : ℝ) < t.2 := by exact_mod_cast (mem_primeWindow.mp hq).1.pos
  unfold truncatedSixthLowerPrimeS truncatedSixthLowerS
  rw [Nat.cast_mul, log_div (rpow_pos_of_pos hN0 _).ne' (mul_pos hp0 hq0).ne',
    log_mul hp0.ne' hq0.ne', log_rpow hN0, log_rpow hN0]
  field_simp
  ring

theorem fifthPair_prime_s_bounds {N : ℕ} {δ : ℝ} {t : ℕ × ℕ}
    (hN : 1 < N) (hδ : 0 ≤ δ) (hδhi : δ ≤ 1 / 1000)
    (ht : t ∈ fifthPairLabels N) :
    2 ≤ truncatedSixthLowerPrimeS N δ t ∧ truncatedSixthLowerPrimeS N δ t ≤ 5 := by
  rw [fifthPair_prime_s_eq hN ht]
  obtain ⟨hwin, hpq⟩ := mem_filter.mp ht
  obtain ⟨hp, hq⟩ := mem_product.mp hwin
  have hx := truncatedSixthLower_coordinate_window hN hp
  have hy := truncatedSixthLower_coordinate_window hN hq
  have hp0 : (0 : ℝ) < t.1 := by exact_mod_cast (mem_primeWindow.mp hp).1.pos
  have hxy : log (t.1 : ℝ) / log N ≤ log (t.2 : ℝ) / log N :=
    div_le_div_of_nonneg_right (log_le_log hp0 (by exact_mod_cast hpq.le))
      (log_nonneg (by exact_mod_cast hN.le))
  have h := fifthPair_triangle_bounds hδ hδhi hx.1 hxy hy.2.le
  exact ⟨h.2.2.1, h.2.2.2.1⟩

theorem fifthPair_cell_subset {N : ℕ} {a b c d : ℝ}
    (hN : 1 < N) (ha : truncatedSixthLowerAlpha ≤ a)
    (hbc : b ≤ c) (hd : d ≤ truncatedSixthLowerBeta) :
    truncatedSixthClosurePairs N a b c d ⊆ fifthPairLabels N := by
  intro t ht
  obtain ⟨hp, hq⟩ := mem_product.mp ht
  have hp' := mem_primeWindow.mp hp
  have hq' := mem_primeWindow.mp hq
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  have hpq : (t.1 : ℝ) < t.2 := hp'.2.2.2.trans_le
    ((rpow_le_rpow_of_exponent_le hNR hbc).trans hq'.2.2.1)
  have hpβ := hpq.trans (hq'.2.2.2.trans_le (rpow_le_rpow_of_exponent_le hNR hd))
  have hαp := (rpow_le_rpow_of_exponent_le hNR ha).trans hp'.2.2.1
  exact mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_primeWindow.mpr ⟨hp'.1, hp'.2.1, hαp, hpβ⟩,
     mem_primeWindow.mpr ⟨hq'.1, hq'.2.1, hαp.trans hpq.le,
       hq'.2.2.2.trans_le (rpow_le_rpow_of_exponent_le hNR hd)⟩⟩,
    by exact_mod_cast hpq⟩

end Wu2008DoubleSieve

end

section

-- Source: MathlibNt.Wu2008DoubleSieve.FifthPairProducer

namespace Wu2008DoubleSieve

open Finset Real Filter

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

theorem fifthPair_classical_masked {δ ρ A : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) (hρ : 0 < ρ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ S : Finset (ℕ × ℕ), S ⊆ fifthPairLabels N →
        truncatedSixthLowerClassicalMain N δ ρ S - C * (N : ℝ) / log N ^ A ≤
          ∑ t ∈ S, (sieveCount N (t.1 * t.2) N
            ((N : ℝ) ^ truncatedSixthLowerAlpha) : ℝ) := by
  obtain ⟨z0, hlower⟩ := truncatedSixthLower_pair_signed hρ
  obtain ⟨C, hC, T1, hAP⟩ :=
    truncatedSixthLower_masked_AP_uniform truncatedSixthLower_parameters.1 hδ hA
  have hz := ((tendsto_rpow_atTop truncatedSixthLower_parameters.1).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop (max z0 2))
  obtain ⟨T2, hT2⟩ := eventually_atTop.mp hz
  refine ⟨C, hC, max 4 (max T1 T2), le_max_left _ _, ?_⟩
  intro N hN he S hS
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 < N := by omega
  have hNT1 : T1 ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNT2 : T2 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hz0 := (le_max_left z0 2).trans (hT2 N hNT2)
  have hz2 := (le_max_right z0 2).trans (hT2 N hNT2)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hrect : S ⊆ primeWindow N ((N : ℝ) ^ truncatedSixthLowerAlpha)
      ((N : ℝ) ^ truncatedSixthLowerBeta) ×ˢ
      primeWindow N ((N : ℝ) ^ truncatedSixthLowerAlpha)
        ((N : ℝ) ^ truncatedSixthLowerBeta) :=
    fun t ht => (mem_filter.mp (hS ht)).1
  have herr := hAP N hNT1 _ _
    (fun p hp => let h := mem_primeWindow.mp hp; ⟨h.1, h.2.1, h.2.2.1⟩)
    (fun q hq => let h := mem_primeWindow.mp hq; ⟨h.1, h.2.1, h.2.2.1⟩)
    S hrect ((N : ℝ) ^ truncatedSixthLowerAlpha)
  have hpoint : ∀ t ∈ S,
      (logarithmicIntegral N / (Nat.totient (t.1 * t.2) : ℝ)) *
        ((jr1965f (truncatedSixthLowerPrimeS N δ t) - ρ) *
          localSieveProduct N ((N : ℝ) ^ truncatedSixthLowerAlpha)) ≤
      (sieveCount N (t.1 * t.2) N ((N : ℝ) ^ truncatedSixthLowerAlpha) : ℝ) +
        |ordinaryRosserRemainder false N (t.1 * t.2)
          (⌊(N : ℝ) ^ (1 / 2 - δ) / (t.1 * t.2 : ℕ)⌋₊ + 1)
          ((N : ℝ) ^ truncatedSixthLowerAlpha)| := by
    intro t ht
    obtain ⟨hp, hq⟩ := mem_product.mp (hrect ht)
    have hp' := mem_primeWindow.mp hp
    have hq' := mem_primeWindow.mp hq
    have hprod : (0 : ℝ) < (t.1 * t.2 : ℕ) := by
      exact_mod_cast mul_pos hp'.1.pos hq'.1.pos
    have hs := fifthPair_prime_s_bounds hN1 hδ.le hδhi (hS ht)
    have h := hlower N t.1 t.2 he (by omega) hp'.1 hq'.1
      ((N : ℝ) ^ truncatedSixthLowerAlpha)
      ((N : ℝ) ^ truncatedSixthLowerC δ / (t.1 * t.2 : ℕ))
      (truncatedSixthLowerPrimeS N δ t) hp'.2.2.1 hq'.2.2.1
      hz0 hz2 (div_pos (rpow_pos_of_pos hN0 _) hprod) rfl hs.1 (by linarith [hs.2])
    have hr := neg_abs_le (ordinaryRosserRemainder false N (t.1 * t.2)
      (⌊(N : ℝ) ^ (1 / 2 - δ) / (t.1 * t.2 : ℕ)⌋₊ + 1)
      ((N : ℝ) ^ truncatedSixthLowerAlpha))
    change _ + ordinaryRosserRemainder false N (t.1 * t.2)
      (⌊(N : ℝ) ^ (1 / 2 - δ) / (t.1 * t.2 : ℕ)⌋₊ + 1)
      ((N : ℝ) ^ truncatedSixthLowerAlpha) ≤ _ at h
    linarith
  have hsum := sum_le_sum hpoint
  rw [sum_add_distrib] at hsum
  unfold truncatedSixthLowerClassicalMain
  linarith

theorem fifthPair_normalized_main_le {δ η : ℝ}
    (hδ : 0 ≤ δ) (hδhi : δ ≤ 1 / 1000) (hη : 0 < η) (hηhi : η ≤ 1) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ S : Finset (ℕ × ℕ), S ⊆ fifthPairLabels N →
      truncatedSixthLowerNormalizedMain N δ η S ≤
        truncatedSixthLowerClassicalMain N δ (exp eulerMascheroniConstant * η / 2) S := by
  filter_upwards [truncatedSixthLower_local_relative hη,
    eventually_ge_atTop (4 : ℕ)] with N hlocal hN he S hS
  have hN0 : 0 < N := by omega
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  have hα := truncatedSixthLower_parameters.1
  have hlogN : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hlogz : 0 < log ((N : ℝ) ^ truncatedSixthLowerAlpha) := by
    rw [log_rpow hNR]
    positivity
  unfold truncatedSixthLowerNormalizedMain truncatedSixthLowerClassicalMain
  apply sum_le_sum
  intro t ht
  have hs := fifthPair_prime_s_bounds (by omega) hδ hδhi (hS ht)
  let s := truncatedSixthLowerPrimeS N δ t
  let l := log ((N : ℝ) ^ truncatedSixthLowerC δ / (t.1 * t.2 : ℕ))
  have hsl : s * log ((N : ℝ) ^ truncatedSixthLowerAlpha) = l :=
    div_mul_cancel₀ _ hlogz.ne'
  have hl : 0 < l := by
    rw [← hsl]
    exact mul_pos (by dsimp [s]; linarith [hs.1]) hlogz
  have hM : 2 * s * wuSingularSeries N / (exp eulerMascheroniConstant * l) =
      2 * exp (-eulerMascheroniConstant) * wuSingularSeries N /
        log ((N : ℝ) ^ truncatedSixthLowerAlpha) := by
    rw [exp_neg]
    dsimp [s, truncatedSixthLowerPrimeS]
    change 2 * (l / log ((N : ℝ) ^ truncatedSixthLowerAlpha)) * wuSingularSeries N /
      (exp eulerMascheroniConstant * l) = _
    field_simp
  have hV := hlocal he
  rw [← hM] at hV
  have hbudget := canonical_lower_bounded_normalization_budget hs.1
    (by linarith [hs.2]) (wuSingularSeries_pos N hN0) hl hη.le hηhi hV
  have hX : 0 ≤ logarithmicIntegral N / (Nat.totient (t.1 * t.2) : ℝ) :=
    div_nonneg (MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral_nonneg 0
      le_rfl (by exact_mod_cast (show 2 ≤ N by omega))) (Nat.cast_nonneg _)
  have h := mul_le_mul_of_nonneg_left hbudget hX
  change (logarithmicIntegral N / (Nat.totient (t.1 * t.2) : ℝ)) *
    ((wuLowerCoefficient s - 15 * η) * (4 * wuSingularSeries N / l)) ≤ _ at h
  calc
    _ = (logarithmicIntegral N / (Nat.totient (t.1 * t.2) : ℝ)) *
        ((wuLowerCoefficient s - 15 * η) * (4 * wuSingularSeries N / l)) := by
      dsimp [s, l, truncatedSixthLowerClassicalTheta]
      ring
    _ ≤ _ := h

theorem fifthPair_normalized_masked {δ η A : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) (hη : 0 < η) (hηhi : η ≤ 1) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ S : Finset (ℕ × ℕ), S ⊆ fifthPairLabels N →
        truncatedSixthLowerNormalizedMain N δ η S - C * (N : ℝ) / log N ^ A ≤
          ∑ t ∈ S, (sieveCount N (t.1 * t.2) N
            ((N : ℝ) ^ truncatedSixthLowerAlpha) : ℝ) := by
  obtain ⟨C, hC, T, hT4, hT⟩ := fifthPair_classical_masked hδ hδhi
    (show 0 < exp eulerMascheroniConstant * η / 2 by positivity) hA
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp
    (fifthPair_normalized_main_le hδ.le hδhi hη hηhi)
  refine ⟨C, hC, max T T1, hT4.trans (le_max_left _ _), ?_⟩
  intro N hN he S hS
  exact (sub_le_sub_right (hT1 N ((le_max_right _ _).trans hN) he S hS) _).trans
    (hT N ((le_max_left _ _).trans hN) he S hS)

theorem fifthPair_normalized_masked_relative {δ η ε : ℝ}
    (hδ : 0 < δ) (hδhi : δ ≤ 1 / 1000) (hη : 0 < η) (hηhi : η ≤ 1) (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ∀ S : Finset (ℕ × ℕ), S ⊆ fifthPairLabels N →
        truncatedSixthLowerNormalizedMain N δ η S -
          ε * wuSingularSeries N * N / log N ^ (2 : ℕ) ≤
          ∑ t ∈ S, (sieveCount N (t.1 * t.2) N
            ((N : ℝ) ^ truncatedSixthLowerAlpha) : ℝ) := by
  obtain ⟨C, _, T, hT4, hT⟩ := fifthPair_normalized_masked
    hδ hδhi hη hηhi (by norm_num : (0 : ℝ) < 3)
  obtain ⟨T1, hT1⟩ := eventually_atTop.mp (truncatedSixthLower_AP_relative (C := C) hε)
  refine ⟨max T T1, hT4.trans (le_max_left _ _), ?_⟩
  intro N hN he S hS
  have h := hT N ((le_max_left _ _).trans hN) he S hS
  rw [show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast] at h
  exact (sub_le_sub_left (hT1 N ((le_max_right _ _).trans hN)) _).trans h

end Wu2008DoubleSieve

end

section

-- Source: BaseHRaw

namespace Wu2008DoubleSieve.BaseLowerCounts

open Finset Set Filter Real

open scoped Classical Topology

open AnalyticNumberTheory.LargeSieve.Bombieri1965Richert418

theorem fixed_delta_li_with_h {δ κ η : ℝ} (hδ : 0 < δ) (hδhi : δ < 1/2)
    (hs : 1 ≤ (1/2-δ)/κ) (hs10 : (1/2-δ)/κ ≤ 10)
    (hη : 0 < η) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (wuLowerCoefficient ((1/2-δ)/κ) + wuImprovementLimit false δ ((1/2-δ)/κ) - η) *
        (4 * logarithmicIntegral N * wuSingularSeries N / ((1/2-δ)*log N)) ≤
      (sieveCount N 1 N ((N : ℝ)^κ) : ℝ) := by
  obtain ⟨T, hT⟩ := wuImprovementLimit_sub_mem false 0 hδ hδhi hs hs10 hη
  refine ⟨max 4 T, le_max_left _ _, ?_⟩
  intro N hN he
  have hN4 : 4 ≤ N := (le_max_left _ _).trans hN
  have hNT : T ≤ N := (le_max_right _ _).trans hN
  have h := hT N hNT hN4 he 0 (1 + log (N : ℝ)^(-4 : ℝ)) Fin.elim0
    (wuSourceBox_zero_depth 1 N δ hN4)
  change (wuLowerCoefficient ((1/2-δ)/κ) + (wuImprovementLimit false δ ((1/2-δ)/κ) - η)) * _ ≤ _ at h
  rw [boxTheta_zero_depth, phi_zero, cutoff_exact (by omega) hδhi,
    log_rpow (by positivity : (0 : ℝ) < N)] at h
  simpa only [sub_eq_add_neg, add_assoc] using h

end Wu2008DoubleSieve.BaseLowerCounts

end
