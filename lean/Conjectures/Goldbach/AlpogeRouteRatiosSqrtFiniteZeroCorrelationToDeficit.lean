import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtOneSidedOscillatoryInteriorAssembly
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLogDerivativeAnchorBudget
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtLogDerivativeAnchorExterior
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtFixedZeroWindowMellinBudget
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtShiftedLogDerivativeMellin
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEnvelope

/-!
Deduces the pointwise Goldbach main-term lower bound from the one-sided phased
finite-zero correlation bound on conductors 25 ≤ q, by combining
AlpogeRouteRatiosSqrtOneSidedOscillatoryInteriorAssembly with
AlpogeRouteRatiosSqrtLogDerivativeAnchorBudget (1/2048),
AlpogeRouteRatiosSqrtLogDerivativeAnchorExterior (≤ 1/32768 for η ≥ 2^-24), and
AlpogeRouteRatiosSqrtFixedZeroWindowMellinBudget (1/8192).
-/

namespace FiniteZeroCorrToDeficit
noncomputable section

open scoped Classical Topology BigOperators
open Complex Real Set Filter Metric MeasureTheory Finset

abbrev GRHProp : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
    0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1 / 2

def sincFn (x : ℝ) : ℝ :=
  if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))

def wFn (x : ℝ) : ℂ := ((Real.exp (20 * (1 - x)) * (sincFn x) ^ 2 : ℝ) : ℂ)

def WFn (s t : ℂ) : ℂ :=
  Complex.Gamma (s + 1 / 2) * Complex.Gamma (t + 1 / 2) /
    Complex.Gamma (s + t + 1) * mellin wFn (s + t + 1)

def pointFn (u y : ℝ) : ℂ := ((1 / 2 + u : ℝ) : ℂ) + (y : ℂ) * Complex.I

def HFn (q : ℕ) : ℝ := 30 * Real.log (2 * (q : ℝ)) + 60

def UFn (q : ℕ) (η : ℝ) : ℝ := (2 : ℝ) ^ 47 * Real.sqrt (2 * (q : ℝ)) / η ^ 2

def GFn (z : ℂ) : ℂ := deriv Complex.Gamma z / Complex.Gamma z

def PFn (q : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1

def MFn (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) : ℕ :=
  (analyticOrderAt χ.completedLFunction (pointFn 0 γ)).toNat

def DFn (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) : ℂ :=
  deriv χ.LFunction z / χ.LFunction z

def KFn (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) : ℂ :=
  (MFn q χ γ : ℂ) * ((pointFn u y - pointFn 0 γ)⁻¹ - (pointFn (5 / 2) y - pointFn 0 γ)⁻¹)

def fullFn (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η y : ℝ) : ℂ :=
  DFn q χ (pointFn η y) - DFn q χ (pointFn (5 / 2) y)

def truncFn (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η y : ℝ) : ℂ :=
  let a := PFn q χ
  let s := pointFn η y
  let S := pointFn (5 / 2) y
  (GFn ((S + a) / 2) - GFn ((s + a) / 2)) / 2 +
    ∑' γ : ℝ, if χ.completedLFunction (pointFn 0 γ) = 0 ∧ |γ| ≤ HFn q + UFn q η
      then KFn q χ η y γ else 0

def phaseFn (N : ℕ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp (((Real.log (N : ℝ) * (p.1 + p.2) : ℝ) : ℂ) * Complex.I)

private lemma norm_phaseFn (N : ℕ) (p : ℝ × ℝ) : ‖phaseFn N p‖ = 1 := by
  unfold phaseFn
  exact Complex.norm_exp_ofReal_mul_I _

private lemma cpow_point_add_eq {N : ℕ} (hN : 0 < N) (η y1 y2 : ℝ) :
    (N : ℂ) ^ (pointFn η y1 + pointFn η y2) =
      (((N : ℝ) ^ (1 + 2 * η) : ℝ) : ℂ) * phaseFn N (y1, y2) := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNC : (N : ℂ) ≠ 0 := by exact_mod_cast hNR.ne'
  rw [Complex.cpow_def_of_ne_zero hNC, Real.rpow_def_of_pos hNR, Complex.ofReal_exp]
  unfold phaseFn
  rw [← Complex.exp_add, ← Complex.ofReal_natCast, ← Complex.ofReal_log hNR.le]
  congr 1
  unfold pointFn
  push_cast
  ring

private lemma eta_bounds {η : ℝ} (hη_lo : (2 : ℝ) ^ (-24 : ℝ) ≤ η) :
    0 < η ∧
    (2 : ℝ) ^ (-90 : ℝ) / η ^ 2 + (2 : ℝ) ^ (-90 : ℝ) / η ^ 3 ≤ 1 / 64 ∧
    3 * (2 : ℝ) ^ (-90 : ℝ) / η ^ 2 ≤ 1 / 32768 := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (-24 : ℝ) := by positivity
  have hη : 0 < η := h2pos.trans_le hη_lo
  have hsq : (2 : ℝ) ^ (-48 : ℝ) ≤ η ^ 2 := by
    have h1 := pow_le_pow_left₀ h2pos.le hη_lo 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
    rwa [show (-24 : ℝ) * ((2 : ℕ) : ℝ) = (-48 : ℝ) by norm_num] at h1
  have hcu : (2 : ℝ) ^ (-72 : ℝ) ≤ η ^ 3 := by
    have h1 := pow_le_pow_left₀ h2pos.le hη_lo 3
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h1
    rwa [show (-24 : ℝ) * ((3 : ℕ) : ℝ) = (-72 : ℝ) by norm_num] at h1
  have hdiv2 : (2 : ℝ) ^ (-90 : ℝ) / η ^ 2 ≤ (2 : ℝ) ^ (-42 : ℝ) := by
    calc (2 : ℝ) ^ (-90 : ℝ) / η ^ 2
        ≤ (2 : ℝ) ^ (-90 : ℝ) / (2 : ℝ) ^ (-48 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      _ = (2 : ℝ) ^ (-42 : ℝ) := by
          rw [← Real.rpow_sub (by norm_num)]; norm_num
  have hdiv3 : (2 : ℝ) ^ (-90 : ℝ) / η ^ 3 ≤ (2 : ℝ) ^ (-18 : ℝ) := by
    calc (2 : ℝ) ^ (-90 : ℝ) / η ^ 3
        ≤ (2 : ℝ) ^ (-90 : ℝ) / (2 : ℝ) ^ (-72 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hcu
      _ = (2 : ℝ) ^ (-18 : ℝ) := by
          rw [← Real.rpow_sub (by norm_num)]; norm_num
  have h42 : (2 : ℝ) ^ (-42 : ℝ) = ((2 : ℝ) ^ (42 : ℕ))⁻¹ := by
    rw [Real.rpow_neg (by norm_num), show (42 : ℝ) = ((42 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h18 : (2 : ℝ) ^ (-18 : ℝ) = ((2 : ℝ) ^ (18 : ℕ))⁻¹ := by
    rw [Real.rpow_neg (by norm_num), show (18 : ℝ) = ((18 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  refine ⟨hη, ?_, ?_⟩
  · rw [h42] at hdiv2; rw [h18] at hdiv3; norm_num at hdiv2 hdiv3; linarith
  · rw [mul_div_assoc]
    rw [h42] at hdiv2; norm_num at hdiv2; linarith

private lemma primitive_ne_one {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  intro h1
  subst h1
  have hc : (1 : DirichletCharacter ℂ q).conductor = 1 := DirichletCharacter.conductor_one
  have hq1 : q = 1 := hχ.symm.trans hc
  omega

private lemma finite_zeros_on_segment {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (R : ℝ) :
    {γ : ℝ | χ.completedLFunction (pointFn 0 γ) = 0 ∧ |γ| ≤ R}.Finite := by
  let line0 : ℝ → ℂ := fun γ => pointFn 0 γ
  let K : Set ℂ := line0 '' Icc (-R) R
  have hK : IsCompact K := isCompact_Icc.image (by dsimp [line0, pointFn]; fun_prop)
  have han : AnalyticOnNhd ℂ χ.completedLFunction univ := fun z _ =>
    (DirichletCharacter.differentiable_completedLFunction hχ).analyticAt z
  have htwo : χ.completedLFunction 2 ≠ 0 :=
    χ.completedLFunction_ne_zero_of_one_le_re (Or.inl hχ) (by norm_num)
  have hd := han.preimage_zero_mem_codiscreteWithin htwo (mem_univ _) isConnected_univ
  have hf : {z ∈ K | χ.completedLFunction z = 0}.Finite :=
    (hK.finite_sdiff_of_mem_codiscreteWithin (codiscreteWithin_mono (subset_univ K) hd)).subset
      (fun z hz => ⟨hz.1, by simp [hz.2]⟩)
  refine (hf.image Complex.im).subset fun γ hγ => ?_
  obtain ⟨hz, hu⟩ := hγ
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  refine ⟨line0 γ, ⟨⟨γ, ⟨hl, hr⟩, rfl⟩, hz⟩, ?_⟩
  simp [line0, pointFn]

private lemma continuous_DFn_line (hGRH : GRHProp) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {u : ℝ} (hu : 0 < u) :
    Continuous (fun y : ℝ => DFn q χ (pointFn u y)) := by
  let U : Set ℂ := {z : ℂ | (1 / 2 : ℝ) < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hL_diff : DifferentiableOn ℂ χ.LFunction U := fun z _ =>
    (DirichletCharacter.differentiableAt_LFunction χ z (Or.inr hχ)).differentiableWithinAt
  have hdL_cont : ContinuousOn (deriv χ.LFunction) U :=
    (hL_diff.deriv hU_open).continuousOn
  have hL_cont : ContinuousOn χ.LFunction U := hL_diff.continuousOn
  have hmem : ∀ y : ℝ, pointFn u y ∈ U := fun y => by
    change (1 / 2 : ℝ) < (pointFn u y).re
    simp [pointFn]; linarith
  have hne : ∀ y : ℝ, χ.LFunction (pointFn u y) ≠ 0 := by
    intro y hz
    have hre : (pointFn u y).re = 1 / 2 + u := by simp [pointFn]
    by_cases h1 : 1 ≤ (pointFn u y).re
    · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) h1 hz
    · have hlt : (pointFn u y).re < 1 := lt_of_not_ge h1
      have hhalf := hGRH q χ (pointFn u y) (by linarith) hlt hz
      linarith
  have hpt : Continuous (fun y : ℝ => pointFn u y) := by unfold pointFn; fun_prop
  unfold DFn
  exact (hdL_cont.comp_continuous hpt hmem).div (hL_cont.comp_continuous hpt hmem) hne

private lemma continuous_GFn_shifted (a : ℂ) (ha : 0 ≤ a.re) {u : ℝ} (hu : 0 < u) :
    Continuous (fun y : ℝ => GFn ((pointFn u y + a) / 2)) := by
  let U : Set ℂ := {z : ℂ | (0 : ℝ) < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hG_diff : DifferentiableOn ℂ Complex.Gamma U := fun z hz => by
    refine (Complex.differentiableAt_Gamma z fun m hm => ?_).differentiableWithinAt
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [show (0 : ℝ) < z.re from hz, Nat.cast_nonneg (α := ℝ) m]
  have hdG_cont : ContinuousOn (deriv Complex.Gamma) U := (hG_diff.deriv hU_open).continuousOn
  have hG_cont : ContinuousOn Complex.Gamma U := hG_diff.continuousOn
  have harg : Continuous (fun y : ℝ => (pointFn u y + a) / 2) := by unfold pointFn; fun_prop
  have hmem : ∀ y : ℝ, (pointFn u y + a) / 2 ∈ U := fun y => by
    change (0 : ℝ) < ((pointFn u y + a) / 2).re
    simp [pointFn]; linarith
  have hne : ∀ y : ℝ, Complex.Gamma ((pointFn u y + a) / 2) ≠ 0 := fun y =>
    Complex.Gamma_ne_zero_of_re_pos (hmem y)
  unfold GFn
  exact (hdG_cont.comp_continuous harg hmem).div (hG_cont.comp_continuous harg hmem) hne

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a => ∑ i ∈ s, f i a) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuous_const
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_truncFn {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) {η : ℝ} (hη : 0 < η) :
    Continuous (fun y : ℝ => truncFn q χ η y) := by
  unfold truncFn
  dsimp only
  have ha_nn : 0 ≤ (PFn q χ).re := by
    unfold PFn; split_ifs <;> simp
  have hg1 : Continuous (fun y : ℝ =>
      (GFn ((pointFn (5 / 2) y + PFn q χ) / 2) - GFn ((pointFn η y + PFn q χ) / 2)) / 2) :=
    ((continuous_GFn_shifted (PFn q χ) ha_nn (by norm_num)).sub
      (continuous_GFn_shifted (PFn q χ) ha_nn hη)).div_const 2
  let S : Set ℝ := {γ : ℝ | χ.completedLFunction (pointFn 0 γ) = 0 ∧ |γ| ≤ HFn q + UFn q η}
  have hSfin : S.Finite := finite_zeros_on_segment χ hχ (HFn q + UFn q η)
  have htsum_eq : ∀ y : ℝ,
      (∑' γ : ℝ, if χ.completedLFunction (pointFn 0 γ) = 0 ∧ |γ| ≤ HFn q + UFn q η
        then KFn q χ η y γ else 0) =
      ∑ γ ∈ hSfin.toFinset, KFn q χ η y γ := by
    intro y
    rw [tsum_eq_sum (s := hSfin.toFinset)]
    · refine Finset.sum_congr rfl fun γ hγ => ?_
      have hmem : γ ∈ S := hSfin.mem_toFinset.mp hγ
      exact if_pos hmem
    · intro γ hγ
      have hnot : γ ∉ S := fun hm => hγ (hSfin.mem_toFinset.mpr hm)
      exact if_neg hnot
  simp_rw [htsum_eq]
  refine hg1.add (continuous_finset_sum' _ fun γ _ => ?_)
  unfold KFn
  have hne1 : ∀ y : ℝ, pointFn η y - pointFn 0 γ ≠ 0 := by
    intro y h; have hre := congrArg Complex.re h; simp [pointFn] at hre; linarith
  have hne2 : ∀ y : ℝ, pointFn (5 / 2) y - pointFn 0 γ ≠ 0 := by
    intro y h; have hre := congrArg Complex.re h; simp [pointFn] at hre
  have hc1 : Continuous (fun y : ℝ => pointFn η y - pointFn 0 γ) := by unfold pointFn; fun_prop
  have hc2 : Continuous (fun y : ℝ => pointFn (5 / 2) y - pointFn 0 γ) := by unfold pointFn; fun_prop
  exact continuous_const.mul ((hc1.inv₀ hne1).sub (hc2.inv₀ hne2))

private lemma measurable_WFn_line {η : ℝ} (hη : 0 < η) :
    Measurable (fun p : ℝ × ℝ => WFn (pointFn η p.1) (pointFn η p.2)) := by
  have hG : ∀ (f : ℝ × ℝ → ℂ), Continuous f → (∀ p, 0 < (f p).re) →
      Measurable (fun p => Complex.Gamma (f p)) := by
    intro f hf hre
    refine (continuous_iff_continuousAt.mpr fun p => ?_).measurable
    have hd : DifferentiableAt ℂ Complex.Gamma (f p) :=
      Complex.differentiableAt_Gamma _ fun m hm => by
        have hr := congrArg Complex.re hm; simp at hr
        linarith [hre p, Nat.cast_nonneg (α := ℝ) m]
    exact hd.continuousAt.comp hf.continuousAt
  have hs : Continuous (fun p : ℝ × ℝ => pointFn η p.1) := by unfold pointFn; fun_prop
  have ht : Continuous (fun p : ℝ × ℝ => pointFn η p.2) := by unfold pointFn; fun_prop
  have hG1 := hG (fun p => pointFn η p.1 + 1 / 2) (hs.add continuous_const)
    (fun p => by simp [pointFn]; linarith)
  have hG2 := hG (fun p => pointFn η p.2 + 1 / 2) (ht.add continuous_const)
    (fun p => by simp [pointFn]; linarith)
  have hG3 := hG (fun p => pointFn η p.1 + pointFn η p.2 + 1) ((hs.add ht).add continuous_const)
    (fun p => by simp [pointFn]; linarith)
  have hm : Measurable (fun p : ℝ × ℝ => mellin wFn (pointFn η p.1 + pointFn η p.2 + 1)) := by
    have hw : Measurable wFn := by
      have he : wFn = fun x : ℝ =>
          ((Real.exp (20 * (1 - x)) * Real.sinc (Real.pi * (x - 1)) ^ 2 : ℝ) : ℂ) := by
        funext x
        by_cases hx : x = 1
        · subst hx; simp [wFn, sincFn]
        · simp only [wFn, sincFn, ite_eq_right hx,
            Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (sub_ne_zero.mpr hx))]
      rw [he]; fun_prop
    have hj : Measurable (fun q : ℂ × ℝ => (q.2 : ℂ) ^ (q.1 - 1) * wFn q.2) :=
      ((Complex.continuous_ofReal.measurable.comp measurable_snd).pow
        (measurable_fst.sub measurable_const)).mul (hw.comp measurable_snd)
    have hm1 : Measurable (fun z : ℂ => mellin wFn z) := by
      have h := (hj.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioi (0 : ℝ)))).measurable
      simpa only [mellin, smul_eq_mul] using h
    exact hm1.comp ((hs.add ht).add continuous_const).measurable
  unfold WFn
  exact ((hG1.mul hG2).div hG3).mul hm

private lemma integrableOn_dif_box (hGRH : GRHProp) {N q : ℕ} [NeZero q] (hq : 25 ≤ q)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    let boxQ : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1| ≤ HFn q ∧ |p.2| ≤ HFn q}
    IntegrableOn (fun p : ℝ × ℝ =>
      phaseFn N p * WFn (pointFn η p.1) (pointFn η p.2) *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          χ (-1 : ZMod q) *
            (fullFn q χ η p.1 * fullFn q (star χ) η p.2 -
              truncFn q χ η p.1 * truncFn q (star χ) η p.2))) boxQ := by
  intro boxQ
  have hbox_eq : boxQ = Icc (-HFn q) (HFn q) ×ˢ Icc (-HFn q) (HFn q) := by
    ext ⟨x, y⟩; simp only [boxQ, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_Icc, abs_le]
  have hcomp : IsCompact boxQ := by
    rw [hbox_eq]; exact isCompact_Icc.prod isCompact_Icc
  have hmeas_box : MeasurableSet boxQ := hcomp.measurableSet
  -- Continuity of the factor without WFn
  have hcont_S : Continuous (fun p : ℝ × ℝ =>
      phaseFn N p *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          χ (-1 : ZMod q) *
            (fullFn q χ η p.1 * fullFn q (star χ) η p.2 -
              truncFn q χ η p.1 * truncFn q (star χ) η p.2))) := by
    have hph : Continuous (phaseFn N) := by unfold phaseFn; fun_prop
    refine hph.mul (continuous_finset_sum' _ fun χ hχ => ?_)
    have hprim : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
    have hχ_ne1 : χ ≠ 1 := primitive_ne_one (by omega) hprim
    have hsχ_ne1 : star χ ≠ 1 := by
      intro h; apply hχ_ne1
      have := congrArg star h; simpa using this
    have hf1 : Continuous (fun p : ℝ × ℝ => fullFn q χ η p.1) :=
      ((continuous_DFn_line hGRH χ hχ_ne1 hη).sub
        (continuous_DFn_line hGRH χ hχ_ne1 (by norm_num))).comp continuous_fst
    have hf2 : Continuous (fun p : ℝ × ℝ => fullFn q (star χ) η p.2) :=
      ((continuous_DFn_line hGRH (star χ) hsχ_ne1 hη).sub
        (continuous_DFn_line hGRH (star χ) hsχ_ne1 (by norm_num))).comp continuous_snd
    have ht1 : Continuous (fun p : ℝ × ℝ => truncFn q χ η p.1) :=
      (continuous_truncFn χ hχ_ne1 hη).comp continuous_fst
    have ht2 : Continuous (fun p : ℝ × ℝ => truncFn q (star χ) η p.2) :=
      (continuous_truncFn (star χ) hsχ_ne1 hη).comp continuous_snd
    have h12 : Continuous (fun p : ℝ × ℝ => fullFn q χ η p.1 * fullFn q (star χ) η p.2) :=
      hf1.mul hf2
    have h34 : Continuous (fun p : ℝ × ℝ => truncFn q χ η p.1 * truncFn q (star χ) η p.2) :=
      ht1.mul ht2
    have hsub : Continuous (fun p : ℝ × ℝ =>
        fullFn q χ η p.1 * fullFn q (star χ) η p.2 - truncFn q χ η p.1 * truncFn q (star χ) η p.2) :=
      h12.sub h34
    exact (continuous_const (y := χ (-1 : ZMod q))).mul hsub
  -- Continuous upper bound on ‖WFn‖ from MellinEnvelope
  let Wenv : ℝ × ℝ → ℝ := fun p =>
    Real.exp 20 * (20 : ℝ) ^ (-((pointFn η p.1 + pointFn η p.2).re + 1)) *
      (Real.sqrt (1 + |p.1| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |p.1|)) *
      (Real.sqrt (1 + |p.2| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |p.2|)) *
      Real.exp (-(Real.pi / 2) * (|p.1| + |p.2|) + Real.arctan (Real.pi / 10) * |p.1 + p.2|)
  have hWenv_cont : Continuous Wenv := by
    have hre : ∀ p : ℝ × ℝ, -((pointFn η p.1 + pointFn η p.2).re + 1) = -(2 + 2 * η) := by
      intro p; simp [pointFn]; ring
    have heq : Wenv = fun p : ℝ × ℝ =>
        (Real.exp 20 * (20 : ℝ) ^ (-(2 + 2 * η))) *
          (Real.sqrt (1 + |p.1| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |p.1|)) *
          (Real.sqrt (1 + |p.2| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |p.2|)) *
          Real.exp (-(Real.pi / 2) * (|p.1| + |p.2|) + Real.arctan (Real.pi / 10) * |p.1 + p.2|) := by
      funext p; dsimp only [Wenv]; rw [hre p]
    rw [heq]
    have ha1 : Continuous (fun p : ℝ × ℝ => |p.1|) := continuous_abs.comp continuous_fst
    have ha2 : Continuous (fun p : ℝ × ℝ => |p.2|) := continuous_abs.comp continuous_snd
    have ha12 : Continuous (fun p : ℝ × ℝ => |p.1 + p.2|) := continuous_abs.comp (continuous_fst.add continuous_snd)
    have hf1 : Continuous (fun p : ℝ × ℝ => Real.sqrt (1 + |p.1| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |p.1|)) :=
      (Real.continuous_sqrt.comp (continuous_const.add (ha1.pow 2))).mul
        (Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul ha1)))
    have hf2 : Continuous (fun p : ℝ × ℝ => Real.sqrt (1 + |p.2| ^ 2) * Real.sqrt (1 + 2 * Real.pi * |p.2|)) :=
      (Real.continuous_sqrt.comp (continuous_const.add (ha2.pow 2))).mul
        (Real.continuous_sqrt.comp (continuous_const.add (continuous_const.mul ha2)))
    have hexp : Continuous (fun p : ℝ × ℝ =>
        Real.exp (-(Real.pi / 2) * (|p.1| + |p.2|) + Real.arctan (Real.pi / 10) * |p.1 + p.2|)) :=
      Real.continuous_exp.comp ((continuous_const.mul (ha1.add ha2)).add (continuous_const.mul ha12))
    exact ((continuous_const.mul hf1).mul hf2).mul hexp
  obtain ⟨CS, hCS⟩ := hcomp.exists_bound_of_continuousOn hcont_S.continuousOn
  obtain ⟨CW, hCW⟩ := hcomp.exists_bound_of_continuousOn hWenv_cont.continuousOn
  have hCS_nn : 0 ≤ max CS 0 := le_max_right _ _
  have hCW_nn : 0 ≤ max CW 0 := le_max_right _ _
  have hdom : IntegrableOn (fun _ : ℝ × ℝ => max CW 0 * max CS 0) boxQ :=
    integrableOn_const (hs := hcomp.measure_lt_top.ne)
  have hmeas_f : AEStronglyMeasurable (fun p : ℝ × ℝ =>
      phaseFn N p * WFn (pointFn η p.1) (pointFn η p.2) *
        (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
          χ (-1 : ZMod q) *
            (fullFn q χ η p.1 * fullFn q (star χ) η p.2 -
              truncFn q χ η p.1 * truncFn q (star χ) η p.2))) (volume.restrict boxQ) := by
    have heq : (fun p : ℝ × ℝ =>
        phaseFn N p * WFn (pointFn η p.1) (pointFn η p.2) *
          (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            χ (-1 : ZMod q) *
              (fullFn q χ η p.1 * fullFn q (star χ) η p.2 -
                truncFn q χ η p.1 * truncFn q (star χ) η p.2))) =
        fun p => WFn (pointFn η p.1) (pointFn η p.2) *
          (phaseFn N p *
            (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
              χ (-1 : ZMod q) *
                (fullFn q χ η p.1 * fullFn q (star χ) η p.2 -
                  truncFn q χ η p.1 * truncFn q (star χ) η p.2))) := by
      funext p; ring
    rw [heq]
    exact ((measurable_WFn_line hη).mul hcont_S.measurable).aestronglyMeasurable
  refine hdom.mono' hmeas_f ?_
  filter_upwards [ae_restrict_mem hmeas_box] with p hp
  have henv := Conjectures.Goldbach.AlpogeRouteRatiosSqrtMellinEnvelope
    (pointFn η p.1) (pointFn η p.2)
    (by simp [pointFn]; linarith) (by simp [pointFn]; linarith)
    (by simp [pointFn]; linarith) (by simp [pointFn]; linarith)
  have hW_le : ‖WFn (pointFn η p.1) (pointFn η p.2)‖ ≤ max CW 0 := by
    have hw_eq : wFn = fun x : ℝ => ((Real.exp (20 * (1 - x)) *
        (if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))) ^ 2 : ℝ) : ℂ) := by
      funext x; rfl
    have h1 : ‖WFn (pointFn η p.1) (pointFn η p.2)‖ ≤ Wenv p := by
      unfold WFn
      rw [hw_eq]
      simpa only [Wenv, pointFn, Complex.add_im, Complex.ofReal_im,
        Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        mul_zero, mul_one, zero_add, add_zero] using henv
    exact h1.trans ((le_abs_self _).trans ((hCW p hp).trans (le_max_left _ _)))
  have hS_le : ‖phaseFn N p *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q) *
          (fullFn q χ η p.1 * fullFn q (star χ) η p.2 -
            truncFn q χ η p.1 * truncFn q (star χ) η p.2))‖ ≤ max CS 0 :=
    (hCS p hp).trans (le_max_left _ _)
  have hrew : phaseFn N p * WFn (pointFn η p.1) (pointFn η p.2) *
      (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
        χ (-1 : ZMod q) *
          (fullFn q χ η p.1 * fullFn q (star χ) η p.2 -
            truncFn q χ η p.1 * truncFn q (star χ) η p.2)) =
      WFn (pointFn η p.1) (pointFn η p.2) *
        (phaseFn N p *
          (∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive),
            χ (-1 : ZMod q) *
              (fullFn q χ η p.1 * fullFn q (star χ) η p.2 -
                truncFn q χ η p.1 * truncFn q (star χ) η p.2))) := by ring
  rw [hrew, norm_mul]
  exact mul_le_mul hW_le hS_le (norm_nonneg _) hCW_nn


private lemma orig_integrable_real
    (hGRH : GouRatioBounds.GRH) (N q : ℕ) [NeZero q] (hN2 : 2 ≤ N) (hq3 : 3 ≤ q)
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) :
    let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let invq : ℕ → ℂ → ℂ := fun q z => if z=1 then 0 else (ζq q z)⁻¹
    let Bq := fun (q : ℕ) (a b s t : ℂ) => ζq q (s+t) * invq q (a+t) * invq q (b+s) * Aq q a b s t
    let sinc : ℝ → ℝ := fun x => if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) / Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let signedH := fun (q : ℕ) [NeZero q] (a b : ℂ) =>
      (Me q 0 : ℂ)*Xqe q 0 a*Xqe q 0 b-(Me q 1 : ℂ)*Xqe q 1 a*Xqe q 1 b
    let signedR := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ (-1 : ZMod q) *
        (χ.LFunction a * (star χ).LFunction b / (χ.LFunction s * (star χ).LFunction t))
    let F := fun (q : ℕ) [NeZero q] (s t u v : ℂ) =>
      let a := s+u
      let b := t+v
      W s t * (signedR q a b s t -
        ((Me q 0 : ℂ)-(Me q 1 : ℂ))*ζq q (a+b)*Bq q a b s t -
        signedH q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t)
    let line := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    Integrable (fun p : ℝ × ℝ =>
      (N : ℂ) ^ (line η p.1 + line η p.2) *
        deriv (fun v : ℂ => deriv (fun u : ℂ => F q (line η p.1) (line η p.2) u v) 0) 0) := by
  intro ζq Aq prim Me Xqe invq Bq sinc w W signedH signedR F line
  have hNpos : 0 < N := by omega
  have hw : w = OneSidedOscBridge.wC := funext fun _ => rfl
  have hW : W = OneSidedOscBridge.WC := funext fun s => funext fun t => by
    dsimp only [W, OneSidedOscBridge.WC]; rw [hw]
  have hline : line = OneSidedOscBridge.lineC := rfl
  have hζq : ζq = GouMainAnalytic.Z := rfl
  have hAq : Aq = GouEulerStrip.A := by
    funext q a b c d
    dsimp only [Aq, GouEulerStrip.A, GouEulerStrip.factor]
  have hMe : ∀ (q : ℕ) [NeZero q] (e : ℕ), Me q e = GouMainAnalytic.Me q e := fun _ _ _ => rfl
  have hsignedH : ∀ (q : ℕ) [NeZero q] (a b : ℂ), signedH q a b = GouMainParity.signedH q a b :=
    fun _ _ _ _ => rfl
  have hsignedR : ∀ (q : ℕ) [NeZero q] (a b s t : ℂ),
      signedR q a b s t = GouParityRecovery.parityRatio q a b s t := fun q _ a b s t => by
    dsimp only [signedR, prim]
    simp only [GouParityRecovery.parityRatio, GouParityRecovery.prim, MulChar.star_eq_inv]
  have hBq : ∀ (q : ℕ) (a b s t : ℂ), Bq q a b s t = GouMainAnalytic.B q a b s t :=
    fun q a b s t => by
      dsimp only [Bq, invq, GouMainAnalytic.B]
      rw [hζq, hAq, OneSidedOscBridge.invq_eq_invZetaQ, OneSidedOscBridge.invq_eq_invZetaQ]
  have hF : ∀ (s t u v : ℂ),
      F q s t u v =
        OneSidedOscBridge.WC s t *
          (GouParityRecovery.parityRatio q (s + u) (t + v) s t -
            ((GouMainAnalytic.Me q 0 : ℂ) - (GouMainAnalytic.Me q 1 : ℂ)) *
              GouDirectKernelBound.directPiece q (s + u) (t + v) s t -
            GouResidualIdentification.reflectedPiece q (s + u) (t + v) s t) := by
    intro s t u v
    dsimp only [F, GouDirectKernelBound.directPiece, GouResidualIdentification.reflectedPiece]
    rw [hW, hsignedR, hMe, hMe, hζq, hBq, hBq, hsignedH]
    ring
  have h1_int : Integrable (fun p : ℝ × ℝ =>
      (N : ℂ) ^ (OneSidedOscBridge.lineC η p.1 + OneSidedOscBridge.lineC η p.2) *
        OneSidedOscBridge.WC (OneSidedOscBridge.lineC η p.1) (OneSidedOscBridge.lineC η p.2) *
        GouLogDerivative.logRatioSum q (OneSidedOscBridge.lineC η p.1) (OneSidedOscBridge.lineC η p.2)) := by
    have hM := Conjectures.Goldbach.AlpogeRouteRatiosSqrtPrimitiveMellinInversion
      hGRH N q hN2 hq3 η hη hη1
    refine hM.1.congr (Eventually.of_forall fun p => ?_)
    have hw_inline : OneSidedOscBridge.wC = fun x : ℝ => ((Real.exp (20 * (1 - x)) *
        (if x = 1 then 1 else Real.sin (Real.pi * (x - 1)) / (Real.pi * (x - 1))) ^ 2 : ℝ) : ℂ) := by
      funext x; rfl
    simp only [OneSidedOscBridge.WC, hw_inline, OneSidedOscBridge.lineC,
      GouLogDerivative.logRatioSum, GouParityRecovery.prim, MulChar.star_eq_inv]
  have h2_int : Integrable (fun p : ℝ × ℝ =>
      (N : ℂ) ^ (OneSidedOscBridge.lineC η p.1 + OneSidedOscBridge.lineC η p.2) *
        OneSidedOscBridge.WC (OneSidedOscBridge.lineC η p.1) (OneSidedOscBridge.lineC η p.2) *
        (OneSidedOscBridge.ΔC q * OneSidedOscBridge.PC q
          (OneSidedOscBridge.lineC η p.1 + OneSidedOscBridge.lineC η p.2))) := by
    refine (OneSidedOscBridge.integrable_pow_mul hNpos (η := η)
      (OneSidedOscBridge.integrable_direct_q q hη hη1)).congr (Eventually.of_forall fun p => ?_)
    ring
  have h3_int : Integrable (fun p : ℝ × ℝ =>
      (N : ℂ) ^ (OneSidedOscBridge.lineC η p.1 + OneSidedOscBridge.lineC η p.2) *
        OneSidedOscBridge.WC (OneSidedOscBridge.lineC η p.1) (OneSidedOscBridge.lineC η p.2) *
        (GouMainParity.signedH q (OneSidedOscBridge.lineC η p.1) (OneSidedOscBridge.lineC η p.2) *
          GouReflectedKernel.kernel q (OneSidedOscBridge.lineC η p.1) (OneSidedOscBridge.lineC η p.2))) := by
    have hbase := OneSidedOscBridge.integrable_reflected_combo q hq3 hη hη1
      (GouMainAnalytic.Me q 0 : ℂ) (-(GouMainAnalytic.Me q 1 : ℂ))
    refine (OneSidedOscBridge.integrable_pow_mul hNpos (η := η) hbase).congr
      (Eventually.of_forall fun p => ?_)
    dsimp only [GouMainParity.signedH]
    ring
  refine ((h1_int.sub h2_int).sub h3_int).congr (Eventually.of_forall fun p => ?_)
  simp only [Pi.sub_apply]
  rw [hline]
  simp_rw [hF]
  rw [OneSidedOscBridge.mixed_F_eq hGRH q hq3 hη hη1
    (OneSidedOscBridge.lineC η p.1) (OneSidedOscBridge.lineC η p.2)
    (OneSidedOscBridge.lineC_re η p.1) (OneSidedOscBridge.lineC_re η p.2)]
  ring

end
end FiniteZeroCorrToDeficit

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtFiniteZeroCorrelationToDeficit : (by
  classical
  exact let ζq := fun (q : ℕ) (s : ℂ) => riemannZeta s * ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-s))
    let Aq := fun (q : ℕ) (a b c d : ℂ) => ∏' p : ℕ, if Nat.Prime p ∧ ¬ p ∣ q then ((1 - (p : ℂ) ^ (-c - d)) * (1 - (p : ℂ) ^ (-a - d) - (p : ℂ) ^ (-b - c) + (p : ℂ) ^ (-c - d))) / ((1 - (p : ℂ) ^ (-a - d)) * (1 - (p : ℂ) ^ (-b - c))) else 1
    let Zq := fun (q : ℕ) (a b c d : ℂ) => ζq q (a + b) * ζq q (c + d) / (ζq q (a + d) * ζq q (b + c)) * Aq q a b c d
    let prim := fun (q : ℕ) [NeZero q] => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
    let Me := fun (q : ℕ) [NeZero q] (e : ℕ) => ((prim q).filter (fun χ => χ (-1 : ZMod q) = (-1 : ℂ) ^ e)).card
    let Xqe := fun (q e : ℕ) (s : ℂ) => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - s) * Complex.Gamma ((1 - s + (e : ℂ)) / 2) / Complex.Gamma ((s + (e : ℂ)) / 2)
    let Hq := fun (q : ℕ) [NeZero q] (a b : ℂ) => (Me q 0 : ℂ) * Xqe q 0 a * Xqe q 0 b + (Me q 1 : ℂ) * Xqe q 1 a * Xqe q 1 b
    let invq : ℕ → ℂ → ℂ := fun q z => if z=1 then 0 else (ζq q z)⁻¹
    let Bq := fun (q : ℕ) (a b s t : ℂ) =>
      ζq q (s+t) * invq q (a+t) * invq q (b+s) * Aq q a b s t
    let regularMain := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ((prim q).card : ℂ) * ζq q (a+b) * Bq q a b s t +
        Hq q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t
    let GRH := ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ),
      0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let sinc : ℝ → ℝ := fun x =>
      if x=1 then 1 else Real.sin (Real.pi*(x-1))/(Real.pi*(x-1))
    let w : ℝ → ℂ := fun x => ((Real.exp (20*(1-x))*(sinc x)^2 : ℝ) : ℂ)
    let W : ℂ → ℂ → ℂ := fun s t =>
      Complex.Gamma (s+1/2) * Complex.Gamma (t+1/2) /
      Complex.Gamma (s+t+1) * mellin w (s+t+1)
    let signedH := fun (q : ℕ) [NeZero q] (a b : ℂ) =>
      (Me q 0 : ℂ)*Xqe q 0 a*Xqe q 0 b-(Me q 1 : ℂ)*Xqe q 1 a*Xqe q 1 b
    let signedR := fun (q : ℕ) [NeZero q] (a b s t : ℂ) =>
      ∑ χ ∈ prim q, χ (-1 : ZMod q) *
        (χ.LFunction a * (star χ).LFunction b / (χ.LFunction s * (star χ).LFunction t))
    let F := fun (q : ℕ) [NeZero q] (s t u v : ℂ) =>
      let a := s+u
      let b := t+v
      W s t * (signedR q a b s t -
        ((Me q 0 : ℂ)-(Me q 1 : ℂ))*ζq q (a+b)*Bq q a b s t -
        signedH q a b * ζq q (2-a-b) * Bq q (1-b) (1-a) s t)
    let C₀ : ℝ := ∏' p : ℕ,
      if p.Prime ∧ 2 < p then 1-1/((p : ℝ)-1)^2 else 1
    let SS := fun N : ℕ => 2*C₀*∏ p ∈ N.primeFactors.filter (fun p => 2 < p),
      ((p : ℝ)-1)/((p : ℝ)-2)
    let line := fun (η y : ℝ) => ((1/2+η : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let H := fun q : ℕ => 30*Real.log (2*(q : ℝ))+60
    let point := fun (u y : ℝ) => ((1/2+u : ℝ) : ℂ)+(y : ℂ)*Complex.I
    let G := fun z : ℂ => deriv Complex.Gamma z / Complex.Gamma z
    let P := fun (q : ℕ) (χ : DirichletCharacter ℂ q) =>
      if χ (-1 : ZMod q) = 1 then (0 : ℂ) else 1
    let M := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (γ : ℝ) =>
      (analyticOrderAt χ.completedLFunction (point 0 γ)).toNat
    let D := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (z : ℂ) =>
      deriv χ.LFunction z / χ.LFunction z
    let K := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (u y γ : ℝ) =>
      (M q χ γ : ℂ)*((point u y-point 0 γ)⁻¹-(point (5/2) y-point 0 γ)⁻¹)
    let U := fun (q : ℕ) (η : ℝ) => (2 : ℝ)^47*Real.sqrt (2*(q : ℝ))/η^2
    let trunc := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (η y : ℝ) =>
      let a := P q χ
      let s := point η y
      let S := point (5/2) y
      (G ((S+a)/2)-G ((s+a)/2))/2 +
        ∑' γ : ℝ, if χ.completedLFunction (point 0 γ) = 0 ∧ |γ| ≤ H q+U q η
          then K q χ η y γ else 0
    let adjusted := fun (q : ℕ) [NeZero q] (η x y : ℝ) =>
      let s := line η x
      let t := line η y
      let actual := ∑ χ ∈ prim q, χ (-1 : ZMod q)*D q χ s*D q (star χ) t
      let fixed := ∑ χ ∈ prim q, χ (-1 : ZMod q)*trunc q χ η x*trunc q (star χ) η y
      deriv (fun v : ℂ => deriv (fun u : ℂ => F q s t u v) 0) 0 + W s t*(fixed-actual)
    let C := fun (N : ℕ) (η : ℝ) (q : ℕ) [NeZero q] =>
      ∫ p : ℝ × ℝ in {p | |p.1| ≤ H q ∧ |p.2| ≤ H q},
        Complex.exp (((Real.log (N : ℝ) * (p.1+p.2) : ℝ) : ℂ)*Complex.I) *
          adjusted q η p.1 p.2
    let loss := fun (N : ℕ) (η : ℝ) =>
      -(N : ℝ)^(2*η)/((N.totient : ℝ)*(2*Real.pi)^2) *
        (∑ q ∈ N.divisors.filter (fun q => 25 ≤ q),
          if hq : q = 0 then 0 else @C N η q ⟨hq⟩).re
    let mass := fun N : ℕ =>
      (∑ m ∈ Finset.range (N+1),
        (Real.sqrt (m : ℝ)*ArithmeticFunction.vonMangoldt m)*
        (Real.sqrt ((N-m : ℕ) : ℝ)*ArithmeticFunction.vonMangoldt (N-m)))/(N : ℝ)^2
    GRH → ∀ η : ℝ, (2 : ℝ)^(-24 : ℝ) ≤ η → η ≤ 1/16 →
      ∀ N : ℕ, 4000000000000000000 ≤ N → Even N →
        loss N η ≤ 3051/32768 → SS N*(Real.pi/8)-mass N ≤ 3/8) := by
  classical
  open FiniteZeroCorrToDeficit in
  intro ζq Aq Zq prim Me Xqe Hq invq Bq regularMain GRH sinc w W signedH signedR F C₀ SS line H
    point G P M D K U trunc adjusted C loss mass
    hGRH η hη_lo hη1 N hN hEven hloss
  obtain ⟨hη, hext_cond, hanc_ext_cap⟩ := eta_bounds hη_lo
  have hNpos : 0 < N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNR0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hφ0 : (0 : ℝ) < (N.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hNpos
  have h2pi2 : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
  have hcoeff_pos : 0 < (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) := by positivity
  have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ (1 + 2 * η) := Real.rpow_pos_of_pos hNR0 _
  have hNpowC_ne : (((N : ℝ) ^ (1 + 2 * η) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hNpow_pos.ne'
  set α : ℝ := 5 / 2 - η
  have hα0 : 0 ≤ α := by dsimp [α]; linarith
  have hα1 : α ≤ 5 / 2 := by dsimp [α]; linarith
  let D25 : Finset ℕ := N.divisors.filter (fun q => 25 ≤ q)
  let boxQ : ℕ → Set (ℝ × ℝ) := fun q => {p : ℝ × ℝ | |p.1| ≤ H q ∧ |p.2| ≤ H q}
  let extQ : ℕ → Set (ℝ × ℝ) := fun q => {p : ℝ × ℝ | H q < |p.1| ∨ H q < |p.2|}
  have hcompl (q : ℕ) : (boxQ q)ᶜ = extQ q := by
    ext p; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, boxQ, extQ, not_and_or, not_le]
  have hmeas_box (q : ℕ) : MeasurableSet (boxQ q) :=
    ((isClosed_le (continuous_abs.comp continuous_fst) continuous_const).inter
      (isClosed_le (continuous_abs.comp continuous_snd) continuous_const)).measurableSet
  -- Define the four integrands for each q with NeZero q
  let pairsFn := fun (q : ℕ) [NeZero q] (a b : ℝ) (s t : ℂ) =>
    ∑ χ ∈ prim q, χ (-1 : ZMod q) * D q χ (s + (a : ℂ)) * D q (star χ) (t + (b : ℂ))
  let fullL := fun (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (y : ℝ) =>
    D q χ (point η y) - D q χ (point (5 / 2) y)
  let origF := fun (q : ℕ) [NeZero q] (p : ℝ × ℝ) =>
    phaseFn N p * deriv (fun v : ℂ => deriv (fun u : ℂ => F q (line η p.1) (line η p.2) u v) 0) 0
  let adjF := fun (q : ℕ) [NeZero q] (p : ℝ × ℝ) =>
    phaseFn N p * adjusted q η p.1 p.2
  let ancF := fun (q : ℕ) [NeZero q] (p : ℝ × ℝ) =>
    let s := line η p.1
    let t := line η p.2
    phaseFn N p * W s t * (pairsFn q α 0 s t + pairsFn q 0 α s t - pairsFn q α α s t)
  let difF := fun (q : ℕ) [NeZero q] (p : ℝ × ℝ) =>
    let s := line η p.1
    let t := line η p.2
    phaseFn N p * W s t *
      (∑ χ ∈ prim q, χ (-1 : ZMod q) *
        (fullL q χ p.1 * fullL q (star χ) p.2 - trunc q χ η p.1 * trunc q (star χ) η p.2))
  -- Pointwise algebraic decomposition: origF = adjF + ancF + difF
  have hpt : ∀ (q : ℕ) [NeZero q] (p : ℝ × ℝ), origF q p = adjF q p + ancF q p + difF q p := by
    intro q _ p
    set s := line η p.1
    set t := line η p.2
    have hsα : s + (α : ℂ) = point (5 / 2) p.1 := by
      dsimp only [s, line, point, α]; push_cast; ring
    have htα : t + (α : ℂ) = point (5 / 2) p.2 := by
      dsimp only [t, line, point, α]; push_cast; ring
    have hpt1 : point η p.1 = s := rfl
    have hpt2 : point η p.2 = t := rfl
    have hsum_id :
        (pairsFn q α 0 s t + pairsFn q 0 α s t - pairsFn q α α s t) +
        (∑ χ ∈ prim q, χ (-1 : ZMod q) *
          (fullL q χ p.1 * fullL q (star χ) p.2 - trunc q χ η p.1 * trunc q (star χ) η p.2)) =
        (∑ χ ∈ prim q, χ (-1 : ZMod q) * D q χ s * D q (star χ) t) -
        (∑ χ ∈ prim q, χ (-1 : ZMod q) * trunc q χ η p.1 * trunc q (star χ) η p.2) := by
      dsimp only [pairsFn, fullL]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun χ _ => ?_
      rw [hsα, htα, hpt1, hpt2]
      simp only [Complex.ofReal_zero, add_zero]
      ring
    dsimp only [origF, adjF, ancF, difF, adjusted]
    calc phaseFn N p * deriv (fun v : ℂ => deriv (fun u : ℂ => F q s t u v) 0) 0
        = phaseFn N p * (deriv (fun v : ℂ => deriv (fun u : ℂ => F q s t u v) 0) 0 +
            W s t * ((∑ χ ∈ prim q, χ (-1 : ZMod q) * trunc q χ η p.1 * trunc q (star χ) η p.2) -
              (∑ χ ∈ prim q, χ (-1 : ZMod q) * D q χ s * D q (star χ) t))) +
          phaseFn N p * W s t *
            ((∑ χ ∈ prim q, χ (-1 : ZMod q) * D q χ s * D q (star χ) t) -
              (∑ χ ∈ prim q, χ (-1 : ZMod q) * trunc q χ η p.1 * trunc q (star χ) η p.2)) := by
          ring
      _ = _ := by rw [← hsum_id]; ring
  -- Integrability of ancF on ℝ × ℝ from ShiftedLogDerivativeMellin
  have hanc_int : ∀ (q : ℕ) [NeZero q], 25 ≤ q → MeasureTheory.Integrable (ancF q) := by
    intro q _ hq
    have hq3 : 3 ≤ q := by omega
    have h1 := (Conjectures.Goldbach.AlpogeRouteRatiosSqrtShiftedLogDerivativeMellin
      hGRH N q hN2 hq3 η hη hη1 α 0 hα0 hα1 le_rfl (by norm_num)).1
    have h2 := (Conjectures.Goldbach.AlpogeRouteRatiosSqrtShiftedLogDerivativeMellin
      hGRH N q hN2 hq3 η hη hη1 0 α le_rfl (by norm_num) hα0 hα1).1
    have h3 := (Conjectures.Goldbach.AlpogeRouteRatiosSqrtShiftedLogDerivativeMellin
      hGRH N q hN2 hq3 η hη hη1 α α hα0 hα1 hα0 hα1).1
    have hcomb := ((h1.add h2).sub h3).const_mul ((((N : ℝ) ^ (1 + 2 * η) : ℝ) : ℂ)⁻¹)
    refine hcomb.congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [ancF, pairsFn]
    have hcp : (N : ℂ) ^ (line η p.1 + line η p.2) =
        (((N : ℝ) ^ (1 + 2 * η) : ℝ) : ℂ) * phaseFn N p := by
      simpa only [pointFn] using cpow_point_add_eq hNpos η p.1 p.2
    change (((N : ℝ) ^ (1 + 2 * η) : ℝ) : ℂ)⁻¹ *
        ((N : ℂ) ^ (line η p.1 + line η p.2) * W (line η p.1) (line η p.2) *
          pairsFn q α 0 (line η p.1) (line η p.2) +
         (N : ℂ) ^ (line η p.1 + line η p.2) * W (line η p.1) (line η p.2) *
          pairsFn q 0 α (line η p.1) (line η p.2) -
         (N : ℂ) ^ (line η p.1 + line η p.2) * W (line η p.1) (line η p.2) *
          pairsFn q α α (line η p.1) (line η p.2)) = _
    rw [hcp]
    field_simp [hNpowC_ne]
    ring
  -- Integrability of origF on ℝ × ℝ
  have horig_int : ∀ (q : ℕ) [NeZero q], 25 ≤ q → MeasureTheory.Integrable (origF q) := by
    intro q _ hq
    have hq3 : 3 ≤ q := by omega
    have h0 := FiniteZeroCorrToDeficit.orig_integrable_real hGRH N q hN2 hq3 hη hη1
    refine (h0.const_mul ((((N : ℝ) ^ (1 + 2 * η) : ℝ) : ℂ)⁻¹)).congr (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [origF]
    have hcp : (N : ℂ) ^ (line η p.1 + line η p.2) =
        (((N : ℝ) ^ (1 + 2 * η) : ℝ) : ℂ) * phaseFn N p := by
      simpa only [pointFn] using cpow_point_add_eq hNpos η p.1 p.2
    rw [hcp, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hNpowC_ne, one_mul]
  -- Integrability of difF on boxQ q
  have hdif_int : ∀ (q : ℕ) [NeZero q], 25 ≤ q → MeasureTheory.IntegrableOn (difF q) (boxQ q) := by
    intro q _ hq
    exact integrableOn_dif_box hGRH hq hη hη1
  -- Per-conductor integral identity on boxQ q
  have hper_q : ∀ q ∈ D25,
      (if hq : q = 0 then (0 : ℂ) else ∫ p : ℝ × ℝ in boxQ q, @origF q ⟨hq⟩ p) =
      (if hq : q = 0 then (0 : ℂ) else @C N η q ⟨hq⟩) +
      (if hq : q = 0 then (0 : ℂ) else ∫ p : ℝ × ℝ, @ancF q ⟨hq⟩ p) -
      (if hq : q = 0 then (0 : ℂ) else ∫ p : ℝ × ℝ in extQ q, @ancF q ⟨hq⟩ p) +
      (if hq : q = 0 then (0 : ℂ) else ∫ p : ℝ × ℝ in boxQ q, @difF q ⟨hq⟩ p) := by
    intro q hqD
    have hq25 : 25 ≤ q := (Finset.mem_filter.mp hqD).2
    have hq0 : q ≠ 0 := by omega
    simp only [dif_neg hq0]
    letI : NeZero q := ⟨hq0⟩
    have ho : MeasureTheory.IntegrableOn (origF q) (boxQ q) := (horig_int q hq25).integrableOn
    have ha : MeasureTheory.Integrable (ancF q) := hanc_int q hq25
    have hd : MeasureTheory.IntegrableOn (difF q) (boxQ q) := hdif_int q hq25
    have hadj : MeasureTheory.IntegrableOn (adjF q) (boxQ q) := by
      have heq : adjF q = fun p => origF q p - ancF q p - difF q p := by
        funext p; linear_combination -(hpt q p)
      rw [heq]
      exact (ho.sub ha.integrableOn).sub hd
    have hbox_add : (∫ p : ℝ × ℝ in boxQ q, origF q p) =
        (∫ p : ℝ × ℝ in boxQ q, adjF q p) +
        (∫ p : ℝ × ℝ in boxQ q, ancF q p) +
        (∫ p : ℝ × ℝ in boxQ q, difF q p) := by
      have heq : origF q = fun p => adjF q p + ancF q p + difF q p := funext (hpt q)
      have h12 : MeasureTheory.IntegrableOn (fun p => adjF q p + ancF q p) (boxQ q) :=
        hadj.add ha.integrableOn
      rw [heq]
      dsimp only
      rw [MeasureTheory.integral_add h12 hd, MeasureTheory.integral_add hadj ha.integrableOn]
    have hanc_split : (∫ p : ℝ × ℝ in boxQ q, ancF q p) =
        (∫ p : ℝ × ℝ, ancF q p) - (∫ p : ℝ × ℝ in extQ q, ancF q p) := by
      have h := MeasureTheory.integral_add_compl (hmeas_box q) ha
      rw [hcompl q] at h
      linear_combination h
    change (∫ p : ℝ × ℝ in boxQ q, origF q p) =
      (∫ p : ℝ × ℝ in boxQ q, adjF q p) + (∫ p : ℝ × ℝ, ancF q p) -
      (∫ p : ℝ × ℝ in extQ q, ancF q p) + (∫ p : ℝ × ℝ in boxQ q, difF q p)
    rw [hbox_add, hanc_split]
    ring
  -- Sum over D25
  set S_orig : ℂ := ∑ q ∈ D25, if hq : q = 0 then (0 : ℂ) else
    ∫ p : ℝ × ℝ in boxQ q, @origF q ⟨hq⟩ p
  set S_adj : ℂ := ∑ q ∈ D25, if hq : q = 0 then (0 : ℂ) else @C N η q ⟨hq⟩
  set S_anc : ℂ := ∑ q ∈ D25, if hq : q = 0 then (0 : ℂ) else ∫ p : ℝ × ℝ, @ancF q ⟨hq⟩ p
  set S_anc_ext : ℂ := ∑ q ∈ D25, if hq : q = 0 then (0 : ℂ) else ∫ p : ℝ × ℝ in extQ q, @ancF q ⟨hq⟩ p
  set S_dif : ℂ := ∑ q ∈ D25, if hq : q = 0 then (0 : ℂ) else ∫ p : ℝ × ℝ in boxQ q, @difF q ⟨hq⟩ p
  have hS_eq : S_orig = S_adj + S_anc - S_anc_ext + S_dif := by
    dsimp only [S_orig, S_adj, S_anc, S_anc_ext, S_dif]
    rw [Finset.sum_congr rfl hper_q]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  -- Bound 1: Anchor full integral ≤ 1/2048
  have hB_anc : (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) * |S_anc.re| ≤ 1 / 2048 := by
    have hAB := Conjectures.Goldbach.AlpogeRouteRatiosSqrtLogDerivativeAnchorBudget hGRH η hη hη1 N hN
    dsimp only at hAB
    have hscale : (∑ q ∈ D25, if hq : q = 0 then (0 : ℂ) else
        ∫ p : ℝ × ℝ, (N : ℂ) ^ (line η p.1 + line η p.2) * W (line η p.1) (line η p.2) *
          (@pairsFn q ⟨hq⟩ α 0 (line η p.1) (line η p.2) +
            @pairsFn q ⟨hq⟩ 0 α (line η p.1) (line η p.2) -
            @pairsFn q ⟨hq⟩ α α (line η p.1) (line η p.2))) /
        (((N : ℝ) * (N.totient : ℝ) * (2 * Real.pi) ^ 2 : ℝ) : ℂ) =
        (((N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) : ℝ) : ℂ) * S_anc := by
      have hsum : (∑ q ∈ D25, if hq : q = 0 then (0 : ℂ) else
          ∫ p : ℝ × ℝ, (N : ℂ) ^ (line η p.1 + line η p.2) * W (line η p.1) (line η p.2) *
            (@pairsFn q ⟨hq⟩ α 0 (line η p.1) (line η p.2) +
              @pairsFn q ⟨hq⟩ 0 α (line η p.1) (line η p.2) -
              @pairsFn q ⟨hq⟩ α α (line η p.1) (line η p.2))) =
          (((N : ℝ) ^ (1 + 2 * η) : ℝ) : ℂ) * S_anc := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hq0 : q = 0
        · simp [hq0]
        · simp only [dif_neg hq0]
          letI : NeZero q := ⟨hq0⟩
          rw [← MeasureTheory.integral_const_mul]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
          have hcp : (N : ℂ) ^ (line η p.1 + line η p.2) =
              (((N : ℝ) ^ (1 + 2 * η) : ℝ) : ℂ) * phaseFn N p := by
            simpa only [pointFn] using cpow_point_add_eq hNpos η p.1 p.2
          dsimp only [ancF]
          rw [hcp]; ring
      rw [hsum, mul_div_right_comm]
      congr 1
      rw [← Complex.ofReal_div]
      congr 1
      rw [Real.rpow_add hNR0, Real.rpow_one]
      field_simp [hNR0.ne', hφ0.ne', h2pi2.ne']
    have hnorm_le : (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) * ‖S_anc‖ ≤ 1 / 2048 := by
      have h1 : ‖(((N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) : ℝ) : ℂ) * S_anc‖ ≤ 1 / 2048 := by
        rw [← hscale]; exact hAB
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoeff_pos.le] at h1
      exact h1
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm S_anc) hcoeff_pos.le).trans hnorm_le
  -- Bound 2: Anchor exterior ≤ 1/32768
  have hB_anc_ext : (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) * |S_anc_ext.re| ≤ 1 / 32768 := by
    have hAE := Conjectures.Goldbach.AlpogeRouteRatiosSqrtLogDerivativeAnchorExterior hGRH η hη hη1 N hN
    dsimp only at hAE
    have hnorm_sum : ‖S_anc_ext‖ ≤ ∑ q ∈ D25, if hq : q = 0 then (0 : ℝ) else
        ∫ p : ℝ × ℝ in extQ q,
          ‖W (line η p.1) (line η p.2) *
            (@pairsFn q ⟨hq⟩ α 0 (line η p.1) (line η p.2) +
              @pairsFn q ⟨hq⟩ 0 α (line η p.1) (line η p.2) -
              @pairsFn q ⟨hq⟩ α α (line η p.1) (line η p.2))‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      by_cases hq0 : q = 0
      · simp [hq0]
      · simp only [dif_neg hq0]
        letI : NeZero q := ⟨hq0⟩
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
        refine MeasureTheory.setIntegral_congr_fun ((hmeas_box q).compl.congr (hcompl q)) fun p _ => ?_
        dsimp only [ancF]
        rw [mul_assoc, norm_mul, norm_phaseFn, one_mul]
    calc (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) * |S_anc_ext.re|
        ≤ (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) * ‖S_anc_ext‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hcoeff_pos.le
      _ ≤ (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) *
            (∑ q ∈ D25, if hq : q = 0 then (0 : ℝ) else
              ∫ p : ℝ × ℝ in extQ q,
                ‖W (line η p.1) (line η p.2) *
                  (@pairsFn q ⟨hq⟩ α 0 (line η p.1) (line η p.2) +
                    @pairsFn q ⟨hq⟩ 0 α (line η p.1) (line η p.2) -
                    @pairsFn q ⟨hq⟩ α α (line η p.1) (line η p.2))‖) :=
          mul_le_mul_of_nonneg_left hnorm_sum hcoeff_pos.le
      _ ≤ 3 * (2 : ℝ) ^ (-90 : ℝ) / η ^ 2 := hAE
      _ ≤ 1 / 32768 := hanc_ext_cap
  -- Bound 3: Fixed zero window truncation ≤ 1/8192
  have hB_dif : (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) * |S_dif.re| ≤ 1 / 8192 := by
    have hFZ := Conjectures.Goldbach.AlpogeRouteRatiosSqrtFixedZeroWindowMellinBudget hGRH η hη hη1 N hN
    dsimp only at hFZ
    have hnorm_sum : ‖S_dif‖ ≤ ∑ q ∈ D25, if hq : q = 0 then (0 : ℝ) else
        ∫ p : ℝ × ℝ in boxQ q,
          ‖W (point η p.1) (point η p.2) *
            (∑ χ ∈ @prim q ⟨hq⟩, χ (-1 : ZMod q) *
              (@fullL q ⟨hq⟩ χ p.1 * @fullL q ⟨hq⟩ (star χ) p.2 -
                @trunc q ⟨hq⟩ χ η p.1 * @trunc q ⟨hq⟩ (star χ) η p.2))‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
      by_cases hq0 : q = 0
      · simp [hq0]
      · simp only [dif_neg hq0]
        letI : NeZero q := ⟨hq0⟩
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
        refine MeasureTheory.setIntegral_congr_fun (hmeas_box q) fun p _ => ?_
        dsimp only [difF]
        rw [mul_assoc, norm_mul, norm_phaseFn, one_mul]
    calc (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) * |S_dif.re|
        ≤ (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) * ‖S_dif‖ :=
          mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hcoeff_pos.le
      _ ≤ (N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) *
            (∑ q ∈ D25, if hq : q = 0 then (0 : ℝ) else
              ∫ p : ℝ × ℝ in boxQ q,
                ‖W (point η p.1) (point η p.2) *
                  (∑ χ ∈ @prim q ⟨hq⟩, χ (-1 : ZMod q) *
                    (@fullL q ⟨hq⟩ χ p.1 * @fullL q ⟨hq⟩ (star χ) p.2 -
                      @trunc q ⟨hq⟩ χ η p.1 * @trunc q ⟨hq⟩ (star χ) η p.2))‖) :=
          mul_le_mul_of_nonneg_left hnorm_sum hcoeff_pos.le
      _ ≤ 1 / 8192 := hFZ
  -- Combine into the 3/32 interior bound and apply OneSidedOscillatoryInteriorAssembly!
  have horig_bound :
      -(N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) * S_orig.re ≤ 3 / 32 := by
    have hre : S_orig.re = S_adj.re + S_anc.re - S_anc_ext.re + S_dif.re := by
      rw [hS_eq]; simp only [Complex.add_re, Complex.sub_re]
    have h1 := (abs_le.mp (show |((N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2)) * S_anc.re| ≤ 1 / 2048 by
      rw [abs_mul, abs_of_pos hcoeff_pos]; exact hB_anc))
    have h2 := (abs_le.mp (show |((N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2)) * S_anc_ext.re| ≤ 1 / 32768 by
      rw [abs_mul, abs_of_pos hcoeff_pos]; exact hB_anc_ext))
    have h3 := (abs_le.mp (show |((N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2)) * S_dif.re| ≤ 1 / 8192 by
      rw [abs_mul, abs_of_pos hcoeff_pos]; exact hB_dif))
    have hloss' : -(N : ℝ) ^ (2 * η) / ((N.totient : ℝ) * (2 * Real.pi) ^ 2) * S_adj.re ≤ 3051 / 32768 :=
      hloss
    rw [hre, neg_div] at *
    linarith
  exact Conjectures.Goldbach.AlpogeRouteRatiosSqrtOneSidedOscillatoryInteriorAssembly
    hGRH η hη hη1 hext_cond N hN hEven horig_bound

