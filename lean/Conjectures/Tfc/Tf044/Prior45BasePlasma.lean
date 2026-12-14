import Conjectures.Tfc.Tf000.KernelIntegrability
import Mathlib

-- Adapted from Goldbach Proofs Tf045.BasePlasma (Apache-2.0).
section Prior45BasePlasma
section PartAnchorCore
open MeasureTheory TfcTf000 Filter Topology Set Metric
noncomputable section
namespace TF45Base
variable {N : ℕ} {α R S : ℝ} {ρ σ : Profile N}

def volPot (α : ℝ) (ρ : Profile N) (x : Space N) : ℝ :=
  ∫ y, rieszKernel N α (x-y)*ρ y

structure Plasma (α R : ℝ) (ρ : Profile N) : Prop where
  rp : 0 < R
  cont : Continuous ρ
  pos : ∀ x, ‖x‖ < R → 0 < ρ x
  out : ∀ x, R ≤ ‖x‖ → ρ x = 0
  rad : ∀ x y, ‖x‖ = ‖y‖ → ρ x = ρ y
  strict : ∀ x y, ‖x‖ < R → ‖x‖ < ‖y‖ → ρ y < ρ x
  eq : ∀ x, ρ x = max (volPot α ρ x - 1) 0

lemma Plasma.comp (h : Plasma α R ρ) : HasCompactSupport ρ := by
  apply HasCompactSupport.intro' (isCompact_closedBall (0 : Space N) R)
  · exact isClosed_closedBall
  intro x hx
  exact h.out x (by simpa using (not_le.mp (mt mem_closedBall.mpr hx)).le)

lemma Plasma.inside (h : Plasma α R ρ) {x} (hx : ‖x‖ < R) : volPot α ρ x - ρ x = 1 := by
  have p := h.pos x hx
  have e := h.eq x
  rcases max_choice (volPot α ρ x - 1) 0 with h|h <;> linarith

variable (hn : 1 ≤ N) (ha : 0 < α) (han : α < N)
include hn ha han

lemma volInt (hc : Continuous ρ) (hs : HasCompactSupport ρ) (x : Space N) :
    Integrable (fun y => rieszKernel N α (x-y)*ρ y) volume := by
  obtain ⟨M, hM⟩ := hs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine rieszKernel_convolution_integrable_of_bounded_compact_density hn ha han
    hc.aestronglyMeasurable hs (M := |M|) (.of_forall fun y => ?_) x
  by_cases hy : y ∈ tsupport ρ
  · exact (hM y hy).trans (le_abs_self M)
  simp [image_eq_zero_of_notMem_tsupport hy]

lemma volCont (hc : Continuous ρ) (hs : HasCompactSupport ρ) : Continuous (volPot α ρ) := by
  have hi : LocallyIntegrable (rieszKernel N α) volume := rieszKernel_locallyIntegrable hn ha han
  have ht := hs.continuous_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hi hc
  convert ht using 1
  ext x
  exact (MeasureTheory.convolution_mul_swap).symm

lemma volFubini (hc : Continuous ρ) (hs : HasCompactSupport ρ)
    (gc : Continuous σ) (gs : HasCompactSupport σ) :
    (∫ x, σ x * volPot α ρ x) = ∫ x, ρ x * volPot α σ x := by
  have hi : Integrable (fun z : Space N × Space N => σ z.1 *
      (rieszKernel N α (z.1-z.2)*ρ z.2)) (volume.prod volume) := by
    have hm : Measurable (fun z : Space N × Space N => rieszKernel N α (z.1-z.2)) :=
      (rieszKernel_measurable _ _).comp (measurable_fst.sub measurable_snd)
    rw [integrable_prod_iff]
    case h1f => exact ((gc.measurable.comp measurable_fst).mul
      (hm.mul (hc.measurable.comp measurable_snd))).aestronglyMeasurable
    refine ⟨.of_forall fun x => (volInt hn ha han hc hs x).const_mul (σ x), ?_⟩
    have ht := volCont hn ha han hc.abs hs.abs
    apply (gc.abs.mul ht).integrable_of_hasCompactSupport (gs.abs.mul_right)
      |>.congr
    filter_upwards with x
    simp only [Pi.mul_apply,volPot,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (rieszKernel_nonneg ha han _), integral_const_mul]
  simp only [volPot, ← integral_const_mul]
  rw [integral_integral_swap (f := fun x y => σ x * (rieszKernel N α (x-y)*ρ y)) hi]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  have e : rieszKernel N α (y-x) = rieszKernel N α (x-y) := by
    rw [rieszKernel_eq_norm_rpow han]
    simp only [norm_sub_rev y x]
  rw [e]
  ring

end TF45Base
end
end PartAnchorCore

section PartAnchorOuter
open MeasureTheory TfcTf000 Filter Topology Set Metric
noncomputable section
namespace TF45Base
variable {N : ℕ} {α R S : ℝ} {ρ σ : Profile N}

open scoped InnerProductSpace

private lemma radialDist {e w : Space N} (he : ‖e‖ = 1) {a b : ℝ}
    (ha : ‖w‖ < a) (hab : a < b) :
    ‖a • e - w‖ < ‖b • e - w‖ := by
  have h := real_inner_le_norm e w
  rw [he,one_mul] at h
  have h₁ : 0 < a := (norm_nonneg w).trans_lt ha
  have h₂ := h₁.trans hab
  apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
  simp only [norm_sub_sq_real,norm_smul,he,mul_one,Real.norm_of_nonneg h₁.le,
    Real.norm_of_nonneg h₂.le,real_inner_smul_left]
  nlinarith [mul_pos (sub_pos.mpr hab)
    (show 0 < a+b-2*⟪e,w⟫_ℝ by linarith)]

lemma Plasma.volRad (han : α < N) (h : Plasma α R ρ) (x y : Space N)
    (he : ‖x‖ = ‖y‖) : volPot α ρ x = volPot α ρ y := by
  let T := (ℝ ∙ (x-y))ᗮ.reflection
  have ht : T x = y := Submodule.reflection_sub he
  unfold volPot
  rw [← T.measurePreserving.integral_comp T.toHomeomorph.measurableEmbedding
    (fun z => rieszKernel N α (y-z)*ρ z)]
  apply integral_congr_ae
  filter_upwards with z
  simp only [rieszKernel_eq_norm_rpow han,← ht,← map_sub,T.norm_map,h.rad (T z) z (T.norm_map z)]

lemma Plasma.volStrict (hn : 1 ≤ N) (ha : 0 < α) (han : α < N) (h : Plasma α R ρ)
    (x y : Space N) (hx : R ≤ ‖x‖) (hxy : ‖x‖ < ‖y‖) :
    volPot α ρ y < volPot α ρ x := by
  have hy := (h.rp.trans_le hx).trans hxy
  let e := ‖y‖⁻¹ • y
  have he : ‖e‖ = 1 := by
    rw [show e = _ from rfl, norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hy.ne']
  let u := ‖x‖ • e
  have hu : ‖u‖ = ‖x‖ := by simp [u,norm_smul,he]
  have hv : ‖y‖ • e = y := smul_inv_smul₀ hy.ne' y
  rw [h.volRad han x u hu.symm]
  have hi := volInt hn ha han h.cont h.comp
  have s (z : Space N) (hz : ‖z‖ < R) :
      rieszKernel N α (y-z)*ρ z < rieszKernel N α (u-z)*ρ z := by
    have h₁ : 0 < ‖u-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
      (fun hh => (hz.trans_le hx).ne (by rw [←hh,hu])))
    have hh := radialDist he (hz.trans_le hx) hxy
    rw [hv] at hh
    simp only [rieszKernel_eq_norm_rpow han]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
      (Real.rpow_lt_rpow_of_neg h₁ hh (sub_neg.mpr han)) (rieszConstant_pos ha han)) (h.pos z hz)
  apply sub_pos.mp
  unfold volPot
  rw [← integral_sub (hi u) (hi y)]
  apply (integral_pos_iff_support_of_nonneg_ae _ ((hi u).sub (hi y))).mpr
  · apply lt_of_lt_of_le (measure_ball_pos volume (0 : Space N) h.rp)
    apply measure_mono
    intro z hz
    exact sub_ne_zero.mpr (s z (by simpa using hz)).ne'
  · filter_upwards with z
    by_cases hz : ‖z‖ < R
    · exact sub_nonneg.mpr (s z hz).le
    simp [h.out z (not_lt.mp hz)]

end TF45Base
end
end PartAnchorOuter

section PartAnchorRadius
open MeasureTheory TfcTf000 Filter Topology Set Metric
noncomputable section
namespace TF45Base
variable {N : ℕ} {α R S : ℝ} {ρ σ : Profile N}

def anchorDiff (ρ : Profile N) (t x : Space N) := ρ x - ρ (x+t)

lemma Plasma.diffComp (h : Plasma α R ρ) (t : Space N) :
    HasCompactSupport (anchorDiff ρ t) :=
  h.comp.sub (h.comp.comp_homeomorph (Homeomorph.addRight t))

lemma Plasma.diffCont (h : Plasma α R ρ) (t : Space N) :
    Continuous (anchorDiff ρ t) := h.cont.sub (h.cont.comp (continuous_id.add continuous_const))

lemma Plasma.diffPot (hn : 1 ≤ N) (ha : 0 < α) (han : α < N) (h : Plasma α R ρ)
    (t x : Space N) : volPot α (anchorDiff ρ t) x = anchorDiff (volPot α ρ) t x := by
  have hi := volInt hn ha han h.cont h.comp
  have hi' := (hi (x+t)).comp_add_right t
  simp only [add_sub_add_right_eq_sub] at hi'
  unfold anchorDiff volPot
  rw [← integral_add_right_eq_self (fun y => rieszKernel N α (x+t-y) * ρ y) t]
  simp only [add_sub_add_right_eq_sub,mul_sub]
  exact integral_sub (hi x) hi'

lemma Plasma.defect (h : Plasma α R ρ) (x : Space N) : volPot α ρ x - ρ x ≤ 1 := by
  linarith [h.eq x, le_max_left (volPot α ρ x - 1) 0]

lemma Plasma.outer (hn : 1 ≤ N) (ha : 0 < α) (han : α < N) (h : Plasma α R ρ)
    (x : Space N) (hx : R < ‖x‖) : volPot α ρ x - ρ x < 1 := by
  let y := (R/‖x‖) • x
  have hx' := h.rp.trans hx
  have hy : ‖y‖ = R := by
    have hr := h.rp
    rw [show y = _ from rfl,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hx'.ne']
  have hxy := h.volStrict hn ha han y x hy.ge (hy.trans_lt hx)
  linarith [h.out y hy.ge,h.out x hx.le,h.defect y]

private lemma compare (hn : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (h : Plasma α R ρ) (k : Plasma α S σ) (x y : Space N) (hxy : ‖x‖ ≤ ‖y‖) :
    0 ≤ (σ x - σ y) * ((volPot α ρ x - ρ x) - (volPot α ρ y - ρ y)) := by
  rcases hxy.eq_or_lt with e|lt
  · rw [k.rad x y e,sub_self,zero_mul]
  apply mul_nonneg
  · by_cases hx : ‖x‖ < S
    · exact sub_nonneg.mpr (k.strict x y hx lt).le
    rw [k.out x (not_lt.mp hx),k.out y ((not_lt.mp hx).trans hxy),sub_self]
  · apply sub_nonneg.mpr
    by_cases hx : ‖x‖ < R
    · rw [h.inside hx]
      exact h.defect y
    rw [h.out x (not_lt.mp hx),h.out y ((not_lt.mp hx).trans hxy), sub_zero,sub_zero]
    exact (h.volStrict hn ha han x y (not_lt.mp hx) lt).le

private lemma anchorNotLt (hn : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (h : Plasma α R ρ) (k : Plasma α S σ) (hrs : R < S) : False := by
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space N) zero_le_one
  let d := min R (S-R) / 4
  have hr := h.rp
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < R := by unfold d; linarith [min_le_left R (S-R)]
  let t := (2*d) • e
  have ht : ‖t‖ + R < S := by
    simp only [t,norm_smul,Real.norm_of_nonneg (show 0 ≤ 2*d by positivity),he,mul_one]
    unfold d
    linarith [min_le_right R (S-R)]
  let F := anchorDiff σ t
  let G := anchorDiff ρ t
  have hf := k.diffCont t
  have hg := h.diffCont t
  have cf := k.diffComp t
  have cg := h.diffComp t
  have hvg := volCont hn ha han hg cg
  let J := fun x => F x * (volPot α G x - G x)
  have hj : Continuous J := hf.mul (hvg.sub hg)
  have ij : Integrable J volume := hj.integrable_of_hasCompactSupport
    (cf.mul_right (f' := volPot α G - G))
  have z : (∫ x, J x) = 0 := by
    simp only [J,mul_sub]
    have i₁ : Integrable (fun x => F x * volPot α G x) volume :=
      (hf.mul hvg).integrable_of_hasCompactSupport cf.mul_right
    have i₂ : Integrable (fun x => F x * G x) volume :=
      (hf.mul hg).integrable_of_hasCompactSupport cf.mul_right
    rw [integral_sub i₁ i₂,sub_eq_zero]
    refine (volFubini hn ha han hg cg hf cf).trans ?_
    apply integral_congr_ae
    filter_upwards with x
    change G x * volPot α F x = F x * G x
    by_cases hx : G x = 0
    · rw [hx,zero_mul,mul_zero]
    have h₀ : ‖x‖ < R ∨ ‖x+t‖ < R := by
      by_contra! hh
      exact hx (by simp [G,anchorDiff,h.out x hh.1,h.out (x+t) hh.2])
    have h₁ : ‖x‖ < S ∧ ‖x+t‖ < S := by
      rcases h₀ with h₀|h₀
      · exact ⟨h₀.trans hrs,by linarith [norm_add_le x t]⟩
      · have hx₁ : ‖x‖ ≤ ‖x+t‖+‖t‖ := by simpa using norm_sub_le (x+t) t
        exact ⟨by linarith,h₀.trans hrs⟩
    have hf' : volPot α F x = F x := by
      unfold F
      rw [k.diffPot hn ha han]
      unfold anchorDiff
      linarith [k.inside h₁.1,k.inside h₁.2]
    rw [hf',mul_comm]
  have eq (x : Space N) : J x =
      (σ x - σ (x+t)) * ((volPot α ρ x - ρ x) - (volPot α ρ (x+t) - ρ (x+t))) := by
    unfold J F G
    rw [h.diffPot hn ha han]
    unfold anchorDiff
    ring
  have nn : ∀ x, 0 ≤ J x := by
    intro x
    rw [eq]
    rcases le_total ‖x‖ ‖x+t‖ with hx|hx
    · exact compare hn ha han h k x (x+t) hx
    · rw [← neg_sub (σ (x+t)) (σ x),← neg_sub (volPot α ρ (x+t) - ρ (x+t))
        (volPot α ρ x - ρ x),neg_mul_neg]
      exact compare hn ha han h k (x+t) x hx
  have hz : J = 0 := Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg nn ij).mp z) hj continuous_const
  let x := (R-d) • e
  have hx : ‖x‖ < R := by
    simp only [x,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hd'.le),he,mul_one]
    linarith
  have hy : R < ‖x+t‖ := by
    simp only [x,t,← add_smul,norm_smul,Real.norm_of_nonneg
      (show 0 ≤ R-d+2*d by linarith),he,mul_one]
    linarith
  have jp : 0 < J x := by
    rw [eq,h.inside hx]
    exact mul_pos (sub_pos.mpr (k.strict x (x+t) (hx.trans hrs) (hx.trans hy)))
      (sub_pos.mpr (h.outer hn ha han _ hy))
  exact jp.ne' (congrFun hz x)

theorem anchorRadius (hn : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (h : Plasma α R ρ) (k : Plasma α S σ) : R = S :=
  le_antisymm (not_lt.mp (anchorNotLt hn ha han k h)) (not_lt.mp (anchorNotLt hn ha han h k))

end TF45Base
end
end PartAnchorRadius

section PartAnchorScale
open MeasureTheory TfcTf000 Filter Topology Set Metric
noncomputable section
namespace TF45Base
variable {N : ℕ} {α R S : ℝ} {ρ σ : Profile N}

lemma dilateInt (f : Profile N) {t : ℝ} (ht : 0 < t) :
    (∫ x, f (t⁻¹ • x)) = t^(N:ℝ) * ∫ x, f x := by
  simpa only [Real.rpow_natCast, Space, finrank_euclideanSpace_fin,smul_eq_mul] using
    (volume : Measure (Space N)).integral_comp_inv_smul_of_nonneg f ht.le

lemma dilatePot (han : α < N) (f : Profile N) {t : ℝ} (ht : 0 < t) (x : Space N) :
    volPot α (fun y => f (t⁻¹ • y)) x = t^α * volPot α f (t⁻¹ • x) := by
  have hk (y : Space N) : rieszKernel N α (t • y) =
      t^(α-(N:ℝ))*rieszKernel N α y := by
    simp only [rieszKernel_eq_norm_rpow han,norm_smul,Real.norm_of_nonneg ht.le,
      Real.mul_rpow ht.le (norm_nonneg _)]
    ring
  have heq (y : Space N) : rieszKernel N α (x-y) * f (t⁻¹ • y) =
      t^(α-(N:ℝ)) * (rieszKernel N α (t⁻¹ • x-t⁻¹ • y) * f (t⁻¹ • y)) := by
    rw [← mul_assoc,← hk,← smul_sub,smul_inv_smul₀ ht.ne']
  unfold volPot
  simp_rw [heq]
  rw [integral_const_mul,dilateInt (fun z => rieszKernel N α (t⁻¹ • x-z)*f z) ht,
    ← mul_assoc,← Real.rpow_add ht,sub_add_cancel]

lemma dilateOut (out : ∀ x, R ≤ ‖x‖ → ρ x = 0) {t : ℝ} (ht : 0 < t)
    (x : Space N) (hx : t*R ≤ ‖x‖) : ρ (t⁻¹ • x) = 0 := by
  apply out
  rw [norm_smul,Real.norm_of_nonneg (by positivity),← div_eq_inv_mul,le_div_iff₀ ht,mul_comm]
  exact hx

lemma anchorCompact (out : ∀ x, R ≤ ‖x‖ → ρ x = 0) : HasCompactSupport ρ := by
  apply HasCompactSupport.intro' (isCompact_closedBall (0 : Space N) R) isClosed_closedBall
  intro x hx
  exact out x (by simpa using (not_le.mp (mt mem_closedBall.mpr hx)).le)

lemma dilateIdentity (hn : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (hc : Continuous ρ) (out : ∀ x, R ≤ ‖x‖ → ρ x = 0)
    (eqn : ∀ x, ‖x‖ < R → volPot α ρ x = ρ x)
    {t : ℝ} (ht : 1 < t) :
    (∫ x, ρ (t⁻¹ • x) * (volPot α ρ x - ρ x)) =
      (t^α - 1) * ∫ x, ρ x * ρ (t⁻¹ • x) := by
  have ht₀ := zero_lt_one.trans ht
  let f := fun x : Space N => ρ (t⁻¹ • x)
  have fc : Continuous f := hc.comp (continuous_const_smul t⁻¹)
  have fs : HasCompactSupport f := anchorCompact (dilateOut out ht₀)
  have hs := anchorCompact out
  have h₁ : Integrable (fun x => f x * volPot α ρ x) volume :=
    (fc.mul (volCont hn ha han hc hs)).integrable_of_hasCompactSupport fs.mul_right
  have h₂ : Integrable (fun x => f x * ρ x) volume :=
    (fc.mul hc).integrable_of_hasCompactSupport fs.mul_right
  change (∫ x, f x * (volPot α ρ x - ρ x)) = (t^α - 1) * ∫ x, ρ x * f x
  simp only [mul_sub, integral_sub h₁ h₂, sub_mul,one_mul]
  congr 1
  · rw [volFubini hn ha han hc hs fc fs, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : ‖x‖ < R
    · have hl : ‖t⁻¹ • x‖ < R := by
        rw [norm_smul,Real.norm_of_nonneg (by positivity),← div_eq_inv_mul,div_lt_iff₀ ht₀]
        exact hx.trans (lt_mul_of_one_lt_right ((norm_nonneg x).trans_lt hx) ht)
      unfold f
      rw [dilatePot han ρ ht₀,eqn _ hl,mul_left_comm]
    · simp [out x (not_lt.mp hx)]
  · exact integral_congr_ae (.of_forall fun x => mul_comm _ _)

lemma corrLimit (hc : Continuous ρ) (out : ∀ x, R ≤ ‖x‖ → ρ x = 0) :
    Tendsto (fun t : ℝ => ∫ x, ρ x * ρ (t⁻¹ • x)) (𝓝[>] 1) (𝓝 (∫ x, ρ x * ρ x)) := by
  have h : ContinuousOn (fun t : ℝ => ∫ x, ρ x * ρ (t⁻¹ • x)) (Ioi 0) := by
    apply continuousOn_integral_of_compact_support (isCompact_closedBall (0 : Space N) R)
    · unfold Function.uncurry
      intro z hz
      have hz' : 0 < z.1 := hz.1
      apply ContinuousAt.continuousWithinAt
      exact (hc.continuousAt.comp continuousAt_snd).mul (hc.continuousAt.comp
        ((continuousAt_fst.inv₀ hz'.ne').smul continuousAt_snd))
    · intro t x _ hx
      rw [out x (by simpa using (not_le.mp (mt mem_closedBall.mpr hx)).le),zero_mul]
  simpa only [inv_one,one_smul] using
    (h.continuousAt (Ioi_mem_nhds zero_lt_one)).continuousWithinAt (s := Ioi 1) |>.tendsto

end TF45Base
end
end PartAnchorScale

section PartAnchorShell
open MeasureTheory TfcTf000 Filter Topology Set Metric
noncomputable section
namespace TF45Base
variable {N : ℕ} {α R S : ℝ} {ρ σ : Profile N}

lemma shellUniform (hr : 0 < R) (hc : Continuous ρ) (hd : Continuous σ)
    (out : ∀ x, R ≤ ‖x‖ → ρ x = 0) (eqn : ∀ x, ‖x‖ < R → σ x = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t : ℝ in 𝓝[>] 1, ∀ x : Space N, |ρ (t⁻¹ • x) * σ x| ≤ ε := by
  have hp : ∀ᶠ t : ℝ in 𝓝 1, ∀ x ∈ closedBall (0 : Space N) (2*R),
      |ρ (t⁻¹ • x) * σ x| < ε := by
    apply (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
    intro x _
    have hv : ContinuousAt (fun z : ℝ × Space N => |ρ (z.1⁻¹ • z.2) * σ z.2|) (1,x) :=
      (((hc.continuousAt.comp
        ((continuousAt_fst.inv₀ (by simp)).smul continuousAt_snd)).mul
          (hd.continuousAt.comp continuousAt_snd))).abs
    apply hv.eventually (gt_mem_nhds _)
    simp only [inv_one, one_smul]
    rcases lt_or_ge ‖x‖ R with hx|hx
    · simpa [eqn _ hx] using he
    · simpa [out _ hx] using he
  filter_upwards [hp.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (1:ℝ) < 2 by norm_num))] with t h ht ht'
  intro x
  by_cases hx : x ∈ closedBall (0 : Space N) (2*R)
  · exact (h x hx).le
  have hx' : 2*R ≤ ‖x‖ := by simpa using (not_le.mp (mt mem_closedBall.mpr hx)).le
  have hle := (mul_le_mul_of_nonneg_right (show t < 2 from ht').le hr.le).trans hx'
  rw [dilateOut out (zero_lt_one.trans ht) _ hle,zero_mul,abs_zero]
  exact he.le


lemma shellPay (hr : 0 < R) (out : ∀ x, R ≤ ‖x‖ → ρ x = 0)
    (eqn : ∀ x, ‖x‖ < R → σ x = 0) {t ε : ℝ} (ht : 1 < t)
    (h : ∀ x : Space N, |ρ (t⁻¹ • x) * σ x| ≤ ε) :
    (∫ x, ρ (t⁻¹ • x) * σ x) ≤
      ε * ((t^(N:ℝ) - 1) * volume.real (ball (0 : Space N) R)) := by
  have hp := zero_lt_one.trans ht
  let b : Profile N := (ball (0 : Space N) R).indicator (fun _ => (1:ℝ))
  have ib : Integrable b volume :=
    (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  have ib' : Integrable (fun x => b (t⁻¹ • x)) volume := by
    have eq : (fun x => b (t⁻¹ • x)) =
        (ball (0 : Space N) (t*R)).indicator (fun _ => (1:ℝ)) := by
      ext x
      simp [b,indicator,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,← div_eq_inv_mul,
        div_lt_iff₀ hp,mul_comm]
    rw [eq]
    exact (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_const measure_ball_lt_top.ne)
  have i : Integrable (fun x => ε * (b (t⁻¹ • x) - b x)) volume :=
    (ib'.sub ib).const_mul ε
  have hb : (∫ x, ε * (b (t⁻¹ • x) - b x)) =
      ε * ((t^(N:ℝ) - 1) * volume.real (ball (0 : Space N) R)) := by
    rw [integral_const_mul,integral_sub ib' ib,dilateInt b hp,sub_mul,one_mul]
    simp [b,integral_indicator measurableSet_ball]
  rw [← hb]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (.of_forall fun _ => norm_nonneg _) i ?_)
  · filter_upwards with x
    rw [Real.norm_eq_abs]
    have hxt : ‖t⁻¹ • x‖ < R ↔ ‖x‖ < t*R := by
      rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,← div_eq_inv_mul,
        div_lt_iff₀ hp,mul_comm R]
    by_cases h₁ : ‖x‖ < R
    · have h₂ := hxt.mpr (h₁.trans (lt_mul_of_one_lt_left hr ht))
      simp [b,eqn _ h₁,h₁,h₂]
    by_cases h₂ : ‖t⁻¹ • x‖ < R
    · simpa [b,h₁,h₂] using h x
    · simp [b,h₁,h₂,out _ (not_lt.mp h₂)]


end TF45Base
end
end PartAnchorShell

section PartAnchor
open MeasureTheory TfcTf000 Filter Topology Set Metric
noncomputable section
namespace TF45Base
variable {N : ℕ} {α R S : ℝ} {ρ σ : Profile N}

private lemma rpowSlope (r : ℝ) :
    Tendsto (fun t : ℝ => (t^r - 1)/(t-1)) (𝓝[>] 1) (𝓝 r) := by
  have h := Real.hasDerivAt_rpow_const (x := 1) (p := r) (Or.inl one_ne_zero)
  have u : Tendsto (slope (fun x : ℝ => x ^ r) 1) (𝓝[>] 1) (𝓝 r) := by
    simpa only [Real.one_rpow,mul_one,one_mul] using h.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 1)
  apply u.congr'
  filter_upwards with t
  simp only [slope_def_field,Real.one_rpow]

theorem noDirichlet (hn : 1 ≤ N) (ha : 0 < α) (han : α < N) (hr : 0 < R)
    (hc : Continuous ρ) (out : ∀ x, R ≤ ‖x‖ → ρ x = 0)
    (eqn : ∀ x, ‖x‖ < R → volPot α ρ x = ρ x) : ρ = 0 := by
  let B := volume.real (ball (0 : Space N) R)
  have ub (ε : ℝ) (he : 0 < ε) : α * (∫ x, ρ x * ρ x) ≤ ε * ((N:ℝ) * B) := by
    apply le_of_tendsto_of_tendsto ((rpowSlope α).mul (corrLimit hc out))
      (((rpowSlope (N:ℝ)).mul_const B).const_mul ε)
    have hd := (volCont hn ha han hc (anchorCompact out)).sub hc
    have heq : ∀ x, ‖x‖ < R → (volPot α ρ - ρ) x = 0 := by
      intro x hx
      exact sub_eq_zero.mpr (eqn x hx)
    filter_upwards [shellUniform hr hc hd out heq he, self_mem_nhdsWithin] with t h ht
    have h₁ : 1 < t := ht
    have hh := shellPay hr out heq h₁ h
    simp only [Pi.sub_apply] at hh
    rw [dilateIdentity hn ha han hc out eqn h₁] at hh
    convert div_le_div_of_nonneg_right hh (sub_nonneg.mpr h₁.le) using 1
    · ring
    · unfold B; ring
  have hh : α * (∫ x, ρ x * ρ x) ≤ 0 := by
    have te : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul] using ge_of_tendsto (te.mul_const ((N:ℝ) * B))
      (show ∀ᶠ ε : ℝ in 𝓝[>] 0, α * (∫ x, ρ x * ρ x) ≤ ε * ((N:ℝ)*B)
        from (eventually_mem_nhdsWithin.mono fun _ h => ub _ h))
  have hs := anchorCompact out
  have ii : Integrable (fun x => ρ x * ρ x) volume :=
    (hc.mul hc).integrable_of_hasCompactSupport hs.mul_right
  have nn : ∀ x, 0 ≤ ρ x * ρ x := fun _ => mul_self_nonneg _
  have hz : (∫ x, ρ x * ρ x) = 0 :=
    le_antisymm (le_of_mul_le_mul_left (by simpa using hh : α * (∫ x, ρ x * ρ x) ≤ α*0) ha)
      (integral_nonneg nn)
  have ze := Measure.eq_of_ae_eq ((integral_eq_zero_iff_of_nonneg nn ii).mp hz)
    (hc.mul hc) continuous_const
  funext x
  exact mul_self_eq_zero.mp (congrFun ze x)

theorem anchor (hn : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (h : Plasma α R ρ) (k : Plasma α S σ) : ρ = σ := by
  have ee := anchorRadius hn ha han h k
  subst S
  apply sub_eq_zero.mp
  apply noDirichlet hn ha han h.rp (h.cont.sub k.cont)
  · intro x hx
    simp [h.out _ hx,k.out _ hx]
  · intro x hx
    simp only [volPot,Pi.sub_apply,mul_sub,integral_sub (volInt hn ha han h.cont h.comp x)
      (volInt hn ha han k.cont k.comp x)]
    change volPot α ρ x - volPot α σ x = _
    linarith [h.inside hx,k.inside hx]

end TF45Base
end
end PartAnchor

section PartAnchorTest
open MeasureTheory TfcTf000 Filter Topology Set Metric
noncomputable section
namespace TF45Base
variable {N : ℕ} {α R S : ℝ} {ρ σ : Profile N}

def restrictBall (R : ℝ) (f : Profile N) : Profile N := (ball (0 : Space N) R).indicator f

lemma restrictInt (R : ℝ) (hc : Continuous ρ) (gc : Continuous σ) :
    Integrable (fun x => restrictBall R σ x * ρ x) volume := by
  have h : IntegrableOn (fun x => σ x * ρ x) (closedBall (0 : Space N) R) volume :=
    (gc.mul hc).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  unfold restrictBall
  simp_rw [← indicator_mul_left]
  exact (integrable_indicator_iff measurableSet_ball).mpr (h.mono_set ball_subset_closedBall)

lemma restrictFubini (hn : 1 ≤ N) (ha : 0 < α) (han : α < N) (R : ℝ)
    (hc : Continuous ρ) (hs : HasCompactSupport ρ) (gc : Continuous σ) :
    (∫ x, restrictBall R σ x * volPot α ρ x) = ∫ x, ρ x * volPot α (restrictBall R σ) x := by
  let f := restrictBall R σ
  have hi : Integrable (fun z : Space N × Space N => f z.1 *
      (rieszKernel N α (z.1-z.2)*ρ z.2)) (volume.prod volume) := by
    have hm : Measurable (fun z : Space N × Space N => rieszKernel N α (z.1-z.2)) :=
      (rieszKernel_measurable _ _).comp (measurable_fst.sub measurable_snd)
    have fm : Measurable f := gc.measurable.indicator measurableSet_ball
    rw [integrable_prod_iff]
    case h1f => exact ((fm.comp measurable_fst).mul
      (hm.mul (hc.measurable.comp measurable_snd))).aestronglyMeasurable
    refine ⟨.of_forall fun x => (volInt hn ha han hc hs x).const_mul (f x), ?_⟩
    have ht := volCont hn ha han hc.abs hs.abs
    apply (restrictInt R ht gc.abs).congr
    filter_upwards with x
    simp only [volPot,Real.norm_eq_abs,abs_mul,
      abs_of_nonneg (rieszKernel_nonneg ha han _), integral_const_mul]
    by_cases hx : x ∈ ball (0 : Space N) R <;> simp [f,restrictBall,hx]
  simp only [volPot, ← integral_const_mul]
  rw [integral_integral_swap (f := fun x y => restrictBall R σ x * (rieszKernel N α (x-y)*ρ y)) hi]
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  simp only [rieszKernel_eq_norm_rpow han,norm_sub_rev y x]
  ring

end TF45Base
end
end PartAnchorTest

section PartAnchorBoundary
open MeasureTheory TfcTf000 Filter Topology Set Metric
noncomputable section
namespace TF45Base
variable {N : ℕ} {α R S : ℝ} {ρ σ : Profile N}

private lemma orbit (hn : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (h : Plasma α R ρ) {f : Profile N} (hc : Continuous f)
    (eqn : ∀ x, f x = volPot α (restrictBall R f) x)
    (t : Space N) (c : ℝ) :
    let ψ := anchorDiff ρ t
    let J := fun x => c * (restrictBall R f x * volPot α ψ x - ψ x * f x)
    Integrable J volume ∧ (∫ x, J x) = 0 := by
  intro ψ J
  have u := h.diffCont t
  have v := h.diffComp t
  have i := restrictInt R (volCont hn ha han u v) hc
  have j : Integrable (fun x => ψ x * f x) volume :=
    (u.mul hc).integrable_of_hasCompactSupport v.mul_right
  refine ⟨(i.sub j).const_mul c,?_⟩
  unfold J ψ
  rw [integral_const_mul,integral_sub i j,restrictFubini hn ha han R u v hc]
  have eq : volPot α (restrictBall R f) = f := (funext eqn).symm
  rw [eq,sub_self,mul_zero]

private lemma orbitSign (hn : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (h : Plasma α R ρ) {f : Profile N} (t : Space N) (c δ : ℝ)
    (ht : ‖t‖ < δ) (hb : ∀ x, |‖x‖-R| < δ → 0 < c*f x) (x : Space N) :
    let ψ := anchorDiff ρ t
    let J := c * (restrictBall R f x * volPot α ψ x - ψ x * f x)
    0 ≤ J ∧ (‖x‖ < R → R < ‖x+t‖ → 0 < J) := by
  intro ψ J
  have h₁ := norm_add_le x t
  have h₂ : ‖x‖ ≤ ‖x+t‖+‖t‖ := by simpa using norm_sub_le (x+t) t
  by_cases hx : ‖x‖ < R
  · have eq : J = c*f x * (1 - (volPot α ρ (x+t) - ρ (x+t))) := by
      unfold J ψ restrictBall
      rw [indicator_of_mem (by simpa using hx : x ∈ ball (0 : Space N) R),h.diffPot hn ha han]
      unfold anchorDiff
      rw [show volPot α ρ x = ρ x + 1 by linarith [h.inside hx]]
      ring
    rw [eq]
    constructor
    · by_cases hy : ‖x+t‖ < R
      · rw [h.inside hy, sub_self,mul_zero]
      exact mul_nonneg (hb x (abs_lt.mpr ⟨by linarith,by linarith⟩)).le
        (sub_nonneg.mpr (h.defect _))
    · intro _ hy
      exact mul_pos (hb x (abs_lt.mpr ⟨by linarith,by linarith⟩))
        (sub_pos.mpr (h.outer hn ha han _ hy))
  · refine ⟨?_,fun he => (hx he).elim⟩
    have eq : J = c*f x * ρ (x+t) := by
      unfold J ψ restrictBall anchorDiff
      rw [indicator_of_notMem (by simpa using hx : x ∉ ball (0 : Space N) R),h.out _ (not_lt.mp hx)]
      ring
    rw [eq]
    by_cases hy : ‖x+t‖ < R
    · exact mul_nonneg (hb x (abs_lt.mpr ⟨by linarith,by linarith⟩)).le (h.pos _ hy).le
    rw [h.out _ (not_lt.mp hy),mul_zero]


theorem boundaryZero (hn : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (h : Plasma α R ρ) {f : Profile N} (hc : Continuous f)
    (rad : ∀ x y, ‖x‖ = ‖y‖ → f x = f y)
    (eqn : ∀ x, f x = volPot α (restrictBall R f) x)
    (z : Space N) (hz : ‖z‖ = R) : f z = 0 := by
  by_contra nz
  let : Nonempty (Fin N) := ⟨⟨0,hn⟩⟩
  obtain ⟨e,he⟩ := exists_norm_eq (Space N) zero_le_one
  have hr := h.rp
  have cc : Continuous (fun r : ℝ => f z * f (r • e)) :=
    continuous_const.mul (hc.comp (continuous_id.smul continuous_const))
  have p : 0 < f z * f (R • e) := by
    rw [rad (R • e) z (by simp [norm_smul,he,hz,abs_of_pos hr])]
    exact mul_self_pos.mpr nz
  obtain ⟨δ,hδ,hw⟩ := Metric.mem_nhds_iff.mp (cc.continuousAt.eventually (lt_mem_nhds p))
  have hb (x : Space N) (hx : |‖x‖-R| < δ) : 0 < f z * f x := by
    have hv : 0 < f z * f (‖x‖ • e) := hw (show ‖x‖ ∈ ball R δ by simpa [Real.dist_eq] using hx)
    rwa [rad (‖x‖ • e) x (by simp [norm_smul,he])] at hv
  let d := min R δ / 4
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < R := by unfold d; linarith [min_le_left R δ]
  let t := (2*d) • e
  have ht : ‖t‖ < δ := by
    simp only [t,norm_smul,Real.norm_of_nonneg (show 0 ≤ 2*d by positivity),he,mul_one]
    unfold d
    linarith [min_le_right R δ]
  let A := {x : Space N | ‖x‖ < R ∧ R < ‖x+t‖}
  have ho : IsOpen A := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt continuous_const (continuous_id.add continuous_const).norm)
  have ne : A.Nonempty := by
    refine ⟨(R-d) • e,?_,?_⟩
    · simp only [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hd'.le),he,mul_one]
      linarith
    · simp only [t,← add_smul,norm_smul,Real.norm_of_nonneg
        (show 0 ≤ R-d+2*d by linarith),he,mul_one]
      linarith
  obtain ⟨hi,hz'⟩ := orbit hn ha han h hc eqn t (f z)
  have sg := orbitSign hn ha han h t (f z) δ ht hb
  apply (ne_of_gt _ ) hz'
  apply (integral_pos_iff_support_of_nonneg (fun x => (sg x).1) hi).mpr
  apply (ho.measure_pos volume ne).trans_le
  exact measure_mono fun x hx => ((sg x).2 hx.1 hx.2).ne'

end TF45Base
end
end PartAnchorBoundary

section PartAnchorMode
open MeasureTheory TfcTf000 Filter Topology Set Metric
noncomputable section
namespace TF45Base
variable {N : ℕ} {α R S : ℝ} {ρ σ : Profile N}

theorem anchorMode (hn : 1 ≤ N) (ha : 0 < α) (han : α < N)
    (h : Plasma α R ρ) {f : Profile N} (hc : Continuous f)
    (rad : ∀ x y, ‖x‖ = ‖y‖ → f x = f y)
    (eqn : ∀ x, f x = volPot α ((ball (0 : Space N) R).indicator f) x) : f = 0 := by
  have hb := boundaryZero hn ha han h hc rad eqn
  have cg : Continuous ((ball (0 : Space N) R).indicator f) := by
    apply continuous_indicator _ hc.continuousOn
    intro x hx
    exact hb x (by simpa using (frontier_ball_subset_sphere hx))
  have hg := noDirichlet hn ha han h.rp cg (by
    intro x hx
    exact indicator_of_notMem (by simpa using (not_lt.mpr hx) : x ∉ ball (0 : Space N) R) _)
    (by
      intro x hx
      rw [← eqn x,indicator_of_mem (by simpa using hx : x ∈ ball (0 : Space N) R)])
  funext x
  rw [eqn x,hg]
  simp [volPot]

end TF45Base
end
end PartAnchorMode
end Prior45BasePlasma
