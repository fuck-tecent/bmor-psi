import Conjectures.Tfc.Tf026.N07NewtonKernelIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Module A (Part 1) for TF026: Scalar reaction, radial Riesz integrals, uniform moments

Sections 1 and 2 of the TF026 proof:
- Bracket and polynomial decay weights;
- Scalar reaction `reactF`, inverse `invG`, derivative `reactFDeriv`, and ground-state identification;
- Uniform Riesz kernel constants and exact radial power integrals on balls and exteriors;
- Uniform original energy, moment, and `L^{r_0}` density bounds (`uniform_moments`).
-/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace TF026

open TfcTf000

/-! ### Section 1a: Bracket and decay weights -/

def bracket {N : ℕ} (x : Space N) : ℝ :=
  1 + ‖x‖

def decay {N : ℕ} (s : ℝ) (x : Space N) : ℝ :=
  (1 + ‖x‖) ^ (-s)

lemma bracket_pos {N : ℕ} (x : Space N) : 0 < bracket x := by
  unfold bracket
  positivity

lemma one_le_bracket {N : ℕ} (x : Space N) : 1 ≤ bracket x := by
  unfold bracket
  linarith [norm_nonneg x]

lemma decay_pos {N : ℕ} (s : ℝ) (x : Space N) : 0 < decay s x :=
  Real.rpow_pos_of_pos (bracket_pos x) (-s)

lemma decay_nonneg {N : ℕ} (s : ℝ) (x : Space N) : 0 ≤ decay s x :=
  (decay_pos s x).le

lemma decay_le_one {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (x : Space N) : decay s x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (one_le_bracket x) (neg_nonpos.mpr hs)

lemma decay_antitone_exp {N : ℕ} {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (x : Space N) :
    decay s₂ x ≤ decay s₁ x :=
  Real.rpow_le_rpow_of_exponent_le (one_le_bracket x) (neg_le_neg h)

lemma decay_continuous {N : ℕ} (s : ℝ) : Continuous (decay (N := N) s) :=
  (continuous_const.add continuous_norm).rpow_const fun x =>
    Or.inl (bracket_pos x).ne'

lemma decay_measurable {N : ℕ} (s : ℝ) : Measurable (decay (N := N) s) :=
  (decay_continuous s).measurable

lemma decay_le_sq_bracket {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (x : Space N) :
    decay s x ≤ (1 + ‖x‖ ^ (2 : ℕ)) ^ (-(s / 2)) := by
  have h1 : 0 < 1 + ‖x‖ := bracket_pos x
  have h2 : 0 < 1 + ‖x‖ ^ (2 : ℕ) := by positivity
  have hle : 1 + ‖x‖ ^ (2 : ℕ) ≤ (1 + ‖x‖) ^ (2 : ℕ) := by nlinarith [norm_nonneg x]
  have hpow : ((1 + ‖x‖) ^ (2 : ℕ)) ^ (-(s / 2)) ≤ (1 + ‖x‖ ^ (2 : ℕ)) ^ (-(s / 2)) :=
    Real.rpow_le_rpow_of_nonpos h2 hle (by linarith)
  have hsimp : ((1 + ‖x‖) ^ (2 : ℕ)) ^ (-(s / 2)) = decay s x := by
    unfold decay
    rw [← Real.rpow_natCast (1 + ‖x‖) 2, ← Real.rpow_mul h1.le]
    congr 1
    ring
  rwa [hsimp] at hpow

lemma decay_integrable {N : ℕ} {β : ℝ} (hβ : (N : ℝ) < β) :
    Integrable (decay (N := N) β) (lebesgue N) := by
  have hβ0 : 0 ≤ β := (Nat.cast_nonneg N).trans hβ.le
  have hfin : (Module.finrank ℝ (Space N) : ℝ) < β := by simpa [Space] using hβ
  have hsq : Integrable (fun y : Space N => (1 + ‖y‖ ^ (2 : ℕ)) ^ (-(β / 2))) (lebesgue N) := by
    unfold lebesgue
    simpa [neg_div] using integrable_rpow_neg_one_add_norm_sq (E := Space N) (μ := volume) (r := β) hfin
  refine hsq.mono' (decay_continuous β).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (decay_nonneg β y)]
  exact decay_le_sq_bracket hβ0 y

lemma sq_bracket_le_decay {N : ℕ} {s : ℝ} (hs : 0 ≤ s) (x : Space N) :
    (1 + ‖x‖ ^ (2 : ℕ)) ^ (-(s / 2)) ≤ (2 : ℝ) ^ (s / 2) * decay s x := by
  have h1 : 0 < 1 + ‖x‖ := bracket_pos x
  have h2 : 0 < 1 + ‖x‖ ^ (2 : ℕ) := by positivity
  have hle : (1 + ‖x‖) ^ (2 : ℕ) ≤ 2 * (1 + ‖x‖ ^ (2 : ℕ)) := by
    nlinarith [sq_nonneg (‖x‖ - 1)]
  have hpow : (2 * (1 + ‖x‖ ^ (2 : ℕ))) ^ (-(s / 2)) ≤ ((1 + ‖x‖) ^ (2 : ℕ)) ^ (-(s / 2)) :=
    Real.rpow_le_rpow_of_nonpos (pow_pos h1 2) hle (by linarith)
  have hsimp : ((1 + ‖x‖) ^ (2 : ℕ)) ^ (-(s / 2)) = decay s x := by
    unfold decay
    rw [← Real.rpow_natCast (1 + ‖x‖) 2, ← Real.rpow_mul h1.le]
    congr 1
    ring
  rw [hsimp, Real.mul_rpow (by positivity) h2.le] at hpow
  have h2pos : 0 < (2 : ℝ) ^ (s / 2) := by positivity
  calc
    (1 + ‖x‖ ^ (2 : ℕ)) ^ (-(s / 2))
        = (2 : ℝ) ^ (s / 2) * ((2 : ℝ) ^ (-(s / 2)) * (1 + ‖x‖ ^ (2 : ℕ)) ^ (-(s / 2))) := by
          rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
    _ ≤ (2 : ℝ) ^ (s / 2) * decay s x := mul_le_mul_of_nonneg_left hpow h2pos.le

/-! ### Section 1b: Scalar reaction, inverse, and derivative -/

def fwd (p q s : ℝ) : ℝ :=
  s ^ (2 - p) + s ^ (q - p)

def invG (p q v : ℝ) : ℝ :=
  if v ≤ 0 then 0 else Function.invFunOn (fwd p q) (Set.Ici 0) v

def reactF (p q v : ℝ) : ℝ :=
  (invG p q v) ^ p

def reactFDeriv (p q v : ℝ) : ℝ :=
  if v ≤ 0 then 0
  else p * (invG p q v) ^ (2 * p - 2) / ((2 - p) + (q - p) * (invG p q v) ^ (q - 2))

lemma fwd_eq_boundaryNonlinearity (p q : ℝ) :
    fwd p q = TfcTf000.BoundaryScalar.boundaryNonlinearity p q := rfl

lemma invG_of_nonpos (p q : ℝ) {v : ℝ} (hv : v ≤ 0) : invG p q v = 0 := by
  simp [invG, hv]

lemma invG_zero (p q : ℝ) : invG p q 0 = 0 :=
  invG_of_nonpos p q le_rfl

lemma invG_eq_branchInverse {p q : ℝ} (hp2 : p < 2) (hpq : p < q) {v : ℝ} (hv : 0 ≤ v) :
    invG p q v = TfcTf000.OriginalPositiveInverse.branchInverse p q 0 v := by
  rcases hv.eq_or_lt with rfl | hpos
  · rw [invG_zero]
    have h0 := TfcTf000.OriginalPositiveInverse.boundary_zero_p_lt_two hp2 hpq
    have hm := TfcTf000.OriginalPositiveInverse.boundary_strictMonoOn_le_two hp2.le hpq
    have hl := TfcTf000.OriginalPositiveInverse.branchInverse_left hm (le_refl (0 : ℝ))
    rw [h0] at hl
    exact hl.symm
  · simp [invG, not_le.mpr hpos, TfcTf000.OriginalPositiveInverse.branchInverse,
      fwd_eq_boundaryNonlinearity]

lemma invG_nonneg {p q : ℝ} (hp2 : p < 2) (hpq : p < q) (v : ℝ) :
    0 ≤ invG p q v := by
  by_cases hv : v ≤ 0
  · rw [invG_of_nonpos p q hv]
  · have hpos : 0 < v := lt_of_not_ge hv
    rw [invG_eq_branchInverse hp2 hpq hpos.le]
    have hm := TfcTf000.OriginalPositiveInverse.boundary_strictMonoOn_le_two hp2.le hpq
    have hc : ContinuousOn (TfcTf000.BoundaryScalar.boundaryNonlinearity p q) (Set.Ici 0) := (TfcTf000.OriginalPositiveInverse.boundary_continuous_le_two hp2.le hpq).continuousOn
    have h0 := TfcTf000.OriginalPositiveInverse.boundary_zero_p_lt_two hp2 hpq
    exact (TfcTf000.OriginalPositiveInverse.branchInverse_mem_and_right hm hc hpq
      (by rw [h0]; exact hpos.le)).1

lemma invG_pos {p q : ℝ} (hp2 : p < 2) (hpq : p < q) {v : ℝ} (hv : 0 < v) :
    0 < invG p q v := by
  rw [invG_eq_branchInverse hp2 hpq hv.le]
  have hm := TfcTf000.OriginalPositiveInverse.boundary_strictMonoOn_le_two hp2.le hpq
  have hc : ContinuousOn (TfcTf000.BoundaryScalar.boundaryNonlinearity p q) (Set.Ici 0) := (TfcTf000.OriginalPositiveInverse.boundary_continuous_le_two hp2.le hpq).continuousOn
  have h0 := TfcTf000.OriginalPositiveInverse.boundary_zero_p_lt_two hp2 hpq
  exact TfcTf000.OriginalPositiveInverse.branchInverse_gt hm hc hpq (by rwa [h0])

lemma fwd_invG {p q : ℝ} (hp2 : p < 2) (hpq : p < q) {v : ℝ} (hv : 0 ≤ v) :
    fwd p q (invG p q v) = v := by
  rw [invG_eq_branchInverse hp2 hpq hv, fwd_eq_boundaryNonlinearity]
  have hm := TfcTf000.OriginalPositiveInverse.boundary_strictMonoOn_le_two hp2.le hpq
  have hc : ContinuousOn (TfcTf000.BoundaryScalar.boundaryNonlinearity p q) (Set.Ici 0) := (TfcTf000.OriginalPositiveInverse.boundary_continuous_le_two hp2.le hpq).continuousOn
  have h0 := TfcTf000.OriginalPositiveInverse.boundary_zero_p_lt_two hp2 hpq
  exact (TfcTf000.OriginalPositiveInverse.branchInverse_mem_and_right hm hc hpq
    (by rwa [h0])).2

lemma invG_fwd {p q : ℝ} (hp2 : p < 2) (hpq : p < q) {s : ℝ} (hs : 0 ≤ s) :
    invG p q (fwd p q s) = s := by
  have hnn : 0 ≤ fwd p q s := by
    unfold fwd
    exact add_nonneg (Real.rpow_nonneg hs _) (Real.rpow_nonneg hs _)
  rw [invG_eq_branchInverse hp2 hpq hnn, fwd_eq_boundaryNonlinearity]
  have hm := TfcTf000.OriginalPositiveInverse.boundary_strictMonoOn_le_two hp2.le hpq
  exact TfcTf000.OriginalPositiveInverse.branchInverse_left hm hs

lemma invG_strictMono {p q : ℝ} (hp2 : p < 2) (hpq : p < q) :
    StrictMonoOn (invG p q) (Set.Ici 0) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  have hm := TfcTf000.OriginalPositiveInverse.boundary_strictMonoOn_le_two hp2.le hpq
  have h1 : 0 ≤ invG p q v₁ := invG_nonneg hp2 hpq v₁
  have h2 : 0 ≤ invG p q v₂ := invG_nonneg hp2 hpq v₂
  by_contra hnot
  have hle : invG p q v₂ ≤ invG p q v₁ := le_of_not_gt hnot
  have hf : fwd p q (invG p q v₂) ≤ fwd p q (invG p q v₁) :=
    hm.monotoneOn h2 h1 hle
  rw [fwd_invG hp2 hpq hv₁, fwd_invG hp2 hpq hv₂] at hf
  linarith

lemma invG_monotone {p q : ℝ} (hp2 : p < 2) (hpq : p < q) :
    Monotone (invG p q) := by
  intro v₁ v₂ hle
  by_cases h1 : v₁ ≤ 0
  · rw [invG_of_nonpos p q h1]
    exact invG_nonneg hp2 hpq v₂
  · have hv₁ : 0 ≤ v₁ := (lt_of_not_ge h1).le
    have hv₂ : 0 ≤ v₂ := hv₁.trans hle
    exact (invG_strictMono hp2 hpq).monotoneOn hv₁ hv₂ hle

lemma invG_continuous {p q : ℝ} (hp2 : p < 2) (hpq : p < q) :
    Continuous (invG p q) := by
  have hm := TfcTf000.OriginalPositiveInverse.boundary_strictMonoOn_le_two hp2.le hpq
  have hc : ContinuousOn (TfcTf000.BoundaryScalar.boundaryNonlinearity p q) (Set.Ici 0) := (TfcTf000.OriginalPositiveInverse.boundary_continuous_le_two hp2.le hpq).continuousOn
  have h0 := TfcTf000.OriginalPositiveInverse.boundary_zero_p_lt_two hp2 hpq
  have hbi := TfcTf000.OriginalPositiveInverse.branchInverse_continuousOn hm hc hpq
  rw [h0] at hbi
  have hconIci : ContinuousOn (invG p q) (Set.Ici 0) :=
    hbi.congr fun v hv => invG_eq_branchInverse hp2 hpq hv
  have hconIic : ContinuousOn (invG p q) (Set.Iic 0) :=
    continuousOn_const.congr fun v hv => invG_of_nonpos p q hv
  rw [continuous_iff_continuousAt]
  intro v
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · exact hconIic.continuousAt (Iic_mem_nhds hv)
  · rw [continuousAt_iff_continuous_left'_right']
    exact ⟨(hconIic.continuousWithinAt (Set.mem_Iic.mpr le_rfl)).mono Set.Iio_subset_Iic_self,
      (hconIci.continuousWithinAt (Set.mem_Ici.mpr le_rfl)).mono Set.Ioi_subset_Ici_self⟩
  · exact hconIci.continuousAt (Ici_mem_nhds hv)

lemma reactF_nonneg {p q : ℝ} (hp2 : p < 2) (hpq : p < q) (v : ℝ) :
    0 ≤ reactF p q v :=
  Real.rpow_nonneg (invG_nonneg hp2 hpq v) p

lemma reactF_of_nonpos {p q : ℝ} (hp0 : 0 < p) {v : ℝ} (hv : v ≤ 0) :
    reactF p q v = 0 := by
  simp [reactF, invG_of_nonpos p q hv, Real.zero_rpow hp0.ne']

lemma reactF_zero {p q : ℝ} (hp0 : 0 < p) : reactF p q 0 = 0 :=
  reactF_of_nonpos hp0 le_rfl

lemma reactF_continuous {p q : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (hpq : p < q) :
    Continuous (reactF p q) :=
  (invG_continuous hp2 hpq).rpow_const fun _ => Or.inr hp0.le

lemma reactF_eq_sourceReaction {params : Parameters} (hp : params.IsAdmissible)
    (hp2 : params.p < 2) {v : ℝ} (hv : 0 ≤ v) :
    reactF params.p params.q v = TfcTf000.NewtonReaction.sourceReaction params v := by
  simp only [reactF, TfcTf000.NewtonReaction.sourceReaction, hp2, ↓reduceIte,
    TfcTf000.OriginalPositiveInverse.branchDensity]
  rw [invG_eq_branchInverse hp2 hp.q_gt_p hv]

lemma invG_le_rpow {p q : ℝ} (hp2 : p < 2) (hpq : p < q) {v : ℝ} (hv : 0 ≤ v) :
    invG p q v ≤ v ^ (1 / (2 - p)) := by
  have hs : 0 ≤ invG p q v := invG_nonneg hp2 hpq v
  have ha : 0 < 2 - p := sub_pos.mpr hp2
  have hle : (invG p q v) ^ (2 - p) ≤ v := by
    have heq := fwd_invG hp2 hpq hv
    unfold fwd at heq
    have h2 : 0 ≤ (invG p q v) ^ (q - p) := Real.rpow_nonneg hs _
    linarith
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hs _) hle (one_div_pos.mpr ha).le
  rw [← Real.rpow_mul hs, mul_one_div_cancel ha.ne', Real.rpow_one] at hpow
  exact hpow

lemma reactF_le_rpow {p q : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (hpq : p < q) {v : ℝ} (hv : 0 ≤ v) :
    reactF p q v ≤ v ^ (p / (2 - p)) := by
  have h := Real.rpow_le_rpow (invG_nonneg hp2 hpq v) (invG_le_rpow hp2 hpq hv) hp0.le
  rw [← Real.rpow_mul hv, one_div_mul_eq_div] at h
  exact h

lemma reactF_le_self {p q : ℝ} (hp1 : 1 ≤ p) (hp2 : p < 2) (hq : 2 * p ≤ q)
    {v : ℝ} (hv : 0 ≤ v) :
    reactF p q v ≤ v := by
  have hpq : p < q := by linarith
  set s := invG p q v
  have hs : 0 ≤ s := invG_nonneg hp2 hpq v
  have heq : s ^ (2 - p) + s ^ (q - p) = v := fwd_invG hp2 hpq hv
  unfold reactF
  change s ^ p ≤ v
  by_cases hs1 : s ≤ 1
  · have h1 : s ^ p ≤ s ^ (2 - p) :=
      Real.rpow_le_rpow_of_exponent_ge' hs hs1 (sub_pos.mpr hp2).le (by linarith)
    linarith [Real.rpow_nonneg hs (q - p)]
  · have h1 : s ^ p ≤ s ^ (q - p) :=
      Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hs1) (by linarith)
    linarith [Real.rpow_nonneg hs (2 - p)]

lemma reactFDeriv_nonneg {p q : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (hpq : p < q) (v : ℝ) :
    0 ≤ reactFDeriv p q v := by
  unfold reactFDeriv
  split_ifs with hv
  · exact le_rfl
  · have hs : 0 < invG p q v := invG_pos hp2 hpq (lt_of_not_ge hv)
    have ha : 0 < 2 - p := sub_pos.mpr hp2
    have hqp : 0 < q - p := sub_pos.mpr hpq
    positivity

lemma reactFDeriv_le {p q : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hq : 2 * p ≤ q)
    {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ reactFDeriv p q v ∧
      reactFDeriv p q v ≤ (p / (2 - p)) * v ^ (p / (2 - p) - 1) := by
  have hp0 : 0 < p := by linarith
  have hpq : p < q := by linarith
  have ha : 0 < 2 - p := sub_pos.mpr hp2
  refine ⟨reactFDeriv_nonneg hp0 hp2 hpq v, ?_⟩
  unfold reactFDeriv
  split_ifs with hle
  · positivity
  · have hvpos : 0 < v := lt_of_not_ge hle
    have hs : 0 < invG p q v := invG_pos hp2 hpq hvpos
    have hqp : 0 < q - p := sub_pos.mpr hpq
    have hden : 2 - p ≤ (2 - p) + (q - p) * (invG p q v) ^ (q - 2) := by
      have hterm : 0 ≤ (q - p) * (invG p q v) ^ (q - 2) :=
        mul_nonneg hqp.le (Real.rpow_nonneg hs.le _)
      linarith
    have hstep1 :
        p * (invG p q v) ^ (2 * p - 2) / ((2 - p) + (q - p) * (invG p q v) ^ (q - 2)) ≤
          (p / (2 - p)) * (invG p q v) ^ (2 * p - 2) := by
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (by positivity) ha hden
    have hpow : (invG p q v) ^ (2 * p - 2) ≤ v ^ (p / (2 - p) - 1) := by
      have hle' := Real.rpow_le_rpow hs.le (invG_le_rpow hp2 hpq hvpos.le) (by linarith : 0 ≤ 2 * p - 2)
      rw [← Real.rpow_mul hvpos.le] at hle'
      have hexp : 1 / (2 - p) * (2 * p - 2) = p / (2 - p) - 1 := by
        field_simp [ha.ne']
        ring
      rwa [hexp] at hle'
    exact hstep1.trans (mul_le_mul_of_nonneg_left hpow (div_pos hp0 ha).le)

lemma reactF_hasDerivAt {p q : ℝ} (hp0 : 0 < p) (hp2 : p < 2) (hpq : p < q)
    {v : ℝ} (hv : 0 < v) :
    HasDerivAt (reactF p q) (reactFDeriv p q v) v := by
  have hm := TfcTf000.OriginalPositiveInverse.boundary_strictMonoOn_le_two hp2.le hpq
  have hc : ContinuousOn (TfcTf000.BoundaryScalar.boundaryNonlinearity p q) (Set.Ici 0) := (TfcTf000.OriginalPositiveInverse.boundary_continuous_le_two hp2.le hpq).continuousOn
  have h0 := TfcTf000.OriginalPositiveInverse.boundary_zero_p_lt_two hp2 hpq
  have hd := TfcTf000.OriginalPositiveInverse.branchDensity_hasDerivAt (show (0 : ℝ) ≤ 0 from le_rfl)
    hm hc hpq (fun s hs => TfcTf000.OriginalPositiveInverse.boundary_derivative_pos_le_two hp2.le hpq hs)
    (by rwa [h0])
  have hev : reactF p q =ᶠ[𝓝 v] TfcTf000.OriginalPositiveInverse.branchDensity p q 0 := by
    filter_upwards [Ioi_mem_nhds hv] with y hy
    simp only [reactF, TfcTf000.OriginalPositiveInverse.branchDensity]
    rw [invG_eq_branchInverse hp2 hpq (mem_Ioi.mp hy).le]
  have hd' := hd.congr_of_eventuallyEq hev
  apply hd'.congr_deriv
  set s := invG p q v
  have hs : 0 < s := invG_pos hp2 hpq hv
  have hs_eq : TfcTf000.OriginalPositiveInverse.branchInverse p q 0 v = s :=
    (invG_eq_branchInverse hp2 hpq hv.le).symm
  rw [hs_eq]
  have hderiv : deriv (TfcTf000.BoundaryScalar.boundaryNonlinearity p q) s =
      s ^ (1 - p) * ((2 - p) + (q - p) * s ^ (q - 2)) := by
    rw [(TfcTf000.BoundaryScalar.hasDerivAt_boundaryNonlinearity hs).deriv]
    ring
  rw [hderiv]
  simp only [reactFDeriv, not_le.mpr hv, ↓reduceIte]
  have hsp : s ^ (p - 1) = s ^ (1 - p) * s ^ (2 * p - 2) := by
    rw [← Real.rpow_add hs]
    congr 1
    ring
  have hs1 : s ^ (1 - p) ≠ 0 := (Real.rpow_pos_of_pos hs _).ne'
  have ha : 0 < 2 - p := sub_pos.mpr hp2
  have hqp : 0 < q - p := sub_pos.mpr hpq
  have hden : (2 - p) + (q - p) * s ^ (q - 2) ≠ 0 := by positivity
  change p * s ^ (p - 1) / (s ^ (1 - p) * ((2 - p) + (q - p) * s ^ (q - 2))) =
    p * s ^ (2 * p - 2) / ((2 - p) + (q - p) * s ^ (q - 2))
  rw [hsp]
  field_simp [hs1, hden]

lemma reactF_hasDerivAt_all {p q : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hq : 2 * p ≤ q) (v : ℝ) :
    HasDerivAt (reactF p q) (reactFDeriv p q v) v := by
  have hp0 : 0 < p := by linarith
  have hpq : p < q := by linarith
  have ha : 0 < 2 - p := sub_pos.mpr hp2
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have hev : reactF p q =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hv] with y hy
      exact reactF_of_nonpos hp0 (mem_Iio.mp hy).le
    have h0 : reactFDeriv p q v = 0 := by simp [reactFDeriv, hv.le]
    rw [h0]
    exact (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq hev
  · have h0 : reactFDeriv p q 0 = 0 := by simp [reactFDeriv]
    rw [h0, hasDerivAt_iff_tendsto_slope_zero]
    have hK : 0 < p / (2 - p) - 1 := by
      rw [sub_pos, one_lt_div ha]
      linarith
    refine squeeze_zero_norm' (a := fun y : ℝ => |y| ^ (p / (2 - p) - 1)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      have hy0 : y ≠ 0 := hy
      simp only [zero_add, reactF_zero hp0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul,
        abs_inv]
      by_cases hypos : 0 < y
      · rw [abs_of_pos hypos, abs_of_nonneg (reactF_nonneg hp2 hpq y)]
        calc
          y⁻¹ * reactF p q y ≤ y⁻¹ * y ^ (p / (2 - p)) :=
            mul_le_mul_of_nonneg_left (reactF_le_rpow hp0 hp2 hpq hypos.le) (inv_pos.mpr hypos).le
          _ = y ^ (p / (2 - p) - 1) := by
            rw [Real.rpow_sub hypos, Real.rpow_one]
            ring
      · rw [reactF_of_nonpos hp0 (le_of_not_gt hypos), abs_zero, mul_zero]
        exact Real.rpow_nonneg (abs_nonneg y) _
    · have hc : Continuous (fun y : ℝ => |y| ^ (p / (2 - p) - 1)) :=
        continuous_abs.rpow_const fun _ => Or.inr hK.le
      have ht : Tendsto (fun y : ℝ => |y| ^ (p / (2 - p) - 1)) (𝓝 0) (𝓝 0) := by
        simpa [abs_zero, Real.zero_rpow hK.ne'] using hc.tendsto 0
      exact ht.mono_left nhdsWithin_le_nhds
  · exact reactF_hasDerivAt hp0 hp2 hpq hv

lemma reactFDeriv_continuous {p q : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hq : 2 * p ≤ q) :
    Continuous (reactFDeriv p q) := by
  have hp0 : 0 < p := by linarith
  have hpq : p < q := by linarith
  have ha : 0 < 2 - p := sub_pos.mpr hp2
  have hK : 0 < p / (2 - p) - 1 := by
    rw [sub_pos, one_lt_div ha]
    linarith
  rw [continuous_iff_continuousAt]
  intro v
  rcases lt_trichotomy v 0 with hv | rfl | hv
  · have hev : reactFDeriv p q =ᶠ[𝓝 v] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hv] with y hy
      simp [reactFDeriv, (mem_Iio.mp hy).le]
    exact continuousAt_const.congr hev.symm
  · rw [ContinuousAt, show reactFDeriv p q 0 = 0 by simp [reactFDeriv]]
    refine squeeze_zero_norm'
      (a := fun y : ℝ => (p / (2 - p)) * (max y 0) ^ (p / (2 - p) - 1)) ?_ ?_
    · filter_upwards with y
      rw [Real.norm_eq_abs, abs_of_nonneg (reactFDeriv_nonneg hp0 hp2 hpq y)]
      by_cases hy : 0 ≤ y
      · rw [max_eq_left hy]
        exact (reactFDeriv_le hp1 hp2 hq hy).2
      · have hylt : y ≤ 0 := (lt_of_not_ge hy).le
        rw [max_eq_right hylt]
        simp [reactFDeriv, hylt, Real.zero_rpow hK.ne']
    · have hc : Continuous (fun y : ℝ => (p / (2 - p)) * (max y 0) ^ (p / (2 - p) - 1)) :=
        continuous_const.mul ((continuous_id.max continuous_const).rpow_const fun _ => Or.inr hK.le)
      simpa [Real.zero_rpow hK.ne'] using hc.tendsto 0
  · have hev : reactFDeriv p q =ᶠ[𝓝 v]
        fun y => p * (invG p q y) ^ (2 * p - 2) / ((2 - p) + (q - p) * (invG p q y) ^ (q - 2)) := by
      filter_upwards [Ioi_mem_nhds hv] with y hy
      simp [reactFDeriv, not_le.mpr (mem_Ioi.mp hy)]
    have hs : 0 < invG p q v := invG_pos hp2 hpq hv
    have hcont_g : ContinuousAt (invG p q) v := (invG_continuous hp2 hpq).continuousAt
    have hnum : ContinuousAt (fun y => p * (invG p q y) ^ (2 * p - 2)) v :=
      continuousAt_const.mul (hcont_g.rpow_const (Or.inl hs.ne'))
    have hden : ContinuousAt (fun y => (2 - p) + (q - p) * (invG p q y) ^ (q - 2)) v :=
      continuousAt_const.add (continuousAt_const.mul (hcont_g.rpow_const (Or.inl hs.ne')))
    have hden0 : (2 - p) + (q - p) * (invG p q v) ^ (q - 2) ≠ 0 := by
      have hqp : 0 < q - p := sub_pos.mpr hpq
      positivity
    exact (hnum.div hden hden0).congr hev.symm

lemma reactF_sub_eq_integral {p q : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hq : 2 * p ≤ q)
    (v₁ v₂ : ℝ) :
    reactF p q v₂ - reactF p q v₁ =
      (∫ t in (0 : ℝ)..1, reactFDeriv p q (v₁ + t * (v₂ - v₁))) * (v₂ - v₁) := by
  let g : ℝ → ℝ := fun t => reactF p q (v₁ + t * (v₂ - v₁))
  let g' : ℝ → ℝ := fun t => reactFDeriv p q (v₁ + t * (v₂ - v₁)) * (v₂ - v₁)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t _
    have hlin : HasDerivAt (fun s : ℝ => v₁ + s * (v₂ - v₁)) (v₂ - v₁) t := by
      have h1 := ((hasDerivAt_id t).mul_const (v₂ - v₁)).const_add v₁
      simpa only [id_eq, one_mul] using h1
    exact (reactF_hasDerivAt_all hp1 hp2 hq (v₁ + t * (v₂ - v₁))).comp t hlin
  have hcont : Continuous g' :=
    ((reactFDeriv_continuous hp1 hp2 hq).comp (by fun_prop)).mul continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 1)
  have hg0 : g 0 = reactF p q v₁ := by simp [g]
  have hg1 : g 1 = reactF p q v₂ := by simp [g]
  rw [hg1, hg0] at hftc
  rw [← hftc, intervalIntegral.integral_mul_const]

lemma densityPotential_radial {N : ℕ} {α : ℝ} (f : Space N → ℝ)
    (hf : ∀ x y : Space N, ‖x‖ = ‖y‖ → f x = f y) :
    ∀ x y : Space N, ‖x‖ = ‖y‖ →
      TfcTf000.SmallSetInteraction.densityPotential N α f x =
        TfcTf000.SmallSetInteraction.densityPotential N α f y := by
  intro x y hxy
  let e : Space N ≃ₗᵢ[ℝ] Space N := Submodule.reflection (ℝ ∙ (x - y))ᗮ
  have hex : e x = y := Submodule.reflection_sub hxy
  have he : MeasurePreserving e (lebesgue N) (lebesgue N) := by
    unfold lebesgue
    exact e.measurePreserving
  unfold TfcTf000.SmallSetInteraction.densityPotential
  rw [← hex]
  symm
  rw [← he.integral_comp e.toMeasurableEquiv.measurableEmbedding
    (fun y => rieszKernel N α (e x - y) * f y)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have hnorm : ‖e x - e z‖ = ‖x - z‖ := by rw [← e.map_sub, e.norm_map]
  have hker : rieszKernel N α (e x - e z) = rieszKernel N α (x - z) := by
    unfold rieszKernel rieszKernelWithOrigin
    by_cases h0 : x - z = 0
    · have h0' : e x - e z = 0 := by rw [← e.map_sub, h0, map_zero]
      simp [h0, h0']
    · have h0' : e x - e z ≠ 0 := fun h => h0 (e.injective (by rw [e.map_sub, h, map_zero]))
      simp [h0, h0', hnorm]
  change rieszKernel N α (e x - e z) * f (e z) = rieszKernel N α (x - z) * f z
  rw [hker, hf (e z) z (e.norm_map z)]

theorem ground_potential_eq_reactF {N : ℕ} {α p q : ℝ} {u : Profile N}
    (hu : IsGroundState ⟨N, α, p, q⟩ u) (hp2 : p < 2)
    (w : TfcTf000.RadialBoundary.WeakRadialWitness u) :
    let V := potential ⟨N, α, p, q⟩ u
    Continuous V ∧
    (∀ x y : Space N, ‖x‖ = ‖y‖ → V x = V y) ∧
    (∀ x : Space N, 0 < V x) ∧
    (∃ M : ℝ, ∀ x : Space N, V x ≤ M) ∧
    (u =ᵐ[lebesgue N] fun x => invG p q (V x)) ∧
    (absPow p u =ᵐ[lebesgue N] fun x => reactF p q (V x)) ∧
    (∀ x : Space N, V x = TfcTf000.SmallSetInteraction.densityPotential N α
      (fun y => reactF p q (V y)) x) := by
  let params : Parameters := ⟨N, α, p, q⟩
  let V := potential params u
  have hadm : params.IsAdmissible := hu.isAdmissible
  have hcont : Continuous V := hu.isSolution.potential_continuous hadm
  have hpos : ∀ x : Space N, 0 < V x := hu.isSolution.potential_pos hadm
  have hrad : ∀ x y : Space N, ‖x‖ = ‖y‖ → V x = V y := by
    have hae : absPow p u =ᵐ[lebesgue N] fun z : Space N => |w.radial ‖z‖| ^ p := by
      filter_upwards [w.ae_eq] with z hz
      simp [absPow, hz]
    have hVeq : ∀ x : Space N,
        V x = TfcTf000.SmallSetInteraction.densityPotential N α (fun z => |w.radial ‖z‖| ^ p) x := by
      intro x
      unfold V potential TfcTf000.SmallSetInteraction.densityPotential
      refine integral_congr_ae ?_
      filter_upwards [hae] with y hy
      rw [hy]
    intro x y hxy
    rw [hVeq x, hVeq y]
    exact densityPotential_radial (fun z : Space N => |w.radial ‖z‖| ^ p)
      (fun a b hab => by rw [hab]) x y hxy
  have hbdd : ∃ M : ℝ, ∀ x : Space N, V x ≤ M := by
    have htend : Tendsto V (cocompact (Space N)) (𝓝 0) :=
      hu.isSolution.potential_tendsto_zero_of_weakRadial hadm w
    have hev : {x : Space N | V x < 1} ∈ cocompact (Space N) :=
      htend.eventually (gt_mem_nhds zero_lt_one)
    obtain ⟨R, hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact hev (0 : Space N)
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Space N) R).exists_bound_of_continuousOn
      hcont.continuousOn
    refine ⟨max M₀ 1, fun x => ?_⟩
    by_cases hx : x ∈ Metric.closedBall (0 : Space N) R
    · exact (le_abs_self (V x)).trans ((hM₀ x hx).trans (le_max_left _ _))
    · exact (show V x < 1 from hR hx).le.trans (le_max_right _ _)
  have hcan := TfcTf000.OriginalPositiveInverse.ground_canonical_p_lt_two w hu hp2
  have hu_ae : u =ᵐ[lebesgue N] fun x => invG p q (V x) := by
    filter_upwards [hcan.1] with x hx
    rw [hx]
    change TfcTf000.OriginalPositiveInverse.branchInverse p q 0 (V x) = invG p q (V x)
    exact (invG_eq_branchInverse hp2 hadm.q_gt_p (hpos x).le).symm
  have hrho_ae : absPow p u =ᵐ[lebesgue N] fun x => reactF p q (V x) := by
    filter_upwards [hu_ae] with x hx
    unfold absPow reactF
    rw [hx, abs_of_nonneg (invG_nonneg hp2 hadm.q_gt_p (V x))]
  have hpot : ∀ x : Space N, V x = TfcTf000.SmallSetInteraction.densityPotential N α
      (fun y => reactF p q (V y)) x := by
    intro x
    change (∫ y : Space N, rieszKernel N α (x - y) * absPow p u y ∂lebesgue N) =
      ∫ y : Space N, rieszKernel N α (x - y) * reactF p q (V y) ∂lebesgue N
    refine integral_congr_ae ?_
    filter_upwards [hrho_ae] with y hy
    rw [hy]
  exact ⟨hcont, hrad, hpos, hbdd, hu_ae, hrho_ae, hpot⟩

/-! ### Section 1c: Uniform Riesz constants and exact radial power integrals -/

def sphereArea (N : ℕ) : ℝ :=
  (N : ℝ) * (lebesgue N).real (Metric.ball (0 : Space N) 1)

lemma unitBall_vol_pos (N : ℕ) :
    0 < (lebesgue N).real (Metric.ball (0 : Space N) 1) := by
  unfold lebesgue
  rw [Measure.real_def]
  exact ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Space N) zero_lt_one).ne'
    (measure_ball_lt_top.ne)

lemma sphereArea_pos {N : ℕ} (hN : 1 ≤ N) : 0 < sphereArea N := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  exact mul_pos hNr (unitBall_vol_pos N)

lemma rieszConstant_continuousOn {N : ℕ} (hN : 3 ≤ N) {α₀ : ℝ} (hα₀ : 0 < α₀) :
    ContinuousOn (rieszConstant N) (Set.Icc α₀ 2) := by
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  intro α hα
  have hα_pos : 0 < α := hα₀.trans_le hα.1
  have hα_ltN : α < (N : ℝ) := hα.2.trans_lt hN2
  have hGamma1 : ContinuousAt (fun t : ℝ => Real.Gamma (((N : ℝ) - t) / 2)) α := by
    have hdiff : DifferentiableAt ℝ Real.Gamma (((N : ℝ) - α) / 2) :=
      Real.differentiableAt_Gamma fun m => by
        have hpos : 0 < ((N : ℝ) - α) / 2 := by linarith
        linarith [Nat.cast_nonneg (α := ℝ) m]
    have hf : ContinuousAt (fun t : ℝ => ((N : ℝ) - t) / 2) α :=
      ((continuousAt_const : ContinuousAt (fun _ : ℝ => (N : ℝ)) α).sub continuousAt_id).div_const 2
    exact ContinuousAt.comp (g := Real.Gamma) (f := fun t : ℝ => ((N : ℝ) - t) / 2)
      hdiff.continuousAt hf
  have hGamma2 : ContinuousAt (fun t : ℝ => Real.Gamma (t / 2)) α := by
    have hdiff : DifferentiableAt ℝ Real.Gamma (α / 2) :=
      Real.differentiableAt_Gamma fun m => by
        have hpos : 0 < α / 2 := by linarith
        linarith [Nat.cast_nonneg (α := ℝ) m]
    have hf : ContinuousAt (fun t : ℝ => t / 2) α := continuousAt_id.div_const 2
    exact ContinuousAt.comp (g := Real.Gamma) (f := fun t : ℝ => t / 2)
      hdiff.continuousAt hf
  have hden : ContinuousAt (fun t : ℝ =>
      Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ t * Real.Gamma (t / 2)) α :=
    (continuousAt_const.mul (continuousAt_const.rpow continuousAt_id (Or.inl two_ne_zero))).mul
      hGamma2
  have hden0 : Real.pi ^ ((N : ℝ) / 2) * (2 : ℝ) ^ α * Real.Gamma (α / 2) ≠ 0 := by
    have hg : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (half_pos hα_pos)
    have hpi : 0 < Real.pi ^ ((N : ℝ) / 2) := Real.rpow_pos_of_pos Real.pi_pos _
    have h2 : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos two_pos _
    positivity
  exact (hGamma1.div hden hden0).continuousWithinAt

lemma rieszConstant_uniform_bounds {N : ℕ} (hN : 3 ≤ N) {α₀ : ℝ}
    (hα₀ : 0 < α₀) (hα₀2 : α₀ ≤ 2) :
    ∃ c_min c_max : ℝ, 0 < c_min ∧ 0 < c_max ∧
      ∀ α ∈ Set.Icc α₀ 2, c_min ≤ rieszConstant N α ∧ rieszConstant N α ≤ c_max := by
  have hne : (Set.Icc α₀ 2).Nonempty := ⟨α₀, le_rfl, hα₀2⟩
  have hc := rieszConstant_continuousOn hN hα₀
  obtain ⟨a₁, ha₁, hmin⟩ := isCompact_Icc.exists_isMinOn hne hc
  obtain ⟨a₂, ha₂, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  have hpos1 : 0 < rieszConstant N a₁ :=
    rieszConstant_pos (hα₀.trans_le ha₁.1) (ha₁.2.trans_lt hN2)
  have hpos2 : 0 < rieszConstant N a₂ :=
    rieszConstant_pos (hα₀.trans_le ha₂.1) (ha₂.2.trans_lt hN2)
  exact ⟨rieszConstant N a₁, rieszConstant N a₂, hpos1, hpos2, fun α hα => ⟨hmin hα, hmax hα⟩⟩

lemma integral_ball_rpow_norm {N : ℕ} (hN : 1 ≤ N) {s R : ℝ}
    (hs : s < (N : ℝ)) (hR : 0 < R) :
    IntegrableOn (fun z : Space N => ‖z‖ ^ (-s)) (Metric.ball (0 : Space N) R) volume ∧
    (∫ z in Metric.ball (0 : Space N) R, ‖z‖ ^ (-s)) =
      sphereArea N * R ^ ((N : ℝ) - s) / ((N : ℝ) - s) := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have hdim : 1 ≤ Module.finrank ℝ (Space N) := by simpa [Space] using hN
  have hsdim : s < (Module.finrank ℝ (Space N) : ℝ) := by simpa [Space] using hs
  have hint : IntegrableOn (fun z : Space N => ‖z‖ ^ (-s)) (Metric.ball (0 : Space N) R) volume := by
    apply integrableOn_ball_of_norm_le_rpow hdim hsdim (C := 1)
    · exact Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
    · exact (continuous_norm.measurable.pow_const (-s)).aestronglyMeasurable
  refine ⟨hint, ?_⟩
  let f : ℝ → ℝ := (Set.Iio R).indicator fun r => r ^ (-s)
  have hrepr : (Metric.ball (0 : Space N) R).indicator (fun z : Space N => ‖z‖ ^ (-s)) =
      fun z => f ‖z‖ := by
    funext z
    by_cases hz : z ∈ Metric.ball (0 : Space N) R
    · have hr : ‖z‖ ∈ Set.Iio R := by simpa [Metric.mem_ball, dist_zero_right] using hz
      simp [f, hz, hr]
    · have hr : ‖z‖ ∉ Set.Iio R := by simpa [Metric.mem_ball, dist_zero_right] using hz
      simp [f, hz, hr]
  have h1d : (∫ r in Set.Ioi (0 : ℝ), r ^ (N - 1) * f r) = R ^ ((N : ℝ) - s) / ((N : ℝ) - s) := by
    have hcongr : (∫ r in Set.Ioi (0 : ℝ), r ^ (N - 1) * f r) =
        ∫ r in Set.Ioi (0 : ℝ), (Set.Iio R).indicator (fun r => r ^ ((N : ℝ) - s - 1)) r := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hrpos : 0 < r := hr
      by_cases hrR : r ∈ Set.Iio R
      · simp only [f, indicator_of_mem hrR]
        rw [← Real.rpow_natCast r (N - 1), Nat.cast_sub hN, Nat.cast_one, ← Real.rpow_add hrpos]
        congr 1
        ring
      · simp [f, hrR]
    rw [hcongr, setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio]
    have hpow := integral_rpow (a := (0 : ℝ)) (b := R) (r := (N : ℝ) - s - 1)
      (Or.inl (by linarith : -1 < (N : ℝ) - s - 1))
    rw [intervalIntegral.integral_of_le hR.le, integral_Ioc_eq_integral_Ioo] at hpow
    have hexp : (N : ℝ) - s - 1 + 1 = (N : ℝ) - s := by ring
    rw [hexp, Real.zero_rpow (sub_pos.mpr hs).ne', sub_zero] at hpow
    exact hpow
  rw [← integral_indicator measurableSet_ball, hrepr]
  have hhaar := integral_fun_norm_addHaar (volume : Measure (Space N)) f
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul] at hhaar
  rw [hhaar, h1d]
  unfold sphereArea lebesgue
  ring

lemma integral_ball_rieszKernel {N : ℕ} (hN : 1 ≤ N) {α R : ℝ}
    (hα : 0 < α) (hαN : α < (N : ℝ)) (hR : 0 < R) :
    (∫ z in Metric.ball (0 : Space N) R, rieszKernel N α z) =
      rieszConstant N α * sphereArea N * R ^ α / α := by
  have hball := integral_ball_rpow_norm hN (s := (N : ℝ) - α) (R := R) (by linarith) hR
  have hcongr : (fun z : Space N => rieszKernel N α z) =
      fun z : Space N => rieszConstant N α * ‖z‖ ^ (-((N : ℝ) - α)) := by
    funext z
    rw [congrFun (rieszKernel_eq_norm_rpow hαN) z, neg_sub]
  rw [hcongr, integral_const_mul, hball.2]
  have hexp : (N : ℝ) - ((N : ℝ) - α) = α := by ring
  rw [hexp]
  ring

lemma integral_compl_ball_rpow_norm {N : ℕ} (hN : 1 ≤ N) {s R : ℝ}
    (hs : (N : ℝ) < s) (hR : 0 < R) :
    IntegrableOn (fun z : Space N => ‖z‖ ^ (-s)) (Metric.ball (0 : Space N) R)ᶜ volume ∧
    (∫ z in (Metric.ball (0 : Space N) R)ᶜ, ‖z‖ ^ (-s)) =
      sphereArea N * R ^ ((N : ℝ) - s) / (s - (N : ℝ)) := by
  let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let f : ℝ → ℝ := (Set.Ici R).indicator fun r => r ^ (-s)
  have hexp : (N : ℝ) - 1 - s < -1 := by linarith
  have h1d_int : IntegrableOn (fun r : ℝ => r ^ (N - 1) * f r) (Set.Ioi 0) volume := by
    have htail : IntegrableOn (fun r : ℝ => r ^ ((N : ℝ) - 1 - s)) (Set.Ici R) volume :=
      (integrableOn_Ici_iff_integrableOn_Ioi).2 (integrableOn_Ioi_rpow_of_lt hexp hR)
    have hind : Integrable ((Set.Ici R).indicator fun r : ℝ => r ^ ((N : ℝ) - 1 - s)) volume :=
      htail.integrable_indicator measurableSet_Ici
    refine hind.integrableOn.congr_fun ?_ measurableSet_Ioi
    intro r hr
    have hrpos : 0 < r := hr
    by_cases hrR : r ∈ Set.Ici R
    · simp only [f, indicator_of_mem hrR]
      rw [← Real.rpow_natCast r (N - 1), Nat.cast_sub hN, Nat.cast_one, ← Real.rpow_add hrpos]
      rfl
    · simp [f, hrR]
  have hrepr : (Metric.ball (0 : Space N) R)ᶜ.indicator (fun z : Space N => ‖z‖ ^ (-s)) =
      fun z => f ‖z‖ := by
    funext z
    by_cases hz : z ∈ (Metric.ball (0 : Space N) R)ᶜ
    · have hr : ‖z‖ ∈ Set.Ici R := by
        simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hz
      simp [f, hz, hr]
    · have hr : ‖z‖ ∉ Set.Ici R := by
        simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hz
      simp [f, hz, hr]
  have hint_all : Integrable (fun z : Space N => f ‖z‖) volume :=
    (integrable_fun_norm_addHaar (volume : Measure (Space N))).2
      (by simpa [Space, smul_eq_mul] using h1d_int)
  have hint : IntegrableOn (fun z : Space N => ‖z‖ ^ (-s)) (Metric.ball (0 : Space N) R)ᶜ volume := by
    rw [← integrable_indicator_iff measurableSet_ball.compl, hrepr]
    exact hint_all
  refine ⟨hint, ?_⟩
  have h1d : (∫ r in Set.Ioi (0 : ℝ), r ^ (N - 1) * f r) = R ^ ((N : ℝ) - s) / (s - (N : ℝ)) := by
    have hcongr : (∫ r in Set.Ioi (0 : ℝ), r ^ (N - 1) * f r) =
        ∫ r in Set.Ioi (0 : ℝ), (Set.Ici R).indicator (fun r => r ^ ((N : ℝ) - 1 - s)) r := by
      refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
      have hrpos : 0 < r := hr
      by_cases hrR : r ∈ Set.Ici R
      · simp only [f, indicator_of_mem hrR]
        rw [← Real.rpow_natCast r (N - 1), Nat.cast_sub hN, Nat.cast_one, ← Real.rpow_add hrpos]
        rfl
      · simp [f, hrR]
    rw [hcongr, setIntegral_indicator measurableSet_Ici]
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ici R = Set.Ici R :=
      Set.inter_eq_right.mpr fun r hr => hR.trans_le hr
    rw [hinter, integral_Ici_eq_integral_Ioi, integral_Ioi_rpow_of_lt hexp hR]
    have h1 : (N : ℝ) - 1 - s + 1 = (N : ℝ) - s := by ring
    have h2 : -((N : ℝ) - s) = s - (N : ℝ) := by ring
    rw [h1, ← h2, neg_div, div_neg]
  rw [← integral_indicator measurableSet_ball.compl, hrepr]
  have hhaar := integral_fun_norm_addHaar (volume : Measure (Space N)) f
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul] at hhaar
  rw [hhaar, h1d]
  unfold sphereArea lebesgue
  ring

/-! ### Section 2: Uniform original energy and integral bounds -/

private def massExp (N : ℕ) (α p q : ℝ) : ℝ :=
  (q * ((N : ℝ) + α) - 2 * (N : ℝ) * p) / ((N : ℝ) * (q - 2))

private def localExp (N : ℕ) (α p q : ℝ) : ℝ :=
  2 * ((N : ℝ) * (p - 1) - α) / ((N : ℝ) * (q - 2))

private lemma massExp_pos {N : ℕ} {α p q : ℝ} (h : (Parameters.mk N α p q).IsAdmissible) :
    0 < massExp N α p q := by
  have h1 := (div_lt_iff₀ h.N_add_alpha_pos).mp h.2.2.2.2
  unfold massExp
  exact div_pos (by nlinarith) (mul_pos h.N_pos_real (sub_pos.mpr h.q_gt_two))

private lemma localExp_pos {N : ℕ} {α p q : ℝ} (h : (Parameters.mk N α p q).IsAdmissible) :
    0 < localExp N α p q := by
  have h1 := (div_lt_iff₀ h.N_pos_real).mp h.2.2.2.1
  unfold localExp
  exact div_pos (by nlinarith) (mul_pos h.N_pos_real (sub_pos.mpr h.q_gt_two))

private lemma exp_sum {N : ℕ} {α p q : ℝ} (h : (Parameters.mk N α p q).IsAdmissible) :
    massExp N α p q + localExp N α p q = ((N : ℝ) + α) / (N : ℝ) := by
  unfold massExp localExp
  field_simp [h.N_pos_real.ne', (sub_pos.mpr h.q_gt_two).ne']
  ring

private lemma exp_amp {N : ℕ} {α p q : ℝ} (h : (Parameters.mk N α p q).IsAdmissible) :
    2 * massExp N α p q + q * localExp N α p q = 2 * p := by
  unfold massExp localExp
  field_simp [h.N_pos_real.ne', (sub_pos.mpr h.q_gt_two).ne']
  ring

private lemma massL2_const_mul {N : ℕ} (c : ℝ) (u : Profile N) :
    massL2 (fun x => c * u x) = c ^ (2 : ℕ) * massL2 u := by
  unfold massL2
  have h : (fun x : Space N => |c * u x| ^ (2 : ℕ)) = fun x => c ^ (2 : ℕ) * |u x| ^ (2 : ℕ) := by
    funext x
    rw [abs_mul, mul_pow, sq_abs]
  rw [h, integral_const_mul]

private lemma localLq_const_mul {N : ℕ} {c : ℝ} (hc : 0 ≤ c) (q : ℝ) (u : Profile N) :
    localLq q (fun x => c * u x) = c ^ q * localLq q u := by
  unfold localLq absPow
  have h : (fun x : Space N => |c * u x| ^ q) = fun x => c ^ q * |u x| ^ q := by
    funext x
    rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _)]
  rw [h, integral_const_mul]

private lemma interaction_const_mul {N : ℕ} {α p q : ℝ} (u : Profile N) {c : ℝ} (hc : 0 < c) :
    interaction ⟨N, α, p, q⟩ (fun x => c * u x) = c ^ (2 * p) * interaction ⟨N, α, p, q⟩ u := by
  unfold interaction
  have hpot : ∀ x : Space N,
      potential ⟨N, α, p, q⟩ (fun y => c * u y) x = c ^ p * potential ⟨N, α, p, q⟩ u x := by
    intro x
    unfold potential absPow
    have h1 : (fun y : Space N => rieszKernel N α (x - y) * |c * u y| ^ p) =
        fun y => c ^ p * (rieszKernel N α (x - y) * |u y| ^ p) := by
      funext y
      rw [abs_mul, abs_of_nonneg hc.le, Real.mul_rpow hc.le (abs_nonneg _)]
      ring
    rw [h1, integral_const_mul]
  have h2 : (fun x : Space N =>
      potential ⟨N, α, p, q⟩ (fun y => c * u y) x * absPow p (fun y => c * u y) x) =
      fun x => c ^ (2 * p) * (potential ⟨N, α, p, q⟩ u x * absPow p u x) := by
    funext x
    rw [hpot x]
    unfold absPow
    rw [abs_mul, abs_of_nonneg hc.le, Real.mul_rpow hc.le (abs_nonneg _)]
    have hp2 : c ^ (2 * p) = c ^ p * c ^ p := by
      rw [← Real.rpow_add hc]
      congr 1
      ring
    rw [hp2]
    ring
  rw [h2, integral_const_mul]

private lemma localLq_pos_of_nonzero {N : ℕ} {α p q : ℝ} {u : Profile N}
    (h : (Parameters.mk N α p q).IsAdmissible)
    (hu : AdmissibleFunction ⟨N, α, p, q⟩ u) (hnz : NonzeroAE u) :
    0 < localLq q u := by
  have hint := hu.localLq_integrable h.q_pos
  have hnn : ∀ x : Space N, 0 ≤ absPow q u x := fun x => Real.rpow_nonneg (abs_nonneg _) _
  have hne : localLq q u ≠ 0 := by
    intro hz
    have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hnn) hint).mp hz
    apply hnz
    filter_upwards [hae] with x hx
    change u x = 0
    change |u x| ^ q = 0 at hx
    by_contra hux
    exact (Real.rpow_pos_of_pos (abs_pos.mpr hux) q).ne' hx
  exact lt_of_le_of_ne (integral_nonneg hnn) hne.symm

private lemma quotient_scale_invariance {N : ℕ} {α p q : ℝ}
    (h : (Parameters.mk N α p q).IsAdmissible) (u : Profile N) {c t : ℝ}
    (hc : 0 < c) (ht : 0 < t) :
    let w := fun x => c * dilate t u x
    interaction ⟨N, α, p, q⟩ w /
      (massL2 w ^ massExp N α p q * localLq q w ^ localExp N α p q) =
    interaction ⟨N, α, p, q⟩ u /
      (massL2 u ^ massExp N α p q * localLq q u ^ localExp N α p q) := by
  dsimp only
  rw [interaction_const_mul (dilate t u) hc, interaction_dilate ⟨N, α, p, q⟩ u ht,
    massL2_const_mul c (dilate t u), massL2_dilate u ht,
    localLq_const_mul hc.le q (dilate t u), localLq_dilate q u ht]
  have htp : 0 ≤ t ^ N := (pow_pos ht N).le
  have hA := massL2_nonneg u
  have hB := localLq_nonneg q u
  rw [Real.mul_rpow (sq_nonneg c) (mul_nonneg htp hA), Real.mul_rpow htp hA,
    Real.mul_rpow (Real.rpow_nonneg hc.le q) (mul_nonneg htp hB), Real.mul_rpow htp hB]
  have hcA : (c ^ (2 : ℕ)) ^ massExp N α p q = c ^ (2 * massExp N α p q) := by
    rw [← Real.rpow_natCast c 2, ← Real.rpow_mul hc.le]
    norm_num
  have hcB : (c ^ q) ^ localExp N α p q = c ^ (q * localExp N α p q) :=
    (Real.rpow_mul hc.le q _).symm
  have htA : (t ^ N) ^ massExp N α p q = t ^ ((N : ℝ) * massExp N α p q) := by
    rw [← Real.rpow_natCast t N, ← Real.rpow_mul ht.le]
  have htB : (t ^ N) ^ localExp N α p q = t ^ ((N : ℝ) * localExp N α p q) := by
    rw [← Real.rpow_natCast t N, ← Real.rpow_mul ht.le]
  rw [hcA, hcB, htA, htB]
  have hcfac : c ^ (2 * massExp N α p q) * c ^ (q * localExp N α p q) = c ^ (2 * p) := by
    rw [← Real.rpow_add hc, exp_amp h]
  have htfac : t ^ ((N : ℝ) * massExp N α p q) * t ^ ((N : ℝ) * localExp N α p q) =
      t ^ ((N : ℝ) + α) := by
    rw [← Real.rpow_add ht, ← mul_add, exp_sum h, mul_div_cancel₀ _ h.N_pos_real.ne']
  have hden :
      c ^ (2 * massExp N α p q) * (t ^ ((N : ℝ) * massExp N α p q) * massL2 u ^ massExp N α p q) *
        (c ^ (q * localExp N α p q) *
          (t ^ ((N : ℝ) * localExp N α p q) * localLq q u ^ localExp N α p q)) =
      (c ^ (2 * p) * t ^ ((N : ℝ) + α)) *
        (massL2 u ^ massExp N α p q * localLq q u ^ localExp N α p q) := by
    calc
      _ = (c ^ (2 * massExp N α p q) * c ^ (q * localExp N α p q)) *
            (t ^ ((N : ℝ) * massExp N α p q) * t ^ ((N : ℝ) * localExp N α p q)) *
            (massL2 u ^ massExp N α p q * localLq q u ^ localExp N α p q) := by ring
      _ = _ := by rw [hcfac, htfac]
  rw [hden, ← mul_assoc]
  exact mul_div_mul_left _ _ (mul_pos (Real.rpow_pos_of_pos hc _) (Real.rpow_pos_of_pos ht _)).ne'

private lemma ground_quotient_ge {N : ℕ} {α p q : ℝ} {u v : Profile N}
    (hu : IsGroundState ⟨N, α, p, q⟩ u) (hv : AdmissibleFunction ⟨N, α, p, q⟩ v)
    (hvnz : NonzeroAE v) :
    interaction ⟨N, α, p, q⟩ v /
      (massL2 v ^ massExp N α p q * localLq q v ^ localExp N α p q) ≤
    interaction ⟨N, α, p, q⟩ u /
      (massL2 u ^ massExp N α p q * localLq q u ^ localExp N α p q) := by
  have h := hu.isAdmissible
  have hAu : 0 < massL2 u := hu.isPohozaevCompetitor.1.massL2_pos hu.isPohozaevCompetitor.2.1
  have hBu : 0 < localLq q u := localLq_pos_of_nonzero h hu.isPohozaevCompetitor.1 hu.isPohozaevCompetitor.2.1
  have hAv : 0 < massL2 v := hv.massL2_pos hvnz
  have hBv : 0 < localLq q v := localLq_pos_of_nonzero h hv hvnz
  have hq2 : 0 < q - 2 := sub_pos.mpr h.q_gt_two
  let c : ℝ := (localLq q u * massL2 v / (massL2 u * localLq q v)) ^ (1 / (q - 2))
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  let t : ℝ := (massL2 u / (c ^ (2 : ℕ) * massL2 v)) ^ (1 / (N : ℝ))
  have ht : 0 < t := Real.rpow_pos_of_pos (by positivity) _
  let w : Profile N := fun x => c * dilate t v x
  have hcq2 : c ^ (q - 2) = localLq q u * massL2 v / (massL2 u * localLq q v) := by
    dsimp only [c]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq2.ne', Real.rpow_one]
  have htN : t ^ N = massL2 u / (c ^ (2 : ℕ) * massL2 v) := by
    dsimp only [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel h.N_pos_real.ne', Real.rpow_one]
  have hAw : massL2 w = massL2 u := by
    rw [massL2_const_mul, massL2_dilate v ht, htN]
    field_simp [(pow_pos hc 2).ne', hAv.ne']
  have hBw : localLq q w = localLq q u := by
    rw [localLq_const_mul hc.le, localLq_dilate q v ht, htN]
    have hcq : c ^ q = c ^ (2 : ℕ) * c ^ (q - 2) := by
      rw [← Real.rpow_natCast c 2, ← Real.rpow_add hc]
      congr 1
      ring
    rw [hcq, hcq2]
    field_simp [(pow_pos hc 2).ne', hAu.ne', hAv.ne', hBv.ne']
  have hw_adm : AdmissibleFunction ⟨N, α, p, q⟩ w :=
    ⟨(hv.dilate ht).1.const_mul c, (hv.dilate ht).2.const_mul c⟩
  have hw_nz : NonzeroAE w := by
    intro hz
    apply hvnz.dilate ht
    filter_upwards [hz] with x hx
    change dilate t v x = 0
    exact (mul_eq_zero.mp hx).resolve_left hc.ne'
  have hCw : localEnergy ⟨N, α, p, q⟩ w = localEnergy ⟨N, α, p, q⟩ u := by
    unfold localEnergy
    rw [hAw, hBw]
  have hDw : interaction ⟨N, α, p, q⟩ w ≤ interaction ⟨N, α, p, q⟩ u :=
    hu.interaction_le_of_localEnergy_eq hw_adm hw_nz hCw
  rw [← quotient_scale_invariance h v hc ht]
  change interaction ⟨N, α, p, q⟩ w /
      (massL2 w ^ massExp N α p q * localLq q w ^ localExp N α p q) ≤ _
  rw [hAw, hBw]
  exact div_le_div_of_nonneg_right hDw
    (mul_pos (Real.rpow_pos_of_pos hAu _) (Real.rpow_pos_of_pos hBu _)).le

private lemma normalized_near_bound {N : ℕ} {α₀ α p q c_max : ℝ}
    (hN1 : 1 ≤ N) (hp1 : 1 < p) (hα₀ : 0 < α₀) (hα1 : α₀ ≤ α) (hα_ltN : α < (N : ℝ))
    (hq : 2 * p ≤ q) (hc_le : rieszConstant N α ≤ c_max)
    (hadm : (Parameters.mk N α p q).IsAdmissible)
    {w : Profile N} (hw_adm : AdmissibleFunction ⟨N, α, p, q⟩ w)
    (hAw : massL2 w = 1) (hBw : localLq q w = 1) :
    let ρ : Profile N := absPow p w
    Integrable (fun z : Space N × Space N =>
      ρ z.1 * rieszNearKernel N α (z.1 - z.2) * ρ z.2) (volume.prod volume) ∧
    (∫ z : Space N × Space N, ρ z.1 * rieszNearKernel N α (z.1 - z.2) * ρ z.2
      ∂(volume.prod volume)) ≤ 2 * c_max * sphereArea N / α₀ := by
  dsimp only
  have hα_pos : 0 < α := hα₀.trans_le hα1
  let ρ : Profile N := absPow p w
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun x => Real.rpow_nonneg (abs_nonneg _) p
  have hρ_meas : AEStronglyMeasurable ρ (volume : Measure (Space N)) := by
    change AEStronglyMeasurable (fun x => |w x| ^ p) volume
    simpa only [lebesgue, Real.norm_eq_abs] using
      (Real.continuous_rpow_const (show 0 ≤ p by linarith)).comp_aestronglyMeasurable
        hw_adm.1.aestronglyMeasurable.norm
  have hρ2_int : Integrable (fun x : Space N => ρ x ^ (2 : ℕ)) volume := by
    have h1 := hw_adm.absPow_integrable_between hadm (s := 2 * p) (by linarith) hq
    refine h1.congr (Eventually.of_forall fun x => ?_)
    change |w x| ^ (2 * p) = (|w x| ^ p) ^ (2 : ℕ)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
    rw [mul_comm]
  have hρ2_le : (∫ x : Space N, ρ x ^ (2 : ℕ)) ≤ 2 := by
    have hA_int : Integrable (fun x : Space N => |w x| ^ (2 : ℕ)) volume := hw_adm.massL2_integrable
    have hB_int : Integrable (fun x : Space N => |w x| ^ q) volume :=
      hw_adm.localLq_integrable hadm.q_pos
    have hpt : ∀ x : Space N, ρ x ^ (2 : ℕ) ≤ |w x| ^ (2 : ℕ) + |w x| ^ q := by
      intro x
      change (|w x| ^ p) ^ (2 : ℕ) ≤ |w x| ^ (2 : ℕ) + |w x| ^ q
      rw [← Real.rpow_natCast (|w x| ^ p) 2, ← Real.rpow_mul (abs_nonneg _)]
      by_cases hx1 : |w x| ≤ 1
      · have hle := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (w x)) hx1 (by norm_num : (0 : ℝ) ≤ 2)
          (by linarith : (2 : ℝ) ≤ p * 2)
        rw [Real.rpow_two] at hle
        exact hle.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) q))
      · have hle := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx1) (by linarith : p * 2 ≤ q)
        exact hle.trans (le_add_of_nonneg_left (sq_nonneg _))
    calc
      (∫ x : Space N, ρ x ^ (2 : ℕ))
          ≤ ∫ x : Space N, (|w x| ^ (2 : ℕ) + |w x| ^ q) :=
            integral_mono hρ2_int (hA_int.add hB_int) hpt
      _ = massL2 w + localLq q w := by
            rw [integral_add hA_int hB_int]; rfl
      _ = 2 := by rw [hAw, hBw]; norm_num
  have hKnear_int : Integrable (rieszNearKernel N α) volume :=
    (rieszKernel_integrableOn_ball hN1 hα_pos hα_ltN 1).integrable_indicator measurableSet_ball
  have hKnear_mass : (∫ z : Space N, rieszNearKernel N α z) ≤ c_max * sphereArea N / α₀ := by
    rw [rieszNearKernel, integral_indicator measurableSet_ball,
      integral_ball_rieszKernel hN1 hα_pos hα_ltN zero_lt_one, Real.one_rpow, mul_one]
    have hspos := sphereArea_pos hN1
    have hc_pos := rieszConstant_pos hα_pos hα_ltN
    have hc_max_nn : 0 ≤ c_max := hc_pos.le.trans hc_le
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hc_le hspos.le) hα₀ hα1
  have h1 : Integrable (fun z : Space N × Space N =>
      ρ z.1 ^ (2 : ℕ) * rieszNearKernel N α (z.1 - z.2)) (volume.prod volume) := by
    have hm := (measurePreserving_prod_sub (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hρ2_int.mul_prod hKnear_int.comp_neg)
    simpa only [Function.comp_def, neg_sub] using hm
  have h2 : Integrable (fun z : Space N × Space N =>
      ρ z.2 ^ (2 : ℕ) * rieszNearKernel N α (z.1 - z.2)) (volume.prod volume) := by
    have hm := (measurePreserving_sub_prod (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hKnear_int.mul_prod hρ2_int)
    simpa only [Function.comp_def, mul_comm] using hm
  have hpt_am : ∀ z : Space N × Space N,
      ρ z.1 * rieszNearKernel N α (z.1 - z.2) * ρ z.2 ≤
        (ρ z.1 ^ (2 : ℕ) * rieszNearKernel N α (z.1 - z.2) +
          ρ z.2 ^ (2 : ℕ) * rieszNearKernel N α (z.1 - z.2)) / 2 := by
    intro z
    have hKnn : 0 ≤ rieszNearKernel N α (z.1 - z.2) :=
      indicator_nonneg (fun _ _ => rieszKernel_nonneg hα_pos hα_ltN _) _
    have ham : ρ z.1 * ρ z.2 ≤ (ρ z.1 ^ (2 : ℕ) + ρ z.2 ^ (2 : ℕ)) / 2 := by
      nlinarith [sq_nonneg (ρ z.1 - ρ z.2)]
    have hle := mul_le_mul_of_nonneg_right ham hKnn
    calc
      ρ z.1 * rieszNearKernel N α (z.1 - z.2) * ρ z.2
          = ρ z.1 * ρ z.2 * rieszNearKernel N α (z.1 - z.2) := by ring
      _ ≤ (ρ z.1 ^ (2 : ℕ) + ρ z.2 ^ (2 : ℕ)) / 2 * rieszNearKernel N α (z.1 - z.2) := hle
      _ = (ρ z.1 ^ (2 : ℕ) * rieszNearKernel N α (z.1 - z.2) +
            ρ z.2 ^ (2 : ℕ) * rieszNearKernel N α (z.1 - z.2)) / 2 := by ring
  have hnear_prod_int : Integrable (fun z : Space N × Space N =>
      ρ z.1 * rieszNearKernel N α (z.1 - z.2) * ρ z.2) (volume.prod volume) := by
    have hKm : AEStronglyMeasurable (fun z : Space N × Space N => rieszNearKernel N α (z.1 - z.2))
        (volume.prod volume) :=
      (rieszNearKernel_measurable N α).aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub volume volume)
    refine ((h1.add h2).div_const 2).mono' ((hρ_meas.comp_fst.mul hKm).mul hρ_meas.comp_snd)
      (Eventually.of_forall fun z => ?_)
    have hKnn : 0 ≤ rieszNearKernel N α (z.1 - z.2) :=
      indicator_nonneg (fun _ _ => rieszKernel_nonneg hα_pos hα_ltN _) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hρ_nn _) hKnn) (hρ_nn _))]
    exact hpt_am z
  refine ⟨hnear_prod_int, ?_⟩
  have hint1 : (∫ z : Space N × Space N, ρ z.1 ^ (2 : ℕ) * rieszNearKernel N α (z.1 - z.2)
      ∂(volume.prod volume)) =
      (∫ x : Space N, ρ x ^ (2 : ℕ)) * (∫ z : Space N, rieszNearKernel N α z) := by
    rw [integral_prod _ h1]
    simp_rw [integral_const_mul, integral_sub_left_eq_self (rieszNearKernel N α) _, integral_mul_const]
  have hint2 : (∫ z : Space N × Space N, ρ z.2 ^ (2 : ℕ) * rieszNearKernel N α (z.1 - z.2)
      ∂(volume.prod volume)) =
      (∫ x : Space N, ρ x ^ (2 : ℕ)) * (∫ z : Space N, rieszNearKernel N α z) := by
    rw [integral_prod_symm _ h2]
    simp_rw [integral_const_mul, integral_sub_right_eq_self (rieszNearKernel N α) _, integral_mul_const]
  have hsum_int : Integrable (fun z : Space N × Space N =>
      (ρ z.1 ^ (2 : ℕ) * rieszNearKernel N α (z.1 - z.2) +
        ρ z.2 ^ (2 : ℕ) * rieszNearKernel N α (z.1 - z.2)) / 2) (volume.prod volume) :=
    (h1.add h2).div_const 2
  have hstep := integral_mono hnear_prod_int hsum_int hpt_am
  rw [integral_div, integral_add h1 h2, hint1, hint2] at hstep
  have hKnn_int : 0 ≤ ∫ z : Space N, rieszNearKernel N α z :=
    integral_nonneg fun z => indicator_nonneg (fun _ _ => rieszKernel_nonneg hα_pos hα_ltN _) z
  have hprod : (∫ x : Space N, ρ x ^ (2 : ℕ)) * (∫ z : Space N, rieszNearKernel N α z) ≤
      2 * (c_max * sphereArea N / α₀) :=
    mul_le_mul hρ2_le hKnear_mass hKnn_int (by norm_num)
  have hmul : 2 * (c_max * sphereArea N / α₀) = 2 * c_max * sphereArea N / α₀ := by ring
  linarith

private lemma normalized_far_bound {N : ℕ} {α p q c_max : ℝ}
    (hN1 : 1 ≤ N) (hp_lo : 1 + 2 / (N : ℝ) < p) (hp_hi : p < 2)
    (hα_pos : 0 < α) (hα2 : α ≤ 2) (hα_ltN : α < (N : ℝ))
    (hc_max : 0 < c_max) (hc_le : rieszConstant N α ≤ c_max)
    {w : Profile N} (hw_adm : AdmissibleFunction ⟨N, α, p, q⟩ w) (hAw : massL2 w = 1) :
    let ρ : Profile N := absPow p w
    let t : ℝ := 1 / (2 - p)
    let I_far : ℝ := sphereArea N / (((N : ℝ) - 2) * t - (N : ℝ))
    Integrable (fun z : Space N × Space N =>
      ρ z.1 * rieszFarKernel N α (z.1 - z.2) * ρ z.2) (volume.prod volume) ∧
    (∫ z : Space N × Space N, ρ z.1 * rieszFarKernel N α (z.1 - z.2) * ρ z.2
      ∂(volume.prod volume)) ≤ (1 - 1 / t) + (1 / t) * (c_max ^ t * I_far) := by
  dsimp only
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hp1 : 1 < p := by
    have : 0 < 2 / (N : ℝ) := by positivity
    linarith
  have ha : 0 < 2 - p := sub_pos.mpr hp_hi
  let r : ℝ := 2 / p
  let t : ℝ := 1 / (2 - p)
  have hr1 : 1 < r := (one_lt_div (by linarith)).mpr hp_hi
  have hr2 : r < 2 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
  have ht1 : 1 < t := (one_lt_div ha).mpr (by linarith)
  have ht0 : 0 < t := zero_lt_one.trans ht1
  have hbal : 2 / r + 1 / t = 2 := by
    dsimp only [r, t]
    field_simp [ha.ne', (show (0 : ℝ) < p by linarith).ne']
    ring
  have hfar_exp : (N : ℝ) < ((N : ℝ) - 2) * t := by
    dsimp only [t]
    rw [mul_one_div, lt_div_iff₀ ha]
    have h1 : (N : ℝ) + 2 < (N : ℝ) * p := by
      have := (div_lt_iff₀ hNr).mp (show 2 / (N : ℝ) < p - 1 by linarith)
      linarith
    linarith
  let I_far : ℝ := sphereArea N / (((N : ℝ) - 2) * t - (N : ℝ))
  let ρ : Profile N := absPow p w
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun x => Real.rpow_nonneg (abs_nonneg _) p
  have hKfar_exp : (N : ℝ) < ((N : ℝ) - α) * t :=
    hfar_exp.trans_le (mul_le_mul_of_nonneg_right (by linarith) ht0.le)
  have hKfar_Lp : MemLp (rieszFarKernel N α) (ENNReal.ofReal t) (lebesgue N) :=
    rieszFarKernel_memLp hN1 hα_pos hα_ltN ht0 hKfar_exp
  have hpr : p * r = 2 := by
    dsimp only [r]
    field_simp [(show (0 : ℝ) < p by linarith).ne']
  have hρ_Lp : MemLp ρ (ENNReal.ofReal r) (lebesgue N) := by
    have hint : Integrable (absPow (p * r) w) (lebesgue N) := by
      rw [hpr]
      exact hw_adm.massL2_integrable.congr (Eventually.of_forall fun x => by simp [absPow])
    exact TfcTf000.SolutionRegularity.absPow_memLp hw_adm.1.aestronglyMeasurable
      (zero_lt_one.trans hr1) hint
  have hfar_prod_int : Integrable (fun z : Space N × Space N =>
      ρ z.1 * rieszFarKernel N α (z.1 - z.2) * ρ z.2) (volume.prod volume) :=
    TfcTf000.YoungEnergy.self_energy_integrable hr1 hr2 ht0 hbal hρ_Lp hKfar_Lp
  refine ⟨hfar_prod_int, ?_⟩
  have hKfar_t_int : Integrable (fun z : Space N => |rieszFarKernel N α z| ^ t) volume := by
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal ht0.le, lebesgue] using
      hKfar_Lp.integrable_norm_rpow (ENNReal.ofReal_ne_zero_iff.mpr ht0) ENNReal.ofReal_ne_top
  have hKfar_t_bd : (∫ z : Space N, |rieszFarKernel N α z| ^ t) ≤ c_max ^ t * I_far := by
    have hcompl := integral_compl_ball_rpow_norm hN1 (s := ((N : ℝ) - 2) * t) (R := 1)
      hfar_exp zero_lt_one
    have hdom_int : Integrable
        ((Metric.ball (0 : Space N) 1)ᶜ.indicator fun z : Space N =>
          c_max ^ t * ‖z‖ ^ (-(((N : ℝ) - 2) * t))) volume :=
      IntegrableOn.integrable_indicator (hcompl.1.const_mul (c_max ^ t)) measurableSet_ball.compl
    have hpt : ∀ z : Space N,
        |rieszFarKernel N α z| ^ t ≤
          (Metric.ball (0 : Space N) 1)ᶜ.indicator
            (fun z : Space N => c_max ^ t * ‖z‖ ^ (-(((N : ℝ) - 2) * t))) z := by
      intro z
      by_cases hz : z ∈ (Metric.ball (0 : Space N) 1)ᶜ
      · have hz1 : 1 ≤ ‖z‖ := by
          simpa [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] using hz
        simp only [rieszFarKernel, indicator_of_mem hz]
        rw [abs_of_nonneg (rieszKernel_nonneg hα_pos hα_ltN z),
          congrFun (rieszKernel_eq_norm_rpow hα_ltN) z,
          Real.mul_rpow (rieszConstant_pos hα_pos hα_ltN).le (Real.rpow_nonneg (norm_nonneg z) _),
          ← Real.rpow_mul (norm_nonneg z)]
        refine mul_le_mul
          (Real.rpow_le_rpow (rieszConstant_pos hα_pos hα_ltN).le hc_le ht0.le)
          (Real.rpow_le_rpow_of_exponent_le hz1 (by nlinarith))
          (Real.rpow_nonneg (norm_nonneg z) _) (Real.rpow_nonneg hc_max.le _)
      · simp [rieszFarKernel, hz, Real.zero_rpow ht0.ne']
    calc
      (∫ z : Space N, |rieszFarKernel N α z| ^ t)
          ≤ ∫ z : Space N, (Metric.ball (0 : Space N) 1)ᶜ.indicator
              (fun z : Space N => c_max ^ t * ‖z‖ ^ (-(((N : ℝ) - 2) * t))) z :=
            integral_mono hKfar_t_int hdom_int hpt
      _ = c_max ^ t * (∫ z in (Metric.ball (0 : Space N) 1)ᶜ, ‖z‖ ^ (-(((N : ℝ) - 2) * t))) := by
            rw [integral_indicator measurableSet_ball.compl, integral_const_mul]
      _ = c_max ^ t * I_far := by
            rw [hcompl.2, Real.one_rpow, mul_one]
  have hρr_eq : (fun x : Space N => ρ x ^ r) = fun x => |w x| ^ (2 : ℕ) := by
    funext x
    change (|w x| ^ p) ^ r = |w x| ^ (2 : ℕ)
    rw [← Real.rpow_mul (abs_nonneg _), hpr, Real.rpow_two]
  have hρr_int : Integrable (fun x : Space N => ρ x ^ r) volume := by
    rw [hρr_eq]; exact hw_adm.massL2_integrable
  have hρr_val : (∫ x : Space N, ρ x ^ r) = 1 := by
    rw [hρr_eq]; exact hAw
  let a1 : ℝ := 1 - 1 / t
  let b1 : ℝ := 1 / (2 * t)
  have ha1 : 0 ≤ a1 := by
    dsimp only [a1]
    have : 1 / t ≤ 1 := (div_le_one ht0).mpr ht1.le
    linarith
  have hb1 : 0 ≤ b1 := by dsimp only [b1]; positivity
  have hsum1 : a1 + b1 + b1 = 1 := by
    dsimp only [a1, b1]; field_simp [ht0.ne']; ring
  have hfg : Integrable (fun z : Space N × Space N => ρ z.1 ^ r * ρ z.2 ^ r)
      (volume.prod volume) := hρr_int.mul_prod hρr_int
  have hfK : Integrable (fun z : Space N × Space N =>
      ρ z.1 ^ r * |rieszFarKernel N α (z.1 - z.2)| ^ t) (volume.prod volume) := by
    have hm := (measurePreserving_prod_sub (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hρr_int.mul_prod hKfar_t_int.comp_neg)
    simpa only [Function.comp_def, neg_sub] using hm
  have hgK : Integrable (fun z : Space N × Space N =>
      ρ z.2 ^ r * |rieszFarKernel N α (z.1 - z.2)| ^ t) (volume.prod volume) := by
    have hm := (measurePreserving_sub_prod (volume : Measure (Space N)) volume).integrable_comp_of_integrable
      (hKfar_t_int.mul_prod hρr_int)
    simpa only [Function.comp_def, mul_comm] using hm
  have hpt : ∀ z : Space N × Space N,
      ρ z.1 * rieszFarKernel N α (z.1 - z.2) * ρ z.2 ≤
        a1 * (ρ z.1 ^ r * ρ z.2 ^ r) +
          b1 * (ρ z.1 ^ r * |rieszFarKernel N α (z.1 - z.2)| ^ t) +
          b1 * (ρ z.2 ^ r * |rieszFarKernel N α (z.1 - z.2)| ^ t) := by
    intro z
    have hx := hρ_nn z.1
    have hy := hρ_nn z.2
    have hzK : 0 ≤ rieszFarKernel N α (z.1 - z.2) :=
      indicator_nonneg (fun _ _ => rieszKernel_nonneg hα_pos hα_ltN _) _
    rw [abs_of_nonneg hzK]
    have hgm := Real.geom_mean_le_arith_mean3_weighted ha1 hb1 hb1
      (mul_nonneg (Real.rpow_nonneg hx r) (Real.rpow_nonneg hy r))
      (mul_nonneg (Real.rpow_nonneg hx r) (Real.rpow_nonneg hzK t))
      (mul_nonneg (Real.rpow_nonneg hy r) (Real.rpow_nonneg hzK t)) hsum1
    have hr_exp : r * a1 + r * b1 = 1 := by
      dsimp only [a1, b1, r, t]; field_simp [ha.ne', (show (0 : ℝ) < p by linarith).ne']; ring
    have ht_exp : t * b1 + t * b1 = 1 := by
      dsimp only [b1]; field_simp [ht0.ne']; ring
    have hfac :
        (ρ z.1 ^ r * ρ z.2 ^ r) ^ a1 * (ρ z.1 ^ r * rieszFarKernel N α (z.1 - z.2) ^ t) ^ b1 *
          (ρ z.2 ^ r * rieszFarKernel N α (z.1 - z.2) ^ t) ^ b1 =
        ρ z.1 * rieszFarKernel N α (z.1 - z.2) * ρ z.2 := by
      rw [Real.mul_rpow (Real.rpow_nonneg hx r) (Real.rpow_nonneg hy r),
        Real.mul_rpow (Real.rpow_nonneg hx r) (Real.rpow_nonneg hzK t),
        Real.mul_rpow (Real.rpow_nonneg hy r) (Real.rpow_nonneg hzK t)]
      simp_rw [← Real.rpow_mul hx, ← Real.rpow_mul hy, ← Real.rpow_mul hzK]
      calc
        _ = (ρ z.1 ^ (r * a1) * ρ z.1 ^ (r * b1)) *
              (ρ z.2 ^ (r * a1) * ρ z.2 ^ (r * b1)) *
              (rieszFarKernel N α (z.1 - z.2) ^ (t * b1) *
                rieszFarKernel N α (z.1 - z.2) ^ (t * b1)) := by ring
        _ = ρ z.1 ^ (r * a1 + r * b1) * ρ z.2 ^ (r * a1 + r * b1) *
              rieszFarKernel N α (z.1 - z.2) ^ (t * b1 + t * b1) := by
          rw [← Real.rpow_add_of_nonneg hx (mul_nonneg (zero_lt_one.trans hr1).le ha1)
              (mul_nonneg (zero_lt_one.trans hr1).le hb1),
            ← Real.rpow_add_of_nonneg hy (mul_nonneg (zero_lt_one.trans hr1).le ha1)
              (mul_nonneg (zero_lt_one.trans hr1).le hb1),
            ← Real.rpow_add_of_nonneg hzK (mul_nonneg ht0.le hb1) (mul_nonneg ht0.le hb1)]
        _ = ρ z.1 * rieszFarKernel N α (z.1 - z.2) * ρ z.2 := by
          rw [hr_exp, ht_exp, Real.rpow_one, Real.rpow_one, Real.rpow_one]; ring
    rwa [hfac] at hgm
  have h12 : Integrable (fun z : Space N × Space N =>
      a1 * (ρ z.1 ^ r * ρ z.2 ^ r) +
        b1 * (ρ z.1 ^ r * |rieszFarKernel N α (z.1 - z.2)| ^ t)) (volume.prod volume) :=
    (hfg.const_mul a1).add (hfK.const_mul b1)
  have hsum_int : Integrable (fun z : Space N × Space N =>
      (a1 * (ρ z.1 ^ r * ρ z.2 ^ r) +
        b1 * (ρ z.1 ^ r * |rieszFarKernel N α (z.1 - z.2)| ^ t)) +
        b1 * (ρ z.2 ^ r * |rieszFarKernel N α (z.1 - z.2)| ^ t)) (volume.prod volume) :=
    h12.add (hgK.const_mul b1)
  have hstep := integral_mono hfar_prod_int hsum_int hpt
  rw [integral_add h12 (hgK.const_mul b1),
    integral_add (hfg.const_mul a1) (hfK.const_mul b1),
    integral_const_mul, integral_const_mul, integral_const_mul] at hstep
  have hI1 : (∫ z : Space N × Space N, ρ z.1 ^ r * ρ z.2 ^ r ∂(volume.prod volume)) = 1 := by
    rw [integral_prod _ hfg]
    simp_rw [integral_const_mul, hρr_val, mul_one]
    exact hρr_val
  have hI2 : (∫ z : Space N × Space N, ρ z.1 ^ r * |rieszFarKernel N α (z.1 - z.2)| ^ t
      ∂(volume.prod volume)) = ∫ z : Space N, |rieszFarKernel N α z| ^ t := by
    rw [integral_prod _ hfK]
    simp_rw [integral_const_mul,
      integral_sub_left_eq_self (fun z : Space N => |rieszFarKernel N α z| ^ t) _,
      integral_mul_const]
    rw [hρr_val, one_mul]
  have hI3 : (∫ z : Space N × Space N, ρ z.2 ^ r * |rieszFarKernel N α (z.1 - z.2)| ^ t
      ∂(volume.prod volume)) = ∫ z : Space N, |rieszFarKernel N α z| ^ t := by
    rw [integral_prod_symm _ hgK]
    simp_rw [integral_const_mul,
      integral_sub_right_eq_self (fun z : Space N => |rieszFarKernel N α z| ^ t) _,
      integral_mul_const]
    rw [hρr_val, one_mul]
  rw [hI1, hI2, hI3] at hstep
  have hcoeff : b1 + b1 = 1 / t := by dsimp only [b1]; field_simp [ht0.ne']; ring
  calc
    _ ≤ a1 * 1 + (b1 + b1) * (∫ z : Space N, |rieszFarKernel N α z| ^ t) := by linarith
    _ = (1 - 1 / t) + (1 / t) * (∫ z : Space N, |rieszFarKernel N α z| ^ t) := by
          rw [mul_one, hcoeff]
    _ ≤ (1 - 1 / t) + (1 / t) * (c_max ^ t * I_far) := by gcongr

private lemma quotient_upper_uniform {N : ℕ} {α₀ p : ℝ}
    (hN : 3 ≤ N) (hp_lo : 1 + 2 / (N : ℝ) < p) (hp_hi : p < 2)
    (hα₀ : 0 < α₀) (hα₀2 : α₀ < 2) :
    ∃ C_Q : ℝ, 0 < C_Q ∧
      ∀ α q : ℝ, α₀ ≤ α → α ≤ 2 → 2 * p ≤ q →
        ∀ u : Profile N, IsGroundState ⟨N, α, p, q⟩ u →
          interaction ⟨N, α, p, q⟩ u /
            (massL2 u ^ massExp N α p q * localLq q u ^ localExp N α p q) ≤ C_Q := by
  obtain ⟨_, c_max, _, hc_max, hcb⟩ := rieszConstant_uniform_bounds hN hα₀ hα₀2.le
  have hN1 : 1 ≤ N := by omega
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  have hp1 : 1 < p := by
    have : 0 < 2 / (N : ℝ) := by positivity
    linarith
  have ha : 0 < 2 - p := sub_pos.mpr hp_hi
  let t : ℝ := 1 / (2 - p)
  have ht1 : 1 < t := (one_lt_div ha).mpr (by linarith)
  have hfar_exp : (N : ℝ) < ((N : ℝ) - 2) * t := by
    dsimp only [t]
    rw [mul_one_div, lt_div_iff₀ ha]
    have h1 : (N : ℝ) + 2 < (N : ℝ) * p := by
      have := (div_lt_iff₀ hNr).mp (show 2 / (N : ℝ) < p - 1 by linarith)
      linarith
    linarith
  let I_far : ℝ := sphereArea N / (((N : ℝ) - 2) * t - (N : ℝ))
  have hIfar_pos : 0 < I_far := div_pos (sphereArea_pos hN1) (sub_pos.mpr hfar_exp)
  let C_Q : ℝ :=
    2 * c_max * sphereArea N / α₀ + (1 - 1 / t) + (1 / t) * (c_max ^ t * I_far)
  have hCQ_pos : 0 < C_Q := by
    have h1 : 0 < 2 * c_max * sphereArea N / α₀ := by
      have := sphereArea_pos hN1; positivity
    have h2 : 0 ≤ 1 - 1 / t := by
      have : 1 / t ≤ 1 := (div_le_one (zero_lt_one.trans ht1)).mpr ht1.le; linarith
    have h3 : 0 < (1 / t) * (c_max ^ t * I_far) := by
      have ht0 : 0 < t := zero_lt_one.trans ht1; positivity
    linarith
  refine ⟨C_Q, hCQ_pos, fun α q hα1 hα2 hq u hu => ?_⟩
  have hadm := hu.isAdmissible
  have hAu : 0 < massL2 u := hu.isPohozaevCompetitor.1.massL2_pos hu.isPohozaevCompetitor.2.1
  have hBu : 0 < localLq q u := localLq_pos_of_nonzero hadm hu.isPohozaevCompetitor.1 hu.isPohozaevCompetitor.2.1
  have hq2 : 0 < q - 2 := sub_pos.mpr hadm.q_gt_two
  let c : ℝ := (massL2 u / localLq q u) ^ (1 / (q - 2))
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  let s : ℝ := (1 / (c ^ (2 : ℕ) * massL2 u)) ^ (1 / (N : ℝ))
  have hs : 0 < s := Real.rpow_pos_of_pos (by positivity) _
  let w : Profile N := fun x => c * dilate s u x
  have hcq2 : c ^ (q - 2) = massL2 u / localLq q u := by
    dsimp only [c]
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq2.ne', Real.rpow_one]
  have hsN : s ^ N = 1 / (c ^ (2 : ℕ) * massL2 u) := by
    dsimp only [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hNr.ne', Real.rpow_one]
  have hAw : massL2 w = 1 := by
    rw [massL2_const_mul, massL2_dilate u hs, hsN]
    field_simp [(pow_pos hc 2).ne', hAu.ne']
  have hBw : localLq q w = 1 := by
    rw [localLq_const_mul hc.le, localLq_dilate q u hs, hsN]
    have hcq : c ^ q = c ^ (2 : ℕ) * c ^ (q - 2) := by
      rw [← Real.rpow_natCast c 2, ← Real.rpow_add hc]; congr 1; ring
    rw [hcq, hcq2]
    field_simp [(pow_pos hc 2).ne', hAu.ne', hBu.ne']
  have hw_adm : AdmissibleFunction ⟨N, α, p, q⟩ w :=
    ⟨(hu.isPohozaevCompetitor.1.dilate hs).1.const_mul c,
      (hu.isPohozaevCompetitor.1.dilate hs).2.const_mul c⟩
  rw [← quotient_scale_invariance hadm u hc hs]
  change interaction ⟨N, α, p, q⟩ w /
      (massL2 w ^ massExp N α p q * localLq q w ^ localExp N α p q) ≤ C_Q
  rw [hAw, hBw, Real.one_rpow, Real.one_rpow, mul_one, div_one, hw_adm.interaction_eq_coulomb hadm]
  have hα_pos : 0 < α := hα₀.trans_le hα1
  have hα_ltN : α < (N : ℝ) := hα2.trans_lt hN2
  have hc_le : rieszConstant N α ≤ c_max := (hcb α ⟨hα1, hα2⟩).2
  obtain ⟨hnear_int, hnear_bd⟩ :=
    normalized_near_bound hN1 hp1 hα₀ hα1 hα_ltN hq hc_le hadm hw_adm hAw hBw
  obtain ⟨hfar_int, hfar_bd⟩ :=
    normalized_far_bound hN1 hp_lo hp_hi hα_pos hα2 hα_ltN hc_max hc_le hw_adm hAw
  let ρ : Profile N := absPow p w
  have hsplit : (fun z : Space N × Space N =>
      ρ z.1 * (rieszKernel N α (z.1 - z.2) * ρ z.2)) =
      fun z => ρ z.1 * rieszNearKernel N α (z.1 - z.2) * ρ z.2 +
        ρ z.1 * rieszFarKernel N α (z.1 - z.2) * ρ z.2 := by
    funext z; rw [rieszKernel_eq_near_add_far]; ring
  change (∫ z : Space N × Space N, ρ z.1 * (rieszKernel N α (z.1 - z.2) * ρ z.2)
      ∂(volume.prod volume)) ≤ C_Q
  rw [hsplit, integral_add hnear_int hfar_int]
  dsimp only [C_Q, t, I_far] at hfar_bd ⊢
  linarith

private lemma quotient_lower_uniform {N : ℕ} {α₀ p : ℝ}
    (hN : 3 ≤ N) (hα₀ : 0 < α₀) (hα₀2 : α₀ < 2) :
    ∃ c_Q : ℝ, 0 < c_Q ∧
      ∀ α q : ℝ, α₀ ≤ α → α ≤ 2 → 2 * p ≤ q →
        ∀ u : Profile N, IsGroundState ⟨N, α, p, q⟩ u →
          c_Q ≤ interaction ⟨N, α, p, q⟩ u /
            (massL2 u ^ massExp N α p q * localLq q u ^ localExp N α p q) := by
  obtain ⟨c_min, _, hc_min, _, hcb⟩ := rieszConstant_uniform_bounds hN hα₀ hα₀2.le
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN2 : (2 : ℝ) < (N : ℝ) := by exact_mod_cast (show 2 < N by omega)
  let V₁ : ℝ := (lebesgue N).real (Metric.ball (0 : Space N) 1)
  have hV₁ : 0 < V₁ := unitBall_vol_pos N
  let V_den : ℝ := max (V₁ ^ (((N : ℝ) + α₀) / (N : ℝ))) (V₁ ^ (((N : ℝ) + 2) / (N : ℝ)))
  have hV_den : 0 < V_den := lt_of_lt_of_le (Real.rpow_pos_of_pos hV₁ _) (le_max_left _ _)
  let c_Q : ℝ := c_min * (2 : ℝ) ^ (α₀ - (N : ℝ)) * V₁ ^ (2 : ℕ) / V_den
  have hc_Q : 0 < c_Q := by positivity
  refine ⟨c_Q, hc_Q, fun α q hα1 hα2 _ u hu => ?_⟩
  have hadm := hu.isAdmissible
  let v : Profile N := TfcTf000.ballIndicator N 1
  have hv_adm : AdmissibleFunction ⟨N, α, p, q⟩ v :=
    ⟨TfcTf000.ballIndicator_memLp N 2 1, TfcTf000.ballIndicator_memLp N (ENNReal.ofReal q) 1⟩
  have hv_mass : massL2 v = V₁ := by
    unfold massL2 v TfcTf000.ballIndicator
    have h1 : (fun x : Space N =>
        |(Metric.ball (0 : Space N) 1).indicator (fun _ => (1 : ℝ)) x| ^ (2 : ℕ)) =
        (Metric.ball (0 : Space N) 1).indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases hx : x ∈ Metric.ball (0 : Space N) 1 <;> simp [hx]
    rw [h1, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
  have hv_lq : localLq q v = V₁ := by
    unfold localLq absPow v TfcTf000.ballIndicator
    have h1 : (fun x : Space N =>
        |(Metric.ball (0 : Space N) 1).indicator (fun _ => (1 : ℝ)) x| ^ q) =
        (Metric.ball (0 : Space N) 1).indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases hx : x ∈ Metric.ball (0 : Space N) 1
      · simp [hx]
      · simp [hx, Real.zero_rpow hadm.q_pos.ne']
    rw [h1, integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
  have hv_nz : NonzeroAE v := by
    intro hz
    have h0 : massL2 v = 0 := by
      unfold massL2
      have hzero : (fun x : Space N => |v x| ^ (2 : ℕ)) =ᵐ[lebesgue N] 0 := by
        filter_upwards [hz] with x hx
        simp [hx]
      rw [integral_congr_ae hzero]
      exact integral_zero _ _
    linarith [hv_mass]
  have hq_ge := ground_quotient_ge hu hv_adm hv_nz
  -- Lower bound interaction of ballIndicator N 1
  have hv_int_ge : c_min * (2 : ℝ) ^ (α₀ - (N : ℝ)) * V₁ ^ (2 : ℕ) ≤
      interaction ⟨N, α, p, q⟩ v := by
    rw [hv_adm.interaction_eq_coulomb hadm]
    have hα_pos : 0 < α := hα₀.trans_le hα1
    have hα_ltN : α < (N : ℝ) := hα2.trans_lt hN2
    have hlow_int : Integrable (fun z : Space N × Space N =>
        c_min * (2 : ℝ) ^ (α₀ - (N : ℝ)) * (v z.1 * v z.2))
        ((lebesgue N).prod (lebesgue N)) := by
      have hv1 : Integrable v (lebesgue N) := by
        unfold v TfcTf000.ballIndicator lebesgue
        exact (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator
          measurableSet_ball
      exact (hv1.mul_prod hv1).const_mul _
    have hdiag : ∀ᵐ z : Space N × Space N ∂((lebesgue N).prod (lebesgue N)), z.1 ≠ z.2 := by
      let : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
      unfold lebesgue
      change ∀ᵐ z : Space N × Space N ∂(volume.prod volume), z ∉ Set.diagonal (Space N)
      rw [Measure.ae_prod_iff_ae_ae isClosed_diagonal.measurableSet.compl]
      exact Eventually.of_forall fun x => by
        filter_upwards [(volume : Measure (Space N)).ae_ne x] with y hy
        exact Ne.symm hy
    have hae : ∀ᵐ z : Space N × Space N ∂((lebesgue N).prod (lebesgue N)),
        c_min * (2 : ℝ) ^ (α₀ - (N : ℝ)) * (v z.1 * v z.2) ≤
          absPow p v z.1 * (rieszKernel N α (z.1 - z.2) * absPow p v z.2) := by
      filter_upwards [hdiag] with z hne
      by_cases h1 : z.1 ∈ Metric.ball (0 : Space N) 1
      · by_cases h2 : z.2 ∈ Metric.ball (0 : Space N) 1
        · have hv1 : v z.1 = 1 := by simp [v, TfcTf000.ballIndicator, h1]
          have hv2 : v z.2 = 1 := by simp [v, TfcTf000.ballIndicator, h2]
          have hnorm1 : ‖z.1‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using h1
          have hnorm2 : ‖z.2‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using h2
          have hdiff_le : ‖z.1 - z.2‖ ≤ 2 := by
            have := norm_sub_le z.1 z.2
            linarith
          have hdiff_pos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
          have hker_ge : c_min * (2 : ℝ) ^ (α₀ - (N : ℝ)) ≤ rieszKernel N α (z.1 - z.2) := by
            rw [rieszKernel_eq_of_ne_zero N α (sub_ne_zero.mpr hne)]
            have hpow1 : (2 : ℝ) ^ (α₀ - (N : ℝ)) ≤ (2 : ℝ) ^ (α - (N : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            have hpow2 : (2 : ℝ) ^ (α - (N : ℝ)) ≤ ‖z.1 - z.2‖ ^ (α - (N : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos hdiff_pos hdiff_le (by linarith)
            exact mul_le_mul (hcb α ⟨hα1, hα2⟩).1 (hpow1.trans hpow2) (by positivity)
              (rieszConstant_pos hα_pos hα_ltN).le
          simp only [absPow, hv1, hv2, abs_one, Real.one_rpow, one_mul, mul_one]
          exact hker_ge
        · have hv2 : v z.2 = 0 := by simp [v, TfcTf000.ballIndicator, h2]
          simp [absPow, hv2, Real.zero_rpow hadm.p_pos.ne']
      · have hv1 : v z.1 = 0 := by simp [v, TfcTf000.ballIndicator, h1]
        simp [absPow, hv1, Real.zero_rpow hadm.p_pos.ne']
    have hmono := integral_mono_ae hlow_int (hv_adm.coulomb_integrable hadm) hae
    have hval : (∫ z : Space N × Space N,
        c_min * (2 : ℝ) ^ (α₀ - (N : ℝ)) * (v z.1 * v z.2)
        ∂((lebesgue N).prod (lebesgue N))) =
        c_min * (2 : ℝ) ^ (α₀ - (N : ℝ)) * V₁ ^ (2 : ℕ) := by
      unfold lebesgue
      rw [integral_const_mul, integral_prod_mul]
      have hv_int : (∫ x : Space N, v x) = V₁ := by
        unfold v TfcTf000.ballIndicator V₁ lebesgue
        rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
      rw [hv_int, sq]
    linarith
  have hden_le : massL2 v ^ massExp N α p q * localLq q v ^ localExp N α p q ≤ V_den := by
    rw [hv_mass, hv_lq, ← Real.rpow_add hV₁, exp_sum hadm]
    rcases le_total 1 V₁ with hV1 | hV1
    · exact (Real.rpow_le_rpow_of_exponent_le hV1
        (div_le_div_of_nonneg_right (by linarith) hNr.le)).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hV₁ hV1
        (div_le_div_of_nonneg_right (by linarith) hNr.le)).trans (le_max_left _ _)
  have hden_pos : 0 < massL2 v ^ massExp N α p q * localLq q v ^ localExp N α p q :=
    mul_pos (Real.rpow_pos_of_pos (by rwa [hv_mass]) _)
      (Real.rpow_pos_of_pos (by rwa [hv_lq]) _)
  have hstep : c_Q ≤ interaction ⟨N, α, p, q⟩ v /
      (massL2 v ^ massExp N α p q * localLq q v ^ localExp N α p q) := by
    dsimp only [c_Q]
    have hnum_nn : 0 ≤ interaction ⟨N, α, p, q⟩ v :=
      (by positivity : (0 : ℝ) ≤ c_min * (2 : ℝ) ^ (α₀ - (N : ℝ)) * V₁ ^ (2 : ℕ)).trans hv_int_ge
    exact div_le_div₀ hnum_nn hv_int_ge hden_pos hden_le
  exact hstep.trans hq_ge

private lemma uniform_moment_ratios {N : ℕ} {p α₀ α q : ℝ}
    (hN : 3 ≤ N) (hp_lo : 1 + 2 / (N : ℝ) < p) (hα₀ : 0 < α₀)
    (hα1 : α₀ ≤ α) (hα2 : α ≤ 2) (hq : 2 * p ≤ q)
    {u : Profile N} (hu : IsGroundState ⟨N, α, p, q⟩ u) :
    let r_lo : ℝ := ((N : ℝ) * (p - 1) - 2) / ((N : ℝ) + 2)
    let r_hi : ℝ := (N : ℝ) * (p - 1) / α₀
    let δ_r : ℝ := min (1 / (1 + r_hi)) (r_lo / (1 + r_lo))
    let rA : ℝ := massL2 u / interaction ⟨N, α, p, q⟩ u
    let rB : ℝ := localLq q u / interaction ⟨N, α, p, q⟩ u
    δ_r ≤ rA ∧ rA ≤ 1 ∧ δ_r ≤ rB ∧ rB ≤ 1 := by
  dsimp only
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hH_lo : 0 < (N : ℝ) * (p - 1) - 2 := by
    have := (div_lt_iff₀ hNr).mp (show 2 / (N : ℝ) < p - 1 by linarith)
    linarith
  have hH_hi : 0 < (N : ℝ) * (p - 1) := by linarith
  let r_lo : ℝ := ((N : ℝ) * (p - 1) - 2) / ((N : ℝ) + 2)
  let r_hi : ℝ := (N : ℝ) * (p - 1) / α₀
  have hr_lo : 0 < r_lo := by dsimp only [r_lo]; positivity
  have hr_hi : 0 < r_hi := by dsimp only [r_hi]; positivity
  have hadm := hu.isAdmissible
  have hA_pos : 0 < massL2 u := hu.isPohozaevCompetitor.1.massL2_pos hu.isPohozaevCompetitor.2.1
  have hB_pos : 0 < localLq q u := localLq_pos_of_nonzero hadm hu.isPohozaevCompetitor.1 hu.isPohozaevCompetitor.2.1
  have hD_pos : 0 < interaction ⟨N, α, p, q⟩ u := hu.isPohozaevCompetitor.interaction_pos hadm
  have hneh : interaction ⟨N, α, p, q⟩ u = massL2 u + localLq q u := hu.isSolution.nehari hadm
  have hbal : (q * ((N : ℝ) + α) - 2 * (N : ℝ) * p) * localLq q u =
      q * ((N : ℝ) * (p - 1) - α) * massL2 u := by
    have hP := hu.isPohozaevCompetitor.2.2
    rw [pohozaev, hneh] at hP
    field_simp [hadm.p_pos.ne', hadm.q_pos.ne'] at hP
    nlinarith only [hP]
  have hden_pos : 0 < q * ((N : ℝ) + α) - 2 * (N : ℝ) * p := by
    have h1 := (div_lt_iff₀ hadm.N_add_alpha_pos).mp hadm.2.2.2.2
    nlinarith only [h1]
  have hratio_lo : r_lo ≤ localLq q u / massL2 u := by
    rw [le_div_iff₀ hA_pos]
    dsimp only [r_lo]
    have hnum_ge : q * ((N : ℝ) * (p - 1) - 2) ≤ q * ((N : ℝ) * (p - 1) - α) :=
      mul_le_mul_of_nonneg_left (by linarith) hadm.q_pos.le
    have hden_le : q * ((N : ℝ) + α) - 2 * (N : ℝ) * p ≤ q * ((N : ℝ) + 2) := by
      have hp0 : 0 < p := hadm.p_pos
      have : 0 ≤ 2 * (N : ℝ) * p := by positivity
      nlinarith
    have h1 : ((N : ℝ) * (p - 1) - 2) / ((N : ℝ) + 2) * massL2 u ≤
        q * ((N : ℝ) * (p - 1) - α) / (q * ((N : ℝ) + α) - 2 * (N : ℝ) * p) * massL2 u := by
      refine mul_le_mul_of_nonneg_right ?_ hA_pos.le
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      nlinarith [hadm.q_pos, hH_lo]
    have h2 : q * ((N : ℝ) * (p - 1) - α) / (q * ((N : ℝ) + α) - 2 * (N : ℝ) * p) * massL2 u =
        localLq q u := by
      rw [div_mul_eq_mul_div, ← hbal, mul_div_cancel_left₀ _ hden_pos.ne']
    linarith
  have hratio_hi : localLq q u / massL2 u ≤ r_hi := by
    rw [div_le_iff₀ hA_pos]
    dsimp only [r_hi]
    have hden_ge : q * α₀ ≤ q * ((N : ℝ) + α) - 2 * (N : ℝ) * p := by
      have : 2 * (N : ℝ) * p ≤ q * (N : ℝ) := by nlinarith
      nlinarith
    have hnum_le : q * ((N : ℝ) * (p - 1) - α) ≤ q * ((N : ℝ) * (p - 1)) := by
      have : 0 < α := hα₀.trans_le hα1
      nlinarith [hadm.q_pos]
    have h1 : q * ((N : ℝ) * (p - 1) - α) / (q * ((N : ℝ) + α) - 2 * (N : ℝ) * p) * massL2 u ≤
        (N : ℝ) * (p - 1) / α₀ * massL2 u := by
      refine mul_le_mul_of_nonneg_right ?_ hA_pos.le
      rw [div_le_div_iff₀ hden_pos hα₀]
      nlinarith [hadm.q_pos, hH_hi]
    have h2 : q * ((N : ℝ) * (p - 1) - α) / (q * ((N : ℝ) + α) - 2 * (N : ℝ) * p) * massL2 u =
        localLq q u := by
      rw [div_mul_eq_mul_div, ← hbal, mul_div_cancel_left₀ _ hden_pos.ne']
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : 1 / (1 + r_hi) ≤ massL2 u / interaction ⟨N, α, p, q⟩ u := by
      rw [div_le_div_iff₀ (by positivity) hD_pos, one_mul, hneh]
      have hB_le : localLq q u ≤ r_hi * massL2 u := (div_le_iff₀ hA_pos).mp hratio_hi
      linarith
    exact (min_le_left _ _).trans h1
  · rw [div_le_one hD_pos, hneh]; linarith
  · have h1 : r_lo / (1 + r_lo) ≤ localLq q u / interaction ⟨N, α, p, q⟩ u := by
      rw [div_le_div_iff₀ (by positivity) hD_pos, hneh]
      have hB_ge : r_lo * massL2 u ≤ localLq q u := (le_div_iff₀ hA_pos).mp hratio_lo
      nlinarith
    exact (min_le_right _ _).trans h1
  · rw [div_le_one hD_pos, hneh]; linarith

theorem uniform_moments {N : ℕ} {p α₀ : ℝ}
    (hN : 3 ≤ N) (hp_lo : 1 + 2 / (N : ℝ) < p) (hp_hi : p < 2)
    (hα₀ : 0 < α₀) (hα₀2 : α₀ < 2) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ α q : ℝ, α₀ ≤ α → α ≤ 2 → 2 * p ≤ q →
        ∀ u : Profile N, IsGroundState ⟨N, α, p, q⟩ u →
          c ≤ massL2 u ∧ massL2 u ≤ C ∧
          c ≤ localLq q u ∧ localLq q u ≤ C ∧
          c ≤ interaction ⟨N, α, p, q⟩ u ∧ interaction ⟨N, α, p, q⟩ u ≤ C ∧
          (∫ x : Space N, |u x| ^ (p * (2 * (N : ℝ) / ((N : ℝ) + 2)))) ≤ C := by
  obtain ⟨c_Q, hc_Q, hQ_lo⟩ := quotient_lower_uniform (p := p) hN hα₀ hα₀2
  obtain ⟨C_Q, hC_Q, hQ_hi⟩ := quotient_upper_uniform hN hp_lo hp_hi hα₀ hα₀2
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hH_lo : 0 < (N : ℝ) * (p - 1) - 2 := by
    have := (div_lt_iff₀ hNr).mp (show 2 / (N : ℝ) < p - 1 by linarith)
    linarith
  have hH_hi : 0 < (N : ℝ) * (p - 1) := by linarith
  let r_lo : ℝ := ((N : ℝ) * (p - 1) - 2) / ((N : ℝ) + 2)
  let r_hi : ℝ := (N : ℝ) * (p - 1) / α₀
  have hr_lo : 0 < r_lo := by dsimp only [r_lo]; positivity
  have hr_hi : 0 < r_hi := by dsimp only [r_hi]; positivity
  let δ_r : ℝ := min (1 / (1 + r_hi)) (r_lo / (1 + r_lo))
  have hδ_pos : 0 < δ_r := lt_min (by positivity) (by positivity)
  have hδ_le1 : δ_r ≤ 1 := (min_le_left _ _).trans ((div_le_one (by positivity)).mpr (by linarith))
  let M_lo : ℝ := c_Q * δ_r ^ (((N : ℝ) + 2) / (N : ℝ))
  have hM_lo : 0 < M_lo := mul_pos hc_Q (Real.rpow_pos_of_pos hδ_pos _)
  let a_lo : ℝ := 1 / C_Q
  let b_hi : ℝ := 1 / M_lo
  have ha_lo : 0 < a_lo := one_div_pos.mpr hC_Q
  have hb_hi : 0 < b_hi := one_div_pos.mpr hM_lo
  let c_D : ℝ := (min a_lo 1) ^ ((N : ℝ) / α₀)
  let C_D : ℝ := (max b_hi 1) ^ ((N : ℝ) / α₀)
  have hc_D : 0 < c_D := Real.rpow_pos_of_pos (lt_min ha_lo zero_lt_one) _
  have hC_D : 0 < C_D := Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _
  refine ⟨δ_r * c_D, C_D, mul_pos hδ_pos hc_D, hC_D, fun α q hα1 hα2 hq u hu => ?_⟩
  have hadm := hu.isAdmissible
  have hA_pos : 0 < massL2 u := hu.isPohozaevCompetitor.1.massL2_pos hu.isPohozaevCompetitor.2.1
  have hB_pos : 0 < localLq q u := localLq_pos_of_nonzero hadm hu.isPohozaevCompetitor.1 hu.isPohozaevCompetitor.2.1
  have hD_pos : 0 < interaction ⟨N, α, p, q⟩ u := hu.isPohozaevCompetitor.interaction_pos hadm
  have hneh : interaction ⟨N, α, p, q⟩ u = massL2 u + localLq q u := hu.isSolution.nehari hadm
  let rA : ℝ := massL2 u / interaction ⟨N, α, p, q⟩ u
  let rB : ℝ := localLq q u / interaction ⟨N, α, p, q⟩ u
  obtain ⟨hrA_ge, hrA_le1, hrB_ge, hrB_le1⟩ :=
    uniform_moment_ratios hN hp_lo hα₀ hα1 hα2 hq hu
  let eA := massExp N α p q
  let eB := localExp N α p q
  have heA : 0 < eA := massExp_pos hadm
  have heB : 0 < eB := localExp_pos hadm
  have hesum : eA + eB = ((N : ℝ) + α) / (N : ℝ) := exp_sum hadm
  let Q := interaction ⟨N, α, p, q⟩ u / (massL2 u ^ eA * localLq q u ^ eB)
  have hQ1 : c_Q ≤ Q := hQ_lo α q hα1 hα2 hq u hu
  have hQ2 : Q ≤ C_Q := hQ_hi α q hα1 hα2 hq u hu
  have hQ_pos : 0 < Q := hc_Q.trans_le hQ1
  have hprod_ge : δ_r ^ (((N : ℝ) + 2) / (N : ℝ)) ≤ rA ^ eA * rB ^ eB := by
    have h1 : δ_r ^ eA * δ_r ^ eB ≤ rA ^ eA * rB ^ eB :=
      mul_le_mul (Real.rpow_le_rpow hδ_pos.le hrA_ge heA.le)
        (Real.rpow_le_rpow hδ_pos.le hrB_ge heB.le)
        (Real.rpow_nonneg hδ_pos.le _) (Real.rpow_nonneg (hδ_pos.le.trans hrA_ge) _)
    rw [← Real.rpow_add hδ_pos, hesum] at h1
    have h2 : δ_r ^ (((N : ℝ) + 2) / (N : ℝ)) ≤ δ_r ^ (((N : ℝ) + α) / (N : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le1
        (div_le_div_of_nonneg_right (by linarith) hNr.le)
    exact h2.trans h1
  have hprod_le : rA ^ eA * rB ^ eB ≤ 1 := by
    have h1 : rA ^ eA ≤ 1 := Real.rpow_le_one (hδ_pos.le.trans hrA_ge) hrA_le1 heA.le
    have h2 : rB ^ eB ≤ 1 := Real.rpow_le_one (hδ_pos.le.trans hrB_ge) hrB_le1 heB.le
    calc
      rA ^ eA * rB ^ eB ≤ 1 * 1 := mul_le_mul h1 h2 (Real.rpow_nonneg (hδ_pos.le.trans hrB_ge) eB) zero_le_one
      _ = 1 := one_mul 1
  have hα_pos : 0 < α := hα₀.trans_le hα1
  have hD_eq : interaction ⟨N, α, p, q⟩ u ^ (α / (N : ℝ)) = 1 / (Q * (rA ^ eA * rB ^ eB)) := by
    have hA_eq : massL2 u = rA * interaction ⟨N, α, p, q⟩ u := by
      dsimp only [rA]; rw [div_mul_cancel₀ _ hD_pos.ne']
    have hB_eq : localLq q u = rB * interaction ⟨N, α, p, q⟩ u := by
      dsimp only [rB]; rw [div_mul_cancel₀ _ hD_pos.ne']
    have hQ_eq : Q * (rA ^ eA * rB ^ eB) = interaction ⟨N, α, p, q⟩ u ^ (-(α / (N : ℝ))) := by
      dsimp only [Q]
      rw [hA_eq, hB_eq, Real.mul_rpow (hδ_pos.le.trans hrA_ge) hD_pos.le,
        Real.mul_rpow (hδ_pos.le.trans hrB_ge) hD_pos.le]
      have hD_pow : interaction ⟨N, α, p, q⟩ u ^ eA * interaction ⟨N, α, p, q⟩ u ^ eB =
          interaction ⟨N, α, p, q⟩ u * interaction ⟨N, α, p, q⟩ u ^ (α / (N : ℝ)) := by
        rw [← Real.rpow_add hD_pos, hesum, ← Real.rpow_one_add' hD_pos.le (by positivity)]
        congr 1; field_simp [hNr.ne']
      have hre : rA ^ eA * interaction ⟨N, α, p, q⟩ u ^ eA *
            (rB ^ eB * interaction ⟨N, α, p, q⟩ u ^ eB) =
          (rA ^ eA * rB ^ eB) *
            (interaction ⟨N, α, p, q⟩ u * interaction ⟨N, α, p, q⟩ u ^ (α / (N : ℝ))) := by
        rw [← hD_pow]; ring
      rw [hre]
      have hrAp : 0 < rA ^ eA := Real.rpow_pos_of_pos (hδ_pos.trans_le hrA_ge) _
      have hrBp : 0 < rB ^ eB := Real.rpow_pos_of_pos (hδ_pos.trans_le hrB_ge) _
      have hDp_pos : 0 < interaction ⟨N, α, p, q⟩ u ^ (α / (N : ℝ)) :=
        Real.rpow_pos_of_pos hD_pos _
      rw [Real.rpow_neg hD_pos.le, inv_eq_one_div]
      field_simp [hD_pos.ne', hrAp.ne', hrBp.ne', hDp_pos.ne']
    rw [hQ_eq, Real.rpow_neg hD_pos.le, one_div, inv_inv]
  have hM_ge : M_lo ≤ Q * (rA ^ eA * rB ^ eB) :=
    mul_le_mul hQ1 hprod_ge (Real.rpow_nonneg hδ_pos.le _) hQ_pos.le
  have hM_le : Q * (rA ^ eA * rB ^ eB) ≤ C_Q :=
    ((mul_le_mul_of_nonneg_left hprod_le hQ_pos.le).trans_eq (mul_one Q)).trans hQ2
  have hD_pow_lo : a_lo ≤ interaction ⟨N, α, p, q⟩ u ^ (α / (N : ℝ)) := by
    rw [hD_eq]; exact one_div_le_one_div_of_le (hM_lo.trans_le hM_ge) hM_le
  have hD_pow_hi : interaction ⟨N, α, p, q⟩ u ^ (α / (N : ℝ)) ≤ b_hi := by
    rw [hD_eq]; exact one_div_le_one_div_of_le hM_lo hM_ge
  have hNa_pos : 0 < (N : ℝ) / α := div_pos hNr hα_pos
  have hNa_le : (N : ℝ) / α ≤ (N : ℝ) / α₀ :=
    div_le_div_of_nonneg_left hNr.le hα₀ hα1
  have hD_id : (interaction ⟨N, α, p, q⟩ u ^ (α / (N : ℝ))) ^ ((N : ℝ) / α) =
      interaction ⟨N, α, p, q⟩ u := by
    rw [← Real.rpow_mul hD_pos.le, show α / (N : ℝ) * ((N : ℝ) / α) = 1 by field_simp [hα_pos.ne', hNr.ne'],
      Real.rpow_one]
  have hD_ge : c_D ≤ interaction ⟨N, α, p, q⟩ u := by
    rw [← hD_id]
    have h1 : (min a_lo 1) ^ ((N : ℝ) / α₀) ≤ (min a_lo 1) ^ ((N : ℝ) / α) :=
      Real.rpow_le_rpow_of_exponent_ge (lt_min ha_lo zero_lt_one) (min_le_right _ _) hNa_le
    have h2 : (min a_lo 1) ^ ((N : ℝ) / α) ≤
        (interaction ⟨N, α, p, q⟩ u ^ (α / (N : ℝ))) ^ ((N : ℝ) / α) :=
      Real.rpow_le_rpow (lt_min ha_lo zero_lt_one).le ((min_le_left _ _).trans hD_pow_lo) hNa_pos.le
    exact h1.trans h2
  have hD_le : interaction ⟨N, α, p, q⟩ u ≤ C_D := by
    rw [← hD_id]
    have h1 : (interaction ⟨N, α, p, q⟩ u ^ (α / (N : ℝ))) ^ ((N : ℝ) / α) ≤
        (max b_hi 1) ^ ((N : ℝ) / α) :=
      Real.rpow_le_rpow (Real.rpow_pos_of_pos hD_pos _).le (hD_pow_hi.trans (le_max_left _ _))
        hNa_pos.le
    have h2 : (max b_hi 1) ^ ((N : ℝ) / α) ≤ (max b_hi 1) ^ ((N : ℝ) / α₀) :=
      Real.rpow_le_rpow_of_exponent_le (le_max_right _ _) hNa_le
    exact h1.trans h2
  have hA_ge : δ_r * c_D ≤ massL2 u :=
    (mul_le_mul_of_nonneg_left hD_ge hδ_pos.le).trans ((le_div_iff₀ hD_pos).mp hrA_ge)
  have hA_le : massL2 u ≤ C_D := by linarith
  have hB_ge : δ_r * c_D ≤ localLq q u :=
    (mul_le_mul_of_nonneg_left hD_ge hδ_pos.le).trans ((le_div_iff₀ hD_pos).mp hrB_ge)
  have hB_le : localLq q u ≤ C_D := by linarith
  have hD_ge' : δ_r * c_D ≤ interaction ⟨N, α, p, q⟩ u :=
    (mul_le_of_le_one_left hc_D.le hδ_le1).trans hD_ge
  let r₀ : ℝ := 2 * (N : ℝ) / ((N : ℝ) + 2)
  have hpr₀_ge2 : 2 ≤ p * r₀ := by
    dsimp only [r₀]
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have h1 : (N : ℝ) + 2 < (N : ℝ) * p := by
      have := (div_lt_iff₀ hNr).mp (show 2 / (N : ℝ) < p - 1 by linarith)
      linarith
    linarith
  have hpr₀_leq : p * r₀ ≤ q := by
    have hr₀_lt2 : r₀ < 2 := by
      dsimp only [r₀]; rw [div_lt_iff₀ (by positivity)]; linarith
    nlinarith [hadm.p_pos]
  have hint_pr₀ : Integrable (fun x : Space N => |u x| ^ (p * r₀)) volume :=
    hu.isSolution.1.absPow_integrable_between hadm hpr₀_ge2 hpr₀_leq
  have hA_int : Integrable (fun x : Space N => |u x| ^ (2 : ℕ)) volume :=
    hu.isSolution.1.massL2_integrable
  have hB_int : Integrable (fun x : Space N => |u x| ^ q) volume :=
    hu.isSolution.1.localLq_integrable hadm.q_pos
  have hpr₀_bd : (∫ x : Space N, |u x| ^ (p * r₀)) ≤ C_D := by
    have hpt : ∀ x : Space N, |u x| ^ (p * r₀) ≤ |u x| ^ (2 : ℕ) + |u x| ^ q := by
      intro x
      by_cases hx1 : |u x| ≤ 1
      · have hle := Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg (u x)) hx1
          (by norm_num : (0 : ℝ) ≤ 2) hpr₀_ge2
        rw [Real.rpow_two] at hle
        exact hle.trans (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) q))
      · have hle := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx1) hpr₀_leq
        exact hle.trans (le_add_of_nonneg_left (sq_nonneg _))
    calc
      (∫ x : Space N, |u x| ^ (p * r₀))
          ≤ ∫ x : Space N, (|u x| ^ (2 : ℕ) + |u x| ^ q) :=
            integral_mono hint_pr₀ (hA_int.add hB_int) hpt
      _ = massL2 u + localLq q u := by rw [integral_add hA_int hB_int]; rfl
      _ = interaction ⟨N, α, p, q⟩ u := hneh.symm
      _ ≤ C_D := hD_le
  exact ⟨hA_ge, hA_le, hB_ge, hB_le, hD_ge', hD_le, hpr₀_bd⟩

end TF026
