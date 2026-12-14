import Conjectures.Legendre.RichertWeightFloor.ProfileCenterNumber
import Conjectures.Legendre.RichertWeightFloor.ProfileSigned
import Conjectures.Legendre.RichertWeightFloor.SieveEndpoint

section ProfileLiftPart

open Set MeasureTheory
namespace LegendreFloor.Sieve
noncomputable section

variable {ι : Type} [Fintype ι] {P : ι → ℝ} {σ D a z B : ℝ} {g : ℝ → ℝ}

/-- Separate the continuous sieve recurrence from the extra costs on child
branches. All signs use the same additive convention for the extra cost. -/
theorem bound_signed_shift (hs : σ = 1 ∨ σ = -1)
    (ha : 0 < a) (haz : a ≤ z) (hz' : z < 1) (hD : 2*z ≤ D)
    (hb : Bound P a σ (signedMain σ D a + B))
    (ht : ∀ x ∈ Icc a z,
      Bound (addPrime P x) x (-σ) (signedMain (-σ) (D-x) x + g x))
    (hi : IntervalIntegrable (fun x => g x / x) volume a z) :
    Bound P z σ (signedMain σ D z + (B + ∫ x in a..z, g x / x)) := by
  have hd : z < D := by linarith
  have hm := (signedMain_integrand_continuousOn (σ := -σ) ha hd).intervalIntegrable_of_Icc
    haz (μ := volume)
  have hsum : IntervalIntegrable (fun x => (signedMain (-σ) (D-x) x + g x) / x)
      volume a z := by
    simp only [add_div]
    exact hm.add hi
  have h := bound_shift hs ha haz hz' hb ht hsum
  apply h.mono
  simp only [add_div, intervalIntegral.integral_add hm hi]
  rw [signedMain_buchstab hs ha haz hD]
  exact le_of_eq (by ring)

variable [DecidableEq ι]

theorem bound_signed_leaf {A : ℝ} (hs : σ = 1 ∨ σ = -1)
    (hP : ∀ i, 0 < P i) (hc : OpenCover P A) (ha : 0 < a) (hA : 2*a ≤ A) :
    Bound P a σ (signedMain σ A a) := by
  obtain ⟨τ, ρ, hτ, hτ', hρ, hcov⟩ := hc.cover (by linarith)
  have hs₂ : 2 ≤ A/a := (le_div_iff₀ ha).mpr hA
  rcases hs with rfl | rfl
  · rw [signedMain_upper]
    exact bound_upper_leaf hτ hτ' hρ hcov hP ha (by linarith)
  · rw [signedMain_lower]
    exact bound_lower_leaf hτ hτ' hρ hcov hP ha hs₂

/-- A positive open level suffices to start the sieve at an arbitrarily
small cutoff. Its discrepancy is bounded uniformly by a linear function. -/
theorem bound_signed_start (hs : σ = 1 ∨ σ = -1) (hD : 0 < D)
    (hP : ∀ i, 0 < P i) (hc : ∃ R : ℝ, 0 < R ∧ OpenCover P R) :
    ∃ A : ℝ, 0 < A ∧ ∀ a : ℝ, 0 < a → 3*a ≤ A →
      Bound P a σ (signedMain σ D a + 2*a/A^2) := by
  obtain ⟨R, hR, hcov⟩ := hc
  let A := min D R
  have hA : 0 < A := lt_min hD hR
  have hAD : A ≤ D := min_le_left _ _
  have hAR : A ≤ R := min_le_right _ _
  have hcA : OpenCover P A := fun t ht htA => hcov t ht (htA.trans hAR)
  refine ⟨A, hA, fun a ha haA => ?_⟩
  exact (bound_signed_leaf hs hP hcA ha (by linarith)).mono
    (signedMain_small_cutoff ha haA hAD)

theorem bound_signed_zero (hs : σ = 1 ∨ σ = -1)
    (hz : 0 < z) (hz' : z < 1) (hD : 2*z ≤ D)
    (hP : ∀ i, 0 < P i) (hc : ∃ R : ℝ, 0 < R ∧ OpenCover P R)
    (ht : ∀ x ∈ Ioc 0 z,
      Bound (addPrime P x) x (-σ) (signedMain (-σ) (D-x) x + g x))
    (hi : IntervalIntegrable (fun x => g x / x) volume 0 z) :
    Bound P z σ (signedMain σ D z + ∫ x in (0:ℝ)..z, g x / x) := by
  obtain ⟨A,hA,hstart⟩ := bound_signed_start hs (by linarith : 0 < D) hP hc
  apply Bound.of_relax
  intro ε hε
  have hcont := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le hz.le] at hcont
  obtain ⟨d,hd,hnear⟩ := Metric.continuousWithinAt_iff.mp
    (hcont 0 ⟨le_rfl, hz.le⟩) (ε/2) (half_pos hε)
  let a := min (min z (A/3)) (min (ε*A^2/4) (d/2))
  have ha : 0 < a := by dsimp [a]; positivity
  have haz : a ≤ z := (min_le_left _ _).trans (min_le_left _ _)
  have haA : a ≤ A/3 := (min_le_left _ _).trans (min_le_right _ _)
  have haε : a ≤ ε*A^2/4 := (min_le_right _ _).trans (min_le_left _ _)
  have had : a ≤ d/2 := (min_le_right _ _).trans (min_le_right _ _)
  have hsmall : 2*a/A^2 ≤ ε/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [haε]
  have hclose := hnear (show a ∈ Icc (0:ℝ) z from ⟨ha.le, haz⟩)
    (by rw [Real.dist_eq, sub_zero, abs_of_pos ha]; linarith)
  rw [Real.dist_eq, intervalIntegral.integral_same, sub_zero, abs_lt] at hclose
  have hi₁ : IntervalIntegrable (fun x => g x / x) volume 0 a :=
    hi.mono_set (by rw [uIcc_of_le ha.le, uIcc_of_le hz.le]; exact Icc_subset_Icc le_rfl haz)
  have hi₂ : IntervalIntegrable (fun x => g x / x) volume a z :=
    hi.mono_set (by rw [uIcc_of_le haz, uIcc_of_le hz.le]; exact Icc_subset_Icc ha.le le_rfl)
  have hb := bound_signed_shift hs ha haz hz' hD (hstart a ha (by linarith))
    (fun x hx => ht x ⟨ha.trans_le hx.1, hx.2⟩) hi₂
  apply hb.mono
  rw [← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂]
  linarith only [hclose.1, hsmall]

/-- At an upper node the final child can be omitted. Raise the cutoff from
the left and use continuity of the main term and the indefinite integral. -/
theorem bound_upper_zero (hz : 0 < z) (hz' : z < 1) (hD : 2*z ≤ D)
    (hP : ∀ i, 0 < P i) (hc : ∃ R : ℝ, 0 < R ∧ OpenCover P R)
    (ht : ∀ x ∈ Ioo 0 z,
      Bound (addPrime P x) x (-1) (signedMain (-1) (D-x) x + g x))
    (hi : IntervalIntegrable (fun x => g x / x) volume 0 z) :
    Bound P z 1 (upperMain D z + ∫ x in (0:ℝ)..z, g x / x) := by
  apply Bound.of_relax
  intro ε hε
  have hcont := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  rw [uIcc_of_le hz.le] at hcont
  have hm : ContinuousAt (upperMain D) z :=
    upperMain_continuousAt continuousAt_const continuousAt_id (by linarith) hz
  have hsum := hm.continuousWithinAt.add (hcont z ⟨hz.le,le_rfl⟩)
  obtain ⟨d,hd,hnear⟩ := Metric.continuousWithinAt_iff.mp hsum ε hε
  let w := max (z/2) (z-d/2)
  have hw : 0 < w := lt_of_lt_of_le (half_pos hz) (le_max_left _ _)
  have hwz : w < z := max_lt (by linarith) (by linarith)
  have hwd : z-d/2 ≤ w := le_max_right _ _
  have hclose := hnear (show w ∈ Icc (0:ℝ) z from ⟨hw.le, hwz.le⟩)
    (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  rw [Real.dist_eq, abs_lt] at hclose
  have hi' : IntervalIntegrable (fun x => g x / x) volume 0 w :=
    hi.mono_set (by rw [uIcc_of_le hw.le, uIcc_of_le hz.le]; exact Icc_subset_Icc le_rfl hwz.le)
  have hb := bound_signed_zero (Or.inl rfl) hw (hwz.trans hz') (by linarith : 2*w ≤ D)
    hP hc (fun x hx => ht x ⟨hx.1, hx.2.trans_lt hwz⟩) hi'
  rw [signedMain_upper] at hb
  apply (hb.raise hwz.le).mono
  simp only [Pi.add_apply] at hclose
  linarith only [hclose.2]

end
end LegendreFloor.Sieve

end ProfileLiftPart

section ProfileCenterPart

open Set Filter MeasureTheory
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne

namespace LegendreFloor.Sieve
noncomputable section

variable {ι : Type} [Fintype ι] {P : ι → ℝ} {z σ A B a b : ℝ}

/-- An additive loss after removing the limiting sieve density. -/
def ErrorBound (P : ι → ℝ) (z σ B : ℝ) : Prop :=
  Bound P z σ (center * (σ / z + B))

theorem ErrorBound.mono (h : ErrorBound P z σ A) (hle : A ≤ B) : ErrorBound P z σ B :=
  Bound.mono h (mul_le_mul_of_nonneg_left (add_le_add le_rfl hle) center_pos.le)

theorem error_trivial (P : ι → ℝ) (z : ℝ) : ErrorBound P z (-1) (1/z) := by
  rw [ErrorBound, neg_div, neg_add_cancel, mul_zero]
  intro ε hε
  refine ⟨1, one_pos, fun f hf a _ => ?_⟩
  obtain ⟨c, hc, hF⟩ := hf
  filter_upwards [hF, eventually_ge_atTop (2 : ℕ)] with n hn hn₂
  have hT : 0 ≤ ∏ i, mass n (f n i) := (hc.trans_le hn.2).le
  have hL : 0 ≤ L n := Real.log_nonneg (x_gt hn₂).le
  have hs : 0 ≤ sift n ⌈X n ^ a⌉₊ (∏ i, f n i) :=
    (positive_prod fun i => (hn.1 i).1).sift_nonneg _ _
  have hscore : 0 ≤ score n (f n) a := by unfold score; positivity
  linarith

private theorem error_integral (ha : 0 < a) (hab : a ≤ b) (σ B : ℝ) :
    IntervalIntegrable (fun t => center * (-σ/t + B) / t) volume a b ∧
    (∫ t in a..b, center * (-σ/t + B) / t) =
      center * (σ/b + B * Real.log b) - center * (σ/a + B * Real.log a) := by
  have ht : ∀ t ∈ Icc a b, t ≠ 0 := fun t h => (ha.trans_le h.1).ne'
  have h : ContinuousOn (fun t => center * (-σ/t + B) / t) (Icc a b) :=
    (continuousOn_const.mul ((continuousOn_const.div continuousOn_id ht).add
      continuousOn_const)).div continuousOn_id ht
  have hi := h.intervalIntegrable_of_Icc hab (μ := volume)
  refine ⟨hi, intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t =>
    center * (σ/t + B * Real.log t)) ?_ hi⟩
  intro t htab
  rw [uIcc_of_le hab] at htab
  have ht₀ := ht t htab
  refine (((hasDerivAt_const t σ).fun_div (hasDerivAt_id' t) ht₀).add
    ((Real.hasDerivAt_log ht₀).const_mul B)).const_mul center |>.congr_deriv ?_
  field_simp
  ring

theorem error_shift (hs : σ = 1 ∨ σ = -1)
    (ha : 0 < a) (hab : a ≤ b) (hb : b < 1)
    (h : ErrorBound P a σ A)
    (ht : ∀ t ∈ Icc a b, ErrorBound (addPrime P t) t (-σ) B) :
    ErrorBound P b σ (A + (Real.log b - Real.log a) * B) := by
  obtain ⟨hi, he⟩ := error_integral ha hab σ B
  have hf := bound_shift (C := fun t => center * (-σ/t + B)) hs ha hab hb h ht hi
  rw [he] at hf
  exact hf.mono (le_of_eq (by ring))

theorem center_between {D : ℝ} (hz : 0 < z) (hD : z ≤ D) :
    lowerMain D z ≤ center / z ∧ center / z ≤ upperMain D z := by
  have hd := hz.trans_le hD
  have h : 1 ≤ D/z := (one_le_div hz).mpr hD
  have he (g : ℝ → ℝ) :
      2 / D * (D / z * g (D / z) / jr1965DelayConstant) = center / z * g (D / z) := by
    rw [center, Real.exp_neg, jr1965DelayConstant]
    field_simp
  unfold lowerMain upperMain leafLowerProfile leafUpperProfile
  rw [he jr1965f, he jr1965F]
  have hp := (div_pos center_pos hz).le
  exact ⟨mul_le_of_le_one_right hp (jr1965f_le_one h), le_mul_of_one_le_right hp (one_le_jr1965F h)⟩

private theorem center_coarse : 1/3 ≤ center := by
  rw [center, Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _)
    ((Real.exp_lt_exp.mpr (Real.eulerMascheroniConstant_lt_two_thirds.trans
      (by norm_num : (2:ℝ)/3 < 1))).trans Real.exp_one_lt_three).le

theorem center_leaf_cost (hs : σ = 1 ∨ σ = -1) (hz : 0 < z) (hA : 12*z ≤ A) :
    signedMain σ A z ≤ center * (σ / z + 1 / 10^10 / z) := by
  have ha : 0 < A := by linarith
  have hm := main_gap_le (D := A) hz 10 (by norm_num; exact hA)
  have hh : upperMain A z - lowerMain A z ≤ center * (1 / 10^10 / z) := by
    refine hm.trans ?_
    norm_num [Nat.doubleFactorial]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right center_coarse ha.le, hA, hz]
  obtain ⟨hl, hu⟩ := center_between hz (by linarith : z ≤ A)
  rcases hs with rfl | rfl
  · rw [signedMain_upper, mul_add, ← mul_div_assoc, mul_one]
    linarith only [hh, hl]
  · rw [signedMain_lower, mul_add, ← mul_div_assoc, mul_neg_one, neg_div]
    linarith only [hh, hu]

theorem error_leaf [DecidableEq ι] (hs : σ = 1 ∨ σ = -1)
    (hP : ∀ i, 0 < P i) (hc : OpenCover P A) (hz : 0 < z) (hA : 12*z ≤ A) :
    ErrorBound P z σ (1 / 10^10 / z) :=
  (bound_signed_leaf hs hP hc hz (by linarith)).mono (center_leaf_cost hs hz hA)

end
end LegendreFloor.Sieve

end ProfileCenterPart
