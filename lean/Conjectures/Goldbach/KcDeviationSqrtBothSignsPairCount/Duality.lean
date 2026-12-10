import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationSqrtBothSignsPairCount.L2

/-!
Duality for the exceptional set, and the Cauchy-Schwarz / Young chain bounding the dual integral
by the sup norm and mean square of the approximation error and an even moment of the dual sum.
-/

open Complex Real MeasureTheory Set Filter Finset
open Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc (phase unitMean coefficient)
open scoped BigOperators

noncomputable section

namespace KcSqrtPair

open KcWPM

/-- Cauchy-Schwarz on the unit interval. -/
lemma cs_interval {f g : ℝ → ℝ}
    (hf2 : IntervalIntegrable (fun x => f x ^ 2) volume 0 1)
    (hg2 : IntervalIntegrable (fun x => g x ^ 2) volume 0 1)
    (hfg : IntervalIntegrable (fun x => f x * g x) volume 0 1) :
    (∫ x in (0 : ℝ)..1, f x * g x) ^ 2 ≤
      (∫ x in (0 : ℝ)..1, f x ^ 2) * ∫ x in (0 : ℝ)..1, g x ^ 2 := by
  set a := ∫ x in (0 : ℝ)..1, f x ^ 2
  set b := ∫ x in (0 : ℝ)..1, f x * g x
  set c := ∫ x in (0 : ℝ)..1, g x ^ 2
  have hquad : ∀ s : ℝ, 0 ≤ a - 2 * s * b + s ^ 2 * c := by
    intro s
    have hnn : 0 ≤ ∫ x in (0 : ℝ)..1, (f x - s * g x) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one (fun x _ => sq_nonneg _)
    have hexp : (fun x => (f x - s * g x) ^ 2) =
        fun x => f x ^ 2 - (2 * s) * (f x * g x) + s ^ 2 * g x ^ 2 := by
      funext x; ring
    rw [hexp, intervalIntegral.integral_add (hf2.sub (hfg.const_mul _)) (hg2.const_mul _),
      intervalIntegral.integral_sub hf2 (hfg.const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at hnn
    linarith
  have hc0 : 0 ≤ c := intervalIntegral.integral_nonneg zero_le_one (fun x _ => sq_nonneg _)
  rcases hc0.lt_or_eq with hc | hc
  · have h := hquad (b / c)
    have h2 : a - 2 * (b / c) * b + (b / c) ^ 2 * c = a - b ^ 2 / c := by
      field_simp
      ring
    rw [h2] at h
    have h3 : b ^ 2 / c ≤ a := by linarith
    rw [div_le_iff₀ hc] at h3
    linarith
  · rw [← hc, mul_zero]
    by_contra hb
    push Not at hb
    have hb0 : b ≠ 0 := by
      intro h0; rw [h0] at hb; norm_num at hb
    have h := hquad ((a + 1) / (2 * b))
    rw [← hc] at h
    have h2 : a - 2 * ((a + 1) / (2 * b)) * b + ((a + 1) / (2 * b)) ^ 2 * 0 = -1 := by
      field_simp
      ring
    linarith

/-- Pointwise Young-type inequality: `x^2 ≤ t^2 + x^m / t^(m-2)`. -/
lemma young_pt {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) {m : ℕ} (hm : 2 ≤ m) :
    x ^ 2 ≤ t ^ 2 + x ^ m / t ^ (m - 2) := by
  have htm : 0 < t ^ (m - 2) := pow_pos ht _
  rcases le_or_gt x t with hxt | hxt
  · have h1 : x ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hx hxt 2
    have h2 : 0 ≤ x ^ m / t ^ (m - 2) := div_nonneg (pow_nonneg hx _) htm.le
    linarith
  · have hsplit : x ^ m = x ^ 2 * x ^ (m - 2) := by
      rw [← pow_add]; congr 1; omega
    have hge : t ^ (m - 2) ≤ x ^ (m - 2) := pow_le_pow_left₀ ht.le hxt.le _
    have h1 : x ^ 2 ≤ x ^ m / t ^ (m - 2) := by
      rw [le_div_iff₀ htm, hsplit]
      exact mul_le_mul_of_nonneg_left hge (pow_nonneg hx 2)
    nlinarith [sq_nonneg t]

/-- The Cauchy-Schwarz / Young chain on the unit interval. -/
theorem dual_chain {A G K : ℝ → ℂ} (hA : Measurable A) (hG : Measurable G) (hK : Measurable K)
    {a gb kb : ℝ} (hAb : ∀ x, ‖A x‖ ≤ a) (hGb : ∀ x, ‖G x‖ ≤ gb) (hKb : ∀ x, ‖K x‖ ≤ kb)
    {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) :
    (∫ x in (0 : ℝ)..1, ‖A x‖ * ‖G x‖ * ‖K x‖) ^ 2 ≤
      (t ^ 2 * (∫ x in (0 : ℝ)..1, ‖A x‖ ^ 2) +
          a ^ 2 / t ^ (m - 2) * ∫ x in (0 : ℝ)..1, ‖K x‖ ^ m) *
        ∫ x in (0 : ℝ)..1, ‖G x‖ ^ 2 := by
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (hAb 0)
  have hg0 : 0 ≤ gb := (norm_nonneg _).trans (hGb 0)
  have hk0 : 0 ≤ kb := (norm_nonneg _).trans (hKb 0)
  have mA : Measurable fun x => ‖A x‖ := hA.norm
  have mG : Measurable fun x => ‖G x‖ := hG.norm
  have mK : Measurable fun x => ‖K x‖ := hK.norm
  -- integrability of all the products involved
  have i1 : IntervalIntegrable (fun x => (‖A x‖ * ‖K x‖) ^ 2) volume 0 1 := by
    refine ii_bdd_real _ ((mA.mul mK).pow_const 2) ((a * kb) ^ 2) (fun x => ?_) 0 1
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul (hAb x) (hKb x) (norm_nonneg _) ha0) 2
  have i2 : IntervalIntegrable (fun x => ‖G x‖ ^ 2) volume 0 1 := by
    refine ii_bdd_real _ (mG.pow_const 2) (gb ^ 2) (fun x => ?_) 0 1
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hGb x) 2
  have i3 : IntervalIntegrable (fun x => (‖A x‖ * ‖K x‖) * ‖G x‖) volume 0 1 := by
    refine ii_bdd_real (fun x => (‖A x‖ * ‖K x‖) * ‖G x‖) ((mA.mul mK).mul mG) (a * kb * gb)
      (fun x => ?_) 0 1
    have h0 : 0 ≤ (‖A x‖ * ‖K x‖) * ‖G x‖ :=
      mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
    show |(‖A x‖ * ‖K x‖) * ‖G x‖| ≤ a * kb * gb
    rw [abs_of_nonneg h0]
    have hAK : ‖A x‖ * ‖K x‖ ≤ a * kb := mul_le_mul (hAb x) (hKb x) (norm_nonneg _) ha0
    exact mul_le_mul hAK (hGb x) (norm_nonneg (G x)) (mul_nonneg ha0 hk0)
  have i4 : IntervalIntegrable (fun x => ‖A x‖ ^ 2) volume 0 1 := by
    refine ii_bdd_real _ (mA.pow_const 2) (a ^ 2) (fun x => ?_) 0 1
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hAb x) 2
  have i5 : IntervalIntegrable (fun x => ‖K x‖ ^ m) volume 0 1 := by
    refine ii_bdd_real _ (mK.pow_const m) (kb ^ m) (fun x => ?_) 0 1
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hKb x) m
  have hcs := cs_interval (f := fun x => ‖A x‖ * ‖K x‖) (g := fun x => ‖G x‖) i1 i2 i3
  have heq : (fun x => ‖A x‖ * ‖G x‖ * ‖K x‖) = fun x => (‖A x‖ * ‖K x‖) * ‖G x‖ := by
    funext x; ring
  rw [heq]
  refine hcs.trans (mul_le_mul_of_nonneg_right ?_
    (intervalIntegral.integral_nonneg zero_le_one (fun x _ => by positivity)))
  -- the Young step
  have hpt : ∀ x, (‖A x‖ * ‖K x‖) ^ 2 ≤ t ^ 2 * ‖A x‖ ^ 2 + a ^ 2 / t ^ (m - 2) * ‖K x‖ ^ m := by
    intro x
    have hy := young_pt (norm_nonneg (K x)) ht hm
    have hA2 : ‖A x‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hAb x) 2
    have htm : 0 < t ^ (m - 2) := pow_pos ht _
    have hKm : 0 ≤ ‖K x‖ ^ m / t ^ (m - 2) := div_nonneg (by positivity) htm.le
    calc (‖A x‖ * ‖K x‖) ^ 2 = ‖A x‖ ^ 2 * ‖K x‖ ^ 2 := by ring
      _ ≤ ‖A x‖ ^ 2 * (t ^ 2 + ‖K x‖ ^ m / t ^ (m - 2)) :=
          mul_le_mul_of_nonneg_left hy (by positivity)
      _ = t ^ 2 * ‖A x‖ ^ 2 + ‖A x‖ ^ 2 * (‖K x‖ ^ m / t ^ (m - 2)) := by ring
      _ ≤ t ^ 2 * ‖A x‖ ^ 2 + a ^ 2 * (‖K x‖ ^ m / t ^ (m - 2)) := by
          gcongr
      _ = t ^ 2 * ‖A x‖ ^ 2 + a ^ 2 / t ^ (m - 2) * ‖K x‖ ^ m := by ring
  calc (∫ x in (0 : ℝ)..1, (‖A x‖ * ‖K x‖) ^ 2)
      ≤ ∫ x in (0 : ℝ)..1, (t ^ 2 * ‖A x‖ ^ 2 + a ^ 2 / t ^ (m - 2) * ‖K x‖ ^ m) :=
        intervalIntegral.integral_mono_on zero_le_one i1
          ((i4.const_mul _).add (i5.const_mul _)) (fun x _ => hpt x)
    _ = t ^ 2 * (∫ x in (0 : ℝ)..1, ‖A x‖ ^ 2) +
          a ^ 2 / t ^ (m - 2) * ∫ x in (0 : ℝ)..1, ‖K x‖ ^ m := by
        rw [intervalIntegral.integral_add (i4.const_mul _) (i5.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- The shifted targets `M ± 2 r^d`. -/
def target (M d r : ℕ) (plus : Bool) : ℕ := if plus then M + 2 * r ^ d else M - 2 * r ^ d

/-- The dual exponential sum over a set `B` of shifts. -/
def Kdual (M d : ℕ) (B : Finset ℕ) (plus : Bool) (α : ℝ) : ℂ :=
  ∑ r ∈ B, phase (-(((target M d r plus : ℕ) : ℝ) * α))

lemma Kdual_continuous (M d : ℕ) (B : Finset ℕ) (plus : Bool) : Continuous (Kdual M d B plus) := by
  unfold Kdual Conjectures.Goldbach.MajorFixed144_aux.GoldbachMajorArc.phase
  fun_prop

lemma norm_Kdual_le (M d : ℕ) (B : Finset ℕ) (plus : Bool) (α : ℝ) :
    ‖Kdual M d B plus α‖ ≤ (B.card : ℝ) := by
  unfold Kdual
  calc ‖∑ r ∈ B, phase (-(((target M d r plus : ℕ) : ℝ) * α))‖
      ≤ ∑ r ∈ B, ‖phase (-(((target M d r plus : ℕ) : ℝ) * α))‖ := norm_sum_le _ _
    _ = ∑ _r ∈ B, (1 : ℝ) := Finset.sum_congr rfl fun r _ => KcWPM.norm_phase _
    _ = (B.card : ℝ) := by simp

/-- Duality: the dual integral is the sum of the individual deviations. -/
lemma dual_identity (M d : ℕ) (W : ℝ) (Q : ℕ) (τ : ℝ) (B : Finset ℕ) (plus : Bool) :
    (∫ α in (0 : ℝ)..1,
        (WΦ M W α ^ 2 - QmodΦ M W Q τ α ^ 2) * Kdual M d B plus α) =
      ∑ r ∈ B, (((RΦ M W (target M d r plus) : ℝ) : ℂ) -
        ∫ α in (0 : ℝ)..1, QmodΦ M W Q τ α ^ 2 *
          phase (-(((target M d r plus : ℕ) : ℝ) * α))) := by
  classical
  have expand : ∀ α : ℝ,
      (WΦ M W α ^ 2 - QmodΦ M W Q τ α ^ 2) * Kdual M d B plus α =
      ∑ r ∈ B, (WΦ M W α ^ 2 * phase (-(((target M d r plus : ℕ) : ℝ) * α)) -
        QmodΦ M W Q τ α ^ 2 * phase (-(((target M d r plus : ℕ) : ℝ) * α))) := by
    intro α
    unfold Kdual
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  obtain ⟨C1, hC1⟩ := KcNPS.assembly_arcSum_bdd Q τ (VΦ M W) ((winI M W).card : ℝ) fun η => by
    unfold VΦ
    calc ‖∑ m ∈ winI M W, (bumpW ((M : ℝ) / 2) W (m : ℝ) : ℂ) * phase ((m : ℝ) * η)‖
        ≤ ∑ m ∈ winI M W, ‖(bumpW ((M : ℝ) / 2) W (m : ℝ) : ℂ) * phase ((m : ℝ) * η)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _m ∈ winI M W, (1 : ℝ) := Finset.sum_le_sum fun m _ => by
          rw [norm_mul, KcWPM.norm_phase, mul_one, Complex.norm_real, Real.norm_eq_abs]
          exact abs_bump_le_one _
      _ = ((winI M W).card : ℝ) := by simp
  have hQ_ii : IntervalIntegrable (fun α => QmodΦ M W Q τ α ^ 2) volume 0 1 :=
    KcNPS.assembly_ii_bdd _ ((QmodΦ_measurable M Q W τ).pow_const 2) (C1 ^ 2) (fun α => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hC1 α) 2) 0 1
  have i1 : ∀ r : ℕ, IntervalIntegrable
      (fun α => WΦ M W α ^ 2 * phase (-(((target M d r plus : ℕ) : ℝ) * α))) volume 0 1 :=
    fun r => (((WΦ_continuous M W).pow 2).mul (KcNPS.assembly_phi_cont _)).intervalIntegrable
      (μ := volume) 0 1
  have i2 : ∀ r : ℕ, IntervalIntegrable
      (fun α => QmodΦ M W Q τ α ^ 2 * phase (-(((target M d r plus : ℕ) : ℝ) * α))) volume 0 1 :=
    fun r => hQ_ii.mul_continuousOn (KcNPS.assembly_phi_cont _).continuousOn
  rw [intervalIntegral.integral_congr fun α _ => expand α,
    intervalIntegral.integral_finsetSum fun r _ => (i1 r).sub (i2 r)]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [intervalIntegral.integral_sub (i1 r) (i2 r), coef_WΦ_sq]

/-- Squared cardinality bound for a set of shifts on which the true count falls short of the
major-arc prediction by at least `δ`. -/
theorem bad_card_sq_le {M d : ℕ} {W : ℝ} {Q : ℕ} {τ : ℝ} {B : Finset ℕ} {plus : Bool} {δ : ℝ}
    (hδ : ∀ r ∈ B, δ ≤ (∫ α in (0 : ℝ)..1, QmodΦ M W Q τ α ^ 2 *
          phase (-(((target M d r plus : ℕ) : ℝ) * α))).re - RΦ M W (target M d r plus))
    {a gb : ℝ} (hAb : ∀ x, ‖WΦ M W x - QmodΦ M W Q τ x‖ ≤ a)
    (hGb : ∀ x, ‖WΦ M W x + QmodΦ M W Q τ x‖ ≤ gb)
    {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 < t) (hδ0 : 0 ≤ δ) :
    ((B.card : ℝ) * δ) ^ 2 ≤
      (t ^ 2 * (∫ x in (0 : ℝ)..1, ‖WΦ M W x - QmodΦ M W Q τ x‖ ^ 2) +
          a ^ 2 / t ^ (m - 2) * ∫ x in (0 : ℝ)..1, ‖Kdual M d B plus x‖ ^ m) *
        ∫ x in (0 : ℝ)..1, ‖WΦ M W x + QmodΦ M W Q τ x‖ ^ 2 := by
  have hmQ := QmodΦ_measurable M Q W τ
  have hmW := (WΦ_continuous M W).measurable
  have hchain := dual_chain (A := fun x => WΦ M W x - QmodΦ M W Q τ x)
    (G := fun x => WΦ M W x + QmodΦ M W Q τ x) (K := Kdual M d B plus)
    (hmW.sub hmQ) (hmW.add hmQ) (Kdual_continuous M d B plus).measurable hAb hGb
    (norm_Kdual_le M d B plus) hm ht
  refine le_trans ?_ hchain
  -- lower bound for the dual integral
  have hsum : (B.card : ℝ) * δ ≤ ∑ r ∈ B, ((∫ α in (0 : ℝ)..1, QmodΦ M W Q τ α ^ 2 *
      phase (-(((target M d r plus : ℕ) : ℝ) * α))).re - RΦ M W (target M d r plus)) := by
    have := Finset.card_nsmul_le_sum B _ δ hδ
    rwa [nsmul_eq_mul] at this
  have hre : (∑ r ∈ B, ((∫ α in (0 : ℝ)..1, QmodΦ M W Q τ α ^ 2 *
      phase (-(((target M d r plus : ℕ) : ℝ) * α))).re - RΦ M W (target M d r plus))) =
      (-(∫ α in (0 : ℝ)..1,
        (WΦ M W α ^ 2 - QmodΦ M W Q τ α ^ 2) * Kdual M d B plus α)).re := by
    rw [dual_identity, Complex.neg_re, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp [Complex.sub_re]
  have hnorm : (-(∫ α in (0 : ℝ)..1,
        (WΦ M W α ^ 2 - QmodΦ M W Q τ α ^ 2) * Kdual M d B plus α)).re ≤
      ∫ x in (0 : ℝ)..1, ‖WΦ M W x - QmodΦ M W Q τ x‖ * ‖WΦ M W x + QmodΦ M W Q τ x‖ *
        ‖Kdual M d B plus x‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_neg]
    refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans (le_of_eq ?_)
    refine intervalIntegral.integral_congr fun x _ => ?_
    rw [show WΦ M W x ^ 2 - QmodΦ M W Q τ x ^ 2 =
      (WΦ M W x - QmodΦ M W Q τ x) * (WΦ M W x + QmodΦ M W Q τ x) by ring, norm_mul, norm_mul]
  have hlow : (B.card : ℝ) * δ ≤ ∫ x in (0 : ℝ)..1, ‖WΦ M W x - QmodΦ M W Q τ x‖ *
      ‖WΦ M W x + QmodΦ M W Q τ x‖ * ‖Kdual M d B plus x‖ := by
    linarith
  have h0 : 0 ≤ (B.card : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ0
  exact pow_le_pow_left₀ h0 hlow 2

end KcSqrtPair
