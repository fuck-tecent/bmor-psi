import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack11
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack12
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack25
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack46
import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack50

/-
Machine-merged proof bundle for task L-goldbach-blue-kloosterman-modulation-v2 (file 51 of 64).
Contains source files adapted from the repository github.com/Galuisss/erdos-287-lean at commit 5c8d4de04cfcc78f4fe458a526186930c3f3a6ef,
licensed under the Apache License, Version 2.0. Modified: merged into one file, comments removed,
unused declarations removed, proofs repaired for toolchain v4.36.0, module-system markers removed.
The licence text is the file LICENSE at the root of this repository.
-/

-- Source: Erdos287/KuznetsovRadial/SameSignHankelShift.lean (github.com/Galuisss/erdos-287-lean) ; modified
section
namespace Erdos287.KuznetsovRadial

noncomputable section

open MeasureTheory Set Filter HolomorphicPoincare
open scoped Topology


set_option maxHeartbeats 900000 in
def radialInverseSource (H : ℝ → ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) * ∫ q : ℝ in Ioi 0, nAtiveJNat 0 (((q * x : ℝ) : ℂ)) * ((q : ℂ) * H q)

set_option maxHeartbeats 900000 in
def radialShiftedSource (H : ℝ → ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) * ∫ q : ℝ in Ioi 0,
    nAtiveJNat 0 (((Real.sqrt (q ^ 2 + 1) * x : ℝ) : ℂ)) * ((q : ℂ) * H q)

set_option maxHeartbeats 900000 in
def radialSonineSourceJoint (H : ℝ → ℂ) (x : ℝ) (qr : ℝ × ℝ) : ℂ :=
  (qr.2 : ℂ) * (nAtiveJNat 0 (((qr.1 * qr.2 : ℝ) : ℂ)) *
    sonineBesselKernel 1 x qr.2) * ((qr.1 : ℂ) * H qr.1)

set_option maxHeartbeats 900000 in
lemma integrable_radialInverseSource_kernel {H : ℝ → ℂ} (hH : Continuous H)
    (hi : IntegrableOn (fun q : ℝ => (q : ℂ) * H q) (Ioi 0)) (x : ℝ) :
    IntegrableOn (fun q : ℝ => nAtiveJNat 0 (((q * x : ℝ) : ℂ)) * ((q : ℂ) * H q)) (Ioi 0) := by
  have hc : Continuous (fun q : ℝ => nAtiveJNat 0 (((q * x : ℝ) : ℂ)) * ((q : ℂ) * H q)) := by
    exact ((continuous_nAtiveJNat 0).comp (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))).mul (Complex.continuous_ofReal.mul hH)
  apply hi.norm.mono' hc.aestronglyMeasurable
  exact Eventually.of_forall (fun q => by
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_nAtiveJNat_zero_real_le_one (q * x)))

set_option maxHeartbeats 900000 in
lemma integrable_radialSonineSourceJoint {H : ℝ → ℂ} (hH : Continuous H)
    (hi : IntegrableOn (fun q : ℝ => (q : ℂ) * H q) (Ioi 0)) {x : ℝ} (hx : 0 ≤ x) :
    Integrable (radialSonineSourceJoint H x)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioc 0 x))) := by
  have hK : Continuous (sonineBesselKernel 1 x) := continuous_sonineBesselKernel 1 x
  have hc : Continuous (radialSonineSourceJoint H x) := by
    unfold radialSonineSourceJoint
    exact ((Complex.continuous_ofReal.comp continuous_snd).mul (((continuous_nAtiveJNat 0).comp (Complex.continuous_ofReal.comp (continuous_fst.mul continuous_snd))).mul (hK.comp continuous_snd))).mul ((Complex.continuous_ofReal.comp continuous_fst).mul (hH.comp continuous_fst))
  have hconst : IntegrableOn (fun _r : ℝ => x * Real.exp (x ^ 2 / 4)) (Ioc 0 x) :=
    integrableOn_const (by simp)
  apply (hi.norm.mul_prod hconst).mono' hc.aestronglyMeasurable
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hc.norm.measurable (by fun_prop))]
  filter_upwards with q
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hJ := norm_nAtiveJNat_zero_real_le_one (q * r)
  have hB : ‖sonineBesselKernel 1 x r‖ ≤ Real.exp (x ^ 2 / 4) := by
    simpa only [one_pow, one_mul] using norm_sonineBesselKernel_le (p := 1) hx ⟨hr.1.le, hr.2⟩
  change ‖radialSonineSourceJoint H x (q, r)‖ ≤ ‖(q : ℂ) * H q‖ * (x * Real.exp (x ^ 2 / 4))
  calc
    _ = r * (‖nAtiveJNat 0 (((q * r : ℝ) : ℂ))‖ * ‖sonineBesselKernel 1 x r‖) *
        ‖(q : ℂ) * H q‖ := by
      rw [radialSonineSourceJoint, norm_mul, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1.le]
    _ ≤ x * (1 * Real.exp (x ^ 2 / 4)) * ‖(q : ℂ) * H q‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hr.2 (mul_le_mul hJ hB (norm_nonneg _) zero_le_one)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hx) (norm_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 900000 in
theorem radialShiftedSource_eq_sonine {H : ℝ → ℂ} (hH : Continuous H)
    (hi : IntegrableOn (fun q : ℝ => (q : ℂ) * H q) (Ioi 0)) {x : ℝ} (hx : 0 ≤ x) :
    radialShiftedSource H x = radialInverseSource H x -
      ((x : ℂ) / 2) * ∫ r : ℝ in 0..x, radialInverseSource H r *
        besselSeries 1 (((-(x ^ 2 - r ^ 2) / 4 : ℝ) : ℂ)) := by
  have hj := integrable_radialSonineSourceJoint hH hi hx
  have htail : (∫ q : ℝ in Ioi 0, ∫ r : ℝ in 0..x, radialSonineSourceJoint H x (q, r)) =
      ∫ r : ℝ in 0..x, radialInverseSource H r * sonineBesselKernel 1 x r := by
    simp_rw [intervalIntegral.integral_of_le hx]
    rw [integral_integral_swap (f := fun q r : ℝ => radialSonineSourceJoint H x (q, r)) hj]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r _
    dsimp only
    have he (q : ℝ) : radialSonineSourceJoint H x (q, r) =
        ((r : ℂ) * (nAtiveJNat 0 (((q * r : ℝ) : ℂ)) * ((q : ℂ) * H q))) *
          sonineBesselKernel 1 x r := by unfold radialSonineSourceJoint; ring
    simp_rw [he]
    rw [integral_mul_const, integral_const_mul]
    rfl
  have he (q : ℝ) : nAtiveJNat 0 (((Real.sqrt (q ^ 2 + 1) * x : ℝ) : ℂ)) * ((q : ℂ) * H q) =
      nAtiveJNat 0 (((q * x : ℝ) : ℂ)) * ((q : ℂ) * H q) -
        (1 / 2 : ℂ) * ∫ r : ℝ in 0..x, radialSonineSourceJoint H x (q, r) := by
    rw [nAtiveJNat_zero_sqrt_add_one]
    simp only [radialSonineSourceJoint, sonineBesselKernel, one_pow, one_mul, neg_div]
    rw [intervalIntegral.integral_mul_const]
    ring
  have ht : IntegrableOn (fun q : ℝ =>
      (1 / 2 : ℂ) * ∫ r : ℝ in 0..x, radialSonineSourceJoint H x (q, r)) (Ioi 0) := by
    apply (hj.integral_prod_left.const_mul (1 / 2 : ℂ)).congr
    exact Eventually.of_forall (fun q => by
      dsimp only
      rw [intervalIntegral.integral_of_le hx])
  unfold radialShiftedSource
  simp_rw [he]
  rw [integral_sub (integrable_radialInverseSource_kernel hH hi x) ht,
    integral_const_mul, htail]
  simp only [sonineBesselKernel, one_pow, one_mul, neg_div]
  let A : ℂ := ∫ q : ℝ in Ioi 0, nAtiveJNat 0 (((q * x : ℝ) : ℂ)) * ((q : ℂ) * H q)
  let B : ℂ := ∫ r : ℝ in 0..x, radialInverseSource H r *
    besselSeries 1 (((-((x ^ 2 - r ^ 2) / 4) : ℝ) : ℂ))
  change (x : ℂ) * (A - (1 / 2 : ℂ) * B) = (x : ℂ) * A - ((x : ℂ) / 2) * B
  ring

end

end Erdos287.KuznetsovRadial
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/SieveChirpLarge.lean (this project)
section
namespace BlueMod.FI.Sieve

open MeasureTheory Set Filter Topology
open scoped ContDiff

lemma sl_cont_cexp {Φ φ1 : ℝ → ℝ} (hΦ : ∀ t, HasDerivAt Φ (φ1 t) t) :
    Continuous (fun t => Complex.exp (Complex.I * (Φ t : ℂ))) := by
  have hc : Continuous Φ := continuous_iff_continuousAt.2 fun t => (hΦ t).continuousAt
  fun_prop

lemma sl_growth {φ1 φ2 : ℝ → ℝ} {c d μ : ℝ} (hφ1 : ∀ t, HasDerivAt φ1 (φ2 t) t)
    (hlow : ∀ t ∈ Icc c d, μ ≤ φ2 t) {s t : ℝ} (hcs : c ≤ s) (hst : s ≤ t) (htd : t ≤ d) :
    μ * (t - s) ≤ φ1 t - φ1 s := by
  rcases hst.lt_or_eq with h | h
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope φ1 φ2 h
      (fun y _ => (hφ1 y).continuousAt.continuousWithinAt) (fun y _ => hφ1 y)
    have h1 := hlow ξ ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
    rw [hξeq, le_div_iff₀ (by linarith)] at h1
    linarith
  · subst h; simp

lemma sl_norm_triv {Φ : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q) :
    ‖∫ t in p..q, Complex.exp (Complex.I * (Φ t : ℂ))‖ ≤ q - p := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := p) (b := q) (C := 1)
    (f := fun t => Complex.exp (Complex.I * (Φ t : ℂ))) (fun t _ => (cg_norm_cexp_I_mul (Φ t)).le)
  rwa [one_mul, abs_of_nonneg (by linarith)] at this

lemma sl_mu_div {μ : ℝ} (hμ : 0 < μ) : μ * (1 / Real.sqrt μ) = Real.sqrt μ := by
  have hs := Real.sqrt_pos.2 hμ
  rw [mul_one_div, div_eq_iff hs.ne']
  exact (Real.mul_self_sqrt hμ.le).symm

lemma sl_half_up {Φ φ1 φ2 : ℝ → ℝ} {c d μ : ℝ} (hcd : c ≤ d) (hμ : 0 < μ)
    (hΦ : ∀ t, HasDerivAt Φ (φ1 t) t) (hφ1 : ∀ t, HasDerivAt φ1 (φ2 t) t) (hφ2 : Continuous φ2)
    (hlow : ∀ t ∈ Icc c d, μ ≤ φ2 t) (hc : 0 ≤ φ1 c) :
    ‖∫ t in c..d, Complex.exp (Complex.I * (Φ t : ℂ))‖ ≤ 4 / Real.sqrt μ := by
  have hsq : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hcont := sl_cont_cexp hΦ
  have hδ : 0 < 1 / Real.sqrt μ := by positivity
  by_cases h : c + 1 / Real.sqrt μ ≤ d
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := c + 1 / Real.sqrt μ)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have h1 := sl_norm_triv (Φ := Φ) (show c ≤ c + 1 / Real.sqrt μ by linarith)
    have h2 : ‖∫ t in (c + 1 / Real.sqrt μ)..d, Complex.exp (Complex.I * (Φ t : ℂ))‖ ≤
        3 / Real.sqrt μ := by
      apply fdt_norm_integral_le h hsq (fun t _ => hΦ t) (fun t _ => hφ1 t) hφ2.continuousOn
      · left; intro t ht; exact hμ.le.trans (hlow t ⟨by linarith [ht.1], ht.2⟩)
      · left; intro t ht
        have hg := sl_growth hφ1 hlow le_rfl (show c ≤ t by linarith [ht.1]) ht.2
        have hm := mul_le_mul_of_nonneg_left (show 1 / Real.sqrt μ ≤ t - c by linarith [ht.1]) hμ.le
        rw [sl_mu_div hμ] at hm
        linarith
    calc _ ≤ ‖∫ t in c..(c + 1 / Real.sqrt μ), Complex.exp (Complex.I * (Φ t : ℂ))‖ +
          ‖∫ t in (c + 1 / Real.sqrt μ)..d, Complex.exp (Complex.I * (Φ t : ℂ))‖ := norm_add_le _ _
      _ ≤ (c + 1 / Real.sqrt μ - c) + 3 / Real.sqrt μ := add_le_add h1 h2
      _ = 4 / Real.sqrt μ := by ring
  · push Not at h
    refine (sl_norm_triv hcd).trans ?_
    have : 1 / Real.sqrt μ ≤ 4 / Real.sqrt μ := by gcongr; norm_num
    linarith

lemma sl_half_down {Φ φ1 φ2 : ℝ → ℝ} {c d μ : ℝ} (hcd : c ≤ d) (hμ : 0 < μ)
    (hΦ : ∀ t, HasDerivAt Φ (φ1 t) t) (hφ1 : ∀ t, HasDerivAt φ1 (φ2 t) t) (hφ2 : Continuous φ2)
    (hlow : ∀ t ∈ Icc c d, μ ≤ φ2 t) (hd : φ1 d ≤ 0) :
    ‖∫ t in c..d, Complex.exp (Complex.I * (Φ t : ℂ))‖ ≤ 4 / Real.sqrt μ := by
  have hsq : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have hcont := sl_cont_cexp hΦ
  have hδ : 0 < 1 / Real.sqrt μ := by positivity
  by_cases h : c ≤ d - 1 / Real.sqrt μ
  · rw [← intervalIntegral.integral_add_adjacent_intervals (b := d - 1 / Real.sqrt μ)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have h1 := sl_norm_triv (Φ := Φ) (show d - 1 / Real.sqrt μ ≤ d by linarith)
    have h2 : ‖∫ t in c..(d - 1 / Real.sqrt μ), Complex.exp (Complex.I * (Φ t : ℂ))‖ ≤
        3 / Real.sqrt μ := by
      apply fdt_norm_integral_le h hsq (fun t _ => hΦ t) (fun t _ => hφ1 t) hφ2.continuousOn
      · left; intro t ht; exact hμ.le.trans (hlow t ⟨ht.1, by linarith [ht.2]⟩)
      · right; intro t ht
        have hg := sl_growth hφ1 hlow ht.1 (show t ≤ d by linarith [ht.2]) le_rfl
        have hm := mul_le_mul_of_nonneg_left (show 1 / Real.sqrt μ ≤ d - t by linarith [ht.2]) hμ.le
        rw [sl_mu_div hμ] at hm
        linarith
    calc _ ≤ ‖∫ t in c..(d - 1 / Real.sqrt μ), Complex.exp (Complex.I * (Φ t : ℂ))‖ +
          ‖∫ t in (d - 1 / Real.sqrt μ)..d, Complex.exp (Complex.I * (Φ t : ℂ))‖ := norm_add_le _ _
      _ ≤ 3 / Real.sqrt μ + (d - (d - 1 / Real.sqrt μ)) := add_le_add h2 h1
      _ = 4 / Real.sqrt μ := by ring
  · push Not at h
    refine (sl_norm_triv hcd).trans ?_
    have : 1 / Real.sqrt μ ≤ 4 / Real.sqrt μ := by gcongr; norm_num
    linarith

lemma sl_full_inc {Φ φ1 φ2 : ℝ → ℝ} {c d μ : ℝ} (hcd : c ≤ d) (hμ : 0 < μ)
    (hΦ : ∀ t, HasDerivAt Φ (φ1 t) t) (hφ1 : ∀ t, HasDerivAt φ1 (φ2 t) t) (hφ2 : Continuous φ2)
    (hlow : ∀ t ∈ Icc c d, μ ≤ φ2 t) :
    ‖∫ t in c..d, Complex.exp (Complex.I * (Φ t : ℂ))‖ ≤ 8 / Real.sqrt μ := by
  have hsq : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  have h48 : 4 / Real.sqrt μ ≤ 8 / Real.sqrt μ := by gcongr; norm_num
  by_cases hc : 0 ≤ φ1 c
  · exact (sl_half_up hcd hμ hΦ hφ1 hφ2 hlow hc).trans h48
  by_cases hd : φ1 d ≤ 0
  · exact (sl_half_down hcd hμ hΦ hφ1 hφ2 hlow hd).trans h48
  push Not at hc hd
  have hφ1c : Continuous φ1 := continuous_iff_continuousAt.2 fun t => (hφ1 t).continuousAt
  obtain ⟨t₀, ht₀, h0⟩ := intermediate_value_Icc hcd hφ1c.continuousOn ⟨hc.le, hd.le⟩
  have hcont := sl_cont_cexp hΦ
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := t₀)
    (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have h1 := sl_half_down ht₀.1 hμ hΦ hφ1 hφ2 (fun t ht => hlow t ⟨ht.1, ht.2.trans ht₀.2⟩) h0.le
  have h2 := sl_half_up ht₀.2 hμ hΦ hφ1 hφ2 (fun t ht => hlow t ⟨ht₀.1.trans ht.1, ht.2⟩) h0.ge
  calc _ ≤ ‖∫ t in c..t₀, Complex.exp (Complex.I * (Φ t : ℂ))‖ +
        ‖∫ t in t₀..d, Complex.exp (Complex.I * (Φ t : ℂ))‖ := norm_add_le _ _
    _ ≤ 4 / Real.sqrt μ + 4 / Real.sqrt μ := add_le_add h1 h2
    _ = 8 / Real.sqrt μ := by ring

theorem vdc2_exp {Φ φ1 φ2 : ℝ → ℝ} {c d μ : ℝ} (hcd : c ≤ d) (hμ : 0 < μ)
    (hΦ : ∀ t, HasDerivAt Φ (φ1 t) t) (hφ1 : ∀ t, HasDerivAt φ1 (φ2 t) t) (hφ2 : Continuous φ2)
    (hsgn : (∀ t ∈ Icc c d, μ ≤ φ2 t) ∨ (∀ t ∈ Icc c d, φ2 t ≤ -μ)) :
    ‖∫ t in c..d, Complex.exp (Complex.I * (Φ t : ℂ))‖ ≤ 8 / Real.sqrt μ := by
  rcases hsgn with h | h
  · exact sl_full_inc hcd hμ hΦ hφ1 hφ2 h
  · have hneg := sl_full_inc (Φ := fun t => -Φ t) (φ1 := fun t => -φ1 t) (φ2 := fun t => -φ2 t)
      hcd hμ (fun t => (hΦ t).neg) (fun t => (hφ1 t).neg) hφ2.neg (fun t ht => by linarith [h t ht])
    calc ‖∫ t in c..d, Complex.exp (Complex.I * (Φ t : ℂ))‖
        = ‖∫ t in c..d, Complex.exp (Complex.I * ((-Φ t : ℝ) : ℂ))‖ := by
          rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hcd,
            ← Complex.norm_conj, ← integral_conj]
          congr 2; funext t
          rw [← Complex.exp_conj]
          congr 1
          simp [Complex.conj_ofReal]
      _ ≤ 8 / Real.sqrt μ := hneg

theorem vdc2 {Φ φ1 φ2 f f' : ℝ → ℝ} {a b μ F F' : ℝ} (hab : a ≤ b) (hμ : 0 < μ)
    (hΦ : ∀ t, HasDerivAt Φ (φ1 t) t) (hφ1 : ∀ t, HasDerivAt φ1 (φ2 t) t) (hφ2 : Continuous φ2)
    (hsgn : (∀ t ∈ Icc a b, μ ≤ φ2 t) ∨ (∀ t ∈ Icc a b, φ2 t ≤ -μ))
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f')
    (hF : ∀ t ∈ Icc a b, |f t| ≤ F) (hF' : ∀ t ∈ Icc a b, |f' t| ≤ F') :
    ‖∫ t in a..b, (f t : ℂ) * Complex.exp (Complex.I * (Φ t : ℂ))‖ ≤
      8 * (F + (b - a) * F') / Real.sqrt μ := by
  have hcont := sl_cont_cexp hΦ
  set E : ℝ → ℂ := fun u => ∫ t in a..u, Complex.exp (Complex.I * (Φ t : ℂ)) with hE
  have hEd : ∀ u, HasDerivAt E (Complex.exp (Complex.I * (Φ u : ℂ))) u :=
    fun u => (hcont.integral_hasStrictDerivAt a u).hasDerivAt
  have hEb : ∀ u ∈ Icc a b, ‖E u‖ ≤ 8 / Real.sqrt μ := by
    intro u hu
    apply vdc2_exp hu.1 hμ hΦ hφ1 hφ2
    rcases hsgn with h | h
    · left; exact fun t ht => h t ⟨ht.1, ht.2.trans hu.2⟩
    · right; exact fun t ht => h t ⟨ht.1, ht.2.trans hu.2⟩
  have hibp : ∫ t in a..b, (f t : ℂ) * Complex.exp (Complex.I * (Φ t : ℂ)) =
      (f b : ℂ) * E b - (f a : ℂ) * E a - ∫ t in a..b, (f' t : ℂ) * E t :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := fun t => (f t : ℂ))
      (u' := fun t => (f' t : ℂ)) (v := E) (v' := fun t => Complex.exp (Complex.I * (Φ t : ℂ)))
      (fun t _ => (hf t).ofReal_comp) (fun t _ => hEd t)
      ((Complex.continuous_ofReal.comp hf').intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hEa : E a = 0 := intervalIntegral.integral_same
  rw [hibp, hEa, mul_zero, sub_zero]
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have h1 : ‖(f b : ℂ) * E b‖ ≤ F * (8 / Real.sqrt μ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hF b hb) (hEb b hb) (norm_nonneg _) ((abs_nonneg _).trans (hF b hb))
  have h2 : ‖∫ t in a..b, (f' t : ℂ) * E t‖ ≤ F' * (8 / Real.sqrt μ) * |b - a| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le hab] at ht
    have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hF' t ht') (hEb t ht') (norm_nonneg _) ((abs_nonneg _).trans (hF' t ht'))
  rw [abs_of_nonneg (by linarith)] at h2
  calc _ ≤ ‖(f b : ℂ) * E b‖ + ‖∫ t in a..b, (f' t : ℂ) * E t‖ := norm_sub_le _ _
    _ ≤ F * (8 / Real.sqrt μ) + F' * (8 / Real.sqrt μ) * (b - a) := add_le_add h1 h2
    _ = 8 * (F + (b - a) * F') / Real.sqrt μ := by ring

lemma sl_integral_eq (m : ℝ) (g : ℝ → ℂ) :
    ∫ w, ((chirpBump w * chirpBump (m - w) : ℝ) : ℂ) * g w =
      ∫ w in (-1 : ℝ)..1, ((chirpBump w * chirpBump (m - w) : ℝ) : ℂ) * g w := by
  have h0 : ∀ w, w ∉ Icc (-1 : ℝ) 1 → ((chirpBump w * chirpBump (m - w) : ℝ) : ℂ) * g w = 0 := by
    intro w hw
    rw [cg_bump_zero (cg_one_lt_abs_of_not_mem hw).le]; simp
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero h0]

lemma sl_amp_le_one (m t : ℝ) : |chirpBump t * chirpBump (m - t)| ≤ 1 := by
  rw [abs_mul, abs_of_nonneg chirpBump.nonneg, abs_of_nonneg chirpBump.nonneg]
  calc _ ≤ 1 * 1 := mul_le_mul chirpBump.le_one chirpBump.le_one chirpBump.nonneg zero_le_one
    _ = 1 := one_mul 1

lemma sl_w_triv (ℓ lam m β : ℝ) :
    ‖∫ w, ((chirpBump w * chirpBump (m - w) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (cgPhase ℓ lam m β w : ℂ))‖ ≤ 2 := by
  have hb : ∀ w, ‖((chirpBump w * chirpBump (m - w) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (cgPhase ℓ lam m β w : ℂ))‖ ≤ 1 := by
    intro w
    rw [norm_mul, cg_norm_cexp_I_mul, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact sl_amp_le_one m w
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1) (fun w _ => hb w)
  rw [sl_integral_eq]
  refine this.trans ?_
  norm_num

noncomputable def slD1 (ℓ lam m β w : ℝ) : ℝ :=
  2 * lam + β * ℓ * (Real.exp (ℓ * w) - Real.exp (ℓ * (m - w)))

noncomputable def slD2 (ℓ m β w : ℝ) : ℝ :=
  β * ℓ ^ 2 * (Real.exp (ℓ * w) + Real.exp (ℓ * (m - w)))

lemma sl_e1 (ℓ w : ℝ) : HasDerivAt (fun w => Real.exp (ℓ * w)) (Real.exp (ℓ * w) * ℓ) w :=
  (((hasDerivAt_id' (x := w)).const_mul ℓ).exp).congr_deriv (by ring)

lemma sl_e2 (ℓ m w : ℝ) :
    HasDerivAt (fun w => Real.exp (ℓ * (m - w))) (-(Real.exp (ℓ * (m - w)) * ℓ)) w :=
  ((((hasDerivAt_id' (x := w)).const_sub m).const_mul ℓ).exp).congr_deriv (by ring)

lemma sl_phase_d1 (ℓ lam m β w : ℝ) : HasDerivAt (cgPhase ℓ lam m β) (slD1 ℓ lam m β w) w := by
  have h := ((((hasDerivAt_id' (x := w)).const_mul 2).sub_const m).const_mul lam).add
    (((sl_e1 ℓ w).add (sl_e2 ℓ m w)).const_mul β)
  exact h.congr_deriv (by unfold slD1; ring)

lemma sl_phase_d2 (ℓ lam m β w : ℝ) : HasDerivAt (slD1 ℓ lam m β) (slD2 ℓ m β w) w := by
  have h := (((sl_e1 ℓ w).sub (sl_e2 ℓ m w)).const_mul (β * ℓ)).const_add (2 * lam)
  exact h.congr_deriv (by unfold slD2; ring)

lemma continuous_slD2 (ℓ m β : ℝ) : Continuous (slD2 ℓ m β) := by
  unfold slD2; fun_prop

lemma sl_sgn {ℓ m β : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (hβ : β ≠ 0) :
    (∀ t ∈ Icc (-1 : ℝ) 1, |β| * ℓ ^ 2 / 2 ≤ slD2 ℓ m β t) ∨
      (∀ t ∈ Icc (-1 : ℝ) 1, slD2 ℓ m β t ≤ -(|β| * ℓ ^ 2 / 2)) := by
  have key : ∀ t ∈ Icc (-1 : ℝ) 1, 1 / 2 ≤ Real.exp (ℓ * t) + Real.exp (ℓ * (m - t)) := by
    intro t ht
    have h1 := (cg_exp_bounds hℓ.le hℓ1 (abs_le.mpr ⟨ht.1, ht.2⟩)).1
    have h2 := Real.exp_pos (ℓ * (m - t))
    linarith
  rcases lt_or_gt_of_ne hβ with h | h
  · right; intro t ht
    have hk := key t ht
    unfold slD2
    rw [abs_of_neg h]
    have : 0 ≤ -β * ℓ ^ 2 := by have := sq_nonneg ℓ; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hk this]
  · left; intro t ht
    have hk := key t ht
    unfold slD2
    rw [abs_of_pos h]
    have : 0 ≤ β * ℓ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hk this]

lemma sl_amp_bound : ∃ F' : ℝ, 0 ≤ F' ∧ ∀ m w : ℝ,
    |deriv (fun y => chirpBump y * chirpBump (m - y)) w| ≤ F' := by
  obtain ⟨B, hB0, hB⟩ := cg_bump_bound 1
  refine ⟨2 ^ 1 * B * B, by positivity, fun m w => ?_⟩
  have hb2 : ContDiff ℝ ∞ (fun y => chirpBump (m - y)) :=
    chirpBump.contDiff.comp (contDiff_const.sub contDiff_id)
  have h := cg_abs_iteratedDeriv_mul_le chirpBump.contDiff hb2 1 w (M := B) (K := B)
    (fun i hi => hB i hi w)
    (fun i hi => by
      rw [iteratedDeriv_comp_const_sub]
      simp only
      rw [smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact hB i hi _) hB0
  rwa [iteratedDeriv_one] at h

lemma sl_w_large : ∃ K : ℝ, 0 < K ∧ ∀ ℓ lam m β ν : ℝ, 0 < ℓ → ℓ ≤ 1 / 4 → 0 < ν → ν ≤ |β| →
    ‖∫ w, ((chirpBump w * chirpBump (m - w) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (cgPhase ℓ lam m β w : ℂ))‖ ≤ K / (ℓ * Real.sqrt ν) := by
  obtain ⟨F', hF'0, hF'⟩ := sl_amp_bound
  refine ⟨16 * (1 + 2 * F'), by positivity, ?_⟩
  intro ℓ lam m β ν hℓ hℓ1 hν hνβ
  have hβ0 : 0 < |β| := hν.trans_le hνβ
  have hμ : 0 < |β| * ℓ ^ 2 / 2 := by positivity
  have hcd : ContDiff ℝ ∞ (fun y => chirpBump y * chirpBump (m - y)) :=
    chirpBump.contDiff.mul (chirpBump.contDiff.comp (contDiff_const.sub contDiff_id))
  have h := vdc2 (Φ := cgPhase ℓ lam m β) (φ1 := slD1 ℓ lam m β) (φ2 := slD2 ℓ m β)
    (f := fun y => chirpBump y * chirpBump (m - y))
    (f' := deriv (fun y => chirpBump y * chirpBump (m - y)))
    (F := 1) (F' := F') (by norm_num : (-1 : ℝ) ≤ 1) hμ (sl_phase_d1 ℓ lam m β)
    (sl_phase_d2 ℓ lam m β) (continuous_slD2 ℓ m β) (sl_sgn hℓ hℓ1 (abs_pos.mp hβ0))
    (fun t => (hcd.differentiable (by simp) t).hasDerivAt) (hcd.continuous_deriv (by simp))
    (fun t _ => sl_amp_le_one m t) (fun t _ => hF' m t)
  rw [sl_integral_eq]
  refine h.trans ?_
  have hsν : 0 < Real.sqrt ν := Real.sqrt_pos.2 hν
  have hsμ : ℓ * Real.sqrt ν / 2 ≤ Real.sqrt (|β| * ℓ ^ 2 / 2) := by
    rw [show ℓ * Real.sqrt ν / 2 = Real.sqrt ((ℓ * Real.sqrt ν / 2) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    apply Real.sqrt_le_sqrt
    rw [div_pow, mul_pow, Real.sq_sqrt hν.le]
    nlinarith [sq_nonneg ℓ, mul_le_mul_of_nonneg_right hνβ (sq_nonneg ℓ)]
  rw [div_le_div_iff₀ (Real.sqrt_pos.2 hμ) (by positivity)]
  have : 0 ≤ 16 * (1 + 2 * F') := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hsμ this]

lemma sl_chirp_ne_zero {ℓ τ s : ℝ} (hℓ : 0 < ℓ) (h : chirp u₀ ℓ τ s ≠ 0) :
    u₀ * Real.exp (-ℓ) < s ∧ s < u₀ * Real.exp ℓ := by
  have hu := cg_u0_pos
  unfold chirp at h
  split_ifs at h with hs
  · have hb : chirpBump (Real.log (s / u₀) / ℓ) ≠ 0 := by
      intro h0; apply h; rw [h0]; simp
    have hlt : |Real.log (s / u₀) / ℓ| < 1 := cg_bump_ne_zero hb
    rw [abs_lt, lt_div_iff₀ hℓ, div_lt_iff₀ hℓ] at hlt
    have hsu : 0 < s / u₀ := div_pos hs hu
    have h1 := Real.exp_lt_exp.mpr (show -ℓ < Real.log (s / u₀) by linarith [hlt.1])
    have h2 := Real.exp_lt_exp.mpr (show Real.log (s / u₀) < ℓ by linarith [hlt.2])
    rw [Real.exp_log hsu, lt_div_iff₀ hu] at h1
    rw [Real.exp_log hsu, div_lt_iff₀ hu] at h2
    constructor <;> linarith
  · exact absurd rfl h

lemma sl_kernel_supp2 {ℓ τ x α r s : ℝ} (hℓ : 0 < ℓ) (hx : 0 < x)
    (h : Exc.geoKernel (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x r s ≠ 0) :
    x ^ 2 / u₀ ^ 2 * Real.exp (-ℓ) ^ 2 < 1 + s ^ 2 ∧
      1 + s ^ 2 < x ^ 2 / u₀ ^ 2 * Real.exp ℓ ^ 2 := by
  have hr : chirp u₀ ℓ τ r ≠ 0 := fun h0 => h (by simp [Exc.geoKernel, h0])
  have hρ : chirp u₀ ℓ τ (x ^ 2 / (r * (1 + s ^ 2))) ≠ 0 := fun h0 => h (by simp [Exc.geoKernel, h0])
  obtain ⟨r1, r2⟩ := sl_chirp_ne_zero hℓ hr
  obtain ⟨p1, p2⟩ := sl_chirp_ne_zero hℓ hρ
  have hu := cg_u0_pos
  have hQ : 0 < 1 + s ^ 2 := by positivity
  have hE := Real.exp_pos ℓ
  have hE' := Real.exp_pos (-ℓ)
  have hEE : Real.exp ℓ * Real.exp (-ℓ) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hr0 : 0 < r := lt_trans (by positivity) r1
  have hρ0 : 0 < x ^ 2 / (r * (1 + s ^ 2)) := by positivity
  have hx2 : x ^ 2 = r * (x ^ 2 / (r * (1 + s ^ 2))) * (1 + s ^ 2) := by field_simp
  have hup := mul_lt_mul'' r2 p2 hr0.le hρ0.le
  have hlo := mul_lt_mul'' r1 p1 (by positivity) (by positivity)
  constructor
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    have := mul_lt_mul_of_pos_right hup (show 0 < (1 + s ^ 2) * Real.exp (-ℓ) ^ 2 by positivity)
    calc x ^ 2 * Real.exp (-ℓ) ^ 2
        = r * (x ^ 2 / (r * (1 + s ^ 2))) * ((1 + s ^ 2) * Real.exp (-ℓ) ^ 2) := by
          rw [← mul_assoc, ← hx2]
      _ < u₀ * Real.exp ℓ * (u₀ * Real.exp ℓ) * ((1 + s ^ 2) * Real.exp (-ℓ) ^ 2) := this
      _ = (1 + s ^ 2) * u₀ ^ 2 * (Real.exp ℓ * Real.exp (-ℓ)) ^ 2 := by ring
      _ = (1 + s ^ 2) * u₀ ^ 2 := by rw [hEE]; ring
  · rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    have := mul_lt_mul_of_pos_right hlo (show 0 < (1 + s ^ 2) * Real.exp ℓ ^ 2 by positivity)
    calc (1 + s ^ 2) * u₀ ^ 2 = (1 + s ^ 2) * u₀ ^ 2 * (Real.exp ℓ * Real.exp (-ℓ)) ^ 2 := by
          rw [hEE]; ring
      _ = u₀ * Real.exp (-ℓ) * (u₀ * Real.exp (-ℓ)) * ((1 + s ^ 2) * Real.exp ℓ ^ 2) := by ring
      _ < r * (x ^ 2 / (r * (1 + s ^ 2))) * ((1 + s ^ 2) * Real.exp ℓ ^ 2) := this
      _ = x ^ 2 * Real.exp ℓ ^ 2 := by rw [← mul_assoc, ← hx2]

lemma sl_geo_small {τ ℓ x α : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (hx : 0 < x) (hx1 : x ≤ 1) :
    ‖Exc.geoProfile (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x‖ ≤ 8000 * ℓ / Real.sqrt x := by
  have hu := cg_u0_pos
  have hu' : u₀ = 1 / 1000 := rfl
  have hY0 : 0 ≤ 2 * x / u₀ := by positivity
  have hbound : ∀ s, ‖∫ r in Ioi (0 : ℝ), Exc.geoKernel (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x r s‖ ≤
      2 * ℓ ∧ (2 * x / u₀ < |s| →
        ∫ r in Ioi (0 : ℝ), Exc.geoKernel (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x r s = 0) := by
    intro s
    by_cases hz : ∀ r ∈ Ioi (0 : ℝ), Exc.geoKernel (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x r s = 0
    · rw [setIntegral_eq_zero_of_forall_eq_zero hz, norm_zero]
      exact ⟨by positivity, fun _ => rfl⟩
    push Not at hz
    obtain ⟨r, _, hr⟩ := hz
    obtain ⟨_, _, _, hs, _⟩ := cg_kernel_supp hℓ hℓ1 hx hr
    refine ⟨?_, fun h => absurd hs (not_le.2 h)⟩
    rw [cg_r_integral_eq hℓ hx s, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity)]
    have hQ : 1 ≤ Real.sqrt (1 + s ^ 2) := by
      rw [Real.le_sqrt zero_le_one (by positivity)]; nlinarith
    have h1 : ℓ / Real.sqrt (1 + s ^ 2) ≤ ℓ := div_le_self hℓ.le hQ
    calc _ ≤ ℓ * 2 := mul_le_mul h1 (sl_w_triv _ _ _ _) (norm_nonneg _) hℓ.le
      _ = 2 * ℓ := by ring
  unfold Exc.geoProfile
  rw [integral_integral_swap (cg_kernel_integrable hℓ hℓ1 hx),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-(2 * x / u₀)) (2 * x / u₀))
      (fun s hs => (hbound s).2 (cg_lt_abs_of_not_mem hs))]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (-(2 * x / u₀)) (2 * x / u₀))
    measure_Icc_lt_top (fun s _ => (hbound s).1)
  rw [Real.volume_real_Icc_of_le (by linarith)] at h
  refine h.trans ?_
  have hs := Real.sqrt_pos.2 hx
  have hs1 : Real.sqrt x ≤ 1 := by
    have := Real.sqrt_le_sqrt hx1; rwa [Real.sqrt_one] at this
  have hxs : x * Real.sqrt x ≤ 1 := by
    calc _ ≤ 1 * 1 := mul_le_mul hx1 hs1 hs.le zero_le_one
      _ = 1 := one_mul 1
  rw [le_div_iff₀ hs, hu']
  nlinarith [mul_le_mul_of_nonneg_left hxs (show (0 : ℝ) ≤ 8000 * ℓ by positivity)]

noncomputable def slA (ℓ x : ℝ) : ℝ := 1000000 * x ^ 2 * Real.exp (-ℓ) ^ 2 - 1

noncomputable def slB (ℓ x : ℝ) : ℝ := 1000000 * x ^ 2 * Real.exp ℓ ^ 2 - 1

lemma sl_AB {ℓ x : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (hx1 : 1 ≤ x) :
    250000 * x ^ 2 ≤ slA ℓ x ∧ slA ℓ x ≤ slB ℓ x ∧ slB ℓ x - slA ℓ x ≤ 28 * ℓ * slA ℓ x := by
  have hE'lo : 1 - ℓ ≤ Real.exp (-ℓ) := by linarith [Real.add_one_le_exp (-ℓ)]
  have hEhi : Real.exp ℓ ≤ 1 + 2 * ℓ := by
    have := (cg_exp_bounds (t := 1) hℓ.le hℓ1 (by norm_num)).2; rwa [mul_one] at this
  have hE2 : Real.exp ℓ ^ 2 ≤ (1 + 2 * ℓ) ^ 2 := pow_le_pow_left₀ (Real.exp_pos _).le hEhi 2
  have hE'2 : (1 - ℓ) ^ 2 ≤ Real.exp (-ℓ) ^ 2 := pow_le_pow_left₀ (by linarith) hE'lo 2
  have hEE : Real.exp (-ℓ) ^ 2 ≤ Real.exp ℓ ^ 2 :=
    pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.2 (by linarith)) 2
  have hdiff : Real.exp ℓ ^ 2 - Real.exp (-ℓ) ^ 2 ≤ 7 * ℓ := by nlinarith
  have hE'9 : 9 / 16 ≤ Real.exp (-ℓ) ^ 2 := by nlinarith
  have hx2 : 1 ≤ x ^ 2 := by nlinarith
  have hX0 : (0 : ℝ) ≤ 1000000 * x ^ 2 := by positivity
  have hAx : 250000 * x ^ 2 ≤ slA ℓ x := by
    unfold slA; nlinarith [mul_le_mul_of_nonneg_left hE'9 hX0]
  refine ⟨hAx, ?_, ?_⟩
  · unfold slA slB; nlinarith [mul_le_mul_of_nonneg_left hEE hX0]
  · have h1 : slB ℓ x - slA ℓ x = 1000000 * x ^ 2 * (Real.exp ℓ ^ 2 - Real.exp (-ℓ) ^ 2) := by
      unfold slA slB; ring
    rw [h1]
    nlinarith [mul_le_mul_of_nonneg_left hdiff hX0,
      mul_le_mul_of_nonneg_left hAx (show (0 : ℝ) ≤ 28 * ℓ by positivity)]

lemma sl_ba {ℓ x : ℝ} (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (hx1 : 1 ≤ x) :
    0 < Real.sqrt (slA ℓ x) ∧ Real.sqrt (slA ℓ x) ≤ Real.sqrt (slB ℓ x) ∧
      Real.sqrt (slB ℓ x) - Real.sqrt (slA ℓ x) ≤ 28 * ℓ * Real.sqrt (slA ℓ x) := by
  obtain ⟨hAx, hAB, hBA⟩ := sl_AB hℓ hℓ1 hx1
  have hA0 : 0 < slA ℓ x := by nlinarith
  have ha0 : 0 < Real.sqrt (slA ℓ x) := Real.sqrt_pos.2 hA0
  have hab : Real.sqrt (slA ℓ x) ≤ Real.sqrt (slB ℓ x) := Real.sqrt_le_sqrt hAB
  refine ⟨ha0, hab, ?_⟩
  have ha2 := Real.sq_sqrt hA0.le
  have hb2 := Real.sq_sqrt (hA0.le.trans hAB)
  set a := Real.sqrt (slA ℓ x)
  set b := Real.sqrt (slB ℓ x)
  have h1 : (b - a) * a ≤ (28 * ℓ * a) * a := by
    nlinarith [mul_nonneg (sub_nonneg.2 hab) (ha0.le.trans hab)]
  exact le_of_mul_le_mul_right h1 ha0

lemma sl_slice_large {τ ℓ x α K : ℝ}
    (hK : ∀ ℓ lam m β ν : ℝ, 0 < ℓ → ℓ ≤ 1 / 4 → 0 < ν → ν ≤ |β| →
      ‖∫ w, ((chirpBump w * chirpBump (m - w) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (cgPhase ℓ lam m β w : ℂ))‖ ≤ K / (ℓ * Real.sqrt ν))
    (hK0 : 0 < K) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (hα : α = 1 ∨ α = -1) (hx1 : 1 ≤ x) (s : ℝ) :
    ‖∫ r in Ioi (0 : ℝ), Exc.geoKernel (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x r s‖ ≤
      K / (Real.sqrt (slA ℓ x) * (Real.sqrt x / 15)) ∧
    (s ∉ Icc (-Real.sqrt (slB ℓ x)) (-Real.sqrt (slA ℓ x)) ∪
        Icc (Real.sqrt (slA ℓ x)) (Real.sqrt (slB ℓ x)) →
      ∫ r in Ioi (0 : ℝ), Exc.geoKernel (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x r s = 0) := by
  have hx : 0 < x := by linarith
  have hu := cg_u0_pos
  have hu' : u₀ = 1 / 1000 := rfl
  have hsqx := Real.sqrt_pos.2 hx
  obtain ⟨hAx, -, -⟩ := sl_AB hℓ hℓ1 hx1
  obtain ⟨ha0, -, -⟩ := sl_ba hℓ hℓ1 hx1
  by_cases hz : ∀ r ∈ Ioi (0 : ℝ), Exc.geoKernel (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x r s = 0
  · rw [setIntegral_eq_zero_of_forall_eq_zero hz, norm_zero]
    exact ⟨by positivity, fun _ => rfl⟩
  push Not at hz
  obtain ⟨r, _, hr⟩ := hz
  obtain ⟨hs1, hs2⟩ := sl_kernel_supp2 hℓ hx hr
  have hXv : x ^ 2 / u₀ ^ 2 = 1000000 * x ^ 2 := by rw [hu']; ring
  rw [hXv] at hs1 hs2
  have hAs : slA ℓ x ≤ s ^ 2 := by unfold slA; linarith
  have hBs : s ^ 2 ≤ slB ℓ x := by unfold slB; linarith
  have has : Real.sqrt (slA ℓ x) ≤ |s| := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hAs
  have hbs : |s| ≤ Real.sqrt (slB ℓ x) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hBs
  have hsS : s ∈ Icc (-Real.sqrt (slB ℓ x)) (-Real.sqrt (slA ℓ x)) ∪
      Icc (Real.sqrt (slA ℓ x)) (Real.sqrt (slB ℓ x)) := by
    rcases le_or_gt 0 s with h | h
    · rw [abs_of_nonneg h] at has hbs; exact Or.inr ⟨has, hbs⟩
    · rw [abs_of_neg h] at has hbs; exact Or.inl ⟨by linarith, by linarith⟩
  refine ⟨?_, fun h => absurd hsS h⟩
  rw [cg_r_integral_eq hℓ hx s, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]
  have hxs : x ≤ |s| := by
    have : x ^ 2 ≤ s ^ 2 := by linarith [sq_nonneg x]
    rw [← Real.sqrt_sq hx.le, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt this
  have hαabs : |α| = 1 := by rcases hα with rfl | rfl <;> simp
  have hβ : x / 225 ≤ |2 * Real.pi * α * s * u₀| := by
    rw [abs_mul, abs_mul, abs_mul, hαabs, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      abs_of_pos hu, hu']
    have hp : 3 * |s| ≤ Real.pi * |s| := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg s)
    linarith
  have hW := hK ℓ (τ * ℓ) (Real.log (x ^ 2 / (u₀ ^ 2 * (1 + s ^ 2))) / ℓ)
    (2 * Real.pi * α * s * u₀) (x / 225) hℓ hℓ1 (by positivity) hβ
  have hsx : Real.sqrt (x / 225) = Real.sqrt x / 15 := by
    rw [Real.sqrt_div' x (by norm_num : (0 : ℝ) ≤ 225), show (225 : ℝ) = 15 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hsx] at hW
  have hsq : Real.sqrt (slA ℓ x) ≤ Real.sqrt (1 + s ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have h1 : ℓ / Real.sqrt (1 + s ^ 2) ≤ ℓ / Real.sqrt (slA ℓ x) :=
    div_le_div_of_nonneg_left hℓ.le ha0 hsq
  calc _ ≤ ℓ / Real.sqrt (slA ℓ x) * (K / (ℓ * (Real.sqrt x / 15))) :=
        mul_le_mul h1 hW (norm_nonneg _) (div_nonneg hℓ.le ha0.le)
    _ = K / (Real.sqrt (slA ℓ x) * (Real.sqrt x / 15)) := by field_simp

lemma sl_geo_large {τ ℓ x α K : ℝ} (hK0 : 0 < K)
    (hK : ∀ ℓ lam m β ν : ℝ, 0 < ℓ → ℓ ≤ 1 / 4 → 0 < ν → ν ≤ |β| →
      ‖∫ w, ((chirpBump w * chirpBump (m - w) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (cgPhase ℓ lam m β w : ℂ))‖ ≤ K / (ℓ * Real.sqrt ν))
    (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 4) (hα : α = 1 ∨ α = -1) (hx1 : 1 ≤ x) :
    ‖Exc.geoProfile (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x‖ ≤ 840 * K * ℓ / Real.sqrt x := by
  have hx : 0 < x := by linarith
  have hsqx := Real.sqrt_pos.2 hx
  obtain ⟨ha0, hab, hba⟩ := sl_ba hℓ hℓ1 hx1
  set a := Real.sqrt (slA ℓ x)
  set b := Real.sqrt (slB ℓ x)
  have hbound := sl_slice_large (τ := τ) (α := α) hK hK0 hℓ hℓ1 hα hx1
  have hD0 : 0 ≤ K / (a * (Real.sqrt x / 15)) := by positivity
  have hSfin : volume (Icc (-b) (-a) ∪ Icc a b) < ⊤ :=
    measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top
  have hvol : volume.real (Icc (-b) (-a) ∪ Icc a b) ≤ 2 * (b - a) := by
    refine (measureReal_union_le (μ := volume) _ _).trans ?_
    rw [Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le hab]
    linarith
  unfold Exc.geoProfile
  rw [integral_integral_swap (cg_kernel_integrable hℓ hℓ1 hx),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc (-b) (-a) ∪ Icc a b)
      (fun s hs => (hbound s).2 hs)]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) hSfin (fun s _ => (hbound s).1)
  refine h.trans ?_
  calc K / (a * (Real.sqrt x / 15)) * volume.real (Icc (-b) (-a) ∪ Icc a b)
      ≤ K / (a * (Real.sqrt x / 15)) * (2 * (28 * ℓ * a)) := by
        apply mul_le_mul_of_nonneg_left _ hD0; linarith
    _ = 840 * K * ℓ / Real.sqrt x := by field_simp; ring

theorem chirpGeo_large : ∃ C : ℝ, 0 < C ∧ ∀ (τ ℓ x α : ℝ), 1 ≤ τ → 0 < ℓ → ℓ ≤ 1 / 4 →
    (α = 1 ∨ α = -1) → 0 < x →
    ‖Exc.geoProfile (chirp u₀ ℓ τ) (chirp u₀ ℓ τ) α α x‖ ≤ C * ℓ / Real.sqrt x := by
  obtain ⟨K, hK0, hK⟩ := sl_w_large
  refine ⟨8000 + 840 * K, by positivity, ?_⟩
  intro τ ℓ x α _ hℓ hℓ1 hα hx
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  rcases le_or_gt x 1 with hx1 | hx1
  · refine (sl_geo_small hℓ hℓ1 hx hx1).trans ?_
    apply div_le_div_of_nonneg_right _ hs.le
    nlinarith
  · refine (sl_geo_large hK0 hK hℓ hℓ1 hα hx1.le).trans ?_
    apply div_le_div_of_nonneg_right _ hs.le
    nlinarith

end BlueMod.FI.Sieve
end

-- Source: Conjectures/Goldbach/BlueKloostermanModulation/FixedIndex/ChainMellinProof.lean (this project)
section
open MeasureTheory Set Filter Topology
open scoped FourierTransform

namespace BlueMod.FI

namespace ChainMellinProof

open BlueMod.Exc.LeafMellin (Fw Pw Ew fourier_core exists_bound_iteratedDeriv
  norm_iteratedDeriv_mul_le' norm_iteratedDeriv_cexp_mul_real)

section Tests

open scoped ContDiff

noncomputable def bump : ContDiffBump (0 : ℝ) where
  rIn := Real.log 3
  rOut := Real.log 4
  rIn_pos := Real.log_pos (by norm_num)
  rIn_lt_rOut := Real.log_lt_log (by norm_num) (by norm_num)

noncomputable def chi (u : ℝ) : ℂ := ((bump u : ℝ) : ℂ)

lemma chi_contDiff : ContDiff ℝ ∞ chi := Complex.ofRealCLM.contDiff.comp bump.contDiff

lemma chi_hasCompactSupport : HasCompactSupport chi :=
  bump.hasCompactSupport.comp_left Complex.ofReal_zero

lemma chi_eq_one {u : ℝ} (hu : |u| ≤ Real.log 3) : chi u = 1 := by
  have : bump u = 1 := by
    apply bump.one_of_mem_closedBall
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hu
  simp [chi, this]

lemma chi_eq_zero {u : ℝ} (hu : Real.log 4 ≤ |u|) : chi u = 0 := by
  have : bump u = 0 := by
    rw [← Function.notMem_support, bump.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
    exact hu
  simp [chi, this]

noncomputable def gt (t u : ℝ) : ℂ := chi u * Complex.exp ((t : ℂ) * Complex.I * (u : ℂ))

lemma exp_contDiff (t : ℝ) : ContDiff ℝ ∞ (fun u : ℝ => Complex.exp ((t : ℂ) * Complex.I * (u : ℂ))) :=
  Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

lemma gt_contDiff (t : ℝ) : ContDiff ℝ ∞ (gt t) := chi_contDiff.mul (exp_contDiff t)

lemma gt_eq_zero (t : ℝ) {u : ℝ} (hu : Real.log 4 ≤ |u|) : gt t u = 0 := by
  simp [gt, chi_eq_zero hu]

noncomputable def phi (y0 t x : ℝ) : ℂ := if 0 < x then gt t (Real.log (x / y0)) else 0

lemma phi_ne_zero {y0 : ℝ} (hy0 : 0 < y0) {t x : ℝ} (h : phi y0 t x ≠ 0) :
    0 < x ∧ y0 / 4 < x ∧ x < 4 * y0 := by
  unfold phi at h
  by_cases hx : 0 < x
  · rw [ite_eq_left hx] at h
    have hl : |Real.log (x / y0)| < Real.log 4 := by
      by_contra hc; exact h (gt_eq_zero t (not_lt.1 hc))
    rw [abs_lt] at hl
    have hxy : 0 < x / y0 := div_pos hx hy0
    refine ⟨hx, ?_, ?_⟩
    · have h1 : Real.log (1 / 4) < Real.log (x / y0) := by
        rw [one_div, Real.log_inv]; linarith [hl.1]
      have h2 := (Real.log_lt_log_iff (by norm_num) hxy).1 h1
      rw [lt_div_iff₀ hy0] at h2; linarith
    · have h2 := (Real.log_lt_log_iff hxy (by norm_num)).1 hl.2
      rw [div_lt_iff₀ hy0] at h2; linarith
  · rw [ite_eq_right hx] at h
    exact absurd rfl h

lemma phi_eq_zero_of_lt {y0 : ℝ} (hy0 : 0 < y0) (t : ℝ) {x : ℝ} (hx : x < y0 / 4) :
    phi y0 t x = 0 := by
  by_contra h
  exact absurd (phi_ne_zero hy0 h).2.1 (not_lt.2 hx.le)

lemma phi_of_pos (y0 t : ℝ) {x : ℝ} (hx : 0 < x) : phi y0 t x = gt t (Real.log (x / y0)) := by
  unfold phi; rw [ite_eq_left hx]

lemma phi_contDiff {y0 : ℝ} (hy0 : 0 < y0) (t : ℝ) : ContDiff ℝ ∞ (phi y0 t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 0 < x
  · have hev : (fun y => gt t (Real.log (y / y0))) =ᶠ[𝓝 x] phi y0 t := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [phi_of_pos y0 t hy]
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev.symm
    have h1 : ContDiffAt ℝ ∞ (fun y : ℝ => y / y0) x := contDiffAt_id.div_const y0
    have h2 : ContDiffAt ℝ ∞ Real.log (x / y0) := Real.contDiffAt_log.2 (div_pos hx hy0).ne'
    have h3 : ContDiffAt ℝ ∞ (fun y : ℝ => Real.log (y / y0)) x :=
      ContDiffAt.comp (g := Real.log) (f := fun y : ℝ => y / y0) x h2 h1
    exact (gt_contDiff t).contDiffAt.comp x h3
  · have hev : phi y0 t =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds (show x < y0 / 4 by linarith [not_lt.1 hx])] with y hy
      exact phi_eq_zero_of_lt hy0 t hy
    exact contDiffAt_const.congr_of_eventuallyEq hev

lemma euler_phi {y0 : ℝ} (hy0 : 0 < y0) (t : ℝ) (a : ℕ) :
    euler a (phi y0 t) =
      fun x => if 0 < x then iteratedDeriv a (gt t) (Real.log (x / y0)) else 0 := by
  induction a with
  | zero => funext x; simp [euler, phi]
  | succ a ih =>
    funext x
    simp only [euler]
    rw [ih]
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have hev : (fun y => if 0 < y then iteratedDeriv a (gt t) (Real.log (y / y0)) else 0)
          =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds hx] with y hy
        rw [ite_eq_right (not_lt.2 (show y < 0 from hy).le)]
      rw [hev.deriv_eq, ite_eq_right (not_lt.2 hx.le)]
      simp
    · subst hx; simp
    · have hev : (fun y => if 0 < y then iteratedDeriv a (gt t) (Real.log (y / y0)) else 0)
          =ᶠ[𝓝 x] fun y => iteratedDeriv a (gt t) (Real.log (y / y0)) := by
        filter_upwards [Ioi_mem_nhds hx] with y hy
        rw [ite_eq_left (show 0 < y from hy)]
      rw [hev.deriv_eq, ite_eq_left hx]
      have hG : HasDerivAt (iteratedDeriv a (gt t))
          (iteratedDeriv (a + 1) (gt t) (Real.log (x / y0))) (Real.log (x / y0)) := by
        rw [iteratedDeriv_succ]
        exact (((gt_contDiff t).differentiable_iteratedDeriv a
          (by exact_mod_cast WithTop.coe_lt_top _)) _).hasDerivAt
      have hL : HasDerivAt (fun y : ℝ => Real.log (y / y0)) ((x / y0)⁻¹ * (1 / y0)) x := by
        have h1 : HasDerivAt (fun y : ℝ => y / y0) (1 / y0) x := by
          simpa using (hasDerivAt_id x).div_const y0
        exact (Real.hasDerivAt_log (div_pos hx hy0).ne').comp x h1
      have hd := hG.scomp x hL
      rw [show (fun y : ℝ => iteratedDeriv a (gt t) (Real.log (y / y0))) =
        iteratedDeriv a (gt t) ∘ fun y : ℝ => Real.log (y / y0) from rfl, hd.deriv]
      have hxx : (x / y0)⁻¹ * (1 / y0) = x⁻¹ := by field_simp
      rw [hxx, Complex.real_smul, ← mul_assoc]
      have : (x : ℂ) * ((x⁻¹ : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_inv]; exact mul_inv_cancel₀ (by exact_mod_cast hx.ne')
      rw [this, one_mul]

lemma gt_deriv_bound {A : ℝ} (hA : ∀ i ≤ 6, ∀ u, ‖iteratedDeriv i chi u‖ ≤ A) (t u : ℝ) {a : ℕ}
    (ha : a ≤ 6) : ‖iteratedDeriv a (gt t) u‖ ≤ 2 ^ 6 * A * (1 + |t|) ^ 6 := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by norm_num) u)
  have hcre : ((t : ℂ) * Complex.I).re = 0 := by simp
  have hcn : ‖(t : ℂ) * Complex.I‖ = |t| := by simp
  have ht1 : (1 : ℝ) ≤ 1 + |t| := by have := abs_nonneg t; linarith
  have h := norm_iteratedDeriv_mul_le' chi_contDiff (exp_contDiff t) a u
    (A := A) (B := (1 + |t|) ^ 6) (fun i hi => hA i (hi.trans ha) u)
    (fun i hi => by
      rw [norm_iteratedDeriv_cexp_mul_real _ hcre, hcn]
      calc |t| ^ i ≤ (1 + |t|) ^ i := pow_le_pow_left₀ (abs_nonneg t) (by linarith) i
        _ ≤ (1 + |t|) ^ 6 := pow_le_pow_right₀ ht1 (hi.trans ha))
  refine h.trans ?_
  have h2 : (2 : ℝ) ^ a ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) ha
  have h3 : 0 ≤ A * (1 + |t|) ^ 6 := by positivity
  calc (2 : ℝ) ^ a * A * (1 + |t|) ^ 6 = 2 ^ a * (A * (1 + |t|) ^ 6) := by ring
    _ ≤ 2 ^ 6 * (A * (1 + |t|) ^ 6) := mul_le_mul_of_nonneg_right h2 h3
    _ = 2 ^ 6 * A * (1 + |t|) ^ 6 := by ring

lemma testClass_phi {y0 : ℝ} (hy0 : 0 < y0) {A : ℝ}
    (hA : ∀ i ≤ 6, ∀ u, ‖iteratedDeriv i chi u‖ ≤ A) (t : ℝ) {K : ℝ} (hK : 2 ^ 6 * A ≤ K) :
    TestClass y0 4 (K * (1 + |t|) ^ 6) (phi y0 t) := by
  refine ⟨phi_contDiff hy0 t, ?_, ?_⟩
  · intro x hx
    have := phi_ne_zero hy0 hx
    exact ⟨this.2.1.le, this.2.2.le⟩
  · intro a ha x
    rw [euler_phi hy0 t a]
    have hle : 2 ^ 6 * A * (1 + |t|) ^ 6 ≤ K * (1 + |t|) ^ 6 :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    dsimp only
    by_cases hx : 0 < x
    · rw [ite_eq_left hx]; exact (gt_deriv_bound hA t _ ha).trans hle
    · rw [ite_eq_right hx, norm_zero]
      have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by norm_num) 0)
      exact (by positivity : (0 : ℝ) ≤ 2 ^ 6 * A * (1 + |t|) ^ 6).trans hle

end Tests

lemma Jd_bounds {J : ℝ} (hJ : 0 < J) {j : ℕ} (hj : j ∈ Jd J) :
    0 < j ∧ 1 ≤ Real.sqrt ((j : ℝ) / J) ∧ Real.sqrt ((j : ℝ) / J) ≤ 3 / 2 := by
  rw [Jd, Finset.mem_Ioc] at hj
  have h1 : J < j := by
    have := Nat.lt_floor_add_one J
    have h2 : ((⌊J⌋₊ + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hj.1
    push_cast at h2; linarith
  have h2 : (j : ℝ) ≤ 2 * J := (Nat.cast_le.2 hj.2).trans (Nat.floor_le (by positivity))
  have hj0 : (0 : ℝ) < j := hJ.trans h1
  refine ⟨by exact_mod_cast hj0, ?_, ?_⟩
  · rw [Real.one_le_sqrt, one_le_div hJ]; exact h1.le
  · rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ hJ]; nlinarith

lemma xarg_pos {R m j c : ℕ} (hR : 0 < R) (hm : 0 < m) (hj : 0 < j) (hc : 0 < c) :
    0 < xarg R m j c := by
  unfold xarg
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hmj : 0 < (m : ℝ) * j := mul_pos hm' hj'
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h1 := Real.sqrt_pos.2 hmj
  have h2 := Real.sqrt_pos.2 hR'
  have := Real.pi_pos
  positivity

lemma x0_pos {R m : ℕ} {H J : ℝ} (hR : 0 < R) (hm : 0 < m) (hH : 0 < H) (hJ : 0 < J) :
    0 < x0 R m H J := by
  unfold x0
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hmJ : 0 < (m : ℝ) * J := mul_pos hm' hJ
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 := Real.sqrt_pos.2 hmJ
  have h2 := Real.sqrt_pos.2 hR'
  have := Real.pi_pos
  positivity

lemma ratio_eq {R m j c : ℕ} {H J : ℝ} (hR : 0 < R) (hm : 0 < m) (hH : 0 < H) (hJ : 0 < J)
    (hj : 0 < j) (hc : 0 < c) :
    xarg R m j c / x0 R m H J = Real.sqrt ((j : ℝ) / J) / ((c : ℝ) / H) := by
  unfold xarg x0
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [Real.sqrt_mul hm'.le, Real.sqrt_mul hm'.le, Real.sqrt_div' _ hJ.le]
  have h1 := Real.sqrt_pos.2 hm'
  have h2 := Real.sqrt_pos.2 hR'
  have h3 := Real.sqrt_pos.2 hJ
  have h4 := Real.sqrt_pos.2 hj'
  have := Real.pi_pos
  field_simp

lemma log_ratio {R m j c : ℕ} {H J : ℝ} (hR : 0 < R) (hm : 0 < m) (hH : 0 < H) (hJ : 0 < J)
    (hj : 0 < j) (hc : 0 < c) :
    Real.log (xarg R m j c / x0 R m H J) = Real.log ((j : ℝ) / J) / 2 - Real.log ((c : ℝ) / H) := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [ratio_eq hR hm hH hJ hj hc, Real.log_div (Real.sqrt_pos.2 (div_pos hj' hJ)).ne'
    (div_pos hc' hH).ne', Real.log_sqrt (div_pos hj' hJ).le]

lemma integrable_char_smul {f : ℝ → ℂ} (hf : Integrable f) (v : ℝ) :
    Integrable (fun ξ : ℝ => 𝐞 (ξ * v) • f ξ) := by
  have c : Continuous fun ξ : ℝ => 𝐞 (ξ * v) :=
    Real.continuous_fourierChar.comp (continuous_id.mul continuous_const)
  simp_rw [← integrable_norm_iff (c.aestronglyMeasurable.fun_smul hf.1), Circle.norm_smul]
  exact hf.norm

lemma phase_combine (a L v ξ : ℝ) (ha : 0 < a) (hL : L = Real.log a / 2 - v) :
    ((a : ℂ) ^ (-((-(2 * Real.pi * ξ) : ℝ) : ℂ) * Complex.I / 2)) *
      Complex.exp (((-(2 * Real.pi * ξ) : ℝ) : ℂ) * Complex.I * (L : ℂ)) =
      Complex.exp (((2 * Real.pi * (ξ * v) : ℝ) : ℂ) * Complex.I) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'), ← Complex.ofReal_log ha.le,
    ← Complex.exp_add]
  congr 1
  rw [hL]
  push_cast
  ring

noncomputable def term (ω : ℝ → ℂ) (τ : ℝ) (s : ℤ) (R m : ℕ) (H J : ℝ) (γ : ℕ → ℂ) (j c : ℕ)
    (ξ : ℝ) : ℂ :=
  𝓕 (Fw ω τ) ξ * (twist γ J (-(2 * Real.pi * ξ)) j *
    (if c ≠ 0 ∧ c.Coprime R then klR R m (s * j) c * ((1 / ((c : ℝ) * Real.sqrt R) : ℝ) : ℂ) *
      phi (x0 R m H J) (-(2 * Real.pi * ξ)) (xarg R m j c) else 0))

noncomputable def bterm (ω : ℝ → ℂ) (τ : ℝ) (s : ℤ) (R m : ℕ) (H : ℝ) (γ : ℕ → ℂ) (j c : ℕ) : ℂ :=
  if c ≠ 0 ∧ c.Coprime R then
    γ j * (ω ((c : ℝ) / H) * phase (τ * ((c : ℝ) / H)) * klR R m (s * j) c) else 0

lemma chi_mul_omega {ω : ℝ → ℂ} (hω : GoodWeight ω) {R m j c : ℕ} {H J : ℝ} (hR : 0 < R)
    (hm : 0 < m) (hH : 0 < H) (hJ : 0 < J) (hj : j ∈ Jd J) (hc : 0 < c) :
    chi (Real.log (xarg R m j c / x0 R m H J)) * ω ((c : ℝ) / H) = ω ((c : ℝ) / H) := by
  by_cases hw : ω ((c : ℝ) / H) = 0
  · rw [hw, mul_zero]
  obtain ⟨hj0, hs1, hs2⟩ := Jd_bounds hJ hj
  have hmem := hω.2 (Function.mem_support.2 hw)
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hcH : 0 < (c : ℝ) / H := div_pos hc' hH
  have hr := ratio_eq hR hm hH hJ hj0 hc
  set r := xarg R m j c / x0 R m H J with hrdef
  have hr0 : 0 < r := by rw [hr]; exact div_pos (by linarith) hcH
  have hr3 : r ≤ 3 := by rw [hr, div_le_iff₀ hcH]; linarith [hmem.1]
  have hr13 : 1 / 3 ≤ r := by rw [hr, le_div_iff₀ hcH]; linarith [hmem.2]
  have hlog : |Real.log r| ≤ Real.log 3 := by
    rw [abs_le]
    constructor
    · have := Real.log_le_log (by norm_num) hr13
      rw [one_div, Real.log_inv] at this; linarith
    · exact Real.log_le_log hr0 hr3
  rw [chi_eq_one hlog, one_mul]

lemma term_integral {ω : ℝ → ℂ} (hω : GoodWeight ω) {τ : ℝ} (hFI : Integrable (𝓕 (Fw ω τ)))
    (hinv : ∀ v : ℝ, ∫ ξ : ℝ, 𝐞 (ξ * v) • 𝓕 (Fw ω τ) ξ = Fw ω τ v) (s : ℤ) {R m : ℕ} {H J : ℝ}
    (γ : ℕ → ℂ) (hR : 0 < R) (hm : 0 < m) (hH : 0 < H) (hJ : 0 < J) {j : ℕ} (hj : j ∈ Jd J)
    (c : ℕ) :
    Integrable (term ω τ s R m H J γ j c) ∧
      ((H * Real.sqrt R : ℝ) : ℂ) * ∫ ξ, term ω τ s R m H J γ j c ξ = bterm ω τ s R m H γ j c := by
  by_cases hc : c ≠ 0 ∧ c.Coprime R
  · obtain ⟨hj0, -, -⟩ := Jd_bounds hJ hj
    have hc0 : 0 < c := Nat.pos_of_ne_zero hc.1
    have hc' : (0 : ℝ) < c := by exact_mod_cast hc0
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj0
    set A : ℂ := γ j * klR R m (s * j) c * ((1 / ((c : ℝ) * Real.sqrt R) : ℝ) : ℂ) *
      chi (Real.log (xarg R m j c / x0 R m H J)) with hA
    have key : term ω τ s R m H J γ j c =
        fun ξ => A * (𝐞 (ξ * Real.log ((c : ℝ) / H)) • 𝓕 (Fw ω τ) ξ) := by
      funext ξ
      have hpc := phase_combine ((j : ℝ) / J) (Real.log (xarg R m j c / x0 R m H J))
        (Real.log ((c : ℝ) / H)) ξ (div_pos hj' hJ) (log_ratio hR hm hH hJ hj0 hc0)
      simp only [term, ite_eq_left hc]
      rw [phi_of_pos _ _ (xarg_pos hR hm hj0 hc0), gt, twist, Circle.smul_def,
        Real.fourierChar_apply, smul_eq_mul, ← hpc, hA]
      ring
    have hI : Integrable (term ω τ s R m H J γ j c) := by
      rw [key]; exact (integrable_char_smul hFI _).const_mul A
    refine ⟨hI, ?_⟩
    rw [key, integral_const_mul, hinv]
    unfold Fw Pw Ew bterm
    rw [ite_eq_left hc, Real.exp_log (div_pos hc' hH)]
    have hR' : (0 : ℝ) < R := by exact_mod_cast hR
    have hsR := Real.sqrt_pos.2 hR'
    have h1 : ((H * Real.sqrt R : ℝ) : ℂ) * ((1 / ((c : ℝ) * Real.sqrt R) : ℝ) : ℂ) *
        (((c : ℝ) / H : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
      rw [show H * Real.sqrt R * (1 / ((c : ℝ) * Real.sqrt R)) * ((c : ℝ) / H) = 1 by
        field_simp]
      simp
    have h2 := chi_mul_omega hω hR hm hH hJ hj hc0
    rw [hA]
    calc ((H * Real.sqrt R : ℝ) : ℂ) * (γ j * klR R m (s * j) c *
          ((1 / ((c : ℝ) * Real.sqrt R) : ℝ) : ℂ) * chi (Real.log (xarg R m j c / x0 R m H J)) *
          ((((c : ℝ) / H : ℝ) : ℂ) * ω ((c : ℝ) / H) * phase (τ * ((c : ℝ) / H))))
        = (((H * Real.sqrt R : ℝ) : ℂ) * ((1 / ((c : ℝ) * Real.sqrt R) : ℝ) : ℂ) *
            (((c : ℝ) / H : ℝ) : ℂ)) * γ j * klR R m (s * j) c *
            (chi (Real.log (xarg R m j c / x0 R m H J)) * ω ((c : ℝ) / H)) *
            phase (τ * ((c : ℝ) / H)) := by ring
      _ = γ j * (ω ((c : ℝ) / H) * phase (τ * ((c : ℝ) / H)) * klR R m (s * j) c) := by
          rw [h1, h2]; ring
  · have hz : term ω τ s R m H J γ j c = fun _ => 0 := by
      funext ξ; simp only [term, ite_eq_right hc, mul_zero]
    refine ⟨by rw [hz]; exact integrable_zero _ _ _, ?_⟩
    rw [hz, integral_zero, mul_zero, bterm, ite_eq_right hc]

lemma geoJ_eq_sum {R m : ℕ} {H J : ℝ} (hR : 0 < R) (hm : 0 < m) (hH : 0 < H) (hJ : 0 < J)
    (s : ℤ) {j : ℕ} (hj : j ∈ Jd J) (t : ℝ) {N : ℕ} (hN : 6 * H < N) :
    geoJ s R m j (phi (x0 R m H J) t) = ∑ c ∈ Finset.range N,
      (if c ≠ 0 ∧ c.Coprime R then klR R m (s * j) c * ((1 / ((c : ℝ) * Real.sqrt R) : ℝ) : ℂ) *
        phi (x0 R m H J) t (xarg R m j c) else 0) := by
  unfold geoJ
  apply tsum_eq_sum
  intro c hc
  rw [Finset.mem_range, not_lt] at hc
  by_cases h : c ≠ 0 ∧ c.Coprime R
  · rw [ite_eq_left h]
    obtain ⟨hj0, -, hs2⟩ := Jd_bounds hJ hj
    have hc0 : 0 < c := Nat.pos_of_ne_zero h.1
    have hc' : (6 * H : ℝ) < c := hN.trans_le (by exact_mod_cast hc)
    have hy0 := x0_pos hR hm hH hJ
    have hcH : 6 < (c : ℝ) / H := by rw [lt_div_iff₀ hH]; linarith
    have hr := ratio_eq (H := H) (J := J) hR hm hH hJ hj0 hc0
    have hlt : xarg R m j c / x0 R m H J < 1 / 4 := by
      rw [hr, div_lt_iff₀ (by linarith)]; linarith
    rw [div_lt_iff₀ hy0] at hlt
    rw [phi_eq_zero_of_lt hy0 t (by linarith), mul_zero]
  · rw [ite_eq_right h]

lemma sum_bterm {ω : ℝ → ℂ} (hω : GoodWeight ω) (τ : ℝ) (s : ℤ) (R m : ℕ) {H : ℝ} (hH : 0 < H)
    (γ : ℕ → ℂ) (j : ℕ) {N : ℕ} (hN : ⌈(5 / 2 : ℝ) * H⌉₊ + 1 ≤ N) :
    ∑ c ∈ Finset.range N, bterm ω τ s R m H γ j c = γ j * inner ω R m H τ s j := by
  unfold inner
  rw [Finset.mul_sum]
  rw [← Finset.sum_subset (Finset.range_subset_range.2 hN) ?_]
  · rw [Finset.sum_range_succ']
    have h0 : bterm ω τ s R m H γ j 0 = 0 := by
      rw [bterm, ite_eq_right (by simp)]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hcop : (i + 1).Coprime R
    · rw [bterm, ite_eq_left ⟨Nat.succ_ne_zero i, hcop⟩, ite_eq_left hcop]
      have hk : klR R m (s * j) (i + 1) = S (i + 1) (m : ZMod (i + 1))
          ((s : ZMod (i + 1)) * (j : ZMod (i + 1)) * (R : ZMod (i + 1))⁻¹) := by
        unfold klR
        rw [dite_eq_right (Nat.succ_ne_zero i)]
        push_cast
        rfl
      rw [hk]
    · rw [bterm, ite_eq_right (fun h => hcop h.2), ite_eq_right hcop, mul_zero]
  · intro c _ hc
    rw [Finset.mem_range, not_lt] at hc
    have hc' : ((⌈(5 / 2 : ℝ) * H⌉₊ + 1 : ℕ) : ℝ) ≤ c := by exact_mod_cast hc
    push_cast at hc'
    have hceil := Nat.le_ceil ((5 / 2 : ℝ) * H)
    have hcH : 5 / 2 < (c : ℝ) / H := by rw [lt_div_iff₀ hH]; linarith
    have hw : ω ((c : ℝ) / H) = 0 := by
      by_contra h
      have := (hω.2 (Function.mem_support.2 h)).2
      linarith
    unfold bterm
    split_ifs <;> simp [hw]

theorem mellin_step' (ω : ℝ → ℂ) (hω : GoodWeight ω) : ∃ K : ℝ, 0 < K ∧
    ∀ (R m : ℕ) (H J τ : ℝ) (s : ℤ) (γ : ℕ → ℂ), Admissible R m H J s →
      ∃ φ : ℝ → ℝ → ℂ, (∀ t : ℝ, TestClass (x0 R m H J) 4 (K * (1 + |t|) ^ 6) (φ t)) ∧
        ∀ Q : ℝ, 0 ≤ Q → (∀ t : ℝ, ‖geo s R m (Jd J) (twist γ J t) (φ t)‖ ≤ Q * (1 + |t|) ^ 6) →
          LHS ω R m H J τ s γ ≤ K * (H * Real.sqrt R) * (1 + |τ|) ^ 7 * Q := by
  obtain ⟨KF, hKF, hcore⟩ := fourier_core hω
  obtain ⟨A, hA0, hA⟩ := exists_bound_iteratedDeriv chi_contDiff chi_hasCompactSupport 6
  refine ⟨2 ^ 6 * A + (2 * Real.pi) ^ 6 * KF, by positivity, ?_⟩
  intro R m H J τ s γ hadm
  obtain ⟨hR, hm, hH1, hJ2, -⟩ := hadm
  have hH : 0 < H := by linarith
  have hJ : 0 < J := by linarith
  have hy0 := x0_pos hR hm hH hJ
  have hK1 : 2 ^ 6 * A ≤ 2 ^ 6 * A + (2 * Real.pi) ^ 6 * KF := by
    have : 0 ≤ (2 * Real.pi) ^ 6 * KF := by positivity
    linarith
  refine ⟨phi (x0 R m H J), fun t => testClass_phi hy0 hA t hK1, ?_⟩
  intro Q hQ hgeo
  obtain ⟨hFI, hwI, hwB, hinv⟩ := hcore τ
  set N : ℕ := ⌈6 * H⌉₊ + 1 with hNdef
  have hN : 6 * H < N := by
    rw [hNdef]; push_cast; linarith [Nat.le_ceil (6 * H)]
  have hN1 : ⌈(5 / 2 : ℝ) * H⌉₊ + 1 ≤ N := by
    rw [hNdef]; gcongr; linarith
  set C : ℝ := H * Real.sqrt R with hC
  have hC0 : 0 ≤ C := by positivity

  have hpt : ∀ ξ : ℝ, 𝓕 (Fw ω τ) ξ * geo s R m (Jd J) (twist γ J (-(2 * Real.pi * ξ)))
      (phi (x0 R m H J) (-(2 * Real.pi * ξ))) =
      ∑ j ∈ Jd J, ∑ c ∈ Finset.range N, term ω τ s R m H J γ j c ξ := by
    intro ξ
    unfold geo
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [geoJ_eq_sum hR hm hH hJ s hj _ hN, Finset.mul_sum, Finset.mul_sum]
    rfl
  have hid : ∑ j ∈ Jd J, γ j * inner ω R m H τ s j =
      (C : ℂ) * ∫ ξ, 𝓕 (Fw ω τ) ξ * geo s R m (Jd J) (twist γ J (-(2 * Real.pi * ξ)))
        (phi (x0 R m H J) (-(2 * Real.pi * ξ))) := by
    simp_rw [hpt]
    rw [integral_finsetSum _ fun j hj => integrable_finsetSum _ fun c _ =>
      (term_integral hω hFI hinv s γ hR hm hH hJ hj c).1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [integral_finsetSum _ fun c _ => (term_integral hω hFI hinv s γ hR hm hH hJ hj c).1,
      Finset.mul_sum, ← sum_bterm hω τ s R m hH γ j hN1]
    exact Finset.sum_congr rfl fun c _ => (term_integral hω hFI hinv s γ hR hm hH hJ hj c).2.symm

  have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hbound : ‖∫ ξ, 𝓕 (Fw ω τ) ξ * geo s R m (Jd J) (twist γ J (-(2 * Real.pi * ξ)))
        (phi (x0 R m H J) (-(2 * Real.pi * ξ)))‖ ≤
      ∫ ξ, Q * (2 * Real.pi) ^ 6 * (‖𝓕 (Fw ω τ) ξ‖ * (1 + |ξ|) ^ 6) := by
    refine norm_integral_le_of_norm_le (hwI.const_mul _) (ae_of_all _ fun ξ => ?_)
    rw [norm_mul]
    have hg := hgeo (-(2 * Real.pi * ξ))
    have habs : |(-(2 * Real.pi * ξ))| = 2 * Real.pi * |ξ| := by
      rw [abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rw [habs] at hg
    have h1 : (1 + 2 * Real.pi * |ξ|) ^ 6 ≤ (2 * Real.pi) ^ 6 * (1 + |ξ|) ^ 6 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by nlinarith [abs_nonneg ξ]) 6
    calc ‖𝓕 (Fw ω τ) ξ‖ * ‖geo s R m (Jd J) (twist γ J (-(2 * Real.pi * ξ)))
          (phi (x0 R m H J) (-(2 * Real.pi * ξ)))‖
        ≤ ‖𝓕 (Fw ω τ) ξ‖ * (Q * ((2 * Real.pi) ^ 6 * (1 + |ξ|) ^ 6)) :=
          mul_le_mul_of_nonneg_left (hg.trans (mul_le_mul_of_nonneg_left h1 hQ)) (norm_nonneg _)
      _ = Q * (2 * Real.pi) ^ 6 * (‖𝓕 (Fw ω τ) ξ‖ * (1 + |ξ|) ^ 6) := by ring
  rw [integral_const_mul] at hbound
  unfold LHS
  rw [hid, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC0]
  have hQ6 : 0 ≤ Q * (2 * Real.pi) ^ 6 := by positivity
  have h7 : 0 ≤ (1 + |τ|) ^ 7 := by positivity
  calc C * ‖∫ ξ, 𝓕 (Fw ω τ) ξ * geo s R m (Jd J) (twist γ J (-(2 * Real.pi * ξ)))
        (phi (x0 R m H J) (-(2 * Real.pi * ξ)))‖
      ≤ C * (Q * (2 * Real.pi) ^ 6 * (KF * (1 + |τ|) ^ 7)) :=
        mul_le_mul_of_nonneg_left (hbound.trans (mul_le_mul_of_nonneg_left hwB hQ6)) hC0
    _ = ((2 * Real.pi) ^ 6 * KF) * C * (1 + |τ|) ^ 7 * Q := by ring
    _ ≤ (2 ^ 6 * A + (2 * Real.pi) ^ 6 * KF) * C * (1 + |τ|) ^ 7 * Q := by
        have : 0 ≤ C * (1 + |τ|) ^ 7 * Q := by positivity
        nlinarith

end ChainMellinProof

theorem mellin_step' (ω : ℝ → ℂ) (hω : GoodWeight ω) : ∃ K : ℝ, 0 < K ∧
    ∀ (R m : ℕ) (H J τ : ℝ) (s : ℤ) (γ : ℕ → ℂ), Admissible R m H J s →
      ∃ φ : ℝ → ℝ → ℂ, (∀ t : ℝ, TestClass (x0 R m H J) 4 (K * (1 + |t|) ^ 6) (φ t)) ∧
        ∀ Q : ℝ, 0 ≤ Q → (∀ t : ℝ, ‖geo s R m (Jd J) (twist γ J t) (φ t)‖ ≤ Q * (1 + |t|) ^ 6) →
          LHS ω R m H J τ s γ ≤ K * (H * Real.sqrt R) * (1 + |τ|) ^ 7 * Q :=
  ChainMellinProof.mellin_step' ω hω

end BlueMod.FI
end

