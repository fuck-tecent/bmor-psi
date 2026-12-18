import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open MeasureTheory Metric Set Filter Topology

namespace SB1Aux

private def dP (P : ℕ → Bool) (n : ℕ) : ℕ :=
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n - 1) → Fin (n + 1))).filter (fun f =>
     (∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val + 2))).card

private noncomputable def AP (P : ℕ → Bool) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (dP P n : ℝ)

private noncomputable def fP (P : ℕ → Bool) (s : ℂ) (x : ℝ) : ℂ :=
  ((AP P x - x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)

private noncomputable def FP (P : ℕ → Bool) (M : ℕ) (s : ℂ) : ℂ :=
  s + s * (s - 1) * ∫ x in Set.Ici (1 : ℝ), if M = 0 ∨ x ≤ (M : ℝ) then fP P s x else 0

private lemma measurable_AP (P : ℕ → Bool) : Measurable (AP P) := by
  have h : AP P = (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, (dP P n : ℝ)) ∘ Nat.floor := rfl
  rw [h]
  exact measurable_from_top.comp Nat.measurable_floor

private lemma measurable_ofReal_cpow (c : ℂ) : Measurable (fun x : ℝ => (x : ℂ) ^ c) := by
  have h : (fun x : ℝ => (x : ℂ) ^ c) =
      fun x : ℝ => if (x : ℂ) = 0 then (if c = 0 then (1 : ℂ) else 0)
        else Complex.exp (Complex.log (x : ℂ) * c) := by
    ext x; exact Complex.cpow_def (x : ℂ) c
  rw [h]
  refine Measurable.ite ?_ measurable_const ?_
  · exact Complex.measurable_ofReal (measurableSet_singleton 0)
  · exact Complex.continuous_exp.measurable.comp
      ((Complex.measurable_log.comp Complex.measurable_ofReal).mul_const c)

private lemma measurable_fP (P : ℕ → Bool) (s : ℂ) : Measurable (fP P s) := by
  unfold fP
  have h1 : Measurable (fun x : ℝ => ((AP P x - x : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp ((measurable_AP P).sub measurable_id)
  exact h1.mul (measurable_ofReal_cpow (-s - 1))

private lemma log_le_rpow_div {x ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have hxpos : 0 < x := by linarith
  have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos ε)
  rw [Real.log_rpow hxpos] at h1
  rw [le_div_iff₀ hε]
  linarith

private lemma norm_log_one_sub_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 - w)‖ ≤ 2 * ‖w‖ := by
  have hslit : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (1 : ℂ) - (t : ℂ) * w ∈ Complex.slitPlane := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [Complex.mem_slitPlane_iff]
    left
    have hre : ((1 : ℂ) - (t : ℂ) * w).re = 1 - t * w.re := by
      simp [Complex.sub_re, Complex.mul_re]
    have h1 : |t * w.re| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      have hre_le : |w.re| ≤ ‖w‖ := Complex.abs_re_le_norm w
      nlinarith [ht.2, hw, abs_nonneg w.re]
    have h2 : t * w.re ≤ 1 / 2 := (abs_le.mp h1).2
    linarith
  have hden_ge : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (1 / 2 : ℝ) ≤ ‖(1 : ℂ) - (t : ℂ) * w‖ := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have htri := norm_sub_norm_le (1 : ℂ) ((t : ℂ) * w)
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] at htri
    nlinarith [ht.2, hw, norm_nonneg w]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.log (1 - (s : ℂ) * w))
        ((-w) / (1 - (t : ℂ) * w)) t := by
    intro t ht
    have hlin : HasDerivAt (fun s : ℝ => (1 : ℂ) - (s : ℂ) * w) (-w) t := by
      have h1 := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w).const_sub (1 : ℂ)
      simpa using h1
    exact hlin.clog_real (hslit t ht)
  have hcont : ContinuousOn (fun t : ℝ => (-w) / (1 - (t : ℂ) * w)) (Set.uIcc 0 1) := by
    intro t ht
    have hpos : (0 : ℝ) < ‖(1 : ℂ) - (t : ℂ) * w‖ := by linarith [hden_ge t ht]
    have hne : (1 : ℂ) - (t : ℂ) * w ≠ 0 := norm_pos_iff.mp hpos
    exact (continuousAt_const.div
      (continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const))
      hne).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simp only [Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, sub_zero,
    Complex.log_one] at hftc
  rw [← hftc]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := 2 * ‖w‖) (f := fun t : ℝ => (-w) / (1 - (t : ℂ) * w)) (by
      intro t ht
      have ht' : t ∈ Set.uIcc (0 : ℝ) 1 := Set.uIoc_subset_uIcc ht
      rw [norm_div, norm_neg]
      have hd := hden_ge t ht'
      have hdpos : 0 < ‖(1 : ℂ) - (t : ℂ) * w‖ := by linarith
      rw [div_le_iff₀ hdpos]
      nlinarith [norm_nonneg w])
  simpa using hle

private lemma norm_fP_le {P : ℕ → Bool} {C θ : ℝ}
    (hA : ∀ x : ℝ, 1 ≤ x → |AP P x - x| ≤ C * x ^ θ)
    (s : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖fP P s x‖ ≤ C * x ^ (-(s.re - θ) - 1) := by
  unfold fP
  have hxpos : 0 < x := by linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
  have hre : (-s - 1).re = -s.re - 1 := by simp
  rw [hre]
  calc
    |AP P x - x| * x ^ (-s.re - 1)
        ≤ (C * x ^ θ) * x ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (hA x hx) (Real.rpow_nonneg hxpos.le _)
    _ = C * (x ^ θ * x ^ (-s.re - 1)) := by ring
    _ = C * x ^ (-(s.re - θ) - 1) := by
          rw [← Real.rpow_add hxpos]
          congr 2; ring

private lemma integrableOn_rpow_Ioi_eval {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    IntegrableOn (fun x : ℝ => x ^ (-u - 1)) (Set.Ioi a) volume ∧
      (∫ x in Set.Ioi a, x ^ (-u - 1)) = a ^ (-u) / u := by
  have hint : IntegrableOn (fun x : ℝ => x ^ (-u - 1)) (Set.Ioi a) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) ha
  refine ⟨hint, ?_⟩
  have hderiv : ∀ x ∈ Set.Ici a, HasDerivAt (fun t : ℝ => -(t ^ (-u) / u)) (x ^ (-u - 1)) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le ha hx
    have hd := ((Real.hasDerivAt_rpow_const (p := -u) (x := x) (Or.inl hxpos.ne')).div_const u).neg
    convert hd using 1
    field_simp [hu.ne']
  have htend : Tendsto (fun t : ℝ => -(t ^ (-u) / u)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => t ^ (-u)) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop hu
    simpa using (h0.div_const u).neg
  have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa using heval

private lemma integrableOn_log_rpow_Ioi_eval {a u : ℝ} (ha : 1 ≤ a) (hu : 0 < u) :
    IntegrableOn (fun x : ℝ => Real.log x * x ^ (-u - 1)) (Set.Ioi a) volume ∧
      (∫ x in Set.Ioi a, Real.log x * x ^ (-u - 1)) = a ^ (-u) / u * (Real.log a + 1 / u) := by
  have hapos : 0 < a := by linarith
  have hdom : IntegrableOn (fun x : ℝ => (2 / u) * x ^ (-(u / 2) - 1)) (Set.Ioi a) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hapos).const_mul (2 / u)
  have hint : IntegrableOn (fun x : ℝ => Real.log x * x ^ (-u - 1)) (Set.Ioi a) volume := by
    refine hdom.mono' (Real.measurable_log.mul (measurable_id.pow_const _)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx1 : 1 ≤ x := le_trans ha (le_of_lt hx)
    have hxpos : 0 < x := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.log_nonneg hx1) (Real.rpow_nonneg hxpos.le _))]
    have hlog := log_le_rpow_div hx1 (show 0 < u / 2 by positivity)
    calc
      Real.log x * x ^ (-u - 1)
          ≤ (x ^ (u / 2) / (u / 2)) * x ^ (-u - 1) :=
            mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hxpos.le _)
      _ = (2 / u) * (x ^ (u / 2) * x ^ (-u - 1)) := by field_simp [hu.ne']
      _ = (2 / u) * x ^ (-(u / 2) - 1) := by
            rw [← Real.rpow_add hxpos]
            congr 2; ring
  refine ⟨hint, ?_⟩
  have hderiv : ∀ x ∈ Set.Ici a,
      HasDerivAt (fun t : ℝ => -(t ^ (-u) / u * (Real.log t + 1 / u)))
        (Real.log x * x ^ (-u - 1)) x := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hapos hx
    have h1 : HasDerivAt (fun t : ℝ => t ^ (-u) / u) (-x ^ (-u - 1)) x := by
      have hd := (Real.hasDerivAt_rpow_const (p := -u) (x := x) (Or.inl hxpos.ne')).div_const u
      convert hd using 1
      field_simp [hu.ne']
    have h2 : HasDerivAt (fun t : ℝ => Real.log t + 1 / u) x⁻¹ x :=
      (Real.hasDerivAt_log hxpos.ne').add_const (1 / u)
    have h3 := (h1.mul h2).neg
    convert h3 using 1
    have hpow : x ^ (-u) * x⁻¹ = x ^ (-u - 1) := by
      rw [← Real.rpow_neg_one x, ← Real.rpow_add hxpos]
      rfl
    calc
      Real.log x * x ^ (-u - 1)
          = x ^ (-u - 1) * (Real.log x + 1 / u) - (x ^ (-u) * x⁻¹) / u := by
            rw [hpow]; ring
      _ = -(-x ^ (-u - 1) * (Real.log x + 1 / u) + x ^ (-u) / u * x⁻¹) := by ring
  have htend : Tendsto (fun t : ℝ => -(t ^ (-u) / u * (Real.log t + 1 / u))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => t ^ (-u) * Real.log t) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t : ℝ => (2 / u) * t ^ (-(u / 2))) ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
        have htpos : 0 < t := by linarith
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg htpos.le _) (Real.log_nonneg ht))]
        have hlog := log_le_rpow_div ht (show 0 < u / 2 by positivity)
        calc
          t ^ (-u) * Real.log t ≤ t ^ (-u) * (t ^ (u / 2) / (u / 2)) :=
            mul_le_mul_of_nonneg_left hlog (Real.rpow_nonneg htpos.le _)
          _ = (2 / u) * (t ^ (-u) * t ^ (u / 2)) := by field_simp [hu.ne']
          _ = (2 / u) * t ^ (-(u / 2)) := by
            rw [← Real.rpow_add htpos]
            congr 2; ring
      · simpa using (tendsto_rpow_neg_atTop (show 0 < u / 2 by positivity)).const_mul (2 / u)
    have h2 : Tendsto (fun t : ℝ => t ^ (-u)) atTop (𝓝 0) := tendsto_rpow_neg_atTop hu
    have h3 : Tendsto (fun t : ℝ => -(t ^ (-u) * Real.log t / u + t ^ (-u) / (u * u))) atTop (𝓝 0) := by
      simpa using ((h1.div_const u).add (h2.div_const (u * u))).neg
    refine h3.congr fun t => ?_
    field_simp [hu.ne']
  have heval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa using heval

private lemma integrableOn_fP {P : ℕ → Bool} {C θ : ℝ}
    (hA : ∀ x : ℝ, 1 ≤ x → |AP P x - x| ≤ C * x ^ θ)
    {s : ℂ} (hs : θ < s.re) :
    IntegrableOn (fP P s) (Set.Ici 1) volume := by
  have hu : 0 < s.re - θ := by linarith
  have hdom : IntegrableOn (fun x : ℝ => C * x ^ (-(s.re - θ) - 1)) (Set.Ici 1) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul C
  refine hdom.mono' (measurable_fP P s).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  exact norm_fP_le hA s hx

private lemma integrableOn_log_fP {P : ℕ → Bool} {C θ : ℝ} (_hC : 1 ≤ C)
    (hA : ∀ x : ℝ, 1 ≤ x → |AP P x - x| ≤ C * x ^ θ)
    {s : ℂ} (hs : θ < s.re) :
    IntegrableOn (fun x : ℝ => -(Real.log x : ℂ) * fP P s x) (Set.Ici 1) volume := by
  have hu : 0 < s.re - θ := by linarith
  have hdom : IntegrableOn (fun x : ℝ => C * (Real.log x * x ^ (-(s.re - θ) - 1))) (Set.Ici 1) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_log_rpow_Ioi_eval le_rfl hu).1.const_mul C
  have hmeas : Measurable (fun x : ℝ => -(Real.log x : ℂ) * fP P s x) :=
    (Complex.measurable_ofReal.comp Real.measurable_log).neg.mul (measurable_fP P s)
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  have hx1 : 1 ≤ x := hx
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1)]
  have h1 := norm_fP_le hA s hx1
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.log_nonneg hx1)
  linarith

private lemma hasDerivAt_integral_fP {P : ℕ → Bool} {C θ : ℝ}
    (hA : ∀ x : ℝ, 1 ≤ x → |AP P x - x| ≤ C * x ^ θ)
    (M : ℕ) {s : ℂ} (hs : θ < s.re) :
    HasDerivAt
      (fun z : ℂ => ∫ x in Set.Ici (1 : ℝ), if M = 0 ∨ x ≤ (M : ℝ) then fP P z x else 0)
      (∫ x in Set.Ici (1 : ℝ), if M = 0 ∨ x ≤ (M : ℝ) then -(Real.log x : ℂ) * fP P s x else 0) s := by
  set u : ℝ := s.re - θ with hu_def
  have hu : 0 < u := by linarith
  let δ : ℝ := u / 2
  have hδ : 0 < δ := by positivity
  let G : ℂ → ℝ → ℂ := fun z x => if M = 0 ∨ x ≤ (M : ℝ) then fP P z x else 0
  let G' : ℂ → ℝ → ℂ := fun z x => if M = 0 ∨ x ≤ (M : ℝ) then -(Real.log x : ℂ) * fP P z x else 0
  let bound : ℝ → ℝ := fun x => |C| * (Real.log x * x ^ (-δ - 1))
  have hcut_meas : MeasurableSet {x : ℝ | M = 0 ∨ x ≤ (M : ℝ)} := by
    by_cases hM0 : M = 0
    · simp [hM0]
    · simp only [hM0, false_or]
      exact measurableSet_Iic
  have hG_meas : ∀ z : ℂ, AEStronglyMeasurable (G z) (volume.restrict (Set.Ici 1)) := by
    intro z
    exact ((measurable_fP P z).ite hcut_meas measurable_const).aestronglyMeasurable
  have hG'_meas : AEStronglyMeasurable (G' s) (volume.restrict (Set.Ici 1)) := by
    have hmul : Measurable (fun x : ℝ => -(Real.log x : ℂ) * fP P s x) :=
      (Complex.measurable_ofReal.comp Real.measurable_log).neg.mul (measurable_fP P s)
    exact (hmul.ite hcut_meas measurable_const).aestronglyMeasurable
  have hGs_int : Integrable (G s) (volume.restrict (Set.Ici 1)) := by
    have hfI : Integrable (fP P s) (volume.restrict (Set.Ici 1)) := integrableOn_fP hA hs
    refine hfI.norm.mono' (hG_meas s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x _
    dsimp only [G]
    split_ifs
    · exact le_rfl
    · simp [norm_nonneg]
  have hbound_int : Integrable bound (volume.restrict (Set.Ici 1)) := by
    change IntegrableOn bound (Set.Ici 1) volume
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact (integrableOn_log_rpow_Ioi_eval le_rfl hδ).1.const_mul |C|
  have h_bound : ∀ᵐ x ∂(volume.restrict (Set.Ici 1)), ∀ z ∈ ball s δ, ‖G' z x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx z hz
    have hxpos : 0 < x := by linarith [Set.mem_Ici.mp hx]
    have hx1 : 1 ≤ x := hx
    dsimp only [G', bound]
    split_ifs
    · have hzre : θ + δ ≤ z.re := by
        have hdist : |z.re - s.re| ≤ ‖z - s‖ := by
          have : (z - s).re = z.re - s.re := rfl
          rw [← this]
          exact Complex.abs_re_le_norm (z - s)
        have hlt : ‖z - s‖ < δ := by simpa [mem_ball, dist_eq_norm] using hz
        have hle := (abs_le.mp (hdist.trans hlt.le)).1
        dsimp only [δ] at *; linarith
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1)]
      have hf_le := norm_fP_le hA z hx1
      have hrpow_le : x ^ (-(z.re - θ) - 1) ≤ x ^ (-δ - 1) :=
        Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
      have hC_le : C * x ^ (-(z.re - θ) - 1) ≤ |C| * x ^ (-δ - 1) := by
        have h1 : C * x ^ (-(z.re - θ) - 1) ≤ |C| * x ^ (-(z.re - θ) - 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hxpos.le _)
        have h2 : |C| * x ^ (-(z.re - θ) - 1) ≤ |C| * x ^ (-δ - 1) :=
          mul_le_mul_of_nonneg_left hrpow_le (abs_nonneg C)
        exact h1.trans h2
      have h3 := mul_le_mul_of_nonneg_left (hf_le.trans hC_le) (Real.log_nonneg hx1)
      linarith
    · rw [norm_zero]
      exact mul_nonneg (abs_nonneg C) (mul_nonneg (Real.log_nonneg hx1) (Real.rpow_nonneg hxpos.le _))
  have h_diff : ∀ᵐ x ∂(volume.restrict (Set.Ici 1)), ∀ z ∈ ball s δ, HasDerivAt (G · x) (G' z x) z := by
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx z _
    have hxpos : 0 < x := by linarith [Set.mem_Ici.mp hx]
    dsimp only [G, G']
    split_ifs
    · have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hxpos.ne'
      have hexp : HasDerivAt (fun w : ℂ => -w - 1) (-1) z :=
        (hasDerivAt_id z).neg.sub_const 1
      have hcpow := hexp.const_cpow (c := (x : ℂ)) (Or.inl hxne)
      have hmul := hcpow.const_mul ((AP P x - x : ℝ) : ℂ)
      refine hmul.congr_deriv ?_
      unfold fP
      rw [← Complex.ofReal_log hxpos.le]
      ring
    · exact hasDerivAt_const z (0 : ℂ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds s hδ)
    (Filter.Eventually.of_forall hG_meas) hGs_int hG'_meas h_bound hbound_int h_diff).2

private lemma hasDerivAt_FP {P : ℕ → Bool} {C θ : ℝ}
    (hA : ∀ x : ℝ, 1 ≤ x → |AP P x - x| ≤ C * x ^ θ)
    (M : ℕ) {s : ℂ} (hs : θ < s.re) :
    HasDerivAt (FP P M)
      (1 + (2 * s - 1) * (∫ x in Set.Ici (1 : ℝ), if M = 0 ∨ x ≤ (M : ℝ) then fP P s x else 0) +
        s * (s - 1) * (∫ x in Set.Ici (1 : ℝ), if M = 0 ∨ x ≤ (M : ℝ) then -(Real.log x : ℂ) * fP P s x else 0)) s := by
  have hI := hasDerivAt_integral_fP hA M hs
  have hpoly : HasDerivAt (fun z : ℂ => z * (z - 1)) (2 * s - 1) s := by
    have hd : HasDerivAt (fun z : ℂ => z * (z - 1)) (1 * (s - 1) + s * 1) s :=
      (hasDerivAt_id s).fun_mul ((hasDerivAt_id s).sub_const 1)
    exact hd.congr_deriv (by ring)
  have hprod := hpoly.fun_mul hI
  have hfull := (hasDerivAt_id s).fun_add hprod
  exact hfull.congr_deriv (by ring)

private lemma integral_Ioc_cpow_eq {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : s ≠ 0) :
    (∫ x in Set.Ioc (n : ℝ) ((n + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s - 1)) =
      ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) / s := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  rw [← intervalIntegral.integral_of_le hle]
  have hderiv : ∀ x ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt (fun t : ℝ => -((t : ℂ) ^ (-s) / s)) ((x : ℂ) ^ (-s - 1)) x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hxpos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    have hslit : (x : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hxpos))
    have h1 : HasDerivAt (fun w : ℂ => w ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) (x : ℂ) := by
      simpa using (hasDerivAt_id (x : ℂ)).cpow_const (c := -s) hslit
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (-s)) ((-s) * (x : ℂ) ^ (-s - 1)) x := by
      exact (h1.scomp x (Complex.ofRealCLM.hasDerivAt (x := x))).congr_deriv (by simp [smul_eq_mul])
    have h3 := (h2.div_const s).neg
    convert h3 using 1
    field_simp [hs]
  have hcont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s - 1)) (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hxpos : 0 < x := lt_of_lt_of_le hn_pos hx.1
    have hslit : (x : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hxpos))
    exact ((((hasDerivAt_id (x : ℂ)).cpow_const (c := -s - 1) hslit).continuousAt).comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  push_cast
  ring

private lemma integral_Ioc_AP_eq (P : ℕ → Bool) {s : ℂ} (hs : s ≠ 0) (N : ℕ) (hN : 1 ≤ N) :
    s * (∫ x in Set.Ioc (1 : ℝ) (N : ℝ), ((AP P x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) =
      (∑ n ∈ Finset.Icc 1 N, (dP P n : ℂ) * (n : ℂ) ^ (-s)) - ((AP P N : ℝ) : ℂ) * (N : ℂ) ^ (-s) := by
  induction N, hN using Nat.le_induction with
  | base =>
      simp [AP]
  | succ k hk ih =>
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hkk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      have hsplit : Set.Ioc (1 : ℝ) ((k + 1 : ℕ) : ℝ) =
          Set.Ioc (1 : ℝ) (k : ℝ) ∪ Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
        (Set.Ioc_union_Ioc_eq_Ioc hk1 hkk).symm
      have hdisj : Disjoint (Set.Ioc (1 : ℝ) (k : ℝ)) (Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
        Set.Ioc_disjoint_Ioc_of_le le_rfl
      have hint_base : ∀ (a b : ℕ), 1 ≤ a → a ≤ b →
          IntegrableOn (fun x : ℝ => ((AP P x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1))
            (Set.Ioc (a : ℝ) (b : ℝ)) volume := by
        intro a b ha _
        have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
        refine (integrableOn_const (C := (∑ n ∈ Finset.Icc 1 b, (dP P n : ℝ)) *
            max ((a : ℝ) ^ (-s.re - 1)) ((b : ℝ) ^ (-s.re - 1)))
            (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)).mono'
          ((Complex.measurable_ofReal.comp (measurable_AP P)).mul
            (measurable_ofReal_cpow _)).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        have hxpos : 0 < x := lt_of_lt_of_le hapos hx.1.le
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
        have hre : (-s - 1).re = -s.re - 1 := by simp
        rw [hre, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]
        have hAP_le : AP P x ≤ ∑ n ∈ Finset.Icc 1 b, (dP P n : ℝ) := by
          unfold AP
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.cast_nonneg _)
          intro n hn
          rw [Finset.mem_Icc] at hn ⊢
          exact ⟨hn.1, hn.2.trans (Nat.floor_le_of_le hx.2)⟩
        have hrpow_le : x ^ (-s.re - 1) ≤ max ((a : ℝ) ^ (-s.re - 1)) ((b : ℝ) ^ (-s.re - 1)) := by
          by_cases hexp : 0 ≤ -s.re - 1
          · exact (Real.rpow_le_rpow hxpos.le hx.2 hexp).trans (le_max_right _ _)
          · exact (Real.rpow_le_rpow_of_nonpos hapos hx.1.le (le_of_not_ge hexp)).trans (le_max_left _ _)
        exact mul_le_mul hAP_le hrpow_le (Real.rpow_nonneg hxpos.le _)
          (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
      rw [hsplit, setIntegral_union hdisj measurableSet_Ioc (hint_base 1 k le_rfl hk)
        (hint_base k (k + 1) hk (Nat.le_succ k)), mul_add, ih]
      have hstep : (∫ x in Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ), ((AP P x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) =
          ((AP P k : ℝ) : ℂ) * ∫ x in Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ), (x : ℂ) ^ (-s - 1) := by
        rw [← integral_const_mul]
        have hae : (fun x : ℝ => ((AP P x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) =ᵐ[volume.restrict (Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ))]
            fun x : ℝ => ((AP P k : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1) := by
          have hnull : ∀ᵐ x ∂(volume.restrict (Set.Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ))),
              x ≠ ((k + 1 : ℕ) : ℝ) := by
            rw [ae_restrict_iff' measurableSet_Ioc]
            have h0 : volume ({((k + 1 : ℕ) : ℝ)} : Set ℝ) = 0 := Real.volume_singleton
            filter_upwards [compl_mem_ae_iff.mpr h0] with x hx _
            exact hx
          filter_upwards [ae_restrict_mem measurableSet_Ioc, hnull] with x hx hne
          have hxlt : x < ((k + 1 : ℕ) : ℝ) := lt_of_le_of_ne hx.2 hne
          have hxlt' : x < (k : ℝ) + 1 := by exact_mod_cast hxlt
          have hfl : ⌊x⌋₊ = k := by
            rw [Nat.floor_eq_iff (by linarith [hx.1, show (0 : ℝ) ≤ (k : ℝ) by positivity])]
            exact ⟨hx.1.le, hxlt'⟩
          have hflk : ⌊(k : ℝ)⌋₊ = k := Nat.floor_natCast k
          simp only [AP, hfl, hflk]
        exact integral_congr_ae hae
      rw [hstep, integral_Ioc_cpow_eq hk hs]
      have hAP_succ : ((AP P (k + 1 : ℕ) : ℝ) : ℂ) = ((AP P k : ℝ) : ℂ) + (dP P (k + 1) : ℂ) := by
        unfold AP
        rw [Nat.floor_natCast, Nat.floor_natCast]
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        push_cast; ring
      have hsum_succ : (∑ n ∈ Finset.Icc 1 (k + 1), (dP P n : ℂ) * (n : ℂ) ^ (-s)) =
          (∑ n ∈ Finset.Icc 1 k, (dP P n : ℂ) * (n : ℂ) ^ (-s)) + (dP P (k + 1) : ℂ) * ((k + 1 : ℕ) : ℂ) ^ (-s) := by
        have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        ring
      rw [hAP_succ, hsum_succ]
      field_simp [hs]
      ring

private lemma integral_Ioc_x_cpow_eq {s : ℂ} (hs1 : s - 1 ≠ 0) (N : ℕ) (hN : 1 ≤ N) :
    (∫ x in Set.Ioc (1 : ℝ) (N : ℝ), (x : ℂ) * (x : ℂ) ^ (-s - 1)) =
      (1 - (N : ℂ) ^ (1 - s)) / (s - 1) := by
  have hle : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [← intervalIntegral.integral_of_le hle]
  have hfun : ∀ x ∈ Set.uIcc (1 : ℝ) (N : ℝ), (x : ℂ) * (x : ℂ) ^ (-s - 1) = (x : ℂ) ^ (-s) := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hxne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hx.1])
    conv_lhs => lhs; rw [← Complex.cpow_one (x : ℂ)]
    rw [← Complex.cpow_add _ _ hxne]
    congr 1; ring
  rw [intervalIntegral.integral_congr hfun]
  have hderiv : ∀ x ∈ Set.uIcc (1 : ℝ) (N : ℝ),
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s) / (1 - s)) ((x : ℂ) ^ (-s)) x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hxpos : 0 < x := by linarith [hx.1]
    have hslit : (x : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hxpos))
    have h1 : HasDerivAt (fun w : ℂ => w ^ (1 - s)) ((1 - s) * (x : ℂ) ^ (1 - s - 1)) (x : ℂ) := by
      simpa using (hasDerivAt_id (x : ℂ)).cpow_const (c := 1 - s) hslit
    have h2 : HasDerivAt (fun t : ℝ => (t : ℂ) ^ (1 - s)) ((1 - s) * (x : ℂ) ^ (1 - s - 1)) x := by
      exact (h1.scomp x (Complex.ofRealCLM.hasDerivAt (x := x))).congr_deriv (by simp [smul_eq_mul])
    have h3 := h2.div_const (1 - s)
    convert h3 using 1
    have hne : (1 : ℂ) - s ≠ 0 := by intro h0; apply hs1; linear_combination -h0
    have hexp : (1 : ℂ) - s - 1 = -s := by ring
    rw [hexp]
    field_simp [hne]
  have hcont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ (-s)) (Set.uIcc (1 : ℝ) (N : ℝ)) := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    have hxpos : 0 < x := by linarith [hx.1]
    have hslit : (x : ℂ) ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hxpos))
    exact ((((hasDerivAt_id (x : ℂ)).cpow_const (c := -s) hslit).continuousAt).comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  simp only [Complex.ofReal_one, Complex.one_cpow]
  have hne : (1 : ℂ) - s ≠ 0 := by intro h0; apply hs1; linear_combination -h0
  have hNcast : ((N : ℝ) : ℂ) = (N : ℂ) := Complex.ofReal_natCast N
  rw [hNcast]
  field_simp [hs1, hne]
  ring

private lemma summable_dP_rpow {P : ℕ → Bool} {C θ : ℝ} (hC : 1 ≤ C) (hθ0 : 0 < θ) (hθ1 : θ < 1 / 4)
    (hA : ∀ x : ℝ, 1 ≤ x → |AP P x - x| ≤ C * x ^ θ)
    {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (dP P n : ℝ) * (n : ℝ) ^ (-σ)) := by
  have hσ_pos : 0 < σ := by linarith
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  have hσ1_ne : (σ : ℂ) - 1 ≠ 0 := by
    intro h0
    have : σ = 1 := by exact_mod_cast sub_eq_zero.mp h0
    linarith
  have hbound : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, if n = 0 then (0 : ℝ) else (dP P n : ℝ) * (n : ℝ) ^ (-σ)) ≤
        C + 1 + σ * (C / (σ - θ) + 1 / (σ - 1)) := by
    intro N
    cases N with
    | zero =>
        have : 0 ≤ C + 1 + σ * (C / (σ - θ) + 1 / (σ - 1)) := by
          have : 0 < σ - θ := by linarith
          have : 0 < σ - 1 := by linarith
          positivity
        simpa using this
    | succ M =>
        cases M with
        | zero =>
            have : 0 ≤ C + 1 + σ * (C / (σ - θ) + 1 / (σ - 1)) := by
              have : 0 < σ - θ := by linarith
              have : 0 < σ - 1 := by linarith
              positivity
            simpa using this
        | succ K =>
            set m : ℕ := K + 1 with hm_def
            have hm1 : 1 ≤ m := by omega
            have hsum_eq : (∑ n ∈ Finset.range (m + 1), if n = 0 then (0 : ℝ) else (dP P n : ℝ) * (n : ℝ) ^ (-σ)) =
                ∑ n ∈ Finset.Icc 1 m, (dP P n : ℝ) * (n : ℝ) ^ (-σ) := by
              have hsplit : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
                ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
              rw [hsplit, Finset.sum_insert (by simp)]
              simp only [↓reduceIte, zero_add]
              refine Finset.sum_congr rfl fun n hn => ?_
              have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
              simp [hn0]
            rw [hsum_eq]
            have hC_eq := integral_Ioc_AP_eq P hσ_ne m hm1
            have hX_eq := integral_Ioc_x_cpow_eq hσ1_ne m hm1
            have hint_f : IntegrableOn (fP P (σ : ℂ)) (Set.Ioc (1 : ℝ) (m : ℝ)) volume :=
              (integrableOn_fP hA (by simpa using show θ < σ by linarith)).mono_set
                (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self)
            have hint_x : IntegrableOn (fun x : ℝ => (x : ℂ) * (x : ℂ) ^ (-(σ : ℂ) - 1))
                (Set.Ioc (1 : ℝ) (m : ℝ)) volume := by
              have hdom : IntegrableOn (fun x : ℝ => (x : ℂ) * (x : ℂ) ^ (-(σ : ℂ) - 1))
                  (Set.Ioi (1 : ℝ)) volume := by
                refine (integrableOn_Ioi_rpow_of_lt (a := -σ) (c := 1) (by linarith) zero_lt_one).mono'
                  (Complex.measurable_ofReal.mul (measurable_ofReal_cpow _)).aestronglyMeasurable ?_
                filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
                have hxpos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
                rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxpos,
                  Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
                have hre : (-(σ : ℂ) - 1).re = -σ - 1 := by simp
                rw [hre]
                conv_lhs => lhs; rw [← Real.rpow_one x]
                rw [← Real.rpow_add hxpos]
                have : (1 : ℝ) + (-σ - 1) = -σ := by ring
                rw [this]
              exact hdom.mono_set Set.Ioc_subset_Ioi_self
            have hadd : (∫ x in Set.Ioc (1 : ℝ) (m : ℝ), ((AP P x : ℝ) : ℂ) * (x : ℂ) ^ (-(σ : ℂ) - 1)) =
                (∫ x in Set.Ioc (1 : ℝ) (m : ℝ), fP P (σ : ℂ) x) +
                  (∫ x in Set.Ioc (1 : ℝ) (m : ℝ), (x : ℂ) * (x : ℂ) ^ (-(σ : ℂ) - 1)) := by
              rw [← integral_add hint_f hint_x]
              congr 1; ext x; unfold fP; push_cast; ring
            have hre_sum : (∑ n ∈ Finset.Icc 1 m, (dP P n : ℂ) * (n : ℂ) ^ (-(σ : ℂ))).re =
                ∑ n ∈ Finset.Icc 1 m, (dP P n : ℝ) * (n : ℝ) ^ (-σ) := by
              rw [Complex.re_sum]
              refine Finset.sum_congr rfl fun n _ => ?_
              have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
              have hnC : (n : ℂ) = ((n : ℝ) : ℂ) := (Complex.ofReal_natCast n).symm
              have hdC : (dP P n : ℂ) = ((dP P n : ℝ) : ℂ) := (Complex.ofReal_natCast _).symm
              rw [hnC, hdC, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hn0,
                ← Complex.ofReal_mul, Complex.ofReal_re]
            have hsum_val : (∑ n ∈ Finset.Icc 1 m, (dP P n : ℝ) * (n : ℝ) ^ (-σ)) =
                AP P m * (m : ℝ) ^ (-σ) +
                  σ * (∫ x in Set.Ioc (1 : ℝ) (m : ℝ), fP P (σ : ℂ) x).re +
                  σ * (1 - (m : ℝ) ^ (1 - σ)) / (σ - 1) := by
              have hC2 : (∑ n ∈ Finset.Icc 1 m, (dP P n : ℂ) * (n : ℂ) ^ (-(σ : ℂ))) =
                  ((AP P m : ℝ) : ℂ) * (m : ℂ) ^ (-(σ : ℂ)) +
                    (σ : ℂ) * (∫ x in Set.Ioc (1 : ℝ) (m : ℝ), fP P (σ : ℂ) x) +
                    (σ : ℂ) * ((1 - (m : ℂ) ^ (1 - (σ : ℂ))) / ((σ : ℂ) - 1)) := by
                rw [hadd, hX_eq] at hC_eq
                linear_combination -hC_eq
              have hre := congrArg Complex.re hC2
              rw [hre_sum] at hre
              have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
              have hterm1 : (((AP P m : ℝ) : ℂ) * (m : ℂ) ^ (-(σ : ℂ))).re = AP P m * (m : ℝ) ^ (-σ) := by
                rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow hm0,
                  ← Complex.ofReal_mul, Complex.ofReal_re]
              have hterm2 : ((σ : ℂ) * (∫ x in Set.Ioc (1 : ℝ) (m : ℝ), fP P (σ : ℂ) x)).re =
                  σ * (∫ x in Set.Ioc (1 : ℝ) (m : ℝ), fP P (σ : ℂ) x).re := by
                simp [Complex.mul_re]
              have hterm3 : ((σ : ℂ) * ((1 - (m : ℂ) ^ (1 - (σ : ℂ))) / ((σ : ℂ) - 1))).re =
                  σ * (1 - (m : ℝ) ^ (1 - σ)) / (σ - 1) := by
                have hpow : (m : ℂ) ^ (1 - (σ : ℂ)) = (((m : ℝ) ^ (1 - σ) : ℝ) : ℂ) := by
                  rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
                    Complex.ofReal_cpow hm0]
                rw [hpow]
                have heq : (σ : ℂ) * ((1 - (((m : ℝ) ^ (1 - σ) : ℝ) : ℂ)) / ((σ : ℂ) - 1)) =
                    ((σ * (1 - (m : ℝ) ^ (1 - σ)) / (σ - 1) : ℝ) : ℂ) := by
                  push_cast; ring
                rw [heq, Complex.ofReal_re]
              rw [Complex.add_re, Complex.add_re, hterm1, hterm2, hterm3] at hre
              exact hre
            rw [hsum_val]
            have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
            have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
            have h1 : AP P m * (m : ℝ) ^ (-σ) ≤ C + 1 := by
              have hAm : AP P m ≤ (m : ℝ) + C * (m : ℝ) ^ θ := by
                have := (abs_le.mp (hA m hm_ge1)).2; linarith
              calc
                AP P m * (m : ℝ) ^ (-σ) ≤ ((m : ℝ) + C * (m : ℝ) ^ θ) * (m : ℝ) ^ (-σ) :=
                  mul_le_mul_of_nonneg_right hAm (Real.rpow_nonneg hm_pos.le _)
                _ = (m : ℝ) ^ (1 - σ) + C * (m : ℝ) ^ (θ - σ) := by
                  rw [add_mul, mul_assoc]
                  have ha : (m : ℝ) * (m : ℝ) ^ (-σ) = (m : ℝ) ^ (1 - σ) := by
                    conv_lhs => lhs; rw [← Real.rpow_one (m : ℝ)]
                    rw [← Real.rpow_add hm_pos, sub_eq_add_neg]
                  have hb : (m : ℝ) ^ θ * (m : ℝ) ^ (-σ) = (m : ℝ) ^ (θ - σ) := by
                    rw [← Real.rpow_add hm_pos, sub_eq_add_neg]
                  rw [ha, hb]
                _ ≤ 1 + C * 1 := by
                  have ha : (m : ℝ) ^ (1 - σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm_ge1 (by linarith)
                  have hb : (m : ℝ) ^ (θ - σ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm_ge1 (by linarith)
                  nlinarith
                _ = C + 1 := by ring
            have h2 : (∫ x in Set.Ioc (1 : ℝ) (m : ℝ), fP P (σ : ℂ) x).re ≤ C / (σ - θ) := by
              have hre_le : (∫ x in Set.Ioc (1 : ℝ) (m : ℝ), fP P (σ : ℂ) x).re ≤
                  ‖∫ x in Set.Ioc (1 : ℝ) (m : ℝ), fP P (σ : ℂ) x‖ :=
                (le_abs_self _).trans (Complex.abs_re_le_norm _)
              have hrpow_eval := integrableOn_rpow_Ioi_eval zero_lt_one (show 0 < σ - θ by linarith)
              have hdom_Ioi : IntegrableOn (fun x : ℝ => C * x ^ (-(σ - θ) - 1)) (Set.Ioi 1) volume :=
                hrpow_eval.1.const_mul C
              have hint_le : ‖∫ x in Set.Ioc (1 : ℝ) (m : ℝ), fP P (σ : ℂ) x‖ ≤
                  ∫ x in Set.Ioc (1 : ℝ) (m : ℝ), C * x ^ (-(σ - θ) - 1) := by
                refine (norm_integral_le_integral_norm _).trans ?_
                refine setIntegral_mono_on hint_f.norm (hdom_Ioi.mono_set Set.Ioc_subset_Ioi_self)
                  measurableSet_Ioc fun x hx => ?_
                exact norm_fP_le hA (σ : ℂ) hx.1.le
              have hset_le : (∫ x in Set.Ioc (1 : ℝ) (m : ℝ), C * x ^ (-(σ - θ) - 1)) ≤
                  ∫ x in Set.Ioi (1 : ℝ), C * x ^ (-(σ - θ) - 1) := by
                refine setIntegral_mono_set hdom_Ioi ?_ (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
                filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
                have hxpos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
                exact mul_nonneg (by linarith) (Real.rpow_nonneg hxpos.le _)
              rw [integral_const_mul, integral_const_mul, hrpow_eval.2, Real.one_rpow] at hset_le
              have heq : C * (1 / (σ - θ)) = C / (σ - θ) := by ring
              have hset_le' : (∫ x in Set.Ioc (1 : ℝ) (m : ℝ), C * x ^ (-(σ - θ) - 1)) ≤ C / (σ - θ) := by
                rw [← integral_const_mul] at hset_le; linarith
              linarith
            have h3 : σ * (1 - (m : ℝ) ^ (1 - σ)) / (σ - 1) ≤ σ * (1 / (σ - 1)) := by
              have hmpow : 0 ≤ (m : ℝ) ^ (1 - σ) := Real.rpow_nonneg hm_pos.le _
              have hnum : σ * (1 - (m : ℝ) ^ (1 - σ)) ≤ σ := by nlinarith
              have hdiv := div_le_div_of_nonneg_right hnum (show 0 ≤ σ - 1 by linarith)
              have hrhs : σ / (σ - 1) = σ * (1 / (σ - 1)) := by ring
              linarith
            nlinarith
  exact summable_of_sum_range_le (fun n => by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hbound

private def Fac (P : ℕ → Bool) (n : ℕ) : Set (ℕ →₀ ℕ) :=
  {e : ℕ →₀ ℕ | (e.prod fun p k => p ^ k) = n ∧ ∀ p ∈ e.support, 2 ≤ p ∧ P p}

private def FacS (P : ℕ → Bool) (S : Finset ℕ) (n : ℕ) : Set (ℕ →₀ ℕ) :=
  {e ∈ Fac P n | (e.support : Set ℕ) ⊆ (S : Set ℕ)}

private lemma fac_bounds {P : ℕ → Bool} {n : ℕ} (_hn : 1 ≤ n) {e : ℕ →₀ ℕ} (he : e ∈ Fac P n)
    {p : ℕ} (hp : p ∈ e.support) :
    2 ≤ p ∧ p ≤ n ∧ e p < n + 1 := by
  have hp2 : 2 ≤ p := (he.2 p hp).1
  have hep1 : 1 ≤ e p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have hprod_ge : p ^ e p ≤ e.prod fun q k => q ^ k := by
    rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hp]
    have hrest : 1 ≤ ∏ q ∈ e.support.erase p, q ^ e q := by
      refine Finset.one_le_prod fun q hq => ?_
      have hqmem : q ∈ e.support := Finset.mem_of_mem_erase hq
      have hq2 : 2 ≤ q := (he.2 q hqmem).1
      exact Nat.one_le_pow _ _ (by omega)
    exact Nat.le_mul_of_pos_right _ hrest
  rw [he.1] at hprod_ge
  have hp_le : p ≤ n := le_trans (Nat.le_self_pow (by omega) p) hprod_ge
  have hep_lt : e p < n + 1 := by
    have h2pow : e p < 2 ^ e p := Nat.lt_two_pow_self
    have hpow_le : 2 ^ e p ≤ p ^ e p := Nat.pow_le_pow_left hp2 _
    omega
  exact ⟨hp2, hp_le, hep_lt⟩

private lemma fac_finite_and_ncard (P : ℕ → Bool) (n : ℕ) (hn : 1 ≤ n) :
    (Fac P n).Finite ∧ (Fac P n).ncard = dP P n := by
  classical
  let FinSet := (Finset.univ : Finset (Fin (n - 1) → Fin (n + 1))).filter (fun f =>
    (∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val) = n ∧
    ∀ i, (f i).val ≠ 0 → P (i.val + 2))
  let toFinsupp : (Fin (n - 1) → Fin (n + 1)) → (ℕ →₀ ℕ) := fun f =>
    Finsupp.onFinset (Finset.Icc 2 n)
      (fun p => if h : 2 ≤ p ∧ p ≤ n then (f ⟨p - 2, by omega⟩).val else 0)
      (fun p hp => by
        by_contra hnot
        simp only [Finset.mem_Icc] at hnot
        simp [hnot] at hp)
  have himg : (FinSet.image toFinsupp : Set (ℕ →₀ ℕ)) = Fac P n := by
    ext e
    simp only [Finset.mem_coe, Finset.mem_image, FinSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨f, ⟨hprod, hP⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [Finsupp.prod]
        have hsupp_sub : (toFinsupp f).support ⊆ Finset.Icc 2 n := by
          intro p hp
          rw [Finsupp.mem_support_iff] at hp
          dsimp only [toFinsupp] at hp
          rw [Finsupp.onFinset_apply] at hp
          by_contra hnot
          rw [Finset.mem_Icc] at hnot
          simp [hnot] at hp
        rw [Finset.prod_subset hsupp_sub (fun p _ hp => by
          have h0 : toFinsupp f p = 0 := Finsupp.notMem_support_iff.mp hp
          simp [h0])]
        have hbij : (∏ p ∈ Finset.Icc 2 n, p ^ (toFinsupp f p)) =
            ∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val := by
          symm
          refine Finset.prod_bij (fun (i : Fin (n - 1)) _ => i.val + 2) ?_ ?_ ?_ ?_
          · intro i _; have := i.2; rw [Finset.mem_Icc]; omega
          · intro i _ j _ hij; exact Fin.ext (by omega)
          · intro p hp
            rw [Finset.mem_Icc] at hp
            refine ⟨⟨p - 2, by omega⟩, Finset.mem_univ _, show p - 2 + 2 = p by omega⟩
          · intro i _
            have hi := i.2
            have hcond : 2 ≤ i.val + 2 ∧ i.val + 2 ≤ n := by omega
            dsimp only [toFinsupp]
            rw [Finsupp.onFinset_apply]
            simp only [hcond, and_self, ↓reduceDIte]
            have hsub : (⟨i.val + 2 - 2, by omega⟩ : Fin (n - 1)) = i := Fin.ext (by simp)
            rw [hsub]
        rw [hbij, hprod]
      · intro p hp
        rw [Finsupp.mem_support_iff] at hp
        dsimp only [toFinsupp] at hp
        rw [Finsupp.onFinset_apply] at hp
        by_cases hc : 2 ≤ p ∧ p ≤ n
        · simp only [hc, and_self, ↓reduceDIte] at hp
          refine ⟨hc.1, ?_⟩
          have hPp := hP ⟨p - 2, by omega⟩ hp
          have heq : p - 2 + 2 = p := by omega
          rwa [heq] at hPp
        · simp only [hc, ↓reduceDIte] at hp
          exact False.elim (hp rfl)
    · intro he
      let f : Fin (n - 1) → Fin (n + 1) := fun i =>
        if hlt : e (i.val + 2) < n + 1 then ⟨e (i.val + 2), hlt⟩ else ⟨0, by omega⟩
      have hf_val : ∀ i : Fin (n - 1), (f i).val = e (i.val + 2) := by
        intro i
        by_cases h0 : e (i.val + 2) = 0
        · simp [f, h0]
        · have hmem : i.val + 2 ∈ e.support := Finsupp.mem_support_iff.mpr h0
          have hlt : e (i.val + 2) < n + 1 := (fac_bounds hn he hmem).2.2
          simp only [f, hlt, ↓reduceDIte]
      refine ⟨f, ⟨?_, ?_⟩, ?_⟩
      · have hsupp_sub : e.support ⊆ Finset.Icc 2 n := by
          intro p hp
          have hb := fac_bounds hn he hp
          rw [Finset.mem_Icc]; exact ⟨hb.1, hb.2.1⟩
        have h1 : (∏ i : Fin (n - 1), (i.val + 2) ^ (f i).val) =
            ∏ p ∈ Finset.Icc 2 n, p ^ e p := by
          refine Finset.prod_bij (fun (i : Fin (n - 1)) _ => i.val + 2) ?_ ?_ ?_ ?_
          · intro i _; have := i.2; rw [Finset.mem_Icc]; omega
          · intro i _ j _ hij; exact Fin.ext (by omega)
          · intro p hp
            rw [Finset.mem_Icc] at hp
            exact ⟨⟨p - 2, by omega⟩, Finset.mem_univ _, show p - 2 + 2 = p by omega⟩
          · intro i _; rw [hf_val i]
        rw [h1, ← Finset.prod_subset hsupp_sub (fun p _ hp => by
          have h0 : e p = 0 := Finsupp.notMem_support_iff.mp hp
          simp [h0])]
        exact he.1
      · intro i hi
        rw [hf_val i] at hi
        exact (he.2 _ (Finsupp.mem_support_iff.mpr hi)).2
      · ext p
        dsimp only [toFinsupp]
        rw [Finsupp.onFinset_apply]
        by_cases hc : 2 ≤ p ∧ p ≤ n
        · simp only [hc, and_self, ↓reduceDIte, hf_val]
          have : p - 2 + 2 = p := by omega
          rw [this]
        · simp only [hc, ↓reduceDIte]
          by_contra hne
          have hp : p ∈ e.support := Finsupp.mem_support_iff.mpr (Ne.symm hne)
          have hb := fac_bounds hn he hp
          exact hc ⟨hb.1, hb.2.1⟩
  have hinj : Set.InjOn toFinsupp (FinSet : Set (Fin (n - 1) → Fin (n + 1))) := by
    intro f₁ _ f₂ _ heq
    funext i
    have hi := i.2
    have hpt := congrArg (fun e : ℕ →₀ ℕ => e (i.val + 2)) heq
    dsimp only [toFinsupp] at hpt
    rw [Finsupp.onFinset_apply, Finsupp.onFinset_apply] at hpt
    have hc : 2 ≤ i.val + 2 ∧ i.val + 2 ≤ n := by omega
    simp only [hc, and_self, ↓reduceDIte] at hpt
    have hsub : (⟨i.val + 2 - 2, by omega⟩ : Fin (n - 1)) = i := Fin.ext (by simp)
    rw [hsub] at hpt
    exact Fin.ext hpt
  rw [← himg]
  refine ⟨Finset.finite_toSet _, ?_⟩
  rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]
  unfold dP
  have hn0 : n ≠ 0 := by omega
  simp [hn0, FinSet]

private lemma dS_le_dP (P : ℕ → Bool) (S : Finset ℕ) (n : ℕ) (hn : 1 ≤ n) :
    (FacS P S n).ncard ≤ dP P n := by
  have hfin := fac_finite_and_ncard P n hn
  rw [← hfin.2]
  exact Set.ncard_le_ncard (fun e he => he.1) hfin.1

private lemma dS_eq_dP_of_lt (P : ℕ → Bool) {S : Finset ℕ} {K n : ℕ}
    (hKS : Finset.range K ⊆ S) (hn1 : 1 ≤ n) (hnK : n < K) :
    (FacS P S n).ncard = dP P n := by
  have heq : FacS P S n = Fac P n := by
    ext e
    simp only [FacS, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro he p hp
    have hb := fac_bounds hn1 he hp
    exact hKS (Finset.mem_range.mpr (lt_of_le_of_lt hb.2.1 hnK))
  rw [heq, (fac_finite_and_ncard P n hn1).2]

private lemma finite_euler_product {P : ℕ → Bool} {C θ : ℝ} (hC : 1 ≤ C) (hθ0 : 0 < θ) (hθ1 : θ < 1 / 4)
    (hA : ∀ x : ℝ, 1 ≤ x → |AP P x - x| ≤ C * x ^ θ)
    {s : ℂ} (hs : 1 < s.re) (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p ∧ P p) :
    HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else ((FacS P S n).ncard : ℂ) * (n : ℂ) ^ (-s))
      (∏ p ∈ S, (1 - (p : ℂ) ^ (-s))⁻¹) := by
  classical
  have hnorm_sum : Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else (dP P n : ℝ) * (n : ℝ) ^ (-s.re)) :=
    summable_dP_rpow hC hθ0 hθ1 hA hs
  induction S using Finset.induction_on with
  | empty =>
      rw [Finset.prod_empty]
      have heq : (fun n : ℕ => if n = 0 then (0 : ℂ) else ((FacS P ∅ n).ncard : ℂ) * (n : ℂ) ^ (-s)) =
          fun n => if n = 1 then (1 : ℂ) else 0 := by
        ext n
        by_cases hn0 : n = 0
        · simp [hn0]
        · by_cases hn1 : n = 1
          · subst hn1
            have hset : FacS P ∅ 1 = {0} := by
              ext e
              simp only [FacS, Fac, Set.mem_ofPred_eq, Set.mem_singleton_iff, Finset.coe_empty,
                Set.subset_empty_iff, Finset.coe_eq_empty, Finsupp.support_eq_empty]
              constructor
              · rintro ⟨_, rfl⟩; rfl
              · rintro rfl; simp
            rw [hset]
            simp
          · have hset : FacS P ∅ n = ∅ := by
              ext e
              simp only [FacS, Fac, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
                Finset.coe_empty, Set.subset_empty_iff, Finset.coe_eq_empty, Finsupp.support_eq_empty]
              rintro ⟨⟨hprod, _⟩, rfl⟩
              simp at hprod
              exact hn1 hprod.symm
            rw [hset]
            simp [hn0, hn1]
      rw [heq]
      exact hasSum_ite_eq 1 (1 : ℂ)
  | insert p S hpS ih =>
      have hp2 : 2 ≤ p := (hS p (Finset.mem_insert_self _ _)).1
      have hpP : P p = true := (hS p (Finset.mem_insert_self _ _)).2
      have hS' : ∀ q ∈ S, 2 ≤ q ∧ P q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
      have hA_has := ih hS'
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
      have hp_norm_lt : ‖(p : ℂ) ^ (-s)‖ < 1 := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
        simp only [Complex.neg_re]
        exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < p by omega)) (by linarith)
      have hB_has : HasSum (fun k : ℕ => ((p : ℂ) ^ (-s)) ^ k) (1 - (p : ℂ) ^ (-s))⁻¹ :=
        hasSum_geometric_of_norm_lt_one hp_norm_lt
      let A_seq : ℕ → ℂ := fun n => if n = 0 then 0 else ((FacS P S n).ncard : ℂ) * (n : ℂ) ^ (-s)
      let B_seq : ℕ → ℂ := fun k => ((p : ℂ) ^ (-s)) ^ k
      have hA_norm : Summable (fun n : ℕ => ‖A_seq n‖) := by
        refine hnorm_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
        dsimp only [A_seq]
        by_cases hn0 : n = 0
        · simp [hn0]
        · simp only [hn0, ↓reduceIte, norm_mul, Complex.norm_natCast]
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast dS_le_dP P S n (by omega))
            (Real.rpow_nonneg hn_pos.le _)
      have hB_norm : Summable (fun k : ℕ => ‖B_seq k‖) := by
        have heq : (fun k : ℕ => ‖B_seq k‖) = fun k => ‖(p : ℂ) ^ (-s)‖ ^ k := by
          ext k; simp [B_seq]
        rw [heq]
        exact summable_geometric_of_lt_one (norm_nonneg _) hp_norm_lt
      have hA_has' : HasSum A_seq (∏ q ∈ S, (1 - (q : ℂ) ^ (-s))⁻¹) := hA_has
      have hB_has' : HasSum B_seq (1 - (p : ℂ) ^ (-s))⁻¹ := hB_has
      have hprod_has : HasSum (fun x : ℕ × ℕ => A_seq x.1 * B_seq x.2)
          ((∏ q ∈ S, (1 - (q : ℂ) ^ (-s))⁻¹) * (1 - (p : ℂ) ^ (-s))⁻¹) :=
        hA_has'.mul hB_has' (summable_mul_of_summable_norm hA_norm hB_norm)
      have hfib := hprod_has.tsum_fiberwise (fun x : ℕ × ℕ => x.1 * p ^ x.2)
      rw [Finset.prod_insert hpS, mul_comm]
      refine hfib.congr_fun fun m => ?_
      by_cases hm0 : m = 0
      · subst hm0
        simp only [↓reduceIte]
        have h0 : ∀ x : (fun y : ℕ × ℕ => y.1 * p ^ y.2) ⁻¹' {0}, A_seq x.1.1 * B_seq x.1.2 = 0 := by
          rintro ⟨⟨n, k⟩, hnk⟩
          have hpk0 : p ^ k ≠ 0 := pow_ne_zero k (by omega)
          have hn0 : n = 0 := by
            have : n * p ^ k = 0 := hnk
            exact (Nat.mul_eq_zero.mp this).resolve_right hpk0
          simp [A_seq, hn0]
        simp [h0]
      · simp only [hm0, ↓reduceIte]
        have hm1 : 1 ≤ m := by omega
        -- The fiber {(n, k) | n * p^k = m} is finite, bounded by k ≤ m
        let F_fin : Finset (ℕ × ℕ) :=
          ((Finset.range (m + 1)).filter (fun k => p ^ k ∣ m)).image (fun k => (m / p ^ k, k))
        have hsupp_fib : ∀ x : (fun y : ℕ × ℕ => y.1 * p ^ y.2) ⁻¹' {m}, x.1 ∈ F_fin := by
          rintro ⟨⟨n, k⟩, hnk⟩
          have hnk' : n * p ^ k = m := hnk
          have hk_lt : k < m + 1 := by
            have hn1 : 1 ≤ n := by
              by_contra h0
              have hn0 : n = 0 := by omega
              rw [hn0, zero_mul] at hnk'
              exact hm0 hnk'.symm
            have h1 : k < 2 ^ k := Nat.lt_two_pow_self
            have h2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp2 k
            have h3 : p ^ k ≤ n * p ^ k := Nat.le_mul_of_pos_left _ hn1
            omega
          have hdvd : p ^ k ∣ m := ⟨n, by rw [mul_comm, hnk']⟩
          rw [Finset.mem_image]
          refine ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hdvd⟩, ?_⟩
          have hdiv : m / p ^ k = n := by
            rw [← hnk', Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (pow_ne_zero k (by omega)))]
          exact Prod.ext hdiv rfl
        have hfib_fin : Set.Finite ((fun y : ℕ × ℕ => y.1 * p ^ y.2) ⁻¹' {m}) :=
          (Finset.finite_toSet F_fin).subset fun x hx => hsupp_fib ⟨x, hx⟩
        have htsum_eq : (∑' x : (fun y : ℕ × ℕ => y.1 * p ^ y.2) ⁻¹' {m}, A_seq x.1.1 * B_seq x.1.2) =
            ∑ k ∈ (Finset.range (m + 1)).filter (fun k => p ^ k ∣ m), A_seq (m / p ^ k) * B_seq k := by
          let _ : Fintype ((fun y : ℕ × ℕ => y.1 * p ^ y.2) ⁻¹' {m}) := hfib_fin.fintype
          rw [tsum_fintype]
          symm
          refine Finset.sum_bij (fun k hk =>
            ⟨(m / p ^ k, k), by
              have hdvd : p ^ k ∣ m := (Finset.mem_filter.mp hk).2
              exact Nat.div_mul_cancel hdvd⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro k₁ _ k₂ _ heq
            exact congrArg (fun x => x.1.2) heq
          · rintro ⟨⟨n, k⟩, hnk⟩ _
            have hmem := hsupp_fib ⟨(n, k), hnk⟩
            rcases Finset.mem_image.mp hmem with ⟨k', hk', heq⟩
            rcases Prod.mk.inj heq with ⟨hn_eq, hk_eq⟩
            subst hk_eq
            refine ⟨k', hk', ?_⟩
            apply Subtype.ext
            exact Prod.ext hn_eq rfl
          · intro _ _; rfl
        rw [htsum_eq]
        -- Each term A_seq (m / p^k) * B_seq k = (FacS P S (m/p^k)).ncard * m^(-s)
        have hterm_eq : ∀ k ∈ (Finset.range (m + 1)).filter (fun k => p ^ k ∣ m),
            A_seq (m / p ^ k) * B_seq k =
              ((FacS P S (m / p ^ k)).ncard : ℂ) * (m : ℂ) ^ (-s) := by
          intro k hk
          have hdvd : p ^ k ∣ m := (Finset.mem_filter.mp hk).2
          have hmul : (m / p ^ k) * p ^ k = m := Nat.div_mul_cancel hdvd
          have hq_ne : m / p ^ k ≠ 0 := by
            intro h0; rw [h0, zero_mul] at hmul; exact hm0 hmul.symm
          dsimp only [A_seq, B_seq]
          simp only [hq_ne, ↓reduceIte]
          rw [mul_assoc]
          congr 1
          have hpowC : ∀ j : ℕ, ((p : ℂ) ^ (-s)) ^ j = ((p ^ j : ℕ) : ℂ) ^ (-s) := by
            intro j
            induction j with
            | zero => simp
            | succ j ihj =>
                rw [pow_succ, ihj, pow_succ]
                have h1 : (0 : ℝ) ≤ ((p ^ j : ℕ) : ℝ) := Nat.cast_nonneg _
                have h2 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
                rw [← Complex.ofReal_natCast (p ^ j), ← Complex.ofReal_natCast p,
                  ← Complex.mul_cpow_ofReal_nonneg h1 h2, ← Complex.ofReal_mul, ← Nat.cast_mul,
                  Complex.ofReal_natCast]
          have hmul_cpow : ((m / p ^ k : ℕ) : ℂ) ^ (-s) * ((p ^ k : ℕ) : ℂ) ^ (-s) = (m : ℂ) ^ (-s) := by
            have h1 : (0 : ℝ) ≤ ((m / p ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
            have h2 : (0 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
            rw [← Complex.ofReal_natCast (m / p ^ k), ← Complex.ofReal_natCast (p ^ k),
              ← Complex.mul_cpow_ofReal_nonneg h1 h2, ← Complex.ofReal_mul, ← Nat.cast_mul, hmul,
              Complex.ofReal_natCast]
          rw [hpowC k, hmul_cpow]
        rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul]
        congr 1
        -- Bijection: FacS P (insert p S) m ≃ Σ k ∈ filter, FacS P S (m / p^k)
        have hcard_eq : (FacS P (insert p S) m).ncard =
            ∑ k ∈ (Finset.range (m + 1)).filter (fun k => p ^ k ∣ m), (FacS P S (m / p ^ k)).ncard := by
          have hfin_lhs : (FacS P (insert p S) m).Finite :=
            (fac_finite_and_ncard P m hm1).1.subset fun _ he => he.1
          have hfin_rhs : ∀ k ∈ (Finset.range (m + 1)).filter (fun k => p ^ k ∣ m),
              (FacS P S (m / p ^ k)).Finite := by
            intro k hk
            have hmul : (m / p ^ k) * p ^ k = m := Nat.div_mul_cancel (Finset.mem_filter.mp hk).2
            have hq1 : 1 ≤ m / p ^ k := by
              by_contra h0
              have hq0 : m / p ^ k = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
              rw [hq0, zero_mul] at hmul
              exact hm0 hmul.symm
            exact (fac_finite_and_ncard P (m / p ^ k) hq1).1.subset fun _ he => he.1
          let split_k : (ℕ →₀ ℕ) → ℕ := fun e => e p
          have hmaps : ∀ e ∈ hfin_lhs.toFinset,
              split_k e ∈ (Finset.range (m + 1)).filter (fun k => p ^ k ∣ m) := by
            intro e he
            have he' : e ∈ FacS P (insert p S) m := hfin_lhs.mem_toFinset.mp he
            have hk_dvd : p ^ e p ∣ m := by
              rw [← he'.1.1]
              by_cases hmem : p ∈ e.support
              · rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hmem]
                exact dvd_mul_right _ _
              · have h0 : e p = 0 := Finsupp.notMem_support_iff.mp hmem
                simp [h0]
            have hk_lt : e p < m + 1 := by
              by_cases hmem : p ∈ e.support
              · exact (fac_bounds hm1 he'.1 hmem).2.2
              · have h0 : e p = 0 := Finsupp.notMem_support_iff.mp hmem
                omega
            exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hk_dvd⟩
          have h1 : (FacS P (insert p S) m).ncard = hfin_lhs.toFinset.card :=
            Set.ncard_eq_toFinset_card _ hfin_lhs
          rw [h1, Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hmaps]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [← Finset.card_eq_sum_ones, Set.ncard_eq_toFinset_card _ (hfin_rhs k hk)]
          refine Finset.card_bij (fun e _ => e.erase p) ?_ ?_ ?_
          · intro e he
            have he' : e ∈ FacS P (insert p S) m := hfin_lhs.mem_toFinset.mp (Finset.mem_filter.mp he).1
            have hep : e p = k := (Finset.mem_filter.mp he).2
            rw [(hfin_rhs k hk).mem_toFinset]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · have hprod_split : (e.erase p).prod (fun q r => q ^ r) * p ^ k = m := by
                rw [← he'.1.1, ← hep]
                by_cases hmem : p ∈ e.support
                · rw [Finsupp.prod, Finsupp.prod, Finsupp.support_erase, mul_comm,
                    ← Finset.mul_prod_erase _ _ hmem]
                  congr 1
                  refine Finset.prod_congr rfl fun q hq => ?_
                  rw [Finsupp.erase_ne (Finset.ne_of_mem_erase hq)]
                · have h0 : e p = 0 := Finsupp.notMem_support_iff.mp hmem
                  have her : e.erase p = e := Finsupp.erase_of_notMem_support hmem
                  rw [her, h0, pow_zero, mul_one]
              rw [← hprod_split, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero (pow_ne_zero k (by omega)))]
            · intro q hq
              have hq' : q ∈ e.support := by
                rw [Finsupp.support_erase] at hq; exact Finset.mem_of_mem_erase hq
              exact he'.1.2 q hq'
            · intro q hq
              have hq' : q ∈ (e.erase p).support := hq
              rw [Finsupp.support_erase, Finset.mem_erase] at hq'
              have hmem_ins : q ∈ insert p S := he'.2 hq'.2
              exact (Finset.mem_insert.mp hmem_ins).resolve_left hq'.1
          · intro e₁ he₁ e₂ he₂ heq
            have hep₁ : e₁ p = k := (Finset.mem_filter.mp he₁).2
            have hep₂ : e₂ p = k := (Finset.mem_filter.mp he₂).2
            ext q
            by_cases hqp : q = p
            · subst hqp; rw [hep₁, hep₂]
            · have := congrArg (fun f : ℕ →₀ ℕ => f q) heq
              rwa [Finsupp.erase_ne hqp, Finsupp.erase_ne hqp] at this
          · intro e' he'
            have he'' : e' ∈ FacS P S (m / p ^ k) := (hfin_rhs k hk).mem_toFinset.mp he'
            have hp_not_supp : p ∉ e'.support := fun hmem => hpS (he''.2 hmem)
            let e : ℕ →₀ ℕ := e' + Finsupp.single p k
            have hep : e p = k := by
              simp [e, Finsupp.notMem_support_iff.mp hp_not_supp]
            have her : e.erase p = e' := by
              ext q
              by_cases hqp : q = p
              · subst hqp; simp [Finsupp.notMem_support_iff.mp hp_not_supp]
              · simp [e, Finsupp.erase_ne hqp]
            refine ⟨e, Finset.mem_filter.mpr ⟨hfin_lhs.mem_toFinset.mpr ⟨⟨?_, ?_⟩, ?_⟩, hep⟩, her⟩
            · have hdisj : Disjoint e'.support (Finsupp.single p k).support := by
                rw [Finset.disjoint_right]
                intro q hq
                have hqp : q = p := Finsupp.support_single_subset hq |> Finset.mem_singleton.mp
                subst hqp; exact hp_not_supp
              rw [Finsupp.prod_add_index_of_disjoint hdisj, he''.1.1, Finsupp.prod_single_index (pow_zero p)]
              exact Nat.div_mul_cancel (Finset.mem_filter.mp hk).2
            · intro q hq
              by_cases hqp : q = p
              · rw [hqp]; exact ⟨hp2, hpP⟩
              · have hq' : q ∈ e'.support := by
                  rw [Finsupp.mem_support_iff] at hq ⊢
                  change e' q + Finsupp.single p k q ≠ 0 at hq
                  rw [Finsupp.single_eq_of_ne hqp, add_zero] at hq
                  exact hq
                exact he''.1.2 q hq'
            · intro q hq
              have hq' : q ∈ e.support := hq
              by_cases hqp : q = p
              · rw [hqp]; exact Finset.mem_insert_self p S
              · have hq'' : q ∈ e'.support := by
                  rw [Finsupp.mem_support_iff] at hq' ⊢
                  change e' q + Finsupp.single p k q ≠ 0 at hq'
                  rw [Finsupp.single_eq_of_ne hqp, add_zero] at hq'
                  exact hq'
                exact Finset.mem_insert_of_mem (he''.2 hq'')
        exact_mod_cast hcard_eq

end SB1Aux

theorem Conjectures.TriangleLogSaving.SB1 : (let d : (ℕ → Bool) → ℕ → ℕ := fun P n =>
  if n = 0 then 0 else
   ((Finset.univ : Finset (Fin (n-1) → Fin (n+1))).filter (fun f =>
     (∏ i : Fin (n-1), (i.val+2)^(f i).val) = n ∧
     ∀ i, (f i).val ≠ 0 → P (i.val+2))).card
let A : (ℕ → Bool) → ℝ → ℝ := fun P x => ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (d P n : ℝ)
let f : (ℕ → Bool) → ℂ → ℝ → ℂ := fun P s x => ((A P x - x : ℝ):ℂ)*(x:ℂ)^(-s-1)
let F : (ℕ → Bool) → ℕ → ℂ → ℂ := fun P M s => s+s*(s-1)*
  ∫ x in Set.Ici (1:ℝ), if M = 0 ∨ x ≤ (M:ℝ) then f P s x else 0
∀ (P : ℕ → Bool) (C θ : ℝ), 1 ≤ C → 0 < θ → θ < 1/4 →
(∀ x : ℝ, 1 ≤ x → |A P x - x| ≤ C*x^θ) →
F P 0 1 = 1 ∧ ∀ s : ℂ, θ < s.re →
  MeasureTheory.IntegrableOn (f P s) (Set.Ici 1) ∧ DifferentiableAt ℂ (F P 0) s ∧
  (1 < s.re → ∃ Z : ℂ, Z ≠ 0 ∧ F P 0 s = (s-1)*Z ∧
    HasSum (fun n : ℕ => if n = 0 then (0:ℂ) else (d P n : ℂ)*(n:ℂ)^(-s)) Z ∧
    HasProd (fun p : ℕ => if 2 ≤ p ∧ P p then (1-(p:ℂ)^(-s))⁻¹ else 1) Z) ∧
  ∀ M : ℕ, 1 ≤ M →
    let u := s.re-θ
    let B := C*(M:ℝ)^(-u)/u
    DifferentiableAt ℂ (F P M) s ∧
    ‖F P 0 s-F P M s‖ ≤ B*‖s*(s-1)‖ ∧
    ‖deriv (F P 0) s - deriv (F P M) s‖ ≤ B*(‖2*s-1‖ + ‖s*(s-1)‖*(Real.log M + 1/u))) := by
  dsimp only
  intro P C θ hC hθ0 hθ1 hA
  change SB1Aux.FP P 0 1 = 1 ∧ _
  refine ⟨by simp [SB1Aux.FP], fun s hs => ?_⟩
  have hf_int : IntegrableOn (SB1Aux.fP P s) (Set.Ici 1) volume := SB1Aux.integrableOn_fP hA hs
  have hF0_deriv := SB1Aux.hasDerivAt_FP hA 0 hs
  refine ⟨hf_int, hF0_deriv.differentiableAt, ?_, ?_⟩
  · -- Part 1: 1 < s.re → Z ≠ 0, F P 0 s = (s - 1) * Z, HasSum, HasProd
    intro hs1
    have hnorm_sum := SB1Aux.summable_dP_rpow hC hθ0 hθ1 hA hs1
    have hC_sum : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else (SB1Aux.dP P n : ℂ) * (n : ℂ) ^ (-s)) := by
      refine Summable.of_norm ?_
      refine hnorm_sum.congr fun n => ?_
      by_cases hn0 : n = 0
      · simp [hn0]
      · simp only [hn0, ↓reduceIte, norm_mul, Complex.norm_natCast]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
    set Z : ℂ := ∑' n : ℕ, if n = 0 then (0 : ℂ) else (SB1Aux.dP P n : ℂ) * (n : ℂ) ^ (-s) with hZ_def
    have hZ_hasSum : HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else (SB1Aux.dP P n : ℂ) * (n : ℂ) ^ (-s)) Z :=
      hC_sum.hasSum
    -- Prove F P 0 s = (s - 1) * Z
    have hs_ne : s ≠ 0 := by intro h0; rw [h0, Complex.zero_re] at hs1; linarith
    have hs1_ne : s - 1 ≠ 0 := by
      intro h0
      have : s = 1 := sub_eq_zero.mp h0
      rw [this, Complex.one_re] at hs1; linarith
    have hF0_eq : SB1Aux.FP P 0 s = (s - 1) * Z := by
      have htend_lhs : Tendsto (fun N : ℕ => s * ∫ x in Set.Ioc (1 : ℝ) (N : ℝ), SB1Aux.fP P s x)
          atTop (𝓝 (s * ∫ x in Set.Ici (1 : ℝ), SB1Aux.fP P s x)) := by
        rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
        refine Tendsto.const_mul s ?_
        have hdom : IntegrableOn (fun x : ℝ => ‖SB1Aux.fP P s x‖) (Set.Ioi 1) volume :=
          (hf_int.mono_set Set.Ioi_subset_Ici_self).norm
        have hind : ∀ N : ℕ, (∫ x in Set.Ioc (1 : ℝ) (N : ℝ), SB1Aux.fP P s x) =
            ∫ x in Set.Ioi (1 : ℝ), Set.indicator (Set.Iic (N : ℝ)) (SB1Aux.fP P s) x := by
          intro N
          rw [setIntegral_indicator measurableSet_Iic]
          have hinter : Set.Ioi (1 : ℝ) ∩ Set.Iic (N : ℝ) = Set.Ioc (1 : ℝ) (N : ℝ) := rfl
          rw [hinter]
        simp_rw [hind]
        refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖SB1Aux.fP P s x‖)
          (Filter.Eventually.of_forall fun N => ((SB1Aux.measurable_fP P s).indicator measurableSet_Iic).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun N => Filter.Eventually.of_forall fun x => by
            by_cases hx : x ≤ (N : ℝ)
            · simp [Set.indicator, hx]
            · simp [Set.indicator, hx, norm_nonneg])
          hdom ?_
        filter_upwards with x
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (⌈x⌉₊)] with N hN
        have hxN : x ≤ (N : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast hN)
        simp [Set.indicator, hxN]
      have htend_rhs : Tendsto (fun N : ℕ => s * ∫ x in Set.Ioc (1 : ℝ) (N : ℝ), SB1Aux.fP P s x)
          atTop (𝓝 (Z - s / (s - 1))) := by
        have hsum_t : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1),
            if n = 0 then (0 : ℂ) else (SB1Aux.dP P n : ℂ) * (n : ℂ) ^ (-s)) atTop (𝓝 Z) :=
          hZ_hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
        have hAP_t : Tendsto (fun N : ℕ => ((SB1Aux.AP P N : ℝ) : ℂ) * (N : ℂ) ^ (-s)) atTop (𝓝 0) := by
          refine squeeze_zero_norm' (a := fun N : ℕ => (N : ℝ) ^ (1 - s.re) + C * (N : ℝ) ^ (θ - s.re)) ?_ ?_
          · filter_upwards [eventually_ge_atTop 1] with N hN
            have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
            have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_natCast,
              Complex.norm_cpow_eq_rpow_re_of_pos hNpos, Complex.neg_re]
            have hAP_nonneg : 0 ≤ SB1Aux.AP P N := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
            rw [abs_of_nonneg hAP_nonneg]
            have hAm : SB1Aux.AP P N ≤ (N : ℝ) + C * (N : ℝ) ^ θ := by
              have hAN : |SB1Aux.AP P N - (N : ℝ)| ≤ C * (N : ℝ) ^ θ := hA N hN1
              have := (abs_le.mp hAN).2; linarith
            calc
              SB1Aux.AP P N * (N : ℝ) ^ (-s.re) ≤ ((N : ℝ) + C * (N : ℝ) ^ θ) * (N : ℝ) ^ (-s.re) :=
                mul_le_mul_of_nonneg_right hAm (Real.rpow_nonneg hNpos.le _)
              _ = (N : ℝ) ^ (1 - s.re) + C * (N : ℝ) ^ (θ - s.re) := by
                rw [add_mul, mul_assoc]
                have ha : (N : ℝ) * (N : ℝ) ^ (-s.re) = (N : ℝ) ^ (1 - s.re) := by
                  conv_lhs => lhs; rw [← Real.rpow_one (N : ℝ)]
                  rw [← Real.rpow_add hNpos, sub_eq_add_neg]
                have hb : (N : ℝ) ^ θ * (N : ℝ) ^ (-s.re) = (N : ℝ) ^ (θ - s.re) := by
                  rw [← Real.rpow_add hNpos, sub_eq_add_neg]
                rw [ha, hb]
          · have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 - s.re)) atTop (𝓝 0) := by
              have ht := (tendsto_rpow_neg_atTop (show 0 < s.re - 1 by linarith)).comp tendsto_natCast_atTop_atTop
              refine ht.congr fun N => ?_
              simp only [Function.comp_apply]
              congr 1; ring
            have h2 : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (θ - s.re)) atTop (𝓝 0) := by
              have ht := ((tendsto_rpow_neg_atTop (show 0 < s.re - θ by linarith)).comp
                tendsto_natCast_atTop_atTop).const_mul C
              have ht' : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-(s.re - θ))) atTop (𝓝 0) := by
                simpa using ht
              refine ht'.congr fun N => ?_
              congr 2; ring
            simpa using h1.add h2
        have hNpow_t : Tendsto (fun N : ℕ => (N : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
          refine squeeze_zero_norm' (a := fun N : ℕ => (N : ℝ) ^ (1 - s.re)) ?_ ?_
          · filter_upwards [eventually_ge_atTop 1] with N hN
            have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
            simp
          · have ht := (tendsto_rpow_neg_atTop (show 0 < s.re - 1 by linarith)).comp tendsto_natCast_atTop_atTop
            refine ht.congr fun N => ?_
            simp only [Function.comp_apply]
            congr 1; ring
        have hcomb : Tendsto (fun N : ℕ =>
            (∑ n ∈ Finset.range (N + 1), if n = 0 then (0 : ℂ) else (SB1Aux.dP P n : ℂ) * (n : ℂ) ^ (-s)) -
            ((SB1Aux.AP P N : ℝ) : ℂ) * (N : ℂ) ^ (-s) -
            s * ((1 - (N : ℂ) ^ (1 - s)) / (s - 1))) atTop (𝓝 (Z - s / (s - 1))) := by
          have h3 : Tendsto (fun N : ℕ => s * ((1 - (N : ℂ) ^ (1 - s)) / (s - 1))) atTop (𝓝 (s / (s - 1))) := by
            have := (((tendsto_const_nhds (x := (1 : ℂ))).sub hNpow_t).div_const (s - 1)).const_mul s
            simpa [div_eq_mul_inv] using this
          simpa using (hsum_t.sub hAP_t).sub h3
        refine hcomb.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with N hN
        have hC_eq := SB1Aux.integral_Ioc_AP_eq P hs_ne N hN
        have hX_eq := SB1Aux.integral_Ioc_x_cpow_eq hs1_ne N hN
        have hint_fN : IntegrableOn (SB1Aux.fP P s) (Set.Ioc (1 : ℝ) (N : ℝ)) volume :=
          hf_int.mono_set (Set.Ioc_subset_Ioi_self.trans Set.Ioi_subset_Ici_self)
        have hint_xN : IntegrableOn (fun x : ℝ => (x : ℂ) * (x : ℂ) ^ (-s - 1))
            (Set.Ioc (1 : ℝ) (N : ℝ)) volume := by
          have hdom : IntegrableOn (fun x : ℝ => (x : ℂ) * (x : ℂ) ^ (-s - 1))
              (Set.Ioi (1 : ℝ)) volume := by
            refine (integrableOn_Ioi_rpow_of_lt (a := -s.re) (c := 1) (by linarith) zero_lt_one).mono'
              (Complex.measurable_ofReal.mul (SB1Aux.measurable_ofReal_cpow _)).aestronglyMeasurable ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
            have hxpos : 0 < x := by linarith [Set.mem_Ioi.mp hx]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hxpos,
              Complex.norm_cpow_eq_rpow_re_of_pos hxpos]
            have hre : (-s - 1).re = -s.re - 1 := by simp
            rw [hre]
            conv_lhs => lhs; rw [← Real.rpow_one x]
            rw [← Real.rpow_add hxpos]
            have : (1 : ℝ) + (-s.re - 1) = -s.re := by ring
            rw [this]
          exact hdom.mono_set Set.Ioc_subset_Ioi_self
        have hadd : (∫ x in Set.Ioc (1 : ℝ) (N : ℝ), ((SB1Aux.AP P x : ℝ) : ℂ) * (x : ℂ) ^ (-s - 1)) =
            (∫ x in Set.Ioc (1 : ℝ) (N : ℝ), SB1Aux.fP P s x) +
              (∫ x in Set.Ioc (1 : ℝ) (N : ℝ), (x : ℂ) * (x : ℂ) ^ (-s - 1)) := by
          rw [← integral_add hint_fN hint_xN]
          congr 1; ext x; unfold SB1Aux.fP; push_cast; ring
        have hrange_eq : (∑ n ∈ Finset.range (N + 1), if n = 0 then (0 : ℂ) else (SB1Aux.dP P n : ℂ) * (n : ℂ) ^ (-s)) =
            ∑ n ∈ Finset.Icc 1 N, (SB1Aux.dP P n : ℂ) * (n : ℂ) ^ (-s) := by
          have hsplit : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
            ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hsplit, Finset.sum_insert (by simp)]
          simp only [↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
          simp [hn0]
        rw [hrange_eq]
        rw [hadd, mul_add, hX_eq] at hC_eq
        linear_combination -hC_eq
      have hI_eq : s * (∫ x in Set.Ici (1 : ℝ), SB1Aux.fP P s x) = Z - s / (s - 1) :=
        tendsto_nhds_unique htend_lhs htend_rhs
      unfold SB1Aux.FP
      simp only [true_or, ↓reduceIte]
      have hcalc : s + s * (s - 1) * (∫ x in Set.Ici (1 : ℝ), SB1Aux.fP P s x) =
          s + (s - 1) * (s * ∫ x in Set.Ici (1 : ℝ), SB1Aux.fP P s x) := by ring
      rw [hcalc, hI_eq]
      field_simp [hs1_ne]
      ring
    -- Prove HasProd for Euler product
    have hEuler : HasProd (fun p : ℕ => if 2 ≤ p ∧ P p then (1 - (p : ℂ) ^ (-s))⁻¹ else 1) Z := by
      rw [HasProd, Metric.tendsto_nhds]
      intro ε hε
      have htail_t : Tendsto (fun K : ℕ => ∑' n : ℕ, if n < K then (0 : ℝ) else
          if n = 0 then (0 : ℝ) else (SB1Aux.dP P n : ℝ) * (n : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
        have heq : ∀ K : ℕ, (∑' n : ℕ, if n < K then (0 : ℝ) else
            if n = 0 then (0 : ℝ) else (SB1Aux.dP P n : ℝ) * (n : ℝ) ^ (-s.re)) =
            (∑' n : ℕ, if n = 0 then (0 : ℝ) else (SB1Aux.dP P n : ℝ) * (n : ℝ) ^ (-s.re)) -
            (∑ n ∈ Finset.range K, if n = 0 then (0 : ℝ) else (SB1Aux.dP P n : ℝ) * (n : ℝ) ^ (-s.re)) := by
          intro K
          have hsplit := hnorm_sum.sum_add_tsum_compl (s := Finset.range K)
          have hcompl : (∑' n : ((Finset.range K : Set ℕ)ᶜ : Set ℕ),
              if n.1 = 0 then (0 : ℝ) else (SB1Aux.dP P n.1 : ℝ) * (n.1 : ℝ) ^ (-s.re)) =
              ∑' n : ℕ, if n < K then (0 : ℝ) else
                if n = 0 then (0 : ℝ) else (SB1Aux.dP P n : ℝ) * (n : ℝ) ^ (-s.re) := by
            rw [← tsum_subtype_eq_of_support_subset (s := (Finset.range K : Set ℕ)ᶜ)]
            · refine tsum_congr fun n => ?_
              have hnot : ¬(n.1 < K) := by simpa [Finset.mem_range] using n.2
              simp [hnot]
            · intro n hn
              simp only [Function.mem_support, ne_eq] at hn
              by_contra hmem
              have hlt : n < K := by simpa [Finset.mem_range] using hmem
              simp [hlt] at hn
          rw [hcompl] at hsplit
          linarith
        simp_rw [heq]
        have hsub := tendsto_const_nhds (x := ∑' n : ℕ,
            if n = 0 then (0 : ℝ) else (SB1Aux.dP P n : ℝ) * (n : ℝ) ^ (-s.re)) |>.sub
          hnorm_sum.hasSum.tendsto_sum_nat
        simpa [sub_self] using hsub
      obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htail_t ε hε)
      have hK_lt : (∑' n : ℕ, if n < K then (0 : ℝ) else
          if n = 0 then (0 : ℝ) else (SB1Aux.dP P n : ℝ) * (n : ℝ) ^ (-s.re)) < ε := by
        have h1 := hK K le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (tsum_nonneg fun n => by split_ifs <;> positivity)] at h1
        exact h1
      change ∀ᶠ S : Finset ℕ in Filter.atTop,
        dist (∏ p ∈ S, if 2 ≤ p ∧ P p = true then (1 - (p : ℂ) ^ (-s))⁻¹ else 1) Z < ε
      rw [Filter.eventually_atTop]
      refine ⟨Finset.range K, fun S hKS => ?_⟩
      let S' : Finset ℕ := S.filter (fun p => 2 ≤ p ∧ P p)
      have hprod_eq : (∏ p ∈ S, if 2 ≤ p ∧ P p then (1 - (p : ℂ) ^ (-s))⁻¹ else 1) =
          ∏ p ∈ S', (1 - (p : ℂ) ^ (-s))⁻¹ := by
        rw [Finset.prod_filter]
      rw [hprod_eq, dist_eq_norm]
      have hS'_has := SB1Aux.finite_euler_product hC hθ0 hθ1 hA hs1 S' (fun p hp => (Finset.mem_filter.mp hp).2)
      have hdiff_has : HasSum (fun n : ℕ =>
          (if n = 0 then (0 : ℂ) else ((SB1Aux.FacS P S' n).ncard : ℂ) * (n : ℂ) ^ (-s)) -
          (if n = 0 then (0 : ℂ) else (SB1Aux.dP P n : ℂ) * (n : ℂ) ^ (-s)))
          ((∏ p ∈ S', (1 - (p : ℂ) ^ (-s))⁻¹) - Z) :=
        hS'_has.sub hZ_hasSum
      have hdiff_norm : Summable (fun n : ℕ => ‖(if n = 0 then (0 : ℂ) else ((SB1Aux.FacS P S' n).ncard : ℂ) * (n : ℂ) ^ (-s)) -
          (if n = 0 then (0 : ℂ) else (SB1Aux.dP P n : ℂ) * (n : ℂ) ^ (-s))‖) := by
        refine hnorm_sum.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
        by_cases hn0 : n = 0
        · simp [hn0]
        · simp only [hn0, ↓reduceIte, ← sub_mul, norm_mul]
          have hn1 : 1 ≤ n := by omega
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
          rw [← Complex.ofReal_natCast n, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
          have hle : (SB1Aux.FacS P S' n).ncard ≤ SB1Aux.dP P n := SB1Aux.dS_le_dP P S' n hn1
          have hnorm_sub : ‖((SB1Aux.FacS P S' n).ncard : ℂ) - (SB1Aux.dP P n : ℂ)‖ ≤ (SB1Aux.dP P n : ℝ) := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs]
            have hleR : ((SB1Aux.FacS P S' n).ncard : ℝ) ≤ (SB1Aux.dP P n : ℝ) := by exact_mod_cast hle
            rw [abs_of_nonpos (by linarith)]
            linarith [show (0 : ℝ) ≤ ((SB1Aux.FacS P S' n).ncard : ℝ) by positivity]
          exact mul_le_mul_of_nonneg_right hnorm_sub (Real.rpow_nonneg hn_pos.le _)
      have htsum_tail_sum : Summable (fun n : ℕ => if n < K then (0 : ℝ) else
          if n = 0 then (0 : ℝ) else (SB1Aux.dP P n : ℝ) * (n : ℝ) ^ (-s.re)) :=
        hnorm_sum.of_nonneg_of_le
          (fun n => by
            split_ifs
            · exact le_rfl
            · exact le_rfl
            · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (fun n => by
            split_ifs
            · exact le_rfl
            · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            · exact le_rfl
            · exact le_rfl)
      have hnorm_le : ‖(∏ p ∈ S', (1 - (p : ℂ) ^ (-s))⁻¹) - Z‖ ≤
          ∑' n : ℕ, if n < K then (0 : ℝ) else
            if n = 0 then (0 : ℝ) else (SB1Aux.dP P n : ℝ) * (n : ℝ) ^ (-s.re) := by
        rw [← hdiff_has.tsum_eq]
        refine (norm_tsum_le_tsum_norm hdiff_norm).trans ?_
        refine hdiff_norm.tsum_le_tsum (fun n => ?_) htsum_tail_sum
        by_cases hn0 : n = 0
        · simp [hn0]
        · have hn1 : 1 ≤ n := by omega
          by_cases hnK : n < K
          · have hFacS_eq : SB1Aux.FacS P S' n = SB1Aux.FacS P S n := by
              ext e
              simp only [SB1Aux.FacS, Set.mem_ofPred_eq, S']
              constructor
              · rintro ⟨he, hsub⟩; exact ⟨he, fun p hp => (Finset.mem_filter.mp (hsub hp)).1⟩
              · rintro ⟨he, hsub⟩; exact ⟨he, fun p hp => Finset.mem_filter.mpr ⟨hsub hp, he.2 p hp⟩⟩
            have hcard_eq : (SB1Aux.FacS P S' n).ncard = SB1Aux.dP P n := by
              rw [hFacS_eq]
              exact SB1Aux.dS_eq_dP_of_lt P hKS hn1 hnK
            simp [hn0, hnK, hcard_eq]
          · simp only [hn0, hnK, ↓reduceIte, ← sub_mul, norm_mul]
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
            rw [← Complex.ofReal_natCast n, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, Complex.neg_re]
            have hle : (SB1Aux.FacS P S' n).ncard ≤ SB1Aux.dP P n := SB1Aux.dS_le_dP P S' n hn1
            have hnorm_sub : ‖((SB1Aux.FacS P S' n).ncard : ℂ) - (SB1Aux.dP P n : ℂ)‖ ≤ (SB1Aux.dP P n : ℝ) := by
              rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
                Complex.norm_real, Real.norm_eq_abs]
              have hleR : ((SB1Aux.FacS P S' n).ncard : ℝ) ≤ (SB1Aux.dP P n : ℝ) := by exact_mod_cast hle
              rw [abs_of_nonpos (by linarith)]
              linarith [show (0 : ℝ) ≤ ((SB1Aux.FacS P S' n).ncard : ℝ) by positivity]
            exact mul_le_mul_of_nonneg_right hnorm_sub (Real.rpow_nonneg hn_pos.le _)
      exact lt_of_le_of_lt hnorm_le hK_lt
    -- Prove Z ≠ 0 via Complex.exp of convergent log series
    have hZ_ne : Z ≠ 0 := by
      let g : ℕ → ℂ := fun p => if 2 ≤ p ∧ P p then -Complex.log (1 - (p : ℂ) ^ (-s)) else 0
      have hg_sum : Summable g := by
        refine Summable.of_norm ?_
        refine (hnorm_sum.mul_left 2).of_nonneg_of_le (fun _ => norm_nonneg _) fun p => ?_
        dsimp only [g]
        by_cases hp : 2 ≤ p ∧ P p = true
        · have hp0 : p ≠ 0 := by omega
          simp only [hp, and_self, hp0, ↓reduceIte]
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
          have hnorm_p : ‖(p : ℂ) ^ (-s)‖ = (p : ℝ) ^ (-s.re) := by
            rw [← Complex.ofReal_natCast p, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
          have hnorm_half : ‖(p : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
            rw [hnorm_p]
            have h1 : (p : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-s.re) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.1) (by linarith)
            have h2 : (2 : ℝ) ^ (-s.re) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            have h3 : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
            exact h1.trans (h2.trans h3.le)
          have hlog := SB1Aux.norm_log_one_sub_le hnorm_half
          rw [hnorm_p] at hlog
          rw [norm_neg]
          have hd1 : 1 ≤ SB1Aux.dP P p := by
            have hmem : Finsupp.single p 1 ∈ SB1Aux.Fac P p := by
              refine ⟨?_, ?_⟩
              · rw [Finsupp.prod_single_index (pow_zero p), pow_one]
              · intro q hq
                have hqp : q = p := Finset.mem_singleton.mp (Finsupp.support_single_subset hq)
                subst hqp; exact hp
            have hfin := SB1Aux.fac_finite_and_ncard P p (by omega)
            rw [← hfin.2]
            exact Set.ncard_pos hfin.1 |>.mpr ⟨_, hmem⟩
          have hd1R : (1 : ℝ) ≤ (SB1Aux.dP P p : ℝ) := by exact_mod_cast hd1
          have hpr : 0 ≤ (p : ℝ) ^ (-s.re) := Real.rpow_nonneg hp_pos.le _
          nlinarith
        · simp only [hp, ↓reduceIte, norm_zero]
          split_ifs
          · norm_num
          · exact mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _)
              (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      have hexp_tend : Tendsto (fun S : Finset ℕ => ∏ p ∈ S,
          if 2 ≤ p ∧ P p then (1 - (p : ℂ) ^ (-s))⁻¹ else 1) atTop (𝓝 (Complex.exp (∑' p : ℕ, g p))) := by
        have h1 := (Complex.continuous_exp.tendsto _).comp hg_sum.hasSum
        refine h1.congr fun S => ?_
        simp only [Function.comp_apply, Complex.exp_sum]
        refine Finset.prod_congr rfl fun p _ => ?_
        dsimp only [g]
        split_ifs with hp
        · have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
          have hlt1 : ‖(p : ℂ) ^ (-s)‖ < 1 := by
            rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, Complex.neg_re]
            exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < p by omega)) (by linarith)
          have hne0 : (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := by
            intro h0
            have : (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp h0).symm
            rw [this, norm_one] at hlt1; exact lt_irrefl 1 hlt1
          rw [Complex.exp_neg, Complex.exp_log hne0]
        · exact Complex.exp_zero
      have hZ_eq_exp : Z = Complex.exp (∑' p : ℕ, g p) :=
        tendsto_nhds_unique hEuler hexp_tend
      rw [hZ_eq_exp]
      exact Complex.exp_ne_zero _
    exact ⟨Z, hZ_ne, hF0_eq, hZ_hasSum, hEuler⟩
  · -- Part 2: Cutoff M ≥ 1 differentiability and explicit value + derivative tail bounds
    intro M hM
    set u : ℝ := s.re - θ with hu_def
    set B : ℝ := C * (M : ℝ) ^ (-u) / u with hB_def
    have hu : 0 < u := by linarith
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
    have hM0 : M ≠ 0 := by omega
    have hFM_deriv := SB1Aux.hasDerivAt_FP hA M hs
    have hI0_int : IntegrableOn (SB1Aux.fP P s) (Set.Ici 1) volume := hf_int
    have hI0'_int : IntegrableOn (fun x : ℝ => -(Real.log x : ℂ) * SB1Aux.fP P s x) (Set.Ici 1) volume :=
      SB1Aux.integrableOn_log_fP hC hA hs
    have hcut_measM : MeasurableSet {x : ℝ | M = 0 ∨ x ≤ (M : ℝ)} := by
      simp only [hM0, false_or]
      exact measurableSet_Iic
    have htail_I_eq : (∫ x in Set.Ici (1 : ℝ), if (0 : ℕ) = 0 ∨ x ≤ ((0 : ℕ) : ℝ) then SB1Aux.fP P s x else 0) -
        (∫ x in Set.Ici (1 : ℝ), if M = 0 ∨ x ≤ (M : ℝ) then SB1Aux.fP P s x else 0) =
        ∫ x in Set.Ioi (M : ℝ), SB1Aux.fP P s x := by
      have hcut_int : IntegrableOn (fun x : ℝ => if M = 0 ∨ x ≤ (M : ℝ) then SB1Aux.fP P s x else 0)
          (Set.Ici 1) volume := by
        refine hI0_int.norm.mono' (((SB1Aux.measurable_fP P s).ite hcut_measM
          measurable_const).aestronglyMeasurable) ?_
        filter_upwards with x
        split_ifs
        · exact le_rfl
        · rw [norm_zero]; exact norm_nonneg _
      simp only [true_or, ↓reduceIte, hM0, false_or] at hcut_int ⊢
      rw [← integral_sub hI0_int hcut_int]
      have hind : (fun x : ℝ => SB1Aux.fP P s x - if x ≤ (M : ℝ) then SB1Aux.fP P s x else 0) =
          Set.indicator (Set.Ioi (M : ℝ)) (SB1Aux.fP P s) := by
        ext x
        by_cases hx : x ≤ (M : ℝ)
        · have hnot : x ∉ Set.Ioi (M : ℝ) := by simp [hx]
          simp [hx, Set.indicator, hnot]
        · have hmem : x ∈ Set.Ioi (M : ℝ) := lt_of_not_ge hx
          simp [hx, Set.indicator, hmem]
      rw [hind, setIntegral_indicator measurableSet_Ioi]
      have hinter : Set.Ici (1 : ℝ) ∩ Set.Ioi (M : ℝ) = Set.Ioi (M : ℝ) :=
        Set.inter_eq_right.mpr fun x hx => le_trans hM1 (le_of_lt hx)
      rw [hinter]
    have htail_I'_eq :
        (∫ x in Set.Ici (1 : ℝ), if (0 : ℕ) = 0 ∨ x ≤ ((0 : ℕ) : ℝ) then -(Real.log x : ℂ) * SB1Aux.fP P s x else 0) -
        (∫ x in Set.Ici (1 : ℝ), if M = 0 ∨ x ≤ (M : ℝ) then -(Real.log x : ℂ) * SB1Aux.fP P s x else 0) =
        ∫ x in Set.Ioi (M : ℝ), -(Real.log x : ℂ) * SB1Aux.fP P s x := by
      have hcut_int : IntegrableOn (fun x : ℝ => if M = 0 ∨ x ≤ (M : ℝ) then -(Real.log x : ℂ) * SB1Aux.fP P s x else 0)
          (Set.Ici 1) volume := by
        refine hI0'_int.norm.mono' ((((Complex.measurable_ofReal.comp Real.measurable_log).neg.mul
          (SB1Aux.measurable_fP P s)).ite hcut_measM measurable_const).aestronglyMeasurable) ?_
        filter_upwards with x
        split_ifs
        · exact le_rfl
        · rw [norm_zero]; exact norm_nonneg _
      simp only [true_or, ↓reduceIte, hM0, false_or] at hcut_int ⊢
      rw [← integral_sub hI0'_int hcut_int]
      have hind : (fun x : ℝ => -(Real.log x : ℂ) * SB1Aux.fP P s x -
            if x ≤ (M : ℝ) then -(Real.log x : ℂ) * SB1Aux.fP P s x else 0) =
          Set.indicator (Set.Ioi (M : ℝ)) (fun x => -(Real.log x : ℂ) * SB1Aux.fP P s x) := by
        ext x
        by_cases hx : x ≤ (M : ℝ)
        · have hnot : x ∉ Set.Ioi (M : ℝ) := by simp [hx]
          simp [hx, Set.indicator, hnot]
        · have hmem : x ∈ Set.Ioi (M : ℝ) := lt_of_not_ge hx
          simp [hx, Set.indicator, hmem]
      rw [hind, setIntegral_indicator measurableSet_Ioi]
      have hinter : Set.Ici (1 : ℝ) ∩ Set.Ioi (M : ℝ) = Set.Ioi (M : ℝ) :=
        Set.inter_eq_right.mpr fun x hx => le_trans hM1 (le_of_lt hx)
      rw [hinter]
    have htail_I_norm : ‖∫ x in Set.Ioi (M : ℝ), SB1Aux.fP P s x‖ ≤ B := by
      have hrpow := SB1Aux.integrableOn_rpow_Ioi_eval hMpos hu
      have hsub : Set.Ioi (M : ℝ) ⊆ Set.Ici (1 : ℝ) := fun x hx => le_trans hM1 (le_of_lt hx)
      refine (norm_integral_le_integral_norm _).trans ?_
      have hmono : (∫ x in Set.Ioi (M : ℝ), ‖SB1Aux.fP P s x‖) ≤
          ∫ x in Set.Ioi (M : ℝ), C * x ^ (-u - 1) := by
        refine setIntegral_mono_on (hI0_int.mono_set hsub).norm (hrpow.1.const_mul C) measurableSet_Ioi
          fun x hx => SB1Aux.norm_fP_le hA s (hsub hx)
      rw [integral_const_mul, hrpow.2] at hmono
      have hBeq : C * ((M : ℝ) ^ (-u) / u) = B := by dsimp only [B]; ring
      linarith
    have htail_I'_norm : ‖∫ x in Set.Ioi (M : ℝ), -(Real.log x : ℂ) * SB1Aux.fP P s x‖ ≤
        B * (Real.log (M : ℝ) + 1 / u) := by
      have hlogr := SB1Aux.integrableOn_log_rpow_Ioi_eval hM1 hu
      have hsub : Set.Ioi (M : ℝ) ⊆ Set.Ici (1 : ℝ) := fun x hx => le_trans hM1 (le_of_lt hx)
      refine (norm_integral_le_integral_norm _).trans ?_
      have hmono : (∫ x in Set.Ioi (M : ℝ), ‖-(Real.log x : ℂ) * SB1Aux.fP P s x‖) ≤
          ∫ x in Set.Ioi (M : ℝ), C * (Real.log x * x ^ (-u - 1)) := by
        refine setIntegral_mono_on (hI0'_int.mono_set hsub).norm (hlogr.1.const_mul C) measurableSet_Ioi
          fun x hx => ?_
        have hx1 : 1 ≤ x := hsub hx
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx1)]
        have h1 := SB1Aux.norm_fP_le hA s hx1
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.log_nonneg hx1)
        linarith
      rw [integral_const_mul, hlogr.2] at hmono
      have hBeq : C * ((M : ℝ) ^ (-u) / u * (Real.log (M : ℝ) + 1 / u)) =
          B * (Real.log (M : ℝ) + 1 / u) := by dsimp only [B]; ring
      linarith
    refine ⟨hFM_deriv.differentiableAt, ?_, ?_⟩
    · have hFdiff : SB1Aux.FP P 0 s - SB1Aux.FP P M s =
          s * (s - 1) * (∫ x in Set.Ioi (M : ℝ), SB1Aux.fP P s x) := by
        unfold SB1Aux.FP
        rw [← htail_I_eq]
        ring
      change ‖SB1Aux.FP P 0 s - SB1Aux.FP P M s‖ ≤ B * ‖s * (s - 1)‖
      rw [hFdiff, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right htail_I_norm (norm_nonneg _)
    · change ‖deriv (SB1Aux.FP P 0) s - deriv (SB1Aux.FP P M) s‖ ≤
        B * (‖2 * s - 1‖ + ‖s * (s - 1)‖ * (Real.log (M : ℝ) + 1 / u))
      rw [hF0_deriv.deriv, hFM_deriv.deriv]
      have hddiff : (1 + (2 * s - 1) * (∫ x in Set.Ici (1 : ℝ), if (0 : ℕ) = 0 ∨ x ≤ ((0 : ℕ) : ℝ) then SB1Aux.fP P s x else 0) +
            s * (s - 1) * (∫ x in Set.Ici (1 : ℝ), if (0 : ℕ) = 0 ∨ x ≤ ((0 : ℕ) : ℝ) then -(Real.log x : ℂ) * SB1Aux.fP P s x else 0)) -
          (1 + (2 * s - 1) * (∫ x in Set.Ici (1 : ℝ), if M = 0 ∨ x ≤ (M : ℝ) then SB1Aux.fP P s x else 0) +
            s * (s - 1) * (∫ x in Set.Ici (1 : ℝ), if M = 0 ∨ x ≤ (M : ℝ) then -(Real.log x : ℂ) * SB1Aux.fP P s x else 0)) =
          (2 * s - 1) * (∫ x in Set.Ioi (M : ℝ), SB1Aux.fP P s x) +
            s * (s - 1) * (∫ x in Set.Ioi (M : ℝ), -(Real.log x : ℂ) * SB1Aux.fP P s x) := by
        rw [← htail_I_eq, ← htail_I'_eq]
        ring
      rw [hddiff]
      have htri := norm_add_le ((2 * s - 1) * (∫ x in Set.Ioi (M : ℝ), SB1Aux.fP P s x))
        (s * (s - 1) * (∫ x in Set.Ioi (M : ℝ), -(Real.log x : ℂ) * SB1Aux.fP P s x))
      rw [norm_mul, norm_mul] at htri
      have h1 := mul_le_mul_of_nonneg_left htail_I_norm (norm_nonneg (2 * s - 1))
      have h2 := mul_le_mul_of_nonneg_left htail_I'_norm (norm_nonneg (s * (s - 1)))
      linarith
