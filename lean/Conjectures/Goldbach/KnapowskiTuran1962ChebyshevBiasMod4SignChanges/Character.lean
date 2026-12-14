import Mathlib

/-!
Adapted from Pedro Bessa's Littlewood sign changes proof in open-math-agents,
proofs/ChebyshevBias.littlewood_mod_four_sign_changes.lean at
5ae6bc7d9f7b5f37d71c45f3ae45f00c32ac5bd5. Copyright Guillaume Baud and
Left to Solve contributors. SPDX-License-Identifier: Apache-2.0.
Split into modules and adapted to version 4.36.0 and the frozen statement.
See the Apache License, Version 2.0 in the repository root.
-/

open Complex Real Filter Finset MeasureTheory Topology
open scoped ComplexConjugate

namespace GoldbachChebyshevModFour

noncomputable abbrev χ₄c : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

noncomputable abbrev L₄ : ℂ → ℂ := DirichletCharacter.LFunction χ₄c

lemma χ₄c_apply_nat (n : ℕ) : χ₄c n = (ZMod.χ₄ (n : ZMod 4) : ℂ) := by
  simp [χ₄c]

lemma χ₄c_ne_one : χ₄c ≠ 1 := by
  intro h
  have h3 : χ₄c (3 : ZMod 4) = (1 : DirichletCharacter ℂ 4) (3 : ZMod 4) := by rw [h]
  have hu : IsUnit (3 : ZMod 4) := by decide
  rw [MulChar.one_apply hu] at h3
  have hval : χ₄c (3 : ZMod 4) = -1 := by
    have : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
    simp [χ₄c, this]
  rw [hval] at h3
  norm_num at h3

lemma χ₄c_odd : χ₄c.Odd := by
  change χ₄c (-1 : ZMod 4) = -1
  have : ZMod.χ₄ (-1 : ZMod 4) = -1 := by decide
  simp [χ₄c, this]

lemma χ₄c_inv : χ₄c⁻¹ = χ₄c := by
  ext x
  have hinv : χ₄c⁻¹ (x : ZMod 4) = (χ₄c (x : ZMod 4))⁻¹ := by
    simp [MulChar.inv_apply_eq_inv]
  rw [hinv]
  have hq : ZMod.χ₄ (x : ZMod 4) = 0 ∨ ZMod.χ₄ (x : ZMod 4) = 1 ∨ ZMod.χ₄ (x : ZMod 4) = -1 := by
    fin_cases x <;> decide
  rcases hq with h | h | h <;> simp [χ₄c, h]

lemma χ₄c_isPrimitive : χ₄c.IsPrimitive := by
  rw [DirichletCharacter.IsPrimitive]
  have hdvd : χ₄c.conductor ∣ 4 := DirichletCharacter.conductor_dvd_level χ₄c
  have hpos : 0 < χ₄c.conductor := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  have hne1 : χ₄c.conductor ≠ 1 := by
    intro h1
    exact χ₄c_ne_one ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr h1)
  have hne2 : χ₄c.conductor ≠ 2 := by
    intro h2
    have hfac := DirichletCharacter.factorsThrough_conductor χ₄c
    rw [h2] at hfac
    obtain ⟨hd, ψ, hψ⟩ := hfac
    have h13 : χ₄c (3 : ZMod 4) = χ₄c (1 : ZMod 4) := by
      have hu3 : IsUnit (3 : ZMod 4) := by decide
      have hu1 : IsUnit (1 : ZMod 4) := by decide
      rw [hψ, ← hu3.unit_spec, ← hu1.unit_spec,
          DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hd hu3.unit,
          DirichletCharacter.changeLevel_eq_cast_of_dvd ψ hd hu1.unit]
      congr 1
      rw [hu3.unit_spec, hu1.unit_spec]
      decide
    have h3 : χ₄c (3 : ZMod 4) = -1 := by
      have : ZMod.χ₄ (3 : ZMod 4) = -1 := by decide
      simp [χ₄c, this]
    have h1 : χ₄c (1 : ZMod 4) = 1 := by simp
    rw [h3, h1] at h13
    norm_num at h13
  have hle : χ₄c.conductor ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases h : χ₄c.conductor <;> omega

lemma differentiable_L₄ : Differentiable ℂ L₄ :=
  DirichletCharacter.differentiable_LFunction χ₄c_ne_one

def Sχ₄ (n : ℕ) : ℝ :=
  if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0

lemma sum_χ₄_eq_Sχ₄ (n : ℕ) :
    (∑ k ∈ Finset.Icc 1 n, (χ₄c k : ℂ)) = (Sχ₄ n : ℂ) := by
  induction n with
  | zero => simp [Sχ₄]
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, χ₄c_apply_nat, ZMod.χ₄_nat_eq_if_mod_four]
    unfold Sχ₄
    have hmod : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
    have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases h4 with h | h | h | h <;> simp [h, hmod, show (n + 1) % 2 = (n + 1) % 4 % 2 by omega]

lemma Sχ₄_nonneg (n : ℕ) : 0 ≤ Sχ₄ n := by
  unfold Sχ₄; split_ifs <;> norm_num

lemma Sχ₄_le_one (n : ℕ) : Sχ₄ n ≤ 1 := by
  unfold Sχ₄; split_ifs <;> norm_num

lemma aestronglyMeasurable_ofReal_cpow_Ioi (w : ℂ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ w) (volume.restrict (Set.Ioi (1 : ℝ))) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro t ht
  exact (Complex.continuousAt_ofReal_cpow_const t w (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt

lemma measurable_Sχ₄_floor : Measurable (fun t : ℝ ↦ (Sχ₄ ⌊t⌋₊ : ℂ)) :=
  (measurable_of_countable (fun n : ℕ ↦ (Sχ₄ n : ℂ))).comp Nat.measurable_floor

lemma L₄_eq_mul_integral {s : ℂ} (hs : 0 < s.re) :
    L₄ s = s * ∫ t in Set.Ioi (1 : ℝ), (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const continuous_re
  have hU_conn : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  let I : ℂ → ℂ := fun z ↦ ∫ t in Set.Ioi (1 : ℝ), (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))
  have hI_diff : DifferentiableOn ℂ I U := by
    intro z hz
    have hzre : 0 < z.re := hz
    let δ : ℝ := z.re / 2
    have hδ : 0 < δ := half_pos hzre
    have hbound_int : IntegrableOn (fun t : ℝ ↦ Real.log t * t ^ (-(δ + 1))) (Set.Ioi (1 : ℝ)) := by
      have h1 : LocallyIntegrableOn (fun t : ℝ ↦ Real.log t * t ^ (-(δ + 1))) (Set.Ici (1 : ℝ)) := by
        refine ContinuousOn.locallyIntegrableOn (fun t ht ↦ ?_) measurableSet_Ici
        have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht).ne'
        exact (Real.continuousAt_log ht0).continuousWithinAt.mul
          (Real.continuousAt_rpow_const t _ (Or.inl ht0)).continuousWithinAt
      rw [← integrableOn_Ici_iff_integrableOn_Ioi]
      refine h1.integrableOn_of_isBigO_atTop (g := fun t : ℝ ↦ t ^ (-(δ / 2 + 1))) ?_ ?_
      · have hlog := (isLittleO_log_rpow_atTop (half_pos hδ)).isBigO
        refine (hlog.mul (Asymptotics.isBigO_refl (fun t : ℝ ↦ t ^ (-(δ + 1))) atTop)).trans ?_
        refine Asymptotics.IsBigO.of_bound 1 ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        rw [one_mul, ← Real.rpow_add ht]
        have heq : δ / 2 + -(δ + 1) = -(δ / 2 + 1) := by ring
        rw [heq]
      · rw [integrableAtFilter_rpow_atTop_iff]
        linarith
    have hderiv : HasDerivAt I
        (∫ t in Set.Ioi (1 : ℝ), (Sχ₄ ⌊t⌋₊ : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-(z + 1)))) z := by
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
        (F := fun w t ↦ (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(w + 1)))
        (F' := fun w t ↦ (Sχ₄ ⌊t⌋₊ : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-(w + 1))))
        (bound := fun t ↦ Real.log t * t ^ (-(δ + 1)))
        (Metric.ball_mem_nhds z hδ) ?_ ?_ ?_ ?_ hbound_int ?_).2
      · refine Eventually.of_forall fun w ↦ ?_
        exact measurable_Sχ₄_floor.aestronglyMeasurable.mul
          (aestronglyMeasurable_ofReal_cpow_Ioi (-(w + 1)))
      · refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by linarith : -(z.re + 1) < -1) zero_lt_one) ?_ ?_
        · exact measurable_Sχ₄_floor.aestronglyMeasurable.mul
            (aestronglyMeasurable_ofReal_cpow_Ioi (-(z + 1)))
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := zero_lt_one.trans ht
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Sχ₄_nonneg _),
            Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          simpa using mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (Sχ₄_le_one ⌊t⌋₊)
      · exact measurable_Sχ₄_floor.aestronglyMeasurable.mul
          (((Complex.continuous_ofReal.measurable.comp Real.measurable_log).neg.aestronglyMeasurable).mul
            (aestronglyMeasurable_ofReal_cpow_Ioi (-(z + 1))))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
        have ht0 : 0 < t := zero_lt_one.trans ht
        have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht.le
        have hwre : δ < w.re := by
          have habs := Complex.abs_re_le_norm (w - z)
          rw [Metric.mem_ball, dist_eq_norm] at hw
          simp only [sub_re] at habs
          have h1 := (abs_lt.mp (habs.trans_lt hw)).1
          dsimp only [δ] at h1 ⊢
          linarith
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Sχ₄_nonneg _), Real.norm_of_nonneg hlog0,
          Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        calc Sχ₄ ⌊t⌋₊ * (Real.log t * t ^ (-(w + 1)).re)
            ≤ 1 * (Real.log t * t ^ (-(w + 1)).re) := by
              gcongr; exact Sχ₄_le_one _
          _ = Real.log t * t ^ (-(w.re + 1)) := by simp
          _ ≤ Real.log t * t ^ (-(δ + 1)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith)) hlog0
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _
        have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
        have hcpow : HasDerivAt (fun u : ℂ ↦ (t : ℂ) ^ (-(u + 1)))
            ((t : ℂ) ^ (-(w + 1)) * Complex.log (t : ℂ) * (-1)) w := by
          have h1 : HasDerivAt (fun u : ℂ ↦ -(u + 1)) (-1) w :=
            ((hasDerivAt_id w).add_const (1 : ℂ)).neg
          simpa [mul_assoc] using h1.const_cpow (Or.inl ht0)
        have hlogt : Complex.log (t : ℂ) = (Real.log t : ℂ) :=
          (Complex.ofReal_log (zero_lt_one.trans ht).le).symm
        have hmul := hcpow.const_mul (Sχ₄ ⌊t⌋₊ : ℂ)
        simpa only [hlogt, neg_mul, mul_neg, mul_one, one_mul, mul_comm, mul_left_comm, mul_assoc] using hmul
    exact hderiv.differentiableAt.differentiableWithinAt
  have hEq : Set.EqOn L₄ (fun z ↦ z * I z) U := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (differentiable_L₄.differentiableOn.analyticOnNhd hU_open)
      ((differentiableOn_id.mul hI_diff).analyticOnNhd hU_open)
      hU_conn (show (2 : ℂ) ∈ U by simp [U]) ?_
    have hnbhd : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
    filter_upwards [hnbhd] with z hz
    rw [L₄, DirichletCharacter.LFunction_eq_LSeries χ₄c hz]
    have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (χ₄c k : ℂ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (0 : ℝ) := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun n ↦ ?_⟩
      rw [sum_χ₄_eq_Sχ₄, Complex.norm_real, Real.norm_of_nonneg (Sχ₄_nonneg _), Real.rpow_zero]
      simpa using Sχ₄_le_one n
    have hrep := LSeries_eq_mul_integral (fun n ↦ (χ₄c n : ℂ)) le_rfl (by linarith : (0 : ℝ) < z.re)
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ₄c hz) hO
    rw [hrep]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [sum_χ₄_eq_Sχ₄]
  exact hEq hs

lemma integrableOn_Sχ₄_rpow {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ ↦ Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1))) (Set.Ioi (1 : ℝ)) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by linarith : -(σ + 1) < -1) (by norm_num : (0 : ℝ) < 1)) ?_ ?_
  · refine ((measurable_of_countable Sχ₄).comp Nat.measurable_floor).aestronglyMeasurable.mul ?_
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    exact (Real.continuousAt_rpow_const t _ (Or.inl (zero_lt_one.trans ht).ne')).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (Sχ₄_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans ht).le _))]
    exact mul_le_of_le_one_left (Real.rpow_nonneg (zero_lt_one.trans ht).le _) (Sχ₄_le_one _)

lemma L₄_ofReal_eq_integral {σ : ℝ} (hσ : 0 < σ) :
    L₄ (σ : ℂ) = Complex.ofReal (σ * ∫ t in Set.Ioi (1 : ℝ), Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1))) := by
  have hrep := L₄_eq_mul_integral (s := (σ : ℂ)) (by simpa using hσ)
  have hcast : ∀ t ∈ Set.Ioi (1 : ℝ),
      (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-((σ : ℂ) + 1)) = ((Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1)) : ℝ) : ℂ) := by
    intro t ht
    rw [show -((σ : ℂ) + 1) = ((-(σ + 1) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (zero_lt_one.trans ht).le, Complex.ofReal_mul]
  have hint : ∫ t in Set.Ioi (1 : ℝ), Complex.ofReal (Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1))) =
      Complex.ofReal (∫ t in Set.Ioi (1 : ℝ), Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1))) :=
    Complex.ofRealCLM.integral_comp_comm (integrableOn_Sχ₄_rpow hσ)
  rw [setIntegral_congr_fun measurableSet_Ioi hcast] at hrep
  change L₄ ↑σ = ↑σ * ∫ t in Set.Ioi (1 : ℝ), Complex.ofReal (Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1))) at hrep
  rw [hint, ← Complex.ofReal_mul] at hrep
  exact hrep

lemma L₄_real_pos {σ : ℝ} (hσ : 0 < σ) : 0 < (L₄ (σ : ℂ)).re ∧ (L₄ (σ : ℂ)).im = 0 := by
  rw [L₄_ofReal_eq_integral hσ]
  refine ⟨?_, Complex.ofReal_im _⟩
  rw [Complex.ofReal_re]
  refine mul_pos hσ ?_
  have hint_all := integrableOn_Sχ₄_rpow hσ
  have hsub : Set.Ioo (1 : ℝ) 3 ⊆ Set.Ioi (1 : ℝ) := fun _ ht ↦ ht.1
  have hpos_sub : 0 < ∫ t in Set.Ioo (1 : ℝ) 3, Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1)) := by
    have h_eq : Set.EqOn (fun t : ℝ ↦ Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1)))
        (fun t : ℝ ↦ t ^ (-(σ + 1))) (Set.Ioo (1 : ℝ) 3) := by
      intro t ht
      have hf : ⌊t⌋₊ = 1 ∨ ⌊t⌋₊ = 2 := by
        have h1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht.1.le)
        have h3 : ⌊t⌋₊ < 3 := (Nat.floor_lt (by linarith [ht.1])).mpr ht.2
        omega
      have hs1 : Sχ₄ ⌊t⌋₊ = 1 := by
        unfold Sχ₄
        rcases hf with h | h <;> simp [h]
      simp [hs1]
    rw [setIntegral_congr_fun measurableSet_Ioo h_eq]
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Set.Ioo (1 : ℝ) 3 ⊆ Function.support (fun t : ℝ ↦ t ^ (-(σ + 1))) := by
        intro t ht
        exact (Real.rpow_pos_of_pos (zero_lt_one.trans ht.1) _).ne'
      have hmeas : volume (Set.Ioo (1 : ℝ) 3) = ENNReal.ofReal (3 - 1) := Real.volume_Ioo
      calc (0 : ENNReal) < ENNReal.ofReal (3 - 1) := by norm_num
        _ = volume (Set.Ioo (1 : ℝ) 3) := hmeas.symm
        _ ≤ volume (Function.support (fun t : ℝ ↦ t ^ (-(σ + 1))) ∩ Set.Ioo (1 : ℝ) 3) := by
            apply measure_mono; intro t ht; exact ⟨hsupp ht, ht⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact Real.rpow_nonneg (zero_lt_one.trans ht.1).le _
    · exact (integrableOn_Ioi_rpow_of_lt (by linarith : -(σ + 1) < -1) zero_lt_one).mono_set hsub
  refine lt_of_lt_of_le hpos_sub ?_
  refine setIntegral_mono_set hint_all ?_ (Filter.Eventually.of_forall (fun _ hx ↦ hsub hx))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact mul_nonneg (Sχ₄_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)

lemma L₄_real_ne_zero {σ : ℝ} (hσ : 0 < σ) : L₄ (σ : ℂ) ≠ 0 := by
  intro h
  have := (L₄_real_pos hσ).1
  rw [h, zero_re] at this
  linarith

lemma norm_L₄_le {s : ℂ} (hs : 1 / 2 ≤ s.re) : ‖L₄ s‖ ≤ 2 * ‖s‖ := by
  have hs0 : 0 < s.re := by linarith
  rw [L₄_eq_mul_integral hs0, norm_mul]
  have hint_le : ‖∫ t in Set.Ioi (1 : ℝ), (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))‖ ≤ 2 := by
    have hint_f : IntegrableOn (fun t : ℝ ↦ (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
      refine Integrable.mono'
        (integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) zero_lt_one) ?_ ?_
      · exact measurable_Sχ₄_floor.aestronglyMeasurable.mul
          (aestronglyMeasurable_ofReal_cpow_Ioi (-(s + 1)))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Sχ₄_nonneg _),
          Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        simpa using mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (Sχ₄_le_one _)
    calc ‖∫ t in Set.Ioi (1 : ℝ), (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))‖
        ≤ ∫ t in Set.Ioi (1 : ℝ), ‖(Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi (1 : ℝ), t ^ (-(s.re + 1)) := by
          refine setIntegral_mono_on hint_f.integrable.norm
            (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one)
            measurableSet_Ioi fun t ht ↦ ?_
          have ht0 : 0 < t := zero_lt_one.trans ht
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Sχ₄_nonneg _),
            Complex.norm_cpow_eq_rpow_re_of_pos ht0]
          simpa using mul_le_of_le_one_left (Real.rpow_nonneg ht0.le _) (Sχ₄_le_one _)
      _ = 1 / s.re := by
          rw [integral_Ioi_rpow_of_lt (by linarith : -(s.re + 1) < -1) zero_lt_one]
          simp [neg_div, one_div]
      _ ≤ 2 := by
          rw [div_le_iff₀ hs0]; linarith
  calc ‖s‖ * ‖∫ t in Set.Ioi (1 : ℝ), (Sχ₄ ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖s‖ * 2 := mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)
    _ = 2 * ‖s‖ := mul_comm _ _

lemma L₄_real_ge_half {σ : ℝ} (hσ : 2 ≤ σ) : (1 : ℝ) / 2 ≤ (L₄ (σ : ℂ)).re := by
  have hσ0 : 0 < σ := by linarith
  rw [L₄_ofReal_eq_integral hσ0, Complex.ofReal_re]
  have hint_all := integrableOn_Sχ₄_rpow hσ0
  have hsub : Set.Ioo (1 : ℝ) 3 ⊆ Set.Ioi (1 : ℝ) := fun _ ht ↦ ht.1
  have hge : ∫ t in Set.Ioo (1 : ℝ) 3, Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1)) ≤
      ∫ t in Set.Ioi (1 : ℝ), Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1)) := by
    refine setIntegral_mono_set hint_all ?_ (Filter.Eventually.of_forall (fun _ hx ↦ hsub hx))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Sχ₄_nonneg _) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  have heq : ∫ t in Set.Ioo (1 : ℝ) 3, Sχ₄ ⌊t⌋₊ * t ^ (-(σ + 1)) =
      ∫ t in (1 : ℝ)..3, t ^ (-(σ + 1)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 3),
      ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hf : ⌊t⌋₊ = 1 ∨ ⌊t⌋₊ = 2 := by
      have h1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht.1.le)
      have h3 : ⌊t⌋₊ < 3 := (Nat.floor_lt (by linarith [ht.1])).mpr ht.2
      omega
    have hs1 : Sχ₄ ⌊t⌋₊ = 1 := by unfold Sχ₄; rcases hf with h | h <;> simp [h]
    simp [hs1]
  have hval : ∫ t in (1 : ℝ)..3, t ^ (-(σ + 1)) = (1 - (3 : ℝ) ^ (-σ)) / σ := by
    rw [integral_rpow (Or.inr ⟨by linarith, fun h ↦ by
      rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 3)] at h; linarith [h.1]⟩)]
    have h1 : -(σ + 1) + 1 = -σ := by ring
    rw [h1, Real.one_rpow]
    field_simp
    ring
  have h3 : (3 : ℝ) ^ (-σ) ≤ 1 / 2 := by
    calc (3 : ℝ) ^ (-σ) ≤ (3 : ℝ) ^ (-(2 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 9 := by norm_num
      _ ≤ 1 / 2 := by norm_num
  have hmul : σ * ((1 - (3 : ℝ) ^ (-σ)) / σ) = 1 - (3 : ℝ) ^ (-σ) := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left (heq.symm.le.trans hge) hσ0.le]

lemma L₄_conj (s : ℂ) : L₄ (conj s) = conj (L₄ s) := by
  let g : ℂ → ℂ := fun z ↦ conj (L₄ (conj z))
  have hg_diff : Differentiable ℂ g := by
    intro z
    have hL := (differentiable_L₄ (conj z)).hasDerivAt
    have h1 : HasDerivAt g (conj (deriv L₄ (conj z))) z := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hL' := hasDerivAt_iff_tendsto_slope.mp hL
      have hconj_cont : Continuous (fun w : ℂ ↦ conj w) := Complex.continuous_conj
      have hcomp : Tendsto (fun w : ℂ ↦ slope L₄ (conj z) (conj w)) (𝓝[≠] z) (𝓝 (deriv L₄ (conj z))) := by
        refine hL'.comp ?_
        rw [tendsto_nhdsWithin_iff]
        refine ⟨(hconj_cont.tendsto z).mono_left nhdsWithin_le_nhds, ?_⟩
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact fun heq ↦ hw (by simpa using congrArg (fun u : ℂ ↦ conj u) heq)
      have h2 := (hconj_cont.tendsto _).comp hcomp
      refine h2.congr fun w ↦ ?_
      simp [g, slope_def_field, map_div₀, map_sub]
    exact h1.differentiableAt
  have hEq : Set.EqOn L₄ g Set.univ := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (differentiable_L₄.differentiableOn.analyticOnNhd isOpen_univ)
      (hg_diff.differentiableOn.analyticOnNhd isOpen_univ)
      isPreconnected_univ (Set.mem_univ (2 : ℂ)) ?_
    have hnbhd : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
    filter_upwards [hnbhd] with z hz
    have hzc : 1 < (conj z).re := by simpa using hz
    simp only [g, L₄, DirichletCharacter.LFunction_eq_LSeries χ₄c hz,
      DirichletCharacter.LFunction_eq_LSeries χ₄c hzc, LSeries]
    rw [Complex.conj_tsum]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · simp only [LSeries.term_of_ne_zero hn, map_div₀, χ₄c_apply_nat, map_intCast]
      congr 1
      have harg : Complex.arg (n : ℂ) ≠ Real.pi := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
        exact Real.pi_pos.ne
      have hcp := Complex.cpow_conj (n : ℂ) (conj z) harg
      simpa using hcp
  have := hEq (Set.mem_univ (conj s))
  simpa [g] using this

noncomputable def ξ₄ (s : ℂ) : ℂ :=
  (2 : ℂ) ^ s * DirichletCharacter.completedLFunction χ₄c s

lemma differentiable_ξ₄ : Differentiable ℂ ξ₄ := by
  unfold ξ₄
  exact (Differentiable.const_cpow differentiable_id (by norm_num)).mul
    (DirichletCharacter.differentiable_completedLFunction χ₄c_ne_one)

lemma ξ₄_eq_mul_L₄ (s : ℂ) (hs : ∀ n : ℕ, s + 1 ≠ -(2 * (n : ℂ))) :
    ξ₄ s = (2 : ℂ) ^ s * Complex.Gammaℝ (s + 1) * L₄ s := by
  have hL := DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ₄c s (Or.inr (by norm_num))
  rw [χ₄c_odd.gammaFactor_def] at hL
  have hG : Complex.Gammaℝ (s + 1) ≠ 0 := by
    intro h0
    rw [Complex.Gammaℝ_eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h0
    exact hs n hn
  unfold ξ₄ L₄
  rw [hL]
  field_simp [hG]

lemma ξ₄_eq_mul_L₄_of_re_gt {s : ℂ} (hs : -1 < s.re) :
    ξ₄ s = (2 : ℂ) ^ s * Complex.Gammaℝ (s + 1) * L₄ s := by
  refine ξ₄_eq_mul_L₄ s fun n hn ↦ ?_
  have := congrArg Complex.re hn
  simp at this
  linarith

lemma ξ₄_half_ne_zero : ξ₄ (1 / 2 : ℂ) ≠ 0 := by
  rw [ξ₄_eq_mul_L₄_of_re_gt (by norm_num)]
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · exact Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num))
  · exact Complex.Gammaℝ_ne_zero_of_re_pos (by norm_num)
  · convert L₄_real_ne_zero (by norm_num : (0 : ℝ) < 1 / 2)
    norm_num

lemma ξ₄_one_sub (s : ℂ) : ξ₄ (1 - s) = ξ₄ s := by
  have hfe : ∀ z : ℂ, ξ₄ (1 - z) = DirichletCharacter.rootNumber χ₄c * ξ₄ z := by
    intro z
    unfold ξ₄
    rw [χ₄c_isPrimitive.completedLFunction_one_sub z, χ₄c_inv]
    have h4 : (4 : ℂ) ^ (z - 1 / 2) = (2 : ℂ) ^ (2 * z - 1) := by
      rw [Complex.cpow_def_of_ne_zero (by norm_num : (4 : ℂ) ≠ 0),
        Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
      have hlog4 : Complex.log (4 : ℂ) = 2 * Complex.log (2 : ℂ) := by
        rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_log (by norm_num), ← Complex.ofReal_log (by norm_num),
          show Real.log (4 : ℝ) = 2 * Real.log (2 : ℝ) by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring]
        push_cast; ring
      rw [hlog4]; congr 1; ring
    have hpow : (2 : ℂ) ^ (1 - z) * (4 : ℂ) ^ (z - 1 / 2) = (2 : ℂ) ^ z := by
      rw [h4, ← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
      congr 1; ring
    calc (2 : ℂ) ^ (1 - z) * ((4 : ℂ) ^ (z - 1 / 2) * DirichletCharacter.rootNumber χ₄c *
          DirichletCharacter.completedLFunction χ₄c z)
        = ((2 : ℂ) ^ (1 - z) * (4 : ℂ) ^ (z - 1 / 2)) * DirichletCharacter.rootNumber χ₄c *
          DirichletCharacter.completedLFunction χ₄c z := by ring
      _ = (2 : ℂ) ^ z * DirichletCharacter.rootNumber χ₄c *
          DirichletCharacter.completedLFunction χ₄c z := by rw [hpow]
      _ = DirichletCharacter.rootNumber χ₄c *
          ((2 : ℂ) ^ z * DirichletCharacter.completedLFunction χ₄c z) := by ring
  have hroot : DirichletCharacter.rootNumber χ₄c = 1 := by
    have h12 := hfe (1 / 2 : ℂ)
    have hsub : (1 : ℂ) - 1 / 2 = 1 / 2 := by ring
    rw [hsub] at h12
    have hmul : DirichletCharacter.rootNumber χ₄c * ξ₄ (1 / 2 : ℂ) = 1 * ξ₄ (1 / 2 : ℂ) := by
      rw [one_mul]; exact h12.symm
    exact mul_right_cancel₀ ξ₄_half_ne_zero hmul
  rw [hfe s, hroot, one_mul]

noncomputable def J_sum (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (Nat.log 2 n),
    ∑ p ∈ (Nat.primesLE n).filter (fun p => p ^ (j + 1) ≤ n),
      (ZMod.χ₄ (p : ZMod 4) : ℝ) ^ (j + 1) / (j + 1 : ℕ)

lemma J_sum_eq_sum_vonMangoldt (n : ℕ) :
    (J_sum n : ℂ) = ∑ k ∈ Finset.Icc 1 n,
      χ₄c k * (ArithmeticFunction.vonMangoldt k : ℂ) / (Real.log k : ℂ) := by
  let f : ℕ → ℂ := fun k ↦ χ₄c k * (ArithmeticFunction.vonMangoldt k : ℂ) / (Real.log k : ℂ)
  have hsupp : ∑ k ∈ Finset.Icc 1 n, f k =
      ∑ k ∈ (Finset.Icc 1 n).filter IsPrimePow, f k := by
    rw [Finset.sum_filter_of_ne]
    intro k _ hne
    by_contra hnp
    exact hne (by simp [f, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp])
  rw [hsupp]
  let S : Finset (Σ _ : ℕ, ℕ) :=
    (Finset.range (Nat.log 2 n)).sigma fun j ↦ (Nat.primesLE n).filter (fun p ↦ p ^ (j + 1) ≤ n)
  have hLHS : (J_sum n : ℂ) = ∑ x ∈ S, f (x.2 ^ (x.1 + 1)) := by
    unfold J_sum
    push_cast
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun p hp ↦ ?_
    obtain ⟨hp', _⟩ := Finset.mem_filter.mp hp
    obtain ⟨_, hprime⟩ := Nat.mem_primesLE.mp hp'
    have hlogp : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast hprime.one_lt)).ne'
    have hlogpC : Complex.log (p : ℂ) ≠ 0 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg p)]
      exact Complex.ofReal_ne_zero.mpr hlogp
    have hΛ : ArithmeticFunction.vonMangoldt (p ^ (j + 1)) = Real.log p := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero j),
        ArithmeticFunction.vonMangoldt_apply_prime hprime]
    have hlogpow : Real.log ((p ^ (j + 1) : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) * Real.log p := by
      rw [Nat.cast_pow, Real.log_pow]
    dsimp only [f]
    rw [hΛ, hlogpow, Nat.cast_pow, map_pow, χ₄c_apply_nat]
    push_cast
    field_simp [hlogpC]
  rw [hLHS]
  refine Finset.sum_bij (fun x _ ↦ x.2 ^ (x.1 + 1)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Nat.mem_primesLE] at hx
    obtain ⟨_, ⟨⟨_, hprime⟩, hpow⟩⟩ := hx
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Nat.one_le_pow _ _ hprime.pos, hpow⟩, hprime.isPrimePow.pow (Nat.succ_ne_zero _)⟩
  · intro x hx y hy hxy
    simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Nat.mem_primesLE] at hx hy
    have hpx : x.2.Prime := hx.2.1.2
    have hpy : y.2.Prime := hy.2.1.2
    have hp_eq : x.2 = y.2 := by
      have hdvd : x.2 ∣ y.2 ^ (y.1 + 1) := by
        rw [← hxy]; exact dvd_pow_self _ (Nat.succ_ne_zero _)
      exact (Nat.prime_dvd_prime_iff_eq hpx hpy).mp (hpx.dvd_of_dvd_pow hdvd)
    have hj_eq : x.1 = y.1 := by
      rw [hp_eq] at hxy
      have := Nat.pow_right_injective hpy.two_le hxy
      omega
    cases x; cases y; simp_all
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨_, hkn⟩, hpp⟩ := hk
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, a, hp, ha, rfl⟩ := hpp
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    refine ⟨⟨j, p⟩, ?_, rfl⟩
    simp only [S, Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Nat.mem_primesLE]
    have hjlt : j < Nat.log 2 n := by
      have h2le : 2 ^ (j + 1) ≤ n := (Nat.pow_le_pow_left hp.two_le (j + 1)).trans hkn
      have := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2le
      omega
    have hpn : p ≤ n := (Nat.le_self_pow (Nat.succ_ne_zero j) p).trans hkn
    exact ⟨hjlt, ⟨⟨hpn, hp⟩, hkn⟩⟩
  · intro _ _; rfl

/- Section 2: Pillar 1 (Landau's theorem and holomorphic logarithm of `L₄` on `Re(s) > 1/2`) -/

lemma exists_holomorphic_log_on_convex {U : Set ℂ} (hUo : IsOpen U) (hUc : Convex ℝ U)
    (hUne : U.Nonempty) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hf0 : ∀ z ∈ U, f z ≠ 0) :
    ∃ ℓ : ℂ → ℂ, DifferentiableOn ℂ ℓ U ∧ ∀ z ∈ U, Complex.exp (ℓ z) = f z := by
  have hsc : IsSimplyConnected U := by
    have : ContractibleSpace U := hUc.contractibleSpace hUne
    exact SimplyConnectedSpace.ofContractible U
  have h0 : (0 : ℂ) ∉ f '' U := by
    rintro ⟨z, hz, hfz⟩
    exact hf0 z hz hfz
  obtain ⟨ℓ, hℓc, hℓexp⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc hUo hf.continuousOn h0
  have hℓexp' : ∀ z ∈ U, Complex.exp (ℓ z) = f z := fun z hz ↦ hℓexp hz
  refine ⟨ℓ, ?_, hℓexp'⟩
  intro z hz
  have hU_nhds : U ∈ 𝓝 z := hUo.mem_nhds hz
  have hcont_at : ContinuousAt ℓ z := hℓc.continuousAt hU_nhds
  have hball : {w : ℂ | ‖ℓ w - ℓ z‖ < Real.pi} ∈ 𝓝 z := by
    have hcont_sub : ContinuousAt (fun w ↦ ℓ w - ℓ z) z := hcont_at.sub continuousAt_const
    have hmem : Metric.ball (0 : ℂ) Real.pi ∈ 𝓝 (ℓ z - ℓ z) := by
      rw [sub_self]; exact Metric.ball_mem_nhds 0 Real.pi_pos
    have hpre := hcont_sub.preimage_mem_nhds hmem
    filter_upwards [hpre] with w hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have heq_nhds : ℓ =ᶠ[𝓝 z] fun w ↦ ℓ z + Complex.log (f w / f z) := by
    filter_upwards [hU_nhds, hball] with w hwU hwb
    have hexp_sub : Complex.exp (ℓ w - ℓ z) = f w / f z := by
      rw [Complex.exp_sub, hℓexp' w hwU, hℓexp' z hz]
    have him : |(ℓ w - ℓ z).im| < Real.pi :=
      lt_of_le_of_lt (Complex.abs_im_le_norm _) hwb
    have hlog : Complex.log (Complex.exp (ℓ w - ℓ z)) = ℓ w - ℓ z := by
      apply Complex.log_exp
      · linarith [(abs_lt.mp him).1]
      · linarith [(abs_lt.mp him).2]
    rw [← hexp_sub, hlog]
    ring
  have hdiff_at : DifferentiableAt ℂ (fun w ↦ ℓ z + Complex.log (f w / f z)) z := by
    have hfz : f z ≠ 0 := hf0 z hz
    have hdiv : DifferentiableAt ℂ (fun w ↦ f w / f z) z :=
      (hf.differentiableAt hU_nhds).div_const (f z)
    have h1 : f z / f z ∈ Complex.slitPlane := by
      rw [div_self hfz]; exact Complex.one_mem_slitPlane
    have hclog : DifferentiableAt ℂ (fun w ↦ Complex.log (f w / f z)) z :=
      DifferentiableAt.clog hdiv h1
    exact (differentiableAt_const (ℓ z)).add hclog
  exact (hdiff_at.congr_of_eventuallyEq heq_nhds).differentiableWithinAt

lemma eqOn_of_exp_eqOn_convex {U : Set ℂ} (hUo : IsOpen U) (hUc : Convex ℝ U)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hexp : ∀ z ∈ U, Complex.exp (f z) = Complex.exp (g z))
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (heq₀ : f z₀ = g z₀) :
    Set.EqOn f g U := by
  have hsub_diff : DifferentiableOn ℂ (fun w ↦ f w - g w) U := hf.sub hg
  have hfderiv0 : ∀ z ∈ U, fderivWithin ℂ (fun w ↦ f w - g w) U z = 0 := by
    intro z hz
    have hUn : U ∈ 𝓝 z := hUo.mem_nhds hz
    have hfd := (hf.differentiableAt hUn).hasDerivAt
    have hgd := (hg.differentiableAt hUn).hasDerivAt
    have hsubd : HasDerivAt (fun w ↦ f w - g w) (deriv f z - deriv g z) z := hfd.sub hgd
    have hexp_eq : (fun w ↦ Complex.exp (f w - g w)) =ᶠ[𝓝 z] fun _ ↦ (1 : ℂ) := by
      filter_upwards [hUn] with w hw
      rw [Complex.exp_sub, hexp w hw, div_self (Complex.exp_ne_zero _)]
    have hd_exp : HasDerivAt (fun w ↦ Complex.exp (f w - g w))
        (Complex.exp (f z - g z) * (deriv f z - deriv g z)) z := by
      have hc := (Complex.hasDerivAt_exp (f z - g z)).comp z hsubd
      exact hc
    have hd_one : HasDerivAt (fun w ↦ Complex.exp (f w - g w)) 0 z :=
      (hasDerivAt_const z (1 : ℂ)).congr_of_eventuallyEq hexp_eq
    have hsub0 : deriv f z - deriv g z = 0 :=
      (mul_eq_zero.mp (hd_exp.unique hd_one)).resolve_left (Complex.exp_ne_zero _)
    rw [hsub0] at hsubd
    rw [fderivWithin_of_isOpen hUo hz, hsubd.hasFDerivAt.fderiv]
    ext
    simp
  have hconst : ∀ z ∈ U, f z - g z = f z₀ - g z₀ := fun z hz ↦
    hUc.is_const_of_fderivWithin_eq_zero hsub_diff hfderiv0 hz hz₀
  intro z hz
  exact sub_eq_zero.mp ((hconst z hz).trans (sub_eq_zero.mpr heq₀))

lemma exists_bound_log_pow_mul_rpow_neg (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 1 ≤ t → (Real.log t) ^ k * t ^ (-δ) ≤ B := by
  rcases eq_or_ne k 0 with rfl | hk
  · refine ⟨1, zero_lt_one, fun t ht ↦ ?_⟩
    rw [pow_zero, one_mul]
    exact Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)
  · have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    refine ⟨((k : ℝ) / δ) ^ k, by positivity, fun t ht ↦ ?_⟩
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hlog_nonneg : 0 ≤ Real.log t := Real.log_nonneg ht
    have hstep : (δ / k) * Real.log t ≤ t ^ (δ / (k : ℝ)) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht0 (δ / (k : ℝ)))
      rw [Real.log_rpow ht0] at h1
      linarith
    have hpow : ((δ / k) * Real.log t) ^ k ≤ (t ^ (δ / (k : ℝ))) ^ k :=
      pow_le_pow_left₀ (by positivity) hstep k
    rw [mul_pow, ← Real.rpow_natCast (t ^ (δ / (k : ℝ))) k, ← Real.rpow_mul ht0.le,
      div_mul_cancel₀ δ hkpos.ne'] at hpow
    have hmul : (Real.log t) ^ k ≤ ((k : ℝ) / δ) ^ k * t ^ δ := by
      have hinv : ((k : ℝ) / δ) ^ k * ((δ / (k : ℝ)) ^ k * (Real.log t) ^ k) = (Real.log t) ^ k := by
        rw [← mul_assoc, ← mul_pow]
        have : ((k : ℝ) / δ) * (δ / (k : ℝ)) = 1 := by field_simp
        rw [this, one_pow, one_mul]
      calc (Real.log t) ^ k
          = ((k : ℝ) / δ) ^ k * ((δ / (k : ℝ)) ^ k * (Real.log t) ^ k) := hinv.symm
        _ ≤ ((k : ℝ) / δ) ^ k * t ^ δ := mul_le_mul_of_nonneg_left hpow (by positivity)
    calc (Real.log t) ^ k * t ^ (-δ)
        ≤ (((k : ℝ) / δ) ^ k * t ^ δ) * t ^ (-δ) :=
          mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg ht0.le _)
      _ = ((k : ℝ) / δ) ^ k * (t ^ δ * t ^ (-δ)) := by ring
      _ = ((k : ℝ) / δ) ^ k := by rw [← Real.rpow_add ht0, add_neg_cancel, Real.rpow_zero, mul_one]

lemma integrableOn_mellin_log_pow {A : ℝ → ℝ} (hAm : Measurable A) (hAnn : ∀ t, 1 < t → 0 ≤ A t)
    {σ₀ : ℝ} (hAint : IntegrableOn (fun t : ℝ ↦ A t * t ^ (-(σ₀ + 1))) (Set.Ioi (1 : ℝ)))
    (k : ℕ) {σ : ℝ} (hσ : σ₀ < σ) :
    IntegrableOn (fun t : ℝ ↦ A t * (Real.log t) ^ k * t ^ (-(σ + 1))) (Set.Ioi (1 : ℝ)) := by
  obtain ⟨B, hBpos, hB⟩ := exists_bound_log_pow_mul_rpow_neg k (sub_pos.mpr hσ)
  refine Integrable.mono' (hAint.const_mul B) ?_ ?_
  · refine ((hAm.mul (Real.measurable_log.pow_const k)).aestronglyMeasurable).mul ?_
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    exact (Real.continuousAt_rpow_const t _ (Or.inl (zero_lt_one.trans ht).ne')).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht.le
    rw [Real.norm_of_nonneg (by positivity [hAnn t ht])]
    have hsplit : t ^ (-(σ + 1)) = t ^ (-(σ - σ₀)) * t ^ (-(σ₀ + 1)) := by
      rw [← Real.rpow_add ht0]; congr 1; ring
    rw [hsplit]
    calc A t * Real.log t ^ k * (t ^ (-(σ - σ₀)) * t ^ (-(σ₀ + 1)))
        = (Real.log t ^ k * t ^ (-(σ - σ₀))) * (A t * t ^ (-(σ₀ + 1))) := by ring
      _ ≤ B * (A t * t ^ (-(σ₀ + 1))) :=
          mul_le_mul_of_nonneg_right (hB t ht.le) (mul_nonneg (hAnn t ht) (Real.rpow_nonneg ht0.le _))

lemma iteratedDeriv_mellin_nonneg {A : ℝ → ℝ} (hAm : Measurable A) (hAnn : ∀ t, 1 < t → 0 ≤ A t)
    {σ₀ : ℝ} (hAint : IntegrableOn (fun t : ℝ ↦ A t * t ^ (-(σ₀ + 1))) (Set.Ioi (1 : ℝ))) :
    ∀ k : ℕ, ∀ s : ℂ, σ₀ < s.re →
      HasDerivAt
        (fun z ↦ ∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (-(Real.log t : ℂ)) ^ k * (t : ℂ) ^ (-(z + 1)))
        (∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (-(Real.log t : ℂ)) ^ (k + 1) * (t : ℂ) ^ (-(s + 1))) s ∧
      iteratedDeriv k (fun z ↦ ∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(z + 1))) s =
        ∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (-(Real.log t : ℂ)) ^ k * (t : ℂ) ^ (-(s + 1)) := by
  have hstep : ∀ k : ℕ, ∀ s : ℂ, σ₀ < s.re →
      HasDerivAt
        (fun z ↦ ∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (-(Real.log t : ℂ)) ^ k * (t : ℂ) ^ (-(z + 1)))
        (∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (-(Real.log t : ℂ)) ^ (k + 1) * (t : ℂ) ^ (-(s + 1))) s := by
    intro k s hs
    let δ : ℝ := (s.re - σ₀) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr hs)
    have hσ' : σ₀ < σ₀ + δ := by linarith
    have hbound := integrableOn_mellin_log_pow hAm hAnn hAint (k + 1) hσ'
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
      (F := fun w t ↦ (A t : ℂ) * (-(Real.log t : ℂ)) ^ k * (t : ℂ) ^ (-(w + 1)))
      (F' := fun w t ↦ (A t : ℂ) * (-(Real.log t : ℂ)) ^ (k + 1) * (t : ℂ) ^ (-(w + 1)))
      (bound := fun t ↦ A t * (Real.log t) ^ (k + 1) * t ^ (-((σ₀ + δ) + 1)))
      (Metric.ball_mem_nhds s hδ) ?_ ?_ ?_ ?_ hbound ?_).2
    · refine Eventually.of_forall fun w ↦ ?_
      have hm1 : Measurable (fun t : ℝ ↦ (A t : ℂ) * (-(Real.log t : ℂ)) ^ k) :=
        (Complex.continuous_ofReal.measurable.comp hAm).mul
          (((Complex.continuous_ofReal.measurable.comp Real.measurable_log).neg).pow_const k)
      exact hm1.aestronglyMeasurable.mul (aestronglyMeasurable_ofReal_cpow_Ioi (-(w + 1)))
    · refine Integrable.mono' (integrableOn_mellin_log_pow hAm hAnn hAint k hs) ?_ ?_
      · have hm1 : Measurable (fun t : ℝ ↦ (A t : ℂ) * (-(Real.log t : ℂ)) ^ k) :=
          (Complex.continuous_ofReal.measurable.comp hAm).mul
            (((Complex.continuous_ofReal.measurable.comp Real.measurable_log).neg).pow_const k)
        exact hm1.aestronglyMeasurable.mul (aestronglyMeasurable_ofReal_cpow_Ioi (-(s + 1)))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (hAnn t ht), Real.norm_of_nonneg (Real.log_nonneg ht.le),
          Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        simp
    · have hm1 : Measurable (fun t : ℝ ↦ (A t : ℂ) * (-(Real.log t : ℂ)) ^ (k + 1)) :=
        (Complex.continuous_ofReal.measurable.comp hAm).mul
          (((Complex.continuous_ofReal.measurable.comp Real.measurable_log).neg).pow_const (k + 1))
      exact hm1.aestronglyMeasurable.mul (aestronglyMeasurable_ofReal_cpow_Ioi (-(s + 1)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
      have ht0 : 0 < t := zero_lt_one.trans ht
      have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht.le
      have hwre : σ₀ + δ < w.re := by
        have habs := Complex.abs_re_le_norm (w - s)
        rw [Metric.mem_ball, dist_eq_norm] at hw
        simp only [sub_re] at habs
        have h1 := (abs_lt.mp (habs.trans_lt hw)).1
        dsimp only [δ] at h1 ⊢
        linarith
      rw [norm_mul, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hAnn t ht), Real.norm_of_nonneg hlog0,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp only [neg_re, add_re, one_re]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le ht.le (by linarith))
        (mul_nonneg (hAnn t ht) (pow_nonneg hlog0 _))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w _
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
      have hcpow : HasDerivAt (fun u : ℂ ↦ (t : ℂ) ^ (-(u + 1)))
          ((t : ℂ) ^ (-(w + 1)) * Complex.log (t : ℂ) * (-1)) w := by
        have h1 : HasDerivAt (fun u : ℂ ↦ -(u + 1)) (-1) w :=
          ((hasDerivAt_id w).add_const (1 : ℂ)).neg
        simpa [mul_assoc] using h1.const_cpow (Or.inl ht0)
      have hlogt : Complex.log (t : ℂ) = (Real.log t : ℂ) :=
        (Complex.ofReal_log (zero_lt_one.trans ht).le).symm
      have hmul := hcpow.const_mul ((A t : ℂ) * (-(Real.log t : ℂ)) ^ k)
      have heq_val : (A t : ℂ) * (-(Real.log t : ℂ)) ^ k *
          ((t : ℂ) ^ (-(w + 1)) * Complex.log (t : ℂ) * (-1)) =
          (A t : ℂ) * (-(Real.log t : ℂ)) ^ (k + 1) * (t : ℂ) ^ (-(w + 1)) := by
        rw [hlogt, pow_succ]; ring
      rwa [heq_val] at hmul
  intro k
  induction k with
  | zero =>
    intro s hs
    exact ⟨hstep 0 s hs, by simp⟩
  | succ k ih =>
    intro s hs
    refine ⟨hstep (k + 1) s hs, ?_⟩
    rw [iteratedDeriv_succ]
    have heq_nbhd : iteratedDeriv k
        (fun z ↦ ∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(z + 1))) =ᶠ[𝓝 s]
        fun z ↦ ∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (-(Real.log t : ℂ)) ^ k * (t : ℂ) ^ (-(z + 1)) := by
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
      exact (ih z hz).2
    rw [heq_nbhd.deriv_eq, (hstep k s hs).deriv]

lemma differentiableAt_mellin_nonneg {A : ℝ → ℝ} (hAm : Measurable A) (hAnn : ∀ t, 1 < t → 0 ≤ A t)
    {σ₀ : ℝ} (hAint : IntegrableOn (fun t : ℝ ↦ A t * t ^ (-(σ₀ + 1))) (Set.Ioi (1 : ℝ)))
    {s : ℂ} (hs : σ₀ < s.re) :
    DifferentiableAt ℂ (fun z ↦ ∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(z + 1))) s := by
  have hd := (iteratedDeriv_mellin_nonneg hAm hAnn hAint 0 s hs).1.differentiableAt
  simpa using hd

lemma landau_push_integrable {A : ℝ → ℝ} (hAm : Measurable A) (hAnn : ∀ t, 1 < t → 0 ≤ A t)
    {σ₁ c R r : ℝ} (hAint : IntegrableOn (fun t : ℝ ↦ A t * t ^ (-(σ₁ + 1))) (Set.Ioi (1 : ℝ)))
    (hc : σ₁ < c) (hr0 : 0 < r) (hrR : r < R)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (Metric.ball (c : ℂ) R))
    (hGeq : G =ᶠ[𝓝 (c : ℂ)] fun z ↦ ∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(z + 1))) :
    IntegrableOn (fun t : ℝ ↦ A t * t ^ (-(c - r + 1))) (Set.Ioi (1 : ℝ)) := by
  have hmem : ((c - r : ℝ) : ℂ) ∈ Metric.ball (c : ℂ) R := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : ((c - r : ℝ) : ℂ) - (c : ℂ) = ((-r : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos hr0]
    exact hrR
  have htaylor := Complex.hasSum_taylorSeries_on_ball hG hmem
  let f : ℕ → ℝ → ℝ := fun k t ↦ A t * ((r * Real.log t) ^ k / (k.factorial : ℝ)) * t ^ (-(c + 1))
  let termR : ℕ → ℝ := fun k ↦ ∫ t in Set.Ioi (1 : ℝ), f k t
  have hf_int : ∀ k : ℕ, IntegrableOn (f k) (Set.Ioi (1 : ℝ)) := by
    intro k
    have hk : IntegrableOn
        (fun t : ℝ ↦ (r ^ k / (k.factorial : ℝ)) * (A t * (Real.log t) ^ k * t ^ (-(c + 1))))
        (Set.Ioi (1 : ℝ)) :=
      (integrableOn_mellin_log_pow hAm hAnn hAint k hc).const_mul (r ^ k / (k.factorial : ℝ))
    exact hk.congr_fun (fun t _ ↦ by dsimp only [f]; rw [mul_pow]; ring) measurableSet_Ioi
  have hterm_eq : ∀ k : ℕ,
      (((k.factorial : ℂ)⁻¹ * (((c - r : ℝ) : ℂ) - (c : ℂ)) ^ k) • iteratedDeriv k G (c : ℂ)) =
      (termR k : ℂ) := by
    intro k
    rw [smul_eq_mul, hGeq.iteratedDeriv_eq k,
      (iteratedDeriv_mellin_nonneg hAm hAnn hAint k (c : ℂ) (by simpa using hc)).2]
    have hsub : ((c - r : ℝ) : ℂ) - (c : ℂ) = ((-r : ℝ) : ℂ) := by push_cast; ring
    rw [hsub, ← integral_const_mul]
    have hcast : ∀ t ∈ Set.Ioi (1 : ℝ),
        ((k.factorial : ℂ)⁻¹ * ((-r : ℝ) : ℂ) ^ k) *
          ((A t : ℂ) * (-(Real.log t : ℂ)) ^ k * (t : ℂ) ^ (-((c : ℂ) + 1))) =
        Complex.ofReal (f k t) := by
      intro t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [show -((c : ℂ) + 1) = ((-(c + 1) : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow ht0.le]
      dsimp only [f]
      simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
        Complex.ofReal_natCast, Complex.ofReal_neg]
      have hneg : (-(r : ℂ)) ^ k * (-(Real.log t : ℂ)) ^ k = ((r : ℂ) * (Real.log t : ℂ)) ^ k := by
        rw [← mul_pow]; ring_nf
      calc (↑k.factorial)⁻¹ * (-(r : ℂ)) ^ k *
            ((A t : ℂ) * (-(Real.log t : ℂ)) ^ k * ((t ^ (-(c + 1)) : ℝ) : ℂ))
          = (A t : ℂ) * (((-(r : ℂ)) ^ k * (-(Real.log t : ℂ)) ^ k) / (k.factorial : ℂ)) *
              ((t ^ (-(c + 1)) : ℝ) : ℂ) := by ring
        _ = (A t : ℂ) * (((r : ℂ) * (Real.log t : ℂ)) ^ k / (k.factorial : ℂ)) *
              ((t ^ (-(c + 1)) : ℝ) : ℂ) := by rw [hneg]
    rw [setIntegral_congr_fun measurableSet_Ioi hcast]
    exact Complex.ofRealCLM.integral_comp_comm (hf_int k)
  have hsumR : Summable termR := by
    have h1 := (Complex.reCLM.hasSum htaylor).summable
    refine h1.congr fun k ↦ ?_
    have hsm : ((k.factorial : ℂ)⁻¹ • ((((c - r : ℝ) : ℂ) - (c : ℂ)) ^ k • iteratedDeriv k G (c : ℂ))) =
        (((k.factorial : ℂ)⁻¹ * (((c - r : ℝ) : ℂ) - (c : ℂ)) ^ k) • iteratedDeriv k G (c : ℂ)) := by
      simp only [smul_eq_mul, mul_assoc]
    show (Complex.reCLM ((k.factorial : ℂ)⁻¹ • ((((c - r : ℝ) : ℂ) - (c : ℂ)) ^ k • iteratedDeriv k G (c : ℂ)))) = termR k
    rw [hsm, hterm_eq k]
    simp
  have htermR_nn : ∀ k : ℕ, 0 ≤ termR k := by
    intro k
    refine setIntegral_nonneg measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht.le
    exact mul_nonneg (mul_nonneg (hAnn t ht) (by positivity)) (Real.rpow_nonneg ht0.le _)
  have hf_meas : ∀ k : ℕ, AEMeasurable (fun t ↦ ENNReal.ofReal (f k t)) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    intro k
    have h1 : Measurable (fun t : ℝ ↦ A t * ((r * Real.log t) ^ k / (k.factorial : ℝ))) :=
      hAm.mul (((measurable_const.mul Real.measurable_log).pow_const k).div_const _)
    have h2 : AEStronglyMeasurable (fun t : ℝ ↦ t ^ (-(c + 1))) (volume.restrict (Set.Ioi (1 : ℝ))) :=
      ContinuousOn.aestronglyMeasurable (fun t ht ↦
        (Real.continuousAt_rpow_const t _ (Or.inl (zero_lt_one.trans ht).ne')).continuousWithinAt)
        measurableSet_Ioi
    exact (h1.aestronglyMeasurable.mul h2).aemeasurable.ennreal_ofReal
  have hlint_eq : ∀ k : ℕ,
      ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (f k t) = ENNReal.ofReal (termR k) := by
    intro k
    rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hf_int k)]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht.le
    exact mul_nonneg (mul_nonneg (hAnn t ht) (by positivity)) (Real.rpow_nonneg ht0.le _)
  have htonelli : ∫⁻ t in Set.Ioi (1 : ℝ), ∑' k : ℕ, ENNReal.ofReal (f k t) < ⊤ := by
    rw [MeasureTheory.lintegral_tsum hf_meas]
    simp_rw [hlint_eq]
    rw [← ENNReal.ofReal_tsum_of_nonneg htermR_nn hsumR]
    exact ENNReal.ofReal_lt_top
  have hpoint : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ENNReal.ofReal (A t * t ^ (-(c - r + 1))) = ∑' k : ℕ, ENNReal.ofReal (f k t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht.le
    have hfk_nn : ∀ k : ℕ, 0 ≤ f k t := fun k ↦
      mul_nonneg (mul_nonneg (hAnn t ht) (by positivity)) (Real.rpow_nonneg ht0.le _)
    have hexp_sum : HasSum (fun k : ℕ ↦ (r * Real.log t) ^ k / (k.factorial : ℝ))
        (Real.exp (r * Real.log t)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (r * Real.log t)
    have hfk_sum : HasSum (fun k ↦ f k t) (A t * t ^ (-(c - r + 1))) := by
      have h1 := (hexp_sum.mul_left (A t)).mul_right (t ^ (-(c + 1)))
      have h2 : A t * Real.exp (r * Real.log t) * t ^ (-(c + 1)) = A t * t ^ (-(c - r + 1)) := by
        rw [mul_comm r, ← Real.rpow_def_of_pos ht0, mul_assoc, ← Real.rpow_add ht0]
        congr 2; ring
      rwa [h2] at h1
    rw [← ENNReal.ofReal_tsum_of_nonneg hfk_nn hfk_sum.summable, hfk_sum.tsum_eq]
  have hfin : HasFiniteIntegral (fun t : ℝ ↦ A t * t ^ (-(c - r + 1)))
      (volume.restrict (Set.Ioi (1 : ℝ))) := by
    rw [HasFiniteIntegral]
    have h_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
        ‖A t * t ^ (-(c - r + 1))‖ₑ = ∑' k : ℕ, ENNReal.ofReal (f k t) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi, hpoint] with t ht hpt
      have hnn : 0 ≤ A t * t ^ (-(c - r + 1)) :=
        mul_nonneg (hAnn t ht) (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
      rw [Real.eNorm_eq_ofReal hnn, hpt]
    rw [MeasureTheory.lintegral_congr_ae h_ae]
    exact htonelli
  refine ⟨?_, hfin⟩
  refine hAm.aestronglyMeasurable.mul ?_
  refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
  exact (Real.continuousAt_rpow_const t _ (Or.inl (zero_lt_one.trans ht).ne')).continuousWithinAt

lemma abs_J_sum_le (n : ℕ) : |J_sum n| ≤ (n : ℝ) := by
  have h := J_sum_eq_sum_vonMangoldt n
  have hnorm : |J_sum n| = ‖(J_sum n : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, h]
  calc ‖∑ k ∈ Finset.Icc 1 n, χ₄c k * (ArithmeticFunction.vonMangoldt k : ℂ) / (Real.log k : ℂ)‖
      ≤ ∑ k ∈ Finset.Icc 1 n, ‖χ₄c k * (ArithmeticFunction.vonMangoldt k : ℂ) / (Real.log k : ℂ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        by_cases hk1 : k = 1
        · simp [hk1]
        · have h1k : 1 < k := by have := (Finset.mem_Icc.mp hk).1; omega
          have hlogpos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast h1k)
          rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            Real.norm_of_nonneg hlogpos.le, div_le_one hlogpos]
          calc ‖χ₄c k‖ * ArithmeticFunction.vonMangoldt k
              ≤ 1 * ArithmeticFunction.vonMangoldt k :=
                mul_le_mul_of_nonneg_right (χ₄c.norm_le_one k) ArithmeticFunction.vonMangoldt_nonneg
            _ = ArithmeticFunction.vonMangoldt k := one_mul _
            _ ≤ Real.log k := ArithmeticFunction.vonMangoldt_le_log
    _ = (n : ℝ) := by simp

noncomputable def logL₄Series (s : ℂ) : ℂ :=
  LSeries (fun n ↦ χ₄c n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)) s

lemma exp_logL₄Series {s : ℂ} (hs : 1 < s.re) : Complex.exp (logL₄Series s) = L₄ s := by
  rw [L₄, DirichletCharacter.LFunction_eq_LSeries χ₄c hs, logL₄Series,
    DirichletCharacter.LSeries_eq_exp_LSeries χ₄c hs]

lemma logL₄Series_eq_mul_integral {s : ℂ} (hs : 1 < s.re) :
    logL₄Series s = s * ∫ t in Set.Ioi (1 : ℝ), (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  let f : ℕ → ℂ := fun n ↦ χ₄c n * (ArithmeticFunction.vonMangoldt n : ℂ) / (Real.log n : ℂ)
  have hO : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ‖f k‖) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun n ↦ ?_⟩
    rw [Real.rpow_one, one_mul, Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    calc ∑ k ∈ Finset.Icc 1 n, ‖f k‖
        ≤ ∑ _k ∈ Finset.Icc 1 n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          by_cases hk1 : k = 1
          · simp [f, hk1]
          · have h1k : 1 < k := by have := (Finset.mem_Icc.mp hk).1; omega
            have hlogpos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast h1k)
            simp only [f, norm_div, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
              Real.norm_of_nonneg hlogpos.le]
            rw [div_le_one hlogpos]
            calc ‖χ₄c k‖ * ArithmeticFunction.vonMangoldt k
                ≤ 1 * ArithmeticFunction.vonMangoldt k :=
                  mul_le_mul_of_nonneg_right (χ₄c.norm_le_one k) ArithmeticFunction.vonMangoldt_nonneg
              _ = ArithmeticFunction.vonMangoldt k := one_mul _
              _ ≤ Real.log k := ArithmeticFunction.vonMangoldt_le_log
      _ = (n : ℝ) := by simp
  have hrep := LSeries_eq_mul_integral' f zero_le_one hs hO
  rw [logL₄Series, hrep]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [J_sum_eq_sum_vonMangoldt]

lemma differentiable_finite_mellin {B : ℝ → ℝ} (hBm : Measurable B) {M N₀ : ℝ}
    (hN₀ : 1 ≤ N₀) (hB : ∀ t ∈ Set.Ioo (1 : ℝ) N₀, |B t| ≤ M) :
    Differentiable ℂ (fun s : ℂ ↦ ∫ t in Set.Ioo (1 : ℝ) N₀, (B t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
  intro s
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  let R : ℝ := |s.re| + 2
  have hbound_int : IntegrableOn (fun _ : ℝ ↦ max M 0 * Real.log N₀ * N₀ ^ (R + 1)) (Set.Ioo (1 : ℝ) N₀) :=
    integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
    (F := fun w t ↦ (B t : ℂ) * (t : ℂ) ^ (-(w + 1)))
    (F' := fun w t ↦ (B t : ℂ) * (-(Real.log t : ℂ) * (t : ℂ) ^ (-(w + 1))))
    (bound := fun _ ↦ max M 0 * Real.log N₀ * N₀ ^ (R + 1))
    (Metric.ball_mem_nhds s zero_lt_one) ?_ ?_ ?_ ?_ hbound_int ?_).2
  · exact hderiv.differentiableAt
  · refine Eventually.of_forall fun w ↦ ?_
    refine (Complex.continuous_ofReal.measurable.comp hBm).aestronglyMeasurable.mul ?_
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioo
    exact (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (zero_lt_one.trans ht.1).ne')).continuousWithinAt
  · refine Integrable.mono'
      (integrableOn_const (C := max M 0 * N₀ ^ (R + 1)) (s := Set.Ioo (1 : ℝ) N₀)
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)) ?_ ?_
    · refine (Complex.continuous_ofReal.measurable.comp hBm).aestronglyMeasurable.mul ?_
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioo
      exact (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (zero_lt_one.trans ht.1).ne')).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht.1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp only [neg_re, add_re, one_re]
      have hpow : t ^ (-(s.re + 1)) ≤ N₀ ^ (R + 1) := by
        calc t ^ (-(s.re + 1)) ≤ t ^ (R + 1) :=
              Real.rpow_le_rpow_of_exponent_le ht.1.le (by dsimp [R]; linarith [neg_abs_le s.re])
          _ ≤ N₀ ^ (R + 1) :=
              Real.rpow_le_rpow ht0.le ht.2.le (by dsimp [R]; positivity)
      exact mul_le_mul ((hB t ht).trans (le_max_left M 0)) hpow (Real.rpow_nonneg ht0.le _) hM0
  · refine (Complex.continuous_ofReal.measurable.comp hBm).aestronglyMeasurable.mul ?_
    refine ((Complex.continuous_ofReal.measurable.comp Real.measurable_log).neg.aestronglyMeasurable).mul ?_
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioo
    exact (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (zero_lt_one.trans ht.1).ne')).continuousWithinAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht w hw
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    have hlog0 : 0 ≤ Real.log t := Real.log_nonneg ht.1.le
    have hlogN : Real.log t ≤ Real.log N₀ := Real.log_le_log ht0 ht.2.le
    have hwre : -(w.re + 1) ≤ R + 1 := by
      have habs := Complex.abs_re_le_norm (w - s)
      rw [Metric.mem_ball, dist_eq_norm] at hw
      simp only [sub_re] at habs
      have h1 := (abs_lt.mp (habs.trans_lt hw)).1
      dsimp only [R]
      linarith [neg_abs_le s.re]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg hlog0,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [neg_re, add_re, one_re]
    have hpow : t ^ (-(w.re + 1)) ≤ N₀ ^ (R + 1) := by
      calc t ^ (-(w.re + 1)) ≤ t ^ (R + 1) := Real.rpow_le_rpow_of_exponent_le ht.1.le hwre
        _ ≤ N₀ ^ (R + 1) := Real.rpow_le_rpow ht0.le ht.2.le (by dsimp [R]; positivity)
    calc |B t| * (Real.log t * t ^ (-(w.re + 1)))
        ≤ max M 0 * (Real.log N₀ * N₀ ^ (R + 1)) :=
          mul_le_mul ((hB t ht).trans (le_max_left M 0))
            (mul_le_mul hlogN hpow (Real.rpow_nonneg ht0.le _) (Real.log_nonneg hN₀))
            (mul_nonneg hlog0 (Real.rpow_nonneg ht0.le _)) hM0
      _ = max M 0 * Real.log N₀ * N₀ ^ (R + 1) := by ring
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht w _
    have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans ht.1).ne'
    have hcpow : HasDerivAt (fun u : ℂ ↦ (t : ℂ) ^ (-(u + 1)))
        ((t : ℂ) ^ (-(w + 1)) * Complex.log (t : ℂ) * (-1)) w := by
      have h1 : HasDerivAt (fun u : ℂ ↦ -(u + 1)) (-1) w :=
        ((hasDerivAt_id w).add_const (1 : ℂ)).neg
      simpa [mul_assoc] using h1.const_cpow (Or.inl ht0)
    have hlogt : Complex.log (t : ℂ) = (Real.log t : ℂ) :=
      (Complex.ofReal_log (zero_lt_one.trans ht.1).le).symm
    have hmul := hcpow.const_mul (B t : ℂ)
    simpa only [hlogt, neg_mul, mul_neg, mul_one, one_mul, mul_comm, mul_left_comm, mul_assoc] using hmul

lemma integral_Ioi_sqrt_cpow {s : ℂ} (hs : (1 : ℝ) / 2 < s.re) :
    ∫ t in Set.Ioi (1 : ℝ), (Real.sqrt t : ℂ) * (t : ℂ) ^ (-(s + 1)) = 1 / (s - 1 / 2) := by
  have heq : ∀ t ∈ Set.Ioi (1 : ℝ),
      (Real.sqrt t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-(s + 1 / 2)) := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow ht0.le,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr ht0.ne')]
    congr 1; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq]
  have hre : (-(s + (1 : ℂ) / 2)).re < -1 := by
    simp only [neg_re, add_re, one_re, div_ofNat_re]; linarith
  rw [integral_Ioi_cpow_of_lt hre zero_lt_one]
  have h1 : ((1 : ℝ) : ℂ) ^ (-(s + 1 / 2) + 1) = 1 := by simp
  rw [h1]
  have hne : s - 1 / 2 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hden : -(s + 1 / 2) + 1 = -(s - 1 / 2) := by ring
  rw [hden]
  field_simp [hne]

lemma integrableOn_sqrt_cpow {s : ℂ} (hs : (1 : ℝ) / 2 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (Real.sqrt t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
  refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 1 / 2) < -1)
    (by norm_num : (0 : ℝ) < 1)) ?_ ?_
  · exact ((Complex.continuous_ofReal.measurable.comp Real.continuous_sqrt.measurable).aestronglyMeasurable).mul
      (aestronglyMeasurable_ofReal_cpow_Ioi (-(s + 1)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, Real.sqrt_eq_rpow, ← Real.rpow_add ht0]
    simp only [neg_re, add_re, one_re]
    exact le_of_eq (by congr 1; ring)

/-- Helper connecting `B = ε_sign * J_sum + C * √t` and its tail `A = if t < N₀ then 0 else B t`. -/
lemma mellin_tail_split {ε_sign C : ℝ} (hε : ε_sign = 1 ∨ ε_sign = -1) (hC : 0 < C)
    {N₀ : ℕ} (hN₀ : 1 < (N₀ : ℝ))
    {s : ℂ} (hs : (1 : ℝ) / 2 < s.re)
    (hAint : IntegrableOn (fun t : ℝ ↦ (if t < (N₀ : ℝ) then (0 : ℝ) else
      ε_sign * J_sum ⌊t⌋₊ + C * Real.sqrt t) * t ^ (-(s.re + 1))) (Set.Ioi (1 : ℝ)))
    (hAnn : ∀ t : ℝ, 1 < t → 0 ≤ if t < (N₀ : ℝ) then (0 : ℝ) else
      ε_sign * J_sum ⌊t⌋₊ + C * Real.sqrt t) :
    IntegrableOn (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) ∧
    (∫ t in Set.Ioi (1 : ℝ), Complex.ofReal (if t < (N₀ : ℝ) then (0 : ℝ) else
      ε_sign * J_sum ⌊t⌋₊ + C * Real.sqrt t) * (t : ℂ) ^ (-(s + 1))) =
      (ε_sign : ℂ) * (∫ t in Set.Ioi (1 : ℝ), (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) +
      (C : ℂ) / (s - 1 / 2) -
      ∫ t in Set.Ioo (1 : ℝ) (N₀ : ℝ), Complex.ofReal (ε_sign * J_sum ⌊t⌋₊ + C * Real.sqrt t) * (t : ℂ) ^ (-(s + 1)) := by
  have hε_sq : ε_sign * ε_sign = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_abs : |ε_sign| = 1 := by rcases hε with rfl | rfl <;> norm_num
  let B : ℝ → ℝ := fun t ↦ ε_sign * J_sum ⌊t⌋₊ + C * Real.sqrt t
  let A : ℝ → ℝ := fun t ↦ if t < (N₀ : ℝ) then 0 else B t
  have hBm : Measurable B :=
    (measurable_const.mul ((measurable_of_countable J_sum).comp Nat.measurable_floor)).add
      (measurable_const.mul Real.continuous_sqrt.measurable)
  have hAm : Measurable A :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const hBm
  have hB_bdd : ∀ t ∈ Set.Ioo (1 : ℝ) (N₀ : ℝ), |B t| ≤ (N₀ : ℝ) + C * Real.sqrt N₀ := by
    intro t ht
    dsimp only [B]
    have hfl : (⌊t⌋₊ : ℝ) ≤ N₀ := (Nat.floor_le (zero_lt_one.trans ht.1).le).trans ht.2.le
    calc |ε_sign * J_sum ⌊t⌋₊ + C * Real.sqrt t|
        ≤ |ε_sign * J_sum ⌊t⌋₊| + |C * Real.sqrt t| := abs_add_le _ _
      _ = |ε_sign| * |J_sum ⌊t⌋₊| + C * Real.sqrt t := by
          rw [abs_mul, abs_mul, abs_of_pos hC, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ 1 * (⌊t⌋₊ : ℝ) + C * Real.sqrt N₀ := by
          rw [hε_abs, one_mul, one_mul]
          exact add_le_add (abs_J_sum_le ⌊t⌋₊) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2.le) hC.le)
      _ ≤ (N₀ : ℝ) + C * Real.sqrt N₀ := by linarith
  have hMA_int : IntegrableOn (fun t : ℝ ↦ (A t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
    refine Integrable.mono' hAint ?_ ?_
    · exact (Complex.continuous_ofReal.measurable.comp hAm).aestronglyMeasurable.mul
        (aestronglyMeasurable_ofReal_cpow_Ioi (-(s + 1)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hAnn t ht),
        Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp
  have hUnion : Set.Ioi (1 : ℝ) = Set.Ioo (1 : ℝ) (N₀ : ℝ) ∪ Set.Ici (N₀ : ℝ) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    constructor
    · intro ht; by_cases h : t < (N₀ : ℝ); exact Or.inl ⟨ht, h⟩; exact Or.inr (le_of_not_gt h)
    · rintro (⟨ht, _⟩ | ht); exact ht; exact hN₀.trans_le ht
  have hdisj : Disjoint (Set.Ioo (1 : ℝ) (N₀ : ℝ)) (Set.Ici (N₀ : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
  have hI1 : IntegrableOn (fun t : ℝ ↦ (B t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioo (1 : ℝ) (N₀ : ℝ)) := by
    refine Integrable.mono' (integrableOn_const (C := ((N₀ : ℝ) + C * Real.sqrt N₀) * (N₀ : ℝ) ^ (|s.re| + 2))
      (s := Set.Ioo (1 : ℝ) (N₀ : ℝ)) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)) ?_ ?_
    · refine (Complex.continuous_ofReal.measurable.comp hBm).aestronglyMeasurable.mul ?_
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioo
      exact (Complex.continuousAt_ofReal_cpow_const t _ (Or.inr (zero_lt_one.trans ht.1).ne')).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht.1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp only [neg_re, add_re, one_re]
      have hpow : t ^ (-(s.re + 1)) ≤ (N₀ : ℝ) ^ (|s.re| + 2) := by
        calc t ^ (-(s.re + 1)) ≤ t ^ (|s.re| + 2) :=
              Real.rpow_le_rpow_of_exponent_le ht.1.le (by linarith [neg_abs_le s.re])
          _ ≤ (N₀ : ℝ) ^ (|s.re| + 2) := Real.rpow_le_rpow ht0.le ht.2.le (by positivity)
      exact mul_le_mul (hB_bdd t ht) hpow (Real.rpow_nonneg ht0.le _) (by positivity)
  have hI2 : IntegrableOn (fun t : ℝ ↦ (B t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ici (N₀ : ℝ)) :=
    (hMA_int.mono_set (fun _ ht ↦ hN₀.trans_le ht)).congr_fun
      (fun t ht ↦ by simp [A, not_lt_of_ge (Set.mem_Ici.mp ht)]) measurableSet_Ici
  have hint_B : IntegrableOn (fun t : ℝ ↦ (B t : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
    rw [hUnion, integrableOn_union]; exact ⟨hI1, hI2⟩
  have hint_sq := integrableOn_sqrt_cpow hs
  have hint_J : IntegrableOn (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := by
    have h1 : IntegrableOn
        (fun t : ℝ ↦ (ε_sign : ℂ) * ((B t : ℂ) * (t : ℂ) ^ (-(s + 1)) -
          (C : ℂ) * ((Real.sqrt t : ℂ) * (t : ℂ) ^ (-(s + 1)))))
        (Set.Ioi (1 : ℝ)) :=
      (hint_B.sub (hint_sq.const_mul (C : ℂ))).const_mul (ε_sign : ℂ)
    refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    have hεC : (ε_sign : ℂ) * (ε_sign : ℂ) = 1 := by exact_mod_cast hε_sq
    dsimp only [B]; push_cast
    calc (ε_sign : ℂ) * (((ε_sign : ℂ) * (J_sum ⌊t⌋₊ : ℂ) + (C : ℂ) * (Real.sqrt t : ℂ)) *
          (t : ℂ) ^ (-(s + 1)) - (C : ℂ) * ((Real.sqrt t : ℂ) * (t : ℂ) ^ (-(s + 1))))
        = ((ε_sign : ℂ) * (ε_sign : ℂ)) * ((J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) := by ring
      _ = (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by rw [hεC, one_mul]
  refine ⟨hint_J, ?_⟩
  have hB_split : ∫ t in Set.Ioi (1 : ℝ), (B t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      (∫ t in Set.Ioo (1 : ℝ) (N₀ : ℝ), (B t : ℂ) * (t : ℂ) ^ (-(s + 1))) +
      (∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
    conv_lhs => rw [hUnion]
    rw [MeasureTheory.setIntegral_union hdisj measurableSet_Ici hI1 hI2]
    congr 1
    have hMA_split : ∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (∫ t in Set.Ioo (1 : ℝ) (N₀ : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(s + 1))) +
        (∫ t in Set.Ici (N₀ : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
      rw [hUnion, MeasureTheory.setIntegral_union hdisj measurableSet_Ici
        (hMA_int.mono_set (fun _ ht ↦ ht.1)) (hMA_int.mono_set (fun _ ht ↦ hN₀.trans_le ht))]
    rw [hMA_split]
    have hzero : ∫ t in Set.Ioo (1 : ℝ) (N₀ : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(s + 1)) = 0 := by
      rw [setIntegral_congr_fun (g := fun _ ↦ (0 : ℂ)) measurableSet_Ioo (fun t ht ↦ by simp [A, ht.2])]
      simp
    rw [hzero, zero_add]
    exact setIntegral_congr_fun measurableSet_Ici fun t ht ↦ by
      simp [A, not_lt_of_ge (Set.mem_Ici.mp ht)]
  have hB_decomp : ∫ t in Set.Ioi (1 : ℝ), (B t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      (ε_sign : ℂ) * (∫ t in Set.Ioi (1 : ℝ), (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) +
      (C : ℂ) / (s - 1 / 2) := by
    have hfun : ∀ t ∈ Set.Ioi (1 : ℝ),
        (B t : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        (ε_sign : ℂ) * ((J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) +
        (C : ℂ) * ((Real.sqrt t : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
      intro t _; dsimp only [B]; push_cast; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hfun,
      MeasureTheory.integral_add (hint_J.const_mul _) (hint_sq.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      integral_Ioi_sqrt_cpow hs]
    ring
  linear_combination hB_decomp - hB_split

/-- **Pillar 1 (Unified Landau Theorem)**: If `ε_sign * J_sum n ≥ -C √n / log n` eventually,
then `L₄` has no zeros in `{s | 1/2 < s.re}`, and `L₄` has a holomorphic logarithm `ℓ` there
given by the absolutely convergent Mellin integral of `J_sum`. -/
theorem pillar1_landau {ε_sign C : ℝ} (hε : ε_sign = 1 ∨ ε_sign = -1) (hC : 0 < C)
    (hbound : ∀ᶠ n : ℕ in atTop, -C * (Real.sqrt n / Real.log n) ≤ ε_sign * J_sum n) :
    (∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0) ∧
    ∃ ℓ : ℂ → ℂ, DifferentiableOn ℂ ℓ {s : ℂ | 1 / 2 < s.re} ∧
      (∀ s : ℂ, 1 / 2 < s.re → Complex.exp (ℓ s) = L₄ s) ∧
      (∀ s : ℂ, 1 / 2 < s.re →
        IntegrableOn (fun t : ℝ ↦ (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ))) ∧
      (∀ s : ℂ, 1 / 2 < s.re →
        ℓ s / s = ∫ t in Set.Ioi (1 : ℝ), (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
  have hε_sq : ε_sign * ε_sign = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_abs : |ε_sign| = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hε_ne : (ε_sign : ℂ) ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨N₀', hN₀'⟩ := Filter.eventually_atTop.mp hbound
  let N₀ : ℕ := max N₀' 3
  have hN₀_ge3 : 3 ≤ N₀ := le_max_right _ _
  have hN₀_real : (1 : ℝ) < (N₀ : ℝ) := by exact_mod_cast (show 1 < N₀ by omega)
  let B : ℝ → ℝ := fun t ↦ ε_sign * J_sum ⌊t⌋₊ + C * Real.sqrt t
  let A : ℝ → ℝ := fun t ↦ if t < (N₀ : ℝ) then 0 else B t
  have hBm : Measurable B :=
    (measurable_const.mul ((measurable_of_countable J_sum).comp Nat.measurable_floor)).add
      (measurable_const.mul Real.continuous_sqrt.measurable)
  have hAm : Measurable A :=
    Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const hBm
  have hAnn : ∀ t : ℝ, 1 < t → 0 ≤ A t := by
    intro t _
    dsimp only [A]
    split_ifs with hlt
    · exact le_rfl
    · push Not at hlt
      have hfl : N₀ ≤ ⌊t⌋₊ := Nat.le_floor hlt
      have h3fl : 3 ≤ ⌊t⌋₊ := hN₀_ge3.trans hfl
      have hge := hN₀' ⌊t⌋₊ ((le_max_left _ _).trans hfl)
      have hlog1 : 1 ≤ Real.log (⌊t⌋₊ : ℝ) := by
        have h3 : Real.exp 1 ≤ (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
        have hle3 : (3 : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast h3fl
        rw [← Real.log_exp 1]
        exact Real.log_le_log (Real.exp_pos 1) (h3.trans hle3)
      have hsq : Real.sqrt (⌊t⌋₊ : ℝ) / Real.log (⌊t⌋₊ : ℝ) ≤ Real.sqrt t := by
        calc Real.sqrt (⌊t⌋₊ : ℝ) / Real.log (⌊t⌋₊ : ℝ)
            ≤ Real.sqrt (⌊t⌋₊ : ℝ) / 1 :=
              div_le_div_of_nonneg_left (Real.sqrt_nonneg _) zero_lt_one hlog1
          _ = Real.sqrt (⌊t⌋₊ : ℝ) := div_one _
          _ ≤ Real.sqrt t := Real.sqrt_le_sqrt (Nat.floor_le (by linarith))
      dsimp only [B]
      nlinarith
  have hB_bdd : ∀ t ∈ Set.Ioo (1 : ℝ) (N₀ : ℝ), |B t| ≤ (N₀ : ℝ) + C * Real.sqrt N₀ := by
    intro t ht
    dsimp only [B]
    have hfl : (⌊t⌋₊ : ℝ) ≤ N₀ := (Nat.floor_le (zero_lt_one.trans ht.1).le).trans ht.2.le
    calc |ε_sign * J_sum ⌊t⌋₊ + C * Real.sqrt t|
        ≤ |ε_sign * J_sum ⌊t⌋₊| + |C * Real.sqrt t| := abs_add_le _ _
      _ = |ε_sign| * |J_sum ⌊t⌋₊| + C * Real.sqrt t := by
          rw [abs_mul, abs_mul, abs_of_pos hC, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ 1 * (⌊t⌋₊ : ℝ) + C * Real.sqrt N₀ := by
          rw [hε_abs, one_mul, one_mul]
          exact add_le_add (abs_J_sum_le ⌊t⌋₊) (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.2.le) hC.le)
      _ ≤ (N₀ : ℝ) + C * Real.sqrt N₀ := by linarith
  have hAint_gt1 : ∀ {σ : ℝ}, 1 < σ →
      IntegrableOn (fun t : ℝ ↦ A t * t ^ (-(σ + 1))) (Set.Ioi (1 : ℝ)) := by
    intro σ hσ
    refine Integrable.mono'
      ((integrableOn_Ioi_rpow_of_lt (by linarith : -σ < -1) (by norm_num : (0 : ℝ) < 1)).const_mul (1 + C))
      ?_ ?_
    · refine hAm.aestronglyMeasurable.mul ?_
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      exact (Real.continuousAt_rpow_const t _ (Or.inl (zero_lt_one.trans ht).ne')).continuousWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [Real.norm_of_nonneg (mul_nonneg (hAnn t ht) (Real.rpow_nonneg ht0.le _))]
      have hAle : A t ≤ (1 + C) * t := by
        dsimp only [A]
        split_ifs
        · positivity
        · dsimp only [B]
          have hsqt : Real.sqrt t ≤ t := by
            rw [Real.sqrt_le_left ht0.le]; nlinarith [ht]
          have hJ : ε_sign * J_sum ⌊t⌋₊ ≤ t := by
            calc ε_sign * J_sum ⌊t⌋₊ ≤ |ε_sign * J_sum ⌊t⌋₊| := le_abs_self _
              _ = |J_sum ⌊t⌋₊| := by rw [abs_mul, hε_abs, one_mul]
              _ ≤ (⌊t⌋₊ : ℝ) := abs_J_sum_le ⌊t⌋₊
              _ ≤ t := Nat.floor_le ht0.le
          nlinarith
      calc A t * t ^ (-(σ + 1))
          ≤ ((1 + C) * t) * t ^ (-(σ + 1)) :=
            mul_le_mul_of_nonneg_right hAle (Real.rpow_nonneg ht0.le _)
        _ = (1 + C) * (t ^ (1 : ℝ) * t ^ (-(σ + 1))) := by rw [Real.rpow_one]; ring
        _ = (1 + C) * t ^ (-σ) := by rw [← Real.rpow_add ht0]; congr 2; ring
  let M_A : ℂ → ℂ := fun s ↦ ∫ t in Set.Ioi (1 : ℝ), (A t : ℂ) * (t : ℂ) ^ (-(s + 1))
  let H_fin : ℂ → ℂ := fun s ↦ ∫ t in Set.Ioo (1 : ℝ) (N₀ : ℝ), (B t : ℂ) * (t : ℂ) ^ (-(s + 1))
  have hH_diff : Differentiable ℂ H_fin :=
    differentiable_finite_mellin hBm hN₀_real.le hB_bdd
  have hMA_eq_gt1 : ∀ s : ℂ, 1 < s.re →
      M_A s = (ε_sign : ℂ) * (logL₄Series s / s) + (C : ℂ) / (s - 1 / 2) - H_fin s := by
    intro s hs
    have hsne : s ≠ 0 := by intro h0; rw [h0, zero_re] at hs; linarith
    have hsp := (mellin_tail_split hε hC hN₀_real (by linarith) (hAint_gt1 hs) hAnn).2
    rw [logL₄Series_eq_mul_integral hs, mul_div_cancel_left₀ _ hsne]
    exact hsp
  let Zre : Set ℝ := {1 / 2} ∪ {x : ℝ | ∃ s : ℂ, s.re = x ∧ 1 / 2 < s.re ∧ L₄ s = 0}
  have hZre_ne : Zre.Nonempty := ⟨1 / 2, Or.inl rfl⟩
  have hZre_bdd : BddAbove Zre := by
    refine ⟨1, fun x hx ↦ ?_⟩
    rcases hx with rfl | ⟨s, rfl, _, hs0⟩
    · norm_num
    · by_contra hgt
      push Not at hgt
      exact Complex.exp_ne_zero _ (hs0 ▸ exp_logL₄Series hgt)
  let σ₀ : ℝ := sSup Zre
  have hσ₀_ge : (1 : ℝ) / 2 ≤ σ₀ := le_csSup hZre_bdd (Or.inl rfl)
  have hσ₀_le : σ₀ ≤ 1 := csSup_le hZre_ne (fun x hx ↦ by
    rcases hx with rfl | ⟨s, rfl, _, hs0⟩
    · norm_num
    · by_contra hgt; push Not at hgt
      exact Complex.exp_ne_zero _ (hs0 ▸ exp_logL₄Series hgt))
  have hL₄_ne_zero_gt : ∀ s : ℂ, σ₀ < s.re → L₄ s ≠ 0 := by
    intro s hs hs0
    exact not_le_of_gt hs (le_csSup hZre_bdd (Or.inr ⟨s, rfl, lt_of_le_of_lt hσ₀_ge hs, hs0⟩))
  let Ω : Set ℂ := {s : ℂ | σ₀ < s.re}
  have hΩ_open : IsOpen Ω := isOpen_lt continuous_const continuous_re
  have hΩ_conv : Convex ℝ Ω := convex_halfSpace_re_gt σ₀
  have h2_mem : (2 : ℂ) ∈ Ω := by show σ₀ < (2 : ℂ).re; simp; linarith
  obtain ⟨ℓ₁_raw, hℓ₁_raw_diff, hℓ₁_raw_exp⟩ :=
    exists_holomorphic_log_on_convex hΩ_open hΩ_conv ⟨2, h2_mem⟩
      (differentiable_L₄.differentiableOn.mono (Set.subset_univ _)) hL₄_ne_zero_gt
  let c₁ : ℂ := logL₄Series 2 - ℓ₁_raw 2
  let ℓ₁ : ℂ → ℂ := fun s ↦ ℓ₁_raw s + c₁
  have hℓ₁_diff : DifferentiableOn ℂ ℓ₁ Ω := hℓ₁_raw_diff.add_const c₁
  have hℓ₁_exp : ∀ s ∈ Ω, Complex.exp (ℓ₁ s) = L₄ s := by
    intro s hs
    have hc1_exp : Complex.exp c₁ = 1 := by
      dsimp only [c₁]
      rw [Complex.exp_sub, exp_logL₄Series (by simp), hℓ₁_raw_exp 2 h2_mem,
        div_self (hL₄_ne_zero_gt 2 h2_mem)]
    dsimp only [ℓ₁]
    rw [Complex.exp_add, hc1_exp, mul_one, hℓ₁_raw_exp s hs]
  have hℓ₁_eq_series : ∀ s : ℂ, 1 < s.re → ℓ₁ s = logL₄Series s := by
    let Ω₁ : Set ℂ := {s : ℂ | 1 < s.re}
    have hΩ₁_open : IsOpen Ω₁ := isOpen_lt continuous_const continuous_re
    have hΩ₁_conv : Convex ℝ Ω₁ := convex_halfSpace_re_gt 1
    have hΩ₁_sub : Ω₁ ⊆ Ω := fun z hz ↦ lt_of_le_of_lt hσ₀_le hz
    have hlogS_diff : DifferentiableOn ℂ logL₄Series Ω₁ := by
      intro z hz
      have hre : 1 < z.re := hz
      let σm : ℝ := (1 + z.re) / 2
      have hσm1 : 1 < σm := by dsimp only [σm]; linarith
      have hσmz : σm < z.re := by dsimp only [σm]; linarith
      have hMA_d : DifferentiableAt ℂ M_A z :=
        differentiableAt_mellin_nonneg hAm hAnn (hAint_gt1 hσm1) hσmz
      have hneh : z - 1 / 2 ≠ 0 := by intro h0; have := congrArg Complex.re h0; simp at this; linarith
      have hrhs_d : DifferentiableAt ℂ
          (fun w ↦ (ε_sign : ℂ) * w * (M_A w - (C : ℂ) / (w - 1 / 2) + H_fin w)) z :=
        ((differentiableAt_id.const_mul _).mul
          ((hMA_d.sub ((differentiableAt_const _).div (differentiableAt_id.sub_const _) hneh)).add
            (hH_diff z)))
      have heq_nhds : logL₄Series =ᶠ[𝓝 z]
          fun w ↦ (ε_sign : ℂ) * w * (M_A w - (C : ℂ) / (w - 1 / 2) + H_fin w) := by
        filter_upwards [hΩ₁_open.mem_nhds hz] with w hw
        have hwre : 1 < w.re := hw
        have hwne : w ≠ 0 := by intro h0; rw [h0, zero_re] at hwre; linarith
        have hεC : (ε_sign : ℂ) * (ε_sign : ℂ) = 1 := by exact_mod_cast hε_sq
        rw [hMA_eq_gt1 w hwre]
        calc logL₄Series w = 1 * (w * (logL₄Series w / w)) := by rw [one_mul, mul_div_cancel₀ _ hwne]
          _ = ((ε_sign : ℂ) * (ε_sign : ℂ)) * (w * (logL₄Series w / w)) := by rw [hεC]
          _ = (ε_sign : ℂ) * w * (((ε_sign : ℂ) * (logL₄Series w / w) + (C : ℂ) / (w - 1 / 2) - H_fin w) -
                (C : ℂ) / (w - 1 / 2) + H_fin w) := by ring
      exact (hrhs_d.congr_of_eventuallyEq heq_nhds).differentiableWithinAt
    exact fun s hs ↦ eqOn_of_exp_eqOn_convex hΩ₁_open hΩ₁_conv (hℓ₁_diff.mono hΩ₁_sub) hlogS_diff
      (fun z hz ↦ by rw [hℓ₁_exp z (hΩ₁_sub hz), exp_logL₄Series hz])
      (show (1 : ℝ) < (2 : ℂ).re by simp) (by dsimp [ℓ₁, c₁]; ring) hs
  let G₁ : ℂ → ℂ := fun s ↦ (ε_sign : ℂ) * (ℓ₁ s / s) + (C : ℂ) / (s - 1 / 2) - H_fin s
  have hG₁_diff : DifferentiableOn ℂ G₁ Ω := by
    have hne0 : ∀ s ∈ Ω, s ≠ 0 := fun s hs h0 ↦ by
      have hsre : σ₀ < s.re := hs; rw [h0, zero_re] at hsre; linarith
    have hneh : ∀ s ∈ Ω, s - 1 / 2 ≠ 0 := fun s hs h0 ↦ by
      have hsre : σ₀ < s.re := hs; have := congrArg Complex.re h0; simp at this; linarith
    exact (((hℓ₁_diff.div differentiableOn_id hne0).const_mul _).add
      ((differentiableOn_const _).div (differentiableOn_id.sub_const _) hneh)).sub
      hH_diff.differentiableOn
  have hG₁_eq_MA : ∀ s : ℂ, 1 < s.re → G₁ s = M_A s := by
    intro s hs; rw [hMA_eq_gt1 s hs]; dsimp only [G₁]; rw [hℓ₁_eq_series s hs]
  -- PUSH 1: Integrability for all σ > σ₀
  have hAint_gt_σ₀ : ∀ {σ : ℝ}, σ₀ < σ →
      IntegrableOn (fun t : ℝ ↦ A t * t ^ (-(σ + 1))) (Set.Ioi (1 : ℝ)) := by
    intro σ hσ
    by_cases h1 : 1 < σ
    · exact hAint_gt1 h1
    · push Not at h1
      have hball_sub : Metric.ball (2 : ℂ) (2 - σ₀) ⊆ Ω := by
        intro z hz
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have habs := Complex.abs_re_le_norm (z - 2)
        simp only [sub_re, re_ofNat] at habs
        have hlow := (abs_lt.mp (habs.trans_lt hz)).1
        show σ₀ < z.re; linarith
      have hG₁_nbhd : G₁ =ᶠ[𝓝 (2 : ℂ)] M_A := by
        filter_upwards [(show IsOpen {z : ℂ | 1 < z.re} from isOpen_lt continuous_const continuous_re).mem_nhds (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)]
          with z hz
        exact hG₁_eq_MA z hz
      have hpush := landau_push_integrable hAm hAnn (hAint_gt1 (by norm_num : (1 : ℝ) < 3 / 2))
        (by norm_num : (3 : ℝ) / 2 < 2) (by linarith : 0 < 2 - σ) (by linarith : 2 - σ < 2 - σ₀)
        (hG₁_diff.mono hball_sub) hG₁_nbhd
      simpa [show (2 : ℝ) - (2 - σ) = σ by ring] using hpush
  -- Prove σ₀ = 1/2 by contradiction (PUSH 2)
  have hσ₀_eq_half : σ₀ = 1 / 2 := by
    by_contra hne
    have hσ₀_gt : (1 : ℝ) / 2 < σ₀ := lt_of_le_of_ne hσ₀_ge (Ne.symm hne)
    have hopen_ne : IsOpen {z : ℂ | L₄ z ≠ 0} := isOpen_ne.preimage differentiable_L₄.continuous
    obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.isOpen_iff.mp hopen_ne (σ₀ : ℂ) (L₄_real_ne_zero (by linarith))
    let δ : ℝ := min (δ₀ / 3) (min ((σ₀ - 1 / 2) / 4) (1 / 4))
    have hδ_pos : 0 < δ := by positivity
    have h2δ_lt : 2 * δ < δ₀ := by linarith [min_le_left (δ₀ / 3) (min ((σ₀ - 1 / 2) / 4) (1 / 4))]
    have hδ_half : 2 * δ < σ₀ - 1 / 2 := by
      have : δ ≤ (σ₀ - 1 / 2) / 4 := (min_le_right _ _).trans (min_le_left _ _)
      linarith
    have hδ_q : δ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
    have hball_ne : ∀ z ∈ Metric.ball (σ₀ : ℂ) (2 * δ), L₄ z ≠ 0 :=
      fun z hz ↦ hδ₀_ball (Metric.ball_subset_ball h2δ_lt.le hz)
    let c : ℝ := σ₀ + δ / 2
    have hc_mem_B : (c : ℂ) ∈ Metric.ball (σ₀ : ℂ) (2 * δ) := by
      rw [Metric.mem_ball, dist_eq_norm,
        show (c : ℂ) - (σ₀ : ℂ) = ((δ / 2 : ℝ) : ℂ) by dsimp [c]; push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    have hc_mem_Ω : (c : ℂ) ∈ Ω := by show σ₀ < (c : ℂ).re; simp [c]; linarith
    obtain ⟨ℓ₂_raw, hℓ₂_raw_diff, hℓ₂_raw_exp⟩ :=
      exists_holomorphic_log_on_convex Metric.isOpen_ball (convex_ball _ _) ⟨(c : ℂ), hc_mem_B⟩
        (differentiable_L₄.differentiableOn.mono (Set.subset_univ _)) hball_ne
    let c₂ : ℂ := ℓ₁ (c : ℂ) - ℓ₂_raw (c : ℂ)
    let ℓ₂ : ℂ → ℂ := fun z ↦ ℓ₂_raw z + c₂
    have hℓ₂_diff : DifferentiableOn ℂ ℓ₂ (Metric.ball (σ₀ : ℂ) (2 * δ)) :=
      hℓ₂_raw_diff.add_const c₂
    have hℓ₂_exp : ∀ z ∈ Metric.ball (σ₀ : ℂ) (2 * δ), Complex.exp (ℓ₂ z) = L₄ z := by
      intro z hz
      have hc2_exp : Complex.exp c₂ = 1 := by
        dsimp only [c₂]
        rw [Complex.exp_sub, hℓ₁_exp (c : ℂ) hc_mem_Ω, hℓ₂_raw_exp (c : ℂ) hc_mem_B,
          div_self (hball_ne (c : ℂ) hc_mem_B)]
      dsimp only [ℓ₂]
      rw [Complex.exp_add, hc2_exp, mul_one, hℓ₂_raw_exp z hz]
    have hℓ₂_eq_ℓ₁ : Set.EqOn ℓ₂ ℓ₁ (Ω ∩ Metric.ball (σ₀ : ℂ) (2 * δ)) :=
      eqOn_of_exp_eqOn_convex (hΩ_open.inter Metric.isOpen_ball) (hΩ_conv.inter (convex_ball _ _))
        (hℓ₂_diff.mono Set.inter_subset_right) (hℓ₁_diff.mono Set.inter_subset_left)
        (fun z hz ↦ by rw [hℓ₂_exp z hz.2, hℓ₁_exp z hz.1])
        ⟨hc_mem_Ω, hc_mem_B⟩ (by dsimp [ℓ₂, c₂]; ring)
    let G₂ : ℂ → ℂ := fun z ↦ (ε_sign : ℂ) * (ℓ₂ z / z) + (C : ℂ) / (z - 1 / 2) - H_fin z
    have hG₂_diff : DifferentiableOn ℂ G₂ (Metric.ball (σ₀ : ℂ) (2 * δ)) := by
      have hre_gt : ∀ z ∈ Metric.ball (σ₀ : ℂ) (2 * δ), (1 : ℝ) / 2 < z.re := by
        intro z hz
        rw [Metric.mem_ball, dist_eq_norm] at hz
        have habs := Complex.abs_re_le_norm (z - (σ₀ : ℂ))
        simp only [sub_re, ofReal_re] at habs
        linarith [(abs_lt.mp (habs.trans_lt hz)).1]
      have hne0 : ∀ z ∈ Metric.ball (σ₀ : ℂ) (2 * δ), z ≠ 0 := fun z hz h0 ↦ by
        have := hre_gt z hz; rw [h0, zero_re] at this; linarith
      have hneh : ∀ z ∈ Metric.ball (σ₀ : ℂ) (2 * δ), z - 1 / 2 ≠ 0 := fun z hz h0 ↦ by
        have := hre_gt z hz; have h1 := congrArg Complex.re h0; simp at h1; linarith
      exact (((hℓ₂_diff.div differentiableOn_id hne0).const_mul _).add
        ((differentiableOn_const _).div (differentiableOn_id.sub_const _) hneh)).sub
        hH_diff.differentiableOn
    let σ₁ : ℝ := σ₀ + δ / 4
    have hσ₁gt : σ₀ < σ₁ := by dsimp only [σ₁]; linarith
    have hMA_diff_σ₁ : DifferentiableOn ℂ M_A {z : ℂ | σ₁ < z.re} := fun z hz ↦
      (differentiableAt_mellin_nonneg hAm hAnn (hAint_gt_σ₀ hσ₁gt) hz).differentiableWithinAt
    have hG₁_eq_MA_σ₁ : Set.EqOn G₁ M_A {z : ℂ | σ₁ < z.re} := by
      refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := (2 : ℂ))
        ((hG₁_diff.mono (s := {z : ℂ | σ₁ < z.re}) (fun _ hz ↦ hσ₁gt.trans hz)).analyticOnNhd
          (isOpen_lt continuous_const continuous_re))
        (hMA_diff_σ₁.analyticOnNhd (isOpen_lt continuous_const continuous_re))
        (convex_halfSpace_re_gt σ₁).isPreconnected
        (show σ₁ < (2 : ℂ).re by simp [σ₁]; linarith) ?_
      filter_upwards [(show IsOpen {z : ℂ | 1 < z.re} from isOpen_lt continuous_const continuous_re).mem_nhds (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)]
        with z hz
      exact hG₁_eq_MA z hz
    have hG₂_eq_MA_nhds : G₂ =ᶠ[𝓝 (c : ℂ)] M_A := by
      have hnbhd : ({z : ℂ | σ₁ < z.re} ∩ Metric.ball (σ₀ : ℂ) (2 * δ)) ∈ 𝓝 (c : ℂ) :=
        Filter.inter_mem ((isOpen_lt continuous_const continuous_re).mem_nhds
          (show σ₁ < (c : ℂ).re by simp [σ₁, c]; linarith))
          (Metric.isOpen_ball.mem_nhds hc_mem_B)
      filter_upwards [hnbhd] with z hz
      have hz1 : σ₁ < z.re := hz.1
      have hzΩ : z ∈ Ω := show σ₀ < z.re by dsimp only [σ₁] at hz1; linarith
      have hG21 : G₂ z = G₁ z := by dsimp only [G₂, G₁]; rw [hℓ₂_eq_ℓ₁ ⟨hzΩ, hz.2⟩]
      rw [hG21, hG₁_eq_MA_σ₁ hz.1]
    have hball_c : Metric.ball (c : ℂ) δ ⊆ Metric.ball (σ₀ : ℂ) (2 * δ) := by
      intro z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      have hcs : ‖(c : ℂ) - (σ₀ : ℂ)‖ = δ / 2 := by
        rw [show (c : ℂ) - (σ₀ : ℂ) = ((δ / 2 : ℝ) : ℂ) by dsimp [c]; push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ‖z - (σ₀ : ℂ)‖ = ‖(z - (c : ℂ)) + ((c : ℂ) - (σ₀ : ℂ))‖ := by ring_nf
        _ ≤ ‖z - (c : ℂ)‖ + ‖(c : ℂ) - (σ₀ : ℂ)‖ := norm_add_le _ _
        _ < δ + δ / 2 := by rw [hcs]; linarith
        _ < 2 * δ := by linarith
    have hAint_past : IntegrableOn (fun t : ℝ ↦ A t * t ^ (-((σ₀ - δ / 4) + 1))) (Set.Ioi (1 : ℝ)) := by
      have hpush := landau_push_integrable hAm hAnn (hAint_gt_σ₀ (by dsimp [σ₁]; linarith))
        (show σ₁ < c by dsimp [σ₁, c]; linarith)
        (show 0 < 3 * δ / 4 by linarith) (show 3 * δ / 4 < δ by linarith)
        (hG₂_diff.mono hball_c) hG₂_eq_MA_nhds
      simpa [show c - 3 * δ / 4 = σ₀ - δ / 4 by dsimp [c]; ring] using hpush
    let σ_ext : ℝ := σ₀ - δ / 4
    have hσ_ext_gt : (1 : ℝ) / 2 < σ_ext := by dsimp [σ_ext]; linarith
    let U_ext : Set ℂ := {z : ℂ | σ_ext < z.re}
    have hMA_diff_ext : DifferentiableOn ℂ M_A U_ext := fun z hz ↦
      (differentiableAt_mellin_nonneg hAm hAnn hAint_past hz).differentiableWithinAt
    let ℓ_ext : ℂ → ℂ := fun z ↦ (ε_sign : ℂ) * z * (M_A z - (C : ℂ) / (z - 1 / 2) + H_fin z)
    have hℓ_ext_diff : DifferentiableOn ℂ ℓ_ext U_ext := by
      have hneh : ∀ z ∈ U_ext, z - 1 / 2 ≠ 0 := fun z hz h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith [show σ_ext < z.re from hz]
      exact (differentiableOn_id.const_mul _).mul
        ((hMA_diff_ext.sub ((differentiableOn_const _).div (differentiableOn_id.sub_const _) hneh)).add
          hH_diff.differentiableOn)
    have hexp_ext : Set.EqOn (fun z ↦ Complex.exp (ℓ_ext z)) L₄ U_ext := by
      refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := (2 : ℂ))
        ((Complex.differentiable_exp.comp_differentiableOn hℓ_ext_diff).analyticOnNhd
          (isOpen_lt continuous_const continuous_re))
        (differentiable_L₄.differentiableOn.analyticOnNhd (isOpen_lt continuous_const continuous_re))
        (convex_halfSpace_re_gt σ_ext).isPreconnected
        (show σ_ext < (2 : ℂ).re by simp [σ_ext]; linarith) ?_
      filter_upwards [(show IsOpen {z : ℂ | 1 < z.re} from isOpen_lt continuous_const continuous_re).mem_nhds (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)]
        with z hz
      have hzne : z ≠ 0 := by intro h0; rw [h0, zero_re] at hz; linarith
      have hval : ℓ_ext z = logL₄Series z := by
        dsimp only [ℓ_ext]
        rw [hMA_eq_gt1 z hz]
        have hεC : (ε_sign : ℂ) * (ε_sign : ℂ) = 1 := by exact_mod_cast hε_sq
        calc (ε_sign : ℂ) * z *
              (((ε_sign : ℂ) * (logL₄Series z / z) + (C : ℂ) / (z - 1 / 2) - H_fin z) -
                (C : ℂ) / (z - 1 / 2) + H_fin z)
            = ((ε_sign : ℂ) * (ε_sign : ℂ)) * (z * (logL₄Series z / z)) := by ring
          _ = 1 * logL₄Series z := by rw [hεC, mul_div_cancel₀ _ hzne]
          _ = logL₄Series z := one_mul _
      rw [hval, exp_logL₄Series hz]
    have hub : ∀ x ∈ Zre, x ≤ σ_ext := by
      rintro x (rfl | ⟨s, rfl, _, hs0⟩)
      · exact hσ_ext_gt.le
      · by_contra hgt; push Not at hgt
        exact Complex.exp_ne_zero _ (hs0 ▸ hexp_ext hgt)
    have hle : σ₀ ≤ σ_ext := csSup_le hZre_ne hub
    dsimp only [σ_ext] at hle
    linarith
  -- Assemble all conclusions now that σ₀ = 1/2
  have hzero_free : ∀ s : ℂ, 1 / 2 < s.re → L₄ s ≠ 0 := fun s hs ↦
    hL₄_ne_zero_gt s (hσ₀_eq_half.symm ▸ hs)
  have hMA_diff_half : DifferentiableOn ℂ M_A {z : ℂ | 1 / 2 < z.re} := by
    intro z hz
    have hzre : (1 : ℝ) / 2 < z.re := hz
    let σm : ℝ := (1 / 2 + z.re) / 2
    have hσm1 : σ₀ < σm := by rw [hσ₀_eq_half]; dsimp only [σm]; linarith
    have hσmz : σm < z.re := by dsimp only [σm]; linarith
    exact (differentiableAt_mellin_nonneg hAm hAnn (hAint_gt_σ₀ hσm1) hσmz).differentiableWithinAt
  have hG₁_diff_half : DifferentiableOn ℂ G₁ {z : ℂ | 1 / 2 < z.re} := by
    simpa [Ω, hσ₀_eq_half] using hG₁_diff
  have hG₁_eq_MA_half : Set.EqOn G₁ M_A {z : ℂ | 1 / 2 < z.re} := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := (2 : ℂ))
      (hG₁_diff_half.analyticOnNhd (isOpen_lt continuous_const continuous_re))
      (hMA_diff_half.analyticOnNhd (isOpen_lt continuous_const continuous_re))
      (convex_halfSpace_re_gt (1 / 2)).isPreconnected
      (show (1 : ℝ) / 2 < (2 : ℂ).re by simp; norm_num) ?_
    filter_upwards [(show IsOpen {z : ℂ | 1 < z.re} from isOpen_lt continuous_const continuous_re).mem_nhds (show (2 : ℂ) ∈ {z : ℂ | 1 < z.re} by norm_num)]
      with z hz
    exact hG₁_eq_MA z hz
  refine ⟨hzero_free, ℓ₁, ?_, ?_, ?_, ?_⟩
  · simpa [Ω, hσ₀_eq_half] using hℓ₁_diff
  · intro s hs; exact hℓ₁_exp s (by simpa [Ω, hσ₀_eq_half] using hs)
  · intro s hs
    exact (mellin_tail_split hε hC hN₀_real hs (hAint_gt_σ₀ (hσ₀_eq_half.symm ▸ hs)) hAnn).1
  · intro s hs
    have hsp := (mellin_tail_split hε hC hN₀_real hs (hAint_gt_σ₀ (hσ₀_eq_half.symm ▸ hs)) hAnn).2
    have hGeq : G₁ s = M_A s := hG₁_eq_MA_half hs
    have h_eq1 : (ε_sign : ℂ) * (ℓ₁ s / s) =
        (ε_sign : ℂ) * ∫ t in Set.Ioi (1 : ℝ), (J_sum ⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
      dsimp only [G₁, M_A, A, H_fin, B] at hGeq
      linear_combination hGeq + hsp
    exact mul_left_cancel₀ hε_ne h_eq1


/- Section 3: Pillar 2 (Zero counting and `∑ m(γ)/(1/4 + γ²) < ∞` via even `ξ₄` and Blaschke + Harnack) -/

lemma one_le_norm_canonicalFactor {ρ : ℝ} {u w : ℂ} (hu : u ∈ Metric.ball (0 : ℂ) ρ)
    (hw : w ∈ Metric.closedBall (0 : ℂ) ρ) (hwu : w ≠ u) :
    1 ≤ ‖Complex.canonicalFactor ρ u w‖ := by
  have hρ : 0 < ρ := Metric.pos_of_mem_ball hu
  rw [mem_ball_zero_iff] at hu
  rw [mem_closedBall_zero_iff] at hw
  have hden : 0 < ‖(ρ : ℂ) * (w - u)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    exact mul_pos hρ (norm_pos_iff.mpr (sub_ne_zero.mpr hwu))
  rw [Complex.canonicalFactor_apply, norm_div, one_le_div hden]
  have hsq : ‖(ρ : ℂ) * (w - u)‖ ^ 2 ≤ ‖(ρ : ℂ) ^ 2 - conj u * w‖ ^ 2 := by
    have h1 : ‖(ρ : ℂ) ^ 2 - conj u * w‖ ^ 2 =
        ρ ^ 4 - 2 * ρ ^ 2 * (conj u * w).re + ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, map_pow Complex.normSq,
        Complex.normSq_ofReal, Complex.normSq_mul, Complex.normSq_conj,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      have hre : ((ρ : ℂ) ^ 2 * conj (conj u * w)).re = ρ ^ 2 * (conj u * w).re := by
        rw [show (ρ : ℂ) ^ 2 = ((ρ ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
          Complex.conj_re]
      rw [hre]; ring
    have h2 : ‖(ρ : ℂ) * (w - u)‖ ^ 2 =
        ρ ^ 2 * (‖w‖ ^ 2 - 2 * (conj u * w).re + ‖u‖ ^ 2) := by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      have hre : (w * conj u).re = (conj u * w).re := by rw [mul_comm]
      rw [hre]; ring
    rw [h1, h2]
    have hdiff : (ρ ^ 4 - 2 * ρ ^ 2 * (conj u * w).re + ‖u‖ ^ 2 * ‖w‖ ^ 2) -
        ρ ^ 2 * (‖w‖ ^ 2 - 2 * (conj u * w).re + ‖u‖ ^ 2) =
        (ρ ^ 2 - ‖u‖ ^ 2) * (ρ ^ 2 - ‖w‖ ^ 2) := by ring
    have hnn1 : 0 ≤ ρ ^ 2 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
    have hnn2 : 0 ≤ ρ ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    linarith [mul_nonneg hnn1 hnn2]
  nlinarith [norm_nonneg ((ρ : ℂ) * (w - u)), norm_nonneg ((ρ : ℂ) ^ 2 - conj u * w)]

lemma re_herglotzRieszKernel_ge {ρ : ℝ} {w z : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) ρ)
    (hz : z ∈ Metric.sphere (0 : ℂ) ρ) :
    (ρ - ‖w‖) / (ρ + ‖w‖) ≤ (herglotzRieszKernel 0 w z).re := by
  have hρ : 0 < ρ := Metric.pos_of_mem_ball hw
  rw [mem_ball_zero_iff] at hw
  rw [mem_sphere_zero_iff_norm] at hz
  have hzw : z - w ≠ 0 := by
    intro h0; have : z = w := sub_eq_zero.mp h0; rw [this] at hz; linarith
  have hden_pos : 0 < ‖z - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hzw)
  have hre : (herglotzRieszKernel 0 w z).re = (ρ ^ 2 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2 := by
    rw [herglotzRieszKernel_def, sub_zero, sub_zero, Complex.div_re, Complex.normSq_eq_norm_sq]
    have hnum : (z + w).re * (z - w).re + (z + w).im * (z - w).im = ρ ^ 2 - ‖w‖ ^ 2 := by
      have hz2 : z.re ^ 2 + z.im ^ 2 = ρ ^ 2 := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz]
      have hw2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
      simp only [add_re, sub_re, add_im, sub_im]
      linarith
    rw [← add_div, hnum]
  rw [hre]
  have htri : ‖z - w‖ ≤ ρ + ‖w‖ := by
    calc ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
      _ = ρ + ‖w‖ := by rw [hz]
  have htri2 : ‖z - w‖ ^ 2 ≤ (ρ + ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hnum_nn : 0 ≤ ρ ^ 2 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  calc (ρ - ‖w‖) / (ρ + ‖w‖)
      = (ρ ^ 2 - ‖w‖ ^ 2) / (ρ + ‖w‖) ^ 2 := by
        have hpos : 0 < ρ + ‖w‖ := by linarith [norm_nonneg w]
        field_simp; ring
    _ ≤ (ρ ^ 2 - ‖w‖ ^ 2) / ‖z - w‖ ^ 2 := div_le_div_of_nonneg_left hnum_nn hden_pos htri2

end GoldbachChebyshevModFour
