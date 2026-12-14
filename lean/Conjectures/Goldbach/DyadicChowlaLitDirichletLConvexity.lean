import Mathlib
import Conjectures.Goldbach.PetrowYoung2023WeylSubconvexityAndBurgessCharacterSums

-- The Abel-summation block below (truncated sum plus tail for LFunction) is adapted from the
-- verified library module Conjectures.Cuts.Task210bb614adf36e462009f5f5, section DirichletAbelCore.
noncomputable section

namespace Conjectures.Goldbach.CvxLAux

open Complex Real Filter MeasureTheory Finset
open scoped Topology

def charPsum {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 0 n, χ (k : ZMod q)

lemma charPsum_add_period {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (n : ℕ) :
    charPsum χ (n + q) = charPsum χ n := by
  unfold charPsum
  have hsplit : Finset.Icc 0 (n + q) = Finset.Icc 0 n ∪ Finset.Ioc n (n + q) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 0 n) (Finset.Ioc n (n + q)) := by
    rw [Finset.disjoint_left]; intro k h1 h2; simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  suffices h0 : ∑ k ∈ Finset.Ioc n (n + q), χ (k : ZMod q) = 0 by rw [h0, add_zero]
  have hbij : ∑ k ∈ Finset.Ioc n (n + q), χ (k : ZMod q) = ∑ x : ZMod q, χ x := by
    refine Finset.sum_bij (fun k _ => (k : ZMod q)) (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro a ha b hb hab
      simp only [Finset.mem_Ioc] at ha hb
      have hq : 0 < q := NeZero.pos q
      have hmod : a % q = b % q := (ZMod.natCast_eq_natCast_iff' a b q).mp hab
      have ha_eq : q * (a / q) + a % q = a := Nat.div_add_mod a q
      have hb_eq : q * (b / q) + b % q = b := Nat.div_add_mod b q
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiv_lt : a / q < b / q := by nlinarith
        have hstep : q * (a / q) + q ≤ q * (b / q) := by
          have : a / q + 1 ≤ b / q := hdiv_lt
          nlinarith
        omega
      · have hdiv_lt : b / q < a / q := by nlinarith
        have hstep : q * (b / q) + q ≤ q * (a / q) := by
          have : b / q + 1 ≤ a / q := hdiv_lt
          nlinarith
        omega
    · intro x _
      have hq : 0 < q := NeZero.pos q
      let r := (x.val + q - (n + 1) % q) % q
      refine ⟨n + 1 + r, ?_, ?_⟩
      · simp only [Finset.mem_Ioc]
        have hr : r < q := Nat.mod_lt _ hq
        omega
      · have hmod : (n + 1 + r) % q = x.val := by
          dsimp [r]
          have hx : x.val < q := x.val_lt
          have hlt : (n + 1) % q < q := Nat.mod_lt _ hq
          have h1 : (n + 1 + (x.val + q - (n + 1) % q) % q) % q =
              ((n + 1) % q + (x.val + q - (n + 1) % q)) % q := by
            rw [Nat.add_mod, Nat.mod_mod]
            conv_rhs => rw [Nat.add_mod, Nat.mod_mod]
          have h2 : (n + 1) % q + (x.val + q - (n + 1) % q) = x.val + q := by omega
          rw [h1, h2, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
        have hcast : ((n + 1 + r : ℕ) : ZMod q) = ((x.val : ℕ) : ZMod q) :=
          (ZMod.natCast_eq_natCast_iff' _ _ q).mpr (by rw [hmod, Nat.mod_eq_of_lt x.val_lt])
        rw [hcast, ZMod.natCast_zmod_val]
  rw [hbij]
  exact MulChar.sum_eq_zero_of_ne_one hχ

lemma charPsum_mod {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (n : ℕ) :
    charPsum χ n = charPsum χ (n % q) := by
  have hdiv : ∀ k, charPsum χ (n % q + k * q) = charPsum χ (n % q) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have heq : n % q + (k + 1) * q = (n % q + k * q) + q := by ring
      rw [heq, charPsum_add_period hχ, ih]
  have hn : n = n % q + (n / q) * q := by
    have := Nat.div_add_mod n q; rw [Nat.mul_comm] at this; omega
  conv_lhs => rw [hn]
  exact hdiv (n / q)

lemma char_apply_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    χ (0 : ZMod q) = 0 := by
  have hq1 : q ≠ 1 := fun h1 => hχ (by subst h1; exact Subsingleton.elim χ 1)
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq1
  exact χ.map_nonunit not_isUnit_zero

lemma charPsum_zero_of_dvd {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {n : ℕ} (hdvd : q ∣ n) :
    charPsum χ n = 0 := by
  rw [charPsum_mod hχ, Nat.mod_eq_zero_of_dvd hdvd]
  unfold charPsum
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_zero]
  exact char_apply_zero hχ

lemma norm_charPsum_le_q {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (n : ℕ) :
    ‖charPsum χ n‖ ≤ (q : ℝ) := by
  rw [charPsum_mod hχ]
  unfold charPsum
  have h1 : ‖∑ k ∈ Finset.Icc 0 (n % q), χ (k : ZMod q)‖ ≤
      ∑ k ∈ Finset.Icc 0 (n % q), ‖χ (k : ZMod q)‖ := norm_sum_le _ _
  have h2 : ∑ k ∈ Finset.Icc 0 (n % q), ‖χ (k : ZMod q)‖ ≤ ∑ _k ∈ Finset.Icc 0 (n % q), (1 : ℝ) := by
    refine Finset.sum_le_sum fun k _ => ?_
    by_cases hu : IsUnit (k : ZMod q)
    · obtain ⟨u, hu⟩ := hu
      rw [← hu]
      have hpow : (χ (u : ZMod q)) ^ (Fintype.card (ZMod q)ˣ) = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
      have hnorm : ‖χ (u : ZMod q)‖ ^ (Fintype.card (ZMod q)ˣ) = 1 := by
        rw [← norm_pow, hpow, norm_one]
      have hpos : 0 < Fintype.card (ZMod q)ˣ := Fintype.card_pos
      by_contra hgt
      push Not at hgt
      have : 1 < ‖χ (u : ZMod q)‖ ^ (Fintype.card (ZMod q)ˣ) := one_lt_pow₀ hgt hpos.ne'
      linarith
    · rw [χ.map_nonunit hu, norm_zero]; norm_num
  have hcard : (Finset.Icc 0 (n % q)).card ≤ q := by
    rw [Nat.card_Icc]; have := Nat.mod_lt n (NeZero.pos q); omega
  calc ‖∑ k ∈ Finset.Icc 0 (n % q), χ (k : ZMod q)‖
      ≤ ∑ _k ∈ Finset.Icc 0 (n % q), (1 : ℝ) := h1.trans h2
    _ = ((Finset.Icc 0 (n % q)).card : ℝ) := by simp
    _ ≤ (q : ℝ) := by exact_mod_cast hcard

lemma hasDerivAt_ofReal_cpow_neg (s : ℂ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) (-s * (t : ℂ) ^ (-(s + 1))) t := by
  have hslit : (t : ℂ) ∈ Complex.slitPlane := Complex.ofReal_mem_slitPlane.mpr ht
  have h1 : HasDerivAt (fun z : ℂ => z ^ (-s)) (-s * (t : ℂ) ^ (-s - 1)) (t : ℂ) := by
    simpa [mul_one] using (hasDerivAt_id (t : ℂ)).cpow_const hslit (c := -s)
  have h2 : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) (-s * (t : ℂ) ^ (-s - 1)) t :=
    h1.comp_ofReal
  convert h2 using 1
  congr 2; ring

lemma LFunction_eq_integral_of_one_lt_re {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    DirichletCharacter.LFunction χ s =
      s * ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-(s + 1)) * charPsum χ ⌊t⌋₊ := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hχ0 : χ (0 : ZMod q) = 0 := char_apply_zero hχ
  have hsumm : LSeriesSummable (fun n : ℕ => χ (n : ZMod q)) s :=
    DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have htend_L : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 0 N, (k : ℂ) ^ (-s) * χ (k : ZMod q))
      atTop (𝓝 (LSeries (fun n : ℕ => χ (n : ZMod q)) s)) := by
    have ht := hsumm.hasSum.tendsto_sum_nat
    have hcongr : ∀ N : ℕ, ∑ k ∈ Finset.Icc 0 N, (k : ℂ) ^ (-s) * χ (k : ZMod q) =
        ∑ k ∈ Finset.range (N + 1), LSeries.term (fun n : ℕ => χ (n : ZMod q)) s k := by
      intro N
      rw [← Nat.range_succ_eq_Icc_zero]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = 0
      · subst hk; simp [LSeries.term, hχ0]
      · simp [LSeries.term, hk, div_eq_mul_inv, Complex.cpow_neg, mul_comm]
    simp_rw [hcongr]
    exact ht.comp (tendsto_add_atTop_nat 1)
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  have hf_diff : ∀ t ∈ Set.Ici (1 : ℝ), DifferentiableAt ℝ f t := fun t ht =>
    (hasDerivAt_ofReal_cpow_neg s (by linarith [Set.mem_Ici.mp ht])).differentiableAt
  have hf_deriv : ∀ t : ℝ, 0 < t → deriv f t = -s * (t : ℂ) ^ (-(s + 1)) := fun t ht =>
    (hasDerivAt_ofReal_cpow_neg s ht).deriv
  have hf_cont : ContinuousOn (deriv f) (Set.Ici (1 : ℝ)) := by
    have hcont : ContinuousOn (fun t : ℝ => -s * (t : ℂ) ^ (-(s + 1))) (Set.Ici (1 : ℝ)) := by
      refine continuousOn_const.mul ?_
      intro t ht
      have hpos : 0 < t := by linarith [Set.mem_Ici.mp ht]
      exact (Complex.continuousAt_ofReal_cpow_const t (-(s + 1)) (Or.inr hpos.ne')).continuousWithinAt
    exact hcont.congr fun t ht => hf_deriv t (by linarith [Set.mem_Ici.mp ht])
  have hlim0 : Tendsto (fun n : ℕ => f n * charPsum χ n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ᶠ n : ℕ in atTop, ‖f n * charPsum χ n‖ ≤ (q : ℝ) * (n : ℝ) ^ (-s.re) := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      rw [norm_mul]
      have hfn : ‖f (n : ℝ)‖ = (n : ℝ) ^ (-s.re) := by
        change ‖((n : ℝ) : ℂ) ^ (-s)‖ = (n : ℝ) ^ (-s.re)
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hn0]
        simp
      rw [hfn, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_charPsum_le_q hχ n) (by positivity)
    have h0 : Tendsto (fun n : ℕ => (q : ℝ) * (n : ℝ) ^ (-s.re)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re)).comp tendsto_natCast_atTop_atTop).const_mul (q : ℝ)
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbd h0
  have hdom : (fun t : ℝ => deriv f t * charPsum χ ⌊t⌋₊) =O[atTop] (fun t : ℝ => t ^ (-(s.re + 1))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨‖s‖ * (q : ℝ), ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := by linarith
    rw [hf_deriv t ht0, norm_mul, norm_mul, norm_neg,
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le _)]
    have h1 := norm_charPsum_le_q hχ ⌊t⌋₊
    have h2 : 0 ≤ ‖s‖ * t ^ (-(s.re + 1)) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  have hint_g : IntegrableAtFilter (fun t : ℝ => t ^ (-(s.re + 1))) atTop := by
    have hi : IntegrableOn (fun t : ℝ => t ^ (-(s.re + 1))) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    exact ⟨Set.Ioi 1, Ioi_mem_atTop 1, hi⟩
  have habel := tendsto_sum_mul_atTop_nhds_one_sub_integral₀ (c := fun k => χ (k : ZMod q))
    (f := f) (by simpa using hχ0) hf_diff (hf_cont.locallyIntegrableOn measurableSet_Ici) hlim0 hdom hint_g
  have heq := tendsto_nhds_unique htend_L habel
  rw [heq, zero_sub]
  have hint_congr : ∫ t in Set.Ioi (1 : ℝ), deriv f t * charPsum χ ⌊t⌋₊ =
      -s * ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-(s + 1)) * charPsum χ ⌊t⌋₊ := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [hf_deriv t (by linarith [Set.mem_Ioi.mp ht]), mul_assoc]
  change -(∫ t in Set.Ioi (1 : ℝ), deriv f t * charPsum χ ⌊t⌋₊) = _
  rw [hint_congr]; ring

lemma differentiableOn_abelIntegral {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) :
    DifferentiableOn ℂ (fun s : ℂ => ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-(s + 1)) * charPsum χ ⌊t⌋₊)
      {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hσ₀ : 0 < s₀.re := hs₀
  set ε : ℝ := s₀.re / 2 with hε_def
  have hε_pos : 0 < ε := by linarith
  let F : ℂ → ℝ → ℂ := fun s t => (t : ℂ) ^ (-(s + 1)) * charPsum χ ⌊t⌋₊
  let F' : ℂ → ℝ → ℂ := fun s t => -((Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1))) * charPsum χ ⌊t⌋₊
  let bound : ℝ → ℝ := fun t => (q : ℝ) * Real.log t * t ^ (-(ε + 1))
  have hmeas_char : AEStronglyMeasurable (fun t : ℝ => charPsum χ ⌊t⌋₊) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hm : Measurable (fun t : ℝ => (fun n : ℕ => charPsum χ n) ⌊t⌋₊) :=
      (measurable_of_countable (fun n : ℕ => charPsum χ n)).comp Nat.measurable_floor
    exact hm.aestronglyMeasurable
  have hF_meas : ∀ᶠ s in 𝓝 s₀, AEStronglyMeasurable (F s) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    refine Eventually.of_forall fun s => ?_
    have hm1 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := fun t ht =>
      (Complex.continuousAt_ofReal_cpow_const t (-(s + 1)) (Or.inr (by linarith [Set.mem_Ioi.mp ht]))).continuousWithinAt
    exact (hm1.aestronglyMeasurable measurableSet_Ioi).mul hmeas_char
  have hF_int : Integrable (F s₀) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hdom : IntegrableOn (fun t : ℝ => (q : ℝ) * t ^ (-(s₀.re + 1))) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (q : ℝ)
    refine hdom.mono' (hF_meas.self_of_nhds) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    dsimp [F]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_charPsum_le_q hχ ⌊t⌋₊) (by positivity)
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hm1 : ContinuousOn (fun t : ℝ => -((Real.log t : ℂ) * (t : ℂ) ^ (-(s₀ + 1)))) (Set.Ioi (1 : ℝ)) := by
      refine ContinuousOn.neg ?_
      refine (Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono fun t ht =>
        ne_of_gt (by linarith [Set.mem_Ioi.mp ht]))).mul ?_
      intro t ht
      exact (Complex.continuousAt_ofReal_cpow_const t (-(s₀ + 1)) (Or.inr (by linarith [Set.mem_Ioi.mp ht]))).continuousWithinAt
    exact (hm1.aestronglyMeasurable measurableSet_Ioi).mul hmeas_char
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi (1 : ℝ))) := by
    have hdom : IntegrableOn (fun t : ℝ => (q : ℝ) * (2 / ε) * t ^ (-(ε / 2 + 1))) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul _
    refine hdom.mono' ?_ ?_
    · have hc : ContinuousOn bound (Set.Ioi (1 : ℝ)) := by
        refine (continuousOn_const.mul (Real.continuousOn_log.mono fun t ht =>
          ne_of_gt (by linarith [Set.mem_Ioi.mp ht]))).mul ?_
        intro t ht
        exact (Real.continuousAt_rpow_const t (-(ε + 1)) (Or.inl (by linarith [Set.mem_Ioi.mp ht]))).continuousWithinAt
      exact hc.aestronglyMeasurable measurableSet_Ioi
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 < t := Set.mem_Ioi.mp ht
      have ht0 : 0 < t := by linarith
      have hlog_le : Real.log t ≤ (2 / ε) * t ^ (ε / 2) := by
        have h1 : (ε / 2) * Real.log t ≤ Real.exp ((ε / 2) * Real.log t) :=
          (Real.add_one_le_exp _).trans' (by linarith)
        rw [mul_comm, ← Real.rpow_def_of_pos ht0] at h1
        have h2 : Real.log t ≤ t ^ (ε / 2) / (ε / 2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
        linarith [show t ^ (ε / 2) / (ε / 2) = (2 / ε) * t ^ (ε / 2) by field_simp [hε_pos.ne']]
      have hnn : 0 ≤ bound t := by
        dsimp [bound]
        have : 0 ≤ Real.log t := Real.log_nonneg ht1.le
        positivity
      rw [Real.norm_of_nonneg hnn]
      dsimp [bound]
      have hrpow : t ^ (ε / 2) * t ^ (-(ε + 1)) = t ^ (-(ε / 2 + 1)) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      calc (q : ℝ) * Real.log t * t ^ (-(ε + 1))
          ≤ (q : ℝ) * ((2 / ε) * t ^ (ε / 2)) * t ^ (-(ε + 1)) := by
            gcongr
        _ = (q : ℝ) * (2 / ε) * (t ^ (ε / 2) * t ^ (-(ε + 1))) := by ring
        _ = (q : ℝ) * (2 / ε) * t ^ (-(ε / 2 + 1)) := by rw [hrpow]
  have hbound_le : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ∀ s ∈ Metric.ball s₀ ε, ‖F' s t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
    have ht1 : 1 < t := Set.mem_Ioi.mp ht
    have ht0 : 0 < t := by linarith
    have hsre : ε ≤ s.re := by
      have hdist : |s.re - s₀.re| ≤ ‖s - s₀‖ := Complex.abs_re_le_norm (s - s₀)
      have hball : ‖s - s₀‖ < ε := by simpa [dist_eq_norm] using Metric.mem_ball.mp hs
      linarith [(abs_le.mp (hdist.trans hball.le)).1]
    dsimp [F', bound]
    rw [norm_mul, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg ht1.le),
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
    have hrpow : t ^ (-(s.re + 1)) ≤ t ^ (-(ε + 1)) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    have hch := norm_charPsum_le_q hχ ⌊t⌋₊
    have hlog_nn : 0 ≤ Real.log t := Real.log_nonneg ht1.le
    calc Real.log t * t ^ (-(s.re + 1)) * ‖charPsum χ ⌊t⌋₊‖
        ≤ Real.log t * t ^ (-(ε + 1)) * (q : ℝ) := by
          gcongr
      _ = (q : ℝ) * Real.log t * t ^ (-(ε + 1)) := by ring
  have hdiff : ∀ᵐ t ∂(volume.restrict (Set.Ioi (1 : ℝ))),
      ∀ s ∈ Metric.ball s₀ ε, HasDerivAt (fun z => F z t) (F' s t) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s _
    have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
    have htne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
    have h1 : HasDerivAt (fun z : ℂ => -(z + 1)) (-1 : ℂ) s :=
      ((hasDerivAt_id s).add_const (1 : ℂ)).neg
    have h2 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (-(z + 1)))
        ((t : ℂ) ^ (-(s + 1)) * Complex.log (t : ℂ) * (-1)) s :=
      h1.const_cpow (Or.inl htne)
    have hlog : Complex.log (t : ℂ) = (Real.log t : ℂ) := (Complex.ofReal_log ht0.le).symm
    have h3 : HasDerivAt (fun z : ℂ => (t : ℂ) ^ (-(z + 1)))
        (-((Real.log t : ℂ) * (t : ℂ) ^ (-(s + 1)))) s := by
      convert h2 using 1; rw [hlog]; ring
    exact h3.mul_const (charPsum χ ⌊t⌋₊)
  have hhd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hε_pos)
    hF_meas hF_int hF'_meas hbound_le hbound_int hdiff).2
  exact hhd.differentiableAt.differentiableWithinAt

theorem LFunction_eq_integral_of_re_pos {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s =
      s * ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-(s + 1)) * charPsum χ ⌊t⌋₊ := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := convex_halfSpace_re_gt 0
  have hU_preconn : IsPreconnected U := hU_conv.isPreconnected
  let f : ℂ → ℂ := DirichletCharacter.LFunction χ
  let g : ℂ → ℂ := fun z => z * ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-(z + 1)) * charPsum χ ⌊t⌋₊
  have hf_ana : AnalyticOnNhd ℂ f U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU_open
  have hg_ana : AnalyticOnNhd ℂ g U :=
    (differentiableOn_id.mul (differentiableOn_abelIntegral hχ)).analyticOnNhd hU_open
  have hz₀ : (2 : ℂ) ∈ U := by simp [U]
  have heq_near : f =ᶠ[𝓝 (2 : ℂ)] g := by
    have hopen2 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen2.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact LFunction_eq_integral_of_one_lt_re hχ hz
  exact hf_ana.eqOn_of_preconnected_of_eventuallyEq hg_ana hU_preconn hz₀ heq_near hs

theorem LFunction_eq_psum_add_tail {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {N : ℕ} (hN : 1 ≤ N) (hdvd : q ∣ N) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s =
      (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s) * χ (k : ZMod q)) +
      s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-(s + 1)) * charPsum χ ⌊t⌋₊ := by
  rw [LFunction_eq_integral_of_re_pos hχ hs]
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hint_full : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1)) * charPsum χ ⌊t⌋₊) (Set.Ioi (1 : ℝ)) := by
    have hdom : IntegrableOn (fun t : ℝ => (q : ℝ) * t ^ (-(s.re + 1))) (Set.Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).const_mul (q : ℝ)
    refine hdom.mono' ?_ ?_
    · have hm1 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Set.Ioi (1 : ℝ)) := fun t ht =>
        (Complex.continuousAt_ofReal_cpow_const t (-(s + 1)) (Or.inr (by linarith [Set.mem_Ioi.mp ht]))).continuousWithinAt
      have hm2 : Measurable (fun t : ℝ => (fun n : ℕ => charPsum χ n) ⌊t⌋₊) :=
        (measurable_of_countable (fun n : ℕ => charPsum χ n)).comp Nat.measurable_floor
      exact (hm1.aestronglyMeasurable measurableSet_Ioi).mul hm2.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht0 : 0 < t := by linarith [Set.mem_Ioi.mp ht]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_charPsum_le_q hχ ⌊t⌋₊) (by positivity)
  have hsplit_set : Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) (N : ℝ) ∪ Set.Ioi (N : ℝ) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro h; rcases le_or_gt t (N : ℝ) with h1 | h2; exact Or.inl ⟨h, h1⟩; exact Or.inr h2
    · rintro (⟨h, _⟩ | h); exact h; linarith
  have hdisj : Disjoint (Set.Ioc (1 : ℝ) (N : ℝ)) (Set.Ioi (N : ℝ)) := by
    rw [Set.disjoint_left]; intro t h1 h2; linarith [h1.2, Set.mem_Ioi.mp h2]
  have hint1 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1)) * charPsum χ ⌊t⌋₊) (Set.Ioc (1 : ℝ) (N : ℝ)) :=
    hint_full.mono_set (fun t ht => ht.1)
  have hint2 : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1)) * charPsum χ ⌊t⌋₊) (Set.Ioi (N : ℝ)) :=
    hint_full.mono_set (fun t ht => lt_of_le_of_lt hN1 ht)
  rw [hsplit_set, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint1 hint2, mul_add]
  congr 1
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  have hf_diff : ∀ t ∈ Set.Icc (1 : ℝ) (N : ℝ), DifferentiableAt ℝ f t := fun t ht =>
    (hasDerivAt_ofReal_cpow_neg s (by linarith [ht.1])).differentiableAt
  have hf_deriv : ∀ t : ℝ, 0 < t → deriv f t = -s * (t : ℂ) ^ (-(s + 1)) := fun t ht =>
    (hasDerivAt_ofReal_cpow_neg s ht).deriv
  have hf_cont : ContinuousOn (deriv f) (Set.Icc (1 : ℝ) (N : ℝ)) := by
    have hcont : ContinuousOn (fun t : ℝ => -s * (t : ℂ) ^ (-(s + 1))) (Set.Icc (1 : ℝ) (N : ℝ)) := by
      refine continuousOn_const.mul ?_
      intro t ht
      exact (Complex.continuousAt_ofReal_cpow_const t (-(s + 1)) (Or.inr (by linarith [ht.1]))).continuousWithinAt
    exact hcont.congr fun t ht => hf_deriv t (by linarith [ht.1])
  have habel := sum_mul_eq_sub_integral_mul₀' (c := fun k => χ (k : ZMod q)) (f := f)
    (by simpa using char_apply_zero hχ) N hf_diff hf_cont.integrableOn_Icc
  have hsum_eq : ∑ k ∈ Finset.Icc 0 N, f k * χ (k : ZMod q) =
      ∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s) * χ (k : ZMod q) := by
    have h0 : Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [h0, Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, char_apply_zero hχ, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun k _ => by dsimp [f]
  have hA_N : ∑ k ∈ Finset.Icc 0 N, χ (k : ZMod q) = 0 := charPsum_zero_of_dvd hχ hdvd
  rw [hsum_eq, hA_N, mul_zero, zero_sub] at habel
  have hint_eq : ∫ t in Set.Ioc (1 : ℝ) (N : ℝ), deriv f t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, χ (k : ZMod q) =
      -s * ∫ t in Set.Ioc (1 : ℝ) (N : ℝ), (t : ℂ) ^ (-(s + 1)) * charPsum χ ⌊t⌋₊ := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [hf_deriv t (by linarith [ht.1]), mul_assoc]; rfl
  rw [hint_eq, neg_mul, neg_neg] at habel
  exact habel.symm

end Conjectures.Goldbach.CvxLAux

end

namespace Conjectures.Goldbach.CvxLAux

open Complex Real Filter MeasureTheory Finset

lemma tail_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {N : ℕ} (hN : 1 ≤ N)
    {s : ℂ} (hs : 0 < s.re) :
    ‖s * ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-(s + 1)) * charPsum χ ⌊t⌋₊‖ ≤
      ‖s‖ * ((q : ℝ) * ((N : ℝ) ^ (-s.re) / s.re)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  rw [norm_mul]
  gcongr
  have hg : IntegrableOn (fun t : ℝ => (q : ℝ) * t ^ (-(s.re + 1))) (Set.Ioi (N : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hN0).const_mul (q : ℝ)
  refine (norm_integral_le_of_norm_le hg ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans hN0 ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_charPsum_le_q hχ ⌊t⌋₊) (by positivity)
  · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hN0]
    have : -(s.re + 1) + 1 = -s.re := by ring
    rw [this]
    have hne : s.re ≠ 0 := hs.ne'
    field_simp

lemma term_eq (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (c : ℂ) :
    (k : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) * c =
      c * (((k : ℝ) ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (((t * Real.log (k : ℝ)) : ℝ) : ℂ)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hkc : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  rw [Complex.cpow_def_of_ne_zero hkc, Real.rpow_def_of_pos hk0, Complex.ofReal_exp]
  have hlog : Complex.log (k : ℂ) = ((Real.log (k : ℝ) : ℝ) : ℂ) := by
    have h := Complex.ofReal_log hk0.le
    rw [Complex.ofReal_natCast] at h
    exact h.symm
  rw [hlog]
  have hsplit : Complex.exp (((Real.log (k : ℝ) : ℝ) : ℂ) * -((1 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
      Complex.exp (((Real.log (k : ℝ) * -((1 : ℝ) / 2) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * (((t * Real.log (k : ℝ)) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hsplit]
  ring

lemma prim_cond {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) :
    ∀ d : ℕ, 1 ≤ d → d < q → d ∣ q →
      ∃ a b : ℕ, Nat.Coprime a q ∧ Nat.Coprime b q ∧ a % d = b % d ∧
        χ (a : ZMod q) ≠ χ (b : ZMod q) := by
  intro d hd1 hdq hdvd
  by_contra hcon
  push Not at hcon
  have hF : χ.FactorsThrough d := by
    rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap (χ := χ) hdvd]
    intro u hu
    rw [MonoidHom.mem_ker] at hu ⊢
    set a : ℕ := (u : ZMod q).val with ha_def
    have hau : ((a : ℕ) : ZMod q) = (u : ZMod q) := ZMod.natCast_zmod_val _
    have hcop : Nat.Coprime a q := by
      rw [← ZMod.isUnit_iff_coprime, hau]; exact u.isUnit
    have hcast : ((a : ℕ) : ZMod d) = ((1 : ℕ) : ZMod d) := by
      have h1 := congrArg (fun v : (ZMod d)ˣ => (v : ZMod d)) hu
      simp only [ZMod.unitsMap_def, Units.coe_map, Units.val_one] at h1
      rw [← hau] at h1
      simpa [ZMod.castHom_apply, ZMod.cast_natCast hdvd] using h1
    have hmod : a % d = 1 % d := (ZMod.natCast_eq_natCast_iff' a 1 d).mp hcast
    have hval := hcon a 1 hcop (Nat.coprime_one_left q) hmod
    rw [hau, Nat.cast_one, map_one] at hval
    ext
    simp [hval]
  have hle : χ.conductor ≤ d := Nat.sInf_le ((DirichletCharacter.mem_conductorSet_iff χ).mpr hF)
  rw [hχ] at hle
  omega

lemma ne_one_of_prim {q : ℕ} [NeZero q] (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q)
    (hχ : χ.IsPrimitive) : χ ≠ 1 := by
  rintro rfl
  have h := DirichletCharacter.conductor_one (R := ℂ) (n := q)
  rw [hχ] at h
  omega

end Conjectures.Goldbach.CvxLAux

open Conjectures.Goldbach.CvxLAux in
theorem Conjectures.Goldbach.DyadicChowlaLitDirichletLConvexity : (
∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q], 2 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive → ∀ (t : ℝ), ‖DirichletCharacter.LFunction χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * ((q : ℝ) * (|t| + 2)) ^ ((1 : ℝ) / 4) * (Real.log ((q : ℝ) * (|t| + 2)) + 1)
) := by
  obtain ⟨_, hPY⟩ := Conjectures.Goldbach.PetrowYoung2023WeylSubconvexityAndBurgessCharacterSums
  obtain ⟨C0, hC0, hB⟩ := hPY (1 / 12) (by norm_num)
  refine ⟨C0 + 1, by linarith, ?_⟩
  intro q _ hq χ hprim t
  have hχ1 : χ ≠ 1 := ne_one_of_prim hq χ hprim
  obtain ⟨N₀, hN₀⟩ := hB q (fun n => χ (n : ZMod q)) t hq
    (by simp)
    (fun n hn => χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]))
    (fun m n => by simp only [Nat.cast_mul, map_mul])
    (fun n => by simp only [Nat.cast_add, ZMod.natCast_self, add_zero])
    (prim_cond χ hprim)
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I with hs_def
  have hsre : s.re = 1 / 2 := by simp [s]
  have hsnorm : ‖s‖ ≤ 1 + |t| := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [this]; linarith
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  set M : ℝ := (2 * q * (1 + |t|)) ^ 2 with hM
  set N : ℕ := q * (N₀ + ⌈M⌉₊ + 1) with hN_def
  have hNge : N₀ + ⌈M⌉₊ + 1 ≤ N := Nat.le_mul_of_pos_left _ (by omega)
  have hN1 : 1 ≤ N := by omega
  have hNM : M ≤ (N : ℝ) := by
    have h1 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
    have h2 : ((⌈M⌉₊ : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : ⌈M⌉₊ ≤ N)
    linarith
  have hdvd : q ∣ N := Dvd.intro _ rfl
  have hL := LFunction_eq_psum_add_tail hχ1 hN1 hdvd (s := s) (by rw [hsre]; norm_num)
  have htail := tail_le hχ1 hN1 (s := s) (by rw [hsre]; norm_num)
  rw [hsre] at htail
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hsqrt : 2 * q * (1 + |t|) ≤ Real.sqrt N := by
    rw [show 2 * (q : ℝ) * (1 + |t|) = Real.sqrt M by
      rw [hM, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_le_sqrt hNM
  have htail1 : ‖s‖ * ((q : ℝ) * ((N : ℝ) ^ (-(1 / 2 : ℝ)) / (1 / 2))) ≤ 1 := by
    rw [Real.rpow_neg hNpos.le, ← Real.sqrt_eq_rpow]
    have hsq : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
    rw [show ‖s‖ * ((q : ℝ) * ((Real.sqrt N)⁻¹ / (1 / 2))) = 2 * q * ‖s‖ / Real.sqrt N by
      field_simp]
    rw [div_le_one hsq]
    have : 2 * (q : ℝ) * ‖s‖ ≤ 2 * q * (1 + |t|) := by gcongr
    linarith
  have hsum : (∑ k ∈ Finset.Icc 1 N, (k : ℂ) ^ (-s) * χ (k : ZMod q)) =
      ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod q) * (((n : ℝ) ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (((t * Real.log (n : ℝ)) : ℝ) : ℂ)) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    exact term_eq k (Finset.mem_Icc.mp hk).1 t _
  have hmain := hN₀ N (by omega)
  rw [← hsum] at hmain
  have hX : ((1 : ℝ) / 6 + 1 / 12) = (1 : ℝ) / 4 := by norm_num
  rw [hX] at hmain
  have hLle : ‖DirichletCharacter.LFunction χ s‖ ≤ C0 * ((q : ℝ) * (1 + |t|)) ^ ((1 : ℝ) / 4) + 1 := by
    rw [hL]
    refine (norm_add_le _ _).trans ?_
    linarith
  have hY1 : 1 ≤ (q : ℝ) * (|t| + 2) := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    nlinarith [abs_nonneg t]
  have hXY : ((q : ℝ) * (1 + |t|)) ^ ((1 : ℝ) / 4) ≤ ((q : ℝ) * (|t| + 2)) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) (by nlinarith [abs_nonneg t]) (by norm_num)
  have hY14 : 1 ≤ ((q : ℝ) * (|t| + 2)) ^ ((1 : ℝ) / 4) := Real.one_le_rpow hY1 (by norm_num)
  have hlog : 0 ≤ Real.log ((q : ℝ) * (|t| + 2)) := Real.log_nonneg hY1
  calc ‖DirichletCharacter.LFunction χ s‖
      ≤ C0 * ((q : ℝ) * (1 + |t|)) ^ ((1 : ℝ) / 4) + 1 := hLle
    _ ≤ (C0 + 1) * ((q : ℝ) * (|t| + 2)) ^ ((1 : ℝ) / 4) := by nlinarith
    _ ≤ (C0 + 1) * ((q : ℝ) * (|t| + 2)) ^ ((1 : ℝ) / 4) *
          (Real.log ((q : ℝ) * (|t| + 2)) + 1) := by
        have h0 : 0 ≤ (C0 + 1) * ((q : ℝ) * (|t| + 2)) ^ ((1 : ℝ) / 4) := by positivity
        nlinarith
