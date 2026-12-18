import Conjectures.TriangleLogSaving.SZ4.Base

open Complex Real MeasureTheory Set Filter Finset DirichletCharacter
open GoldbachR581 GoldbachR581.Triangular GoldbachZeroCount
open scoped BigOperators Topology

noncomputable section

namespace TriangleLogSavingSZ4

/-! ### Section 4: High-Zero Mean-Square Bound (`X / H < Im ρ ≤ X ^ 2`) -/

lemma abel_summation_inv_half_add_im {γ b : ℝ} (hγb : γ ≤ b) :
    ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)⁻¹ =
      ((1 / 2 : ℂ) + (b : ℂ) * Complex.I)⁻¹ +
        ∫ t in γ..b, Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 := by
  have hne : ∀ t : ℝ, (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun t h => by
    have := congrArg Complex.re h
    norm_num [Complex.mul_re] at this
  have hderiv : ∀ t ∈ Set.uIcc γ b,
      HasDerivAt (fun s : ℝ => ((1 / 2 : ℂ) + (s : ℂ) * Complex.I)⁻¹)
        (-(Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2)) t := by
    intro t _
    have hs : HasDerivAt (fun s : ℝ => (1 / 2 : ℂ) + (s : ℂ) * Complex.I) Complex.I t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt).mul_const Complex.I).const_add (1 / 2 : ℂ)
    have hinv := hs.inv (hne t)
    convert hinv using 1
    ring
  have hcont : Continuous (fun t : ℝ => -(Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2)) := by
    fun_prop (disch := intro t; exact pow_ne_zero 2 (hne t))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable γ b)
  rw [intervalIntegral.integral_neg] at hint
  have heq : -∫ t in γ..b, Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2 =
      ((1 / 2 : ℂ) + (b : ℂ) * Complex.I)⁻¹ - ((1 / 2 : ℂ) + (γ : ℂ) * Complex.I)⁻¹ := hint
  linear_combination heq

set_option maxHeartbeats 1200000 in
lemma high_zero_block_endpoint_bound
    (hRH : RiemannHypothesis)
    (D : ℝ) (hDpos : 0 < D)
    (hD : ∀ Y a T : ℝ, 2 ≤ Y → 0 ≤ a → a < T → 1 ≤ T → T ≤ Y ^ 2 →
      let F : ℝ → ℂ := fun x => ∑ᶠ y : ℝ, if a < y ∧ y ≤ T then
        ((analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) : ℕ) : ℂ) *
          Complex.exp (Complex.I * ((y * Real.log x : ℝ) : ℂ)) else 0
      let l := Real.log Y
      let B := ∑ m ∈ Finset.Ico 2 ⌈Real.sqrt (Real.log Y / 6)⌉₊,
        if (2 * Real.pi * Real.exp (-(1 / 2 : ℝ) - (3 / 10 : ℝ) / (m : ℝ)) * Y ^ (1 / (m : ℝ))) / 4 ≤ T ∧
            a < 2 * (512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * Y ^ (1 / (m : ℝ))) then
          min T (2 * (512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * Y ^ (1 / (m : ℝ)))) *
            (l / (m : ℝ)) ^ 2 else 0
      let U := if a < Y ∧ Y / l ^ 2 ≤ 2 * T then min T Y * l ^ 2 else 0
      (∫ x in Set.Icc Y (2 * Y), ‖F x‖ ^ 2 / x) ≤ D * (T * l + B + U))
    {X H d a b : ℝ} (hX : 10 ≤ X) (hH1 : 1 ≤ H) (hHX : H ≤ X)
    (hd0 : 0 ≤ d) (hdH : d ≤ H)
    (ha1 : 1 ≤ a) (hab : a < b) (hb2a : b ≤ 2 * a) (hbX2 : b ≤ X ^ 2)
    (Z : Finset ℂ) (hZ : ∀ s : ℂ, s ∈ Z ↔ 0 < s.re ∧ s.re < 1 ∧ |s.im| ≤ X ^ 2 ∧ riemannZeta s = 0) :
    let δ := 1 / (200 * X)
    let Z_k := Z.filter (fun ρ => a < ρ.im ∧ ρ.im ≤ b)
    let S_pt : ℝ → ℂ := fun x =>
      ∑ ρ ∈ Z_k, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
        (((Real.exp δ * (x + d) : ℝ) : ℂ) ^ ρ * mellin δ ρ / ρ)
    let l := Real.log (2 * X)
    let lo : ℝ → ℕ → ℝ := fun Y m =>
      2 * Real.pi * Real.exp (-(1 / 2 : ℝ) - (3 / 10 : ℝ) / (m : ℝ)) * Y ^ (1 / (m : ℝ))
    let hi : ℝ → ℕ → ℝ := fun Y m =>
      512 * Real.pi * Real.exp ((Real.log 2 + 3 / 10) / (m : ℝ)) * Y ^ (1 / (m : ℝ))
    let idx : ℝ → Finset ℕ := fun Y => Finset.Ico 2 ⌈Real.sqrt (Real.log Y / 6)⌉₊
    let B_k : ℝ → ℝ := fun Y => ∑ m ∈ idx Y,
      if lo Y m / 4 ≤ 2 * a ∧ a < 2 * hi Y m then
        min (2 * a) (2 * hi Y m) * (l / (m : ℝ)) ^ 2 else 0
    let U_k : ℝ → ℝ := fun Y =>
      if a < Y ∧ Y / (Real.log Y) ^ 2 ≤ 4 * a then min (2 * a) Y * l ^ 2 else 0
    (∫ x in Set.Icc X (2 * X), ‖S_pt x‖ ^ 2) ≤
      128 * D * (X ^ 2 / a ^ 2) * (2 * a * l + B_k X + U_k X + B_k (2 * X) + U_k (2 * X)) := by
  intro δ Z_k S_pt l lo hi idx B_k U_k
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  let φ : ℝ → ℝ := fun v => (1 / δ) * (1 - |v| / δ)
  have hφ_int : ∫ v in (-δ)..δ, φ v = 1 :=
    Conjectures.Goldbach.GmSmoothingKernelMellin_aux.integral_ker δ hδpos
  have hφ_nn : ∀ v ∈ Set.Icc (-δ) δ, 0 ≤ φ v := fun v hv =>
    Conjectures.Goldbach.GmSmoothingKernelMellin_aux.ker_nonneg hδpos (abs_le.mpr ⟨hv.1, hv.2⟩)
  have hφ_cont : Continuous φ :=
    continuous_const.mul (continuous_const.sub (continuous_abs.div_const δ))
  let F_fin : ℝ → ℝ → ℂ := fun t z =>
    ∑ ρ ∈ Z_k, if ρ.im ≤ t then
      ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
        Complex.exp (Complex.I * ((ρ.im * Real.log z : ℝ) : ℂ)) else 0
  have hF_eq_finsum : ∀ t ∈ Set.Ioc a b, ∀ z : ℝ,
      (∑ᶠ y : ℝ, if a < y ∧ y ≤ t then
        ((analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) : ℕ) : ℂ) *
          Complex.exp (Complex.I * ((y * Real.log z : ℝ) : ℂ)) else 0) = F_fin t z := by
    intro t ht z
    rw [finsum_block_eq_zero_sum Z (X ^ 2) hZ hRH (by linarith) (ht.2.trans hbX2) z]
    have hfilt : Z.filter (fun ρ => a < ρ.im ∧ ρ.im ≤ t) = Z_k.filter (fun ρ => ρ.im ≤ t) := by
      ext ρ
      simp only [Z_k, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2, h3.trans ht.2⟩, h3⟩, fun ⟨⟨h1, h2, _⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    rw [hfilt, Finset.sum_filter]
  let G_k : ℝ → ℂ := fun z =>
    ∑ ρ ∈ Z_k, ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
      Complex.exp (Complex.I * ((ρ.im * Real.log z : ℝ) : ℂ)) * ((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I)⁻¹
  have hAbel : ∀ z : ℝ, G_k z =
      F_fin b z * ((1 / 2 : ℂ) + (b : ℂ) * Complex.I)⁻¹ +
        ∫ t in Set.Ioc a b, F_fin t z * (Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) := by
    intro z
    have hterm : ∀ ρ ∈ Z_k,
        ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
          Complex.exp (Complex.I * ((ρ.im * Real.log z : ℝ) : ℂ)) * ((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I)⁻¹ =
        ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
          Complex.exp (Complex.I * ((ρ.im * Real.log z : ℝ) : ℂ)) * ((1 / 2 : ℂ) + (b : ℂ) * Complex.I)⁻¹ +
          ∫ t in Set.Ioc a b, (if ρ.im ≤ t then
            ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
              Complex.exp (Complex.I * ((ρ.im * Real.log z : ℝ) : ℂ)) *
                (Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) else 0) := by
      intro ρ hρ
      have hρm := (Finset.mem_filter.mp hρ).2
      rw [abel_summation_inv_half_add_im hρm.2, mul_add]
      congr 1
      rw [intervalIntegral.integral_of_le hρm.2, ← MeasureTheory.integral_const_mul]
      have hsplit : Set.Ioc a b = Set.Ioc a ρ.im ∪ Set.Ioc ρ.im b :=
        (Set.Ioc_union_Ioc_eq_Ioc hρm.1.le hρm.2).symm
      have hdisj : Disjoint (Set.Ioc a ρ.im) (Set.Ioc ρ.im b) := by
        rw [Set.disjoint_left]; intro t ht1 ht2; linarith [ht1.2, ht2.1]
      have hne : ∀ t : ℝ, (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun t h => by
        have := congrArg Complex.re h
        norm_num [Complex.mul_re] at this
      have hg_cont : Continuous (fun t : ℝ =>
          ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
            Complex.exp (Complex.I * ((ρ.im * Real.log z : ℝ) : ℂ)) *
              (Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2)) := by
        fun_prop (disch := intro t; exact pow_ne_zero 2 (hne t))
      have hint_strict : ∫ t in Set.Ioc a b, (if ρ.im < t then
            ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
              Complex.exp (Complex.I * ((ρ.im * Real.log z : ℝ) : ℂ)) *
                (Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) else 0) =
          ∫ t in Set.Ioc ρ.im b,
            ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
              Complex.exp (Complex.I * ((ρ.im * Real.log z : ℝ) : ℂ)) *
                (Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) := by
        have hi1 : IntegrableOn (fun t : ℝ => if ρ.im < t then
              ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
                Complex.exp (Complex.I * ((ρ.im * Real.log z : ℝ) : ℂ)) *
                  (Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) else 0) (Set.Ioc a ρ.im) := by
          refine (integrableOn_zero).congr_fun (fun t ht => ?_) measurableSet_Ioc
          exact (if_neg (not_lt.mpr ht.2)).symm
        have hi2 : IntegrableOn (fun t : ℝ => if ρ.im < t then
              ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
                Complex.exp (Complex.I * ((ρ.im * Real.log z : ℝ) : ℂ)) *
                  (Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) else 0) (Set.Ioc ρ.im b) :=
          (hg_cont.integrableOn_Ioc).congr_fun (fun t ht => (if_pos ht.1).symm) measurableSet_Ioc
        rw [hsplit, MeasureTheory.setIntegral_union hdisj measurableSet_Ioc hi1 hi2]
        have hzero : (∫ t in Set.Ioc a ρ.im, if ρ.im < t then
              ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
                Complex.exp (Complex.I * ((ρ.im * Real.log z : ℝ) : ℂ)) *
                  (Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) else 0) = 0 := by
          rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun t ht => if_neg (not_lt.mpr ht.2)),
            MeasureTheory.integral_zero]
        rw [hzero, zero_add]
        exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht => if_pos ht.1
      have hae : (fun t : ℝ => if ρ.im ≤ t then
            ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
              Complex.exp (Complex.I * ((ρ.im * Real.log z : ℝ) : ℂ)) *
                (Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) else 0) =ᵐ[volume.restrict (Set.Ioc a b)]
          (fun t : ℝ => if ρ.im < t then
            ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
              Complex.exp (Complex.I * ((ρ.im * Real.log z : ℝ) : ℂ)) *
                (Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) else 0) := by
        have hnull : (volume.restrict (Set.Ioc a b)) ({ρ.im} : Set ℝ) = 0 := by
          rw [Measure.restrict_apply (measurableSet_singleton ρ.im)]
          exact measure_mono_null Set.inter_subset_left (by simp)
        filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
        have hne_pt : t ≠ ρ.im := fun h => ht (Set.mem_singleton_iff.mpr h)
        by_cases hlt : ρ.im < t
        · simp [hlt, hlt.le]
        · simp [hlt, show ¬ (ρ.im ≤ t) by intro hle; exact hlt (lt_of_le_of_ne hle hne_pt.symm)]
      rw [MeasureTheory.integral_congr_ae hae, hint_strict]
    dsimp only [G_k]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    congr 1
    · rw [← Finset.sum_mul]
      congr 1
      dsimp only [F_fin]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hρm := (Finset.mem_filter.mp hρ).2
      rw [if_pos hρm.2]
    · have hint_sum : ∀ ρ ∈ Z_k, IntegrableOn (fun t : ℝ => if ρ.im ≤ t then
          ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
            Complex.exp (Complex.I * ((ρ.im * Real.log z : ℝ) : ℂ)) *
              (Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2) else 0) (Set.Ioc a b) := by
        intro ρ _
        have hne : ∀ t : ℝ, (1 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun t h => by
          have := congrArg Complex.re h
          norm_num [Complex.mul_re] at this
        have hg_cont : Continuous (fun t : ℝ =>
            ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
              Complex.exp (Complex.I * ((ρ.im * Real.log z : ℝ) : ℂ)) *
                (Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2)) := by
          fun_prop (disch := intro t; exact pow_ne_zero 2 (hne t))
        have hg_int : Integrable (fun t : ℝ =>
            ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
              Complex.exp (Complex.I * ((ρ.im * Real.log z : ℝ) : ℂ)) *
                (Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2)) (volume.restrict (Set.Ioc a b)) :=
          hg_cont.integrableOn_Ioc
        refine hg_int.mono ?_ ?_
        · exact (Measurable.ite (measurableSet_le measurable_const measurable_id)
            hg_cont.measurable measurable_const).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
          split_ifs
          · exact le_rfl
          · rw [norm_zero]; exact norm_nonneg _
      rw [← setIntegral_finset_sum Z_k hint_sum]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
      dsimp only [F_fin]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      split_ifs <;> ring
  have hG_norm_sq : ∀ z : ℝ, ‖G_k z‖ ^ 2 ≤
      (2 / a ^ 2) * ‖F_fin b z‖ ^ 2 + (2 / a ^ 3) * ∫ t in Set.Ioc a b, ‖F_fin t z‖ ^ 2 := by
    intro z
    have hnorm_ge : ∀ t : ℝ, a ≤ t → a ≤ ‖(1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ := by
      intro t ht
      calc a ≤ |t| := ht.trans (le_abs_self t)
        _ = |((1 / 2 : ℂ) + (t : ℂ) * Complex.I).im| := by simp
        _ ≤ ‖(1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
    have ht1 : ‖F_fin b z * ((1 / 2 : ℂ) + (b : ℂ) * Complex.I)⁻¹‖ ≤ ‖F_fin b z‖ / a := by
      rw [norm_mul, norm_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) (hnorm_ge b hab.le)) (norm_nonneg _)
    have ht2 : ‖∫ t in Set.Ioc a b, F_fin t z * (Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2)‖ ≤
        (1 / a ^ 2) * ∫ t in Set.Ioc a b, ‖F_fin t z‖ := by
      have h1 : ‖∫ t in Set.Ioc a b, F_fin t z * (Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2)‖ ≤
          ∫ t in Set.Ioc a b, ‖F_fin t z * (Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
      have h_int_bd : ∫ t in Set.Ioc a b, ‖F_fin t z * (Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2)‖ ≤
          ∫ t in Set.Ioc a b, (1 / a ^ 2) * ‖F_fin t z‖ := by
        have hF_meas_t : Measurable (fun t : ℝ => F_fin t z) := by
          dsimp only [F_fin]
          refine Finset.measurable_sum _ fun ρ _ => ?_
          exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const
        have hF_bd_t : ∃ C : ℝ, ∀ t : ℝ, ‖F_fin t z‖ ≤ C := by
          refine ⟨∑ ρ ∈ Z_k, (analyticOrderNatAt riemannZeta ρ : ℝ), fun t => ?_⟩
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
          split_ifs
          · rw [norm_mul, Complex.norm_natCast, Complex.norm_exp_I_mul_ofReal, mul_one]
          · simp
        obtain ⟨CF, hCF⟩ := hF_bd_t
        haveI : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := ⟨by simp [measure_Ioc_lt_top]⟩
        have hi1 : IntegrableOn (fun t => ‖F_fin t z * (Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2)‖) (Set.Ioc a b) := by
          have hm : Measurable (fun t : ℝ => ‖F_fin t z * (Complex.I / ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ^ 2)‖) :=
            (hF_meas_t.mul (measurable_const.div (((measurable_const.add (Complex.continuous_ofReal.measurable.mul measurable_const)).pow_const 2)))).norm
          refine (integrable_const (CF / a ^ 2)).mono' hm.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_div, Complex.norm_I, norm_pow, one_div]
          have hsq : a ^ 2 ≤ ‖(1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 :=
            pow_le_pow_left₀ (by linarith) (hnorm_ge t ht.1.le) 2
          have hCF_nn : 0 ≤ CF := (norm_nonneg _).trans (hCF t)
          calc ‖F_fin t z‖ * (‖(1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2)⁻¹
              ≤ CF * (a ^ 2)⁻¹ := mul_le_mul (hCF t) (inv_anti₀ (by positivity) hsq) (by positivity) hCF_nn
            _ = CF / a ^ 2 := by rw [div_eq_mul_inv]
        have hi2 : IntegrableOn (fun t => (1 / a ^ 2) * ‖F_fin t z‖) (Set.Ioc a b) := by
          refine (integrable_const ((1 / a ^ 2) * CF)).mono' (hF_meas_t.norm.const_mul _).aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
          exact mul_le_mul_of_nonneg_left (hCF t) (by positivity)
        refine integral_mono_ae hi1 hi2 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [norm_mul, norm_div, Complex.norm_I, norm_pow, one_div, mul_comm (1 / a ^ 2)]
        have hsq : a ^ 2 ≤ ‖(1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 :=
          pow_le_pow_left₀ (by linarith) (hnorm_ge t ht.1.le) 2
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        simpa [one_div] using inv_anti₀ (by positivity) hsq
      rw [← MeasureTheory.integral_const_mul]
      exact h1.trans h_int_bd
    have hnorm_G : ‖G_k z‖ ≤ ‖F_fin b z‖ / a + (1 / a ^ 2) * ∫ t in Set.Ioc a b, ‖F_fin t z‖ := by
      rw [hAbel z]
      exact (norm_add_le _ _).trans (add_le_add ht1 ht2)
    have hsq_G : ‖G_k z‖ ^ 2 ≤ 2 * (‖F_fin b z‖ / a) ^ 2 +
        2 * ((1 / a ^ 2) * ∫ t in Set.Ioc a b, ‖F_fin t z‖) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm_G 2).trans (by
        calc (‖F_fin b z‖ / a + (1 / a ^ 2) * ∫ t in Set.Ioc a b, ‖F_fin t z‖) ^ 2
            ≤ 2 * ((‖F_fin b z‖ / a) ^ 2 + ((1 / a ^ 2) * ∫ t in Set.Ioc a b, ‖F_fin t z‖) ^ 2) := two_sq_le
          _ = _ := by ring)
    have hcs_t : (∫ t in Set.Ioc a b, ‖F_fin t z‖) ^ 2 ≤ a * ∫ t in Set.Ioc a b, ‖F_fin t z‖ ^ 2 := by
      have hF_meas_t : Measurable (fun t : ℝ => ‖F_fin t z‖) := by
        dsimp only [F_fin]
        exact (Finset.measurable_sum _ fun ρ _ =>
          Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const measurable_const).norm
      have hF_bd_t : ∃ C : ℝ, ∀ t : ℝ, ‖F_fin t z‖ ≤ C := by
        refine ⟨∑ ρ ∈ Z_k, (analyticOrderNatAt riemannZeta ρ : ℝ), fun t => ?_⟩
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
        split_ifs
        · rw [norm_mul, Complex.norm_natCast, Complex.norm_exp_I_mul_ofReal, mul_one]
        · simp
      obtain ⟨CF, hCF⟩ := hF_bd_t
      haveI : IsFiniteMeasure (volume.restrict (Set.Ioc a b)) := ⟨by simp [measure_Ioc_lt_top]⟩
      have hi1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume a b := continuous_const.intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t : ℝ => 1 * ‖F_fin t z‖) volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
        refine (integrable_const CF).mono' (hF_meas_t.const_mul _).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
        rw [one_mul, Real.norm_of_nonneg (norm_nonneg _)]; exact hCF t
      have hi3 : IntervalIntegrable (fun t : ℝ => 1 * ‖F_fin t z‖ ^ 2) volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le]
        refine (integrable_const (CF ^ 2)).mono' ((hF_meas_t.pow_const 2).const_mul _).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
        rw [one_mul, Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hCF t) 2
      have hsq := sq_integral_weighted_le hab.le (fun _ => 1) (fun t => ‖F_fin t z‖)
        (fun _ _ => zero_le_one) hi1 hi2 hi3
      simp_rw [one_mul] at hsq
      rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le hab.le,
        intervalIntegral.integral_of_le hab.le] at hsq
      have hvol : (∫ _t in Set.Ioc a b, (1 : ℝ)) ≤ a := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
          Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]
        linarith
      have hnn : 0 ≤ ∫ t in Set.Ioc a b, ‖F_fin t z‖ ^ 2 :=
        setIntegral_nonneg measurableSet_Ioc fun t _ => sq_nonneg _
      exact hsq.trans (mul_le_mul_of_nonneg_right hvol hnn)
    calc ‖G_k z‖ ^ 2
        ≤ 2 * (‖F_fin b z‖ / a) ^ 2 + 2 * ((1 / a ^ 2) * ∫ t in Set.Ioc a b, ‖F_fin t z‖) ^ 2 := hsq_G
      _ = (2 / a ^ 2) * ‖F_fin b z‖ ^ 2 + (2 / a ^ 4) * (∫ t in Set.Ioc a b, ‖F_fin t z‖) ^ 2 := by ring
      _ ≤ (2 / a ^ 2) * ‖F_fin b z‖ ^ 2 + (2 / a ^ 4) * (a * ∫ t in Set.Ioc a b, ‖F_fin t z‖ ^ 2) := by
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs_t (by positivity : (0 : ℝ) ≤ 2 / a ^ 4))
      _ = (2 / a ^ 2) * ‖F_fin b z‖ ^ 2 + (2 / a ^ 3) * ∫ t in Set.Ioc a b, ‖F_fin t z‖ ^ 2 := by
          congr 1; field_simp [show a ≠ 0 by linarith]
  have hz_range : ∀ x ∈ Set.Icc X (2 * X), ∀ v ∈ Set.Icc (-δ) δ,
      Real.exp (δ + v) * (x + d) ∈ Set.Icc X (4 * X) := by
    intro x hx v hv
    have hlo : X ≤ Real.exp (δ + v) * (x + d) := by
      have hexp1 : 1 ≤ Real.exp (δ + v) := Real.one_le_exp (by linarith [hv.1])
      nlinarith [hx.1]
    have hhi : Real.exp (δ + v) * (x + d) ≤ 4 * X := by
      have hvd_nn : 0 ≤ δ + v := by linarith [hv.1]
      have hvd_le : δ + v ≤ 2 * δ := by linarith [hv.2]
      have h2d_le : 2 * δ ≤ 1 := by dsimp [δ]; rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
      have h3 : Real.exp (δ + v) ≤ 1 + 4 * δ := by
        have hb := Real.exp_bound (x := δ + v) (n := 1) (by rw [abs_of_nonneg hvd_nn]; linarith) (by omega)
        simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          pow_one, Nat.factorial_one, mul_one] at hb
        have hle := le_abs_self (Real.exp (δ + v) - 1)
        norm_num at hb
        rw [abs_of_nonneg hvd_nn] at hb
        linarith
      have hsum : x + d ≤ 3 * X := by linarith [hx.2]
      have h4d : 4 * δ * (3 * X) ≤ X := by
        dsimp [δ]; field_simp [show X ≠ 0 by linarith]; linarith
      calc Real.exp (δ + v) * (x + d)
          ≤ (1 + 4 * δ) * (3 * X) := mul_le_mul h3 hsum (by linarith [hx.1]) (by positivity)
        _ = 3 * X + 4 * δ * (3 * X) := by ring
        _ ≤ 4 * X := by linarith
    exact ⟨hlo, hhi⟩
  have hS_pt : ∀ x ∈ Set.Icc X (2 * X),
      ‖S_pt x‖ ^ 2 ≤ ∫ v in Set.Icc (-δ) δ,
        φ v * (Real.exp (δ + v) * (x + d)) * ‖G_k (Real.exp (δ + v) * (x + d))‖ ^ 2 := by
    intro x hx
    have hxd_pos : 0 < x + d := by linarith [hx.1]
    have hrep : S_pt x = ∫ v in (-δ)..δ, (φ v : ℂ) *
        ((Real.sqrt (Real.exp (δ + v) * (x + d)) : ℂ) * G_k (Real.exp (δ + v) * (x + d))) := by
      have hterm : ∀ ρ ∈ Z_k,
          ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
            (((Real.exp δ * (x + d) : ℝ) : ℂ) ^ ρ * mellin δ ρ / ρ) =
          ∫ v in (-δ)..δ, (φ v : ℂ) *
            (((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
              ((Real.exp (δ + v) * (x + d) : ℝ) : ℂ) ^ ρ / ρ) := by
        intro ρ hρ
        have hρm := (Finset.mem_filter.mp hρ).2
        have hρne : ρ ≠ 0 := fun h0 => by simp [h0] at hρm; linarith
        have hmellin := (Conjectures.Goldbach.GmSmoothingKernelMellin_aux.main_id δ ρ hδpos hρne).symm
        change mellin δ ρ = _ at hmellin
        rw [show ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
              (((Real.exp δ * (x + d) : ℝ) : ℂ) ^ ρ * mellin δ ρ / ρ) =
            mellin δ ρ * (((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
              ((Real.exp δ * (x + d) : ℝ) : ℂ) ^ ρ / ρ) by ring]
        rw [hmellin, ← intervalIntegral.integral_mul_const]
        refine intervalIntegral.integral_congr fun v _ => ?_
        have hzv : 0 < Real.exp (δ + v) * (x + d) := by positivity
        have hzd : 0 < Real.exp δ * (x + d) := by positivity
        have hcp : ((Real.exp δ * (x + d) : ℝ) : ℂ) ^ ρ * Complex.exp (ρ * (v : ℂ)) =
            ((Real.exp (δ + v) * (x + d) : ℝ) : ℂ) ^ ρ := by
          rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hzd.ne'),
            Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hzv.ne'),
            ← Complex.ofReal_log hzd.le, ← Complex.ofReal_log hzv.le, ← Complex.exp_add]
          congr 1
          rw [Real.log_mul (Real.exp_pos _).ne' hxd_pos.ne',
            Real.log_mul (Real.exp_pos _).ne' hxd_pos.ne', Real.log_exp, Real.log_exp]
          push_cast; ring
        calc (φ v : ℂ) * Complex.exp (ρ * (v : ℂ)) *
              (((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) * ((Real.exp δ * (x + d) : ℝ) : ℂ) ^ ρ / ρ)
            = (φ v : ℂ) * (((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
                (((Real.exp δ * (x + d) : ℝ) : ℂ) ^ ρ * Complex.exp (ρ * (v : ℂ))) / ρ) := by ring
          _ = _ := by rw [hcp]
      dsimp only [S_pt]
      rw [Finset.sum_congr rfl hterm]
      have hint_v : ∀ ρ ∈ Z_k, IntervalIntegrable (fun v => (φ v : ℂ) *
          (((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
            ((Real.exp (δ + v) * (x + d) : ℝ) : ℂ) ^ ρ / ρ)) volume (-δ) δ := by
        intro ρ _
        have hc1 : Continuous (fun v : ℝ => (φ v : ℂ)) := Complex.continuous_ofReal.comp hφ_cont
        have hc2 : Continuous (fun v : ℝ =>
            ((analyticOrderNatAt riemannZeta ρ : ℕ) : ℂ) *
              ((Real.exp (δ + v) * (x + d) : ℝ) : ℂ) ^ ρ / ρ) := by
          refine Continuous.div_const (continuous_const.mul (Continuous.cpow ?_ continuous_const ?_)) ρ
          · exact Complex.continuous_ofReal.comp ((Real.continuous_exp.comp
              (continuous_const.add continuous_id)).mul continuous_const)
          · intro v; exact Or.inl (by norm_cast; positivity)
        exact (hc1.mul hc2).intervalIntegrable _ _
      rw [← intervalIntegral_finset_sum hint_v]
      refine intervalIntegral.integral_congr fun v _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      dsimp only [G_k]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ρ hρ => ?_
      have hρZ := (hZ ρ).mp (Finset.mem_filter.mp hρ).1
      have hre : ρ.re = 1 / 2 := re_eq_half_of_rh hRH hρZ.1 hρZ.2.1
        (by simpa [DirichletCharacter.LFunction_modOne_eq] using hρZ.2.2.2)
      have hzpos : 0 < Real.exp (δ + v) * (x + d) := by positivity
      have hρ_eq : (1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I = ρ := by
        apply Complex.ext <;> simp [hre]
      have hcp : ((Real.exp (δ + v) * (x + d) : ℝ) : ℂ) ^ ρ =
          (Real.sqrt (Real.exp (δ + v) * (x + d)) : ℂ) *
            Complex.exp (Complex.I * ((ρ.im * Real.log (Real.exp (δ + v) * (x + d)) : ℝ) : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hzpos.ne'),
          ← Complex.ofReal_log hzpos.le, Real.sqrt_eq_rpow,
          Real.rpow_def_of_pos hzpos, Complex.ofReal_exp]
        conv_lhs => rw [← hρ_eq]
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hcp, hρ_eq]
      ring
    let g_v : ℝ → ℂ := fun v =>
      (Real.sqrt (Real.exp (δ + v) * (x + d)) : ℂ) * G_k (Real.exp (δ + v) * (x + d))
    have hg_cont : Continuous g_v := by
      refine (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
        ((Real.continuous_exp.comp (continuous_const.add continuous_id)).mul continuous_const))).mul ?_
      dsimp only [G_k]
      refine continuous_iff_continuousAt.mpr fun v => continuousAt_sum_finset Z_k _ v fun ρ _ => Continuous.continuousAt ?_
      refine (continuous_const.mul (Complex.continuous_exp.comp ?_)).mul continuous_const
      refine continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul ?_))
      exact Continuous.log (by fun_prop) fun v => by positivity
    have hcs := norm_sq_integral_weighted_le (by linarith : -δ ≤ δ) φ g_v hφ_nn
      (hφ_cont.intervalIntegrable _ _)
      ((Complex.continuous_ofReal.comp hφ_cont |>.mul hg_cont).intervalIntegrable _ _)
      ((hφ_cont.mul (continuous_norm.comp hg_cont)).intervalIntegrable _ _)
      ((hφ_cont.mul ((continuous_norm.comp hg_cont).pow 2)).intervalIntegrable _ _)
    rw [← hrep, hφ_int, one_mul] at hcs
    refine hcs.trans_eq ?_
    rw [intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun v _ => ?_
    dsimp only [g_v]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (by positivity)]
    ring
  let μx : Measure ℝ := volume.restrict (Set.Icc X (2 * X))
  let μv : Measure ℝ := volume.restrict (Set.Icc (-δ) δ)
  let μt : Measure ℝ := volume.restrict (Set.Ioc a b)
  haveI : IsFiniteMeasure μx := ⟨by simp [μx, measure_Icc_lt_top]⟩
  haveI : IsFiniteMeasure μv := ⟨by simp [μv, measure_Icc_lt_top]⟩
  haveI : IsFiniteMeasure μt := ⟨by simp [μt, measure_Ioc_lt_top]⟩
  have hS_int : IntegrableOn (fun x => ‖S_pt x‖ ^ 2) (Set.Icc X (2 * X)) :=
    (continuousOn_S_pt Z_k (by linarith) hd0).integrableOn_Icc
  let g_b : ℝ → ℝ := fun z => if 0 < z then ‖F_fin b z‖ ^ 2 / z else 0
  let g_t : ℝ → ℝ → ℝ := fun t z => if 0 < z then ‖F_fin t z‖ ^ 2 / z else 0
  have hg_b_nn : ∀ z, 0 ≤ g_b z := fun z => by
    dsimp only [g_b]; split_ifs with hz; exact div_nonneg (sq_nonneg _) hz.le; exact le_rfl
  have hg_t_nn : ∀ t z, 0 ≤ g_t t z := fun t z => by
    dsimp only [g_t]; split_ifs with hz; exact div_nonneg (sq_nonneg _) hz.le; exact le_rfl
  have hF_bd_all : ∃ CF : ℝ, 0 ≤ CF ∧ ∀ t z : ℝ, ‖F_fin t z‖ ^ 2 ≤ CF := by
    refine ⟨(∑ ρ ∈ Z_k, (analyticOrderNatAt riemannZeta ρ : ℝ)) ^ 2, sq_nonneg _, fun t z => ?_⟩
    have h1 : ‖F_fin t z‖ ≤ ∑ ρ ∈ Z_k, (analyticOrderNatAt riemannZeta ρ : ℝ) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
      split_ifs
      · rw [norm_mul, Complex.norm_natCast, Complex.norm_exp_I_mul_ofReal, mul_one]
      · simp
    exact pow_le_pow_left₀ (norm_nonneg _) h1 2
  obtain ⟨CF, hCF_nn, hCF⟩ := hF_bd_all
  have hF_meas_tz : Measurable (fun p : ℝ × ℝ => F_fin p.1 p.2) := by
    dsimp only [F_fin]
    refine Finset.measurable_sum _ fun ρ _ => ?_
    refine Measurable.ite (measurableSet_le measurable_const measurable_fst) ?_ measurable_const
    exact measurable_const.mul (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul (Real.measurable_log.comp measurable_snd)))))
  have hgb_m : Measurable g_b := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    (((hF_meas_tz.comp (measurable_const.prodMk measurable_id)).norm.pow_const 2).div measurable_id)
    measurable_const
  have hgt_m : Measurable (fun p : ℝ × ℝ => g_t p.1 p.2) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      ((hF_meas_tz.norm.pow_const 2).div measurable_snd) measurable_const
  have hK1_meas : Measurable (fun p : ℝ × ℝ => φ p.2 * (16 * X ^ 2) * g_b (Real.exp (δ + p.2) * (p.1 + d))) := by
    have hzm : Measurable (fun p : ℝ × ℝ => Real.exp (δ + p.2) * (p.1 + d)) :=
      (Real.measurable_exp.comp (measurable_const.add measurable_snd)).mul (measurable_fst.add measurable_const)
    exact ((hφ_cont.measurable.comp measurable_snd).mul measurable_const).mul (hgb_m.comp hzm)
  have hK2_meas : Measurable (fun q : ℝ × (ℝ × ℝ) =>
      φ q.2.1 * (16 * X ^ 2) * g_t q.2.2 (Real.exp (δ + q.2.1) * (q.1 + d))) := by
    have hzm : Measurable (fun q : ℝ × (ℝ × ℝ) => Real.exp (δ + q.2.1) * (q.1 + d)) :=
      (Real.measurable_exp.comp (measurable_const.add (measurable_fst.comp measurable_snd))).mul
        (measurable_fst.add measurable_const)
    exact ((hφ_cont.measurable.comp (measurable_fst.comp measurable_snd)).mul measurable_const).mul
      (hgt_m.comp ((measurable_snd.comp measurable_snd).prodMk hzm))
  have hK1_int : Integrable (fun p : ℝ × ℝ =>
      φ p.2 * (16 * X ^ 2) * g_b (Real.exp (δ + p.2) * (p.1 + d))) (μx.prod μv) := by
    refine (integrable_const ((1 / δ) * (16 * X ^ 2) * (CF / X))).mono' hK1_meas.aestronglyMeasurable ?_
    filter_upwards [ae_mem_prod_restrict measurableSet_Icc measurableSet_Icc]
      with p hp
    have hz := hz_range p.1 hp.1 p.2 hp.2
    have hφ_le : φ p.2 ≤ 1 / δ := by
      dsimp only [φ]
      exact (mul_le_mul_of_nonneg_left (sub_le_self 1 (div_nonneg (abs_nonneg _) hδpos.le)) (by positivity : (0 : ℝ) ≤ 1 / δ)).trans_eq (mul_one _)
    have hg_le : g_b (Real.exp (δ + p.2) * (p.1 + d)) ≤ CF / X := by
      dsimp only [g_b]; rw [if_pos (by linarith [hz.1])]
      exact div_le_div₀ hCF_nn (hCF _ _) (by positivity) hz.1
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hφ_nn p.2 hp.2) (by positivity)) (hg_b_nn _))]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hφ_le (by positivity)) hg_le (hg_b_nn _) (by positivity)
  have hK2_int : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      φ q.2.1 * (16 * X ^ 2) * g_t q.2.2 (Real.exp (δ + q.2.1) * (q.1 + d))) (μx.prod (μv.prod μt)) := by
    refine (integrable_const ((1 / δ) * (16 * X ^ 2) * (CF / X))).mono' hK2_meas.aestronglyMeasurable ?_
    have hmem : ∀ᵐ q ∂(μx.prod (μv.prod μt)),
        q ∈ Set.Icc X (2 * X) ×ˢ (Set.Icc (-δ) δ ×ˢ Set.Ioc a b) :=
      ae_mem_prod3_restrict measurableSet_Icc measurableSet_Icc measurableSet_Ioc
    filter_upwards [hmem] with q hq
    have hz := hz_range q.1 hq.1 q.2.1 hq.2.1
    have hφ_le : φ q.2.1 ≤ 1 / δ := by
      dsimp only [φ]
      exact (mul_le_mul_of_nonneg_left (sub_le_self 1 (div_nonneg (abs_nonneg _) hδpos.le)) (by positivity : (0 : ℝ) ≤ 1 / δ)).trans_eq (mul_one _)
    have hg_le : g_t q.2.2 (Real.exp (δ + q.2.1) * (q.1 + d)) ≤ CF / X := by
      dsimp only [g_t]; rw [if_pos (by linarith [hz.1])]
      exact div_le_div₀ hCF_nn (hCF _ _) (by positivity) hz.1
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hφ_nn q.2.1 hq.2.1) (by positivity)) (hg_t_nn _ _))]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hφ_le (by positivity)) hg_le (hg_t_nn _ _) (by positivity)
  have hK2_xt_int : ∀ v ∈ Set.Icc (-δ) δ,
      Integrable (fun p : ℝ × ℝ => φ v * (16 * X ^ 2) * g_t p.2 (Real.exp (δ + v) * (p.1 + d))) (μx.prod μt) := by
    intro v hv
    have hm : Measurable (fun p : ℝ × ℝ => φ v * (16 * X ^ 2) * g_t p.2 (Real.exp (δ + v) * (p.1 + d))) :=
      (hgt_m.comp (measurable_snd.prodMk (measurable_const.mul (measurable_fst.add measurable_const)))).const_mul _
    refine (integrable_const ((1 / δ) * (16 * X ^ 2) * (CF / X))).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_mem_prod_restrict measurableSet_Icc measurableSet_Ioc]
      with p hp
    have hz := hz_range p.1 hp.1 v hv
    have hφ_le : φ v ≤ 1 / δ := by
      dsimp only [φ]
      exact (mul_le_mul_of_nonneg_left (sub_le_self 1 (div_nonneg (abs_nonneg _) hδpos.le)) (by positivity : (0 : ℝ) ≤ 1 / δ)).trans_eq (mul_one _)
    have hg_le : g_t p.2 (Real.exp (δ + v) * (p.1 + d)) ≤ CF / X := by
      dsimp only [g_t]; rw [if_pos (by linarith [hz.1])]
      exact div_le_div₀ hCF_nn (hCF _ _) (by positivity) hz.1
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hφ_nn v hv) (by positivity)) (hg_t_nn _ _))]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hφ_le (by positivity)) hg_le (hg_t_nn _ _) (by positivity)
  have hpt_comb : ∀ x ∈ Set.Icc X (2 * X),
      ‖S_pt x‖ ^ 2 ≤
        (2 / a ^ 2) * (∫ v, φ v * (16 * X ^ 2) * g_b (Real.exp (δ + v) * (x + d)) ∂μv) +
        (2 / a ^ 3) * (∫ v, (∫ t, φ v * (16 * X ^ 2) * g_t t (Real.exp (δ + v) * (x + d)) ∂μt) ∂μv) := by
    intro x hx
    have hpt1 := hS_pt x hx
    let f1 : ℝ → ℝ := fun v =>
      (2 / a ^ 2) * (φ v * (16 * X ^ 2) * g_b (Real.exp (δ + v) * (x + d)))
    let f2 : ℝ → ℝ := fun v =>
      (2 / a ^ 3) * (∫ t, φ v * (16 * X ^ 2) * g_t t (Real.exp (δ + v) * (x + d)) ∂μt)
    have hf1_int : Integrable f1 μv := by
      have hm : Measurable f1 := ((hφ_cont.measurable.mul measurable_const).mul
        (hgb_m.comp ((Real.measurable_exp.comp (measurable_const.add measurable_id)).mul measurable_const))).const_mul _
      refine (integrable_const ((2 / a ^ 2) * ((1 / δ) * (16 * X ^ 2) * (CF / X)))).mono'
        hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      have hz := hz_range x hx v hv
      have hφ_le : φ v ≤ 1 / δ := by
        dsimp only [φ]
        exact (mul_le_mul_of_nonneg_left (sub_le_self 1 (div_nonneg (abs_nonneg _) hδpos.le)) (by positivity : (0 : ℝ) ≤ 1 / δ)).trans_eq (mul_one _)
      have hg_le : g_b (Real.exp (δ + v) * (x + d)) ≤ CF / X := by
        dsimp only [g_b]; rw [if_pos (by linarith [hz.1])]
        exact div_le_div₀ hCF_nn (hCF _ _) (by positivity) hz.1
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (hφ_nn v hv) (by positivity)) (hg_b_nn _)))]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right hφ_le (by positivity)) hg_le (hg_b_nn _) (by positivity)) (by positivity)
    have hf2_int : Integrable f2 μv := by
      have hvt_int : Integrable (fun p : ℝ × ℝ => φ p.1 * (16 * X ^ 2) * g_t p.2 (Real.exp (δ + p.1) * (x + d))) (μv.prod μt) := by
        have hm : Measurable (fun p : ℝ × ℝ => φ p.1 * (16 * X ^ 2) * g_t p.2 (Real.exp (δ + p.1) * (x + d))) :=
          ((hφ_cont.measurable.comp measurable_fst).mul measurable_const).mul
            (hgt_m.comp (measurable_snd.prodMk ((Real.measurable_exp.comp (measurable_const.add measurable_fst)).mul measurable_const)))
        refine (integrable_const ((1 / δ) * (16 * X ^ 2) * (CF / X))).mono' hm.aestronglyMeasurable ?_
        filter_upwards [ae_mem_prod_restrict measurableSet_Icc measurableSet_Ioc] with p hp
        have hz := hz_range x hx p.1 hp.1
        have hφ_le : φ p.1 ≤ 1 / δ := by
          dsimp only [φ]
          exact (mul_le_mul_of_nonneg_left (sub_le_self 1 (div_nonneg (abs_nonneg _) hδpos.le)) (by positivity : (0 : ℝ) ≤ 1 / δ)).trans_eq (mul_one _)
        have hg_le : g_t p.2 (Real.exp (δ + p.1) * (x + d)) ≤ CF / X := by
          dsimp only [g_t]; rw [if_pos (by linarith [hz.1])]
          exact div_le_div₀ hCF_nn (hCF _ _) (by positivity) hz.1
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hφ_nn p.1 hp.1) (by positivity)) (hg_t_nn _ _))]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hφ_le (by positivity)) hg_le (hg_t_nn _ _) (by positivity)
      exact hvt_int.integral_prod_left.const_mul (2 / a ^ 3)
    have hint_v : Integrable (fun v => φ v * (Real.exp (δ + v) * (x + d)) * ‖G_k (Real.exp (δ + v) * (x + d))‖ ^ 2) μv := by
      have hm_G : Measurable G_k := by
        dsimp only [G_k]
        refine Finset.measurable_sum _ fun ρ _ => ?_
        exact (measurable_const.mul (Complex.continuous_exp.measurable.comp
          (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            (measurable_const.mul Real.measurable_log))))).mul measurable_const
      have hm : Measurable (fun v => φ v * (Real.exp (δ + v) * (x + d)) * ‖G_k (Real.exp (δ + v) * (x + d))‖ ^ 2) := by
        have hzm : Measurable (fun v => Real.exp (δ + v) * (x + d)) :=
          (Real.measurable_exp.comp (measurable_const.add measurable_id)).mul measurable_const
        exact ((hφ_cont.measurable.comp measurable_id).mul hzm).mul ((hm_G.comp hzm).norm.pow_const 2)
      have hG_bd : ∃ CG : ℝ, ∀ z ∈ Set.Icc X (4 * X), ‖G_k z‖ ^ 2 ≤ CG := by
        refine ⟨((∑ ρ ∈ Z_k, (analyticOrderNatAt riemannZeta ρ : ℝ) / a)) ^ 2, fun z _ => ?_⟩
        have h1 : ‖G_k z‖ ≤ ∑ ρ ∈ Z_k, (analyticOrderNatAt riemannZeta ρ : ℝ) / a := by
          dsimp only [G_k]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
          have hρm := (Finset.mem_filter.mp hρ).2
          rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_exp_I_mul_ofReal, mul_one, norm_inv]
          rw [div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left (inv_anti₀ (by linarith) ?_) (Nat.cast_nonneg _)
          calc a ≤ |ρ.im| := hρm.1.le.trans (le_abs_self _)
            _ = |((1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I).im| := by simp
            _ ≤ ‖(1 / 2 : ℂ) + (ρ.im : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
        exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      obtain ⟨CG, hCG⟩ := hG_bd
      refine (integrable_const ((1 / δ) * (4 * X) * CG)).mono' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      have hz := hz_range x hx v hv
      have hφ_le : φ v ≤ 1 / δ := by
        dsimp only [φ]
        exact (mul_le_mul_of_nonneg_left (sub_le_self 1 (div_nonneg (abs_nonneg _) hδpos.le)) (by positivity : (0 : ℝ) ≤ 1 / δ)).trans_eq (mul_one _)
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hφ_nn v hv) (by linarith [hz.1])) (sq_nonneg _))]
      exact mul_le_mul (mul_le_mul hφ_le hz.2 (by linarith [hz.1]) (by positivity)) (hCG _ hz) (sq_nonneg _) (by positivity)
    have hmono_v : (∫ v, φ v * (Real.exp (δ + v) * (x + d)) * ‖G_k (Real.exp (δ + v) * (x + d))‖ ^ 2 ∂μv) ≤
        ∫ v, (f1 v + f2 v) ∂μv := by
      refine integral_mono_ae hint_v (hf1_int.add hf2_int) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
      have hz := hz_range x hx v hv
      have hzpos : 0 < Real.exp (δ + v) * (x + d) := by linarith [hz.1]
      have hz2 : (Real.exp (δ + v) * (x + d)) ^ 2 ≤ 16 * X ^ 2 := by nlinarith [hz.1, hz.2]
      have hG := hG_norm_sq (Real.exp (δ + v) * (x + d))
      have hmul_eq : φ v * (Real.exp (δ + v) * (x + d)) * ‖G_k (Real.exp (δ + v) * (x + d))‖ ^ 2 ≤
          φ v * (Real.exp (δ + v) * (x + d)) *
            ((2 / a ^ 2) * ‖F_fin b (Real.exp (δ + v) * (x + d))‖ ^ 2 +
             (2 / a ^ 3) * ∫ t, ‖F_fin t (Real.exp (δ + v) * (x + d))‖ ^ 2 ∂μt) :=
        mul_le_mul_of_nonneg_left hG (mul_nonneg (hφ_nn v hv) hzpos.le)
      refine hmul_eq.trans ?_
      have hterm_b : φ v * (Real.exp (δ + v) * (x + d)) * ((2 / a ^ 2) * ‖F_fin b (Real.exp (δ + v) * (x + d))‖ ^ 2) ≤
          f1 v := by
        dsimp only [f1, g_b]; rw [if_pos hzpos]
        have h1 : φ v * (Real.exp (δ + v) * (x + d)) * ((2 / a ^ 2) * ‖F_fin b (Real.exp (δ + v) * (x + d))‖ ^ 2) =
            (2 / a ^ 2) * (φ v * ((Real.exp (δ + v) * (x + d)) ^ 2 *
              (‖F_fin b (Real.exp (δ + v) * (x + d))‖ ^ 2 / (Real.exp (δ + v) * (x + d))))) := by
          field_simp [hzpos.ne']
        rw [h1]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hz2 (div_nonneg (sq_nonneg _) hzpos.le)) (hφ_nn v hv)) (by positivity)).trans_eq (by ring)
      have hterm_t : φ v * (Real.exp (δ + v) * (x + d)) *
            ((2 / a ^ 3) * ∫ t, ‖F_fin t (Real.exp (δ + v) * (x + d))‖ ^ 2 ∂μt) ≤ f2 v := by
        dsimp only [f2]
        rw [show φ v * (Real.exp (δ + v) * (x + d)) *
              ((2 / a ^ 3) * ∫ t, ‖F_fin t (Real.exp (δ + v) * (x + d))‖ ^ 2 ∂μt) =
            (2 / a ^ 3) * ∫ t, φ v * (Real.exp (δ + v) * (x + d)) *
              ‖F_fin t (Real.exp (δ + v) * (x + d))‖ ^ 2 ∂μt by
          rw [mul_left_comm, ← integral_const_mul]]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hm_in : Measurable (fun t : ℝ => φ v * (Real.exp (δ + v) * (x + d)) *
            ‖F_fin t (Real.exp (δ + v) * (x + d))‖ ^ 2) :=
          ((hF_meas_tz.comp (measurable_id.prodMk measurable_const)).norm.pow_const 2).const_mul _
        have hi_in1 : Integrable (fun t => φ v * (Real.exp (δ + v) * (x + d)) *
            ‖F_fin t (Real.exp (δ + v) * (x + d))‖ ^ 2) μt := by
          refine (integrable_const (φ v * (4 * X) * CF)).mono' hm_in.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hφ_nn v hv) hzpos.le) (sq_nonneg _))]
          exact mul_le_mul (mul_le_mul_of_nonneg_left hz.2 (hφ_nn v hv)) (hCF _ _) (sq_nonneg _) (mul_nonneg (hφ_nn v hv) (by positivity))
        have hi_in2 : Integrable (fun t => φ v * (16 * X ^ 2) * g_t t (Real.exp (δ + v) * (x + d))) μt := by
          have hm2 : Measurable (fun t => φ v * (16 * X ^ 2) * g_t t (Real.exp (δ + v) * (x + d))) :=
            (hgt_m.comp (measurable_id.prodMk measurable_const)).const_mul _
          refine (integrable_const (φ v * (16 * X ^ 2) * (CF / X))).mono' hm2.aestronglyMeasurable ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
          have hg_le : g_t t (Real.exp (δ + v) * (x + d)) ≤ CF / X := by
            dsimp only [g_t]; rw [if_pos hzpos]
            exact div_le_div₀ hCF_nn (hCF _ _) (by positivity) hz.1
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hφ_nn v hv) (by positivity)) (hg_t_nn _ _))]
          exact mul_le_mul_of_nonneg_left hg_le (mul_nonneg (hφ_nn v hv) (by positivity))
        refine integral_mono_ae hi_in1 hi_in2 ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
        dsimp only [g_t]; rw [if_pos hzpos]
        have hcalc : (Real.exp (δ + v) * (x + d)) * ‖F_fin t (Real.exp (δ + v) * (x + d))‖ ^ 2 =
            (Real.exp (δ + v) * (x + d)) ^ 2 *
              (‖F_fin t (Real.exp (δ + v) * (x + d))‖ ^ 2 / (Real.exp (δ + v) * (x + d))) := by
          field_simp [hzpos.ne']
        rw [mul_assoc, hcalc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz2 (hφ_nn v hv))
          (div_nonneg (sq_nonneg _) hzpos.le)
      linarith
    have hsum_v : (∫ v, (f1 v + f2 v) ∂μv) =
        (2 / a ^ 2) * (∫ v, φ v * (16 * X ^ 2) * g_b (Real.exp (δ + v) * (x + d)) ∂μv) +
        (2 / a ^ 3) * (∫ v, (∫ t, φ v * (16 * X ^ 2) * g_t t (Real.exp (δ + v) * (x + d)) ∂μt) ∂μv) := by
      rw [integral_add hf1_int hf2_int]
      congr 1 <;> exact integral_const_mul _ _
    exact hpt1.trans (hmono_v.trans_eq hsum_v)
  have hterm1_int : (∫ x, (∫ v, φ v * (16 * X ^ 2) * g_b (Real.exp (δ + v) * (x + d)) ∂μv) ∂μx) ≤
      16 * X ^ 2 * (∫ z in Set.Icc X (4 * X), g_b z) := by
    rw [MeasureTheory.integral_integral_swap hK1_int]
    have h_v : ∀ v ∈ Set.Icc (-δ) δ,
        (∫ x, φ v * (16 * X ^ 2) * g_b (Real.exp (δ + v) * (x + d)) ∂μx) ≤
          φ v * (16 * X ^ 2 * ∫ z in Set.Icc X (4 * X), g_b z) := by
      intro v hv
      have hc1 : 1 ≤ Real.exp (δ + v) := Real.one_le_exp (by linarith [hv.1])
      have hg_cont : ContinuousOn g_b (Set.Icc X (4 * X)) := by
        refine ContinuousOn.congr (f := fun z => ‖F_fin b z‖ ^ 2 / z) ?_ (fun z hz => by
          dsimp only [g_b]; exact if_pos (by linarith [hz.1]))
        exact (((continuousOn_F_block Z_k b).mono (fun z hz => Set.mem_Ioi.mpr (by linarith [hz.1]))).norm.pow 2).div
          continuousOn_id fun z hz => ne_of_gt (by linarith [hz.1])
      have hshift := setIntegral_Icc_scale_shift_le hc1 Set.univ MeasurableSet.univ g_b hg_b_nn
        hg_cont.integrableOn_Icc (fun x ⟨hx, _⟩ => hz_range x hx v hv)
      simp only [Set.indicator_univ] at hshift
      rw [integral_const_mul]
      calc φ v * (16 * X ^ 2) * (∫ x, g_b (Real.exp (δ + v) * (x + d)) ∂μx)
          ≤ φ v * (16 * X ^ 2) * (∫ z in Set.Icc X (4 * X), g_b z) :=
            mul_le_mul_of_nonneg_left hshift (mul_nonneg (hφ_nn v hv) (by positivity))
        _ = _ := by ring
    calc (∫ v, (∫ x, φ v * (16 * X ^ 2) * g_b (Real.exp (δ + v) * (x + d)) ∂μx) ∂μv)
        ≤ ∫ v, φ v * (16 * X ^ 2 * ∫ z in Set.Icc X (4 * X), g_b z) ∂μv := by
          refine integral_mono_ae hK1_int.integral_prod_right ((hφ_cont.integrableOn_Icc).mul_const _) ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
          exact h_v v hv
      _ = (∫ v, φ v ∂μv) * (16 * X ^ 2 * ∫ z in Set.Icc X (4 * X), g_b z) := integral_mul_const _ _
      _ = 16 * X ^ 2 * ∫ z in Set.Icc X (4 * X), g_b z := by
          have hφ1 : (∫ v, φ v ∂μv) = 1 := by
            rw [← hφ_int, intervalIntegral.integral_of_le (by linarith),
              ← MeasureTheory.integral_Icc_eq_integral_Ioc]
          rw [hφ1, one_mul]
  have hD_any : ∀ t ∈ Set.Ioc a b,
      (∫ z in Set.Icc X (4 * X), g_t t z) ≤
        2 * D * (2 * a * l + B_k X + U_k X + B_k (2 * X) + U_k (2 * X)) := by
    intro t ht
    have hgt_c : ∀ Y : ℝ, 0 < Y → ContinuousOn (g_t t) (Set.Icc Y (2 * Y)) := by
      intro Y hY
      refine ContinuousOn.congr (f := fun z => ‖F_fin t z‖ ^ 2 / z) ?_ (fun z hz => by
        dsimp only [g_t]; exact if_pos (lt_of_lt_of_le hY hz.1))
      exact (((continuousOn_F_block Z_k t).mono (fun z (hz : z ∈ Set.Icc Y (2 * Y)) =>
        Set.mem_Ioi.mpr (lt_of_lt_of_le hY hz.1))).norm.pow 2).div
        continuousOn_id fun z hz => ne_of_gt (lt_of_lt_of_le hY hz.1)
    have hsp := setIntegral_Icc_X_4X_split (by linarith) (g_t t)
      (hgt_c X (by linarith)).integrableOn_Icc
      (by simpa only [show (2 : ℝ) * (2 * X) = 4 * X by ring] using (hgt_c (2 * X) (by linarith)).integrableOn_Icc)
    have hmono_hD : ∀ Y : ℝ, X ≤ Y → Y ≤ 2 * X →
        (∫ z in Set.Icc Y (2 * Y), g_t t z) ≤ D * (2 * a * l + B_k Y + U_k Y) := by
      intro Y hYlo hYhi
      have hD_t := hD Y a t (by linarith) (by linarith) ht.1 (by linarith [ht.1]) (ht.2.trans (hbX2.trans (by nlinarith)))
      have heq : (∫ z in Set.Icc Y (2 * Y), g_t t z) =
          ∫ z in Set.Icc Y (2 * Y), ‖∑ᶠ y : ℝ, if a < y ∧ y ≤ t then
            ((analyticOrderNatAt riemannZeta ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) : ℕ) : ℂ) *
              Complex.exp (Complex.I * ((y * Real.log z : ℝ) : ℂ)) else 0‖ ^ 2 / z := by
        refine setIntegral_congr_fun measurableSet_Icc fun z hz => ?_
        dsimp only [g_t]; rw [if_pos (by linarith [hz.1]), hF_eq_finsum t ht z]
      rw [heq]
      refine hD_t.trans (mul_le_mul_of_nonneg_left ?_ hDpos.le)
      have hlog_le : Real.log Y ≤ l := Real.log_le_log (by linarith) hYhi
      have hlog_nn : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
      have ht_le : t * Real.log Y ≤ 2 * a * l :=
        mul_le_mul (ht.2.trans hb2a) hlog_le hlog_nn (by positivity)
      have hB_le : (∑ m ∈ idx Y, if lo Y m / 4 ≤ t ∧ a < 2 * hi Y m then
            min t (2 * hi Y m) * (Real.log Y / (m : ℝ)) ^ 2 else 0) ≤ B_k Y := by
        refine Finset.sum_le_sum fun m _ => ?_
        by_cases hc1 : lo Y m / 4 ≤ t ∧ a < 2 * hi Y m
        · have hc2 : lo Y m / 4 ≤ 2 * a ∧ a < 2 * hi Y m := ⟨hc1.1.trans (ht.2.trans hb2a), hc1.2⟩
          rw [if_pos hc1, if_pos hc2]
          exact mul_le_mul (min_le_min (ht.2.trans hb2a) le_rfl)
            (pow_le_pow_left₀ (div_nonneg hlog_nn (Nat.cast_nonneg _))
              (div_le_div_of_nonneg_right hlog_le (Nat.cast_nonneg _)) 2)
            (sq_nonneg _) (le_min (by positivity) (mul_nonneg zero_le_two (by dsimp [hi]; first | exact Real.rpow_nonneg (by linarith) _ | (have hY0 : 0 ≤ Y := by linarith); positivity)))
        · rw [if_neg hc1]
          split_ifs
          · exact mul_nonneg (le_min (by positivity) (mul_nonneg zero_le_two (by dsimp [hi]; first | exact Real.rpow_nonneg (by linarith) _ | (have hY0 : 0 ≤ Y := by linarith); positivity))) (sq_nonneg _)
          · exact le_rfl
      have hU_le : (if a < Y ∧ Y / (Real.log Y) ^ 2 ≤ 2 * t then min t Y * (Real.log Y) ^ 2 else 0) ≤ U_k Y := by
        dsimp only [U_k]
        by_cases hc1 : a < Y ∧ Y / (Real.log Y) ^ 2 ≤ 2 * t
        · have hc2 : a < Y ∧ Y / (Real.log Y) ^ 2 ≤ 4 * a :=
            ⟨hc1.1, hc1.2.trans (by linarith [ht.2, hb2a])⟩
          rw [if_pos hc1, if_pos hc2]
          exact mul_le_mul (min_le_min (ht.2.trans hb2a) le_rfl)
            (pow_le_pow_left₀ hlog_nn hlog_le 2) (sq_nonneg _) (le_min (by positivity) (by linarith))
        · rw [if_neg hc1]
          split_ifs
          · exact mul_nonneg (le_min (by positivity) (by linarith)) (sq_nonneg _)
          · exact le_rfl
      linarith
    have h1 := hmono_hD X le_rfl (by linarith)
    have h2 := hmono_hD (2 * X) (by linarith) le_rfl
    have hB_nn : ∀ Y : ℝ, 0 ≤ Y → 0 ≤ B_k Y := fun Y hY0 => Finset.sum_nonneg fun m _ => by
      split_ifs; exact mul_nonneg (le_min (by positivity) (mul_nonneg zero_le_two (by dsimp [hi]; first | exact Real.rpow_nonneg (by linarith) _ | positivity))) (sq_nonneg _); exact le_rfl
    have hU_nn : ∀ Y : ℝ, 0 ≤ Y → 0 ≤ U_k Y := fun Y hY0 => by
      dsimp only [U_k]; split_ifs; exact mul_nonneg (le_min (by positivity) (by linarith)) (sq_nonneg _); exact le_rfl
    rw [hsp]
    calc (∫ z in Set.Icc X (2 * X), g_t t z) + (∫ z in Set.Icc (2 * X) (4 * X), g_t t z)
        ≤ D * (2 * a * l + B_k X + U_k X) + D * (2 * a * l + B_k (2 * X) + U_k (2 * X)) := by
            have h2' : (∫ z in Set.Icc (2 * X) (4 * X), g_t t z) ≤ D * (2 * a * l + B_k (2 * X) + U_k (2 * X)) := by
              simpa only [show (2 : ℝ) * (2 * X) = 4 * X by ring] using h2
            linarith [h1, h2']
      _ ≤ 2 * D * (2 * a * l + B_k X + U_k X + B_k (2 * X) + U_k (2 * X)) := by
          have := hB_nn X (by linarith); have := hB_nn (2 * X) (by linarith); have := hU_nn X (by linarith); have := hU_nn (2 * X) (by linarith)
          have hl0 : 0 ≤ l := (log_two_X_ge_one (by linarith)).trans' zero_le_one
          nlinarith [hDpos]
  have hb_mem : b ∈ Set.Ioc a b := ⟨hab, le_rfl⟩
  have hgb_eq : g_b = g_t b := rfl
  have hterm1_bd : (2 / a ^ 2) * (∫ x, (∫ v, φ v * (16 * X ^ 2) * g_b (Real.exp (δ + v) * (x + d)) ∂μv) ∂μx) ≤
      64 * D * (X ^ 2 / a ^ 2) * (2 * a * l + B_k X + U_k X + B_k (2 * X) + U_k (2 * X)) := by
    have h1 := hterm1_int
    rw [hgb_eq] at h1
    have h2 := hD_any b hb_mem
    calc (2 / a ^ 2) * (∫ x, (∫ v, φ v * (16 * X ^ 2) * g_b (Real.exp (δ + v) * (x + d)) ∂μv) ∂μx)
        ≤ (2 / a ^ 2) * (16 * X ^ 2 * (2 * D * (2 * a * l + B_k X + U_k X + B_k (2 * X) + U_k (2 * X)))) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) (by positivity)
      _ = 64 * D * (X ^ 2 / a ^ 2) * (2 * a * l + B_k X + U_k X + B_k (2 * X) + U_k (2 * X)) := by ring
  have hterm2_bd : (2 / a ^ 3) * (∫ x, (∫ v, (∫ t,
        φ v * (16 * X ^ 2) * g_t t (Real.exp (δ + v) * (x + d)) ∂μt) ∂μv) ∂μx) ≤
      64 * D * (X ^ 2 / a ^ 2) * (2 * a * l + B_k X + U_k X + B_k (2 * X) + U_k (2 * X)) := by
    let M_rhs : ℝ := 2 * D * (2 * a * l + B_k X + U_k X + B_k (2 * X) + U_k (2 * X))
    have hM_nn : 0 ≤ M_rhs := by
      have hB_nn : ∀ Y : ℝ, 0 ≤ Y → 0 ≤ B_k Y := fun Y hY0 => Finset.sum_nonneg fun m _ => by
        split_ifs; exact mul_nonneg (le_min (by positivity) (mul_nonneg zero_le_two (by dsimp [hi]; first | exact Real.rpow_nonneg (by linarith) _ | positivity))) (sq_nonneg _); exact le_rfl
      have hU_nn : ∀ Y : ℝ, 0 ≤ Y → 0 ≤ U_k Y := fun Y hY0 => by
        dsimp only [U_k]; split_ifs; exact mul_nonneg (le_min (by positivity) (by linarith)) (sq_nonneg _); exact le_rfl
      have hl0 : 0 ≤ l := (log_two_X_ge_one (by linarith)).trans' zero_le_one
      have := hB_nn X (by linarith); have := hB_nn (2 * X) (by linarith); have := hU_nn X (by linarith); have := hU_nn (2 * X) (by linarith)
      positivity
    have hswap : (∫ x, (∫ v, (∫ t, φ v * (16 * X ^ 2) * g_t t (Real.exp (δ + v) * (x + d)) ∂μt) ∂μv) ∂μx) =
        ∫ v, (∫ t, (∫ x, φ v * (16 * X ^ 2) * g_t t (Real.exp (δ + v) * (x + d)) ∂μx) ∂μt) ∂μv := by
      have h1 : (∫ x, (∫ v, (∫ t, φ v * (16 * X ^ 2) * g_t t (Real.exp (δ + v) * (x + d)) ∂μt) ∂μv) ∂μx) =
          ∫ x, (∫ q, φ q.1 * (16 * X ^ 2) * g_t q.2 (Real.exp (δ + q.1) * (x + d)) ∂(μv.prod μt)) ∂μx := by
        refine integral_congr_ae ?_
        filter_upwards [hK2_int.prod_right_ae] with x hx
        exact (MeasureTheory.integral_prod (fun q : ℝ × ℝ =>
          φ q.1 * (16 * X ^ 2) * g_t q.2 (Real.exp (δ + q.1) * (x + d))) hx).symm
      have h2 : (∫ x, (∫ q, φ q.1 * (16 * X ^ 2) * g_t q.2 (Real.exp (δ + q.1) * (x + d)) ∂(μv.prod μt)) ∂μx) =
          ∫ q, (∫ x, φ q.1 * (16 * X ^ 2) * g_t q.2 (Real.exp (δ + q.1) * (x + d)) ∂μx) ∂(μv.prod μt) :=
        MeasureTheory.integral_integral_swap hK2_int
      have h3 := MeasureTheory.integral_prod (fun q : ℝ × ℝ =>
        ∫ x, φ q.1 * (16 * X ^ 2) * g_t q.2 (Real.exp (δ + q.1) * (x + d)) ∂μx) hK2_int.integral_prod_right
      rw [h1, h2, h3]
    have h_vt : ∀ v ∈ Set.Icc (-δ) δ, ∀ t ∈ Set.Ioc a b,
        (∫ x, φ v * (16 * X ^ 2) * g_t t (Real.exp (δ + v) * (x + d)) ∂μx) ≤
          φ v * (16 * X ^ 2 * M_rhs) := by
      intro v hv t ht
      have hc1 : 1 ≤ Real.exp (δ + v) := Real.one_le_exp (by linarith [hv.1])
      have hgt_c : ContinuousOn (g_t t) (Set.Icc X (4 * X)) := by
        refine ContinuousOn.congr (f := fun z => ‖F_fin t z‖ ^ 2 / z) ?_ (fun z hz => by
          dsimp only [g_t]; exact if_pos (by linarith [hz.1]))
        exact (((continuousOn_F_block Z_k t).mono (fun z hz => Set.mem_Ioi.mpr (by linarith [hz.1]))).norm.pow 2).div
          continuousOn_id fun z hz => ne_of_gt (by linarith [hz.1])
      have hshift := setIntegral_Icc_scale_shift_le hc1 Set.univ MeasurableSet.univ (g_t t) (hg_t_nn t)
        hgt_c.integrableOn_Icc (fun x ⟨hx, _⟩ => hz_range x hx v hv)
      simp only [Set.indicator_univ] at hshift
      rw [integral_const_mul]
      have hD_bd := hD_any t ht
      calc φ v * (16 * X ^ 2) * (∫ x, g_t t (Real.exp (δ + v) * (x + d)) ∂μx)
          ≤ φ v * (16 * X ^ 2) * (∫ z in Set.Icc X (4 * X), g_t t z) :=
            mul_le_mul_of_nonneg_left hshift (mul_nonneg (hφ_nn v hv) (by positivity))
        _ ≤ φ v * (16 * X ^ 2) * M_rhs :=
            mul_le_mul_of_nonneg_left hD_bd (mul_nonneg (hφ_nn v hv) (by positivity))
        _ = φ v * (16 * X ^ 2 * M_rhs) := by ring
    have h_v : ∀ v ∈ Set.Icc (-δ) δ,
        (∫ t, (∫ x, φ v * (16 * X ^ 2) * g_t t (Real.exp (δ + v) * (x + d)) ∂μx) ∂μt) ≤
          φ v * (a * 16 * X ^ 2 * M_rhs) := by
      intro v hv
      have ht_int : Integrable (fun t => ∫ x, φ v * (16 * X ^ 2) * g_t t (Real.exp (δ + v) * (x + d)) ∂μx) μt :=
        (hK2_xt_int v hv).integral_prod_right
      calc (∫ t, (∫ x, φ v * (16 * X ^ 2) * g_t t (Real.exp (δ + v) * (x + d)) ∂μx) ∂μt)
          ≤ ∫ _t, φ v * (16 * X ^ 2 * M_rhs) ∂μt := by
            refine integral_mono_ae ht_int (integrable_const _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact h_vt v hv t ht
        _ = (volume (Set.Ioc a b)).toReal * (φ v * (16 * X ^ 2 * M_rhs)) := by
            rw [integral_const, smul_eq_mul, Measure.real_def, Measure.restrict_apply_univ]
        _ ≤ a * (φ v * (16 * X ^ 2 * M_rhs)) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hφ_nn v hv) (by positivity))
            rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; linarith
        _ = φ v * (a * 16 * X ^ 2 * M_rhs) := by ring
    have hv_int : Integrable (fun v => ∫ t, (∫ x,
        φ v * (16 * X ^ 2) * g_t t (Real.exp (δ + v) * (x + d)) ∂μx) ∂μt) μv :=
      hK2_int.integral_prod_right.integral_prod_left
    have hfull : (∫ x, (∫ v, (∫ t, φ v * (16 * X ^ 2) * g_t t (Real.exp (δ + v) * (x + d)) ∂μt) ∂μv) ∂μx) ≤
        a * 16 * X ^ 2 * M_rhs := by
      rw [hswap]
      calc (∫ v, (∫ t, (∫ x, φ v * (16 * X ^ 2) * g_t t (Real.exp (δ + v) * (x + d)) ∂μx) ∂μt) ∂μv)
          ≤ ∫ v, φ v * (a * 16 * X ^ 2 * M_rhs) ∂μv := by
            refine integral_mono_ae hv_int ((hφ_cont.integrableOn_Icc).mul_const _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
            exact h_v v hv
        _ = (∫ v, φ v ∂μv) * (a * 16 * X ^ 2 * M_rhs) := integral_mul_const _ _
        _ = a * 16 * X ^ 2 * M_rhs := by
            have hφ1 : (∫ v, φ v ∂μv) = 1 := by
              rw [← hφ_int, intervalIntegral.integral_of_le (by linarith),
                ← MeasureTheory.integral_Icc_eq_integral_Ioc]
            rw [hφ1, one_mul]
    calc (2 / a ^ 3) * (∫ x, (∫ v, (∫ t,
          φ v * (16 * X ^ 2) * g_t t (Real.exp (δ + v) * (x + d)) ∂μt) ∂μv) ∂μx)
        ≤ (2 / a ^ 3) * (a * 16 * X ^ 2 * M_rhs) := mul_le_mul_of_nonneg_left hfull (by positivity)
      _ = 32 * (X ^ 2 / a ^ 2) * M_rhs := by field_simp [show a ≠ 0 by linarith]; ring
      _ = 64 * D * (X ^ 2 / a ^ 2) * (2 * a * l + B_k X + U_k X + B_k (2 * X) + U_k (2 * X)) := by
          dsimp only [M_rhs]; ring
  have hK1_x : Integrable (fun x => (2 / a ^ 2) * ∫ v, φ v * (16 * X ^ 2) * g_b (Real.exp (δ + v) * (x + d)) ∂μv) μx := by
    refine Integrable.const_mul ?_ _
    exact hK1_int.integral_prod_left.congr (Filter.Eventually.of_forall fun _ => rfl)
  have hK2_x : Integrable (fun x => (2 / a ^ 3) * ∫ v, (∫ t,
      φ v * (16 * X ^ 2) * g_t t (Real.exp (δ + v) * (x + d)) ∂μt) ∂μv) μx := by
    refine Integrable.const_mul ?_ _
    refine hK2_int.integral_prod_left.congr ?_
    filter_upwards [hK2_int.prod_right_ae] with x hx
    exact MeasureTheory.integral_prod (fun q : ℝ × ℝ =>
      φ q.1 * (16 * X ^ 2) * g_t q.2 (Real.exp (δ + q.1) * (x + d))) hx
  calc (∫ x in Set.Icc X (2 * X), ‖S_pt x‖ ^ 2)
      ≤ ∫ x, ((2 / a ^ 2) * (∫ v, φ v * (16 * X ^ 2) * g_b (Real.exp (δ + v) * (x + d)) ∂μv) +
          (2 / a ^ 3) * (∫ v, (∫ t, φ v * (16 * X ^ 2) * g_t t (Real.exp (δ + v) * (x + d)) ∂μt) ∂μv)) ∂μx := by
        refine integral_mono_ae hS_int (hK1_x.add hK2_x) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
        exact hpt_comb x hx
    _ = (2 / a ^ 2) * (∫ x, (∫ v, φ v * (16 * X ^ 2) * g_b (Real.exp (δ + v) * (x + d)) ∂μv) ∂μx) +
        (2 / a ^ 3) * (∫ x, (∫ v, (∫ t,
          φ v * (16 * X ^ 2) * g_t t (Real.exp (δ + v) * (x + d)) ∂μt) ∂μv) ∂μx) := by
        rw [integral_add hK1_x hK2_x, integral_const_mul, integral_const_mul]
    _ ≤ 64 * D * (X ^ 2 / a ^ 2) * (2 * a * l + B_k X + U_k X + B_k (2 * X) + U_k (2 * X)) +
        64 * D * (X ^ 2 / a ^ 2) * (2 * a * l + B_k X + U_k X + B_k (2 * X) + U_k (2 * X)) := by
        exact add_le_add hterm1_bd hterm2_bd
    _ = 128 * D * (X ^ 2 / a ^ 2) * (2 * a * l + B_k X + U_k X + B_k (2 * X) + U_k (2 * X)) := by ring


end TriangleLogSavingSZ4

end
