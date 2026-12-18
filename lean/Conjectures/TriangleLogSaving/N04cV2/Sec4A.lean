import Conjectures.TriangleLogSaving.N04cV2.Sec3

open Finset
noncomputable section
open Filter MeasureTheory TriangleLogSavingN04cV2
namespace TriangleLogSavingN04cV2

/-! Section 4: Smooth decomposition f_c = f_0 + f_E -/

lemma abs_log_bounds {w : ℝ} (hw1 : 1 / 2 ≤ w) (hw2 : w ≤ 3 / 2) :
    |w - 1| / 2 ≤ |Real.log w| ∧ |Real.log w| ≤ 2 * |w - 1| := by
  have hw0 : 0 < w := by linarith
  have hup : Real.log w ≤ w - 1 := Real.log_le_sub_one_of_pos hw0
  have hlo : 1 - 1 / w ≤ Real.log w := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hw0)
    rw [Real.log_inv, ← one_div] at h
    linarith
  rcases le_or_gt 1 w with hw | hw
  · have hln : 0 ≤ Real.log w := Real.log_nonneg hw
    rw [abs_of_nonneg hln, abs_of_nonneg (sub_nonneg.mpr hw)]
    constructor
    · have hmul : (w - 1) / 2 ≤ 1 - 1 / w := by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have : (1 - 1 / w) * 2 = 2 * (w - 1) / w := by field_simp [hw0.ne']
        rw [this, le_div_iff₀ hw0]
        nlinarith [sub_nonneg.mpr hw]
      linarith
    · linarith [sub_nonneg.mpr hw]
  · have hln : Real.log w ≤ 0 := Real.log_nonpos hw0.le hw.le
    rw [abs_of_nonpos hln, abs_of_nonpos (sub_nonpos.mpr hw.le)]
    constructor
    · linarith
    · have hmul : 1 / w - 1 ≤ 2 * (1 - w) := by
        rw [sub_le_iff_le_add]
        have : 1 / w = 1 / w := rfl
        have h1 : 1 ≤ (2 * (1 - w) + 1) * w := by nlinarith
        exact (div_le_iff₀ hw0).mpr h1
      linarith

lemma integral_sub_X_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X a b : ℝ} (hX : 0 < X) (g : ℝ → E) :
    (∫ u in (X * Real.exp a)..(X * Real.exp b), g u) =
      ∫ s in a..b, (X * Real.exp s) • g (X * Real.exp s) := by
  let f (s : ℝ) : ℝ := X * Real.exp s
  have hf : Continuous f := continuous_const.mul Real.continuous_exp
  have hff' : ∀ s ∈ Set.Ioo (min a b) (max a b), HasDerivAt f (f s) s := fun s _ => by
    simpa [f] using (Real.hasDerivAt_exp s).const_mul X
  have hf' : ∀ s ∈ Set.Ioo (min a b) (max a b), 0 ≤ f s := fun s _ =>
    mul_nonneg hX.le (Real.exp_pos s).le
  exact (intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg hf.continuousOn hff' hf').symm

lemma cauchy_schwarz_interval {a b : ℝ} (hab : a ≤ b) (f g : ℝ → ℂ)
    (hfg : IntervalIntegrable (fun u => f u * g u) volume a b)
    (hfa : IntervalIntegrable (fun u => ‖f u‖ ^ 2) volume a b)
    (hga : IntervalIntegrable (fun u => ‖g u‖ ^ 2) volume a b) :
    ‖∫ u in a..b, f u * g u‖ ≤
      Real.sqrt (∫ u in a..b, ‖f u‖ ^ 2) * Real.sqrt (∫ u in a..b, ‖g u‖ ^ 2) := by
  let A := ∫ u in a..b, ‖f u‖ ^ 2
  let B := ∫ u in a..b, ‖g u‖ ^ 2
  let C := ‖∫ u in a..b, f u * g u‖
  have hA0 : 0 ≤ A := intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have hB0 : 0 ≤ B := intervalIntegral.integral_nonneg hab fun _ _ => sq_nonneg _
  have hC0 : 0 ≤ C := norm_nonneg _
  have hkey (t : ℝ) (ht : 0 < t) : C ≤ (t / 2) * A + (1 / (2 * t)) * B := by
    have hrhs : ∫ u in a..b, ((t / 2) * ‖f u‖ ^ 2 + (1 / (2 * t)) * ‖g u‖ ^ 2) =
        (t / 2) * A + (1 / (2 * t)) * B := by
      rw [intervalIntegral.integral_add (hfa.const_mul _) (hga.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [← hrhs]
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    refine intervalIntegral.integral_mono_on hab hfg.norm
      ((hfa.const_mul _).add (hga.const_mul _)) fun u _ => ?_
    rw [norm_mul]
    have hsq : 0 ≤ (t * ‖f u‖ - ‖g u‖) ^ 2 := sq_nonneg _
    have hmul : ‖f u‖ * ‖g u‖ ≤ (t ^ 2 * ‖f u‖ ^ 2 + ‖g u‖ ^ 2) / (2 * t) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hsq]
    linarith [show (t ^ 2 * ‖f u‖ ^ 2 + ‖g u‖ ^ 2) / (2 * t) =
      (t / 2) * ‖f u‖ ^ 2 + (1 / (2 * t)) * ‖g u‖ ^ 2 by field_simp [ht.ne']]
  rcases hA0.eq_or_lt with hA | hA
  · have hC : C = 0 := by
      by_contra hne
      have hCp : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hne)
      have hk := hkey ((B + 1) / C) (by positivity)
      rw [← hA, mul_zero, zero_add] at hk
      have hlt : (1 / (2 * ((B + 1) / C))) * B < C := by
        have : (1 / (2 * ((B + 1) / C))) * B = C * (B / (2 * (B + 1))) := by
          field_simp [hCp.ne']
        rw [this]
        have hlt1 : B / (2 * (B + 1)) < 1 := by rw [div_lt_one (by linarith)]; linarith
        nlinarith [hlt1]
      linarith
    change C ≤ Real.sqrt A * Real.sqrt B
    rw [hC]; positivity
  · rcases hB0.eq_or_lt with hB | hB
    · have hC : C = 0 := by
        by_contra hne
        have hCp : 0 < C := lt_of_le_of_ne hC0 (Ne.symm hne)
        have hk := hkey (C / (A + 1)) (by positivity)
        rw [← hB, mul_zero, add_zero] at hk
        have hlt : ((C / (A + 1)) / 2) * A < C := by
          have : ((C / (A + 1)) / 2) * A = C * (A / (2 * (A + 1))) := by
            field_simp [show (A + 1 : ℝ) ≠ 0 by linarith]
          rw [this]
          have hlt1 : A / (2 * (A + 1)) < 1 := by rw [div_lt_one (by linarith)]; linarith
          nlinarith [hlt1]
        linarith
      change C ≤ Real.sqrt A * Real.sqrt B
      rw [hC]; positivity
    · have hk := hkey (Real.sqrt B / Real.sqrt A) (by positivity)
      change C ≤ Real.sqrt A * Real.sqrt B
      refine hk.trans_eq ?_
      have hsA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
      have hsB : Real.sqrt B ≠ 0 := (Real.sqrt_pos.mpr hB).ne'
      field_simp [hsA, hsB]
      rw [Real.sq_sqrt hA0, Real.sq_sqrt hB0]
      ring

lemma I_tri_symm {x₀ x₁ N : ℝ} (hx : x₀ ≤ x₁) (hsum : x₀ + x₁ = N)
    {g₁ g₂ : ℝ → ℂ} (hg₁ : ContinuousOn g₁ (Set.Icc x₀ x₁)) (hg₂ : ContinuousOn g₂ (Set.Icc x₀ x₁)) :
    I_tri x₀ x₁ N g₁ g₂ = I_tri x₀ x₁ N g₂ g₁ := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 + p.2 ≤ N}
  let K (u v : ℝ) : ℂ := if u + v ≤ N then g₁ u * g₂ v else 0
  have hS : MeasurableSet S := (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₁
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₂
  have hm_prod : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict (Set.Ioc x₀ x₁)).prod (volume.restrict (Set.Ioc x₀ x₁))) := by
    rw [Measure.prod_restrict]
    have hcont : ContinuousOn (fun p : ℝ × ℝ => g₁ p.1 * g₂ p.2) (Set.Ioc x₀ x₁ ×ˢ Set.Ioc x₀ x₁) :=
      (hg₁.comp (continuousOn_fst (s := Set.Ioc x₀ x₁ ×ˢ Set.Ioc x₀ x₁)) fun p hp =>
        Set.Ioc_subset_Icc_self hp.1).mul
        (hg₂.comp (continuousOn_snd (s := Set.Ioc x₀ x₁ ×ˢ Set.Ioc x₀ x₁)) fun p hp =>
          Set.Ioc_subset_Icc_self hp.2)
    have hae := hcont.aestronglyMeasurable (μ := volume.prod volume)
      (measurableSet_Ioc.prod measurableSet_Ioc)
    have hpw : Function.uncurry K = S.piecewise (fun p : ℝ × ℝ => g₁ p.1 * g₂ p.2) 0 := by
      ext ⟨u, v⟩; by_cases h : u + v ≤ N <;> simp [K, S, Set.piecewise, h]
    rw [hpw]
    exact AEStronglyMeasurable.piecewise hS.nullMeasurableSet
      (hae.mono_measure Measure.restrict_le_self) aestronglyMeasurable_const
  have hint : Integrable (Function.uncurry K)
      ((volume.restrict (Set.Ioc x₀ x₁)).prod (volume.restrict (Set.Ioc x₀ x₁))) := by
    refine integrable_prod_of_bound K hm_prod (max M₁ 0 * max M₂ 0) fun u hu v hv => ?_
    by_cases huv : u + v ≤ N
    · simp [K, huv]
      exact mul_le_mul ((hM₁ u (Set.Ioc_subset_Icc_self hu)).trans (le_max_left _ _))
        ((hM₂ v (Set.Ioc_subset_Icc_self hv)).trans (le_max_left _ _))
        (norm_nonneg _) (le_max_right _ _)
    · simp [K, huv]
      exact mul_nonneg (le_max_right _ _) (le_max_right _ _)
  have h1 : I_tri x₀ x₁ N g₁ g₂ = ∫ u in x₀..x₁, ∫ v in x₀..x₁, K u v := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hx] at hu
    have hnu1 : x₀ ≤ N - u := by linarith [hu.2]
    have hnu2 : N - u ≤ x₁ := by linarith [hu.1]
    have hsub1 : Set.uIcc x₀ (N - u) ⊆ Set.Icc x₀ x₁ := by
      rw [Set.uIcc_of_le hnu1]; exact Set.Icc_subset_Icc_right hnu2
    have hiL : IntervalIntegrable g₂ volume x₀ (N - u) := (hg₂.mono hsub1).intervalIntegrable
    have hiKL : IntervalIntegrable (K u) volume x₀ (N - u) := by
      refine (hiL.const_mul (g₁ u)).congr_uIoo fun v hv => ?_
      rw [Set.uIoo_of_le hnu1] at hv
      simp [K, show u + v ≤ N by linarith [hv.2]]
    have hiKR : IntervalIntegrable (K u) volume (N - u) x₁ := by
      refine (intervalIntegrable_const (c := (0 : ℂ))).congr_uIoo fun v hv => ?_
      rw [Set.uIoo_of_le hnu2] at hv
      simp [K, show ¬(u + v ≤ N) by linarith [hv.1]]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hiKL hiKR
    have hR0 : ∫ v in (N - u)..x₁, K u v = 0 := by
      have h0 : ∫ v in (N - u)..x₁, K u v = ∫ _ in (N - u)..x₁, (0 : ℂ) :=
        intervalIntegral.integral_congr_ae (ae_of_all _ fun v hv => by
          rw [Set.uIoc_of_le hnu2] at hv; simp [K, show ¬(u + v ≤ N) by linarith [hv.1]])
      rw [h0, intervalIntegral.integral_zero]
    have hL_eq : ∫ v in x₀..(N - u), K u v = ∫ v in x₀..(N - u), g₁ u * g₂ v := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le hnu1] at hv
      simp [K, show u + v ≤ N by linarith [hv.2]]
    rw [← hsplit, hR0, add_zero, hL_eq, intervalIntegral.integral_const_mul]
  have h2 : I_tri x₀ x₁ N g₂ g₁ = ∫ v in x₀..x₁, ∫ u in x₀..x₁, K u v := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hx] at hv
    have hnv1 : x₀ ≤ N - v := by linarith [hv.2]
    have hnv2 : N - v ≤ x₁ := by linarith [hv.1]
    have hsub1 : Set.uIcc x₀ (N - v) ⊆ Set.Icc x₀ x₁ := by
      rw [Set.uIcc_of_le hnv1]; exact Set.Icc_subset_Icc_right hnv2
    have hiL : IntervalIntegrable g₁ volume x₀ (N - v) := (hg₁.mono hsub1).intervalIntegrable
    have hiKL : IntervalIntegrable (fun u => K u v) volume x₀ (N - v) := by
      refine (hiL.mul_const (g₂ v)).congr_uIoo fun u hu => ?_
      rw [Set.uIoo_of_le hnv1] at hu
      simp [K, show u + v ≤ N by linarith [hu.2]]
    have hiKR : IntervalIntegrable (fun u => K u v) volume (N - v) x₁ := by
      refine (intervalIntegrable_const (c := (0 : ℂ))).congr_uIoo fun u hu => ?_
      rw [Set.uIoo_of_le hnv2] at hu
      simp [K, show ¬(u + v ≤ N) by linarith [hu.1]]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hiKL hiKR
    have hR0 : ∫ u in (N - v)..x₁, K u v = 0 := by
      have h0 : ∫ u in (N - v)..x₁, K u v = ∫ _ in (N - v)..x₁, (0 : ℂ) :=
        intervalIntegral.integral_congr_ae (ae_of_all _ fun u hu => by
          rw [Set.uIoc_of_le hnv2] at hu; simp [K, show ¬(u + v ≤ N) by linarith [hu.1]])
      rw [h0, intervalIntegral.integral_zero]
    have hL_eq : ∫ u in x₀..(N - v), K u v = ∫ u in x₀..(N - v), g₂ v * g₁ u := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hnv1] at hu
      simp [K, show u + v ≤ N by linarith [hu.2], mul_comm]
    rw [← hsplit, hR0, add_zero, hL_eq, intervalIntegral.integral_const_mul]
  rw [h1, h2, interval_swap hx hx K hint]

noncomputable def Z₀ (A B w : ℝ) : ℂ :=
  ∫ y in A..B, (znD y : ℂ) * Complex.exp (Complex.I * ((y * Real.log w : ℝ) : ℂ))

noncomputable def f₀ (A B X u : ℝ) : ℂ :=
  -Z₀ A B (u / X) / (Real.sqrt u : ℂ)

noncomputable def f_E (Γ : Finset ℝ) (A B X u : ℝ) : ℂ :=
  f_c Γ X u - f₀ A B X u

noncomputable def D_E (Γ : Finset ℝ) (A B w : ℝ) : ℂ :=
  (∑ y ∈ Γ, (znM y : ℂ) *
      (Complex.exp (Complex.I * ((y * Real.log w : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))) -
    ∫ y in A..B, (znD y : ℂ) *
      (Complex.exp (Complex.I * ((y * Real.log w : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))

lemma znD_continuousOn {a b : ℝ} (ha : 0 < a) (_hab : a ≤ b) :
    ContinuousOn znD (Set.Icc a b) :=
  ((continuousOn_id (s := Set.Icc a b)).div_const _ |>.log fun y hy =>
    div_ne_zero (ha.trans_le hy.1).ne' (by positivity)).div_const _

lemma Z₀_continuousOn {A B a b : ℝ} (hA : 0 < A) (hab : A ≤ B) (ha : 0 < a) :
    ContinuousOn (Z₀ A B) (Set.Icc a b) := by
  let G (θ : ℝ) : ℂ := ∫ y in Set.Ioc A B, (znD y : ℂ) * Complex.exp (Complex.I * ((y * θ : ℝ) : ℂ))
  have hD : ContinuousOn znD (Set.Icc A B) := znD_continuousOn hA hab
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hD
  have hG : Continuous G := by
    refine continuous_of_dominated (bound := fun _ => max M 0)
      (fun θ => by
        have hc : ContinuousOn (fun y => (znD y : ℂ) * Complex.exp (Complex.I * ((y * θ : ℝ) : ℂ)))
            (Set.Icc A B) :=
          (Complex.continuous_ofReal.comp_continuousOn hD).mul (Complex.continuous_exp.comp_continuousOn
            (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.mul continuousOn_const))))
        exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (fun θ => (ae_restrict_mem measurableSet_Ioc).mono fun y hy => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I _,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (hM y (Set.Ioc_subset_Icc_self hy)).trans (le_max_left _ _))
      (by simp) (ae_of_all _ fun y => continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))))
  have hZ : ContinuousOn (fun w => G (Real.log w)) (Set.Icc a b) :=
    hG.comp_continuousOn ((continuousOn_id (s := Set.Icc a b)).log fun w hw => (ha.trans_le hw.1).ne')
  refine hZ.congr fun w _ => ?_
  exact intervalIntegral.integral_of_le (μ := volume) hab

lemma f_c_continuousOn {Γ : Finset ℝ} {X a b : ℝ} (hX : 0 < X) (ha : 0 < a) :
    ContinuousOn (f_c Γ X) (Set.Icc a b) := by
  have hlog : ContinuousOn (fun u : ℝ => Real.log (u / X)) (Set.Icc a b) :=
    continuousOn_id.div_const X |>.log fun u hu => div_ne_zero (ha.trans_le hu.1).ne' hX.ne'
  have hZ : ContinuousOn (fun u : ℝ => Z_c Γ (u / X)) (Set.Icc a b) :=
    continuousOn_sum Γ fun y _ => continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlog))))
  exact hZ.neg.div (Complex.continuous_ofReal.comp_continuousOn Real.continuous_sqrt.continuousOn) fun u hu => by
    dsimp; exact_mod_cast (Real.sqrt_pos.mpr (ha.trans_le hu.1)).ne'

lemma f₀_continuousOn {A B X a b : ℝ} (hA : 0 < A) (hab : A ≤ B) (hX : 0 < X) (ha : 0 < a) :
    ContinuousOn (f₀ A B X) (Set.Icc a b) := by
  have hZ : ContinuousOn (fun u => Z₀ A B (u / X)) (Set.Icc a b) :=
    (Z₀_continuousOn hA hab (div_pos ha hX) (b := b / X)).comp (continuousOn_id.div_const X) fun u hu =>
      ⟨div_le_div_of_nonneg_right hu.1 hX.le, div_le_div_of_nonneg_right hu.2 hX.le⟩
  exact hZ.neg.div (Complex.continuous_ofReal.comp_continuousOn Real.continuous_sqrt.continuousOn) fun u hu => by
    dsimp; exact_mod_cast (Real.sqrt_pos.mpr (ha.trans_le hu.1)).ne'

lemma D_E_continuousOn {Γ : Finset ℝ} {A B a b : ℝ} (hA : 0 < A) (hab : A ≤ B) (ha : 0 < a) :
    ContinuousOn (D_E Γ A B) (Set.Icc a b) := by
  let g (y : ℝ) : ℂ := (znD y : ℂ) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)
  have hg_cont : ContinuousOn g (Set.Icc A B) :=
    (Complex.continuous_ofReal.comp_continuousOn (znD_continuousOn hA hab)).div
      (continuousOn_const.add (Complex.continuous_ofReal.comp_continuousOn continuousOn_id |>.mul continuousOn_const))
      fun y hy => by intro h; have hi := congrArg Complex.im h; simp at hi; linarith [hA.trans_le hy.1]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  let G (θ : ℝ) : ℂ := ∫ y in Set.Ioc A B, g y * Complex.exp (Complex.I * ((y * θ : ℝ) : ℂ))
  have hG : Continuous G := by
    refine continuous_of_dominated (bound := fun _ => max M 0)
      (fun θ => by
        have hc : ContinuousOn (fun y => g y * Complex.exp (Complex.I * ((y * θ : ℝ) : ℂ))) (Set.Icc A B) :=
          hg_cont.mul (Complex.continuous_exp.comp_continuousOn
            (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_id.mul continuousOn_const))))
        exact (hc.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (fun θ => (ae_restrict_mem measurableSet_Ioc).mono fun y hy => by
        rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (hM y (Set.Ioc_subset_Icc_self hy)).trans (le_max_left _ _))
      (by simp) (ae_of_all _ fun y => continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))))
  have hsum : ContinuousOn (fun w : ℝ => ∑ y ∈ Γ, (znM y : ℂ) *
      (Complex.exp (Complex.I * ((y * Real.log w : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)))
      (Set.Icc a b) :=
    continuousOn_sum Γ fun y _ => continuousOn_const.mul ((Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul
        ((continuousOn_id (s := Set.Icc a b)).log fun w hw => (ha.trans_le hw.1).ne'))))).div_const _)
  have hint : ContinuousOn (fun w => ∫ y in A..B, (znD y : ℂ) *
      (Complex.exp (Complex.I * ((y * Real.log w : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)))
      (Set.Icc a b) := by
    refine (hG.comp_continuousOn ((continuousOn_id (s := Set.Icc a b)).log fun w hw =>
      (ha.trans_le hw.1).ne')).congr fun w _ => ?_
    rw [intervalIntegral.integral_of_le hab]
    refine MeasureTheory.integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [g, id_eq]; ring
  exact hsum.sub hint

lemma Z0_trivial_bound {A B w : ℝ} {N : ℕ} (ha : 100 ≤ A) (hab : A ≤ B) (hB : B ≤ Real.sqrt N) :
    ‖Z₀ A B w‖ ≤ Real.sqrt N * Real.log N := by
  have hA0 : 0 < A := by linarith
  have hNp : (0 : ℝ) < N := by
    have : 100 ≤ Real.sqrt N := ha.trans (hab.trans hB)
    by_contra! h; have hs : Real.sqrt N = 0 := Real.sqrt_eq_zero_of_nonpos h; linarith
  have h1N : (1 : ℝ) ≤ N := by
    have : 100 ≤ Real.sqrt N := ha.trans (hab.trans hB)
    nlinarith [Real.sq_sqrt hNp.le]
  have hBN : B ≤ N := hB.trans (Real.sqrt_le_iff.mpr ⟨hNp.le, by nlinarith⟩)
  have hl0 : 0 ≤ Real.log N := Real.log_nonneg h1N
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := A) (b := B) (C := Real.log N)
    (f := fun y => (znD y : ℂ) * Complex.exp (Complex.I * ((y * Real.log w : ℝ) : ℂ))) fun y hy => ?_
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h1
    exact h1.trans ((mul_le_mul_of_nonneg_left (by linarith : B - A ≤ Real.sqrt N) hl0).trans_eq (mul_comm _ _))
  · rw [Set.uIoc_of_le hab] at hy
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I _,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have hyA : 100 ≤ y := ha.trans hy.1.le
    have hyN : y ≤ N := hy.2.trans hBN
    have hD0 : 0 ≤ znD y := by
      unfold znD
      exact div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_le_four])) (by positivity)
    rw [abs_of_nonneg hD0]
    unfold znD
    have hlog : Real.log (y / (2 * Real.pi)) ≤ Real.log N :=
      Real.log_le_log (div_pos (by linarith) (by positivity))
        ((div_le_self (by linarith) (by linarith [Real.pi_gt_three])).trans hyN)
    exact (div_le_self (Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_le_four]))
      (by linarith [Real.pi_gt_three])).trans hlog

lemma Z0_ibp_bound {A B w : ℝ} {N : ℕ} (ha : 100 ≤ A) (hab : A ≤ B) (hbN : B ≤ N)
    (hw1 : w ≠ 1) (hw0 : 0 < w) :
    ‖Z₀ A B w‖ ≤ Real.log N / |Real.log w| := by
  let θ := Real.log w
  have hθ : θ ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hw0 hw1
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hl0 : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  let u (y : ℝ) : ℂ := (znD y : ℂ)
  let u' (y : ℝ) : ℂ := ((1 / (2 * Real.pi * y) : ℝ) : ℂ)
  let v (y : ℝ) : ℂ := Complex.exp (Complex.I * ((y * θ : ℝ) : ℂ)) / (Complex.I * (θ : ℂ))
  let v' (y : ℝ) : ℂ := Complex.exp (Complex.I * ((y * θ : ℝ) : ℂ))
  have hu : ∀ y ∈ Set.uIcc A B, HasDerivAt u (u' y) y := fun y hy => by
    rw [Set.uIcc_of_le hab] at hy
    have hy0 : 0 < y := hA0.trans_le hy.1
    have hd := (((hasDerivAt_id y).div_const (2 * Real.pi)).log (div_ne_zero hy0.ne' (by positivity))).div_const (2 * Real.pi)
    refine (hd.congr_deriv ?_).ofReal_comp
    simp only [id_eq]; field_simp [hy0.ne', Real.pi_ne_zero]
  have hv : ∀ y ∈ Set.uIcc A B, HasDerivAt v (v' y) y := fun y _ => by
    have hd1 : HasDerivAt (fun t : ℝ => Complex.I * ((t * θ : ℝ) : ℂ)) (Complex.I * (θ : ℂ)) y := by
      have := ((hasDerivAt_id y).mul_const θ).ofReal_comp.const_mul Complex.I
      refine this.congr_deriv ?_; push_cast; ring
    have hden : Complex.I * (θ : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hθ)
    refine (hd1.cexp.div_const _).congr_deriv ?_
    exact mul_div_cancel_right₀ _ hden
  have hu'c : ContinuousOn u' (Set.uIcc A B) := by
    rw [Set.uIcc_of_le hab]
    exact Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.div (continuousOn_const.mul (continuousOn_id (s := Set.Icc A B))) fun y hy =>
        mul_ne_zero (by linarith [Real.pi_pos] : (2 * Real.pi : ℝ) ≠ 0) (hA0.trans_le hy.1).ne')
  have hv'c : ContinuousOn v' (Set.uIcc A B) :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.mul continuous_const)))).continuousOn
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'c.intervalIntegrable hv'c.intervalIntegrable
  have hZeq : Z₀ A B w = u B * v B - u A * v A - ∫ y in A..B, u' y * v y := by
    change ∫ y in A..B, u y * v' y = _; exact hibp
  have hD_bd {y : ℝ} (hyA : A ≤ y) (hyB : y ≤ B) : |znD y| ≤ Real.log N / (2 * Real.pi) := by
    have hD0 : 0 ≤ znD y := by
      unfold znD
      exact div_nonneg (Real.log_nonneg (by rw [le_div_iff₀ (by positivity)]; linarith [Real.pi_le_four])) (by positivity)
    rw [abs_of_nonneg hD0]; unfold znD
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    exact Real.log_le_log (div_pos (by linarith) (by positivity))
      ((div_le_self (by linarith) (by linarith [Real.pi_gt_three])).trans (hyB.trans hbN))
  have hv_bd (y : ℝ) : ‖v y‖ = |θ|⁻¹ := by
    simp only [v, norm_div, mul_comm Complex.I ((y * θ : ℝ) : ℂ), Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, one_div]
  have hB_bd : ‖u B * v B‖ ≤ Real.log N / (2 * Real.pi * |θ|) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hv_bd]
    exact (mul_le_mul_of_nonneg_right (hD_bd hab le_rfl) (by positivity)).trans_eq (by ring)
  have hA_bd : ‖u A * v A‖ ≤ Real.log N / (2 * Real.pi * |θ|) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hv_bd]
    exact (mul_le_mul_of_nonneg_right (hD_bd le_rfl hab) (by positivity)).trans_eq (by ring)
  have hI_bd : ‖∫ y in A..B, u' y * v y‖ ≤ Real.log N / (2 * Real.pi * |θ|) := by
    have hle : ∀ y ∈ Set.Icc A B, ‖u' y * v y‖ ≤ (2 * Real.pi * |θ|)⁻¹ * y⁻¹ := fun y hy => by
      have hy0 : 0 < y := hA0.trans_le hy.1
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hv_bd,
        abs_of_nonneg (div_nonneg zero_le_one (by positivity : 0 ≤ 2 * Real.pi * y))]
      exact le_of_eq (by ring)
    have hint_uv : IntervalIntegrable (fun y => ‖u' y * v y‖) volume A B :=
      ((hu'c.mul ((hv'c.div_const _))).norm).intervalIntegrable
    have hcont_inv : ContinuousOn (fun y : ℝ => y⁻¹) (Set.uIcc A B) := by
      rw [Set.uIcc_of_le hab]
      exact (continuousOn_id (s := Set.Icc A B)).inv₀ fun y hy => (hA0.trans_le hy.1).ne'
    have hlog_int : ∫ y in A..B, y⁻¹ = Real.log (B / A) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.log) (f' := fun y => y⁻¹)
        (fun y hy => by rw [Set.uIcc_of_le hab] at hy; exact Real.hasDerivAt_log (hA0.trans_le hy.1).ne')
        hcont_inv.intervalIntegrable, Real.log_div hB0.ne' hA0.ne']
    have hinv_int : IntervalIntegrable (fun y : ℝ => (2 * Real.pi * |θ|)⁻¹ * y⁻¹) volume A B :=
      (hcont_inv.const_mul _).intervalIntegrable
    have h1 := (intervalIntegral.norm_integral_le_integral_norm hab).trans
      (intervalIntegral.integral_mono_on hab hint_uv hinv_int hle)
    rw [intervalIntegral.integral_const_mul, hlog_int] at h1
    have hlogBA : Real.log (B / A) ≤ Real.log N :=
      Real.log_le_log (div_pos hB0 hA0) ((div_le_self hB0.le (by linarith)).trans hbN)
    refine h1.trans ((mul_le_mul_of_nonneg_left hlogBA (by positivity)).trans_eq ?_)
    ring
  rw [hZeq]
  have htri := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hB_bd hA_bd)) hI_bd)
  have h3 : 3 * (Real.log N / (2 * Real.pi * |θ|)) ≤ Real.log N / |θ| := by
    have : 3 * (Real.log N / (2 * Real.pi * |θ|)) = (3 / (2 * Real.pi)) * (Real.log N / |θ|) := by ring
    rw [this]
    refine mul_le_of_le_one_left (div_nonneg hl0 (abs_nonneg θ)) ?_
    rw [div_le_one (by positivity)]
    linarith [Real.pi_gt_three]
  linarith [htri, h3]

lemma f0_L1_bound {A B X η : ℝ} {N : ℕ}
    (hN16 : 16 ≤ N) (hn : (N : ℝ) = 2 * X) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hNη : 1 / Real.sqrt N ≤ η) (ha : 100 ≤ A) (hab : A ≤ B) (hB : B ≤ Real.sqrt N) :
    ∫ u in (X * (1 - η))..(X * (1 + η)), ‖f₀ A B X u‖ ≤ 8 * Real.sqrt N * (Real.log N) ^ 2 := by
  have hNp : (0 : ℝ) < N := by positivity
  have hNp : (0 : ℝ) < N := by positivity
  have hXp : 0 < X := by linarith
  have hsn : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNp
  have hBN : B ≤ N := hB.trans (Real.sqrt_le_iff.mpr ⟨hNp.le, by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    nlinarith⟩)
  have hl1 : 1 ≤ Real.log N := by
    have : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log (by positivity) (this.trans (by exact_mod_cast (by omega : 3 ≤ N)))
  have hl0 : 0 ≤ Real.log N := by linarith
  let x₀ := X * (1 - η)
  let x₁ := X * (1 + η)
  let m₁ := X * (1 - 1 / Real.sqrt N)
  let m₂ := X * (1 + 1 / Real.sqrt N)
  have hsn4 : 4 ≤ Real.sqrt N := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hN16)
  have hx0_ge : (N : ℝ) / 4 ≤ x₀ := by unfold x₀; nlinarith
  have hx0_pos : 0 < x₀ := by linarith
  have hm1_le : m₁ ≤ m₂ := by unfold m₁ m₂; nlinarith [div_pos one_pos hsn]
  have hx0_m1 : x₀ ≤ m₁ := by unfold x₀ m₁; nlinarith
  have hm2_x1 : m₂ ≤ x₁ := by unfold m₂ x₁; nlinarith
  have hx01 : x₀ ≤ x₁ := hx0_m1.trans (hm1_le.trans hm2_x1)
  have hfc_cont : ContinuousOn (fun u => ‖f₀ A B X u‖) (Set.Icc x₀ x₁) :=
    (f₀_continuousOn (by linarith) hab hXp hx0_pos).norm
  have hsplit : (∫ u in x₀..x₁, ‖f₀ A B X u‖) =
      (∫ u in x₀..m₁, ‖f₀ A B X u‖) + (∫ u in m₁..m₂, ‖f₀ A B X u‖) +
        ∫ u in m₂..x₁, ‖f₀ A B X u‖ := by
    have hhi : IntervalIntegrable (fun u => ‖f₀ A B X u‖) volume x₀ x₁ := by
      rw [← Set.uIcc_of_le hx01] at hfc_cont; exact hfc_cont.intervalIntegrable
    have hs1 : Set.uIcc x₀ m₁ ⊆ Set.uIcc x₀ x₁ := by
      rw [Set.uIcc_of_le hx0_m1, Set.uIcc_of_le hx01]; exact Set.Icc_subset_Icc_right (hm1_le.trans hm2_x1)
    have hs2 : Set.uIcc m₁ m₂ ⊆ Set.uIcc x₀ x₁ := by
      rw [Set.uIcc_of_le hm1_le, Set.uIcc_of_le hx01]; exact Set.Icc_subset_Icc hx0_m1 hm2_x1
    have hs3 : Set.uIcc m₂ x₁ ⊆ Set.uIcc x₀ x₁ := by
      rw [Set.uIcc_of_le hm2_x1, Set.uIcc_of_le hx01]; exact Set.Icc_subset_Icc_left (hx0_m1.trans hm1_le)
    have hs12 : Set.uIcc x₀ m₂ ⊆ Set.uIcc x₀ x₁ := by
      rw [Set.uIcc_of_le (hx0_m1.trans hm1_le), Set.uIcc_of_le hx01]; exact Set.Icc_subset_Icc_right hm2_x1
    have i1 := intervalIntegral.integral_add_adjacent_intervals (hhi.mono_set hs1) (hhi.mono_set hs2)
    have i2 := intervalIntegral.integral_add_adjacent_intervals (hhi.mono_set hs12) (hhi.mono_set hs3)
    rw [← i1] at i2
    exact i2.symm
  have hsqrt_u {u : ℝ} (hu : x₀ ≤ u) : (Real.sqrt u)⁻¹ ≤ 2 / Real.sqrt N := by
    have hu0 : 0 < u := hx0_pos.trans_le hu
    have hsu : Real.sqrt N / 2 ≤ Real.sqrt u := by
      rw [show Real.sqrt N / 2 = Real.sqrt ((N : ℝ) / 4) by rw [Real.sqrt_div hNp.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      exact Real.sqrt_le_sqrt (hx0_ge.trans hu)
    rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr hu0)]
    calc (1 : ℝ) ≤ Real.sqrt u / (Real.sqrt N / 2) := (le_div_iff₀ (by positivity)).mpr (by linarith)
      _ = 2 / Real.sqrt N * Real.sqrt u := by ring
  have hmid : ∫ u in m₁..m₂, ‖f₀ A B X u‖ ≤ 2 * Real.sqrt N * (Real.log N) ^ 2 := by
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := m₁) (b := m₂)
      (C := 2 * Real.log N) (f := fun u => ‖f₀ A B X u‖) fun u hu => by
        rw [Set.uIoc_of_le hm1_le] at hu
        have hu0 : x₀ ≤ u := hx0_m1.trans hu.1.le
        rw [Real.norm_eq_abs, abs_norm]
        unfold f₀
        rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.sqrt_pos.mpr (hx0_pos.trans_le hu0)), div_eq_mul_inv]
        calc ‖Z₀ A B (u / X)‖ * (Real.sqrt u)⁻¹ ≤ (Real.sqrt N * Real.log N) * (2 / Real.sqrt N) :=
              mul_le_mul (Z0_trivial_bound ha hab hB) (hsqrt_u hu0) (by positivity) (by positivity)
          _ = 2 * Real.log N := by field_simp [hsn.ne']
    rw [Real.norm_eq_abs, abs_of_nonneg (intervalIntegral.integral_nonneg hm1_le fun _ _ => norm_nonneg _),
      abs_of_nonneg (sub_nonneg.mpr hm1_le)] at h1
    have hlen : m₂ - m₁ = Real.sqrt N := by
      unfold m₁ m₂
      have : X * (1 + 1 / Real.sqrt N) - X * (1 - 1 / Real.sqrt N) = 2 * X / Real.sqrt N := by ring
      rw [this, ← hn, div_eq_iff hsn.ne', ← sq, Real.sq_sqrt hNp.le]
    rw [hlen] at h1
    calc ∫ u in m₁..m₂, ‖f₀ A B X u‖ ≤ 2 * Real.log N * Real.sqrt N := h1
      _ = 2 * Real.sqrt N * Real.log N := by ring
      _ ≤ 2 * Real.sqrt N * (Real.log N) ^ 2 :=
          mul_le_mul_of_nonneg_left (by nlinarith [hl1]) (by positivity)
  have hleft : ∫ u in x₀..m₁, ‖f₀ A B X u‖ ≤ 2 * Real.sqrt N * (Real.log N) ^ 2 := by
    rcases hx0_m1.eq_or_lt with heq | hlt
    · rw [heq, intervalIntegral.integral_same]; positivity
    · have hm1_lt : m₁ < X := by unfold m₁; nlinarith [div_pos one_pos hsn]
      have hbd : ∀ u ∈ Set.Icc x₀ m₁, ‖f₀ A B X u‖ ≤ (2 * Real.sqrt N * Real.log N) * (X - u)⁻¹ := by
        intro u hu
        have huX_lt : u < X := hu.2.trans_lt hm1_lt
        have hw0 : 0 < u / X := div_pos (hx0_pos.trans_le hu.1) hXp
        have hw1 : u / X ≠ 1 := (div_lt_one hXp |>.mpr huX_lt).ne
        have hw_lo : 1 / 2 ≤ u / X := by
          rw [le_div_iff₀ hXp]
          calc (1 / 2 : ℝ) * X ≤ X * (1 - η) := by nlinarith
            _ = x₀ := rfl
            _ ≤ u := hu.1
        have hw_hi : u / X ≤ 3 / 2 := (div_le_iff₀ hXp).mpr (by linarith)
        have hlog_lo : (X - u) / (2 * X) ≤ |Real.log (u / X)| := by
          have h1 := (abs_log_bounds hw_lo hw_hi).1
          have h2 : |u / X - 1| = (X - u) / X := by
            rw [abs_of_nonpos (sub_nonpos.mpr (div_le_one hXp |>.mpr huX_lt.le))]
            field_simp [hXp.ne']; ring
          rw [h2] at h1; linarith [show (X - u) / X / 2 = (X - u) / (2 * X) by ring]
        have hZ := Z0_ibp_bound ha hab hBN hw1 hw0
        have hZ' : ‖Z₀ A B (u / X)‖ ≤ 2 * X * Real.log N * (X - u)⁻¹ := by
          refine hZ.trans ?_
          have hp1 : 0 < (X - u) / (2 * X) := div_pos (by linarith) (by positivity)
          calc Real.log N / |Real.log (u / X)| ≤ Real.log N / ((X - u) / (2 * X)) :=
                div_le_div_of_nonneg_left hl0 hp1 hlog_lo
            _ = 2 * X * Real.log N * (X - u)⁻¹ := by field_simp [hXp.ne', (sub_pos.mpr huX_lt).ne']
        unfold f₀
        rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.sqrt_pos.mpr (hx0_pos.trans_le hu.1)), div_eq_mul_inv]
        calc ‖Z₀ A B (u / X)‖ * (Real.sqrt u)⁻¹
            ≤ (2 * X * Real.log N * (X - u)⁻¹) * (2 / Real.sqrt N) :=
              mul_le_mul hZ' (hsqrt_u hu.1) (by positivity) (by positivity)
          _ = (2 * Real.sqrt N * Real.log N) * (X - u)⁻¹ := by
              have : 2 * X = (Real.sqrt N) ^ 2 := by rw [← hn, Real.sq_sqrt hNp.le]
              field_simp [hsn.ne', (sub_pos.mpr huX_lt).ne']
              linarith
      have hc_inv : ContinuousOn (fun u : ℝ => (2 * Real.sqrt N * Real.log N) * (X - u)⁻¹) (Set.uIcc x₀ m₁) := by
        rw [Set.uIcc_of_le hx0_m1]
        exact continuousOn_const.mul ((continuousOn_const.sub (continuousOn_id (s := Set.Icc x₀ m₁))).inv₀
          fun u hu => by dsimp; linarith [hu.2, hm1_lt])
      have hi1 : IntervalIntegrable (fun u => ‖f₀ A B X u‖) volume x₀ m₁ := by
        have hs1 : Set.uIcc x₀ m₁ ⊆ Set.Icc x₀ x₁ := by
          rw [Set.uIcc_of_le hx0_m1]; exact Set.Icc_subset_Icc_right (hm1_le.trans hm2_x1)
        exact (hfc_cont.mono hs1).intervalIntegrable
      have hint_val : ∫ u in x₀..m₁, (X - u)⁻¹ = Real.log (η * Real.sqrt N) := by
        have hder : ∀ u ∈ Set.uIcc x₀ m₁, HasDerivAt (fun t => -Real.log (X - t)) ((X - u)⁻¹) u := fun u hu => by
          rw [Set.uIcc_of_le hx0_m1] at hu
          have hmt : 0 < X - u := by linarith [hu.2, hm1_lt]
          have hd := ((hasDerivAt_id u).const_sub X |>.log hmt.ne').neg
          refine hd.congr_deriv ?_; simp only [id_eq]; field_simp [hmt.ne']
        have hicc : ContinuousOn (fun u => (X - u)⁻¹) (Set.uIcc x₀ m₁) := by
          rw [Set.uIcc_of_le hx0_m1]
          exact (continuousOn_const.sub (continuousOn_id (s := Set.Icc x₀ m₁))).inv₀ fun u hu => by
            dsimp; linarith [hu.2, hm1_lt]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hicc.intervalIntegrable]
        have heq1 : X - x₀ = X * η := by unfold x₀; ring
        have heq2 : X - m₁ = X / Real.sqrt N := by unfold m₁; ring
        rw [heq1, heq2, show -Real.log (X / Real.sqrt N) - -Real.log (X * η) =
          Real.log (X * η) - Real.log (X / Real.sqrt N) by ring,
          ← Real.log_div (mul_pos hXp hη).ne' (div_pos hXp hsn).ne',
          show (X * η) / (X / Real.sqrt N) = η * Real.sqrt N by field_simp [hXp.ne', hsn.ne']]
      have hm := intervalIntegral.integral_mono_on hx0_m1 hi1 hc_inv.intervalIntegrable fun u hu =>
        hbd u hu
      rw [intervalIntegral.integral_const_mul, hint_val] at hm
      have hlog_bd : Real.log (η * Real.sqrt N) ≤ Real.log N :=
        Real.log_le_log (mul_pos hη hsn) (by
          have h1 : η * Real.sqrt N ≤ 1 * Real.sqrt N := mul_le_mul_of_nonneg_right (by linarith) hsn.le
          have h2 : Real.sqrt N ≤ N := Real.sqrt_le_iff.mpr ⟨hNp.le, by
            have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
            nlinarith⟩
          linarith)
      exact hm.trans ((mul_le_mul_of_nonneg_left hlog_bd
        (mul_nonneg (mul_nonneg zero_le_two hsn.le) hl0)).trans_eq (by ring))
  have hright : ∫ u in m₂..x₁, ‖f₀ A B X u‖ ≤ 2 * Real.sqrt N * (Real.log N) ^ 2 := by
    rcases hm2_x1.eq_or_lt with heq | hlt
    · rw [heq, intervalIntegral.integral_same]; positivity
    · have hm2_gt : X < m₂ := by unfold m₂; nlinarith [div_pos one_pos hsn]
      have hbd : ∀ u ∈ Set.Icc m₂ x₁, ‖f₀ A B X u‖ ≤ (2 * Real.sqrt N * Real.log N) * (u - X)⁻¹ := by
        intro u hu
        have huX_gt : X < u := hm2_gt.trans_le hu.1
        have hw0 : 0 < u / X := div_pos (hXp.trans huX_gt) hXp
        have hw1 : u / X ≠ 1 := (one_lt_div hXp |>.mpr huX_gt).ne'
        have hw_lo : 1 / 2 ≤ u / X := (le_div_iff₀ hXp).mpr (by linarith)
        have hw_hi : u / X ≤ 3 / 2 := by
          rw [div_le_iff₀ hXp]
          calc u ≤ x₁ := hu.2
            _ = X * (1 + η) := rfl
            _ ≤ 3 / 2 * X := by nlinarith
        have hlog_lo : (u - X) / (2 * X) ≤ |Real.log (u / X)| := by
          have h1 := (abs_log_bounds hw_lo hw_hi).1
          have h2 : |u / X - 1| = (u - X) / X := by
            rw [abs_of_nonneg (sub_nonneg.mpr (one_le_div hXp |>.mpr huX_gt.le))]
            field_simp [hXp.ne']
          rw [h2] at h1; linarith [show (u - X) / X / 2 = (u - X) / (2 * X) by ring]
        have hZ := Z0_ibp_bound ha hab hBN hw1 hw0
        have hZ' : ‖Z₀ A B (u / X)‖ ≤ 2 * X * Real.log N * (u - X)⁻¹ := by
          have hp1 : 0 < (u - X) / (2 * X) := div_pos (by linarith) (by positivity)
          calc ‖Z₀ A B (u / X)‖ ≤ Real.log N / |Real.log (u / X)| := hZ
            _ ≤ Real.log N / ((u - X) / (2 * X)) := div_le_div_of_nonneg_left hl0 hp1 hlog_lo
            _ = 2 * X * Real.log N * (u - X)⁻¹ := by field_simp [hXp.ne', (sub_pos.mpr huX_gt).ne']
        have hu_ge : x₀ ≤ u := (hx0_m1.trans hm1_le).trans hu.1
        unfold f₀
        rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.sqrt_pos.mpr (hx0_pos.trans_le hu_ge)), div_eq_mul_inv]
        calc ‖Z₀ A B (u / X)‖ * (Real.sqrt u)⁻¹
            ≤ (2 * X * Real.log N * (u - X)⁻¹) * (2 / Real.sqrt N) :=
              mul_le_mul hZ' (hsqrt_u hu_ge) (by positivity) (by positivity)
          _ = (2 * Real.sqrt N * Real.log N) * (u - X)⁻¹ := by
              have : 2 * X = (Real.sqrt N) ^ 2 := by rw [← hn, Real.sq_sqrt hNp.le]
              field_simp [hsn.ne', (sub_pos.mpr huX_gt).ne']
              linarith
      have hc_inv : ContinuousOn (fun u : ℝ => (2 * Real.sqrt N * Real.log N) * (u - X)⁻¹) (Set.uIcc m₂ x₁) := by
        rw [Set.uIcc_of_le hm2_x1]
        exact continuousOn_const.mul (((continuousOn_id (s := Set.Icc m₂ x₁)).sub continuousOn_const).inv₀
          fun u hu => by dsimp; linarith [hu.1, hm2_gt])
      have hi1 : IntervalIntegrable (fun u => ‖f₀ A B X u‖) volume m₂ x₁ := by
        have hs1 : Set.uIcc m₂ x₁ ⊆ Set.Icc x₀ x₁ := by
          rw [Set.uIcc_of_le hm2_x1]; exact Set.Icc_subset_Icc_left (hx0_m1.trans hm1_le)
        exact (hfc_cont.mono hs1).intervalIntegrable
      have hint_val : ∫ u in m₂..x₁, (u - X)⁻¹ = Real.log (η * Real.sqrt N) := by
        have hder : ∀ u ∈ Set.uIcc m₂ x₁, HasDerivAt (fun t => Real.log (t - X)) ((u - X)⁻¹) u := fun u hu => by
          rw [Set.uIcc_of_le hm2_x1] at hu
          have hmt : 0 < u - X := by linarith [hu.1, hm2_gt]
          have hd := ((hasDerivAt_id u).sub_const X).log hmt.ne'
          refine hd.congr_deriv ?_; simp only [id_eq]; ring
        have hicc : ContinuousOn (fun u => (u - X)⁻¹) (Set.uIcc m₂ x₁) := by
          rw [Set.uIcc_of_le hm2_x1]
          exact ((continuousOn_id (s := Set.Icc m₂ x₁)).sub continuousOn_const).inv₀ fun u hu => by
            dsimp; linarith [hu.1, hm2_gt]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hicc.intervalIntegrable]
        have heq1 : x₁ - X = X * η := by unfold x₁; ring
        have heq2 : m₂ - X = X / Real.sqrt N := by unfold m₂; ring
        rw [heq1, heq2, ← Real.log_div (mul_pos hXp hη).ne' (div_pos hXp hsn).ne',
          show (X * η) / (X / Real.sqrt N) = η * Real.sqrt N by field_simp [hXp.ne', hsn.ne']]
      have hm := intervalIntegral.integral_mono_on hm2_x1 hi1 hc_inv.intervalIntegrable fun u hu =>
        hbd u hu
      rw [intervalIntegral.integral_const_mul, hint_val] at hm
      have hlog_bd : Real.log (η * Real.sqrt N) ≤ Real.log N :=
        Real.log_le_log (mul_pos hη hsn) (by
          have h1 : η * Real.sqrt N ≤ 1 * Real.sqrt N := mul_le_mul_of_nonneg_right (by linarith) hsn.le
          have h2 : Real.sqrt N ≤ N := Real.sqrt_le_iff.mpr ⟨hNp.le, by
            have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
            nlinarith⟩
          linarith)
      exact hm.trans ((mul_le_mul_of_nonneg_left hlog_bd
        (mul_nonneg (mul_nonneg zero_le_two hsn.le) hl0)).trans_eq (by ring))
  change ∫ u in x₀..x₁, ‖f₀ A B X u‖ ≤ _
  rw [hsplit]
  linarith [hleft, hmid, hright, show (0 : ℝ) ≤ Real.sqrt N * (Real.log N) ^ 2 by positivity]

lemma norm_add_sq_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h1 : ‖a + b‖ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
  have h2 : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := sq_le_sq' (by linarith [norm_nonneg (a + b)]) h1
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

lemma norm_sub_sq_le (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  simpa [sub_eq_add_neg] using norm_add_sq_le a (-b)

lemma norm_add3_sq_le (a b c : ℂ) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
    (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
  have h2 : ‖a + b + c‖ ^ 2 ≤ (‖a‖ + ‖b‖ + ‖c‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (a + b + c)]) h1
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

lemma f_E_abel {Γ : Finset ℝ} {A B w : ℝ} (hA0 : 0 < A) (hab : A ≤ B)
    (hΓ : ∀ y ∈ Γ, A < y ∧ y ≤ B) :
    Z_c Γ w - Z₀ A B w =
      (errE Γ A B : ℂ) * Complex.exp (Complex.I * ((B * Real.log w : ℝ) : ℂ)) -
        Complex.I * (Real.log w : ℂ) *
          ∫ y in A..B, (errE Γ A y : ℂ) * Complex.exp (Complex.I * ((y * Real.log w : ℝ) : ℂ)) := by
  let θ := Real.log w
  let g (y : ℝ) : ℂ := Complex.exp (Complex.I * ((y * θ : ℝ) : ℂ))
  let g' (y : ℝ) : ℂ := Complex.I * (θ : ℂ) * g y
  have hg : ∀ y ∈ Set.uIcc A B, HasDerivAt g (g' y) y := fun y _ => by
    have hd := (((hasDerivAt_id y).mul_const θ).ofReal_comp.const_mul Complex.I).cexp
    refine hd.congr_deriv ?_; simp only [id_eq, g', g]; push_cast; ring
  have hg' : ContinuousOn g' (Set.uIcc A B) :=
    (continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul
      (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const))))).continuousOn
  have ha := abel_sum_eq hA0 hab hΓ hg hg'
  have hZ : (∑ y ∈ Γ, (znM y : ℂ) * g y) - ∫ t in A..B, g t * (znD t : ℂ) = Z_c Γ w - Z₀ A B w := by
    unfold Z_c Z₀ g θ
    congr 1
    refine intervalIntegral.integral_congr fun t _ => mul_comm _ _
  have hmul : ∫ t in A..B, (errE Γ A t : ℂ) * g' t =
      Complex.I * (θ : ℂ) * ∫ t in A..B, (errE Γ A t : ℂ) * g t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by simp only [g']; ring
  rw [← hZ, ha, hmul]

lemma W_E_eq {Γ : Finset ℝ} {A B X a b : ℝ} (hA0 : 0 < A) (hab : A ≤ B) (hX : 0 < X)
    (ha0 : 0 < a) (hab' : a ≤ b) (hΓ : ∀ y ∈ Γ, A < y ∧ y ≤ B) :
    ∫ v in a..b, f_E Γ A B X v =
      (Real.sqrt a : ℂ) * D_E Γ A B (a / X) - (Real.sqrt b : ℂ) * D_E Γ A B (b / X) := by
  have hb0 : 0 < b := ha0.trans_le hab'
  have hlog_c : ContinuousOn (fun v : ℝ => Real.log (v / X)) (Set.Icc a b) :=
    continuousOn_id.div_const X |>.log fun v hv => div_ne_zero (ha0.trans_le hv.1).ne' hX.ne'
  have hfc_cont (y : ℝ) : ContinuousOn (fc_term X y) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab']
    refine ContinuousOn.mul ?_ (Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul hlog_c))))
    exact ((Complex.continuous_ofReal.comp_continuousOn Real.continuous_sqrt.continuousOn).inv₀ fun v hv => by
      dsimp; exact_mod_cast (Real.sqrt_pos.mpr (ha0.trans_le hv.1)).ne').neg
  have hanti {y : ℝ} (hy0 : 0 < y) : ∫ v in a..b, fc_term X y v =
      (Real.sqrt a : ℂ) * Complex.exp (Complex.I * ((y * Real.log (a / X) : ℝ) : ℂ)) /
          ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) -
        (Real.sqrt b : ℂ) * Complex.exp (Complex.I * ((y * Real.log (b / X) : ℝ) : ℂ)) /
          ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -((Real.sqrt t : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((y * Real.log (t / X) : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))
      (fun v hv => by
        rw [Set.uIcc_of_le hab'] at hv
        exact hasDerivAt_fc_anti hX (ha0.trans_le hv.1) hy0) (hfc_cont y).intervalIntegrable
    rw [h1]; ring
  have hWc : ∫ v in a..b, f_c Γ X v =
      (Real.sqrt a : ℂ) * (∑ y ∈ Γ, (znM y : ℂ) *
        (Complex.exp (Complex.I * ((y * Real.log (a / X) : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))) -
      (Real.sqrt b : ℂ) * (∑ y ∈ Γ, (znM y : ℂ) *
        (Complex.exp (Complex.I * ((y * Real.log (b / X) : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))) := by
    have heq : (fun v => f_c Γ X v) = fun v => ∑ y ∈ Γ, (znM y : ℂ) * fc_term X y v := by
      ext v; exact fc_eq_sum Γ X v
    rw [heq, intervalIntegral.integral_finsetSum]
    · have hsum_c : (∑ y ∈ Γ, (∫ v in a..b, (znM y : ℂ) * fc_term X y v)) =
          ∑ y ∈ Γ, (znM y : ℂ) *
            ((Real.sqrt a : ℂ) * Complex.exp (Complex.I * ((y * Real.log (a / X) : ℝ) : ℂ)) /
                ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) -
              (Real.sqrt b : ℂ) * Complex.exp (Complex.I * ((y * Real.log (b / X) : ℝ) : ℂ)) /
                ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        rw [intervalIntegral.integral_const_mul, hanti (hA0.trans (hΓ y hy).1)]
      rw [hsum_c]
      have hsub : ∀ y ∈ Γ, (znM y : ℂ) *
          ((Real.sqrt a : ℂ) * Complex.exp (Complex.I * ((y * Real.log (a / X) : ℝ) : ℂ)) /
              ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) -
            (Real.sqrt b : ℂ) * Complex.exp (Complex.I * ((y * Real.log (b / X) : ℝ) : ℂ)) /
              ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)) =
          (Real.sqrt a : ℂ) * ((znM y : ℂ) *
            (Complex.exp (Complex.I * ((y * Real.log (a / X) : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))) -
          (Real.sqrt b : ℂ) * ((znM y : ℂ) *
            (Complex.exp (Complex.I * ((y * Real.log (b / X) : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))) := by
        intro y _; ring
      rw [Finset.sum_congr rfl hsub, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    · exact fun y _ => (continuousOn_const.mul (hfc_cont y)).intervalIntegrable
  have hW0 : ∫ v in a..b, f₀ A B X v =
      (Real.sqrt a : ℂ) * (∫ y in A..B, (znD y : ℂ) *
        (Complex.exp (Complex.I * ((y * Real.log (a / X) : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))) -
      (Real.sqrt b : ℂ) * (∫ y in A..B, (znD y : ℂ) *
        (Complex.exp (Complex.I * ((y * Real.log (b / X) : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))) := by
    have hf0_eq : ∀ v, f₀ A B X v = ∫ y in A..B, (znD y : ℂ) * fc_term X y v := fun v => by
      unfold f₀ Z₀ fc_term
      rw [neg_div, div_eq_mul_inv, ← intervalIntegral.integral_mul_const,
        ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ => by ring
    simp_rw [hf0_eq]
    have hD_c : ContinuousOn znD (Set.Icc A B) := znD_continuousOn hA0 hab
    have hc_prod : ContinuousOn (Function.uncurry fun v y : ℝ => (znD y : ℂ) * fc_term X y v)
        (Set.Icc a b ×ˢ Set.Icc A B) := by
      have h1 : ContinuousOn (fun p : ℝ × ℝ => (znD p.2 : ℂ)) (Set.Icc a b ×ˢ Set.Icc A B) :=
        Complex.continuous_ofReal.comp_continuousOn (hD_c.comp (continuousOn_snd (s := Set.Icc a b ×ˢ Set.Icc A B)) fun _ hp => hp.2)
      have h2 : ContinuousOn (fun p : ℝ × ℝ => -((Real.sqrt p.1 : ℝ) : ℂ)⁻¹) (Set.Icc a b ×ˢ Set.Icc A B) :=
        ((Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.continuousOn.comp
          (continuousOn_fst (s := Set.Icc a b ×ˢ Set.Icc A B)) fun _ hp => hp.1)).inv₀ fun p hp => by
          dsimp; exact_mod_cast (Real.sqrt_pos.mpr (ha0.trans_le hp.1.1)).ne').neg
      have h3 : ContinuousOn (fun p : ℝ × ℝ => Real.log (p.1 / X)) (Set.Icc a b ×ˢ Set.Icc A B) :=
        (continuousOn_fst (s := Set.Icc a b ×ˢ Set.Icc A B)).div_const X |>.log fun p hp =>
          div_ne_zero (ha0.trans_le hp.1.1).ne' hX.ne'
      have h4 : ContinuousOn (fun p : ℝ × ℝ =>
          Complex.exp (Complex.I * ((p.2 * Real.log (p.1 / X) : ℝ) : ℂ))) (Set.Icc a b ×ˢ Set.Icc A B) :=
        Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
          (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_snd (s := Set.Icc a b ×ˢ Set.Icc A B)).mul h3)))
      exact h1.mul (h2.mul h4)
    rw [interval_swap_cont hab' hab _ hc_prod]
    have hi_g (c : ℝ) : IntervalIntegrable (fun y => (Real.sqrt c : ℂ) * ((znD y : ℂ) *
        (Complex.exp (Complex.I * ((y * Real.log (c / X) : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))))
        volume A B := by
      have hc_on : ContinuousOn (fun y => (Real.sqrt c : ℂ) * ((znD y : ℂ) *
          (Complex.exp (Complex.I * ((y * Real.log (c / X) : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))))
          (Set.Icc A B) :=
        continuousOn_const.mul ((Complex.continuous_ofReal.comp_continuousOn hD_c).mul
          ((Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
            (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id (s := Set.Icc A B)).mul continuousOn_const)))).div
            (continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn
              (continuousOn_id (s := Set.Icc A B))).mul continuousOn_const))
            fun y hy => by intro h; have hi := congrArg Complex.im h; simp at hi; linarith [hA0.trans_le hy.1]))
      rw [← Set.uIcc_of_le hab] at hc_on
      exact hc_on.intervalIntegrable
    have hc_eq : (∫ y in A..B, ∫ v in a..b, (znD y : ℂ) * fc_term X y v) =
        ∫ y in A..B, ((Real.sqrt a : ℂ) * ((znD y : ℂ) *
          (Complex.exp (Complex.I * ((y * Real.log (a / X) : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))) -
        (Real.sqrt b : ℂ) * ((znD y : ℂ) *
          (Complex.exp (Complex.I * ((y * Real.log (b / X) : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)))) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hab] at hy
      rw [intervalIntegral.integral_const_mul, hanti (hA0.trans_le hy.1)]; ring
    rw [hc_eq, intervalIntegral.integral_sub (hi_g a) (hi_g b),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hfc_i : IntervalIntegrable (f_c Γ X) volume a b := by
    have h1 : ContinuousOn (f_c Γ X) (Set.Icc a b) := f_c_continuousOn hX ha0
    rw [← Set.uIcc_of_le hab'] at h1; exact h1.intervalIntegrable
  have hf0_i : IntervalIntegrable (f₀ A B X) volume a b := by
    have h1 : ContinuousOn (f₀ A B X) (Set.Icc a b) := f₀_continuousOn hA0 hab hX ha0
    rw [← Set.uIcc_of_le hab'] at h1; exact h1.intervalIntegrable
  change ∫ v in a..b, (f_c Γ X v - f₀ A B X v) = _
  rw [intervalIntegral.integral_sub hfc_i hf0_i, hWc, hW0]
  unfold D_E; ring

lemma errE_bounded (Γ : Finset ℝ) {A B : ℝ} (hA0 : 0 < A) (_hab : A ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ Set.Icc A B, |errE Γ A y| ≤ M := by
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc A B)
    (f := znMain) fun t ht => (hasDerivAt_znMain (hA0.trans_le ht.1)).continuousAt.continuousWithinAt
  refine ⟨(∑ z ∈ Γ, (znM z : ℝ)) + max M0 0 + |znMain A|, by positivity, fun y hy => ?_⟩
  unfold errE
  have h1 : 0 ≤ ∑ z ∈ Γ.filter (· ≤ y), (znM z : ℝ) := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h2 : ∑ z ∈ Γ.filter (· ≤ y), (znM z : ℝ) ≤ ∑ z ∈ Γ, (znM z : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  have h3 : |znMain y| ≤ max M0 0 := (hM0 y hy).trans (le_max_left _ _)
  calc |∑ z ∈ Γ.filter (· ≤ y), (znM z : ℝ) - (znMain y - znMain A)|
      ≤ |∑ z ∈ Γ.filter (· ≤ y), (znM z : ℝ)| + |znMain y - znMain A| := abs_sub _ _
    _ ≤ (∑ z ∈ Γ, (znM z : ℝ)) + (|znMain y| + |znMain A|) :=
        (add_le_add (by rw [abs_of_nonneg h1]; exact h2) (abs_sub _ _))
    _ ≤ (∑ z ∈ Γ, (znM z : ℝ)) + max M0 0 + |znMain A| := by linarith

lemma D_E_abel {Γ : Finset ℝ} {A B w : ℝ} (hA0 : 0 < A) (hab : A ≤ B)
    (hΓ : ∀ y ∈ Γ, A < y ∧ y ≤ B) :
    D_E Γ A B w =
      (errE Γ A B : ℂ) * (Complex.exp (Complex.I * ((B * Real.log w : ℝ) : ℂ)) /
          ((1 / 2 : ℂ) + (B : ℂ) * Complex.I)) -
        Complex.I * (Real.log w : ℂ) *
          (∫ y in A..B, (errE Γ A y : ℂ) *
            (Complex.exp (Complex.I * ((y * Real.log w : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))) +
        Complex.I *
          (∫ y in A..B, (errE Γ A y : ℂ) *
            (Complex.exp (Complex.I * ((y * Real.log w : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) ^ 2)) := by
  let θ := Real.log w
  let den (y : ℝ) : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I
  let g (y : ℝ) : ℂ := Complex.exp (Complex.I * ((y * θ : ℝ) : ℂ)) / den y
  let g' (y : ℝ) : ℂ :=
    Complex.I * (θ : ℂ) * (Complex.exp (Complex.I * ((y * θ : ℝ) : ℂ)) / den y) -
      Complex.I * (Complex.exp (Complex.I * ((y * θ : ℝ) : ℂ)) / (den y) ^ 2)
  have hden_ne {y : ℝ} (hy : y ∈ Set.uIcc A B) : den y ≠ 0 := by
    rw [Set.uIcc_of_le hab] at hy
    intro h; have hi := congrArg Complex.im h; simp [den] at hi; linarith [hA0.trans_le hy.1]
  have hg : ∀ y ∈ Set.uIcc A B, HasDerivAt g (g' y) y := fun y hy => by
    have hd_exp : HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * ((t * θ : ℝ) : ℂ)))
        (Complex.exp (Complex.I * ((y * θ : ℝ) : ℂ)) * (Complex.I * (θ : ℂ))) y := by
      have := (((hasDerivAt_id y).mul_const θ).ofReal_comp.const_mul Complex.I).cexp
      refine this.congr_deriv ?_; simp only [id_eq]; push_cast; ring
    have hd_den : HasDerivAt den Complex.I y := by
      have := ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).const_add (1 / 2 : ℂ)
      refine this.congr_deriv ?_; push_cast; ring
    have hd := hd_exp.div hd_den (hden_ne hy)
    refine hd.congr_deriv ?_
    have hne := hden_ne hy
    simp only [g']
    field_simp [hne]
  have hg' : ContinuousOn g' (Set.uIcc A B) := by
    rw [Set.uIcc_of_le hab]
    have hdc : ContinuousOn den (Set.Icc A B) :=
      continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_id (s := Set.Icc A B))).mul
        continuousOn_const)
    have hec : ContinuousOn (fun y : ℝ => Complex.exp (Complex.I * ((y * θ : ℝ) : ℂ))) (Set.Icc A B) :=
      Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
        (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id (s := Set.Icc A B)).mul continuousOn_const)))
    have hd0 : ∀ y ∈ Set.Icc A B, den y ≠ 0 := fun y hy => hden_ne (by rwa [Set.uIcc_of_le hab])
    exact (continuousOn_const.mul (hec.div hdc hd0)).sub
      (continuousOn_const.mul (hec.div (hdc.pow 2) fun y hy => pow_ne_zero 2 (hd0 y hy)))
  have ha := abel_sum_eq hA0 hab hΓ hg hg'
  have hD : (∑ y ∈ Γ, (znM y : ℂ) * g y) - ∫ t in A..B, g t * (znD t : ℂ) = D_E Γ A B w := by
    unfold D_E g den θ
    congr 1
    refine intervalIntegral.integral_congr fun t _ => mul_comm _ _
  have hmeas := Complex.continuous_ofReal.comp_aestronglyMeasurable
    (errE_aestronglyMeasurable Γ (B := B) hA0)
  obtain ⟨M, hM0, hME⟩ := errE_bounded Γ hA0 hab
  have hdc : ContinuousOn den (Set.Icc A B) :=
    continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_id (s := Set.Icc A B))).mul
      continuousOn_const)
  have hec : ContinuousOn (fun y : ℝ => Complex.exp (Complex.I * ((y * θ : ℝ) : ℂ))) (Set.Icc A B) :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id (s := Set.Icc A B)).mul continuousOn_const)))
  have hd0 : ∀ y ∈ Set.Icc A B, den y ≠ 0 := fun y hy => hden_ne (by rwa [Set.uIcc_of_le hab])
  have hden_ge {y : ℝ} (hy : y ∈ Set.Icc A B) : A ≤ ‖den y‖ := by
    have hy0 : 0 < y := hA0.trans_le hy.1
    have him : (den y).im = y := by simp [den]
    calc A ≤ y := hy.1
      _ = |(den y).im| := by rw [him, abs_of_pos hy0]
      _ ≤ ‖den y‖ := Complex.abs_im_le_norm _
  have hi_base1 : IntervalIntegrable (fun y => (errE Γ A y : ℂ) *
      (Complex.exp (Complex.I * ((y * θ : ℝ) : ℂ)) / den y)) volume A B := by
    refine intervalIntegrable_of_bound hab
      (hmeas.mul ((hec.div hdc hd0).mono Set.Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc))
      (M := M / A) fun y hy => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div,
      mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
    exact (mul_le_mul (hME y hy) (div_le_div_of_nonneg_left zero_le_one hA0 (hden_ge hy))
      (by positivity) hM0).trans_eq (by ring)
  have hi_base2 : IntervalIntegrable (fun y => (errE Γ A y : ℂ) *
      (Complex.exp (Complex.I * ((y * θ : ℝ) : ℂ)) / (den y) ^ 2)) volume A B := by
    refine intervalIntegrable_of_bound hab
      (hmeas.mul ((hec.div (hdc.pow 2) fun y hy => pow_ne_zero 2 (hd0 y hy)).mono
        Set.Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc))
      (M := M / A ^ 2) fun y hy => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_pow,
      mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
    have hsq : A ^ 2 ≤ ‖den y‖ ^ 2 := sq_le_sq' (by linarith [hden_ge hy]) (hden_ge hy)
    exact (mul_le_mul (hME y hy) (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hA0) hsq)
      (by positivity) hM0).trans_eq (by ring)
  have heq_g' : (fun y => (errE Γ A y : ℂ) * g' y) = fun y =>
      Complex.I * (θ : ℂ) * ((errE Γ A y : ℂ) * (Complex.exp (Complex.I * ((y * θ : ℝ) : ℂ)) / den y)) -
      Complex.I * ((errE Γ A y : ℂ) * (Complex.exp (Complex.I * ((y * θ : ℝ) : ℂ)) / (den y) ^ 2)) := by
    ext y; simp only [g']; ring
  rw [← hD, ha, heq_g', intervalIntegral.integral_sub (hi_base1.const_mul _) (hi_base2.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  simp only [g, den, θ]
  ring


end TriangleLogSavingN04cV2
