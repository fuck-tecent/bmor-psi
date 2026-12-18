import Conjectures.TriangleLogSaving.N04cV2.Sec4A

open Finset
noncomputable section
open Filter MeasureTheory TriangleLogSavingN04cV2
namespace TriangleLogSavingN04cV2

lemma D_E_pointwise_bound (Z : znZ) (rh : RiemannHypothesis)
    {Γ : Finset ℝ} {A B w η : ℝ} {N : ℕ}
    (hN16 : 16 ≤ N) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hw_lo : 1 - η ≤ w) (hw_hi : w ≤ 1 + η)
    (ha : 100 ≤ A) (hab : A ≤ B) (hB : B ≤ Real.sqrt N)
    (hΓ : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < znM y) :
    ‖D_E Γ A B w‖ ≤ 60 * Real.log N / A + 60 * η * (Real.log N) ^ 2 := by
  have hNp : (0 : ℝ) < N := by positivity
  have hA0 : 0 < A := by linarith
  have hB0 : 0 < B := by linarith
  have hBN : B ≤ N := hB.trans (Real.sqrt_le_iff.mpr ⟨hNp.le, by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    nlinarith⟩)
  have hl1 : 1 ≤ Real.log N := by
    have : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    simpa [Real.log_exp] using Real.log_le_log (by positivity) (this.trans (by exact_mod_cast (by omega : 3 ≤ N)))
  have hl0 : 0 ≤ Real.log N := by linarith
  have hME := errE_bound Z rh (by linarith) hBN hΓ
  have hden_ge {y : ℝ} (hy : A ≤ y) : y ≤ ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ := by
    have hy0 : 0 < y := hA0.trans_le hy
    have him : (((1 / 2 : ℂ) + (y : ℂ) * Complex.I).im) = y := by simp
    calc y = |((1 / 2 : ℂ) + (y : ℂ) * Complex.I).im| := by rw [him, abs_of_pos hy0]
      _ ≤ ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
  have hden_ne {y : ℝ} (hy : A ≤ y) : (1 / 2 : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
    intro h; have := hden_ge hy; rw [h, norm_zero] at this; linarith [hA0.trans_le hy]
  have hT1 : ‖(errE Γ A B : ℂ) * (Complex.exp (Complex.I * ((B * Real.log w : ℝ) : ℂ)) /
      ((1 / 2 : ℂ) + (B : ℂ) * Complex.I))‖ ≤ 30 * Real.log N / A := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div,
      mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
    exact mul_le_mul (hME B ⟨hab, le_rfl⟩)
      (div_le_div_of_nonneg_left zero_le_one hA0 (hab.trans (hden_ge hab)))
      (by positivity) (by positivity) |>.trans_eq (by ring)
  have hlogw : |Real.log w| ≤ 2 * η := by
    have hw1 : 1 / 2 ≤ w := by linarith
    have hw2 : w ≤ 3 / 2 := by linarith
    have hw_sub : |w - 1| ≤ η := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith [(abs_log_bounds hw1 hw2).2]
  have hmeas := Complex.continuous_ofReal.comp_aestronglyMeasurable (errE_aestronglyMeasurable Γ (B := B) hA0)
  have hdc : ContinuousOn (fun y : ℝ => (1 / 2 : ℂ) + (y : ℂ) * Complex.I) (Set.Icc A B) :=
    continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_id (s := Set.Icc A B))).mul
      continuousOn_const)
  have hec : ContinuousOn (fun y : ℝ => Complex.exp (Complex.I * ((y * Real.log w : ℝ) : ℂ))) (Set.Icc A B) :=
    Complex.continuous_exp.comp_continuousOn (continuousOn_const.mul
      (Complex.continuous_ofReal.comp_continuousOn ((continuousOn_id (s := Set.Icc A B)).mul continuousOn_const)))
  have hT2 : ‖Complex.I * (Real.log w : ℂ) * ∫ y in A..B, (errE Γ A y : ℂ) *
      (Complex.exp (Complex.I * ((y * Real.log w : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))‖ ≤
      60 * η * (Real.log N) ^ 2 := by
    have hi_lhs : IntervalIntegrable (fun y => ‖(errE Γ A y : ℂ) *
        (Complex.exp (Complex.I * ((y * Real.log w : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))‖)
        volume A B :=
      (intervalIntegrable_of_bound hab
        (hmeas.mul ((hec.div hdc fun y hy => hden_ne hy.1).mono
          Set.Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc))
        (M := 30 * Real.log N / A) fun y hy => by
          rw [Pi.mul_apply, Pi.div_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div,
            mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
          exact (mul_le_mul (hME y hy) (div_le_div_of_nonneg_left zero_le_one hA0 (hy.1.trans (hden_ge hy.1)))
            (by positivity) (by positivity)).trans_eq (by ring)).norm
    have hcont_inv : ContinuousOn (fun y : ℝ => y⁻¹) (Set.uIcc A B) := by
      rw [Set.uIcc_of_le hab]
      exact (continuousOn_id (s := Set.Icc A B)).inv₀ fun y hy => (hA0.trans_le hy.1).ne'
    have hlog_int : ∫ y in A..B, y⁻¹ = Real.log (B / A) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.log) (f' := fun y => y⁻¹)
        (fun y hy => by rw [Set.uIcc_of_le hab] at hy; exact Real.hasDerivAt_log (hA0.trans_le hy.1).ne')
        hcont_inv.intervalIntegrable, Real.log_div hB0.ne' hA0.ne']
    have hint : ‖∫ y in A..B, (errE Γ A y : ℂ) *
        (Complex.exp (Complex.I * ((y * Real.log w : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I))‖ ≤
        30 * (Real.log N) ^ 2 := by
      have hm := (intervalIntegral.norm_integral_le_integral_norm hab).trans
        (intervalIntegral.integral_mono_on hab hi_lhs (hcont_inv.const_mul (30 * Real.log N)).intervalIntegrable
          fun y hy => by
            have hy0 : 0 < y := hA0.trans_le hy.1
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div,
              mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
            exact mul_le_mul (hME y hy) (div_le_div_of_nonneg_left zero_le_one hy0 (hden_ge hy.1))
              (by positivity) (by positivity) |>.trans_eq (by ring))
      rw [intervalIntegral.integral_const_mul, hlog_int] at hm
      have hlogBA : Real.log (B / A) ≤ Real.log N :=
        Real.log_le_log (div_pos hB0 hA0) ((div_le_self hB0.le (by linarith)).trans hBN)
      exact hm.trans ((mul_le_mul_of_nonneg_left hlogBA (by positivity)).trans_eq (by ring))
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |Real.log w| * ‖∫ y in A..B, _‖ ≤ (2 * η) * (30 * (Real.log N) ^ 2) :=
          mul_le_mul hlogw hint (norm_nonneg _) (by positivity)
      _ = 60 * η * (Real.log N) ^ 2 := by ring
  have hT3 : ‖Complex.I * ∫ y in A..B, (errE Γ A y : ℂ) *
      (Complex.exp (Complex.I * ((y * Real.log w : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) ^ 2)‖ ≤
      30 * Real.log N / A := by
    have hi_lhs : IntervalIntegrable (fun y => ‖(errE Γ A y : ℂ) *
        (Complex.exp (Complex.I * ((y * Real.log w : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) ^ 2)‖)
        volume A B :=
      (intervalIntegrable_of_bound hab
        (hmeas.mul ((hec.div (hdc.pow 2) fun y hy => pow_ne_zero 2 (hden_ne hy.1)).mono
          Set.Ioc_subset_Icc_self |>.aestronglyMeasurable measurableSet_Ioc))
        (M := 30 * Real.log N / A ^ 2) fun y hy => by
          rw [Pi.mul_apply, Pi.div_apply, Pi.pow_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_pow,
            mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
          have hsq : A ^ 2 ≤ ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 :=
            sq_le_sq' (by linarith [hy.1.trans (hden_ge hy.1)]) (hy.1.trans (hden_ge hy.1))
          exact (mul_le_mul (hME y hy) (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hA0) hsq)
            (by positivity) (by positivity)).trans_eq (by ring)).norm
    have hcont_inv2 : ContinuousOn (fun y : ℝ => (y ^ 2)⁻¹) (Set.uIcc A B) := by
      rw [Set.uIcc_of_le hab]
      exact ((continuousOn_id (s := Set.Icc A B)).pow 2).inv₀ fun y hy =>
        by dsimp; exact pow_ne_zero 2 (hA0.trans_le hy.1).ne'
    have hinv2_int : ∫ y in A..B, (y ^ 2)⁻¹ = A⁻¹ - B⁻¹ := by
      have hder : ∀ y ∈ Set.uIcc A B, HasDerivAt (fun t : ℝ => -t⁻¹) ((y ^ 2)⁻¹) y := fun y hy => by
        rw [Set.uIcc_of_le hab] at hy
        exact ((hasDerivAt_inv (hA0.trans_le hy.1).ne').neg).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont_inv2.intervalIntegrable]
      ring
    have hm := (intervalIntegral.norm_integral_le_integral_norm hab).trans
      (intervalIntegral.integral_mono_on hab hi_lhs (hcont_inv2.const_mul (30 * Real.log N)).intervalIntegrable
        fun y hy => by
          have hy0 : 0 < y := hA0.trans_le hy.1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_pow,
            mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
          have hsq : y ^ 2 ≤ ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 :=
            sq_le_sq' (by linarith [hden_ge hy.1]) (hden_ge hy.1)
          exact (mul_le_mul (hME y hy) (div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hy0) hsq)
            (by positivity) (by positivity)).trans_eq (by ring))
    rw [intervalIntegral.integral_const_mul, hinv2_int] at hm
    rw [norm_mul, Complex.norm_I, one_mul]
    have hsub_le : A⁻¹ - B⁻¹ ≤ A⁻¹ := by linarith [inv_pos.mpr hB0]
    exact hm.trans ((mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans_eq (by ring))
  rw [D_E_abel hA0 hab fun y hy => ⟨((hΓ y).mp hy).1, ((hΓ y).mp hy).2.1⟩]
  have htri := (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hT1 hT2)) hT3)
  exact htri.trans_eq (by ring)

lemma I_tri_f0_fE_bound (Z : znZ) (rh : RiemannHypothesis)
    {Γ : Finset ℝ} {A B X η : ℝ} {N : ℕ}
    (hN16 : 16 ≤ N) (hn : (N : ℝ) = 2 * X) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hNη : 1 / Real.sqrt N ≤ η) (ha : 100 ≤ A) (hab : A ≤ B) (hB : B ≤ Real.sqrt N)
    (hΓ : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < znM y) :
    ‖I_tri (X * (1 - η)) (X * (1 + η)) N (f₀ A B X) (f_E Γ A B X)‖ ≤
      960 * (N : ℝ) * (Real.log N) ^ 3 / A + 960 * (N : ℝ) * η * (Real.log N) ^ 4 := by
  have hNp : (0 : ℝ) < N := by positivity
  have hNp : (0 : ℝ) < N := by positivity
  have hXp : 0 < X := by linarith
  have hsn : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNp
  have hA0 : 0 < A := by linarith
  let x₀ := X * (1 - η)
  let x₁ := X * (1 + η)
  have hx0_pos : 0 < x₀ := by unfold x₀; nlinarith
  have hx01 : x₀ ≤ x₁ := by unfold x₀ x₁; nlinarith
  have hΓ' : ∀ y ∈ Γ, A < y ∧ y ≤ B := fun y hy => ⟨((hΓ y).mp hy).1, ((hΓ y).mp hy).2.1⟩
  have hDE_x0 := D_E_pointwise_bound Z rh hN16 hη hη4
    (show 1 - η ≤ x₀ / X by unfold x₀; rw [mul_div_cancel_left₀ _ hXp.ne'])
    (show x₀ / X ≤ 1 + η by unfold x₀; rw [mul_div_cancel_left₀ _ hXp.ne']; linarith)
    ha hab hB hΓ
  let D_bd := 60 * Real.log N / A + 60 * η * (Real.log N) ^ 2
  have hW_bd (u : ℝ) (hu : u ∈ Set.Icc x₀ x₁) :
      ‖∫ v in x₀..(N - u), f_E Γ A B X v‖ ≤ 2 * Real.sqrt N * D_bd := by
    have hnu1 : x₀ ≤ (N : ℝ) - u := by unfold x₀ x₁ at *; linarith [hu.2]
    have hnu2 : (N : ℝ) - u ≤ x₁ := by unfold x₀ x₁ at *; linarith [hu.1]
    have hweq := W_E_eq hA0 hab hXp hx0_pos hnu1 hΓ'
    have hDE_nu := D_E_pointwise_bound Z rh hN16 hη hη4
      (show 1 - η ≤ ((N : ℝ) - u) / X by
        rw [le_div_iff₀ hXp]; unfold x₀ at hnu1; linarith)
      (show ((N : ℝ) - u) / X ≤ 1 + η by
        rw [div_le_iff₀ hXp]; unfold x₁ at hnu2; linarith)
      ha hab hB hΓ
    have hx0N : Real.sqrt x₀ ≤ Real.sqrt N := Real.sqrt_le_sqrt (by unfold x₀; nlinarith)
    have hnuN : Real.sqrt ((N : ℝ) - u) ≤ Real.sqrt N :=
      Real.sqrt_le_sqrt (by unfold x₀ at *; linarith [hu.1])
    rw [hweq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 := mul_le_mul hx0N hDE_x0 (norm_nonneg _) (Real.sqrt_nonneg _)
    have h2 := mul_le_mul hnuN hDE_nu (norm_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have hfc_c : ContinuousOn (f_c Γ X) (Set.Icc x₀ x₁) := f_c_continuousOn hXp hx0_pos
  have hf0_c : ContinuousOn (f₀ A B X) (Set.Icc x₀ x₁) := f₀_continuousOn hA0 hab hXp hx0_pos
  have hfE_c : ContinuousOn (f_E Γ A B X) (Set.Icc x₀ x₁) := hfc_c.sub hf0_c
  have hW_c : ContinuousOn (fun u => ∫ v in x₀..(N - u), f_E Γ A B X v) (Set.Icc x₀ x₁) := by
    have hc_rhs : ContinuousOn (fun u => (Real.sqrt x₀ : ℂ) * D_E Γ A B (x₀ / X) -
        (Real.sqrt ((N : ℝ) - u) : ℂ) * D_E Γ A B (((N : ℝ) - u) / X)) (Set.Icc x₀ x₁) := by
      refine continuousOn_const.sub ((Complex.continuous_ofReal.comp_continuousOn
        (Real.continuous_sqrt.continuousOn.comp (continuousOn_const.sub continuousOn_id)
          fun _ _ => Set.mem_univ _)).mul ?_)
      have hDE_c := D_E_continuousOn (Γ := Γ) hA0 hab (a := x₀ / X) (b := x₁ / X) (div_pos hx0_pos hXp)
      exact hDE_c.comp ((continuousOn_const.sub continuousOn_id).div_const X) fun u hu =>
        ⟨div_le_div_of_nonneg_right (by unfold x₀ x₁ at *; linarith [hu.2]) hXp.le,
         div_le_div_of_nonneg_right (by unfold x₀ x₁ at *; linarith [hu.1]) hXp.le⟩
    exact hc_rhs.congr fun u hu => by
      exact W_E_eq hA0 hab hXp hx0_pos (by unfold x₀ x₁ at *; linarith [hu.2]) hΓ'
  have hi_prod : IntervalIntegrable (fun u => ‖f₀ A B X u * ∫ v in x₀..(N - u), f_E Γ A B X v‖) volume x₀ x₁ := by
    rw [← Set.uIcc_of_le hx01] at hf0_c hW_c
    exact ((hf0_c.mul hW_c).norm).intervalIntegrable
  have hi_f0 : IntervalIntegrable (fun u => ‖f₀ A B X u‖ * (2 * Real.sqrt N * D_bd)) volume x₀ x₁ := by
    rw [← Set.uIcc_of_le hx01] at hf0_c
    exact (hf0_c.norm.mul_const _).intervalIntegrable
  have h1 := (intervalIntegral.norm_integral_le_integral_norm hx01).trans
    (intervalIntegral.integral_mono_on hx01 hi_prod hi_f0 fun u hu => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hW_bd u hu) (norm_nonneg _))
  rw [intervalIntegral.integral_mul_const] at h1
  have hL1 := f0_L1_bound hN16 hn hη hη4 hNη ha hab hB
  have hprod : (8 * Real.sqrt N * (Real.log N) ^ 2) * (2 * Real.sqrt N * D_bd) =
      960 * (N : ℝ) * (Real.log N) ^ 3 / A + 960 * (N : ℝ) * η * (Real.log N) ^ 4 := by
    unfold D_bd
    have hnsq : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt hNp.le
    calc (8 * Real.sqrt N * (Real.log N) ^ 2) * (2 * Real.sqrt N * (60 * Real.log N / A + 60 * η * (Real.log N) ^ 2))
        = 16 * (Real.sqrt N) ^ 2 * (Real.log N) ^ 2 * (60 * Real.log N / A + 60 * η * (Real.log N) ^ 2) := by ring
      _ = 16 * (N : ℝ) * (Real.log N) ^ 2 * (60 * Real.log N / A + 60 * η * (Real.log N) ^ 2) := by rw [hnsq]
      _ = _ := by ring
  change ‖∫ u in x₀..x₁, f₀ A B X u * ∫ v in x₀..(N - u), f_E Γ A B X v‖ ≤ _
  exact h1.trans ((mul_le_mul_of_nonneg_right hL1 (by
    have : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
    unfold D_bd; positivity)).trans_eq hprod)

lemma f_E_L2_bound (Z : znZ) (rh : RiemannHypothesis)
    {Γ : Finset ℝ} {A B X η : ℝ} {N : ℕ}
    (hN16 : 16 ≤ N) (hn : (N : ℝ) = 2 * X) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (ha : 100 ≤ A) (hab : A ≤ B) (hB : B ≤ Real.sqrt N)
    (hΓ : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < znM y) :
    ∫ u in (X * (1 - η))..(X * (1 + η)), ‖f_E Γ A B X u‖ ^ 2 ≤
      7200 * η * (Real.log N) ^ 2 + 500000 * η ^ 2 * Real.sqrt N * (Real.log N) ^ 2 := by
  have hNp : (0 : ℝ) < N := by positivity
  have hNp : (0 : ℝ) < N := by positivity
  have hXp : 0 < X := by linarith
  have hBN : B ≤ N := hB.trans (Real.sqrt_le_iff.mpr ⟨hNp.le, by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    nlinarith⟩)
  have hA0 : 0 < A := by linarith
  have hME := errE_bound Z rh (by linarith) hBN hΓ
  have hl0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  let s₀ := Real.log (1 - η)
  let s₁ := Real.log (1 + η)
  have hs01 : s₀ ≤ s₁ := Real.log_le_log (by linarith) (by linarith)
  have hs0_bd : -2 * η ≤ s₀ := by
    have h1 := (abs_log_bounds (by linarith : 1 / 2 ≤ 1 - η) (by linarith : 1 - η ≤ 3 / 2)).2
    have h2 : |1 - η - 1| = η := by rw [show 1 - η - 1 = -η by ring, abs_neg, abs_of_pos hη]
    rw [h2] at h1; linarith [(abs_le.mp h1).1]
  have hs1_bd : s₁ ≤ 2 * η := by
    have h1 := (abs_log_bounds (by linarith : 1 / 2 ≤ 1 + η) (by linarith : 1 + η ≤ 3 / 2)).2
    have h2 : |1 + η - 1| = η := by rw [show 1 + η - 1 = η by ring, abs_of_pos hη]
    rw [h2] at h1; linarith [(abs_le.mp h1).2]
  have hx0_eq : X * (1 - η) = X * Real.exp s₀ := by rw [Real.exp_log (by linarith)]
  have hx1_eq : X * (1 + η) = X * Real.exp s₁ := by rw [Real.exp_log (by linarith)]
  have hsub := integral_sub_X_exp (g := fun u => ‖f_E Γ A B X u‖ ^ 2) hXp (a := s₀) (b := s₁)
  rw [← hx0_eq, ← hx1_eq] at hsub
  have hsimp : (fun s : ℝ => (X * Real.exp s) • ‖f_E Γ A B X (X * Real.exp s)‖ ^ 2) =
      fun s => ‖Z_c Γ (Real.exp s) - Z₀ A B (Real.exp s)‖ ^ 2 := by
    ext s
    have hux : 0 < X * Real.exp s := mul_pos hXp (Real.exp_pos s)
    unfold f_E f_c f₀
    rw [mul_div_cancel_left₀ _ hXp.ne', show -Z_c Γ (Real.exp s) / (Real.sqrt (X * Real.exp s) : ℂ) -
        -Z₀ A B (Real.exp s) / (Real.sqrt (X * Real.exp s) : ℂ) =
        -(Z_c Γ (Real.exp s) - Z₀ A B (Real.exp s)) / (Real.sqrt (X * Real.exp s) : ℂ) by ring,
      norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.mpr hux),
      div_pow, Real.sq_sqrt hux.le, smul_eq_mul, mul_div_cancel₀ _ hux.ne']
  rw [hsimp] at hsub
  have hc_Z : Continuous (fun s => ‖Z_c Γ (Real.exp s) - Z₀ A B (Real.exp s)‖ ^ 2) := by
    have hZ0_c : Continuous (fun s => Z₀ A B (Real.exp s)) :=
      (Z₀_continuousOn hA0 hab (a := Real.exp (-2 * η)) (b := Real.exp (2 * η)) (Real.exp_pos _)) |> fun _ =>
        continuous_iff_continuousAt.mpr fun s => by
          have hs := Z₀_continuousOn hA0 hab (a := Real.exp (s - 1)) (b := Real.exp (s + 1)) (Real.exp_pos _)
          have hmem : Set.Icc (Real.exp (s - 1)) (Real.exp (s + 1)) ∈ nhds (Real.exp s) :=
            Icc_mem_nhds (Real.exp_lt_exp.mpr (by linarith)) (Real.exp_lt_exp.mpr (by linarith))
          exact (hs.continuousAt hmem).comp (Real.continuous_exp.continuousAt)
    have hZc_c : Continuous (fun s => Z_c Γ (Real.exp s)) := by
      have heq : (fun s => Z_c Γ (Real.exp s)) =
          fun s => ∑ y ∈ Γ, (znM y : ℂ) * Complex.exp (Complex.I * ((y * s : ℝ) : ℂ)) := by
        ext s; unfold Z_c; simp_rw [Real.log_exp]
      rw [heq]
      refine continuousOn_univ.mp ?_
      exact continuousOn_sum Γ fun y _ => continuousOn_const.mul (Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.mul continuousOn_id))))
    exact ((hZc_c.sub hZ0_c).norm).pow 2
  have hmono : ∫ s in s₀..s₁, ‖Z_c Γ (Real.exp s) - Z₀ A B (Real.exp s)‖ ^ 2 ≤
      ∫ s in (-2 * η)..(2 * η), ‖Z_c Γ (Real.exp s) - Z₀ A B (Real.exp s)‖ ^ 2 :=
    intervalIntegral.integral_mono_interval hs0_bd hs01 hs1_bd
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ => sq_nonneg _) hc_Z.continuousOn.intervalIntegrable
  let Ierr (s : ℝ) : ℂ := ∫ y in A..B, (errE Γ A y : ℂ) * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))
  have hfeq (s : ℝ) : Z_c Γ (Real.exp s) - Z₀ A B (Real.exp s) =
      (errE Γ A B : ℂ) * Complex.exp (Complex.I * ((B * s : ℝ) : ℂ)) - Complex.I * (s : ℂ) * Ierr s := by
    have h1 := f_E_abel hA0 hab (fun y hy => ⟨((hΓ y).mp hy).1, ((hΓ y).mp hy).2.1⟩) (w := Real.exp s)
    rw [Real.log_exp] at h1
    have hI : (∫ y in A..B, (errE Γ A y : ℂ) * Complex.exp (Complex.I * ((y * s : ℝ) : ℂ))) = Ierr s :=
      intervalIntegral.integral_congr fun y _ => by simp only [mul_comm y s]
    rw [h1, hI]
  have hbound_s (s : ℝ) (hs : s ∈ Set.Icc (-2 * η) (2 * η)) :
      ‖Z_c Γ (Real.exp s) - Z₀ A B (Real.exp s)‖ ^ 2 ≤
        2 * (30 * Real.log N) ^ 2 + 8 * η ^ 2 * ‖Ierr s‖ ^ 2 := by
    rw [hfeq s]
    have h1 := norm_sub_sq_le ((errE Γ A B : ℂ) * Complex.exp (Complex.I * ((B * s : ℝ) : ℂ)))
      (Complex.I * (s : ℂ) * Ierr s)
    have hna : ‖(errE Γ A B : ℂ) * Complex.exp (Complex.I * ((B * s : ℝ) : ℂ))‖ ≤ 30 * Real.log N := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm Complex.I _,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hME B ⟨hab, le_rfl⟩
    have hnb : ‖Complex.I * (s : ℂ) * Ierr s‖ ≤ 2 * η * ‖Ierr s‖ := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩) (norm_nonneg _)
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hna 2
    have hsq2 := pow_le_pow_left₀ (norm_nonneg _) hnb 2
    nlinarith [h1, hsq1, hsq2]
  have hm_err := Complex.continuous_ofReal.comp_aestronglyMeasurable
    (errE_aestronglyMeasurable Γ (B := B) hA0)
  have hb_err : ∀ y ∈ Set.Icc A B, ‖(errE Γ A y : ℂ)‖ ≤ 30 * Real.log N := fun y hy => by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hME y hy
  have hfejer := fejer_L2_bound hab (show 0 < 2 * η by positivity) (by positivity) hm_err hb_err
  have hc_Ierr : Continuous (fun s => ‖Ierr s‖ ^ 2) := by
    have hcont : Continuous Ierr := by
      have heq : Ierr = fun s => ∫ y in Set.Ioc A B, (errE Γ A y : ℂ) *
          Complex.exp (Complex.I * ((s * y : ℝ) : ℂ)) := by
        ext s; exact intervalIntegral.integral_of_le hab
      rw [heq]
      refine continuous_of_dominated (bound := fun _ => 30 * Real.log N)
        (fun s => hm_err.mul (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable)
        (fun s => (ae_restrict_mem measurableSet_Ioc).mono fun y hy => by
          rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hb_err y ⟨hy.1.le, hy.2⟩)
        (integrable_const _) (ae_of_all _ fun y => continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))))
    exact (hcont.norm).pow 2
  have hrhs_i : IntervalIntegrable (fun s => 2 * (30 * Real.log N) ^ 2 + 8 * η ^ 2 * ‖Ierr s‖ ^ 2)
      volume (-2 * η) (2 * η) :=
    intervalIntegrable_const.add (hc_Ierr.continuousOn.intervalIntegrable.const_mul _)
  have hint_mono := intervalIntegral.integral_mono_on (by linarith : -2 * η ≤ 2 * η)
    hc_Z.continuousOn.intervalIntegrable hrhs_i hbound_s
  rw [intervalIntegral.integral_add intervalIntegrable_const (hc_Ierr.continuousOn.intervalIntegrable.const_mul _),
    intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul] at hint_mono
  have hlen : 2 * η - -2 * η = 4 * η := by ring
  rw [hlen] at hint_mono
  have hL2_y : ∫ y in A..B, ‖(errE Γ A y : ℂ)‖ ^ 2 ≤ Real.sqrt N * (30 * Real.log N) ^ 2 := by
    have hi_lhs : IntervalIntegrable (fun y => ‖(errE Γ A y : ℂ)‖ ^ 2) volume A B :=
      intervalIntegrable_of_bound hab ((hm_err.norm).pow 2) (M := (30 * Real.log N) ^ 2) fun y hy => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb_err y hy) 2
    have h1 := intervalIntegral.integral_mono_on hab hi_lhs intervalIntegrable_const fun y hy =>
      sq_le_sq' (by linarith [norm_nonneg (errE Γ A y : ℂ)]) (hb_err y hy)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have hpi : 16 * Real.pi ≤ 64 := by linarith [Real.pi_lt_four]
  have hterm2 : 8 * η ^ 2 * ∫ s in (-2 * η)..(2 * η), ‖Ierr s‖ ^ 2 ≤
      500000 * η ^ 2 * Real.sqrt N * (Real.log N) ^ 2 := by
    rw [show -(2 * η) = -2 * η by ring] at hfejer
    have h1 : ∫ s in (-2 * η)..(2 * η), ‖Ierr s‖ ^ 2 ≤ 64 * Real.sqrt N * (30 * Real.log N) ^ 2 :=
      hfejer.trans ((mul_le_mul_of_nonneg_left hL2_y (by positivity)).trans
        (mul_le_mul_of_nonneg_right hpi (by positivity)) |>.trans_eq (by ring))
    calc 8 * η ^ 2 * ∫ s in (-2 * η)..(2 * η), ‖Ierr s‖ ^ 2
        ≤ 8 * η ^ 2 * (64 * Real.sqrt N * (30 * Real.log N) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 460800 * η ^ 2 * Real.sqrt N * (Real.log N) ^ 2 := by ring
      _ ≤ 500000 * η ^ 2 * Real.sqrt N * (Real.log N) ^ 2 := by
          linarith [show (0 : ℝ) ≤ η ^ 2 * Real.sqrt N * (Real.log N) ^ 2 by positivity]
  calc ∫ u in (X * (1 - η))..(X * (1 + η)), ‖f_E Γ A B X u‖ ^ 2
      = ∫ s in s₀..s₁, ‖Z_c Γ (Real.exp s) - Z₀ A B (Real.exp s)‖ ^ 2 := hsub
    _ ≤ ∫ s in (-2 * η)..(2 * η), ‖Z_c Γ (Real.exp s) - Z₀ A B (Real.exp s)‖ ^ 2 := hmono
    _ ≤ 4 * η * (2 * (30 * Real.log N) ^ 2) + 8 * η ^ 2 * ∫ s in (-2 * η)..(2 * η), ‖Ierr s‖ ^ 2 := hint_mono
    _ ≤ 7200 * η * (Real.log N) ^ 2 + 500000 * η ^ 2 * Real.sqrt N * (Real.log N) ^ 2 := by
        linarith [hterm2]

lemma D_E_L2_bound (Z : znZ) (rh : RiemannHypothesis)
    {Γ : Finset ℝ} {A B X η : ℝ} {N : ℕ}
    (hN16 : 16 ≤ N) (hn : (N : ℝ) = 2 * X) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (ha : 100 ≤ A) (hab : A ≤ B) (hB : B ≤ Real.sqrt N)
    (hΓ : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < znM y) :
    ∫ u in (X * (1 - η))..(X * (1 + η)), ((N : ℝ) - u) * ‖D_E Γ A B (((N : ℝ) - u) / X)‖ ^ 2 ≤
      (N : ℝ) ^ 2 * (10800 * η * (Real.log N) ^ 2 / A ^ 2 +
        700000 * η ^ 2 * (Real.log N) ^ 2 / A + 60000 * (Real.log N) ^ 2 / A ^ 3) := by
  have hNp : (0 : ℝ) < N := by positivity
  have hNp : (0 : ℝ) < N := by positivity
  have hXp : 0 < X := by linarith
  have hBN : B ≤ N := hB.trans (Real.sqrt_le_iff.mpr ⟨hNp.le, by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    nlinarith⟩)
  have hA0 : 0 < A := by linarith
  have hME := errE_bound Z rh (by linarith) hBN hΓ
  have hl0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  let x₀ := X * (1 - η)
  let x₁ := X * (1 + η)
  have hx0_pos : 0 < x₀ := by unfold x₀; nlinarith
  have hx01 : x₀ ≤ x₁ := by unfold x₀ x₁; nlinarith
  have hx1_N : x₁ ≤ N := by unfold x₁; nlinarith
  have hcomp : (∫ u in x₀..x₁, ((N : ℝ) - u) * ‖D_E Γ A B (((N : ℝ) - u) / X)‖ ^ 2) =
      ∫ v in x₀..x₁, v * ‖D_E Γ A B (v / X)‖ ^ 2 := by
    have h1 := intervalIntegral.integral_comp_sub_left (fun v => v * ‖D_E Γ A B (v / X)‖ ^ 2) (N : ℝ)
      (a := x₀) (b := x₁)
    rw [show (N : ℝ) - x₁ = x₀ by unfold x₀ x₁; linarith,
      show (N : ℝ) - x₀ = x₁ by unfold x₀ x₁; linarith] at h1
    exact h1
  have hDE_c : ContinuousOn (fun v => D_E Γ A B (v / X)) (Set.Icc x₀ x₁) :=
    (D_E_continuousOn hA0 hab (a := x₀ / X) (b := x₁ / X) (div_pos hx0_pos hXp)).comp
      (continuousOn_id.div_const X) fun v hv =>
        ⟨div_le_div_of_nonneg_right hv.1 hXp.le, div_le_div_of_nonneg_right hv.2 hXp.le⟩
  have hle_N2 : ∫ v in x₀..x₁, v * ‖D_E Γ A B (v / X)‖ ^ 2 ≤
      (N : ℝ) ^ 2 * ∫ v in x₀..x₁, v⁻¹ * ‖D_E Γ A B (v / X)‖ ^ 2 := by
    have hi1 : IntervalIntegrable (fun v => v * ‖D_E Γ A B (v / X)‖ ^ 2) volume x₀ x₁ := by
      rw [← Set.uIcc_of_le hx01] at hDE_c
      exact (continuousOn_id.mul (hDE_c.norm.pow 2)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun v => (N : ℝ) ^ 2 * (v⁻¹ * ‖D_E Γ A B (v / X)‖ ^ 2)) volume x₀ x₁ := by
      have hc2 : ContinuousOn (fun v => (N : ℝ) ^ 2 * (v⁻¹ * ‖D_E Γ A B (v / X)‖ ^ 2)) (Set.Icc x₀ x₁) :=
        continuousOn_const.mul (((continuousOn_id (s := Set.Icc x₀ x₁)).inv₀
          fun v hv => (hx0_pos.trans_le hv.1).ne').mul (hDE_c.norm.pow 2))
      rw [← Set.uIcc_of_le hx01] at hc2
      exact hc2.intervalIntegrable
    have hm := intervalIntegral.integral_mono_on hx01 hi1 hi2 fun v hv => by
      have hv0 : 0 < v := hx0_pos.trans_le hv.1
      have hvN : v ≤ N := hv.2.trans hx1_N
      have hv_inv : v ≤ (N : ℝ) ^ 2 * v⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ hv0, ← sq]
        exact sq_le_sq' (by linarith) hvN
      exact (mul_le_mul_of_nonneg_right hv_inv (sq_nonneg _)).trans_eq (by ring)
    rwa [intervalIntegral.integral_const_mul] at hm
  let s₀ := Real.log (1 - η)
  let s₁ := Real.log (1 + η)
  have hs01 : s₀ ≤ s₁ := Real.log_le_log (by linarith) (by linarith)
  have hs0_bd : -2 * η ≤ s₀ := by
    have h1 := (abs_log_bounds (by linarith : 1 / 2 ≤ 1 - η) (by linarith : 1 - η ≤ 3 / 2)).2
    have h2 : |1 - η - 1| = η := by rw [show 1 - η - 1 = -η by ring, abs_neg, abs_of_pos hη]
    rw [h2] at h1; linarith [(abs_le.mp h1).1]
  have hs1_bd : s₁ ≤ 2 * η := by
    have h1 := (abs_log_bounds (by linarith : 1 / 2 ≤ 1 + η) (by linarith : 1 + η ≤ 3 / 2)).2
    have h2 : |1 + η - 1| = η := by rw [show 1 + η - 1 = η by ring, abs_of_pos hη]
    rw [h2] at h1; linarith [(abs_le.mp h1).2]
  have hx0_eq : x₀ = X * Real.exp s₀ := by rw [Real.exp_log (by linarith)]
  have hx1_eq : x₁ = X * Real.exp s₁ := by rw [Real.exp_log (by linarith)]
  have hsub := integral_sub_X_exp (g := fun v => v⁻¹ * ‖D_E Γ A B (v / X)‖ ^ 2) hXp (a := s₀) (b := s₁)
  rw [← hx0_eq, ← hx1_eq] at hsub
  have hsimp : (fun s : ℝ => (X * Real.exp s) • ((X * Real.exp s)⁻¹ * ‖D_E Γ A B ((X * Real.exp s) / X)‖ ^ 2)) =
      fun s => ‖D_E Γ A B (Real.exp s)‖ ^ 2 := by
    ext s
    have hux : 0 < X * Real.exp s := mul_pos hXp (Real.exp_pos s)
    rw [mul_div_cancel_left₀ _ hXp.ne', smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hux.ne', one_mul]
  rw [hsimp] at hsub
  have hc_DE : Continuous (fun s => ‖D_E Γ A B (Real.exp s)‖ ^ 2) := by
    have h1 : Continuous (fun s => D_E Γ A B (Real.exp s)) := continuous_iff_continuousAt.mpr fun s => by
      have hs := D_E_continuousOn (Γ := Γ) hA0 hab (a := Real.exp (s - 1)) (b := Real.exp (s + 1)) (Real.exp_pos _)
      have hmem : Set.Icc (Real.exp (s - 1)) (Real.exp (s + 1)) ∈ nhds (Real.exp s) :=
        Icc_mem_nhds (Real.exp_lt_exp.mpr (by linarith)) (Real.exp_lt_exp.mpr (by linarith))
      exact (hs.continuousAt hmem).comp Real.continuous_exp.continuousAt
    exact (h1.norm).pow 2
  have hmono : ∫ s in s₀..s₁, ‖D_E Γ A B (Real.exp s)‖ ^ 2 ≤
      ∫ s in (-2 * η)..(2 * η), ‖D_E Γ A B (Real.exp s)‖ ^ 2 :=
    intervalIntegral.integral_mono_interval hs0_bd hs01 hs1_bd
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ => sq_nonneg _) hc_DE.continuousOn.intervalIntegrable
  let h1 (y : ℝ) : ℂ := (errE Γ A y : ℂ) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)
  let h2 (y : ℝ) : ℂ := (errE Γ A y : ℂ) / ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) ^ 2
  let J1 (s : ℝ) : ℂ := ∫ y in A..B, h1 y * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))
  let J2 (s : ℝ) : ℂ := ∫ y in A..B, h2 y * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))
  have hden_ge {y : ℝ} (hy : A ≤ y) : y ≤ ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ := by
    have hy0 : 0 < y := hA0.trans_le hy
    have him : (((1 / 2 : ℂ) + (y : ℂ) * Complex.I).im) = y := by simp
    calc y = |((1 / 2 : ℂ) + (y : ℂ) * Complex.I).im| := by rw [him, abs_of_pos hy0]
      _ ≤ ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
  have hden_ne {y : ℝ} (hy : A ≤ y) : (1 / 2 : ℂ) + (y : ℂ) * Complex.I ≠ 0 := by
    intro h; have := hden_ge hy; rw [h, norm_zero] at this; linarith [hA0.trans_le hy]
  have hDE_eq (s : ℝ) : D_E Γ A B (Real.exp s) =
      (errE Γ A B : ℂ) * (Complex.exp (Complex.I * ((B * s : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (B : ℂ) * Complex.I)) +
      (-(Complex.I * (s : ℂ) * J1 s)) + Complex.I * J2 s := by
    have ha1 := D_E_abel hA0 hab (fun y hy => ⟨((hΓ y).mp hy).1, ((hΓ y).mp hy).2.1⟩) (w := Real.exp s)
    rw [Real.log_exp] at ha1
    have hJ1 : ∫ y in A..B, (errE Γ A y : ℂ) * (Complex.exp (Complex.I * ((y * s : ℝ) : ℂ)) /
        ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)) = J1 s :=
      intervalIntegral.integral_congr fun y _ => by simp only [h1, mul_comm y s]; ring
    have hJ2 : ∫ y in A..B, (errE Γ A y : ℂ) * (Complex.exp (Complex.I * ((y * s : ℝ) : ℂ)) /
        ((1 / 2 : ℂ) + (y : ℂ) * Complex.I) ^ 2) = J2 s :=
      intervalIntegral.integral_congr fun y _ => by simp only [h2, mul_comm y s]; ring
    linear_combination ha1 - Complex.I * (s : ℂ) * hJ1 + Complex.I * hJ2
  have hm_err := Complex.continuous_ofReal.comp_aestronglyMeasurable (errE_aestronglyMeasurable Γ (B := B) hA0)
  have hdc : ContinuousOn (fun y : ℝ => (1 / 2 : ℂ) + (y : ℂ) * Complex.I) (Set.Icc A B) :=
    continuousOn_const.add ((Complex.continuous_ofReal.comp_continuousOn (continuousOn_id (s := Set.Icc A B))).mul
      continuousOn_const)
  have hdc_inv : ContinuousOn (fun y : ℝ => ((1 / 2 : ℂ) + (y : ℂ) * Complex.I)⁻¹) (Set.Icc A B) :=
    hdc.inv₀ fun y hy => hden_ne hy.1
  have hm_h1 : AEStronglyMeasurable h1 (volume.restrict (Set.Ioc A B)) :=
    (hm_err.mul ((hdc_inv.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).congr
      (ae_of_all _ fun y => by simp only [h1, Pi.mul_apply]; exact (div_eq_mul_inv _ _).symm)
  have hm_h2 : AEStronglyMeasurable h2 (volume.restrict (Set.Ioc A B)) :=
    (hm_err.mul (((hdc_inv.pow 2).mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)).congr
      (ae_of_all _ fun y => by simp only [h2, Pi.mul_apply, Pi.pow_apply]; rw [inv_pow]; exact (div_eq_mul_inv _ _).symm)
  have h30 : 0 ≤ 30 * Real.log N := mul_nonneg (by norm_num) hl0
  have hb_h1 : ∀ y ∈ Set.Icc A B, ‖h1 y‖ ≤ 30 * Real.log N / A := fun y hy => by
    simp only [h1, norm_div, Complex.norm_real, Real.norm_eq_abs]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul (hME y hy) (inv_anti₀ hA0 (hy.1.trans (hden_ge hy.1)))
      (inv_nonneg.mpr (norm_nonneg _)) h30
  have hb_h2 : ∀ y ∈ Set.Icc A B, ‖h2 y‖ ≤ 30 * Real.log N / A ^ 2 := fun y hy => by
    simp only [h2, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hsq : A ^ 2 ≤ ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 :=
      sq_le_sq' (by linarith [hy.1.trans (hden_ge hy.1)]) (hy.1.trans (hden_ge hy.1))
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul (hME y hy) (inv_anti₀ (sq_pos_of_pos hA0) hsq)
      (inv_nonneg.mpr (sq_nonneg _)) h30
  have hcont_J {h : ℝ → ℂ} {M : ℝ} (hm : AEStronglyMeasurable h (volume.restrict (Set.Ioc A B)))
      (hb : ∀ y ∈ Set.Icc A B, ‖h y‖ ≤ M) :
      Continuous (fun s : ℝ => ‖∫ y in A..B, h y * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))‖ ^ 2) := by
    refine Continuous.pow (Continuous.norm ?_) 2
    have heq : (fun s => ∫ y in A..B, h y * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ))) =
        fun s => ∫ y in Set.Ioc A B, h y * Complex.exp (Complex.I * ((s * y : ℝ) : ℂ)) := by
      ext s; exact intervalIntegral.integral_of_le hab
    rw [heq]
    refine continuous_of_dominated (bound := fun _ => max M 0)
      (fun s => hm.mul (Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable)
      (fun s => (ae_restrict_mem measurableSet_Ioc).mono fun y hy => by
        rw [norm_mul, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (hb y ⟨hy.1.le, hy.2⟩).trans (le_max_left _ _))
      (by simp) (ae_of_all _ fun y => continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)))))
  have hc_J1 : Continuous (fun s => ‖J1 s‖ ^ 2) := hcont_J hm_h1 hb_h1
  have hc_J2 : Continuous (fun s => ‖J2 s‖ ^ 2) := hcont_J hm_h2 hb_h2
  have hbound_s (s : ℝ) (hs : s ∈ Set.Icc (-2 * η) (2 * η)) :
      ‖D_E Γ A B (Real.exp s)‖ ^ 2 ≤
        3 * (30 * Real.log N / A) ^ 2 + 12 * η ^ 2 * ‖J1 s‖ ^ 2 + 3 * ‖J2 s‖ ^ 2 := by
    rw [hDE_eq s]
    have htri := norm_add3_sq_le
      ((errE Γ A B : ℂ) * (Complex.exp (Complex.I * ((B * s : ℝ) : ℂ)) / ((1 / 2 : ℂ) + (B : ℂ) * Complex.I)))
      (-(Complex.I * (s : ℂ) * J1 s)) (Complex.I * J2 s)
    have hn1 : ‖(errE Γ A B : ℂ) * (Complex.exp (Complex.I * ((B * s : ℝ) : ℂ)) /
        ((1 / 2 : ℂ) + (B : ℂ) * Complex.I))‖ ≤ 30 * Real.log N / A := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div,
        mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]
      exact mul_le_mul (hME B ⟨hab, le_rfl⟩)
        (div_le_div_of_nonneg_left zero_le_one hA0 (hab.trans (hden_ge hab)))
        (by positivity) (by positivity) |>.trans_eq (by ring)
    have hn2 : ‖-(Complex.I * (s : ℂ) * J1 s)‖ ≤ 2 * η * ‖J1 s‖ := by
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩) (norm_nonneg _)
    have hn3 : ‖Complex.I * J2 s‖ = ‖J2 s‖ := by rw [norm_mul, Complex.norm_I, one_mul]
    have hs1 := pow_le_pow_left₀ (norm_nonneg _) hn1 2
    have hs2 := pow_le_pow_left₀ (norm_nonneg _) hn2 2
    rw [hn3] at htri
    nlinarith [htri, hs1, hs2]
  have hrhs_i : IntervalIntegrable
      (fun s => 3 * (30 * Real.log N / A) ^ 2 + 12 * η ^ 2 * ‖J1 s‖ ^ 2 + 3 * ‖J2 s‖ ^ 2)
      volume (-2 * η) (2 * η) :=
    ((intervalIntegrable_const.add (hc_J1.continuousOn.intervalIntegrable.const_mul _)).add
      (hc_J2.continuousOn.intervalIntegrable.const_mul _))
  have hint_mono := intervalIntegral.integral_mono_on (by linarith : -2 * η ≤ 2 * η)
    hc_DE.continuousOn.intervalIntegrable hrhs_i hbound_s
  rw [intervalIntegral.integral_add
      (intervalIntegrable_const.add (hc_J1.continuousOn.intervalIntegrable.const_mul _))
      (hc_J2.continuousOn.intervalIntegrable.const_mul _),
    intervalIntegral.integral_add intervalIntegrable_const (hc_J1.continuousOn.intervalIntegrable.const_mul _),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_mono
  have hlen : 2 * η - -2 * η = 4 * η := by ring
  rw [hlen] at hint_mono
  have hpi : 16 * Real.pi ≤ 64 := by linarith [Real.pi_lt_four]
  have hF1 := fejer_L2_bound hab (show 0 < 2 * η by positivity) (by positivity) hm_h1 hb_h1
  have hF2 := fejer_L2_bound hab (show 0 < 2 * η by positivity) (by positivity) hm_h2 hb_h2
  have hL2_1 : ∫ y in A..B, ‖h1 y‖ ^ 2 ≤ (30 * Real.log N) ^ 2 / A := by
    have hi_1 : IntervalIntegrable (fun y => ‖h1 y‖ ^ 2) volume A B :=
      intervalIntegrable_of_bound hab ((hm_h1.norm).pow 2) (M := (30 * Real.log N / A) ^ 2) fun y hy => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb_h1 y hy) 2
    have hcont_inv2 : ContinuousOn (fun y : ℝ => (y ^ 2)⁻¹) (Set.uIcc A B) := by
      rw [Set.uIcc_of_le hab]
      exact ((continuousOn_id (s := Set.Icc A B)).pow 2).inv₀ fun y hy =>
        by dsimp; exact pow_ne_zero 2 (hA0.trans_le hy.1).ne'
    have hinv2_int : ∫ y in A..B, (y ^ 2)⁻¹ = A⁻¹ - B⁻¹ := by
      have hder : ∀ y ∈ Set.uIcc A B, HasDerivAt (fun t : ℝ => -t⁻¹) ((y ^ 2)⁻¹) y := fun y hy => by
        rw [Set.uIcc_of_le hab] at hy
        exact ((hasDerivAt_inv (hA0.trans_le hy.1).ne').neg).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont_inv2.intervalIntegrable]
      ring
    have hm := intervalIntegral.integral_mono_on hab hi_1
      (hcont_inv2.const_mul ((30 * Real.log N) ^ 2)).intervalIntegrable fun y hy => by
        have hy0 : 0 < y := hA0.trans_le hy.1
        simp only [h1, norm_div, Complex.norm_real, Real.norm_eq_abs]
        have hn1 : |errE Γ A y| / ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ ≤ (30 * Real.log N) * y⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul (hME y hy) (inv_anti₀ hy0 (hden_ge hy.1)) (by positivity) (by positivity)
        calc (|errE Γ A y| / ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖) ^ 2 ≤ ((30 * Real.log N) * y⁻¹) ^ 2 :=
              pow_le_pow_left₀ (div_nonneg (abs_nonneg (errE Γ A y)) (norm_nonneg _)) hn1 2
          _ = (30 * Real.log N) ^ 2 * (y ^ 2)⁻¹ := by ring
    rw [intervalIntegral.integral_const_mul, hinv2_int] at hm
    have hsub_le : A⁻¹ - B⁻¹ ≤ A⁻¹ := by linarith [inv_pos.mpr (by linarith : 0 < B)]
    exact hm.trans ((mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans_eq (by ring))
  have hL2_2 : ∫ y in A..B, ‖h2 y‖ ^ 2 ≤ (30 * Real.log N) ^ 2 / (3 * A ^ 3) := by
    have hi_2 : IntervalIntegrable (fun y => ‖h2 y‖ ^ 2) volume A B :=
      intervalIntegrable_of_bound hab ((hm_h2.norm).pow 2) (M := (30 * Real.log N / A ^ 2) ^ 2) fun y hy => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hb_h2 y hy) 2
    have hcont_inv4 : ContinuousOn (fun y : ℝ => (y ^ 4)⁻¹) (Set.uIcc A B) := by
      rw [Set.uIcc_of_le hab]
      exact ((continuousOn_id (s := Set.Icc A B)).pow 4).inv₀ fun y hy =>
        by dsimp; exact pow_ne_zero 4 (hA0.trans_le hy.1).ne'
    have hinv4_int : ∫ y in A..B, (y ^ 4)⁻¹ = (3 * A ^ 3)⁻¹ - (3 * B ^ 3)⁻¹ := by
      have hder : ∀ y ∈ Set.uIcc A B, HasDerivAt (fun t : ℝ => -((3 * t ^ 3)⁻¹)) ((y ^ 4)⁻¹) y := fun y hy => by
        rw [Set.uIcc_of_le hab] at hy
        have hy0 : y ≠ 0 := (hA0.trans_le hy.1).ne'
        have hd := (((hasDerivAt_pow 3 y).const_mul 3).inv (mul_ne_zero (by norm_num) (pow_ne_zero 3 hy0))).neg
        refine hd.congr_deriv ?_; field_simp [hy0]; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hcont_inv4.intervalIntegrable]
      ring
    have hm := intervalIntegral.integral_mono_on hab hi_2
      (hcont_inv4.const_mul ((30 * Real.log N) ^ 2)).intervalIntegrable fun y hy => by
        have hy0 : 0 < y := hA0.trans_le hy.1
        simp only [h2, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have hsq : y ^ 2 ≤ ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 :=
          sq_le_sq' (by linarith [hden_ge hy.1]) (hden_ge hy.1)
        have hn2 : |errE Γ A y| / ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ ^ 2 ≤ (30 * Real.log N) * (y ^ 2)⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul (hME y hy) (inv_anti₀ (sq_pos_of_pos hy0) hsq) (by positivity) (by positivity)
        calc (|errE Γ A y| / ‖(1 / 2 : ℂ) + (y : ℂ) * Complex.I‖ ^ 2) ^ 2 ≤ ((30 * Real.log N) * (y ^ 2)⁻¹) ^ 2 :=
              pow_le_pow_left₀ (div_nonneg (abs_nonneg (errE Γ A y)) (sq_nonneg _)) hn2 2
          _ = (30 * Real.log N) ^ 2 * (y ^ 4)⁻¹ := by ring
    rw [intervalIntegral.integral_const_mul, hinv4_int] at hm
    have hsub_le : (3 * A ^ 3)⁻¹ - (3 * B ^ 3)⁻¹ ≤ (3 * A ^ 3)⁻¹ := by
      linarith [inv_pos.mpr (by linarith [pow_pos (by linarith : 0 < B) 3] : 0 < 3 * B ^ 3)]
    exact hm.trans ((mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans_eq (by ring))
  rw [show -(2 * η) = -2 * η by ring] at hF1 hF2
  have ht2_bd : 12 * η ^ 2 * ∫ s in (-2 * η)..(2 * η), ‖J1 s‖ ^ 2 ≤
      700000 * η ^ 2 * (Real.log N) ^ 2 / A := by
    have h1 : ∫ s in (-2 * η)..(2 * η), ‖J1 s‖ ^ 2 ≤ 64 * ((30 * Real.log N) ^ 2 / A) :=
      hF1.trans ((mul_le_mul_of_nonneg_left hL2_1 (by positivity)).trans
        (mul_le_mul_of_nonneg_right hpi (by positivity)))
    calc 12 * η ^ 2 * ∫ s in (-2 * η)..(2 * η), ‖J1 s‖ ^ 2
        ≤ 12 * η ^ 2 * (64 * ((30 * Real.log N) ^ 2 / A)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 691200 * η ^ 2 * (Real.log N) ^ 2 / A := by ring
      _ ≤ 700000 * η ^ 2 * (Real.log N) ^ 2 / A :=
          div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ η ^ 2 * (Real.log N) ^ 2 by positivity]) hA0.le
  have ht3_bd : 3 * ∫ s in (-2 * η)..(2 * η), ‖J2 s‖ ^ 2 ≤ 60000 * (Real.log N) ^ 2 / A ^ 3 := by
    have h1 : ∫ s in (-2 * η)..(2 * η), ‖J2 s‖ ^ 2 ≤ 64 * ((30 * Real.log N) ^ 2 / (3 * A ^ 3)) :=
      hF2.trans ((mul_le_mul_of_nonneg_left hL2_2 (by positivity)).trans
        (mul_le_mul_of_nonneg_right hpi (by positivity)))
    calc 3 * ∫ s in (-2 * η)..(2 * η), ‖J2 s‖ ^ 2
        ≤ 3 * (64 * ((30 * Real.log N) ^ 2 / (3 * A ^ 3))) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 57600 * (Real.log N) ^ 2 / A ^ 3 := by ring
      _ ≤ 60000 * (Real.log N) ^ 2 / A ^ 3 :=
          div_le_div_of_nonneg_right (by linarith [sq_nonneg (Real.log N)]) (pow_pos hA0 3).le
  have hsum_s : ∫ s in (-2 * η)..(2 * η), ‖D_E Γ A B (Real.exp s)‖ ^ 2 ≤
      10800 * η * (Real.log N) ^ 2 / A ^ 2 +
        700000 * η ^ 2 * (Real.log N) ^ 2 / A + 60000 * (Real.log N) ^ 2 / A ^ 3 := by
    have h1 : 4 * η * (3 * (30 * Real.log N / A) ^ 2) = 10800 * η * (Real.log N) ^ 2 / A ^ 2 := by ring
    linarith [hint_mono, ht2_bd, ht3_bd, h1]
  rw [hcomp]
  exact hle_N2.trans (mul_le_mul_of_nonneg_left (hsub.le.trans (hmono.trans hsum_s)) (sq_nonneg _))

lemma I_tri_fE_fE_bound (Z : znZ) (rh : RiemannHypothesis)
    {Γ : Finset ℝ} {A B X η : ℝ} {N : ℕ}
    (hN16 : 16 ≤ N) (hn : (N : ℝ) = 2 * X) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (ha : 100 ≤ A) (hab : A ≤ B) (hB : B ≤ Real.sqrt N)
    (hΓ : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < znM y) :
    ‖I_tri (X * (1 - η)) (X * (1 + η)) N (f_E Γ A B X) (f_E Γ A B X)‖ ≤
      14400 * (N : ℝ) * (Real.log N) ^ 2 / A ^ 2 + 14400 * (N : ℝ) * η ^ 2 * (Real.log N) ^ 4 +
        Real.sqrt (7200 * η * (Real.log N) ^ 2 + 500000 * η ^ 2 * Real.sqrt N * (Real.log N) ^ 2) *
          Real.sqrt ((N : ℝ) ^ 2 * (10800 * η * (Real.log N) ^ 2 / A ^ 2 +
            700000 * η ^ 2 * (Real.log N) ^ 2 / A + 60000 * (Real.log N) ^ 2 / A ^ 3)) := by
  have hNp : (0 : ℝ) < N := by positivity
  have hNp : (0 : ℝ) < N := by positivity
  have hXp : 0 < X := by linarith
  have hA0 : 0 < A := by linarith
  let x₀ := X * (1 - η)
  let x₁ := X * (1 + η)
  have hx0_pos : 0 < x₀ := by unfold x₀; nlinarith
  have hx01 : x₀ ≤ x₁ := by unfold x₀ x₁; nlinarith
  have hΓ' : ∀ y ∈ Γ, A < y ∧ y ≤ B := fun y hy => ⟨((hΓ y).mp hy).1, ((hΓ y).mp hy).2.1⟩
  have hfc_c : ContinuousOn (f_c Γ X) (Set.Icc x₀ x₁) := f_c_continuousOn hXp hx0_pos
  have hf0_c : ContinuousOn (f₀ A B X) (Set.Icc x₀ x₁) := f₀_continuousOn hA0 hab hXp hx0_pos
  have hfE_c : ContinuousOn (f_E Γ A B X) (Set.Icc x₀ x₁) := hfc_c.sub hf0_c
  let c₀ : ℂ := (Real.sqrt x₀ : ℂ) * D_E Γ A B (x₀ / X)
  let g (u : ℝ) : ℂ := (Real.sqrt ((N : ℝ) - u) : ℂ) * D_E Γ A B (((N : ℝ) - u) / X)
  have hg_c : ContinuousOn g (Set.Icc x₀ x₁) := by
    refine (Complex.continuous_ofReal.comp_continuousOn (Real.continuous_sqrt.continuousOn.comp
      (continuousOn_const.sub continuousOn_id) fun _ _ => Set.mem_univ _)).mul ?_
    have hDE_c := D_E_continuousOn (Γ := Γ) hA0 hab (a := x₀ / X) (b := x₁ / X) (div_pos hx0_pos hXp)
    exact hDE_c.comp ((continuousOn_const.sub continuousOn_id).div_const X) fun u hu =>
      ⟨div_le_div_of_nonneg_right (by unfold x₀ x₁ at *; linarith [hu.2]) hXp.le,
       div_le_div_of_nonneg_right (by unfold x₀ x₁ at *; linarith [hu.1]) hXp.le⟩
  have hfE_i : IntervalIntegrable (f_E Γ A B X) volume x₀ x₁ := by
    rw [← Set.uIcc_of_le hx01] at hfE_c; exact hfE_c.intervalIntegrable
  have hfg_i : IntervalIntegrable (fun u => f_E Γ A B X u * g u) volume x₀ x₁ := by
    rw [← Set.uIcc_of_le hx01] at hfE_c hg_c; exact (hfE_c.mul hg_c).intervalIntegrable
  have hfE2_i : IntervalIntegrable (fun u => ‖f_E Γ A B X u‖ ^ 2) volume x₀ x₁ := by
    rw [← Set.uIcc_of_le hx01] at hfE_c; exact (hfE_c.norm.pow 2).intervalIntegrable
  have hg2_i : IntervalIntegrable (fun u => ‖g u‖ ^ 2) volume x₀ x₁ := by
    rw [← Set.uIcc_of_le hx01] at hg_c; exact (hg_c.norm.pow 2).intervalIntegrable
  have hsplit : I_tri x₀ x₁ N (f_E Γ A B X) (f_E Γ A B X) =
      (∫ u in x₀..x₁, f_E Γ A B X u) * c₀ - ∫ u in x₀..x₁, f_E Γ A B X u * g u := by
    rw [← intervalIntegral.integral_mul_const c₀ (f_E Γ A B X),
      ← intervalIntegral.integral_sub (hfE_i.mul_const c₀) hfg_i]
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hx01] at hu
    rw [W_E_eq hA0 hab hXp hx0_pos (by unfold x₀ x₁ at *; linarith [hu.2]) hΓ']
    simp only [c₀, g]; ring
  have hDE_x0 := D_E_pointwise_bound Z rh hN16 hη hη4
    (show 1 - η ≤ x₀ / X by unfold x₀; rw [mul_div_cancel_left₀ _ hXp.ne'])
    (show x₀ / X ≤ 1 + η by unfold x₀; rw [mul_div_cancel_left₀ _ hXp.ne']; linarith)
    ha hab hB hΓ
  have hDE_x1 := D_E_pointwise_bound Z rh hN16 hη hη4
    (show 1 - η ≤ x₁ / X by unfold x₁; rw [mul_div_cancel_left₀ _ hXp.ne']; linarith)
    (show x₁ / X ≤ 1 + η by unfold x₁; rw [mul_div_cancel_left₀ _ hXp.ne'])
    ha hab hB hΓ
  have hx0N : Real.sqrt x₀ ≤ Real.sqrt N := Real.sqrt_le_sqrt (by unfold x₀; nlinarith)
  have hx1N : Real.sqrt x₁ ≤ Real.sqrt N := Real.sqrt_le_sqrt (by unfold x₁; nlinarith)
  let D_bd := 60 * Real.log N / A + 60 * η * (Real.log N) ^ 2
  have hl0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hD_nn : 0 ≤ D_bd := by unfold D_bd; positivity
  have hc0_bd : ‖c₀‖ ≤ Real.sqrt N * D_bd := by
    simp only [c₀, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul hx0N hDE_x0 (norm_nonneg _) (Real.sqrt_nonneg _)
  have hint_fE_bd : ‖∫ u in x₀..x₁, f_E Γ A B X u‖ ≤ 2 * Real.sqrt N * D_bd := by
    have hweq := W_E_eq (Γ := Γ) (A := A) (B := B) (X := X) (a := x₀) (b := x₁) hA0 hab hXp hx0_pos hx01 hΓ'
    rw [hweq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 := mul_le_mul hx0N hDE_x0 (norm_nonneg _) (Real.sqrt_nonneg _)
    have h2 := mul_le_mul hx1N hDE_x1 (norm_nonneg _) (Real.sqrt_nonneg _)
    linarith
  have hT1_bd : ‖(∫ u in x₀..x₁, f_E Γ A B X u) * c₀‖ ≤
      14400 * (N : ℝ) * (Real.log N) ^ 2 / A ^ 2 + 14400 * (N : ℝ) * η ^ 2 * (Real.log N) ^ 4 := by
    rw [norm_mul]
    have h1 : ‖∫ u in x₀..x₁, f_E Γ A B X u‖ * ‖c₀‖ ≤ (2 * Real.sqrt N * D_bd) * (Real.sqrt N * D_bd) :=
      mul_le_mul hint_fE_bd hc0_bd (norm_nonneg _) (by positivity)
    have hnsq : (Real.sqrt N) ^ 2 = (N : ℝ) := Real.sq_sqrt hNp.le
    have hsq_D : D_bd ^ 2 ≤ 2 * (60 * Real.log N / A) ^ 2 + 2 * (60 * η * (Real.log N) ^ 2) ^ 2 := by
      unfold D_bd
      nlinarith [sq_nonneg (60 * Real.log N / A - 60 * η * (Real.log N) ^ 2)]
    calc ‖∫ u in x₀..x₁, f_E Γ A B X u‖ * ‖c₀‖ ≤ (2 * Real.sqrt N * D_bd) * (Real.sqrt N * D_bd) := h1
      _ = 2 * (Real.sqrt N) ^ 2 * D_bd ^ 2 := by ring
      _ = 2 * (N : ℝ) * D_bd ^ 2 := by rw [hnsq]
      _ ≤ 2 * (N : ℝ) * (2 * (60 * Real.log N / A) ^ 2 + 2 * (60 * η * (Real.log N) ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_D (by positivity)
      _ = 14400 * (N : ℝ) * (Real.log N) ^ 2 / A ^ 2 + 14400 * (N : ℝ) * η ^ 2 * (Real.log N) ^ 4 := by ring
  have hCS := cauchy_schwarz_interval hx01 (f_E Γ A B X) g hfg_i hfE2_i hg2_i
  have hg_sq : ∫ u in x₀..x₁, ‖g u‖ ^ 2 =
      ∫ u in x₀..x₁, ((N : ℝ) - u) * ‖D_E Γ A B (((N : ℝ) - u) / X)‖ ^ 2 := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [Set.uIcc_of_le hx01] at hu
    have hnu : 0 ≤ (N : ℝ) - u := by unfold x₀ x₁ at *; linarith [hu.2]
    simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hnu]
  have hL2_fE := f_E_L2_bound Z rh hN16 hn hη hη4 ha hab hB hΓ
  have hL2_DE := D_E_L2_bound Z rh hN16 hn hη hη4 ha hab hB hΓ
  rw [hg_sq] at hCS
  have hT2_bd : ‖∫ u in x₀..x₁, f_E Γ A B X u * g u‖ ≤
      Real.sqrt (7200 * η * (Real.log N) ^ 2 + 500000 * η ^ 2 * Real.sqrt N * (Real.log N) ^ 2) *
        Real.sqrt ((N : ℝ) ^ 2 * (10800 * η * (Real.log N) ^ 2 / A ^ 2 +
          700000 * η ^ 2 * (Real.log N) ^ 2 / A + 60000 * (Real.log N) ^ 2 / A ^ 3)) :=
    hCS.trans (mul_le_mul (Real.sqrt_le_sqrt hL2_fE) (Real.sqrt_le_sqrt hL2_DE)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [hsplit]
  exact (norm_sub_le _ _).trans (add_le_add hT1_bd hT2_bd)

lemma sec4_smooth_error (Z : znZ) (rh : RiemannHypothesis)
    {Γ : Finset ℝ} {A B X η : ℝ} {N : ℕ}
    (hN16 : 16 ≤ N) (hn : (N : ℝ) = 2 * X) (hη : 0 < η) (hη4 : η ≤ 1 / 4)
    (hNη : 1 / Real.sqrt N ≤ η) (ha : 100 ≤ A) (hab : A ≤ B) (hB : B ≤ Real.sqrt N)
    (hΓ : ∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < znM y) :
    ‖I_tri (X * (1 - η)) (X * (1 + η)) N (f_c Γ X) (f_c Γ X) -
        I_tri (X * (1 - η)) (X * (1 + η)) N (f₀ A B X) (f₀ A B X)‖ ≤
      1920 * (N : ℝ) * (Real.log N) ^ 3 / A + 1920 * (N : ℝ) * η * (Real.log N) ^ 4 +
        14400 * (N : ℝ) * (Real.log N) ^ 2 / A ^ 2 + 14400 * (N : ℝ) * η ^ 2 * (Real.log N) ^ 4 +
        Real.sqrt (7200 * η * (Real.log N) ^ 2 + 500000 * η ^ 2 * Real.sqrt N * (Real.log N) ^ 2) *
          Real.sqrt ((N : ℝ) ^ 2 * (10800 * η * (Real.log N) ^ 2 / A ^ 2 +
            700000 * η ^ 2 * (Real.log N) ^ 2 / A + 60000 * (Real.log N) ^ 2 / A ^ 3)) := by
  have hNp : (0 : ℝ) < N := by positivity
  have hXp : 0 < X := by linarith
  have hA0 : 0 < A := by linarith
  let x₀ := X * (1 - η)
  let x₁ := X * (1 + η)
  have hx0_pos : 0 < x₀ := by unfold x₀; nlinarith
  have hx01 : x₀ ≤ x₁ := by unfold x₀ x₁; nlinarith
  have hsum : x₀ + x₁ = N := by unfold x₀ x₁; linarith
  have hf0_c : ContinuousOn (f₀ A B X) (Set.Icc x₀ x₁) := f₀_continuousOn hA0 hab hXp hx0_pos
  have hfE_c : ContinuousOn (f_E Γ A B X) (Set.Icc x₀ x₁) := (f_c_continuousOn hXp hx0_pos).sub hf0_c
  have htri_lin (p₁ p₂ q₁ q₂ : ℝ → ℂ)
      (hp₁ : ContinuousOn p₁ (Set.Icc x₀ x₁)) (hp₂ : ContinuousOn p₂ (Set.Icc x₀ x₁))
      (hq₁ : ContinuousOn q₁ (Set.Icc x₀ x₁)) (hq₂ : ContinuousOn q₂ (Set.Icc x₀ x₁)) :
      I_tri x₀ x₁ N (fun u => p₁ u + p₂ u) (fun v => q₁ v + q₂ v) =
        I_tri x₀ x₁ N p₁ q₁ + I_tri x₀ x₁ N p₁ q₂ + I_tri x₀ x₁ N p₂ q₁ + I_tri x₀ x₁ N p₂ q₂ := by
    have hi_in (g : ℝ → ℂ) (hg : ContinuousOn g (Set.Icc x₀ x₁)) :
        ContinuousOn (fun u => ∫ v in x₀..((N : ℝ) - u), g v) (Set.Icc x₀ x₁) := by
      have hi : IntervalIntegrable g volume x₀ x₁ := by
        rw [← Set.uIcc_of_le hx01] at hg; exact hg.intervalIntegrable
      have hG : ContinuousOn (fun t : ℝ => ∫ v in x₀..t, g v) (Set.Icc x₀ x₁) := by
        have h1 := intervalIntegral.continuousOn_primitive_interval' hi Set.left_mem_uIcc
        rwa [Set.uIcc_of_le hx01] at h1
      exact hG.comp (continuousOn_const.sub continuousOn_id) fun u hu =>
        ⟨by unfold x₀ x₁ at *; linarith [hu.2], by unfold x₀ x₁ at *; linarith [hu.1]⟩
    have hin_q1 := hi_in q₁ hq₁
    have hin_q2 := hi_in q₂ hq₂
    have hi1 : IntervalIntegrable (fun u => p₁ u * ∫ v in x₀..((N : ℝ) - u), q₁ v) volume x₀ x₁ := by
      rw [← Set.uIcc_of_le hx01] at hp₁ hin_q1; exact (hp₁.mul hin_q1).intervalIntegrable
    have hi2 : IntervalIntegrable (fun u => p₁ u * ∫ v in x₀..((N : ℝ) - u), q₂ v) volume x₀ x₁ := by
      rw [← Set.uIcc_of_le hx01] at hp₁ hin_q2; exact (hp₁.mul hin_q2).intervalIntegrable
    have hi3 : IntervalIntegrable (fun u => p₂ u * ∫ v in x₀..((N : ℝ) - u), q₁ v) volume x₀ x₁ := by
      rw [← Set.uIcc_of_le hx01] at hp₂ hin_q1; exact (hp₂.mul hin_q1).intervalIntegrable
    have hi4 : IntervalIntegrable (fun u => p₂ u * ∫ v in x₀..((N : ℝ) - u), q₂ v) volume x₀ x₁ := by
      rw [← Set.uIcc_of_le hx01] at hp₂ hin_q2; exact (hp₂.mul hin_q2).intervalIntegrable
    have hsplit : I_tri x₀ x₁ N (fun u => p₁ u + p₂ u) (fun v => q₁ v + q₂ v) =
        ∫ u in x₀..x₁, ((p₁ u * (∫ v in x₀..((N : ℝ) - u), q₁ v) + p₁ u * (∫ v in x₀..((N : ℝ) - u), q₂ v)) +
          (p₂ u * (∫ v in x₀..((N : ℝ) - u), q₁ v) + p₂ u * (∫ v in x₀..((N : ℝ) - u), q₂ v))) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hx01] at hu
      have hnu1 : x₀ ≤ (N : ℝ) - u := by unfold x₀ x₁ at *; linarith [hu.2]
      have hnu2 : (N : ℝ) - u ≤ x₁ := by unfold x₀ x₁ at *; linarith [hu.1]
      have hsub : Set.uIcc x₀ ((N : ℝ) - u) ⊆ Set.Icc x₀ x₁ := by
        rw [Set.uIcc_of_le hnu1]; exact Set.Icc_subset_Icc_right hnu2
      rw [intervalIntegral.integral_add (hq₁.mono hsub).intervalIntegrable (hq₂.mono hsub).intervalIntegrable]
      ring
    rw [hsplit]
    rw [intervalIntegral.integral_add
        (f := fun u => p₁ u * (∫ v in x₀..((N : ℝ) - u), q₁ v) + p₁ u * (∫ v in x₀..((N : ℝ) - u), q₂ v))
        (g := fun u => p₂ u * (∫ v in x₀..((N : ℝ) - u), q₁ v) + p₂ u * (∫ v in x₀..((N : ℝ) - u), q₂ v))
        (hi1.add hi2) (hi3.add hi4),
      intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_add hi3 hi4]
    unfold I_tri; ring
  have hfc_eq : f_c Γ X = fun u => f₀ A B X u + f_E Γ A B X u := by
    ext u; unfold f_E; ring
  have hdiff : I_tri x₀ x₁ N (f_c Γ X) (f_c Γ X) - I_tri x₀ x₁ N (f₀ A B X) (f₀ A B X) =
      2 * I_tri x₀ x₁ N (f₀ A B X) (f_E Γ A B X) + I_tri x₀ x₁ N (f_E Γ A B X) (f_E Γ A B X) := by
    rw [hfc_eq, htri_lin (f₀ A B X) (f_E Γ A B X) (f₀ A B X) (f_E Γ A B X) hf0_c hfE_c hf0_c hfE_c,
      I_tri_symm hx01 hsum hfE_c hf0_c]
    ring
  rw [hdiff]
  have hb1 := I_tri_f0_fE_bound Z rh hN16 hn hη hη4 hNη ha hab hB hΓ
  have hb2 := I_tri_fE_fE_bound Z rh hN16 hn hη hη4 ha hab hB hΓ
  change ‖I_tri x₀ x₁ N (f₀ A B X) (f_E Γ A B X)‖ ≤ _ at hb1
  change ‖I_tri x₀ x₁ N (f_E Γ A B X) (f_E Γ A B X)‖ ≤ _ at hb2
  have h2_bd : ‖(2 : ℂ) * I_tri x₀ x₁ N (f₀ A B X) (f_E Γ A B X)‖ ≤
      2 * (960 * (N : ℝ) * (Real.log N) ^ 3 / A + 960 * (N : ℝ) * η * (Real.log N) ^ 4) := by
    rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    linarith [hb1]
  have htri := (norm_add_le _ _).trans (add_le_add h2_bd hb2)
  change ‖2 * I_tri x₀ x₁ N (f₀ A B X) (f_E Γ A B X) + I_tri x₀ x₁ N (f_E Γ A B X) (f_E Γ A B X)‖ ≤ _
  exact htri.trans_eq (by ring)


end TriangleLogSavingN04cV2
