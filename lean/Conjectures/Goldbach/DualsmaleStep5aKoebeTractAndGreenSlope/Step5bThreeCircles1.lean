import Conjectures.Goldbach.DualsmaleStep5aKoebeTractAndGreenSlope.Step5bRigidity
import Conjectures.Goldbach.DualsmaleSec6HarmonicBarrierAndFourier.TractDensity

noncomputable section

namespace DualSmale.Step5a

open DualSmale DualSmale.Proofs Polynomial Complex Filter Metric Set Topology MeasureTheory
open scoped Topology BigOperators Interval Classical

lemma norm_exp_sub_one_le_three {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp z - 1‖ ≤ 3 * ‖z‖ := by
  let g : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * z)
  have hg_d : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt g (z * Complex.exp ((t : ℂ) * z)) (Set.Icc 0 1) t := fun t _ => by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z
    exact ((h1.cexp).congr_deriv (by ring)).hasDerivWithinAt
  have he1_le3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hg_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖z * Complex.exp ((t : ℂ) * z)‖ ≤ 3 * ‖z‖ := by
    intro t ht
    rw [norm_mul, Complex.norm_exp]
    have hre : ((t : ℂ) * z).re ≤ 1 := by
      calc ((t : ℂ) * z).re ≤ ‖(t : ℂ) * z‖ := Complex.re_le_norm _
        _ = t * ‖z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        _ ≤ 1 * 1 := mul_le_mul ht.2 hz (norm_nonneg z) zero_le_one
        _ = 1 := one_mul 1
    have hexp_le : Real.exp (((t : ℂ) * z).re) ≤ 3 := (Real.exp_le_exp.mpr hre).trans he1_le3
    have hm := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg z)
    linarith only [hm, show ‖z‖ * 3 = 3 * ‖z‖ by ring]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g) (f' := fun t => z * Complex.exp ((t : ℂ) * z))
    (s := Set.Icc 0 1) (C := 3 * ‖z‖)
    hg_d hg_bd (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 1 := by simp [g]
  have hg1 : g 1 = Complex.exp z := by simp [g]
  rw [hg1, hg0] at hmvt
  simpa using hmvt

set_option maxHeartbeats 800000 in
theorem three_circles_closedBall
    {f : ℂ → ℂ} {z₀ : ℂ} {r₁ r₂ r₃ R M₁ M₃ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂₃ : r₂ < r₃) (hr₃R : r₃ < R)
    (hM₁ : 0 < M₁) (hM₁₃ : M₁ ≤ M₃)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hb₁ : ∀ z ∈ Metric.closedBall z₀ r₁, ‖f z‖ ≤ M₁)
    (hb₃ : ∀ z ∈ Metric.closedBall z₀ r₃, ‖f z‖ ≤ M₃) :
    let θ := Real.log (r₂ / r₁) / Real.log (r₃ / r₁)
    ∀ z ∈ Metric.closedBall z₀ r₂,
      ‖f z‖ ≤ Real.exp ((1 - θ) * Real.log M₁ + θ * Real.log M₃) := by
  intro θ
  have hr₂_pos : 0 < r₂ := lt_trans hr₁ hr₁₂
  have hr₃_pos : 0 < r₃ := lt_trans hr₂_pos hr₂₃
  have hM₃_pos : 0 < M₃ := lt_of_lt_of_le hM₁ hM₁₃
  have hlog31_pos : 0 < Real.log (r₃ / r₁) :=
    Real.log_pos ((one_lt_div hr₁).mpr (lt_trans hr₁₂ hr₂₃))
  have hlog21_pos : 0 < Real.log (r₂ / r₁) :=
    Real.log_pos ((one_lt_div hr₁).mpr hr₁₂)
  have hlog32_pos : 0 < Real.log (r₃ / r₂) :=
    Real.log_pos ((one_lt_div hr₂_pos).mpr hr₂₃)
  set B : ℝ := (1 - θ) * Real.log M₁ + θ * Real.log M₃
  have hsphere : ∀ z ∈ Metric.sphere z₀ r₂, ‖f z‖ ≤ Real.exp B := by
    intro z hz
    have hzr₂ : ‖z - z₀‖ = r₂ := by simpa [mem_sphere, dist_eq_norm] using hz
    rcases eq_or_lt_of_le (norm_nonneg (f z)) with h0 | hfz_pos
    · rw [← h0]; exact (Real.exp_pos B).le
    · suffices hlog_le : Real.log ‖f z‖ ≤ B by
        rw [← Real.exp_log hfz_pos]; exact Real.exp_le_exp.mpr hlog_le
      have hfor_q : ∀ q : ℕ, 1 ≤ q →
          Real.log ‖f z‖ ≤ B + Real.log (r₃ / r₁) / (q : ℝ) := by
        intro q hq1
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
        set α : ℝ := Real.log (M₃ / M₁) / Real.log (r₃ / r₁)
        have hα_nn : 0 ≤ α :=
          div_nonneg (Real.log_nonneg ((one_le_div hM₁).mpr hM₁₃)) hlog31_pos.le
        set p : ℕ := Nat.floor ((q : ℝ) * α)
        have hp_le : (p : ℝ) ≤ (q : ℝ) * α := Nat.floor_le (mul_nonneg hq_pos.le hα_nn)
        have hp_gt : (q : ℝ) * α - 1 < (p : ℝ) := by
          have := Nat.lt_floor_add_one ((q : ℝ) * α)
          linarith only [this]
        let Ann : Set ℂ := {w : ℂ | r₁ < ‖w - z₀‖ ∧ ‖w - z₀‖ < r₃}
        let ClAnn : Set ℂ := {w : ℂ | r₁ ≤ ‖w - z₀‖ ∧ ‖w - z₀‖ ≤ r₃}
        have hAnn_open : IsOpen Ann :=
          (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
            (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
        have hCl_closed : IsClosed ClAnn :=
          (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
            (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
        have hAnn_sub_Cl : Ann ⊆ ClAnn := fun w hw => ⟨hw.1.le, hw.2.le⟩
        have hcl_sub : closure Ann ⊆ ClAnn := closure_minimal hAnn_sub_Cl hCl_closed
        have hCl_sub_R : ClAnn ⊆ Metric.ball z₀ R := fun w hw => by
          rw [mem_ball, dist_eq_norm]; exact lt_of_le_of_lt hw.2 hr₃R
        have hAnn_bdd : Bornology.IsBounded Ann :=
          isBounded_ball.subset (fun w hw => by rw [mem_ball, dist_eq_norm]; exact hw.2)
        have hnz_Cl : ∀ w ∈ ClAnn, (w - z₀) ^ p ≠ 0 := fun w hw =>
          pow_ne_zero p (norm_ne_zero_iff.mp (lt_of_lt_of_le hr₁ hw.1).ne')
        let g : ℂ → ℂ := fun w => (f w) ^ q * ((w - z₀) ^ p)⁻¹
        have hg_d_Cl : DifferentiableOn ℂ g ClAnn :=
          ((hf.mono hCl_sub_R).pow q).mul
            (((differentiableOn_id.sub (differentiableOn_const z₀)).pow p).inv hnz_Cl)
        have hg_dc : DiffContOnCl ℂ g Ann :=
          ⟨hg_d_Cl.mono hAnn_sub_Cl, hg_d_Cl.continuousOn.mono hcl_sub⟩
        have hfr_bd : ∀ w ∈ frontier Ann, ‖g w‖ ≤ max (M₁ ^ q / r₁ ^ p) (M₃ ^ q / r₃ ^ p) := by
          intro w hw
          have hw_cl : w ∈ ClAnn := hcl_sub hw.1
          have hw_not : w ∉ Ann := by
            have h2 := hw.2
            rwa [hAnn_open.interior_eq] at h2
          have hor : ‖w - z₀‖ = r₁ ∨ ‖w - z₀‖ = r₃ := by
            rcases lt_or_eq_of_le hw_cl.1 with hlt1 | heq1
            · rcases lt_or_eq_of_le hw_cl.2 with hlt3 | heq3
              · exact False.elim (hw_not ⟨hlt1, hlt3⟩)
              · exact Or.inr heq3
            · exact Or.inl heq1.symm
          dsimp [g]
          rw [norm_mul, norm_inv, norm_pow, norm_pow, ← div_eq_mul_inv]
          rcases hor with heq1 | heq3
          · have hfw : ‖f w‖ ≤ M₁ := hb₁ w (by rw [mem_closedBall, dist_eq_norm, heq1])
            rw [heq1]
            exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hfw q)
              (pow_nonneg hr₁.le p)).trans (le_max_left _ _)
          · have hfw : ‖f w‖ ≤ M₃ := hb₃ w (by rw [mem_closedBall, dist_eq_norm, heq3])
            rw [heq3]
            exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hfw q)
              (pow_nonneg hr₃_pos.le p)).trans (le_max_right _ _)
        have hz_Ann : z ∈ Ann := ⟨by rw [hzr₂]; exact hr₁₂, by rw [hzr₂]; exact hr₂₃⟩
        have hg_le := Complex.norm_le_of_forall_mem_frontier_norm_le hAnn_bdd hg_dc hfr_bd
          (subset_closure hz_Ann)
        dsimp [g] at hg_le
        rw [norm_mul, norm_inv, norm_pow, norm_pow, hzr₂, ← div_eq_mul_inv] at hg_le
        have hlhs_pos : 0 < ‖f z‖ ^ q / r₂ ^ p :=
          div_pos (pow_pos hfz_pos q) (pow_pos hr₂_pos p)
        rcases max_choice (M₁ ^ q / r₁ ^ p) (M₃ ^ q / r₃ ^ p) with hmax1 | hmax3
        · rw [hmax1] at hg_le
          have hlg := Real.log_le_log hlhs_pos hg_le
          rw [Real.log_div (pow_ne_zero q hfz_pos.ne') (pow_ne_zero p hr₂_pos.ne'),
            Real.log_div (pow_ne_zero q hM₁.ne') (pow_ne_zero p hr₁.ne'),
            Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlg
          have hsub_r : Real.log r₂ - Real.log r₁ = Real.log (r₂ / r₁) :=
            (Real.log_div hr₂_pos.ne' hr₁.ne').symm
          have h1 : (q : ℝ) * Real.log ‖f z‖ ≤
              (q : ℝ) * Real.log M₁ + (p : ℝ) * Real.log (r₂ / r₁) := by
            linarith only [hlg, congrArg ((p : ℝ) * ·) hsub_r]
          have h2 : (p : ℝ) * Real.log (r₂ / r₁) ≤ ((q : ℝ) * α) * Real.log (r₂ / r₁) :=
            mul_le_mul_of_nonneg_right hp_le hlog21_pos.le
          have hid : Real.log M₁ + α * Real.log (r₂ / r₁) = B := by
            dsimp [B, θ, α]
            rw [Real.log_div hM₃_pos.ne' hM₁.ne']
            field_simp [hlog31_pos.ne']; ring
          have h3 : (q : ℝ) * Real.log ‖f z‖ ≤ (q : ℝ) * B := by
            have hr : (q : ℝ) * Real.log M₁ + ((q : ℝ) * α) * Real.log (r₂ / r₁) =
                (q : ℝ) * (Real.log M₁ + α * Real.log (r₂ / r₁)) := by ring
            rw [hid] at hr
            linarith only [h1, h2, hr]
          have h4 : Real.log ‖f z‖ ≤ B := le_of_mul_le_mul_left h3 hq_pos
          have hnn : 0 ≤ Real.log (r₃ / r₁) / (q : ℝ) := div_nonneg hlog31_pos.le hq_pos.le
          linarith only [h4, hnn]
        · rw [hmax3] at hg_le
          have hlg := Real.log_le_log hlhs_pos hg_le
          rw [Real.log_div (pow_ne_zero q hfz_pos.ne') (pow_ne_zero p hr₂_pos.ne'),
            Real.log_div (pow_ne_zero q hM₃_pos.ne') (pow_ne_zero p hr₃_pos.ne'),
            Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlg
          have hsub_r : Real.log r₃ - Real.log r₂ = Real.log (r₃ / r₂) :=
            (Real.log_div hr₃_pos.ne' hr₂_pos.ne').symm
          have h1 : (q : ℝ) * Real.log ‖f z‖ ≤
              (q : ℝ) * Real.log M₃ - (p : ℝ) * Real.log (r₃ / r₂) := by
            linarith only [hlg, congrArg ((p : ℝ) * ·) hsub_r]
          have h2 : ((q : ℝ) * α - 1) * Real.log (r₃ / r₂) ≤ (p : ℝ) * Real.log (r₃ / r₂) :=
            mul_le_mul_of_nonneg_right hp_gt.le hlog32_pos.le
          have hlog32_le : Real.log (r₃ / r₂) ≤ Real.log (r₃ / r₁) :=
            Real.log_le_log (div_pos hr₃_pos hr₂_pos)
              (div_le_div_of_nonneg_left hr₃_pos.le hr₁ hr₁₂.le)
          have hid : Real.log M₃ - α * Real.log (r₃ / r₂) = B := by
            dsimp [B, θ, α]
            have hr32 : Real.log (r₃ / r₂) = Real.log (r₃ / r₁) - Real.log (r₂ / r₁) := by
              rw [Real.log_div hr₃_pos.ne' hr₂_pos.ne', Real.log_div hr₃_pos.ne' hr₁.ne',
                Real.log_div hr₂_pos.ne' hr₁.ne']
              ring
            rw [hr32, Real.log_div hM₃_pos.ne' hM₁.ne']
            field_simp [hlog31_pos.ne']; ring
          have h3 : (q : ℝ) * Real.log ‖f z‖ ≤ (q : ℝ) * B + Real.log (r₃ / r₁) := by
            have hr : (q : ℝ) * Real.log M₃ - ((q : ℝ) * α - 1) * Real.log (r₃ / r₂) =
                (q : ℝ) * (Real.log M₃ - α * Real.log (r₃ / r₂)) + Real.log (r₃ / r₂) := by ring
            rw [hid] at hr
            linarith only [h1, h2, hr, hlog32_le]
          have h4 : (q : ℝ) * Real.log ‖f z‖ ≤ (q : ℝ) * (B + Real.log (r₃ / r₁) / (q : ℝ)) := by
            have hrq : (q : ℝ) * (B + Real.log (r₃ / r₁) / (q : ℝ)) =
                (q : ℝ) * B + Real.log (r₃ / r₁) := by field_simp [hq_pos.ne']
            linarith only [h3, hrq]
          exact le_of_mul_le_mul_left h4 hq_pos
      by_contra hgt
      push Not at hgt
      set q₀ : ℕ := Nat.ceil (Real.log (r₃ / r₁) / (Real.log ‖f z‖ - B)) + 1
      have hq₀_ge1 : 1 ≤ q₀ := Nat.le_add_left 1 _
      have hq₀_gt : Real.log (r₃ / r₁) / (Real.log ‖f z‖ - B) < (q₀ : ℝ) := by
        dsimp [q₀]; push_cast
        have := Nat.le_ceil (Real.log (r₃ / r₁) / (Real.log ‖f z‖ - B))
        linarith only [this]
      have hdiv_lt : Real.log (r₃ / r₁) / (q₀ : ℝ) < Real.log ‖f z‖ - B := by
        have hpos_d : 0 < Real.log ‖f z‖ - B := sub_pos.mpr hgt
        have hpos_q : (0 : ℝ) < (q₀ : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [div_lt_iff₀ hpos_q]
        have := (div_lt_iff₀ hpos_d).mp hq₀_gt
        linarith only [this, show (q₀ : ℝ) * (Real.log ‖f z‖ - B) = (Real.log ‖f z‖ - B) * (q₀ : ℝ) by ring]
      have hle := hfor_q q₀ hq₀_ge1
      linarith only [hle, hdiv_lt]
  intro z hz
  have hzr₂_le : ‖z - z₀‖ ≤ r₂ := by simpa [mem_closedBall, dist_eq_norm] using hz
  rcases lt_or_eq_of_le hzr₂_le with hlt | heq
  · have hr₂R : r₂ < R := lt_trans hr₂₃ hr₃R
    have hdc : DiffContOnCl ℂ f (Metric.ball z₀ r₂) :=
      ⟨hf.mono (Metric.ball_subset_ball hr₂R.le),
        (hf.mono (closedBall_subset_ball hr₂R)).continuousOn.mono closure_ball_subset_closedBall⟩
    exact Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc
      (fun u hu => hsphere u (frontier_ball_subset_sphere hu))
      (subset_closure (by rw [mem_ball, dist_eq_norm]; exact hlt))
  · exact hsphere z (by rw [mem_sphere, dist_eq_norm]; exact heq)

set_option maxHeartbeats 2400000 in
lemma cayley_borel_caratheodory_deriv
    {G : ℂ → ℂ} {w₀ : ℂ} {ρ η : ℝ} (hρ : 0 < ρ) (hη : 0 < η)
    (hG : DifferentiableOn ℂ G (Metric.ball w₀ ρ))
    (hre : ∀ w ∈ Metric.ball w₀ ρ, |(G w).re| ≤ η) :
    ∀ w ∈ Metric.closedBall w₀ (ρ / 4), ‖deriv G w‖ ≤ 32 * η / ρ := by
  set a : ℝ := (G w₀).re
  have ha_abs : |a| ≤ η := hre w₀ (mem_ball_self hρ)
  have ha_bounds := abs_le.mp ha_abs
  let G₀ : ℂ → ℂ := fun w => G w - ((G w₀).im : ℂ) * Complex.I
  have hG₀_d : DifferentiableOn ℂ G₀ (Metric.ball w₀ ρ) := hG.sub (differentiableOn_const _)
  have hG₀_w₀ : G₀ w₀ = (a : ℂ) := by
    dsimp [G₀, a]; apply Complex.ext <;> simp
  have hG₀_sub : ∀ w : ℂ, G₀ w - (a : ℂ) = G w - G w₀ := fun w => by
    rw [← hG₀_w₀]; dsimp [G₀]; ring
  have hG₀_re : ∀ w ∈ Metric.ball w₀ ρ, (G₀ w).re = (G w).re := fun w _ => by
    dsimp [G₀]; simp
  have hden_nz : ∀ w ∈ Metric.ball w₀ ρ, G₀ w + ((3 * η : ℝ) : ℂ) ≠ 0 := by
    intro w hw h0
    have hre0 := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.zero_re, hG₀_re w hw] at hre0
    have hw_bd := (abs_le.mp (hre w hw)).1
    linarith only [hre0, hw_bd, hη]
  let Q : ℂ → ℂ := fun w => (G₀ w - (a : ℂ)) / (G₀ w + ((3 * η : ℝ) : ℂ))
  have hQ_d : DifferentiableOn ℂ Q (Metric.ball w₀ ρ) :=
    (hG₀_d.sub (differentiableOn_const _)).div (hG₀_d.add (differentiableOn_const _)) hden_nz
  have hQ_w₀ : Q w₀ = 0 := by dsimp [Q]; rw [hG₀_w₀, sub_self, zero_div]
  have hQ_le1 : ∀ w ∈ Metric.ball w₀ ρ, ‖Q w‖ ≤ 1 := by
    intro w hw
    dsimp [Q]
    have hd_pos : 0 < ‖G₀ w + ((3 * η : ℝ) : ℂ)‖ := norm_pos_iff.mpr (hden_nz w hw)
    rw [norm_div, div_le_one hd_pos]
    have hsq : ‖G₀ w + ((3 * η : ℝ) : ℂ)‖ ^ 2 - ‖G₀ w - (a : ℂ)‖ ^ 2 =
        (3 * η + a) * (2 * (G w).re + 3 * η - a) := by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, add_zero, sub_zero, hG₀_re w hw]
      ring
    have hw_bd := abs_le.mp (hre w hw)
    have hnn : 0 ≤ (3 * η + a) * (2 * (G w).re + 3 * η - a) :=
      mul_nonneg (by linarith only [ha_bounds.1, hη]) (by linarith only [hw_bd.1, ha_bounds.2])
    exact (sq_le_sq₀ (norm_nonneg _) hd_pos.le).mp (by linarith only [hsq, hnn])
  have hdsl_d : DifferentiableOn ℂ (dslope Q w₀) (Metric.ball w₀ ρ) :=
    (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self hρ))).mpr hQ_d
  have hr34_pos : 0 < 3 * ρ / 4 := by positivity
  have hr34_lt : 3 * ρ / 4 < ρ := by linarith only [hρ]
  have hdsl_sph : ∀ u ∈ Metric.sphere w₀ (3 * ρ / 4), ‖dslope Q w₀ u‖ ≤ 4 / (3 * ρ) := by
    intro u hu
    have hur : ‖u - w₀‖ = 3 * ρ / 4 := by simpa [mem_sphere, dist_eq_norm] using hu
    have hu_ne : u ≠ w₀ := sub_ne_zero.mp (norm_ne_zero_iff.mp (by rw [hur]; exact hr34_pos.ne'))
    have hu_B : u ∈ Metric.ball w₀ ρ := by rw [mem_ball, dist_eq_norm, hur]; exact hr34_lt
    rw [dslope_of_ne Q hu_ne, slope_def_field, hQ_w₀, sub_zero, norm_div, hur]
    have h1 := hQ_le1 u hu_B
    rw [div_le_iff₀ hr34_pos]
    have hr : 4 / (3 * ρ) * (3 * ρ / 4) = 1 := by field_simp [hρ.ne']
    linarith only [h1, hr]
  have hG_half : ∀ u ∈ Metric.closedBall w₀ (ρ / 2), ‖G u - G w₀‖ ≤ 8 * η := by
    intro u hu
    have hur : ‖u - w₀‖ ≤ ρ / 2 := by simpa [mem_closedBall, dist_eq_norm] using hu
    have hu_34 : u ∈ Metric.ball w₀ (3 * ρ / 4) := by
      rw [mem_ball, dist_eq_norm]; linarith only [hur, hρ]
    have hdc : DiffContOnCl ℂ (dslope Q w₀) (Metric.ball w₀ (3 * ρ / 4)) :=
      ⟨hdsl_d.mono (Metric.ball_subset_ball hr34_lt.le),
        (hdsl_d.mono (closedBall_subset_ball hr34_lt)).continuousOn.mono closure_ball_subset_closedBall⟩
    have hdsl_le := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hdc
      (fun v hv => hdsl_sph v (frontier_ball_subset_sphere hv)) (subset_closure hu_34)
    have hQu_eq : Q u = (u - w₀) * dslope Q w₀ u := by
      have hs := sub_smul_dslope Q w₀ u
      rw [hQ_w₀, sub_zero, smul_eq_mul] at hs
      exact hs.symm
    have hQu_le : ‖Q u‖ ≤ 2 / 3 := by
      rw [hQu_eq, norm_mul]
      calc ‖u - w₀‖ * ‖dslope Q w₀ u‖
          ≤ (ρ / 2) * (4 / (3 * ρ)) :=
            mul_le_mul hur hdsl_le (norm_nonneg _) (by positivity)
        _ = 2 / 3 := by field_simp [hρ.ne']; ring
    have hu_B : u ∈ Metric.ball w₀ ρ := Metric.ball_subset_ball hr34_lt.le hu_34
    have hmul_id : G₀ u - (a : ℂ) = Q u * ((G₀ u - (a : ℂ)) + ((a + 3 * η : ℝ) : ℂ)) := by
      dsimp [Q]
      have hadd : (G₀ u - (a : ℂ)) + ((a + 3 * η : ℝ) : ℂ) = G₀ u + ((3 * η : ℝ) : ℂ) := by
        push_cast; ring
      rw [hadd, div_mul_cancel₀ _ (hden_nz u hu_B)]
    have htri : ‖G₀ u - (a : ℂ)‖ ≤ (2 / 3 : ℝ) * (‖G₀ u - (a : ℂ)‖ + 4 * η) := by
      have h1 := congrArg norm hmul_id
      rw [norm_mul] at h1
      have h2 : ‖(G₀ u - (a : ℂ)) + ((a + 3 * η : ℝ) : ℂ)‖ ≤ ‖G₀ u - (a : ℂ)‖ + 4 * η := by
        calc ‖(G₀ u - (a : ℂ)) + ((a + 3 * η : ℝ) : ℂ)‖
            ≤ ‖G₀ u - (a : ℂ)‖ + ‖((a + 3 * η : ℝ) : ℂ)‖ := norm_add_le _ _
          _ = ‖G₀ u - (a : ℂ)‖ + (a + 3 * η) := by
              rw [Complex.norm_real, Real.norm_of_nonneg (by linarith only [ha_bounds.1, hη])]
          _ ≤ ‖G₀ u - (a : ℂ)‖ + 4 * η := by linarith only [ha_bounds.2]
      calc ‖G₀ u - (a : ℂ)‖ = ‖Q u‖ * ‖(G₀ u - (a : ℂ)) + ((a + 3 * η : ℝ) : ℂ)‖ := h1
        _ ≤ (2 / 3) * (‖G₀ u - (a : ℂ)‖ + 4 * η) :=
            mul_le_mul hQu_le h2 (norm_nonneg _) (by norm_num)
    rw [← hG₀_sub u]
    linarith only [htri]
  intro w hw
  have hwr : ‖w - w₀‖ ≤ ρ / 4 := by simpa [mem_closedBall, dist_eq_norm] using hw
  have hsub_cb : Metric.closedBall w (ρ / 4) ⊆ Metric.closedBall w₀ (ρ / 2) := fun u hu => by
    rw [mem_closedBall, dist_eq_norm] at hu ⊢
    calc ‖u - w₀‖ = ‖(u - w) + (w - w₀)‖ := by ring_nf
      _ ≤ ‖u - w‖ + ‖w - w₀‖ := norm_add_le _ _
      _ ≤ ρ / 2 := by linarith only [hu, hwr]
  have hsub_B : Metric.closedBall w₀ (ρ / 2) ⊆ Metric.ball w₀ ρ :=
    closedBall_subset_ball (by linarith only [hρ])
  let H : ℂ → ℂ := fun u => G u - G w₀
  have hH_d : DifferentiableOn ℂ H (Metric.ball w₀ ρ) := hG.sub (differentiableOn_const _)
  have hdc : DiffContOnCl ℂ H (Metric.ball w (ρ / 4)) :=
    ⟨hH_d.mono (ball_subset_closedBall.trans (hsub_cb.trans hsub_B)),
      (hH_d.mono (hsub_cb.trans hsub_B)).continuousOn.mono closure_ball_subset_closedBall⟩
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity : 0 < ρ / 4) hdc
    (fun u hu => hG_half u (hsub_cb (sphere_subset_closedBall hu)))
  have hd_eq : deriv H w = deriv G w := by
    have h1 := (hG.differentiableAt (isOpen_ball.mem_nhds (hsub_B (hsub_cb (mem_closedBall_self (by positivity)))))).hasDerivAt
    exact (h1.sub_const (G w₀)).deriv
  rw [hd_eq] at hcauchy
  have hrew : 8 * η / (ρ / 4) = 32 * η / ρ := by field_simp [hρ.ne']; ring
  exact hcauchy.trans_eq hrew

set_option maxHeartbeats 800000 in
lemma harmonic_re_L2_to_Linfty
    {G : ℂ → ℂ} {w₀ : ℂ} {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M)
    (hG : DifferentiableOn ℂ G (Metric.ball w₀ r))
    (hG_cont : ContinuousOn G (Metric.closedBall w₀ r))
    (hL2 : (∫ w in Metric.ball w₀ r, ((G w).re) ^ 2) ≤ M) :
    ∀ w ∈ Metric.ball w₀ (r / 2), |(G w).re| ≤ 3 * Real.sqrt M / r := by
  have hint_G : IntegrableOn (fun u => ((G u).re) ^ 2) (Metric.ball w₀ r) volume :=
    (((Complex.continuous_re.comp_continuousOn hG_cont).pow 2).integrableOn_compact
      (isCompact_closedBall w₀ r)).mono_set ball_subset_closedBall
  have hphase_bound : ∀ (H : ℂ → ℂ), DifferentiableOn ℂ H (Metric.ball w₀ r) →
      (∀ u ∈ Metric.ball w₀ r, ((H u).re) ^ 2 = ((G u).re) ^ 2) →
      ∀ w ∈ Metric.ball w₀ (r / 2), max (H w).re 0 ≤ 3 * Real.sqrt M / r := by
    intro H hH hsq_eq w hw
    have hwr : ‖w - w₀‖ < r / 2 := by simpa [mem_ball, dist_eq_norm] using hw
    have hsub_half : Metric.ball w (r / 2) ⊆ Metric.ball w₀ r := fun u hu => by
      rw [mem_ball, dist_eq_norm] at hu ⊢
      calc ‖u - w₀‖ = ‖(u - w) + (w - w₀)‖ := by ring_nf
        _ ≤ ‖u - w‖ + ‖w - w₀‖ := norm_add_le _ _
        _ < r := by linarith only [hu, hwr]
    let v : ℂ → ℝ := fun u => max (H u).re 0
    have hv_ph : IsSubharmonicPhase v w (r / 2) :=
      (isSubharmonicPhase_re_pos_part hH).shift_ball hsub_half
    have hcb3 : Metric.closedBall w (r / 3) ⊆ Metric.ball w (r / 2) :=
      closedBall_subset_ball (by linarith only [hr])
    have hr3_pos : 0 < r / 3 := by positivity
    have hpol := integral_ball_eq_polar w hr3_pos (g := fun u => (v u) ^ 2)
      ((hv_ph.continuousOn.mono hcb3).pow 2)
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have hpt : ∀ ρ ∈ Set.Icc (0 : ℝ) (r / 3),
        2 * Real.pi * (v w) ^ 2 * ρ ≤
          ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (v (w + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ 2 := by
      intro ρ hρ
      rcases eq_or_lt_of_le hρ.1 with rfl | hρ0
      · simp
      · have hsq := hv_ph.circleMeanSq_ge hρ0 (by linarith only [hρ.2, hr] : ρ < r / 2)
        have hcm : 2 * Real.pi * (v w) ^ 2 ≤ circleMeanSq v w ρ := by
          rw [← div_eq_inv_mul, le_div_iff₀ h2pi_pos] at hsq
          linarith only [hsq, show (v w) ^ 2 * (2 * Real.pi) = 2 * Real.pi * (v w) ^ 2 by ring]
        unfold circleMeanSq at hcm
        have hm := mul_le_mul_of_nonneg_left hcm hρ0.le
        linarith only [hm, show ρ * (2 * Real.pi * (v w) ^ 2) = 2 * Real.pi * (v w) ^ 2 * ρ by ring]
    have hint_rhs : IntervalIntegrable (fun ρ =>
        ρ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (v (w + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ^ 2) volume 0 (r / 3) := by
      have hmaps : MapsTo (fun p : ℝ × ℝ => w + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
          (Set.Icc 0 (r / 3) ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.closedBall w (r / 3)) := by
        rintro ⟨ρ, θ⟩ ⟨⟨h1, h2⟩, _⟩
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg h1, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact h2
      have hint_p : Integrable (fun p : ℝ × ℝ =>
          p.1 * (v (w + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))) ^ 2)
          ((volume.restrict (Set.Ioc 0 (r / 3))).prod (volume.restrict (Set.Ioc 0 (2 * Real.pi)))) := by
        rw [Measure.prod_restrict]
        exact ((continuous_fst.continuousOn.mul
          (((hv_ph.continuousOn.mono hcb3).pow 2).comp (by fun_prop) hmaps)).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr3_pos.le]
      refine IntegrableOn.congr_fun hint_p.integral_prod_left (fun ρ _ => ?_) measurableSet_Ioc
      rw [intervalIntegral.integral_of_le h2pi_pos.le, ← MeasureTheory.integral_const_mul]
    have hmono := intervalIntegral.integral_mono_on hr3_pos.le
      ((by fun_prop : Continuous (fun ρ : ℝ => 2 * Real.pi * (v w) ^ 2 * ρ)).intervalIntegrable 0 (r / 3))
      hint_rhs hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    have hint_id : (∫ ρ in (0 : ℝ)..(r / 3), ρ) = (r / 3) ^ 2 / 2 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => s ^ 2 / 2) (f' := fun s => s)
        (fun s _ => by have h := (hasDerivAt_pow 2 s).div_const 2; convert h using 1; ring)
        (continuous_id.intervalIntegrable 0 (r / 3))
      rw [hftc]; ring
    rw [hint_id, ← hpol] at hmono
    have hsub3 : Metric.ball w (r / 3) ⊆ Metric.ball w₀ r :=
      (Metric.ball_subset_ball (by linarith only [hr])).trans hsub_half
    have hint_v3 : IntegrableOn (fun u => (v u) ^ 2) (Metric.ball w (r / 3)) volume :=
      (((hv_ph.continuousOn.mono hcb3).pow 2).integrableOn_compact (isCompact_closedBall w (r / 3))).mono_set
        ball_subset_closedBall
    have hm1 : (∫ u in Metric.ball w (r / 3), (v u) ^ 2) ≤
        ∫ u in Metric.ball w (r / 3), ((G u).re) ^ 2 :=
      setIntegral_mono_on hint_v3 (hint_G.mono_set hsub3) isOpen_ball.measurableSet fun u hu => by
        dsimp [v]
        rw [← hsq_eq u (hsub3 hu)]
        by_cases h0 : 0 ≤ (H u).re
        · rw [max_eq_left h0]
        · push Not at h0; rw [max_eq_right h0.le, zero_pow (by norm_num)]; exact sq_nonneg _
    have hm2 : (∫ u in Metric.ball w (r / 3), ((G u).re) ^ 2) ≤
        ∫ u in Metric.ball w₀ r, ((G u).re) ^ 2 :=
      setIntegral_mono_set hint_G (Eventually.of_forall fun _ => sq_nonneg _)
        (Eventually.of_forall fun _ hx => hsub3 hx)
    have hle_M := (hm1.trans hm2).trans hL2
    have hpi3 : (3 : ℝ) ≤ Real.pi := le_of_lt Real.pi_gt_three
    have hsq_le : (v w) ^ 2 ≤ (3 * Real.sqrt M / r) ^ 2 := by
      have h1 : (r ^ 2 / 9) * (v w) ^ 2 ≤ M := by
        have hnn : 0 ≤ (r / 3) ^ 2 * (v w) ^ 2 := by positivity
        have hm : 1 * ((r / 3) ^ 2 * (v w) ^ 2) ≤ Real.pi * ((r / 3) ^ 2 * (v w) ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith only [hpi3]) hnn
        have hr1 : 2 * Real.pi * (v w) ^ 2 * ((r / 3) ^ 2 / 2) = Real.pi * ((r / 3) ^ 2 * (v w) ^ 2) := by ring
        have hr2 : 1 * ((r / 3) ^ 2 * (v w) ^ 2) = (r ^ 2 / 9) * (v w) ^ 2 := by ring
        linarith only [hm, hmono, hle_M, hr1, hr2]
      rw [div_pow, mul_pow, Real.sq_sqrt hM, le_div_iff₀ (sq_pos_of_pos hr)]
      linarith only [h1, show (v w) ^ 2 * r ^ 2 = 9 * ((r ^ 2 / 9) * (v w) ^ 2) by ring]
    have hnn_v : 0 ≤ v w := le_max_right _ _
    have hnn_r : 0 ≤ 3 * Real.sqrt M / r := by positivity
    nlinarith only [hsq_le, hnn_v, hnn_r]
  intro w hw
  rw [abs_le]
  have hp := hphase_bound G hG (fun _ _ => rfl) w hw
  have hm := hphase_bound (fun u => -G u) hG.neg (fun u _ => by simp) w hw
  simp only [Complex.neg_re] at hm
  exact ⟨by linarith only [le_trans (le_max_left _ _) hm], le_trans (le_max_left _ _) hp⟩

lemma exists_pos_of_dirichletEnergy_pos
    {w : ℂ → ℝ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hpos : 0 < dirichletEnergy w z₀ (r / 2)) :
    ∃ y ∈ Metric.ball z₀ r, 0 < w y := by
  by_contra hno
  push Not at hno
  have hzero : dirichletEnergy w z₀ (r / 2) = 0 := by
    unfold dirichletEnergy circleEnergyDensity
    have h1 : ∀ ρ ∈ Set.uIcc (0 : ℝ) (r / 2),
        ρ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
          phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) = 0 := by
      intro ρ hρ
      rw [Set.uIcc_of_le (by positivity)] at hρ
      have h2 : ∀ θ : ℝ,
          phaseGradSq w (z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = 0 := fun θ => by
        have hz : z₀ + (ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ Metric.ball z₀ r := by
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hρ.1, Complex.norm_exp_ofReal_mul_I, mul_one]
          linarith only [hρ.2, hr]
        unfold phaseGradSq
        split_ifs with hlt
        · exact False.elim ((not_lt.mpr (hno _ hz)) hlt)
        · rfl
      simp_rw [h2, intervalIntegral.integral_zero, mul_zero]
    rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_zero]
  linarith only [hpos, hzero]

lemma posAngleMeasure_pos_of_exists_pos
    {w : ℂ → ℝ} {z₀ : ℂ} {R r : ℝ}
    (hw : IsSubharmonicPhase w z₀ R) (hr0 : 0 < r) (hrR : r < R)
    (hpos : ∃ y ∈ Metric.ball z₀ r, 0 < w y) :
    0 < posAngleMeasure w z₀ r := by
  obtain ⟨α, hα_Icc, hα_pos⟩ := hw.max_principle_pos hr0 hrR hpos
  let g : ℝ → ℝ := fun θ => w (z₀ + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hg_cont : Continuous g :=
    hw.continuousOn.comp_continuous (by fun_prop) fun θ => by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact hrR
  have hg_per : g (2 * Real.pi) = g 0 := by
    dsimp [g]
    have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      have := Complex.exp_two_pi_mul_I
      convert this using 2; push_cast; ring
    rw [h2pi, zero_mul, Complex.exp_zero]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hex_open : ∃ θ₀ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), 0 < g θ₀ := by
    rcases eq_or_lt_of_le hα_Icc.1 with h0 | hgt0
    · have hg0 : 0 < g 0 := by
        change 0 < g α at hα_pos
        rwa [← h0] at hα_pos
      obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := 0)) (g 0 / 2) (half_pos hg0)
      set t := min (δ / 2) Real.pi
      have ht_pos : 0 < t := lt_min (half_pos hδ0) Real.pi_pos
      have ht_lt : t < 2 * Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
      have hdist : dist t 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ0)
      have h1 := hδ hdist
      rw [Real.dist_eq] at h1
      exact ⟨t, ⟨ht_pos, ht_lt⟩, by linarith [(abs_lt.mp h1).1]⟩
    · rcases eq_or_lt_of_le hα_Icc.2 with h2p | hlt2p
      · have hg0 : 0 < g 0 := by
          change 0 < g α at hα_pos
          rw [← hg_per, ← h2p]
          exact hα_pos
        obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := 0)) (g 0 / 2) (half_pos hg0)
        set t := min (δ / 2) Real.pi
        have ht_pos : 0 < t := lt_min (half_pos hδ0) Real.pi_pos
        have ht_lt : t < 2 * Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
        have hdist : dist t 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ0)
        have h1 := hδ hdist
        rw [Real.dist_eq] at h1
        exact ⟨t, ⟨ht_pos, ht_lt⟩, by linarith [(abs_lt.mp h1).1]⟩
      · exact ⟨α, ⟨hgt0, hlt2p⟩, hα_pos⟩
  obtain ⟨θ₀, hθ₀_Ioo, hgθ₀⟩ := hex_open
  obtain ⟨δ, hδ0, hδ⟩ := Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := θ₀)) (g θ₀ / 2) (half_pos hgθ₀)
  set a := max 0 (θ₀ - δ / 2)
  set b := min (2 * Real.pi) (θ₀ + δ / 2)
  have hab : a < b := max_lt (lt_min h2pi_pos (by linarith [hθ₀_Ioo.1]))
    (lt_min (by linarith [hθ₀_Ioo.2]) (by linarith))
  have hsub : Set.Ioo a b ⊆ {θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | 0 < g θ} := by
    intro θ hθ
    have h1 : 0 < θ := lt_of_le_of_lt (le_max_left _ _) hθ.1
    have h2 : θ < 2 * Real.pi := lt_of_lt_of_le hθ.2 (min_le_left _ _)
    have hd : dist θ θ₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      have ha_ge : θ₀ - δ / 2 ≤ a := le_max_right _ _
      have hb_le : b ≤ θ₀ + δ / 2 := min_le_right _ _
      exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have h3 := hδ hd
    rw [Real.dist_eq] at h3
    exact ⟨⟨h1, h2⟩, by linarith [(abs_lt.mp h3).1]⟩
  unfold posAngleMeasure
  change 0 < volume.real {θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | 0 < g θ}
  have hfin : volume {θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | 0 < g θ} ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
      (measure_mono fun _ h => h.1)
  have hle : volume.real (Set.Ioo a b) ≤ volume.real {θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) | 0 < g θ} :=
    ENNReal.toReal_mono hfin (measure_mono hsub)
  have hv_ab : volume.real (Set.Ioo a b) = b - a := by
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hab).le]
  rw [hv_ab] at hle
  linarith only [hle, hab]

set_option maxHeartbeats 1600000 in
lemma wirtinger_radial_homogeneity_circle
    {w₁ w₂ : ℂ → ℝ} {z₀ : ℂ} {R r ε : ℝ}
    (hw₁ : IsSubharmonicPhase w₁ z₀ R) (hw₂ : IsSubharmonicPhase w₂ z₀ R)
    (hdisj : ∀ z ∈ Metric.ball z₀ R, w₁ z * w₂ z = 0)
    (hr0 : 0 < r) (hrR : r < R) (hε : 0 < ε)
    (hpos₁ : ∃ y₁ ∈ Metric.ball z₀ r, 0 < w₁ y₁)
    (hpos₂ : ∃ y₂ ∈ Metric.ball z₀ r, 0 < w₂ y₂)
    (hI₁_pos : 0 < dirichletEnergy (regPhase ε w₁) z₀ r)
    (hI₂_pos : 0 < dirichletEnergy (regPhase ε w₂) z₀ r) :
    let v := regPhase ε w₁
    let H : ℂ → ℝ := fun w => ((w - z₀).re * partialX v w + (w - z₀).im * partialY v w - v w) ^ 2
    r * (∫ φ in (0 : ℝ)..(2 * Real.pi), H (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) ≤
      (16 * r ^ 2 * dirichletEnergy (regPhase ε w₁) z₀ r) *
        (circleEnergyDensity (regPhase ε w₁) z₀ r / dirichletEnergy (regPhase ε w₁) z₀ r +
         circleEnergyDensity (regPhase ε w₂) z₀ r / dirichletEnergy (regPhase ε w₂) z₀ r - 4 / r) := by
  intro v H
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  set θ₁ : ℝ := posAngleMeasure w₁ z₀ r
  set θ₂ : ℝ := posAngleMeasure w₂ z₀ r
  have hθ₁_pos : 0 < θ₁ := posAngleMeasure_pos_of_exists_pos hw₁ hr0 hrR hpos₁
  have hθ₂_pos : 0 < θ₂ := posAngleMeasure_pos_of_exists_pos hw₂ hr0 hrR hpos₂
  have hθ_sum : θ₁ + θ₂ ≤ 2 * Real.pi := by
    let ws : Fin 2 → ℂ → ℝ := ![w₁, w₂]
    have hws : ∀ i, IsSubharmonicPhase (ws i) z₀ R := fun i => by fin_cases i <;> assumption
    have hws_disj : ∀ i j, i ≠ j → ∀ z ∈ Metric.ball z₀ R, ws i z * ws j z = 0 := by
      intro i j hij z hz
      fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · exact hdisj z hz
      · rw [mul_comm]; exact hdisj z hz
      · exact False.elim (hij rfl)
    have hs := posAngleMeasure_sum_le hws hws_disj hr0 hrR
    simpa [Fin.sum_univ_two, ws, θ₁, θ₂] using hs
  have h2pi_sub_pos : 0 < 2 * Real.pi - θ₁ := by linarith only [hθ_sum, hθ₂_pos]
  obtain ⟨α₁, _, hα₁_pos⟩ := hw₁.max_principle_pos hr0 hrR hpos₁
  obtain ⟨α₂, _, hα₂_pos⟩ := hw₂.max_principle_pos hr0 hrR hpos₂
  have hball_φ : ∀ φ : ℝ, z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) ∈ Metric.ball z₀ R := fun φ => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hrR
  have hw₂_zero : w₂ (z₀ + (r : ℂ) * Complex.exp ((α₁ : ℂ) * Complex.I)) = 0 :=
    (mul_eq_zero.mp (hdisj _ (hball_φ α₁))).resolve_left hα₁_pos.ne'
  have hw₁_zero : w₁ (z₀ + (r : ℂ) * Complex.exp ((α₂ : ℂ) * Complex.I)) = 0 :=
    (mul_eq_zero.mp (hdisj _ (hball_φ α₂))).resolve_right hα₂_pos.ne'
  set I₁ : ℝ := dirichletEnergy v z₀ r
  set e₁ : ℝ := circleEnergyDensity v z₀ r
  set I₂ : ℝ := dirichletEnergy (regPhase ε w₂) z₀ r
  set e₂ : ℝ := circleEnergyDensity (regPhase ε w₂) z₀ r
  have hw₂_wirt := reg_circle_energy_flux_wirtinger hw₂ hr0 hrR h2pi_sub_pos hε
    ⟨α₁, hw₂_zero⟩ (by linarith only [hθ_sum] : θ₂ ≤ 2 * Real.pi - θ₁)
  have he₂_ratio : 2 * Real.pi / (2 * Real.pi - θ₁) ≤ r * e₂ / I₂ := by
    rw [div_le_div_iff₀ h2pi_sub_pos hI₂_pos]
    have hw₂_wirt' : I₂ ≤ ((2 * Real.pi - θ₁) * r / (2 * Real.pi)) * e₂ := hw₂_wirt
    have hm := mul_le_mul_of_nonneg_left hw₂_wirt' h2pi_pos.le
    have hr : (2 * Real.pi) * (((2 * Real.pi - θ₁) * r / (2 * Real.pi)) * e₂) =
        r * e₂ * (2 * Real.pi - θ₁) := by field_simp [Real.pi_pos.ne']
    rw [hr] at hm
    linarith only [hm]
  obtain ⟨hcd, hbounds, _, hlap⟩ := hw₁.reg_properties hε
  have hcore := c2_subharmonic_core_bounds hcd (fun z hz => (hbounds z hz).1) hlap
  have hflux := hcore.2.1 r hr0 hrR
  let f : ℝ → ℝ := fun φ => v (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
  let f' : ℝ → ℝ := fun φ =>
    r * (-Real.sin φ * partialX v (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) +
         Real.cos φ * partialY v (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
  let g : ℝ → ℝ := fun φ =>
    r * (Real.cos φ * partialX v (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) +
         Real.sin φ * partialY v (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ v) (Metric.ball z₀ R) := fun z hz =>
    ((hcd.contDiffAt (isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
  have hvx_c : ContinuousOn (partialX v) (Metric.ball z₀ R) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn
  have hvy_c : ContinuousOn (partialY v) (Metric.ball z₀ R) :=
    ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn
  have hcurve : Continuous (fun φ : ℝ => z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) := by fun_prop
  have hf_c : Continuous f := hcd.continuousOn.comp_continuous hcurve hball_φ
  have hf'_c : Continuous f' :=
    continuous_const.mul ((Real.continuous_sin.neg.mul (hvx_c.comp_continuous hcurve hball_φ)).add
      (Real.continuous_cos.mul (hvy_c.comp_continuous hcurve hball_φ)))
  have hg_c : Continuous g :=
    continuous_const.mul ((Real.continuous_cos.mul (hvx_c.comp_continuous hcurve hball_φ)).add
      (Real.continuous_sin.mul (hvy_c.comp_continuous hcurve hball_φ)))
  have h2pi_exp : ∀ φ : ℝ, Complex.exp (((φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((φ : ℂ) * Complex.I) := fun φ => by
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    have h2pi : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      have := Complex.exp_two_pi_mul_I
      convert this using 2; push_cast; ring
    rw [h2pi, mul_one]
  have hf_per : Function.Periodic f (2 * Real.pi) := fun φ => by dsimp [f]; rw [h2pi_exp]
  have hf'_per : Function.Periodic f' (2 * Real.pi) := fun φ => by
    dsimp [f']; rw [h2pi_exp, Real.sin_add_two_pi, Real.cos_add_two_pi]
  have hmeas_shift : volume.real {φ ∈ Set.Ioo α₂ (α₂ + 2 * Real.pi) | 0 < f φ} ≤ θ₁ := by
    have hsub1 : {φ ∈ Set.Ioo α₂ (α₂ + 2 * Real.pi) | 0 < f φ} ⊆
        {φ ∈ Set.Ioo α₂ (α₂ + 2 * Real.pi) | 0 < w₁ (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} :=
      fun φ hφ => ⟨hφ.1, lt_of_lt_of_le hφ.2 (hbounds _ (hball_φ φ)).2⟩
    let ind : ℝ → ℝ := fun φ => if 0 < w₁ (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) then 1 else 0
    have hind_per : Function.Periodic ind (2 * Real.pi) := fun φ => by dsimp [ind]; rw [h2pi_exp]
    have hopen_set : IsOpen {φ : ℝ | 0 < w₁ (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} :=
      isOpen_lt continuous_const (hw₁.continuousOn.comp_continuous hcurve hball_φ)
    have hind_int_eq : ∀ a : ℝ,
        (∫ φ in a..(a + 2 * Real.pi), ind φ) =
          volume.real {φ ∈ Set.Ioo a (a + 2 * Real.pi) |
            0 < w₁ (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} := by
      intro a
      rw [intervalIntegral.integral_of_le (by linarith only [h2pi_pos]),
        ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      have hS_eq : {φ ∈ Set.Ioo a (a + 2 * Real.pi) |
            0 < w₁ (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} =
          Set.Ioo a (a + 2 * Real.pi) ∩ {φ : ℝ | 0 < w₁ (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} := by
        ext φ; simp
      have hset_eq : (Set.Ioo a (a + 2 * Real.pi)).indicator ind =
          (Set.Ioo a (a + 2 * Real.pi) ∩ {φ : ℝ | 0 < w₁ (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))}).indicator
            (fun _ => (1 : ℝ)) := by
        ext φ
        by_cases h1 : φ ∈ Set.Ioo a (a + 2 * Real.pi)
        · by_cases h2 : 0 < w₁ (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
          · have h12 : φ ∈ Set.Ioo a (a + 2 * Real.pi) ∩ {φ : ℝ | 0 < w₁ (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} := ⟨h1, h2⟩
            rw [Set.indicator_of_mem h1, Set.indicator_of_mem h12]; simp [ind, h2]
          · have hnot12 : φ ∉ Set.Ioo a (a + 2 * Real.pi) ∩ {φ : ℝ | 0 < w₁ (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} :=
              fun h => h2 h.2
            rw [Set.indicator_of_mem h1, Set.indicator_of_notMem hnot12]; simp [ind, h2]
        · have hnot12 : φ ∉ Set.Ioo a (a + 2 * Real.pi) ∩ {φ : ℝ | 0 < w₁ (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} :=
            fun h => h1 h.1
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem hnot12]
      rw [hS_eq, ← MeasureTheory.integral_indicator measurableSet_Ioo, hset_eq,
        MeasureTheory.integral_indicator (isOpen_Ioo.inter hopen_set).measurableSet,
        MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
    have hvol_eq : volume.real {φ ∈ Set.Ioo α₂ (α₂ + 2 * Real.pi) |
          0 < w₁ (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} = θ₁ := by
      rw [← hind_int_eq α₂, hind_per.intervalIntegral_add_eq α₂ 0, hind_int_eq 0, zero_add]
      rfl
    have hfin : volume {φ ∈ Set.Ioo α₂ (α₂ + 2 * Real.pi) |
          0 < w₁ (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))} ≠ ⊤ :=
      ne_top_of_le_ne_top (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        (measure_mono fun _ h => h.1)
    exact (ENNReal.toReal_mono hfin (measure_mono hsub1)).trans hvol_eq.le
  have hf_α₂ : f α₂ = 0 := by
    dsimp [f, v, regPhase, smoothPosApprox]
    rw [hw₁_zero]
    exact if_pos hε.le
  have hf_α₂_2pi : f (α₂ + 2 * Real.pi) = 0 := by rw [hf_per α₂, hf_α₂]
  have hwirt_raw := wirtinger_open_subset_interval (by linarith only [h2pi_pos] : α₂ < α₂ + 2 * Real.pi) hθ₁_pos
    (fun φ _ => (hbounds _ (hball_φ φ)).1)
    (fun φ _ => hasDerivAt_polar_angular ((hcd.contDiffAt (isOpen_ball.mem_nhds (hball_φ φ))).differentiableAt (by norm_num)))
    hf'_c.continuousOn hf_α₂ hf_α₂_2pi hmeas_shift
  have hwirt0 : (∫ φ in (0 : ℝ)..(2 * Real.pi), f φ ^ 2) ≤
      (θ₁ / Real.pi) ^ 2 * (∫ φ in (0 : ℝ)..(2 * Real.pi), f' φ ^ 2) := by
    have hp1 := (show Function.Periodic (fun φ => f φ ^ 2) (2 * Real.pi) from
      fun φ => by dsimp; rw [hf_per φ]).intervalIntegral_add_eq α₂ 0
    have hp2 := (show Function.Periodic (fun φ => f' φ ^ 2) (2 * Real.pi) from
      fun φ => by dsimp; rw [hf'_per φ]).intervalIntegral_add_eq α₂ 0
    rw [hp1, hp2, zero_add] at hwirt_raw
    exact hwirt_raw
  have hwirt_inv : (Real.pi / θ₁) ^ 2 * (∫ φ in (0 : ℝ)..(2 * Real.pi), f φ ^ 2) ≤
      ∫ φ in (0 : ℝ)..(2 * Real.pi), f' φ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hwirt0 (sq_nonneg (Real.pi / θ₁))
    have hc : (Real.pi / θ₁) ^ 2 * ((θ₁ / Real.pi) ^ 2 * (∫ φ in (0 : ℝ)..(2 * Real.pi), f' φ ^ 2)) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), f' φ ^ 2 := by
      field_simp [Real.pi_pos.ne', hθ₁_pos.ne']
    rwa [hc] at hm
  have hflux_fg : I₁ ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ * g φ := by
    have h1 : r * (∫ φ in (0 : ℝ)..(2 * Real.pi),
          v (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
            (Real.cos φ * partialX v (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) +
             Real.sin φ * partialY v (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ * g φ := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun φ _ => by dsimp [f, g]; ring
    exact hflux.trans_eq h1
  have he₁_eq : (∫ φ in (0 : ℝ)..(2 * Real.pi), g φ ^ 2) + (∫ φ in (0 : ℝ)..(2 * Real.pi), f' φ ^ 2) =
      r * e₁ := by
    have hig2 : IntervalIntegrable (fun φ => g φ ^ 2) volume 0 (2 * Real.pi) :=
      (Continuous.pow hg_c 2).intervalIntegrable 0 (2 * Real.pi)
    have hif'2 : IntervalIntegrable (fun φ => f' φ ^ 2) volume 0 (2 * Real.pi) :=
      (Continuous.pow hf'_c 2).intervalIntegrable 0 (2 * Real.pi)
    rw [← intervalIntegral.integral_add hig2 hif'2]
    dsimp [e₁, circleEnergyDensity]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have hz := hball_φ φ
    set z : ℂ := z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)
    have hphase_eq : phaseGradSq v z = gradSqReal v z := by
      unfold phaseGradSq; split_ifs with hpos
      · rfl
      · have hv0 : v z = 0 := le_antisymm (not_lt.mp hpos) (hbounds z hz).1
        have hmin : IsLocalMin v z := by
          filter_upwards [isOpen_ball.mem_nhds hz] with u hu
          rw [hv0]; exact (hbounds u hu).1
        simp [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]
    rw [hphase_eq, gradSqReal]
    have hid := polar_grad_sq_eq φ (partialX v z) (partialY v z)
    dsimp [g, f']
    linear_combination r ^ 2 * hid
  have hH_eq_gf : (∫ φ in (0 : ℝ)..(2 * Real.pi), H (z₀ + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), (g φ - f φ) ^ 2 := by
    refine intervalIntegral.integral_congr fun φ _ => ?_
    dsimp only [H, g, f]
    congr 1
    rw [add_sub_cancel_left]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  rw [hH_eq_gf]
  set κ : ℝ := Real.pi / θ₁
  have hκ_pos : 0 < κ := div_pos Real.pi_pos hθ₁_pos
  set D : ℝ := ∫ φ in (0 : ℝ)..(2 * Real.pi), (g φ - f φ) ^ 2
  have hD_nn : 0 ≤ D := intervalIntegral.integral_nonneg h2pi_pos.le fun _ _ => sq_nonneg _
  have hg2_nn : 0 ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ ^ 2 :=
    intervalIntegral.integral_nonneg h2pi_pos.le fun _ _ => sq_nonneg _
  have hrem_κ : (∫ φ in (0 : ℝ)..(2 * Real.pi), (g φ - κ * f φ) ^ 2) ≤ r * e₁ - 2 * κ * I₁ := by
    have hexp : (fun φ => (g φ - κ * f φ) ^ 2) =
        fun φ => (g φ ^ 2 - 2 * κ * (f φ * g φ)) + κ ^ 2 * f φ ^ 2 := by
      ext φ; ring
    have hi_g2 : IntervalIntegrable (fun φ => g φ ^ 2) volume 0 (2 * Real.pi) :=
      (Continuous.pow hg_c 2).intervalIntegrable 0 (2 * Real.pi)
    have hi_fg : IntervalIntegrable (fun φ => 2 * κ * (f φ * g φ)) volume 0 (2 * Real.pi) :=
      ((hf_c.mul hg_c).const_mul (2 * κ)).intervalIntegrable 0 (2 * Real.pi)
    have hi_f2 : IntervalIntegrable (fun φ => κ ^ 2 * f φ ^ 2) volume 0 (2 * Real.pi) :=
      ((Continuous.pow hf_c 2).const_mul (κ ^ 2)).intervalIntegrable 0 (2 * Real.pi)
    rw [hexp, intervalIntegral.integral_add (hi_g2.sub hi_fg) hi_f2,
      intervalIntegral.integral_sub hi_g2 hi_fg,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hm_fg := mul_le_mul_of_nonneg_left hflux_fg (by positivity : 0 ≤ 2 * κ)
    dsimp [κ] at hwirt_inv ⊢
    linarith only [hwirt_inv, hm_fg, he₁_eq]
  have h1mk_f2 : (1 - κ) ^ 2 * (∫ φ in (0 : ℝ)..(2 * Real.pi), f φ ^ 2) ≤
      ((θ₁ - Real.pi) / Real.pi) ^ 2 * (r * e₁) := by
    have h1 : (1 - κ) ^ 2 * (∫ φ in (0 : ℝ)..(2 * Real.pi), f φ ^ 2) =
        ((θ₁ - Real.pi) / Real.pi) ^ 2 * ((Real.pi / θ₁) ^ 2 * (∫ φ in (0 : ℝ)..(2 * Real.pi), f φ ^ 2)) := by
      dsimp [κ]; field_simp [Real.pi_pos.ne', hθ₁_pos.ne']
    rw [h1]
    have hf'2_le : (∫ φ in (0 : ℝ)..(2 * Real.pi), f' φ ^ 2) ≤ r * e₁ := by
      linarith only [he₁_eq, hg2_nn]
    exact mul_le_mul_of_nonneg_left (hwirt_inv.trans hf'2_le) (sq_nonneg _)
  have hD_split : D ≤ 2 * (r * e₁ - (2 * Real.pi / θ₁) * I₁) +
      2 * ((θ₁ - Real.pi) / Real.pi) ^ 2 * (r * e₁) := by
    have hpt : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        (g φ - f φ) ^ 2 ≤ 2 * (g φ - κ * f φ) ^ 2 + 2 * ((1 - κ) ^ 2 * f φ ^ 2) := fun φ _ => by
      have hid : 2 * (g φ - κ * f φ) ^ 2 + 2 * ((1 - κ) ^ 2 * f φ ^ 2) - (g φ - f φ) ^ 2 =
          ((g φ - κ * f φ) - (κ - 1) * f φ) ^ 2 := by ring
      have hnn : 0 ≤ ((g φ - κ * f φ) - (κ - 1) * f φ) ^ 2 := sq_nonneg _
      linarith only [hid, hnn]
    have hi0 : IntervalIntegrable (fun φ => (g φ - f φ) ^ 2) volume 0 (2 * Real.pi) :=
      (Continuous.pow (hg_c.sub hf_c) 2).intervalIntegrable 0 (2 * Real.pi)
    have hi1 : IntervalIntegrable (fun φ => 2 * (g φ - κ * f φ) ^ 2) volume 0 (2 * Real.pi) :=
      ((Continuous.pow (hg_c.sub (hf_c.const_mul κ)) 2).const_mul 2).intervalIntegrable 0 (2 * Real.pi)
    have hi2 : IntervalIntegrable (fun φ => 2 * ((1 - κ) ^ 2 * f φ ^ 2)) volume 0 (2 * Real.pi) :=
      (((Continuous.pow hf_c 2).const_mul ((1 - κ) ^ 2)).const_mul 2).intervalIntegrable 0 (2 * Real.pi)
    have hm := intervalIntegral.integral_mono_on h2pi_pos.le hi0 (hi1.add hi2) hpt
    rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hm
    have h2k : 2 * κ * I₁ = (2 * Real.pi / θ₁) * I₁ := by dsimp [κ]; ring
    rw [h2k] at hrem_κ
    have hm1 := mul_le_mul_of_nonneg_left hrem_κ (by norm_num : (0 : ℝ) ≤ 2)
    have hm2 := mul_le_mul_of_nonneg_left h1mk_f2 (by norm_num : (0 : ℝ) ≤ 2)
    have hr2 : 2 * (((θ₁ - Real.pi) / Real.pi) ^ 2 * (r * e₁)) =
        2 * ((θ₁ - Real.pi) / Real.pi) ^ 2 * (r * e₁) := by ring
    dsimp [D]
    linarith only [hm, hm1, hm2, hr2]
  have hD_le_16 : D ≤ 16 * I₁ * (r * e₁ / I₁ + r * e₂ / I₂ - 4) := by
    by_cases hre1 : r * e₁ ≤ 4 * I₁
    · have hθ_prod : θ₁ * (2 * Real.pi - θ₁) ≤ Real.pi ^ 2 := by
        have : Real.pi ^ 2 - θ₁ * (2 * Real.pi - θ₁) = (θ₁ - Real.pi) ^ 2 := by ring
        nlinarith only [this, sq_nonneg (θ₁ - Real.pi)]
      have hθ_alg : 4 * ((θ₁ - Real.pi) / Real.pi) ^ 2 ≤
          2 * Real.pi / θ₁ + 2 * Real.pi / (2 * Real.pi - θ₁) - 4 := by
        have h1 : 2 * Real.pi / θ₁ + 2 * Real.pi / (2 * Real.pi - θ₁) - 4 =
            4 * (θ₁ - Real.pi) ^ 2 / (θ₁ * (2 * Real.pi - θ₁)) := by
          field_simp [hθ₁_pos.ne', h2pi_sub_pos.ne']; ring
        rw [h1, div_pow, ← mul_div_assoc]
        exact div_le_div_of_nonneg_left (by positivity) (mul_pos hθ₁_pos h2pi_sub_pos) hθ_prod
      have hm1 : 2 * ((θ₁ - Real.pi) / Real.pi) ^ 2 * (r * e₁) ≤
          2 * (2 * Real.pi / θ₁ + r * e₂ / I₂ - 4) * I₁ := by
        have ha : 2 * ((θ₁ - Real.pi) / Real.pi) ^ 2 * (r * e₁) ≤
            8 * ((θ₁ - Real.pi) / Real.pi) ^ 2 * I₁ := by
          have := mul_le_mul_of_nonneg_left hre1 (by positivity : 0 ≤ 2 * ((θ₁ - Real.pi) / Real.pi) ^ 2)
          linarith only [this, show 2 * ((θ₁ - Real.pi) / Real.pi) ^ 2 * (4 * I₁) =
            8 * ((θ₁ - Real.pi) / Real.pi) ^ 2 * I₁ by ring]
        have hb : 8 * ((θ₁ - Real.pi) / Real.pi) ^ 2 * I₁ ≤
            2 * (2 * Real.pi / θ₁ + r * e₂ / I₂ - 4) * I₁ :=
          mul_le_mul_of_nonneg_right (by linarith only [hθ_alg, he₂_ratio]) hI₁_pos.le
        exact ha.trans hb
      have h2_le : D ≤ 2 * I₁ * (r * e₁ / I₁ + r * e₂ / I₂ - 4) := by
        have hr : 2 * (r * e₁ - (2 * Real.pi / θ₁) * I₁) + 2 * (2 * Real.pi / θ₁ + r * e₂ / I₂ - 4) * I₁ =
            2 * I₁ * (r * e₁ / I₁ + r * e₂ / I₂ - 4) := by
          field_simp [hI₁_pos.ne']; ring
        linarith only [hD_split, hm1, hr]
      have hnn_rhs : 0 ≤ r * e₁ / I₁ + r * e₂ / I₂ - 4 := by
        have : 0 ≤ 2 * I₁ * (r * e₁ / I₁ + r * e₂ / I₂ - 4) := hD_nn.trans h2_le
        exact nonneg_of_mul_nonneg_right this (by positivity)
      have h16 : 2 * I₁ * (r * e₁ / I₁ + r * e₂ / I₂ - 4) ≤ 16 * I₁ * (r * e₁ / I₁ + r * e₂ / I₂ - 4) := by
        nlinarith only [hI₁_pos, hnn_rhs]
      exact h2_le.trans h16
    · push Not at hre1
      have hsq_le1 : ((θ₁ - Real.pi) / Real.pi) ^ 2 ≤ 1 := by
        rw [div_pow, div_le_one (sq_pos_of_pos Real.pi_pos)]
        have h1 : -Real.pi < θ₁ - Real.pi := by linarith only [hθ₁_pos]
        have h2 : θ₁ - Real.pi < Real.pi := by linarith only [h2pi_sub_pos]
        nlinarith only [h1, h2]
      have hre1_pos : 0 < r * e₁ := lt_trans (by positivity) hre1
      have hD_le_4 : D ≤ 4 * (r * e₁) := by
        have hm := mul_le_mul_of_nonneg_right hsq_le1 hre1_pos.le
        have hnn_sub : 0 ≤ (2 * Real.pi / θ₁) * I₁ := by positivity
        nlinarith only [hD_split, hm, hnn_sub]
      have he₂_ge1 : 1 ≤ r * e₂ / I₂ := by
        have h1 : 1 ≤ 2 * Real.pi / (2 * Real.pi - θ₁) :=
          (one_le_div h2pi_sub_pos).mpr (by linarith only [hθ₁_pos])
        exact h1.trans he₂_ratio
      have h16_eq : 16 * I₁ * (r * e₁ / I₁ + r * e₂ / I₂ - 4) =
          16 * (r * e₁) + 16 * I₁ * (r * e₂ / I₂) - 64 * I₁ := by
        field_simp [hI₁_pos.ne']; ring
      rw [h16_eq]
      have hm_e₂ : 16 * I₁ ≤ 16 * I₁ * (r * e₂ / I₂) := by
        nlinarith only [he₂_ge1, hI₁_pos]
      linarith only [hD_le_4, hm_e₂, hre1]
  have hm_r := mul_le_mul_of_nonneg_left hD_le_16 hr0.le
  have hr_rhs : r * (16 * I₁ * (r * e₁ / I₁ + r * e₂ / I₂ - 4)) =
      (16 * r ^ 2 * I₁) * (e₁ / I₁ + e₂ / I₂ - 4 / r) := by
    field_simp [hr0.ne', hI₁_pos.ne', hI₂_pos.ne']
  dsimp [D] at hm_r
  rwa [hr_rhs] at hm_r

set_option maxHeartbeats 2400000 in
lemma radial_homogeneity_subball_L2
    {w₁ w₂ : ℂ → ℝ} {L₁ : ℂ → ℂ} {b_d w_star : ℂ} {s₁ s₂ r_star R : ℝ}
    (hw₁ : IsSubharmonicPhase w₁ b_d R) (hw₂ : IsSubharmonicPhase w₂ b_d R)
    (hdisj : ∀ z ∈ Metric.ball b_d R, w₁ z * w₂ z = 0)
    (hs₁_pos : 0 < s₁) (hs₁₂ : 2 * s₁ < s₂) (hs₂R : s₂ < R)
    (hr_star : 0 < r_star)
    (hpos₁ : ∃ y₁ ∈ Metric.ball b_d s₁, 0 < w₁ y₁)
    (hpos₂ : ∃ y₂ ∈ Metric.ball b_d s₁, 0 < w₂ y₂)
    (hI₁_s₁ : 0 < dirichletEnergy w₁ b_d s₁)
    (hI₂_s₁ : 0 < dirichletEnergy w₂ b_d s₁)
    (hL₁_d : DifferentiableOn ℂ L₁ (Metric.ball b_d R))
    (hw₁_eq_L₁ : ∀ w ∈ Metric.ball b_d R, w₁ w = max (L₁ w).re 0)
    (hcb_w_sub : Metric.closedBall w_star r_star ⊆ Metric.ball b_d s₂)
    (hsub_ann : ∀ w ∈ Metric.ball w_star r_star, 2 * s₁ < ‖w - b_d‖)
    (hL₁_pos_sub : ∀ w ∈ Metric.ball w_star r_star, (1 / 24000 : ℝ) ≤ (L₁ w).re) :
    let J := fun r => dirichletEnergy w₁ b_d r * dirichletEnergy w₂ b_d r / r ^ 4
    (∫ w in Metric.ball w_star r_star, (((w - b_d) * deriv L₁ w - L₁ w).re) ^ 2) ≤
      (32 * s₂ ^ 2 * dirichletEnergy w₁ b_d s₂) * Real.log (J s₂ / J s₁) := by
  intro J
  have hs₁_lt_s₂ : s₁ < s₂ := by linarith only [hs₁_pos, hs₁₂]
  have hs₂_pos : 0 < s₂ := lt_trans hs₁_pos hs₁_lt_s₂
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  let G : ℂ → ℂ := fun w => (w - b_d) * deriv L₁ w - L₁ w
  have hL₁_an : AnalyticOnNhd ℂ L₁ (Metric.ball b_d R) := hL₁_d.analyticOnNhd isOpen_ball
  have hG_d_R : DifferentiableOn ℂ G (Metric.ball b_d R) :=
    ((differentiableOn_id.sub (differentiableOn_const b_d)).mul hL₁_an.deriv.differentiableOn).sub hL₁_d
  have hcb_w_sub_R : Metric.closedBall w_star r_star ⊆ Metric.ball b_d R :=
    hcb_w_sub.trans (Metric.ball_subset_ball hs₂R.le)
  have hball_w_sub_s₂ : Metric.ball w_star r_star ⊆ Metric.ball b_d s₂ :=
    ball_subset_closedBall.trans hcb_w_sub
  have hint_Gre : IntegrableOn (fun w => ((G w).re) ^ 2) (Metric.ball w_star r_star) volume :=
    (((Complex.continuous_re.comp_continuousOn (hG_d_R.continuousOn.mono hcb_w_sub_R)).pow 2).integrableOn_compact
      (isCompact_closedBall w_star r_star)).mono_set ball_subset_closedBall
  have hvol_w : volume.real (Metric.ball w_star r_star) = Real.pi * r_star ^ 2 := by
    rw [Measure.real, Complex.volume_ball, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr_star.le, ENNReal.coe_toReal, NNReal.coe_real_pi]; ring
  have hball_w_fin : volume (Metric.ball w_star r_star) ≠ ⊤ := by
    rw [Complex.volume_ball]
    exact (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.coe_lt_top).ne
  let χ : ℝ → ℝ := fun r => max 0 (min 1 ((r - s₁) / s₁))
  have hχ_cont : Continuous χ :=
    continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const s₁))
  have hχ_nn : ∀ r : ℝ, 0 ≤ χ r := fun _ => le_max_left _ _
  have hχ_le1 : ∀ r : ℝ, χ r ≤ 1 := fun _ => max_le zero_le_one (min_le_left _ _)
  have hχ_zero : ∀ r : ℝ, r ≤ s₁ → χ r = 0 := fun r hr => by
    dsimp [χ]
    have h1 : (r - s₁) / s₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith only [hr]) hs₁_pos.le
    rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1]
  have hχ_one : ∀ r : ℝ, 2 * s₁ ≤ r → χ r = 1 := fun r hr => by
    dsimp [χ]
    have h1 : 1 ≤ (r - s₁) / s₁ := (one_le_div hs₁_pos).mpr (by linarith only [hr])
    rw [min_eq_left h1, max_eq_right zero_le_one]
  have hlim₁_s₁ := (hw₁.reg_tendsto_all hs₁_pos (lt_trans hs₁_lt_s₂ hs₂R)).2.2.2.1
  have hlim₁_s₂ := (hw₁.reg_tendsto_all hs₂_pos hs₂R).2.2.2.1
  have hlim₂_s₁ := (hw₂.reg_tendsto_all hs₁_pos (lt_trans hs₁_lt_s₂ hs₂R)).2.2.2.1
  have hlim₂_s₂ := (hw₂.reg_tendsto_all hs₂_pos hs₂R).2.2.2.1
  have hev_I₁ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < dirichletEnergy (regPhase ε w₁) b_d s₁ :=
    hlim₁_s₁.eventually (Ioi_mem_nhds hI₁_s₁)
  have hev_I₂ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < dirichletEnergy (regPhase ε w₂) b_d s₁ :=
    hlim₂_s₁.eventually (Ioi_mem_nhds hI₂_s₁)
  have hev_small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 / 60000 :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 60000)) fun _ h => h.2
  let RHS_fn : ℝ → ℝ := fun ε =>
    2 * ((16 * s₂ ^ 2 * dirichletEnergy (regPhase ε w₁) b_d s₂) *
      (Real.log (dirichletEnergy (regPhase ε w₁) b_d s₂ * dirichletEnergy (regPhase ε w₂) b_d s₂ / s₂ ^ 4) -
       Real.log (dirichletEnergy (regPhase ε w₁) b_d s₁ * dirichletEnergy (regPhase ε w₂) b_d s₁ / s₁ ^ 4))) +
    (9 / 2) * (Real.pi * r_star ^ 2) * ε ^ 2
  have hI₁_s₂ : 0 < dirichletEnergy w₁ b_d s₂ :=
    lt_of_lt_of_le hI₁_s₁ (hw₁.dirichletEnergy_mono hs₁_pos hs₁_lt_s₂.le hs₂R)
  have hI₂_s₂ : 0 < dirichletEnergy w₂ b_d s₂ :=
    lt_of_lt_of_le hI₂_s₁ (hw₂.dirichletEnergy_mono hs₁_pos hs₁_lt_s₂.le hs₂R)
  have hJs₁_pos : 0 < J s₁ := by dsimp [J]; positivity
  have hJs₂_pos : 0 < J s₂ := by dsimp [J]; positivity
  have hlim_RHS : Tendsto RHS_fn (𝓝[>] (0 : ℝ))
      (𝓝 ((32 * s₂ ^ 2 * dirichletEnergy w₁ b_d s₂) * Real.log (J s₂ / J s₁))) := by
    have ht_Js₂ : Tendsto (fun ε => dirichletEnergy (regPhase ε w₁) b_d s₂ * dirichletEnergy (regPhase ε w₂) b_d s₂ / s₂ ^ 4)
        (𝓝[>] (0 : ℝ)) (𝓝 (J s₂)) :=
      (hlim₁_s₂.mul hlim₂_s₂).div_const _
    have ht_Js₁ : Tendsto (fun ε => dirichletEnergy (regPhase ε w₁) b_d s₁ * dirichletEnergy (regPhase ε w₂) b_d s₁ / s₁ ^ 4)
        (𝓝[>] (0 : ℝ)) (𝓝 (J s₁)) :=
      (hlim₁_s₁.mul hlim₂_s₁).div_const _
    have ht_log := (ht_Js₂.log hJs₂_pos.ne').sub (ht_Js₁.log hJs₁_pos.ne')
    have ht_main : Tendsto RHS_fn (𝓝[>] (0 : ℝ))
        (𝓝 (2 * ((16 * s₂ ^ 2 * dirichletEnergy w₁ b_d s₂) * (Real.log (J s₂) - Real.log (J s₁))) +
            (9 / 2) * (Real.pi * r_star ^ 2) * (0 : ℝ) ^ 2)) :=
      (tendsto_const_nhds.mul ((tendsto_const_nhds.mul hlim₁_s₂).mul ht_log)).add
        (tendsto_const_nhds.mul ((tendsto_id.pow 2).mono_left nhdsWithin_le_nhds))
    have heq_lim : 2 * ((16 * s₂ ^ 2 * dirichletEnergy w₁ b_d s₂) * (Real.log (J s₂) - Real.log (J s₁))) +
        (9 / 2) * (Real.pi * r_star ^ 2) * (0 : ℝ) ^ 2 =
        (32 * s₂ ^ 2 * dirichletEnergy w₁ b_d s₂) * Real.log (J s₂ / J s₁) := by
      rw [Real.log_div hJs₂_pos.ne' hJs₁_pos.ne']; ring
    rwa [heq_lim] at ht_main
  refine ge_of_tendsto hlim_RHS ?_
  filter_upwards [self_mem_nhdsWithin, hev_I₁, hev_I₂, hev_small] with ε hε hI₁ε_s₁ hI₂ε_s₁ hε_lt
  have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
  obtain ⟨hcd₁, hbounds₁, _, hlap₁⟩ := hw₁.reg_properties hε_pos
  obtain ⟨hcd₂, hbounds₂, _, hlap₂⟩ := hw₂.reg_properties hε_pos
  have hcore₁ := c2_subharmonic_core_bounds hcd₁ (fun z hz => (hbounds₁ z hz).1) hlap₁
  have hcore₂ := c2_subharmonic_core_bounds hcd₂ (fun z hz => (hbounds₂ z hz).1) hlap₂
  have hmono_I₁ : MonotoneOn (fun r => dirichletEnergy (regPhase ε w₁) b_d r) (Set.Icc s₁ s₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₂)
    · exact fun r hr => (hcore₁.2.2.2 r (lt_of_lt_of_le hs₁_pos hr.1) (lt_of_le_of_lt hr.2 hs₂R)).continuousAt.continuousWithinAt
    · exact fun r hr => (hcore₁.2.2.2 r (lt_of_lt_of_le hs₁_pos (interior_subset hr).1)
        (lt_of_le_of_lt (interior_subset hr).2 hs₂R)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hrm := interior_subset hr
      rw [(hcore₁.2.2.2 r (lt_of_lt_of_le hs₁_pos hrm.1) (lt_of_le_of_lt hrm.2 hs₂R)).deriv]
      unfold circleEnergyDensity
      exact mul_nonneg (hs₁_pos.le.trans hrm.1) (intervalIntegral.integral_nonneg h2pi_pos.le fun _ _ => phaseGradSq_nonneg _ _)
  have hmono_I₂ : MonotoneOn (fun r => dirichletEnergy (regPhase ε w₂) b_d r) (Set.Icc s₁ s₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s₁ s₂)
    · exact fun r hr => (hcore₂.2.2.2 r (lt_of_lt_of_le hs₁_pos hr.1) (lt_of_le_of_lt hr.2 hs₂R)).continuousAt.continuousWithinAt
    · exact fun r hr => (hcore₂.2.2.2 r (lt_of_lt_of_le hs₁_pos (interior_subset hr).1)
        (lt_of_le_of_lt (interior_subset hr).2 hs₂R)).differentiableAt.differentiableWithinAt
    · intro r hr
      have hrm := interior_subset hr
      rw [(hcore₂.2.2.2 r (lt_of_lt_of_le hs₁_pos hrm.1) (lt_of_le_of_lt hrm.2 hs₂R)).deriv]
      unfold circleEnergyDensity
      exact mul_nonneg (hs₁_pos.le.trans hrm.1) (intervalIntegral.integral_nonneg h2pi_pos.le fun _ _ => phaseGradSq_nonneg _ _)
  have hI₁ε_pos : ∀ r ∈ Set.Icc s₁ s₂, 0 < dirichletEnergy (regPhase ε w₁) b_d r := fun r hr =>
    lt_of_lt_of_le hI₁ε_s₁ (hmono_I₁ ⟨le_rfl, hs₁_lt_s₂.le⟩ hr hr.1)
  have hI₂ε_pos : ∀ r ∈ Set.Icc s₁ s₂, 0 < dirichletEnergy (regPhase ε w₂) b_d r := fun r hr =>
    lt_of_lt_of_le hI₂ε_s₁ (hmono_I₂ ⟨le_rfl, hs₁_lt_s₂.le⟩ hr hr.1)
  let v := regPhase ε w₁
  let H_ε : ℂ → ℝ := fun w => ((w - b_d).re * partialX v w + (w - b_d).im * partialY v w - v w) ^ 2
  have hfd_cd : ContDiffOn ℝ 1 (fderiv ℝ v) (Metric.ball b_d R) := fun z hz =>
    ((hcd₁.contDiffAt (isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
  have hvx_c : ContinuousOn (partialX v) (Metric.ball b_d R) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_cd).continuousOn
  have hvy_c : ContinuousOn (partialY v) (Metric.ball b_d R) :=
    ((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_cd).continuousOn
  have hHε_cont : ContinuousOn H_ε (Metric.ball b_d R) :=
    ((((Complex.continuous_re.comp (continuous_id.sub continuous_const)).continuousOn.mul hvx_c).add
      ((Complex.continuous_im.comp (continuous_id.sub continuous_const)).continuousOn.mul hvy_c)).sub
      hcd₁.continuousOn).pow 2
  have hHε_on_sub : ∀ w ∈ Metric.ball w_star r_star, H_ε w = ((G w).re + (3 / 2 : ℝ) * ε) ^ 2 := by
    intro w hw
    let U_pos : Set ℂ := {u ∈ Metric.ball b_d R | 2 * ε < (L₁ u).re}
    have hU_open : IsOpen U_pos := by
      have h1 : IsOpen (Metric.ball b_d R ∩ (fun u => (L₁ u).re) ⁻¹' Set.Ioi (2 * ε)) :=
        (Complex.continuous_re.comp_continuousOn hL₁_d.continuousOn).isOpen_inter_preimage isOpen_ball isOpen_Ioi
      convert h1 using 1; ext u; simp [U_pos]
    have hw_U : w ∈ U_pos :=
      ⟨hcb_w_sub_R (ball_subset_closedBall hw), by linarith only [hL₁_pos_sub w hw, hε_lt]⟩
    have hv_eq_on : ∀ u ∈ U_pos, v u = (L₁ u).re - (3 / 2 : ℝ) * ε := fun u hu => by
      dsimp [v, regPhase]
      rw [hw₁_eq_L₁ u hu.1, max_eq_left (by linarith only [hu.2, hε_pos])]
      unfold smoothPosApprox
      split_ifs with h1 h2
      · linarith only [h1, hu.2, hε_pos]
      · linarith only [h2, hu.2]
      · rfl
    have hev : v =ᶠ[𝓝 w] fun u => (L₁ u).re - (3 / 2 : ℝ) * ε :=
      Filter.eventually_of_mem (hU_open.mem_nhds hw_U) hv_eq_on
    have hL₁_re_prop := (re_holomorphic_grad_and_laplacian isOpen_ball hL₁_d).2 w hw_U.1
    have hL₁_re_d : DifferentiableAt ℝ (fun u => (L₁ u).re) w :=
      (((re_holomorphic_grad_and_laplacian isOpen_ball hL₁_d).1).contDiffAt (isOpen_ball.mem_nhds hw_U.1)).differentiableAt (by norm_num)
    have hfd_sub : fderiv ℝ (fun u => (L₁ u).re - (3 / 2 : ℝ) * ε) w = fderiv ℝ (fun u => (L₁ u).re) w :=
      (hL₁_re_d.hasFDerivAt.sub_const _).fderiv
    have hpx_w : partialX v w = (deriv L₁ w).re := by
      unfold partialX; rw [hev.fderiv_eq, hfd_sub]; exact hL₁_re_prop.1
    have hpy_w : partialY v w = -(deriv L₁ w).im := by
      unfold partialY; rw [hev.fderiv_eq, hfd_sub]; exact hL₁_re_prop.2.1
    dsimp only [H_ε, G]
    rw [hpx_w, hpy_w, hv_eq_on w hw_U]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    ring
  have hint_Hε_sub : IntegrableOn H_ε (Metric.ball w_star r_star) volume :=
    ((hHε_cont.mono hcb_w_sub_R).integrableOn_compact (isCompact_closedBall w_star r_star)).mono_set
      ball_subset_closedBall
  have hsub_L2_step1 : (∫ w in Metric.ball w_star r_star, ((G w).re) ^ 2) ≤
      2 * (∫ w in Metric.ball w_star r_star, H_ε w) + (9 / 2) * (Real.pi * r_star ^ 2) * ε ^ 2 := by
    have hpt : ∀ w ∈ Metric.ball w_star r_star,
        ((G w).re) ^ 2 ≤ 2 * H_ε w + (9 / 2) * ε ^ 2 := fun w hw => by
      rw [hHε_on_sub w hw]
      have hid : 2 * ((G w).re + (3 / 2 : ℝ) * ε) ^ 2 + (9 / 2) * ε ^ 2 - ((G w).re) ^ 2 =
          ((G w).re + 3 * ε) ^ 2 := by ring
      have hnn : 0 ≤ ((G w).re + 3 * ε) ^ 2 := sq_nonneg _
      linarith only [hid, hnn]
    have hi_r := (hint_Hε_sub.const_mul 2).add (integrableOn_const (C := (9 / 2) * ε ^ 2) hball_w_fin)
    have hm := setIntegral_mono_on hint_Gre hi_r isOpen_ball.measurableSet hpt
    dsimp only [Pi.add_apply] at hm
    rw [integral_add (hint_Hε_sub.const_mul 2) (integrableOn_const (C := (9 / 2) * ε ^ 2) hball_w_fin),
      integral_const_mul, setIntegral_const, smul_eq_mul, hvol_w] at hm
    linarith only [hm, show (Real.pi * r_star ^ 2) * ((9 / 2) * ε ^ 2) = (9 / 2) * (Real.pi * r_star ^ 2) * ε ^ 2 by ring]
  let F_χ : ℂ → ℝ := fun w => χ ‖w - b_d‖ * H_ε w
  have hFχ_cont : ContinuousOn F_χ (Metric.ball b_d R) :=
    (hχ_cont.comp (continuous_id.sub continuous_const).norm).continuousOn.mul hHε_cont
  have hcb_s₂_R : Metric.closedBall b_d s₂ ⊆ Metric.ball b_d R := closedBall_subset_ball hs₂R
  have hint_Fχ_s₂ : IntegrableOn F_χ (Metric.ball b_d s₂) volume :=
    ((hFχ_cont.mono hcb_s₂_R).integrableOn_compact (isCompact_closedBall b_d s₂)).mono_set
      ball_subset_closedBall
  have hsub_to_s₂ : (∫ w in Metric.ball w_star r_star, H_ε w) ≤ ∫ w in Metric.ball b_d s₂, F_χ w := by
    have hcongr : (∫ w in Metric.ball w_star r_star, H_ε w) =
        ∫ w in Metric.ball w_star r_star, F_χ w :=
      setIntegral_congr_fun isOpen_ball.measurableSet fun w hw => by
        dsimp [F_χ]; rw [hχ_one ‖w - b_d‖ (hsub_ann w hw).le, one_mul]
    rw [hcongr]
    exact setIntegral_mono_set hint_Fχ_s₂
      (Eventually.of_forall fun w => mul_nonneg (hχ_nn _) (sq_nonneg _))
      (Eventually.of_forall fun _ hx => hball_w_sub_s₂ hx)
  have hpol_s₂ := integral_ball_eq_polar b_d hs₂_pos (hFχ_cont.mono hcb_s₂_R)
  let Ψ_pol : ℝ → ℝ := fun r =>
    ∫ φ in (0 : ℝ)..(2 * Real.pi), F_χ (b_d + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
  let Φ_pol : ℝ → ℝ := fun r => r * Ψ_pol r
  have hΨ_cont : ContinuousOn Ψ_pol (Set.Icc 0 s₂) := by
    have hmaps : MapsTo (fun p : ℝ × ℝ => b_d + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
        (Set.Icc 0 s₂ ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.closedBall b_d s₂) := by
      rintro ⟨r, φ⟩ ⟨⟨h1, h2⟩, _⟩
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg h1, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact h2
    have h2d : ContinuousOn (fun p : ℝ × ℝ => F_χ (b_d + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
        (Set.Icc 0 s₂ ×ˢ Set.Icc 0 (2 * Real.pi)) :=
      (hFχ_cont.mono hcb_s₂_R).comp (by fun_prop) hmaps
    intro r hr
    rw [Metric.continuousWithinAt_iff]
    intro η hη
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous h2d
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δu, hδu, hbd⟩ := huc (η / (4 * Real.pi)) (by positivity)
    refine ⟨δu, hδu, fun r' hr' hdist => ?_⟩
    dsimp only [Ψ_pol]
    rw [Real.dist_eq]
    have hi1 : IntervalIntegrable (fun φ => F_χ (b_d + (r' : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) volume 0 (2 * Real.pi) :=
      (h2d.comp (continuousOn_const.prodMk continuousOn_id) fun φ hφ => ⟨hr', hφ⟩).intervalIntegrable_of_Icc h2pi_pos.le
    have hi2 : IntervalIntegrable (fun φ => F_χ (b_d + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) volume 0 (2 * Real.pi) :=
      (h2d.comp (continuousOn_const.prodMk continuousOn_id) fun φ hφ => ⟨hr, hφ⟩).intervalIntegrable_of_Icc h2pi_pos.le
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hle_abs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi_pos.le
      (f := fun φ => F_χ (b_d + (r' : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) -
        F_χ (b_d + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
    have hpt_u : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        |F_χ (b_d + (r' : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) -
         F_χ (b_d + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))| ≤ η / (4 * Real.pi) := by
      intro φ hφ
      have hd_p : dist (r', φ) (r, φ) < δu := by simpa [Prod.dist_eq, hdist] using hδu
      exact (Real.dist_eq _ _ ▸ (hbd (r', φ) ⟨hr', hφ⟩ (r, φ) ⟨hr, hφ⟩ hd_p).le)
    have hm_u := intervalIntegral.integral_mono_on h2pi_pos.le (hi1.sub hi2).abs
      (intervalIntegrable_const (μ := volume)) hpt_u
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm_u
    have hcalc : (2 * Real.pi) * (η / (4 * Real.pi)) = η / 2 := by field_simp [Real.pi_pos.ne']; ring
    rw [hcalc] at hm_u
    linarith only [hle_abs, hm_u, hη]
  have hΦ_cont : ContinuousOn Φ_pol (Set.Icc 0 s₂) := continuousOn_id.mul hΨ_cont
  have hpol_split : (∫ w in Metric.ball b_d s₂, F_χ w) = ∫ r in s₁..s₂, Φ_pol r := by
    rw [hpol_s₂]
    change (∫ r in (0 : ℝ)..s₂, Φ_pol r) = ∫ r in s₁..s₂, Φ_pol r
    have hi01 : IntervalIntegrable Φ_pol volume 0 s₁ :=
      (hΦ_cont.mono (Set.Icc_subset_Icc_right hs₁_lt_s₂.le)).intervalIntegrable_of_Icc hs₁_pos.le
    have hi12 : IntervalIntegrable Φ_pol volume s₁ s₂ :=
      (hΦ_cont.mono (Set.Icc_subset_Icc_left hs₁_pos.le)).intervalIntegrable_of_Icc hs₁_lt_s₂.le
    rw [← intervalIntegral.integral_add_adjacent_intervals hi01 hi12]
    have hz01 : (∫ r in (0 : ℝ)..s₁, Φ_pol r) = 0 := by
      have h1 : ∀ r ∈ Set.uIcc (0 : ℝ) s₁, Φ_pol r = 0 := by
        intro r hr
        rw [Set.uIcc_of_le hs₁_pos.le] at hr
        dsimp [Φ_pol, Ψ_pol, F_χ]
        have h2 : ∀ φ : ℝ,
            χ ‖(b_d + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) - b_d‖ *
              H_ε (b_d + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) = 0 := fun φ => by
          rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1,
            Complex.norm_exp_ofReal_mul_I, mul_one, hχ_zero r hr.2, zero_mul]
        simp_rw [h2, intervalIntegral.integral_zero, mul_zero]
      rw [intervalIntegral.integral_congr h1, intervalIntegral.integral_zero]
    rw [hz01, zero_add]
  let logJ_ε : ℝ → ℝ := fun r =>
    Real.log (dirichletEnergy (regPhase ε w₁) b_d r) +
    Real.log (dirichletEnergy (regPhase ε w₂) b_d r) - 4 * Real.log r
  let dlogJ_ε : ℝ → ℝ := fun r =>
    circleEnergyDensity (regPhase ε w₁) b_d r / dirichletEnergy (regPhase ε w₁) b_d r +
    circleEnergyDensity (regPhase ε w₂) b_d r / dirichletEnergy (regPhase ε w₂) b_d r - 4 / r
  have hlogJ_deriv : ∀ r ∈ Set.Icc s₁ s₂, HasDerivAt logJ_ε (dlogJ_ε r) r := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hs₁_pos hr.1
    have hrR : r < R := lt_of_le_of_lt hr.2 hs₂R
    have hd1 := (hcore₁.2.2.2 r hr0 hrR).log (hI₁ε_pos r hr).ne'
    have hd2 := (hcore₂.2.2.2 r hr0 hrR).log (hI₂ε_pos r hr).ne'
    have hd3 := (Real.hasDerivAt_log hr0.ne').const_mul 4
    exact ((hd1.add hd2).sub hd3).congr_deriv (by dsimp [dlogJ_ε]; ring)
  have hdlogJ_cont : ContinuousOn dlogJ_ε (Set.Icc s₁ s₂) := by
    have hced_c : ∀ {u : ℂ → ℝ}, ContDiffOn ℝ 2 u (Metric.ball b_d R) →
        (∀ z ∈ Metric.ball b_d R, 0 ≤ u z) →
        ContinuousOn (circleEnergyDensity u b_d) (Set.Icc s₁ s₂) := by
      intro u hu_cd hu_nn
      have hfd_u : ContDiffOn ℝ 1 (fderiv ℝ u) (Metric.ball b_d R) := fun z hz =>
        ((hu_cd.contDiffAt (isOpen_ball.mem_nhds hz)).fderiv_right (by norm_num)).contDiffWithinAt
      have hgs_u : ContinuousOn (gradSqReal u) (Metric.ball b_d R) :=
        (((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).contDiff.comp_contDiffOn hfd_u).continuousOn.pow 2).add
        (((ContinuousLinearMap.apply ℝ ℝ Complex.I).contDiff.comp_contDiffOn hfd_u).continuousOn.pow 2)
      have hmaps : MapsTo (fun p : ℝ × ℝ => b_d + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I))
          (Set.Icc s₁ s₂ ×ˢ Set.Icc 0 (2 * Real.pi)) (Metric.ball b_d R) := by
        rintro ⟨r, φ⟩ ⟨⟨h1, h2⟩, _⟩
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (hs₁_pos.le.trans h1), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact lt_of_le_of_lt h2 hs₂R
      have h2d : ContinuousOn (fun p : ℝ × ℝ => gradSqReal u (b_d + (p.1 : ℂ) * Complex.exp ((p.2 : ℂ) * Complex.I)))
          (Set.Icc s₁ s₂ ×ˢ Set.Icc 0 (2 * Real.pi)) :=
        hgs_u.comp (by fun_prop) hmaps
      have hphase_u : ∀ z ∈ Metric.ball b_d R, phaseGradSq u z = gradSqReal u z := fun z hz => by
        unfold phaseGradSq; split_ifs with hpos
        · rfl
        · have hv0 : u z = 0 := le_antisymm (not_lt.mp hpos) (hu_nn z hz)
          have hmin : IsLocalMin u z := by
            filter_upwards [isOpen_ball.mem_nhds hz] with y hy
            rw [hv0]; exact hu_nn y hy
          simp [gradSqReal, partialX, partialY, hmin.fderiv_eq_zero]
      let g_int : ℝ → ℝ := fun r =>
        ∫ φ in (0 : ℝ)..(2 * Real.pi), gradSqReal u (b_d + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
      have hg_int_c : ContinuousOn g_int (Set.Icc s₁ s₂) := by
        intro r hr
        rw [Metric.continuousWithinAt_iff]
        intro η hη
        have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous h2d
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨δu, hδu, hbd⟩ := huc (η / (4 * Real.pi)) (by positivity)
        refine ⟨δu, hδu, fun r' hr' hdist => ?_⟩
        dsimp only [g_int]
        rw [Real.dist_eq]
        have hi1 : IntervalIntegrable (fun φ => gradSqReal u (b_d + (r' : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) volume 0 (2 * Real.pi) :=
          (h2d.comp (continuousOn_const.prodMk continuousOn_id) fun φ hφ => ⟨hr', hφ⟩).intervalIntegrable_of_Icc h2pi_pos.le
        have hi2 : IntervalIntegrable (fun φ => gradSqReal u (b_d + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))) volume 0 (2 * Real.pi) :=
          (h2d.comp (continuousOn_const.prodMk continuousOn_id) fun φ hφ => ⟨hr, hφ⟩).intervalIntegrable_of_Icc h2pi_pos.le
        rw [← intervalIntegral.integral_sub hi1 hi2]
        have hle_abs := intervalIntegral.abs_integral_le_integral_abs (μ := volume) h2pi_pos.le
          (f := fun φ => gradSqReal u (b_d + (r' : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) -
            gradSqReal u (b_d + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
        have hpt_u : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            |gradSqReal u (b_d + (r' : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) -
             gradSqReal u (b_d + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))| ≤ η / (4 * Real.pi) := fun φ hφ => by
          have hd_p : dist (r', φ) (r, φ) < δu := by simpa [Prod.dist_eq, hdist] using hδu
          exact (Real.dist_eq _ _ ▸ (hbd (r', φ) ⟨hr', hφ⟩ (r, φ) ⟨hr, hφ⟩ hd_p).le)
        have hm_u := intervalIntegral.integral_mono_on h2pi_pos.le (hi1.sub hi2).abs
          (intervalIntegrable_const (μ := volume)) hpt_u
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hm_u
        have hcalc : (2 * Real.pi) * (η / (4 * Real.pi)) = η / 2 := by field_simp [Real.pi_pos.ne']; ring
        rw [hcalc] at hm_u
        linarith only [hle_abs, hm_u, hη]
      refine (continuousOn_id.mul hg_int_c).congr fun r hr => ?_
      dsimp only [circleEnergyDensity, g_int, Pi.mul_apply, id_eq]
      congr 1
      refine intervalIntegral.integral_congr fun φ _ => ?_
      refine hphase_u _ ?_
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (hs₁_pos.le.trans hr.1), Complex.norm_exp_ofReal_mul_I, mul_one]
      exact lt_of_le_of_lt hr.2 hs₂R
    have hc_e₁ := hced_c hcd₁ (fun z hz => (hbounds₁ z hz).1)
    have hc_e₂ := hced_c hcd₂ (fun z hz => (hbounds₂ z hz).1)
    have hc_I₁ : ContinuousOn (fun r => dirichletEnergy (regPhase ε w₁) b_d r) (Set.Icc s₁ s₂) :=
      fun r hr => (hcore₁.2.2.2 r (lt_of_lt_of_le hs₁_pos hr.1) (lt_of_le_of_lt hr.2 hs₂R)).continuousAt.continuousWithinAt
    have hc_I₂ : ContinuousOn (fun r => dirichletEnergy (regPhase ε w₂) b_d r) (Set.Icc s₁ s₂) :=
      fun r hr => (hcore₂.2.2.2 r (lt_of_lt_of_le hs₁_pos hr.1) (lt_of_le_of_lt hr.2 hs₂R)).continuousAt.continuousWithinAt
    exact ((hc_e₁.div hc_I₁ fun r hr => (hI₁ε_pos r hr).ne').add
      (hc_e₂.div hc_I₂ fun r hr => (hI₂ε_pos r hr).ne')).sub
      (continuousOn_const.div continuousOn_id fun r hr => (lt_of_lt_of_le hs₁_pos hr.1).ne')
  have hpt_r : ∀ r ∈ Set.Icc s₁ s₂,
      Φ_pol r ≤ (16 * s₂ ^ 2 * dirichletEnergy (regPhase ε w₁) b_d s₂) * dlogJ_ε r := by
    intro r hr
    have hr0 : 0 < r := lt_of_lt_of_le hs₁_pos hr.1
    have hrR : r < R := lt_of_le_of_lt hr.2 hs₂R
    rcases hpos₁ with ⟨y₁, hy₁, hy₁_pos⟩
    rcases hpos₂ with ⟨y₂, hy₂, hy₂_pos⟩
    have hcirc := wirtinger_radial_homogeneity_circle hw₁ hw₂ hdisj hr0 hrR hε_pos
      ⟨y₁, Metric.ball_subset_ball hr.1 hy₁, hy₁_pos⟩
      ⟨y₂, Metric.ball_subset_ball hr.1 hy₂, hy₂_pos⟩
      (hI₁ε_pos r hr) (hI₂ε_pos r hr)
    have hΦ_le_H : Φ_pol r ≤
        r * ∫ φ in (0 : ℝ)..(2 * Real.pi), H_ε (b_d + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) := by
      dsimp [Φ_pol, Ψ_pol]
      refine mul_le_mul_of_nonneg_left ?_ hr0.le
      have hmaps_r : MapsTo (fun φ : ℝ => b_d + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))
          (Set.Icc 0 (2 * Real.pi)) (Metric.ball b_d R) := fun φ _ => by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr0.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hrR
      exact intervalIntegral.integral_mono_on h2pi_pos.le
        ((hFχ_cont.comp (by fun_prop) hmaps_r).intervalIntegrable_of_Icc h2pi_pos.le)
        ((hHε_cont.comp (by fun_prop) hmaps_r).intervalIntegrable_of_Icc h2pi_pos.le)
        fun φ _ => by
          dsimp [F_χ]
          exact mul_le_of_le_one_left (sq_nonneg _) (hχ_le1 _)
    have hnn_H : 0 ≤ r * ∫ φ in (0 : ℝ)..(2 * Real.pi), H_ε (b_d + (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) :=
      mul_nonneg hr0.le (intervalIntegral.integral_nonneg h2pi_pos.le fun _ _ => sq_nonneg _)
    have hdlog_nn : 0 ≤ dlogJ_ε r :=
      nonneg_of_mul_nonneg_right (hnn_H.trans hcirc) (mul_pos (by positivity) (hI₁ε_pos r hr))
    have hcoef_le : 16 * r ^ 2 * dirichletEnergy (regPhase ε w₁) b_d r ≤
        16 * s₂ ^ 2 * dirichletEnergy (regPhase ε w₁) b_d s₂ := by
      have hr2 : r ^ 2 ≤ s₂ ^ 2 := pow_le_pow_left₀ hr0.le hr.2 2
      have hI_le : dirichletEnergy (regPhase ε w₁) b_d r ≤ dirichletEnergy (regPhase ε w₁) b_d s₂ :=
        hmono_I₁ hr ⟨hs₁_lt_s₂.le, le_rfl⟩ hr.2
      exact mul_le_mul (mul_le_mul_of_nonneg_left hr2 (by norm_num)) hI_le
        (hI₁ε_pos r hr).le (by positivity)
    exact (hΦ_le_H.trans hcirc).trans (mul_le_mul_of_nonneg_right hcoef_le hdlog_nn)
  have hint_Φ12 : IntervalIntegrable Φ_pol volume s₁ s₂ :=
    (hΦ_cont.mono (Set.Icc_subset_Icc_left hs₁_pos.le)).intervalIntegrable_of_Icc hs₁_lt_s₂.le
  have hint_dlog : IntervalIntegrable dlogJ_ε volume s₁ s₂ :=
    hdlogJ_cont.intervalIntegrable_of_Icc hs₁_lt_s₂.le
  have hmono_int := intervalIntegral.integral_mono_on hs₁_lt_s₂.le hint_Φ12
    (hint_dlog.const_mul _) hpt_r
  rw [intervalIntegral.integral_const_mul] at hmono_int
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r hr => hlogJ_deriv r (by rwa [Set.uIcc_of_le hs₁_lt_s₂.le] at hr)) hint_dlog
  rw [hftc] at hmono_int
  have hlogJ_diff : logJ_ε s₂ - logJ_ε s₁ =
      Real.log (dirichletEnergy (regPhase ε w₁) b_d s₂ * dirichletEnergy (regPhase ε w₂) b_d s₂ / s₂ ^ 4) -
      Real.log (dirichletEnergy (regPhase ε w₁) b_d s₁ * dirichletEnergy (regPhase ε w₂) b_d s₁ / s₁ ^ 4) := by
    dsimp [logJ_ε]
    have hs₂_4 : (s₂ ^ 4 : ℝ) ≠ 0 := pow_ne_zero 4 hs₂_pos.ne'
    have hs₁_4 : (s₁ ^ 4 : ℝ) ≠ 0 := pow_ne_zero 4 hs₁_pos.ne'
    rw [Real.log_div (mul_ne_zero (hI₁ε_pos s₂ ⟨hs₁_lt_s₂.le, le_rfl⟩).ne'
          (hI₂ε_pos s₂ ⟨hs₁_lt_s₂.le, le_rfl⟩).ne') hs₂_4,
        Real.log_div (mul_ne_zero (hI₁ε_pos s₁ ⟨le_rfl, hs₁_lt_s₂.le⟩).ne'
          (hI₂ε_pos s₁ ⟨le_rfl, hs₁_lt_s₂.le⟩).ne') hs₁_4,
        Real.log_mul (hI₁ε_pos s₂ ⟨hs₁_lt_s₂.le, le_rfl⟩).ne' (hI₂ε_pos s₂ ⟨hs₁_lt_s₂.le, le_rfl⟩).ne',
        Real.log_mul (hI₁ε_pos s₁ ⟨le_rfl, hs₁_lt_s₂.le⟩).ne' (hI₂ε_pos s₁ ⟨le_rfl, hs₁_lt_s₂.le⟩).ne',
        Real.log_pow, Real.log_pow, Nat.cast_ofNat]
  rw [hlogJ_diff] at hmono_int
  have htot_H := hsub_to_s₂.trans (hpol_split.le.trans hmono_int)
  change (∫ w in Metric.ball w_star r_star, ((G w).re) ^ 2) ≤
    2 * ((16 * s₂ ^ 2 * dirichletEnergy (regPhase ε w₁) b_d s₂) *
      (Real.log (dirichletEnergy (regPhase ε w₁) b_d s₂ * dirichletEnergy (regPhase ε w₂) b_d s₂ / s₂ ^ 4) -
       Real.log (dirichletEnergy (regPhase ε w₁) b_d s₁ * dirichletEnergy (regPhase ε w₂) b_d s₁ / s₁ ^ 4))) +
    (9 / 2) * (Real.pi * r_star ^ 2) * ε ^ 2
  linarith only [hsub_L2_step1, htot_H]

end DualSmale.Step5a
end
