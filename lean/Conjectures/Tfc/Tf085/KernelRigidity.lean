import Conjectures.Tfc.Tf085.KernelRigidityPart2

open MeasureTheory Set Metric Function Real Filter Topology
open scoped ENNReal InnerProductSpace

noncomputable section
open TF085.KR
namespace TF085

private lemma L_near_outer_bd {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R : ℝ}, 2 ≤ R → ∀ x : TF082.X,
      |L_near (fun y => (1 - chi R y) * Dot042.shell ρ (3 : ℝ) y) x| ≤
        C * Dot042.shell ρ (3 : ℝ) x := by
  let w : TF082.X → ℝ := Dot042.shell ρ (3 : ℝ)
  have hw_pos : ∀ y, 0 < w y := Dot042.shell_pos ρ (3 : ℝ)
  have hw1 : ContDiff ℝ 1 w := shell_contDiff hρ 1
  obtain ⟨Bχ, Kχ, hBχ, hKχ, hχ_d1, hχ_d2⟩ := chi_deriv_bounds
  obtain ⟨D₁, D₂, hD₁, hD₂, hw_d1, hw_d2⟩ := shell_fderiv_bounds hρ
  let A : ℝ := 2 + 2 / ρ ^ 2
  have hA_pos : 0 < A := by unfold A; positivity
  have hw_cmp : ∀ x y : TF082.X, ‖y - x‖ ≤ 1 → w y ≤ A ^ ((3 : ℝ) / 2) * w x := fun x y hxy => by
    have h1 := shell_q_compare hρ hxy
    have hpow := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by norm_num : -(3 : ℝ) / 2 ≤ 0)
    rw [Real.mul_rpow hA_pos.le (by positivity)] at hpow
    have hinv := mul_le_mul_of_nonneg_left hpow (Real.rpow_pos_of_pos hA_pos ((3 : ℝ) / 2)).le
    rw [← mul_assoc, ← Real.rpow_add hA_pos, show (3 : ℝ) / 2 + -(3 : ℝ) / 2 = 0 by ring,
      Real.rpow_zero, one_mul] at hinv
    exact hinv
  let I0 : ℝ := ∫ z in Metric.ball (0 : TF082.X) 1, ‖z‖⁻¹
  have hI0_nn : 0 ≤ I0 := setIntegral_nonneg measurableSet_ball (fun _ _ => by positivity)
  let Mv : ℝ := A ^ ((3 : ℝ) / 2) * (Kχ + 2 * D₁ * Bχ) + D₂
  have hMv : 0 ≤ Mv := by unfold Mv; positivity
  refine ⟨2 * Mv * I0, by positivity, ?_⟩
  intro R hR x
  let v : TF082.X → ℝ := fun y => (1 - chi R y) * w y
  have hRp : 0 < R := by linarith
  have hRinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hRinv2 : R⁻¹ ^ 2 ≤ 1 := by nlinarith [inv_pos.mpr hRp]
  have hv1 : ContDiff ℝ 1 v := (contDiff_const.sub (chi_contDiff R 1)).mul hw1
  have hfd_v : ∀ y, fderiv ℝ v y =
      -(w y • fderiv ℝ (chi R) y) + (1 - chi R y) • fderiv ℝ w y := fun y => by
    have h1 : HasFDerivAt (fun u => 1 - chi R u) (-(fderiv ℝ (chi R) y)) y :=
      (hasFDerivAt_const (1 : ℝ) y).sub
        (((chi_contDiff R 1).differentiable (by decide)).differentiableAt.hasFDerivAt)
        |>.congr_fderiv (by simp)
    have h2 : HasFDerivAt w (fderiv ℝ w y) y :=
      ((hw1.differentiable (by decide)).differentiableAt).hasFDerivAt
    have hm := h1.mul h2
    convert hm.fderiv using 1
    ext u
    simp
    ring
  have hsd : ∀ z : TF082.X, ‖z‖ < 1 →
      |v (x + z) + v (x - z) - 2 * v x| ≤ 2 * (Mv * w x) * ‖z‖ ^ 2 := fun z hz => by
    apply second_diff_bound_of_local_lip hv1 (mul_nonneg hMv (hw_pos x).le)
    intro t ht
    let y₁ := x + t • z
    let y₂ := x + (-t) • z
    have hy₁ : ‖y₁ - x‖ ≤ 1 := by
      simp only [y₁, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]
      nlinarith [ht.2, norm_nonneg z]
    have hy₂ : ‖y₂ - x‖ ≤ 1 := by
      simp only [y₂, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht.1]
      nlinarith [ht.2, norm_nonneg z]
    have hdist : ‖y₁ - y₂‖ = 2 * t * ‖z‖ := by
      have hsub : y₁ - y₂ = (2 * t) • z := by
        simp only [y₁, y₂]; rw [two_mul, add_smul, neg_smul]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith [ht.1])]
    have hchi_lip : |chi R y₁ - chi R y₂| ≤ Bχ * ‖y₁ - y₂‖ := by
      let γ : ℝ → TF082.X := fun s => y₂ + s • (y₁ - y₂)
      have hγ : ∀ s : ℝ, HasDerivAt γ (y₁ - y₂) s := fun s => by
        have h1 : HasDerivAt (fun τ : ℝ => τ • (y₁ - y₂)) ((1 : ℝ) • (y₁ - y₂)) s :=
          (hasDerivAt_id' s).smul_const (y₁ - y₂)
        rw [one_smul] at h1
        exact h1.const_add y₂
      have hd : ∀ s : ℝ, HasDerivAt (chi R ∘ γ) (fderiv ℝ (chi R) (γ s) (y₁ - y₂)) s :=
        fun s => ((((chi_contDiff R 1).differentiable (by decide)).differentiableAt).hasFDerivAt).comp_hasDerivAt
          s (hγ s)
      obtain ⟨s, _, hmv⟩ := exists_hasDerivAt_eq_slope (chi R ∘ γ) _ zero_lt_one
        (fun τ _ => (hd τ).continuousAt.continuousWithinAt) (fun τ _ => hd τ)
      have heq : (chi R ∘ γ) 1 - (chi R ∘ γ) 0 = chi R y₁ - chi R y₂ := by simp [γ]
      rw [sub_zero, div_one, heq] at hmv
      rw [← hmv, ← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm (fderiv ℝ (chi R) (γ s)) (y₁ - y₂)).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg (y₁ - y₂)))
      exact (hχ_d1 R hRp (γ s)).trans (mul_le_of_le_one_right hBχ hRinv)
    have hw_lip : |w y₁ - w y₂| ≤ D₁ * (A ^ ((3 : ℝ) / 2) * w x) * ‖y₁ - y₂‖ := by
      let γ : ℝ → TF082.X := fun s => y₂ + s • (y₁ - y₂)
      have hγ : ∀ s : ℝ, HasDerivAt γ (y₁ - y₂) s := fun s => by
        have h1 : HasDerivAt (fun τ : ℝ => τ • (y₁ - y₂)) ((1 : ℝ) • (y₁ - y₂)) s :=
          (hasDerivAt_id' s).smul_const (y₁ - y₂)
        rw [one_smul] at h1
        exact h1.const_add y₂
      have hd : ∀ s : ℝ, HasDerivAt (w ∘ γ) (fderiv ℝ w (γ s) (y₁ - y₂)) s := fun s =>
        ((hw1.differentiable (by decide)).differentiableAt.hasFDerivAt).comp_hasDerivAt s (hγ s)
      obtain ⟨s, hs, hmv⟩ := exists_hasDerivAt_eq_slope (w ∘ γ) _ zero_lt_one
        (fun τ _ => (hd τ).continuousAt.continuousWithinAt) (fun τ _ => hd τ)
      have heq : (w ∘ γ) 1 - (w ∘ γ) 0 = w y₁ - w y₂ := by simp [γ]
      rw [sub_zero, div_one, heq] at hmv
      rw [← hmv]
      have hγs : ‖γ s - x‖ ≤ 1 := by
        have hconv : γ s - x = (1 - s) • (y₂ - x) + s • (y₁ - x) := by
          unfold γ; module
        rw [hconv]
        have h1 := norm_add_le ((1 - s) • (y₂ - x)) (s • (y₁ - x))
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]),
          Real.norm_of_nonneg hs.1.le] at h1
        nlinarith [hs.1, hs.2, norm_nonneg (y₁ - x), norm_nonneg (y₂ - x)]
      rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm (fderiv ℝ w (γ s)) (y₁ - y₂)).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg (y₁ - y₂)))
      exact (hw_d1 (γ s)).trans (mul_le_mul_of_nonneg_left (hw_cmp x (γ s) hγs) hD₁)
    have hsplit : fderiv ℝ v y₁ - fderiv ℝ v y₂ =
        (-(w y₁ • (fderiv ℝ (chi R) y₁ - fderiv ℝ (chi R) y₂)) -
          (w y₁ - w y₂) • fderiv ℝ (chi R) y₂) +
        ((1 - chi R y₁) • (fderiv ℝ w y₁ - fderiv ℝ w y₂) -
          (chi R y₁ - chi R y₂) • fderiv ℝ w y₂) := by
      rw [hfd_v y₁, hfd_v y₂]
      module
    rw [hsplit]
    have hwx : 0 < w x := hw_pos x
    have h1 : ‖w y₁ • (fderiv ℝ (chi R) y₁ - fderiv ℝ (chi R) y₂)‖ ≤
        A ^ ((3 : ℝ) / 2) * Kχ * w x * ‖y₁ - y₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hw_pos _).le]
      calc
        w y₁ * ‖fderiv ℝ (chi R) y₁ - fderiv ℝ (chi R) y₂‖
            ≤ (A ^ ((3 : ℝ) / 2) * w x) * (Kχ * R⁻¹ ^ 2 * ‖y₁ - y₂‖) :=
          mul_le_mul (hw_cmp x y₁ hy₁) (hχ_d2 R hRp y₁ y₂) (norm_nonneg _) (by positivity)
        _ ≤ (A ^ ((3 : ℝ) / 2) * w x) * (Kχ * 1 * ‖y₁ - y₂‖) := by gcongr
        _ = A ^ ((3 : ℝ) / 2) * Kχ * w x * ‖y₁ - y₂‖ := by ring
    have h2 : ‖(w y₁ - w y₂) • fderiv ℝ (chi R) y₂‖ ≤
        A ^ ((3 : ℝ) / 2) * D₁ * Bχ * w x * ‖y₁ - y₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |w y₁ - w y₂| * ‖fderiv ℝ (chi R) y₂‖
            ≤ (D₁ * (A ^ ((3 : ℝ) / 2) * w x) * ‖y₁ - y₂‖) * Bχ :=
          mul_le_mul hw_lip ((hχ_d1 R hRp y₂).trans (mul_le_of_le_one_right hBχ hRinv))
            (norm_nonneg _) (by positivity)
        _ = A ^ ((3 : ℝ) / 2) * D₁ * Bχ * w x * ‖y₁ - y₂‖ := by ring
    have h3 : ‖(1 - chi R y₁) • (fderiv ℝ w y₁ - fderiv ℝ w y₂)‖ ≤
        D₂ * w x * ‖y₁ - y₂‖ := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (chi_bounds R y₁).2)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(chi_bounds R y₁).1])).trans ?_
      exact hw_d2 x y₁ y₂ hy₁ hy₂
    have h4 : ‖(chi R y₁ - chi R y₂) • fderiv ℝ w y₂‖ ≤
        A ^ ((3 : ℝ) / 2) * D₁ * Bχ * w x * ‖y₁ - y₂‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      calc
        |chi R y₁ - chi R y₂| * ‖fderiv ℝ w y₂‖
            ≤ (Bχ * ‖y₁ - y₂‖) * (D₁ * (A ^ ((3 : ℝ) / 2) * w x)) :=
          mul_le_mul hchi_lip ((hw_d1 y₂).trans (mul_le_mul_of_nonneg_left (hw_cmp x y₂ hy₂) hD₁))
            (norm_nonneg _) (by positivity)
        _ = A ^ ((3 : ℝ) / 2) * D₁ * Bχ * w x * ‖y₁ - y₂‖ := by ring
    have ht1 := norm_add_le
      (-(w y₁ • (fderiv ℝ (chi R) y₁ - fderiv ℝ (chi R) y₂)) -
        (w y₁ - w y₂) • fderiv ℝ (chi R) y₂)
      ((1 - chi R y₁) • (fderiv ℝ w y₁ - fderiv ℝ w y₂) -
        (chi R y₁ - chi R y₂) • fderiv ℝ w y₂)
    have ht2 := norm_sub_le
      (-(w y₁ • (fderiv ℝ (chi R) y₁ - fderiv ℝ (chi R) y₂)))
      ((w y₁ - w y₂) • fderiv ℝ (chi R) y₂)
    rw [norm_neg] at ht2
    have ht3 := norm_sub_le
      ((1 - chi R y₁) • (fderiv ℝ w y₁ - fderiv ℝ w y₂))
      ((chi R y₁ - chi R y₂) • fderiv ℝ w y₂)
    have hbound : ‖(-(w y₁ • (fderiv ℝ (chi R) y₁ - fderiv ℝ (chi R) y₂)) -
        (w y₁ - w y₂) • fderiv ℝ (chi R) y₂) +
        ((1 - chi R y₁) • (fderiv ℝ w y₁ - fderiv ℝ w y₂) -
        (chi R y₁ - chi R y₂) • fderiv ℝ w y₂)‖ ≤ Mv * w x * ‖y₁ - y₂‖ := by
      unfold Mv; nlinarith
    rw [hdist] at hbound
    linarith
  change |L_near v x| ≤ 2 * Mv * I0 * w x
  unfold L_near
  refine (abs_integral_le_integral_abs).trans ?_
  have hdom : ∀ z ∈ Metric.ball (0 : TF082.X) 1,
      |‖z‖ ^ (-3 : ℝ) * (v (x + z) + v (x - z) - 2 * v x)| ≤ (2 * (Mv * w x)) * ‖z‖⁻¹ := by
    intro z hz
    rw [abs_mul, abs_of_nonneg (rpow_nonneg (norm_nonneg z) _)]
    rcases (norm_nonneg z).eq_or_lt with hz0 | hzpos
    · simp [← hz0]
    · refine (mul_le_mul_of_nonneg_left (hsd z (mem_ball_zero_iff.mp hz)) (by positivity)).trans_eq ?_
      rw [Real.rpow_neg hzpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
  have hmeas : AEStronglyMeasurable
      (fun z : TF082.X => |‖z‖ ^ (-3 : ℝ) * (v (x + z) + v (x - z) - 2 * v x)|)
      (volume.restrict (Metric.ball 0 1)) := by
    have hc' : Continuous (fun z : TF082.X => v (x + z) + v (x - z) - 2 * v x) :=
      ((hv1.continuous.comp (continuous_const.add continuous_id)).add
        (hv1.continuous.comp (continuous_const.sub continuous_id))).sub continuous_const
    exact continuous_abs.comp_aestronglyMeasurable
      ((show Measurable (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ)) by fun_prop).aestronglyMeasurable.mul
        hc'.aestronglyMeasurable)
  have hint_lhs : IntegrableOn
      (fun z : TF082.X => |‖z‖ ^ (-3 : ℝ) * (v (x + z) + v (x - z) - 2 * v x)|)
      (Metric.ball 0 1) volume :=
    (inv_norm_ball_integrable.const_mul _).mono' hmeas ((ae_restrict_iff' measurableSet_ball).mpr
      (.of_forall fun z hz => by rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hdom z hz))
  calc
    (∫ z in Metric.ball (0 : TF082.X) 1,
        |‖z‖ ^ (-3 : ℝ) * (v (x + z) + v (x - z) - 2 * v x)|)
        ≤ ∫ z in Metric.ball (0 : TF082.X) 1, (2 * (Mv * w x)) * ‖z‖⁻¹ :=
      setIntegral_mono_on hint_lhs (inv_norm_ball_integrable.const_mul _) measurableSet_ball hdom
    _ = 2 * Mv * I0 * w x := by rw [integral_const_mul]; ring

private lemma L_op_outer_tendsto {κ ρ : ℝ} (hρ : 0 < ρ)
    {R : ℕ → ℝ} (hR_ge : ∀ n, 2 ≤ R n) (hR_tend : Tendsto R atTop atTop) :
    Tendsto (fun n => ∫ x, (L_op κ (fun y => (1 - chi (R n) y) * Dot042.shell ρ (3 : ℝ) y) x) ^ 2)
      atTop (𝓝 0) := by
  let w : TF082.X → ℝ := Dot042.shell ρ (3 : ℝ)
  have hw_pos : ∀ y, 0 < w y := Dot042.shell_pos ρ (3 : ℝ)
  have hw1 : ContDiff ℝ 1 w := shell_contDiff hρ 1
  have hw2 : MemLp w 2 volume := Dot042.shell_two (by decide : 1 ≤ 3) hρ
  obtain ⟨Cn, hCn, hv_near_bd⟩ := L_near_outer_bd hρ
  obtain ⟨hfar_z, hfar_mem⟩ := L_far_shell_memLp hρ
  let v : ℕ → TF082.X → ℝ := fun n y => (1 - chi (R n) y) * w y
  have hv_cont : ∀ n, Continuous (v n) := fun n =>
    (contDiff_const.sub (chi_contDiff (R n) 0)).continuous.mul hw1.continuous
  have hv_nn : ∀ n y, 0 ≤ v n y := fun n y =>
    mul_nonneg (sub_nonneg.mpr (chi_bounds (R n) y).2) (hw_pos y).le
  have hv_le_w : ∀ n y, v n y ≤ w y := fun n y => by
    have := (chi_bounds (R n) y).1
    nlinarith [hw_pos y]
  have hv_zero : ∀ n y, ‖y‖ ≤ R n → v n y = 0 := fun n y hy => by
    simp [v, chi_one (by linarith [hR_ge n] : 0 < R n) hy]
  have hzero_int : (0 : ℝ) = ∫ _x : TF082.X, (0 : ℝ) := by simp
  have hv_lim_w : Tendsto (fun n => ∫ x, (v n x) ^ 2) atTop (𝓝 0) := by
    rw [hzero_int]
    refine tendsto_integral_of_dominated_convergence (fun x => (w x) ^ 2)
      (fun n => ((hv_cont n).pow 2).aestronglyMeasurable) hw2.integrable_sq ?_ ?_
    · intro n
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hv_nn n x) (hv_le_w n x) 2
    · filter_upwards with x
      have hev : ∀ᶠ n in atTop, ‖x‖ ≤ R n := hR_tend.eventually (eventually_ge_atTop ‖x‖)
      apply tendsto_const_nhds.congr'
      filter_upwards [hev] with n hn
      rw [hv_zero n x hn, zero_pow (by decide : 2 ≠ 0)]
  have hv_near_lim : Tendsto (fun n => ∫ x, (L_near (v n) x) ^ 2) atTop (𝓝 0) := by
    rw [hzero_int]
    refine tendsto_integral_of_dominated_convergence (fun x => (Cn * w x) ^ 2)
      (fun n => (L_near_aestronglyMeasurable (hv_cont n).measurable).pow 2)
      (hw2.const_mul Cn).integrable_sq ?_ ?_
    · intro n
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsq := pow_le_pow_left₀ (abs_nonneg _) (hv_near_bd (hR_ge n) x) 2
      rwa [sq_abs] at hsq
    · filter_upwards with x
      have hev : ∀ᶠ n in atTop, ‖x‖ + 1 ≤ R n := hR_tend.eventually (eventually_ge_atTop (‖x‖ + 1))
      apply tendsto_const_nhds.congr'
      filter_upwards [hev] with n hn
      have hzero : L_near (v n) x = 0 := by
        unfold L_near
        apply setIntegral_eq_zero_of_forall_eq_zero
        intro z hz
        have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
        have h1 : ‖x + z‖ ≤ R n := (norm_add_le x z).trans (by linarith)
        have h2 : ‖x - z‖ ≤ R n := (norm_sub_le x z).trans (by linarith)
        rw [hv_zero n (x + z) h1, hv_zero n (x - z) h2, hv_zero n x (by linarith),
          zero_add, mul_zero, sub_self, mul_zero]
      rw [hzero, zero_pow (by decide : 2 ≠ 0)]
  have hfar_le_w : ∀ n x, 0 ≤ L_far (v n) x ∧ L_far (v n) x ≤ L_far w x := fun n x => by
    have hnn : 0 ≤ L_far (v n) x :=
      setIntegral_nonneg measurableSet_ball.compl (fun _ _ => mul_nonneg (by positivity) (hv_nn n _))
    have hmeas : AEStronglyMeasurable (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ) * v n (x + z))
        (volume.restrict (Metric.ball 0 1)ᶜ) :=
      (show Measurable (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ)) by fun_prop).aestronglyMeasurable.mul
        ((hv_cont n).comp (continuous_const.add continuous_id)).aestronglyMeasurable
    have hint_v : IntegrableOn (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ) * v n (x + z))
        (Metric.ball 0 1)ᶜ volume :=
      (hfar_z x).mono' hmeas ((ae_restrict_iff' measurableSet_ball.compl).mpr
        (.of_forall fun z _ => by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hv_nn n _))]
          exact mul_le_mul_of_nonneg_left (hv_le_w n _) (by positivity)))
    exact ⟨hnn, setIntegral_mono_on hint_v (hfar_z x) measurableSet_ball.compl
      (fun z _ => mul_le_mul_of_nonneg_left (hv_le_w n _) (by positivity))⟩
  have hv_far_lim : Tendsto (fun n => ∫ x, (L_far (v n) x) ^ 2) atTop (𝓝 0) := by
    rw [hzero_int]
    refine tendsto_integral_of_dominated_convergence (fun x => (L_far w x) ^ 2)
      (fun n => (L_far_aestronglyMeasurable (hv_cont n).measurable).pow 2)
      hfar_mem.integrable_sq ?_ ?_
    · intro n
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hfar_le_w n x).1 (hfar_le_w n x).2 2
    · filter_upwards with x
      have hpt : Tendsto (fun n => L_far (v n) x) atTop (𝓝 0) := by
        unfold L_far
        have hzero_set : (0 : ℝ) = ∫ _z in (Metric.ball (0 : TF082.X) 1)ᶜ, (0 : ℝ) := by simp
        rw [hzero_set]
        refine tendsto_integral_of_dominated_convergence
          (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ) * w (x + z)) ?_ (hfar_z x) ?_ ?_
        · intro n
          exact (show Measurable (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ)) by fun_prop).aestronglyMeasurable.mul
            ((hv_cont n).comp (continuous_const.add continuous_id)).aestronglyMeasurable
        · intro n
          filter_upwards with z
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hv_nn n _))]
          exact mul_le_mul_of_nonneg_left (hv_le_w n _) (by positivity)
        · filter_upwards with z
          have hev : ∀ᶠ n in atTop, ‖x + z‖ ≤ R n :=
            hR_tend.eventually (eventually_ge_atTop ‖x + z‖)
          apply tendsto_const_nhds.congr'
          filter_upwards [hev] with n hn
          rw [hv_zero n (x + z) hn, mul_zero]
      simpa using hpt.pow 2
  have hsum_lim : Tendsto (fun n =>
      3 * κ ^ 2 * (∫ x, (v n x) ^ 2) +
      3 * (1 / (2 * TF082.σ)) ^ 2 * (∫ x, (L_near (v n) x) ^ 2) +
      3 * (1 / TF082.σ) ^ 2 * (∫ x, (L_far (v n) x) ^ 2)) atTop (𝓝 0) := by
    have h := ((hv_lim_w.const_mul (3 * κ ^ 2)).add
      (hv_near_lim.const_mul (3 * (1 / (2 * TF082.σ)) ^ 2))).add
      (hv_far_lim.const_mul (3 * (1 / TF082.σ) ^ 2))
    simpa only [mul_zero, add_zero] using h
  refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hsum_lim
  have hi1 : Integrable (fun x => (v n x) ^ 2) volume :=
    (hw2.mono' (hv_cont n).aestronglyMeasurable
      (.of_forall fun x => by
        rw [Real.norm_of_nonneg (hv_nn n x)]
        exact hv_le_w n x)).integrable_sq
  have hi2 : Integrable (fun x => (L_near (v n) x) ^ 2) volume :=
    ((hw2.const_mul Cn).mono' (L_near_aestronglyMeasurable (hv_cont n).measurable)
      (.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact hv_near_bd (hR_ge n) x)).integrable_sq
  have hi3 : Integrable (fun x => (L_far (v n) x) ^ 2) volume :=
    (hfar_mem.mono' (L_far_aestronglyMeasurable (hv_cont n).measurable)
      (.of_forall fun x => by
        have hle := hfar_le_w n x
        rw [Real.norm_of_nonneg hle.1]
        exact hle.2)).integrable_sq
  have hdom : Integrable (fun x =>
      3 * κ ^ 2 * (v n x) ^ 2 +
      3 * (1 / (2 * TF082.σ)) ^ 2 * (L_near (v n) x) ^ 2 +
      3 * (1 / TF082.σ) ^ 2 * (L_far (v n) x) ^ 2) volume :=
    ((hi1.const_mul _).add (hi2.const_mul _)).add (hi3.const_mul _)
  have hpt : ∀ x, (L_op κ (v n) x) ^ 2 ≤
      3 * κ ^ 2 * (v n x) ^ 2 +
      3 * (1 / (2 * TF082.σ)) ^ 2 * (L_near (v n) x) ^ 2 +
      3 * (1 / TF082.σ) ^ 2 * (L_far (v n) x) ^ 2 := fun x => by
    unfold L_op
    have hsq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    have := hsq3 (κ * v n x) ((1 / (2 * TF082.σ)) * L_near (v n) x) ((1 / TF082.σ) * L_far (v n) x)
    linarith [show 3 * κ ^ 2 * (v n x) ^ 2 = 3 * (κ * v n x) ^ 2 by ring,
      show 3 * (1 / (2 * TF082.σ)) ^ 2 * (L_near (v n) x) ^ 2 =
        3 * ((1 / (2 * TF082.σ)) * L_near (v n) x) ^ 2 by ring,
      show 3 * (1 / TF082.σ) ^ 2 * (L_far (v n) x) ^ 2 =
        3 * ((1 / TF082.σ) * L_far (v n) x) ^ 2 by ring]
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hdom (.of_forall hpt)).trans_eq ?_
  have h12 : Integrable (fun x =>
      3 * κ ^ 2 * (v n x) ^ 2 + 3 * (1 / (2 * TF082.σ)) ^ 2 * (L_near (v n) x) ^ 2) volume :=
    (hi1.const_mul _).add (hi2.const_mul _)
  rw [integral_add h12 (hi3.const_mul _), integral_add (hi1.const_mul _) (hi2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]

private lemma L_op_cutoff_tendsto {κ ρ : ℝ} (hρ : 0 < ρ) :
    let r : ℕ → ℝ := fun n => 1 / (8 * ((n : ℝ) + 2))
    let R : ℕ → ℝ := fun n => (n : ℝ) + 2
    let h : ℕ → TF082.X → ℝ := fun n x => (1 - chi (r n) x) * chi (R n) x * Dot042.shell ρ (3 : ℝ) x
    Tendsto (fun n => ∫ x, (L_op κ (h n) x - L_op κ (Dot042.shell ρ (3 : ℝ)) x) ^ 2) atTop (𝓝 0) := by
  intro r R h
  let w : TF082.X → ℝ := Dot042.shell ρ (3 : ℝ)
  have hr_pos : ∀ n, 0 < r n := fun n => by unfold r; positivity
  have hr_small : ∀ n, r n < 1 / 8 := fun n => by
    unfold r
    have h1 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    have h1 := tendsto_one_div_add_two.const_mul (1 / 8 : ℝ)
    rw [mul_zero] at h1
    exact h1.congr (fun n => by unfold r; field_simp)
  have hR_ge : ∀ n, 2 ≤ R n := fun n => by unfold R; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR_tend : Tendsto R atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have h_in := L_op_inner_tendsto (κ := κ) hρ hr_pos hr_small hr_tend
  have h_out := L_op_outer_tendsto (κ := κ) hρ hR_ge hR_tend
  have hlin : ∀ n x, L_op κ (h n) x - L_op κ w x =
      -(L_op κ (fun y => chi (r n) y * w y) x +
        L_op κ (fun y => (1 - chi (R n) y) * w y) x) := by
    intro n x
    let u : TF082.X → ℝ := fun y => chi (r n) y * w y
    let v : TF082.X → ℝ := fun y => (1 - chi (R n) y) * w y
    have hpt_eq : ∀ y, h n y + u y + v y = w y := fun y => by
      have hdisj : chi (r n) y * (1 - chi (R n) y) = 0 := by
        by_cases hy : ‖y‖ ≤ R n
        · rw [chi_one (by linarith [hR_ge n]) hy, sub_self, mul_zero]
        · have hgt : 2 * r n ≤ ‖y‖ := by linarith [not_le.mp hy, hr_small n, hR_ge n]
          rw [chi_zero (hr_pos n) hgt, zero_mul]
      unfold h u v
      linear_combination w y * hdisj
    have hu_diff : ContDiff ℝ 2 u := (chi_contDiff (r n) 2).mul (shell_contDiff hρ 2)
    have hu_comp : HasCompactSupport u := (chi_compact (hr_pos n)).mul_right
    have hh_diff : ContDiff ℝ 2 (h n) :=
      ((contDiff_const.sub (chi_contDiff (r n) 2)).mul (chi_contDiff (R n) 2)).mul (shell_contDiff hρ 2)
    have hh_comp : HasCompactSupport (h n) :=
      ((chi_compact (by linarith [hR_ge n] : 0 < R n)).mul_left).mul_right
    have hnear_int_of_c2 : ∀ f : TF082.X → ℝ, ContDiff ℝ 2 f → HasCompactSupport f →
        IntegrableOn (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ) * (f (x + z) + f (x - z) - 2 * f x))
          (Metric.ball 0 1) volume := fun f hf hfc => by
      obtain ⟨K, hlip⟩ := fderiv_lip_of_compact hf hfc
      have hmeas : AEStronglyMeasurable
          (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ) * (f (x + z) + f (x - z) - 2 * f x))
          (volume.restrict (Metric.ball 0 1)) := by
        have hc' : Continuous (fun z : TF082.X => f (x + z) + f (x - z) - 2 * f x) :=
          ((hf.continuous.comp (continuous_const.add continuous_id)).add
            (hf.continuous.comp (continuous_const.sub continuous_id))).sub continuous_const
        exact (show Measurable (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ)) by fun_prop).aestronglyMeasurable.mul
          hc'.aestronglyMeasurable
      refine (inv_norm_ball_integrable.const_mul (2 * (K : ℝ))).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with z _
      rw [norm_mul, Real.norm_of_nonneg (rpow_nonneg (norm_nonneg z) _), Real.norm_eq_abs]
      rcases (norm_nonneg z).eq_or_lt with hz0 | hzpos
      · simp [← hz0]
      · refine (mul_le_mul_of_nonneg_left
          (second_diff_bound_of_fderiv_lip (hf.of_le (by decide)) hlip x z)
          (rpow_nonneg (norm_nonneg z) _)).trans_eq ?_
        rw [Real.rpow_neg hzpos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        field_simp
    have hnw := (L_near_shell_memLp hρ).1 x
    have hnh := hnear_int_of_c2 (h n) hh_diff hh_comp
    have hnu := hnear_int_of_c2 u hu_diff hu_comp
    have hnv : IntegrableOn (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ) * (v (x + z) + v (x - z) - 2 * v x))
        (Metric.ball 0 1) volume := by
      refine (hnw.sub (hnh.add hnu)).congr (.of_forall fun z => ?_)
      simp only [Pi.sub_apply, Pi.add_apply]
      have h1 := hpt_eq (x + z); have h2 := hpt_eq (x - z); have h3 := hpt_eq x
      linear_combination ‖z‖ ^ (-3 : ℝ) * (-h1 - h2 + 2 * h3)
    have hnear_eq : L_near (h n) x + L_near u x + L_near v x = L_near w x := by
      unfold L_near
      have hnhu : IntegrableOn (fun z : TF082.X =>
          ‖z‖ ^ (-3 : ℝ) * (h n (x + z) + h n (x - z) - 2 * h n x) +
          ‖z‖ ^ (-3 : ℝ) * (u (x + z) + u (x - z) - 2 * u x)) (Metric.ball 0 1) volume :=
        hnh.add hnu
      rw [← integral_add hnh hnu, ← integral_add hnhu hnv]
      refine setIntegral_congr_fun measurableSet_ball fun z _ => ?_
      have h1 := hpt_eq (x + z); have h2 := hpt_eq (x - z); have h3 := hpt_eq x
      linear_combination ‖z‖ ^ (-3 : ℝ) * (h1 + h2 - 2 * h3)
    have hfw := (L_far_shell_memLp hρ).1 x
    have hfar_int_le : ∀ f : TF082.X → ℝ, Continuous f → (∀ y, 0 ≤ f y ∧ f y ≤ w y) →
        IntegrableOn (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ) * f (x + z))
          (Metric.ball 0 1)ᶜ volume := fun f hf hfb => by
      have hmeas : AEStronglyMeasurable (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ) * f (x + z))
          (volume.restrict (Metric.ball 0 1)ᶜ) :=
        (show Measurable (fun z : TF082.X => ‖z‖ ^ (-3 : ℝ)) by fun_prop).aestronglyMeasurable.mul
          (hf.comp (continuous_const.add continuous_id)).aestronglyMeasurable
      exact hfw.mono' hmeas ((ae_restrict_iff' measurableSet_ball.compl).mpr
        (.of_forall fun z _ => by
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (hfb _).1)]
          exact mul_le_mul_of_nonneg_left (hfb _).2 (by positivity)))
    have hfh := hfar_int_le (h n) hh_diff.continuous (fun y => by
      have hb1 := chi_bounds (r n) y; have hb2 := chi_bounds (R n) y
      have hp := Dot042.shell_pos ρ (3 : ℝ) y
      refine ⟨mul_nonneg (mul_nonneg (by linarith) hb2.1) hp.le, ?_⟩
      have hle1 : (1 - chi (r n) y) * chi (R n) y ≤ 1 := by nlinarith
      exact mul_le_of_le_one_left hp.le hle1)
    have hfu := hfar_int_le u hu_diff.continuous (fun y => by
      have hb := chi_bounds (r n) y; have hp := Dot042.shell_pos ρ (3 : ℝ) y
      exact ⟨mul_nonneg hb.1 hp.le, mul_le_of_le_one_left hp.le hb.2⟩)
    have hfv := hfar_int_le v
      ((contDiff_const.sub (chi_contDiff (R n) 0)).continuous.mul (shell_contDiff hρ 0).continuous)
      (fun y => by
        have hb := chi_bounds (R n) y; have hp := Dot042.shell_pos ρ (3 : ℝ) y
        exact ⟨mul_nonneg (by linarith) hp.le, mul_le_of_le_one_left hp.le (by linarith)⟩)
    have hfar_eq : L_far (h n) x + L_far u x + L_far v x = L_far w x := by
      unfold L_far
      have hfhu : IntegrableOn (fun z : TF082.X =>
          ‖z‖ ^ (-3 : ℝ) * h n (x + z) + ‖z‖ ^ (-3 : ℝ) * u (x + z))
          (Metric.ball 0 1)ᶜ volume := hfh.add hfu
      rw [← integral_add hfh hfu, ← integral_add hfhu hfv]
      refine setIntegral_congr_fun measurableSet_ball.compl fun z _ => ?_
      have h1 := hpt_eq (x + z)
      linear_combination ‖z‖ ^ (-3 : ℝ) * h1
    have h0 := hpt_eq x
    unfold L_op
    linear_combination κ * h0 + (1 / (2 * TF082.σ)) * hnear_eq + (1 / TF082.σ) * hfar_eq
  have hsum : Tendsto (fun n =>
      2 * (∫ x, (L_op κ (fun y => chi (r n) y * w y) x) ^ 2) +
      2 * (∫ x, (L_op κ (fun y => (1 - chi (R n) y) * w y) x) ^ 2)) atTop (𝓝 0) := by
    simpa using (h_in.const_mul 2).add (h_out.const_mul 2)
  refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_) hsum
  have hmem_h : MemLp (L_op κ (h n)) 2 volume :=
    L_op_memLp_compact
      (((contDiff_const.sub (chi_contDiff (r n) 2)).mul (chi_contDiff (R n) 2)).mul
        (shell_contDiff hρ 2))
      (((chi_compact (by linarith [hR_ge n] : 0 < R n)).mul_left).mul_right)
  have hmem_u : MemLp (L_op κ (fun y => chi (r n) y * w y)) 2 volume :=
    L_op_memLp_compact ((chi_contDiff (r n) 2).mul (shell_contDiff hρ 2))
      ((chi_compact (hr_pos n)).mul_right)
  have hmem_v : MemLp (L_op κ (fun y => (1 - chi (R n) y) * w y)) 2 volume := by
    have heq : L_op κ (fun y => (1 - chi (R n) y) * w y) =
        fun x => -(L_op κ (h n) x - L_op κ w x) - L_op κ (fun y => chi (r n) y * w y) x := by
      funext x; linarith [hlin n x]
    rw [heq]
    exact ((hmem_h.sub (L_op_shell_memLp hρ)).neg).sub hmem_u
  have hdom : Integrable (fun x =>
      2 * (L_op κ (fun y => chi (r n) y * w y) x) ^ 2 +
      2 * (L_op κ (fun y => (1 - chi (R n) y) * w y) x) ^ 2) volume :=
    (hmem_u.integrable_sq.const_mul 2).add (hmem_v.integrable_sq.const_mul 2)
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) hdom (.of_forall fun x => ?_)).trans_eq ?_
  · rw [hlin n x, neg_sq]
    nlinarith [sq_nonneg (L_op κ (fun y => chi (r n) y * w y) x -
      L_op κ (fun y => (1 - chi (R n) y) * w y) x)]
  · rw [integral_add (hmem_u.integrable_sq.const_mul 2) (hmem_v.integrable_sq.const_mul 2),
      integral_const_mul, integral_const_mul]

private lemma zero_of_orth_smooth_nonneg {g : TF082.X → ℝ} (hg : MemLp g 2 volume)
    (horth : ∀ u : TF082.X → ℝ, (∀ k : ℕ, ContDiff ℝ k u) → HasCompactSupport u →
      (∀ x, 0 ≤ u x) → (∫ x, g x * u x) = 0) :
    g =ᵐ[volume] (0 : TF082.X → ℝ) := by
  let r : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hp : ∀ n, 0 < r n := fun n => by unfold r; positivity
  have hloc : LocallyIntegrable g volume := hg.locallyIntegrable (by norm_num)
  have hae := TF082.Approx.ker086_ae hp tendsto_one_div_add_atTop_nhds_zero_nat hloc
  filter_upwards [hae] with x hx
  have hzero : ∀ n, TF082.Approx.moll (TF082.Approx.ker086 (r n)) g x = 0 := fun n => by
    let u : TF082.X → ℝ := fun y => TF082.Approx.ker086 (r n) (x - y)
    have hu_diff : ∀ k : ℕ, ContDiff ℝ k u := fun k =>
      (TF082.Approx.ker086_diff (r n) k).comp (contDiff_const.sub contDiff_id)
    have hu_comp : HasCompactSupport u :=
      (TF082.Approx.ker086_compact (hp n)).comp_homeomorph (Homeomorph.subLeft x)
    have hu_nn : ∀ y, 0 ≤ u y := fun y => TF082.Approx.ker086_nn (hp n) (x - y)
    have hval : TF082.Approx.moll (TF082.Approx.ker086 (r n)) g x = ∫ y, g y * u y := by
      unfold TF082.Approx.moll
      rw [convolution_eq_swap]
      apply integral_congr_ae
      filter_upwards with y
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, u]
      ring
    rw [hval]
    exact horth u hu_diff hu_comp hu_nn
  simp_rw [hzero] at hx
  exact tendsto_nhds_unique hx tendsto_const_nhds

private lemma L_op_shell_eq_gen {κ : ℝ}
    (hκ : κ = -((deriv Real.Gamma (3 / 2) / Real.Gamma (3 / 2)) +
      (deriv Real.Gamma 1 / Real.Gamma 1)) / 2 - Real.log 2)
    {ρ : ℝ} (hρ : 0 < ρ) :
    L_op κ (Dot042.shell ρ (3 : ℝ) : TF082.X → ℝ) =ᵐ[volume] Dot042.gen 3 ρ := by
  let w : TF082.X → ℝ := Dot042.shell ρ (3 : ℝ)
  have hL_mem : MemLp (L_op κ w) 2 volume := L_op_shell_memLp hρ
  have hg_mem : MemLp (Dot042.gen 3 ρ) 2 volume := Dot042.gen_two (by decide : 1 ≤ 3) hρ
  have hdiff_zero : (fun x => L_op κ w x - Dot042.gen 3 ρ x) =ᵐ[volume] (0 : TF082.X → ℝ) := by
    apply zero_of_orth_smooth_nonneg (hL_mem.sub hg_mem)
    intro u hud huc hunn
    have huE : TF086transfer.Espace u := TF082.smooth_space hud huc
    have huD : Dot042.Domain (7 / 4) u := smooth_domain hud huc
    have hu2 : MemLp u 2 volume := huE.1
    have hwE : TF086transfer.Espace w := shell_espace hρ
    have hwD : Dot042.Domain (7 / 4) w :=
      Dot042.shell_space (N := 3) (by decide : 1 ≤ 3) hρ
        (by norm_num : (7 : ℝ) / 4 ≤ 7 / 4) (by norm_num : 3 * (3 : ℝ) / 4 ≤ 3)
    let r : ℕ → ℝ := fun n => 1 / (8 * ((n : ℝ) + 2))
    let R : ℕ → ℝ := fun n => (n : ℝ) + 2
    let h : ℕ → TF082.X → ℝ := fun n x => (1 - chi (r n) x) * chi (R n) x * w x
    have hh_diff : ∀ n (k : ℕ), ContDiff ℝ k (h n) := fun n k =>
      ((contDiff_const.sub (chi_contDiff (r n) k)).mul (chi_contDiff (R n) k)).mul
        (shell_contDiff hρ k)
    have hh_comp : ∀ n, HasCompactSupport (h n) := fun n =>
      ((chi_compact (show 0 < R n by unfold R; positivity)).mul_left).mul_right
    have hh_eq : ∀ n, (∫ x, L_op κ (h n) x * u x) = ∫ x, L_op κ u x * h n x := fun n => by
      have hhE : TF086transfer.Espace (h n) := TF082.smooth_space (hh_diff n) (hh_comp n)
      rw [← J_bilin_eq_dot_L_op huE (hh_diff n 2) (hh_comp n),
        J_bilin_symm huE hhE, J_bilin_eq_dot_L_op hhE (hud 2) huc]
    have hL_tend : Tendsto (fun n => ∫ x, L_op κ (h n) x * u x) atTop (𝓝 (∫ x, L_op κ w x * u x)) := by
      have hcut := L_op_cutoff_tendsto (κ := κ) hρ
      have hdiff_l2 : Tendsto (fun n => ∫ x, (L_op κ (h n) x - L_op κ w x) * u x) atTop (𝓝 0) := by
        have h0 := hcut.mul_const (TfcTf000.massL2 u)
        rw [zero_mul] at h0
        refine Dot042.tendsto_sq h0 (.of_forall fun n => ?_)
        have hmem_h : MemLp (L_op κ (h n)) 2 volume := L_op_memLp_compact (hh_diff n 2) (hh_comp n)
        have hcs := Dot042.square_pair_bound (hmem_h.sub hL_mem) hu2
        have hrew : TfcTf000.massL2 (L_op κ (h n) - L_op κ w) =
            ∫ x, (L_op κ (h n) x - L_op κ w x) ^ 2 := by
          unfold TfcTf000.massL2 TfcTf000.lebesgue
          apply integral_congr_ae; filter_upwards with x; simp [sq_abs]
        rwa [hrew] at hcs
      have hadd := hdiff_l2.add_const (∫ x, L_op κ w x * u x)
      rw [zero_add] at hadd
      refine hadd.congr fun n => ?_
      have hi1 : Integrable (fun x => L_op κ (h n) x * u x) volume :=
        (L_op_memLp_compact (hh_diff n 2) (hh_comp n)).integrable_mul hu2
      have hi2 : Integrable (fun x => L_op κ w x * u x) volume := hL_mem.integrable_mul hu2
      have hsub : (∫ x, (L_op κ (h n) x - L_op κ w x) * u x) =
          (∫ x, L_op κ (h n) x * u x) - ∫ x, L_op κ w x * u x := by
        rw [← integral_sub hi1 hi2]
        apply integral_congr_ae; filter_upwards with x; ring
      rw [hsub, sub_add_cancel]
    have hR_tend : Tendsto (fun n => ∫ x, L_op κ u x * h n x) atTop (𝓝 (∫ x, L_op κ u x * w x)) := by
      have hLu_mem : MemLp (L_op κ u) 2 volume := L_op_memLp_compact (hud 2) huc
      have hdom : Integrable (fun x => ‖L_op κ u x‖ * w x) volume :=
        hLu_mem.norm.integrable_mul hwE.1
      refine tendsto_integral_of_dominated_convergence (fun x => ‖L_op κ u x‖ * w x)
        (fun n => (L_op_aestronglyMeasurable (hud 0).continuous.measurable).mul
          (hh_diff n 0).continuous.aestronglyMeasurable) hdom ?_ ?_
      · intro n
        filter_upwards with x
        rw [norm_mul]
        have hb1 := chi_bounds (r n) x; have hb2 := chi_bounds (R n) x
        have hp := Dot042.shell_pos ρ (3 : ℝ) x
        have hnn : 0 ≤ h n x := mul_nonneg (mul_nonneg (by linarith) hb2.1) hp.le
        have hle : h n x ≤ w x := mul_le_of_le_one_left hp.le (by nlinarith)
        rw [Real.norm_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
      · filter_upwards [volume.ae_ne (0 : TF082.X)] with x hx0
        have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        have hr_ev : ∀ᶠ n in atTop, 2 * r n ≤ ‖x‖ := by
          have hr_lim : Tendsto (fun n => 2 * r n) atTop (𝓝 0) := by
            have h1 := tendsto_one_div_add_two.const_mul (1 / 4 : ℝ)
            rw [mul_zero] at h1
            exact h1.congr (fun n => by unfold r; field_simp; ring)
          exact hr_lim.eventually (ge_mem_nhds hxpos)
        have hR_ev : ∀ᶠ n in atTop, ‖x‖ ≤ R n :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually (eventually_ge_atTop ‖x‖)
        apply tendsto_const_nhds.congr'
        filter_upwards [hr_ev, hR_ev] with n hrn hRn
        have h1 : chi (r n) x = 0 := chi_zero (by unfold r; positivity) hrn
        have h2 : chi (R n) x = 1 := chi_one (by unfold R; positivity) hRn
        simp [h, h1, h2]
    have hEq_int : (∫ x, L_op κ w x * u x) = ∫ x, L_op κ u x * w x :=
      tendsto_nhds_unique (hL_tend.congr hh_eq) hR_tend
    have hgen_eq : (∫ x, L_op κ u x * w x) = ∫ x, Dot042.gen 3 ρ x * u x := by
      rw [← J_bilin_eq_dot_L_op hwE (hud 2) huc, J_bilin_symm hwE huE,
        J_bilin_eq_mixed hκ huE hwE huD hwD]
      dsimp only [w]
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Dot042.mixed_shell (by decide : 1 ≤ 3) hρ le_rfl (by norm_num) huD (.of_forall hunn),
        Dot042.dot_symm u (Dot042.shell ρ ((3 : ℕ) : ℝ)), Dot042.dot_symm u (Dot042.shellD ρ),
        ← Dot042.dot_gen (by decide : 1 ≤ 3) hρ hu2]
      rfl
    have hi1 : Integrable (fun x => L_op κ w x * u x) volume := hL_mem.integrable_mul hu2
    have hi2 : Integrable (fun x => Dot042.gen 3 ρ x * u x) volume := hg_mem.integrable_mul hu2
    have hsub : (∫ x, (L_op κ w x - Dot042.gen 3 ρ x) * u x) =
        (∫ x, L_op κ w x * u x) - ∫ x, Dot042.gen 3 ρ x * u x := by
      rw [← integral_sub hi1 hi2]
      apply integral_congr_ae; filter_upwards with x; ring
    simp only [Pi.sub_apply]
    rw [hsub, hEq_int, hgen_eq, sub_self]
  filter_upwards [hdiff_zero] with x hx
  exact sub_eq_zero.mp hx

private lemma linWeight_W_memLp {t : ℝ} (ht : t ∈ Dot042.small) :
    MemLp (Dot042.linWeight (Dot042.W 3 t)) 2 volume := by
  have hρ : 0 < Dot042.radiusT 3 t := Dot042.radiusT_pos 3 ht
  let C : ℝ := |Real.log (1 / 2)| + |Real.log (3 / 2)| + |Dot042.evenLog t| + 2 / 3
  have hC : 0 ≤ C := by unfold C; positivity
  have hE_bd : ∀ x : TF082.X, |Dot042.E 3 t x + 2 / (3 : ℝ)| ≤ C := fun x => by
    have hlat := Dot042.lat_range 3 x
    have ht1 : -(1 / 2 : ℝ) ≤ t := ht.1
    have ht2 : t ≤ 1 / 2 := ht.2
    have hlo : (1 / 2 : ℝ) ≤ 1 + t * Dot042.lat 3 x := by nlinarith [hlat.1, hlat.2]
    have hhi : 1 + t * Dot042.lat 3 x ≤ 3 / 2 := by nlinarith [hlat.1, hlat.2]
    have hlog_lo : Real.log (1 / 2) ≤ Real.log (1 + t * Dot042.lat 3 x) :=
      Real.log_le_log (by norm_num) hlo
    have hlog_hi : Real.log (1 + t * Dot042.lat 3 x) ≤ Real.log (3 / 2) :=
      Real.log_le_log (by linarith) hhi
    have hlog_abs : |Real.log (1 + t * Dot042.lat 3 x)| ≤ |Real.log (1 / 2)| + |Real.log (3 / 2)| :=
      abs_le.mpr ⟨by linarith [neg_abs_le (Real.log (1 / 2)), abs_nonneg (Real.log (3 / 2))],
        by linarith [le_abs_self (Real.log (3 / 2)), abs_nonneg (Real.log (1 / 2))]⟩
    unfold Dot042.E C
    linarith [abs_add_le (Real.log (1 + t * Dot042.lat 3 x) - Dot042.evenLog t) (2 / 3),
      abs_sub (Real.log (1 + t * Dot042.lat 3 x)) (Dot042.evenLog t),
      abs_of_pos (show (0 : ℝ) < 2 / 3 by norm_num)]
  have hE_meas : Measurable (fun x : TF082.X => Dot042.E 3 t x + 2 / (3 : ℝ)) := by
    unfold Dot042.E
    exact ((measurable_const.add (measurable_const.mul (Dot042.lat_meas 3))).log.sub
      measurable_const).add measurable_const
  have hW_mem : MemLp (Dot042.W 3 t) 2 volume := Dot042.shell_two (by decide : 1 ≤ 3) hρ
  have hW_meas : Measurable (Dot042.W 3 t) := (shell_contDiff hρ 0).continuous.measurable
  have hWE_mem : MemLp (fun x : TF082.X => 3 * Dot042.W 3 t x * (Dot042.E 3 t x + 2 / (3 : ℝ))) 2 volume := by
    refine (hW_mem.const_mul (3 * C)).mono'
      (((measurable_const.mul hW_meas).mul hE_meas).aestronglyMeasurable) (.of_forall fun x => ?_)
    unfold Dot042.W
    simp only [Nat.cast_ofNat]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (Dot042.shell_pos (Dot042.radiusT 3 t) (3 : ℝ) x)]
    have h1 := mul_le_mul_of_nonneg_left (hE_bd x)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (Dot042.shell_pos (Dot042.radiusT 3 t) (3 : ℝ) x).le)
    linarith
  have heq : Dot042.linWeight (Dot042.W 3 t) = fun x : TF082.X =>
      3 * (Dot042.gen 3 (Dot042.radiusT 3 t) x - Dot042.threshold 3 * Dot042.W 3 t x) -
      3 * Dot042.W 3 t x * (Dot042.E 3 t x + 2 / (3 : ℝ)) := by
    funext x
    have hbal := Dot042.gen_balance (by decide : 1 ≤ 3) ht x
    simp only [Nat.cast_ofNat] at hbal
    linarith
  rw [heq]
  exact (((Dot042.gen_two (by decide : 1 ≤ 3) hρ).sub
    (hW_mem.const_mul (Dot042.threshold 3))).const_mul 3).sub hWE_mem

private lemma limit_kernelEq {κ : ℝ}
    (hκ : κ = -((deriv Real.Gamma (3 / 2) / Real.Gamma (3 / 2)) +
      (deriv Real.Gamma 1 / Real.Gamma 1)) / 2 - Real.log 2)
    {s : ℕ → ℝ} {f g d : ℕ → TF082.X → ℝ} {Z : ℕ → ℝ} {v : TF082.X → ℝ}
    (hs_pos : ∀ j, 0 < s j)
    (hs_tend : Tendsto s atTop (𝓝 0))
    (hf_val : ∀ j, TF082.valid (f j))
    (hg_val : ∀ j, TF082.valid (g j))
    (hf_cen : ∀ j, TF082.centered (f j))
    (hg_cen : ∀ j, TF082.centered (g j))
    (hf_max : ∀ j u, TF082.valid u →
      TF082.J κ u - s j * TF082.M u / 2 ≤ TF082.J κ (f j) - s j * TF082.M (f j) / 2)
    (hg_max : ∀ j u, TF082.valid u →
      TF082.J κ u - s j * TF082.M u / 2 ≤ TF082.J κ (g j) - s j * TF082.M (g j) / 2)
    (hS_tend : Tendsto (fun j => TF082.J κ (f j) - s j * TF082.M (f j) / 2) atTop
      (𝓝 (Dot042.threshold 3)))
    (hf_l2 : Tendsto (fun j => ∫ x, (f j x - Dot042.bubble 3 x) ^ 2) atTop (𝓝 0))
    (hg_l2 : Tendsto (fun j => ∫ x, (g j x - Dot042.bubble 3 x) ^ 2) atTop (𝓝 0))
    (hZ_pos : ∀ j, 0 < Z j)
    (hd_def : ∀ j x, d j x = (f j x - g j x) / Z j)
    (hd_mass : ∀ j, TfcTf000.massL2 (d j) = 1)
    (hv_mem : MemLp v 2 volume)
    (hv_weak : Dot042.WeakTo d v) :
    Dot042.kernelEq v := by
  intro t ht
  let ρ : ℝ := Dot042.radiusT 3 t
  have hρ : 0 < ρ := Dot042.radiusT_pos 3 ht
  let w : TF082.X → ℝ := Dot042.shell ρ (3 : ℝ)
  let r : ℕ → ℝ := fun n => 1 / (8 * ((n : ℝ) + 2))
  let R : ℕ → ℝ := fun n => (n : ℝ) + 2
  let h : ℕ → TF082.X → ℝ := fun n x => (1 - chi (r n) x) * chi (R n) x * w x
  have hr_pos : ∀ n, 0 < r n := fun n => by unfold r; positivity
  have hR_ge : ∀ n, 2 ≤ R n := fun n => by unfold R; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hh_diff : ∀ n (k : ℕ), ContDiff ℝ k (h n) := fun n k =>
    ((contDiff_const.sub (chi_contDiff (r n) k)).mul (chi_contDiff (R n) k)).mul
      (shell_contDiff hρ k)
  have hh_comp : ∀ n, HasCompactSupport (h n) := fun n =>
    ((chi_compact (show 0 < R n by linarith [hR_ge n])).mul_left).mul_right
  have hh_supp : ∀ n (x : TF082.X), h n x ≠ 0 → r n ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * R n := fun n x hx => by
    constructor
    · by_contra hlt
      have hle : ‖x‖ ≤ r n := le_of_not_ge hlt
      apply hx
      simp [h, chi_one (hr_pos n) hle]
    · by_contra hgt
      have hge : 2 * R n ≤ ‖x‖ := le_of_not_ge hgt
      apply hx
      simp [h, chi_zero (show 0 < R n by linarith [hR_ge n]) hge]
  have hr_le_2R : ∀ n, r n ≤ 2 * R n := fun n => by
    have h1 : r n < 1 / 8 := by
      unfold r
      have : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith [hR_ge n]
  have h_eq : ∀ n, (∫ x, L_op κ (h n) x * v x) =
      ∫ x, (Dot042.threshold 3 - (2 / 3) * (Real.log (Dot042.bubble 3 x) + 1)) * h n x * v x :=
    fun n => annulus_test_eq hs_pos hs_tend hf_val hg_val hf_cen hg_cen hf_max hg_max hS_tend
      hf_l2 hg_l2 hZ_pos hd_def hd_mass hv_weak (hh_diff n) (hh_comp n) (hr_pos n) (hr_le_2R n)
      (hh_supp n)
  have hL_mem : MemLp (L_op κ w) 2 volume := L_op_shell_memLp hρ
  have hL_tend : Tendsto (fun n => ∫ x, L_op κ (h n) x * v x) atTop (𝓝 (∫ x, L_op κ w x * v x)) := by
    have hcut := L_op_cutoff_tendsto (κ := κ) hρ
    have hdiff_l2 : Tendsto (fun n => ∫ x, (L_op κ (h n) x - L_op κ w x) * v x) atTop (𝓝 0) := by
      have h0 := hcut.mul_const (TfcTf000.massL2 v)
      rw [zero_mul] at h0
      refine Dot042.tendsto_sq h0 (.of_forall fun n => ?_)
      have hmem_h : MemLp (L_op κ (h n)) 2 volume := L_op_memLp_compact (hh_diff n 2) (hh_comp n)
      have hcs := Dot042.square_pair_bound (hmem_h.sub hL_mem) hv_mem
      have hrew : TfcTf000.massL2 (L_op κ (h n) - L_op κ w) =
          ∫ x, (L_op κ (h n) x - L_op κ w x) ^ 2 := by
        unfold TfcTf000.massL2 TfcTf000.lebesgue
        apply integral_congr_ae; filter_upwards with x; simp [sq_abs]
      rwa [hrew] at hcs
    have hadd := hdiff_l2.add_const (∫ x, L_op κ w x * v x)
    rw [zero_add] at hadd
    refine hadd.congr fun n => ?_
    have hi1 : Integrable (fun x => L_op κ (h n) x * v x) volume :=
      (L_op_memLp_compact (hh_diff n 2) (hh_comp n)).integrable_mul hv_mem
    have hi2 : Integrable (fun x => L_op κ w x * v x) volume := hL_mem.integrable_mul hv_mem
    have hsub : (∫ x, (L_op κ (h n) x - L_op κ w x) * v x) =
        (∫ x, L_op κ (h n) x * v x) - ∫ x, L_op κ w x * v x := by
      rw [← integral_sub hi1 hi2]
      apply integral_congr_ae; filter_upwards with x; ring
    rw [hsub, sub_add_cancel]
  let q : TF082.X → ℝ := fun x =>
    (Dot042.threshold 3 - (2 / 3) * (Real.log (Dot042.bubble 3 x) + 1)) * w x
  have hq_eq : q = fun x => Dot042.threshold 3 * Dot042.W 3 t x +
      (1 / 3) * Dot042.linWeight (Dot042.W 3 t) x := by
    funext x
    unfold q Dot042.linWeight Dot042.W
    dsimp only [w, ρ]
    simp only [Nat.cast_ofNat]
    ring
  have hq_mem : MemLp q 2 volume := by
    rw [hq_eq]
    exact ((Dot042.shell_two (by decide : 1 ≤ 3) hρ).const_mul (Dot042.threshold 3)).add
      ((linWeight_W_memLp ht).const_mul (1 / 3))
  have hR_tend : Tendsto (fun n =>
      ∫ x, (Dot042.threshold 3 - (2 / 3) * (Real.log (Dot042.bubble 3 x) + 1)) * h n x * v x)
      atTop (𝓝 (∫ x, q x * v x)) := by
    have hdom : Integrable (fun x => ‖q x‖ * ‖v x‖) volume := hq_mem.norm.integrable_mul hv_mem.norm
    have hrew_fn : ∀ n x,
        (Dot042.threshold 3 - (2 / 3) * (Real.log (Dot042.bubble 3 x) + 1)) * h n x * v x =
        ((1 - chi (r n) x) * chi (R n) x) * (q x * v x) := fun n x => by
      unfold h q; ring
    simp_rw [hrew_fn]
    refine tendsto_integral_of_dominated_convergence (fun x => ‖q x‖ * ‖v x‖)
      (fun n => (((contDiff_const.sub (chi_contDiff (r n) 0)).continuous.mul
        (chi_contDiff (R n) 0).continuous).aestronglyMeasurable).mul
        (hq_mem.aestronglyMeasurable.mul hv_mem.aestronglyMeasurable)) hdom ?_ ?_
    · intro n
      filter_upwards with x
      have hb1 := chi_bounds (r n) x; have hb2 := chi_bounds (R n) x
      have hc_nn : 0 ≤ (1 - chi (r n) x) * chi (R n) x := mul_nonneg (by linarith) hb2.1
      have hc_le : (1 - chi (r n) x) * chi (R n) x ≤ 1 := by nlinarith
      rw [norm_mul, Real.norm_of_nonneg hc_nn, norm_mul]
      exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hc_le
    · filter_upwards [volume.ae_ne (0 : TF082.X)] with x hx0
      have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hr_ev : ∀ᶠ n in atTop, 2 * r n ≤ ‖x‖ := by
        have hr_lim : Tendsto (fun n => 2 * r n) atTop (𝓝 0) := by
          have h1 := tendsto_one_div_add_two.const_mul (1 / 4 : ℝ)
          rw [mul_zero] at h1
          exact h1.congr (fun n => by unfold r; field_simp; ring)
        exact hr_lim.eventually (ge_mem_nhds hxpos)
      have hR_ev : ∀ᶠ n in atTop, ‖x‖ ≤ R n :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).eventually (eventually_ge_atTop ‖x‖)
      apply tendsto_const_nhds.congr'
      filter_upwards [hr_ev, hR_ev] with n hrn hRn
      have h1 : chi (r n) x = 0 := chi_zero (hr_pos n) hrn
      have h2 : chi (R n) x = 1 := chi_one (by linarith [hR_ge n]) hRn
      simp [h1, h2]
  have hLv_eq : (∫ x, L_op κ w x * v x) = ∫ x, q x * v x :=
    tendsto_nhds_unique (hL_tend.congr h_eq) hR_tend
  have hgen_eq : (∫ x, Dot042.gen 3 ρ x * v x) = ∫ x, q x * v x := by
    rw [← hLv_eq]
    apply integral_congr_ae
    filter_upwards [L_op_shell_eq_gen hκ hρ] with x hx
    rw [hx]
  have hi1 : Integrable (fun x => Dot042.gen 3 ρ x * v x) volume :=
    (Dot042.gen_two (by decide : 1 ≤ 3) hρ).integrable_mul hv_mem
  have hi2 : Integrable (fun x => q x * v x) volume := hq_mem.integrable_mul hv_mem
  have hsub : (∫ x, (Dot042.gen 3 ρ x * v x - q x * v x)) = 0 := by
    rw [integral_sub hi1 hi2, hgen_eq, sub_self]
  refine Eq.trans (integral_congr_ae ?_) hsub
  filter_upwards with x
  have hbal := Dot042.gen_balance (by decide : 1 ≤ 3) ht x
  simp only [Nat.cast_ofNat] at hbal
  unfold q Dot042.linWeight Dot042.W at *
  dsimp only [w, ρ] at *
  simp only [Nat.cast_ofNat] at *
  linear_combination -(v x / 3) * hbal

-- =========================================================================
-- Section 5: Mass and entropy orthogonality rows
-- =========================================================================

private lemma limit_mass_orth
    {f g d : ℕ → TF082.X → ℝ} {Z : ℕ → ℝ} {v : TF082.X → ℝ}
    (hf_val : ∀ j, TF082.valid (f j))
    (hg_val : ∀ j, TF082.valid (g j))
    (hf_l2 : Tendsto (fun j => ∫ x, (f j x - Dot042.bubble 3 x) ^ 2) atTop (𝓝 0))
    (hg_l2 : Tendsto (fun j => ∫ x, (g j x - Dot042.bubble 3 x) ^ 2) atTop (𝓝 0))
    (hZ_pos : ∀ j, 0 < Z j)
    (hd_def : ∀ j x, d j x = (f j x - g j x) / Z j)
    (hd_mass : ∀ j, TfcTf000.massL2 (d j) = 1)
    (hv_weak : Dot042.WeakTo d v) :
    Dot042.dot (Dot042.bubble 3) v = 0 := by
  have hd_mem : ∀ j, MemLp (d j) 2 volume := fun j => by
    have heq : d j = fun x => (Z j)⁻¹ * (f j x - g j x) := by
      funext x; rw [hd_def j x, div_eq_inv_mul]
    rw [heq]
    exact ((hf_val j).mem.sub (hg_val j).mem).const_mul (Z j)⁻¹
  have hfl2 : Tendsto (fun j => TfcTf000.massL2 (f j - Dot042.bubble 3)) atTop (𝓝 0) := by
    refine hf_l2.congr fun j => ?_
    unfold TfcTf000.massL2 TfcTf000.lebesgue
    apply integral_congr_ae; filter_upwards with x; simp [sq_abs]
  have hgl2 : Tendsto (fun j => TfcTf000.massL2 (g j - Dot042.bubble 3)) atTop (𝓝 0) := by
    refine hg_l2.congr fun j => ?_
    unfold TfcTf000.massL2 TfcTf000.lebesgue
    apply integral_congr_ae; filter_upwards with x; simp [sq_abs]
  have hb_mem : MemLp (Dot042.bubble 3) 2 volume := Dot042.bubble_l2 3 (by decide : 1 ≤ 3)
  have hlim_f := Dot042.moving_pair hd_mem hd_mass hv_weak hb_mem
    (.of_forall fun j => (hf_val j).mem) hfl2
  have hlim_g := Dot042.moving_pair hd_mem hd_mass hv_weak hb_mem
    (.of_forall fun j => (hg_val j).mem) hgl2
  have hzero : ∀ j, Dot042.dot (f j) (d j) + Dot042.dot (g j) (d j) = 0 := fun j => by
    have heq : ∀ x, Z j * d j x = f j x - g j x := fun x => by
      rw [hd_def j x]; exact mul_div_cancel₀ _ (hZ_pos j).ne'
    have h1 := Dot042.dot_diff (hf_val j).mem (hg_val j).mem (hf_val j).mem heq
    have h2 := Dot042.dot_diff (hf_val j).mem (hg_val j).mem (hg_val j).mem heq
    have hsum : Z j * (Dot042.dot (f j) (d j) + Dot042.dot (g j) (d j)) = 0 := by
      rw [mul_add, Dot042.dot_symm (f j) (d j), Dot042.dot_symm (g j) (d j), h1, h2,
        Dot042.dot_symm (g j) (f j)]
      have hAf : Dot042.dot (f j) (f j) = 1 := by
        have h := (hf_val j).2.2.2.2.1
        unfold Dot042.dot TF082.A at *
        simpa [sq] using h
      have hAg : Dot042.dot (g j) (g j) = 1 := by
        have h := (hg_val j).2.2.2.2.1
        unfold Dot042.dot TF082.A at *
        simpa [sq] using h
      linarith
    exact (mul_eq_zero.mp hsum).resolve_left (hZ_pos j).ne'
  have h20 : Dot042.dot (Dot042.bubble 3) v + Dot042.dot (Dot042.bubble 3) v = 0 :=
    tendsto_nhds_unique (hlim_f.add hlim_g) (tendsto_const_nhds.congr fun j => (hzero j).symm)
  linarith

private lemma bubble_mul_log_memLp :
    MemLp (fun x : TF082.X => Dot042.bubble 3 x * Real.log (Dot042.bubble 3 x)) 2 volume := by
  have hb_meas : Measurable (Dot042.bubble 3) := by
    have heq : Dot042.bubble 3 = fun x => Dot042.height 3 * Dot042.shell (Dot042.width 3) (3 : ℝ) x := by
      funext x; exact Dot042.U_bubble 3 x
    rw [heq]
    exact measurable_const.mul (shell_contDiff (Dot042.width_pos 3) 0).continuous.measurable
  have hmeas : AEStronglyMeasurable
      (fun x : TF082.X => Dot042.bubble 3 x * Real.log (Dot042.bubble 3 x)) volume :=
    (hb_meas.mul hb_meas.log).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq hmeas]
  have hdom : Integrable (fun x : TF082.X =>
      16 * (Dot042.bubble 3 x ^ ((3 : ℝ) / 2) + Dot042.bubble 3 x ^ ((5 : ℝ) / 2))) volume :=
    ((Dot042.bubble_power 3 (by decide : 1 ≤ 3) (by norm_num : (1 : ℝ) < 3 / 2)).add
      (Dot042.bubble_power 3 (by decide : 1 ≤ 3) (by norm_num : (1 : ℝ) < 5 / 2))).const_mul 16
  refine hdom.mono' (hmeas.pow 2) (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  set a : ℝ := Dot042.bubble 3 x
  have ha : 0 < a := Dot042.bubble_pos 3 x
  have h32 : 0 ≤ a ^ ((3 : ℝ) / 2) := Real.rpow_nonneg ha.le _
  have h52 : 0 ≤ a ^ ((5 : ℝ) / 2) := Real.rpow_nonneg ha.le _
  by_cases ha1 : 1 ≤ a
  · have hlog_nn : 0 ≤ Real.log a := Real.log_nonneg ha1
    have hlog_le : Real.log a ≤ 4 * a ^ ((1 : ℝ) / 4) := by
      have h := Real.log_le_rpow_div ha.le (by norm_num : (0 : ℝ) < 1 / 4)
      linarith
    have hprod : a * Real.log a ≤ 4 * (a * a ^ ((1 : ℝ) / 4)) := by
      have h := mul_le_mul_of_nonneg_left hlog_le ha.le
      linarith
    have hsq := pow_le_pow_left₀ (mul_nonneg ha.le hlog_nn) hprod 2
    have hpow : (4 * (a * a ^ ((1 : ℝ) / 4))) ^ 2 = 16 * a ^ ((5 : ℝ) / 2) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (a ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul ha.le,
        ← Real.rpow_natCast a 2, ← Real.rpow_add ha]
      norm_num
    linarith
  · have hlt : a < 1 := lt_of_not_ge ha1
    have hinv_gt : 1 ≤ a⁻¹ := (one_le_inv₀ ha).mpr hlt.le
    have hlog_nn : 0 ≤ Real.log a⁻¹ := Real.log_nonneg hinv_gt
    have hlog_le : Real.log a⁻¹ ≤ 4 * a ^ (-(1 : ℝ) / 4) := by
      have h := Real.log_le_rpow_div (inv_pos.mpr ha).le (by norm_num : (0 : ℝ) < 1 / 4)
      rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, show -((1 : ℝ) / 4) = -(1 : ℝ) / 4 by ring] at h
      linarith
    have hprod : a * Real.log a⁻¹ ≤ 4 * (a * a ^ (-(1 : ℝ) / 4)) := by
      have h := mul_le_mul_of_nonneg_left hlog_le ha.le
      linarith
    have hsq := pow_le_pow_left₀ (mul_nonneg ha.le hlog_nn) hprod 2
    rw [Real.log_inv, mul_neg, neg_sq] at hsq
    have hpow : (4 * (a * a ^ (-(1 : ℝ) / 4))) ^ 2 = 16 * a ^ ((3 : ℝ) / 2) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (a ^ (-(1 : ℝ) / 4)) 2, ← Real.rpow_mul ha.le,
        ← Real.rpow_natCast a 2, ← Real.rpow_add ha]
      norm_num
    linarith

private lemma ent_deriv_sq_le {ξ M : ℝ} (hξ : 0 < ξ) (hξM : ξ ≤ M) :
    (ξ * (2 * Real.log ξ + 1)) ^ 2 ≤ 18 * (M ^ 2 + (M * Real.log M) ^ 2) := by
  have hM : 0 < M := hξ.trans_le hξM
  let δ : ℝ := Real.log (M / ξ)
  have hδ : 0 ≤ δ := Real.log_nonneg ((one_le_div hξ).mpr hξM)
  have hξ_eq : ξ = M * Real.exp (-δ) := by
    unfold δ
    rw [Real.exp_neg, Real.exp_log (div_pos hM hξ)]
    field_simp [hM.ne', hξ.ne']
  have hlog_eq : Real.log ξ = Real.log M - δ := by
    unfold δ
    rw [Real.log_div hM.ne' hξ.ne']
    ring
  have hexp_le : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-δ) := Real.exp_pos _
  have hδe_le : δ * Real.exp (-δ) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos δ)]
    linarith [Real.add_one_le_exp δ]
  have hsplit : ξ * (2 * Real.log ξ + 1) =
      (2 * Real.exp (-δ)) * (M * Real.log M) + (Real.exp (-δ) * (1 - 2 * δ)) * M := by
    rw [hlog_eq, hξ_eq]; ring
  have hA : |2 * Real.exp (-δ)| ≤ 2 := by
    rw [abs_of_pos (by positivity)]; linarith
  have hB : |Real.exp (-δ) * (1 - 2 * δ)| ≤ 3 := by
    have hrew : Real.exp (-δ) * (1 - 2 * δ) = Real.exp (-δ) - 2 * (δ * Real.exp (-δ)) := by ring
    rw [hrew]
    refine abs_le.mpr ⟨?_, ?_⟩
    · linarith [mul_nonneg hδ hexp_pos.le]
    · linarith [mul_nonneg hδ hexp_pos.le]
  have hsq1 : ((2 * Real.exp (-δ)) * (M * Real.log M)) ^ 2 ≤ 4 * (M * Real.log M) ^ 2 := by
    rw [mul_pow]
    have h := pow_le_pow_left₀ (abs_nonneg _) hA 2
    rw [sq_abs] at h
    nlinarith [sq_nonneg (M * Real.log M)]
  have hsq2 : ((Real.exp (-δ) * (1 - 2 * δ)) * M) ^ 2 ≤ 9 * M ^ 2 := by
    rw [mul_pow]
    have h := pow_le_pow_left₀ (abs_nonneg _) hB 2
    rw [sq_abs] at h
    nlinarith [sq_nonneg M]
  rw [hsplit]
  nlinarith [sq_nonneg ((2 * Real.exp (-δ)) * (M * Real.log M) -
    (Real.exp (-δ) * (1 - 2 * δ)) * M), sq_nonneg (M * Real.log M)]

private def ellFn (a c : ℝ) : ℝ :=
  if a = c then a * (2 * Real.log a + 1)
  else (a ^ 2 * Real.log a - c ^ 2 * Real.log c) / (a - c)

private lemma ellFn_measurable : Measurable (fun p : ℝ × ℝ => ellFn p.1 p.2) := by
  unfold ellFn
  have hdiag : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
    measurableSet_eq_fun measurable_fst measurable_snd
  exact Measurable.ite hdiag (by fun_prop) (by fun_prop)

private lemma ellFn_mul_sub (a c : ℝ) :
    ellFn a c * (a - c) = a ^ 2 * Real.log a - c ^ 2 * Real.log c := by
  unfold ellFn
  split_ifs with h
  · simp [h]
  · have hne : a - c ≠ 0 := sub_ne_zero.mpr h
    exact div_mul_cancel₀ _ hne

private lemma ellFn_mvt {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∃ ξ ∈ Icc (min a c) (max a c), ellFn a c = ξ * (2 * Real.log ξ + 1) := by
  have hd : ∀ u : ℝ, 0 < u → HasDerivAt (fun t : ℝ => t ^ 2 * Real.log t) (u * (2 * Real.log u + 1)) u := by
    intro u hu
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
      simpa using (hasDerivAt_pow 2 u)
    have h2 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hu.ne'
    convert h1.mul h2 using 1
    field_simp [hu.ne']
  rcases lt_trichotomy a c with hlt | rfl | hgt
  · obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ 2 * Real.log t)
      (fun u => u * (2 * Real.log u + 1)) hlt
      (fun u hu => (hd u (ha.trans_le hu.1)).continuousAt.continuousWithinAt)
      (fun u hu => hd u (ha.trans hu.1))
    refine ⟨ξ, ⟨min_le_of_left_le hξ.1.le, le_max_of_le_right hξ.2.le⟩, ?_⟩
    simp only [ellFn, hlt.ne, ↓reduceIte]
    rw [hmv]
    have hne : a - c ≠ 0 := sub_ne_zero.mpr hlt.ne
    have hne' : c - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
    field_simp [hne, hne']
    ring
  · exact ⟨a, ⟨min_le_left a a, le_max_left a a⟩, by simp [ellFn]⟩
  · obtain ⟨ξ, hξ, hmv⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ 2 * Real.log t)
      (fun u => u * (2 * Real.log u + 1)) hgt
      (fun u hu => (hd u (hc.trans_le hu.1)).continuousAt.continuousWithinAt)
      (fun u hu => hd u (hc.trans hu.1))
    refine ⟨ξ, ⟨min_le_of_right_le hξ.1.le, le_max_of_le_left hξ.2.le⟩, ?_⟩
    simp only [ellFn, hgt.ne', ↓reduceIte]
    rw [hmv]

private lemma ellFn_sq_le {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    (ellFn a c) ^ 2 ≤ 18 * (a ^ 2 + (a * Real.log a) ^ 2 + c ^ 2 + (c * Real.log c) ^ 2) := by
  obtain ⟨ξ, hξ, heq⟩ := ellFn_mvt ha hc
  have hξ_pos : 0 < ξ := (lt_min ha hc).trans_le hξ.1
  have hbd := ent_deriv_sq_le hξ_pos hξ.2
  rw [← heq] at hbd
  rcases le_total a c with hac | hca
  · rw [max_eq_right hac] at hbd
    nlinarith [sq_nonneg a, sq_nonneg (a * Real.log a)]
  · rw [max_eq_left hca] at hbd
    nlinarith [sq_nonneg c, sq_nonneg (c * Real.log c)]

private lemma ellFn_tendsto {a c : ℕ → ℝ} {b₀ : ℝ} (hb₀ : 0 < b₀)
    (ha : Tendsto a atTop (𝓝 b₀)) (hc : Tendsto c atTop (𝓝 b₀)) :
    Tendsto (fun j => ellFn (a j) (c j)) atTop (𝓝 (b₀ * (2 * Real.log b₀ + 1))) := by
  have hev_a : ∀ᶠ j in atTop, 0 < a j := ha.eventually (lt_mem_nhds hb₀)
  have hev_c : ∀ᶠ j in atTop, 0 < c j := hc.eventually (lt_mem_nhds hb₀)
  let ξ : ℕ → ℝ := fun j =>
    if h : 0 < a j ∧ 0 < c j then (ellFn_mvt h.1 h.2).choose else b₀
  have hξ_mem : ∀ᶠ j in atTop,
      ξ j ∈ Icc (min (a j) (c j)) (max (a j) (c j)) ∧
      ellFn (a j) (c j) = ξ j * (2 * Real.log (ξ j) + 1) := by
    filter_upwards [hev_a, hev_c] with j haj hcj
    have h : 0 < a j ∧ 0 < c j := ⟨haj, hcj⟩
    simp only [ξ, h]
    exact (ellFn_mvt haj hcj).choose_spec
  have hξ_tend : Tendsto ξ atTop (𝓝 b₀) := by
    have hmin : Tendsto (fun j => min (a j) (c j)) atTop (𝓝 b₀) := by
      simpa using ha.min hc
    have hmax : Tendsto (fun j => max (a j) (c j)) atTop (𝓝 b₀) := by
      simpa using ha.max hc
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hmin hmax
      (hξ_mem.mono fun _ h => h.1.1) (hξ_mem.mono fun _ h => h.1.2)
  have hcont : ContinuousAt (fun u : ℝ => u * (2 * Real.log u + 1)) b₀ :=
    continuousAt_id.mul ((continuousAt_const.mul (Real.continuousAt_log hb₀.ne')).add continuousAt_const)
  exact (hcont.tendsto.comp hξ_tend).congr' (hξ_mem.mono fun _ h => h.2.symm)

private lemma valid_ae_pos {κ s : ℝ} (hs : 0 ≤ s) {f : TF082.X → ℝ}
    (hf_val : TF082.valid f)
    (hf_max : ∀ u, TF082.valid u →
      TF082.J κ u - s * TF082.M u / 2 ≤ TF082.J κ f - s * TF082.M f / 2)
    (hf_cen : TF082.centered f) :
    ∀ᵐ x ∂volume, 0 < f x := by
  have hfl : ∀ n : ℕ, ∃ d : ℝ, 0 < d ∧ ∀ᵐ x ∂volume, ‖x‖ ≤ (n : ℝ) + 1 → d ≤ f x := fun n =>
    TF082.center_floor hs hf_val hf_max hf_cen ((n : ℝ) + 1) (by positivity)
  choose d hd_pos hd_ae using hfl
  filter_upwards [ae_all_iff.mpr hd_ae] with x hx
  let n : ℕ := Nat.ceil ‖x‖
  have hle : ‖x‖ ≤ (n : ℝ) + 1 := (Nat.le_ceil ‖x‖).trans (by linarith)
  exact (hd_pos n).trans_le (hx n hle)

private lemma l2_norm_sq_tendsto {a : ℕ → TF082.X → ℝ} {u : TF082.X → ℝ}
    (hu : MemLp u 2 volume) (ha : ∀ j, MemLp (a j) 2 volume)
    (hl2 : Tendsto (fun j => ∫ x, (a j x - u x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, (a j x) ^ 2) atTop (𝓝 (∫ x, (u x) ^ 2)) := by
  have hcross : Tendsto (fun j => ∫ x, (a j x - u x) * u x) atTop (𝓝 0) := by
    have h0 := hl2.mul_const (TfcTf000.massL2 u)
    rw [zero_mul] at h0
    refine Dot042.tendsto_sq h0 (.of_forall fun j => ?_)
    have hcs := Dot042.square_pair_bound ((ha j).sub hu) hu
    have hrew : TfcTf000.massL2 (a j - u) = ∫ x, (a j x - u x) ^ 2 := by
      unfold TfcTf000.massL2 TfcTf000.lebesgue
      apply integral_congr_ae; filter_upwards with x; simp [sq_abs]
    rwa [hrew] at hcs
  have hsum := (hl2.add (hcross.const_mul 2)).add_const (∫ x, (u x) ^ 2)
  rw [mul_zero, zero_add, zero_add] at hsum
  refine hsum.congr fun j => ?_
  have hi1 : Integrable (fun x => (a j x - u x) ^ 2) volume := ((ha j).sub hu).integrable_sq
  have hi2 : Integrable (fun x => (a j x - u x) * u x) volume := ((ha j).sub hu).integrable_mul hu
  have hi3 : Integrable (fun x => (u x) ^ 2) volume := hu.integrable_sq
  have h12 : Integrable (fun x => (a j x - u x) ^ 2 + 2 * ((a j x - u x) * u x)) volume :=
    hi1.add (hi2.const_mul 2)
  rw [← integral_const_mul, ← integral_add hi1 (hi2.const_mul 2), ← integral_add h12 hi3]
  apply integral_congr_ae; filter_upwards with x; ring

private lemma limit_entropy_orth {κ : ℝ}
    {s : ℕ → ℝ} {f g d : ℕ → TF082.X → ℝ} {Z : ℕ → ℝ} {v : TF082.X → ℝ}
    (hs_pos : ∀ j, 0 < s j)
    (hf_val : ∀ j, TF082.valid (f j))
    (hg_val : ∀ j, TF082.valid (g j))
    (hf_cen : ∀ j, TF082.centered (f j))
    (hg_cen : ∀ j, TF082.centered (g j))
    (hf_max : ∀ j u, TF082.valid u →
      TF082.J κ u - s j * TF082.M u / 2 ≤ TF082.J κ (f j) - s j * TF082.M (f j) / 2)
    (hg_max : ∀ j u, TF082.valid u →
      TF082.J κ u - s j * TF082.M u / 2 ≤ TF082.J κ (g j) - s j * TF082.M (g j) / 2)
    (hf_l2 : Tendsto (fun j => ∫ x, (f j x - Dot042.bubble 3 x) ^ 2) atTop (𝓝 0))
    (hg_l2 : Tendsto (fun j => ∫ x, (g j x - Dot042.bubble 3 x) ^ 2) atTop (𝓝 0))
    (hf_log : Tendsto (fun j => ∫ x, (f j x * Real.log (f j x) -
      Dot042.bubble 3 x * Real.log (Dot042.bubble 3 x)) ^ 2) atTop (𝓝 0))
    (hg_log : Tendsto (fun j => ∫ x, (g j x * Real.log (g j x) -
      Dot042.bubble 3 x * Real.log (Dot042.bubble 3 x)) ^ 2) atTop (𝓝 0))
    (hZ_pos : ∀ j, 0 < Z j)
    (hd_def : ∀ j x, d j x = (f j x - g j x) / Z j)
    (hd_mass : ∀ j, TfcTf000.massL2 (d j) = 1)
    (hv_weak : Dot042.WeakTo d v) :
    MemLp (Dot042.entropyTest 3) 2 volume ∧ Dot042.dot (Dot042.entropyTest 3) v = 0 := by
  let b : TF082.X → ℝ := Dot042.bubble 3
  let F : ℕ → TF082.X → ℝ := fun j x => ellFn (f j x) (g j x)
  let w : TF082.X → ℝ := fun x => -Dot042.entropyTest 3 x
  let G : ℕ → TF082.X → ℝ := fun j x =>
    18 * ((f j x) ^ 2 + (f j x * Real.log (f j x)) ^ 2 +
      (g j x) ^ 2 + (g j x * Real.log (g j x)) ^ 2)
  let gdom : TF082.X → ℝ := fun x =>
    18 * ((b x) ^ 2 + (b x * Real.log (b x)) ^ 2 +
      (b x) ^ 2 + (b x * Real.log (b x)) ^ 2)
  have hb_mem : MemLp b 2 volume := Dot042.bubble_l2 3 (by decide : 1 ≤ 3)
  have hblog_mem : MemLp (fun x => b x * Real.log (b x)) 2 volume := bubble_mul_log_memLp
  have hflog_mem : ∀ j, MemLp (fun x => f j x * Real.log (f j x)) 2 volume := fun j =>
    (memLp_two_iff_integrable_sq ((hf_val j).1.mul (hf_val j).1.log).aestronglyMeasurable).mpr
      (hf_val j).2.2.2.2.2.2
  have hglog_mem : ∀ j, MemLp (fun x => g j x * Real.log (g j x)) 2 volume := fun j =>
    (memLp_two_iff_integrable_sq ((hg_val j).1.mul (hg_val j).1.log).aestronglyMeasurable).mpr
      (hg_val j).2.2.2.2.2.2
  have hgdom_int : Integrable gdom volume :=
    (((hb_mem.integrable_sq.add hblog_mem.integrable_sq).add hb_mem.integrable_sq).add
      hblog_mem.integrable_sq).const_mul 18
  have hG_int : ∀ j, Integrable (G j) volume := fun j =>
    ((((hf_val j).mem.integrable_sq.add (hf_val j).2.2.2.2.2.2).add
      (hg_val j).mem.integrable_sq).add (hg_val j).2.2.2.2.2.2).const_mul 18
  choose φf hφf_anti hφf_ae using hf_cen
  choose φg hφg_anti hφg_ae using hg_cen
  have hf_pt : ∀ᵐ x ∂volume, Tendsto (fun j => f j x) atTop (𝓝 (b x)) :=
    (radial_tendsto_pointwise (fun j => (hf_val j).mem) hφf_anti hφf_ae hf_l2).2
  have hg_pt : ∀ᵐ x ∂volume, Tendsto (fun j => g j x) atTop (𝓝 (b x)) :=
    (radial_tendsto_pointwise (fun j => (hg_val j).mem) hφg_anti hφg_ae hg_l2).2
  have hG_pt : ∀ᵐ x ∂volume, Tendsto (fun j => G j x) atTop (𝓝 (gdom x)) := by
    filter_upwards [hf_pt, hg_pt] with x hfx hgx
    have hbp : 0 < b x := Dot042.bubble_pos 3 x
    have hcl : ContinuousAt (fun u : ℝ => (u * Real.log u) ^ 2) (b x) :=
      (continuousAt_id.mul (Real.continuousAt_log hbp.ne')).pow 2
    have h1 := hfx.pow 2
    have h2 := hcl.tendsto.comp hfx
    have h3 := hgx.pow 2
    have h4 := hcl.tendsto.comp hgx
    exact (((h1.add h2).add h3).add h4).const_mul 18
  have hG_lim : Tendsto (fun j => ∫ x, G j x) atTop (𝓝 (∫ x, gdom x)) := by
    have h1 := l2_norm_sq_tendsto hb_mem (fun j => (hf_val j).mem) hf_l2
    have h2 := l2_norm_sq_tendsto hblog_mem hflog_mem hf_log
    have h3 := l2_norm_sq_tendsto hb_mem (fun j => (hg_val j).mem) hg_l2
    have h4 := l2_norm_sq_tendsto hblog_mem hglog_mem hg_log
    have hsum := (((h1.add h2).add h3).add h4).const_mul 18
    have hrhs : 18 * (((∫ x, (b x) ^ 2) + ∫ x, (b x * Real.log (b x)) ^ 2) +
        (∫ x, (b x) ^ 2) + ∫ x, (b x * Real.log (b x)) ^ 2) = ∫ x, gdom x := by
      unfold gdom
      have i1 : Integrable (fun x => (b x) ^ 2) volume := hb_mem.integrable_sq
      have i2 : Integrable (fun x => (b x * Real.log (b x)) ^ 2) volume := hblog_mem.integrable_sq
      have i12 : Integrable (fun x => (b x) ^ 2 + (b x * Real.log (b x)) ^ 2) volume := i1.add i2
      have i123 : Integrable (fun x => (b x) ^ 2 + (b x * Real.log (b x)) ^ 2 + (b x) ^ 2) volume :=
        i12.add i1
      rw [integral_const_mul, integral_add i123 i2, integral_add i12 i1, integral_add i1 i2]
    rw [hrhs] at hsum
    refine hsum.congr fun j => ?_
    unfold G
    have i1 : Integrable (fun x => (f j x) ^ 2) volume := (hf_val j).mem.integrable_sq
    have i2 : Integrable (fun x => (f j x * Real.log (f j x)) ^ 2) volume := (hf_val j).2.2.2.2.2.2
    have i3 : Integrable (fun x => (g j x) ^ 2) volume := (hg_val j).mem.integrable_sq
    have i4 : Integrable (fun x => (g j x * Real.log (g j x)) ^ 2) volume := (hg_val j).2.2.2.2.2.2
    have i12 : Integrable (fun x => (f j x) ^ 2 + (f j x * Real.log (f j x)) ^ 2) volume := i1.add i2
    have i123 : Integrable (fun x => (f j x) ^ 2 + (f j x * Real.log (f j x)) ^ 2 + (g j x) ^ 2) volume :=
      i12.add i3
    rw [integral_const_mul, integral_add i123 i4, integral_add i12 i3, integral_add i1 i2]
  have hF_meas : ∀ j, AEMeasurable (F j) volume := fun j =>
    ellFn_measurable.comp_aemeasurable ((hf_val j).1.prodMk (hg_val j).1)
  have hF_bd : ∀ j, ∀ᵐ x ∂volume, (F j x) ^ 2 ≤ G j x := fun j => by
    have hfp := valid_ae_pos (hs_pos j).le (hf_val j) (hf_max j) ⟨φf j, hφf_anti j, hφf_ae j⟩
    have hgp := valid_ae_pos (hs_pos j).le (hg_val j) (hg_max j) ⟨φg j, hφg_anti j, hφg_ae j⟩
    filter_upwards [hfp, hgp] with x hfx hgx
    exact ellFn_sq_le hfx hgx
  have hw_eq : ∀ x, w x = b x * (2 * Real.log (b x) + 1) := fun x => by
    unfold w Dot042.entropyTest Dot042.entL b
    ring
  have hw_meas : AEMeasurable w volume := by
    have heq : w = fun x => b x * (2 * Real.log (b x) + 1) := funext hw_eq
    rw [heq]
    have hbm : Measurable b := by
      have hbu : b = fun x => Dot042.height 3 * Dot042.shell (Dot042.width 3) (3 : ℝ) x := by
        funext x; exact Dot042.U_bubble 3 x
      rw [hbu]
      exact measurable_const.mul (shell_contDiff (Dot042.width_pos 3) 0).continuous.measurable
    exact (hbm.mul ((measurable_const.mul hbm.log).add measurable_const)).aemeasurable
  have hF_pt : ∀ᵐ x ∂volume, Tendsto (fun j => F j x) atTop (𝓝 (w x)) := by
    filter_upwards [hf_pt, hg_pt] with x hfx hgx
    rw [hw_eq x]
    exact ellFn_tendsto (Dot042.bubble_pos 3 x) hfx hgx
  obtain ⟨hw_mem, hF_mem, hF_l2⟩ := Dot042.square_cap hgdom_int (.of_forall hG_int) hG_pt hG_lim
    (.of_forall hF_meas) (.of_forall hF_bd) hw_meas hF_pt
  have hd_mem : ∀ j, MemLp (d j) 2 volume := fun j => by
    have heq : d j = fun x => (Z j)⁻¹ * (f j x - g j x) := by
      funext x; rw [hd_def j x, div_eq_inv_mul]
    rw [heq]
    exact ((hf_val j).mem.sub (hg_val j).mem).const_mul (Z j)⁻¹
  have hlim := Dot042.moving_pair hd_mem hd_mass hv_weak hw_mem hF_mem hF_l2
  have hdot_zero : ∀ j, Dot042.dot (F j) (d j) = 0 := fun j => by
    have hmul : Z j * Dot042.dot (F j) (d j) = 0 := by
      unfold Dot042.dot
      rw [← integral_const_mul]
      have hcongr : (fun x => Z j * (F j x * d j x)) =
          fun x => (f j x) ^ 2 * Real.log (f j x) - (g j x) ^ 2 * Real.log (g j x) := by
        funext x
        rw [hd_def j x]
        have h1 : Z j * (F j x * ((f j x - g j x) / Z j)) = F j x * (f j x - g j x) := by
          field_simp [(hZ_pos j).ne']
        rw [h1]
        exact ellFn_mul_sub (f j x) (g j x)
      rw [hcongr]
      have hif : Integrable (fun x => (f j x) ^ 2 * Real.log (f j x)) volume := by
        simpa [TF082.ent] using (TF082.ent_integral (hf_val j) one_pos).1
      have hig : Integrable (fun x => (g j x) ^ 2 * Real.log (g j x)) volume := by
        simpa [TF082.ent] using (TF082.ent_integral (hg_val j) one_pos).1
      rw [integral_sub hif hig]
      have hEf : (∫ x, (f j x) ^ 2 * Real.log (f j x)) = 0 := (hf_val j).2.2.2.2.2.1
      have hEg : (∫ x, (g j x) ^ 2 * Real.log (g j x)) = 0 := (hg_val j).2.2.2.2.2.1
      rw [hEf, hEg, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (hZ_pos j).ne'
  have hwv : Dot042.dot w v = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun j => (hdot_zero j).symm)
  have hent_eq : Dot042.entropyTest 3 = fun x => -w x := by funext x; unfold w; ring
  refine ⟨by rw [hent_eq]; exact hw_mem.neg, ?_⟩
  unfold Dot042.dot at hwv ⊢
  rw [hent_eq]
  simpa [neg_mul, integral_neg] using congrArg Neg.neg hwv

-- =========================================================================
-- Section 6: Rigidity endgame
-- =========================================================================

theorem limit_eq_zero {κ : ℝ}
    (hκ : κ = -((deriv Real.Gamma (3 / 2) / Real.Gamma (3 / 2)) +
      (deriv Real.Gamma 1 / Real.Gamma 1)) / 2 - Real.log 2)
    {s : ℕ → ℝ} {f g d : ℕ → TF082.X → ℝ} {Z : ℕ → ℝ} {v : TF082.X → ℝ}
    (hs_pos : ∀ j, 0 < s j)
    (hs_tend : Tendsto s atTop (𝓝 0))
    (hf_val : ∀ j, TF082.valid (f j))
    (hg_val : ∀ j, TF082.valid (g j))
    (hf_cen : ∀ j, TF082.centered (f j))
    (hg_cen : ∀ j, TF082.centered (g j))
    (hf_max : ∀ j u, TF082.valid u →
      TF082.J κ u - s j * TF082.M u / 2 ≤ TF082.J κ (f j) - s j * TF082.M (f j) / 2)
    (hg_max : ∀ j u, TF082.valid u →
      TF082.J κ u - s j * TF082.M u / 2 ≤ TF082.J κ (g j) - s j * TF082.M (g j) / 2)
    (hS_tend : Tendsto (fun j => TF082.J κ (f j) - s j * TF082.M (f j) / 2) atTop (𝓝 (Dot042.threshold 3)))
    (hf_l2 : Tendsto (fun j => ∫ x, (f j x - Dot042.bubble 3 x) ^ 2) atTop (𝓝 0))
    (hg_l2 : Tendsto (fun j => ∫ x, (g j x - Dot042.bubble 3 x) ^ 2) atTop (𝓝 0))
    (hf_log : Tendsto (fun j => ∫ x, (f j x * Real.log (f j x) -
      Dot042.bubble 3 x * Real.log (Dot042.bubble 3 x)) ^ 2) atTop (𝓝 0))
    (hg_log : Tendsto (fun j => ∫ x, (g j x * Real.log (g j x) -
      Dot042.bubble 3 x * Real.log (Dot042.bubble 3 x)) ^ 2) atTop (𝓝 0))
    (hZ_pos : ∀ j, 0 < Z j)
    (hd_def : ∀ j x, d j x = (f j x - g j x) / Z j)
    (hd_mass : ∀ j, TfcTf000.massL2 (d j) = 1)
    (hv_mem : MemLp v 2 volume)
    (hv_weak : Dot042.WeakTo d v) :
    v =ᵐ[volume] (fun _ => 0) := by
  have hker : Dot042.kernelEq v :=
    limit_kernelEq hκ hs_pos hs_tend hf_val hg_val hf_cen hg_cen hf_max hg_max hS_tend
      hf_l2 hg_l2 hZ_pos hd_def hd_mass hv_mem hv_weak
  have hmass : Dot042.dot (Dot042.bubble 3) v = 0 :=
    limit_mass_orth hf_val hg_val hf_l2 hg_l2 hZ_pos hd_def hd_mass hv_weak
  obtain ⟨hent_mem, hent_orth⟩ :=
    limit_entropy_orth hs_pos hf_val hg_val hf_cen hg_cen hf_max hg_max hf_l2 hg_l2
      hf_log hg_log hZ_pos hd_def hd_mass hv_weak
  have hn : 1 ≤ 3 := by decide
  obtain ⟨c, hc⟩ := Dot042.choose_project hv_mem (Dot042.mode_two hn)
  let w : TF082.X → ℝ := fun x => v x - c * Dot042.mode 3 x
  have hw_mem : MemLp w 2 volume := hv_mem.sub ((Dot042.mode_two hn).const_mul c)
  have hm := Dot042.zero_moments hn hw_mem (Dot042.kernel_project hn hv_mem hker c) hc
  have hd_orth : ∀ j, Dot042.dot w (d j) = 0 := fun j => by
    have hF := (hf_val j).mem
    have hG := (hg_val j).mem
    have hdi := Dot042.dot_diff hF hG hw_mem
      (show ∀ x, Z j * d j x = f j x - g j x from
        fun x => by rw [hd_def j x]; exact mul_div_cancel₀ _ (hZ_pos j).ne')
    rw [Dot042.dot_symm (f j), Dot042.dot_symm (g j),
      Dot042.radial_orth hn hw_mem hF (hf_cen j) hm,
      Dot042.radial_orth hn hw_mem hG (hg_cen j) hm, sub_zero] at hdi
    rw [Dot042.dot_symm]
    exact (mul_eq_zero.mp hdi).resolve_left (hZ_pos j).ne'
  have hdv : Dot042.dot w v = 0 :=
    tendsto_nhds_unique (hv_weak w hw_mem) (tendsto_const_nhds.congr fun j => (hd_orth j).symm)
  have hw0 : TfcTf000.massL2 w = 0 := by
    have h1 : Integrable (fun x => w x * v x) volume := hw_mem.integrable_mul hv_mem
    have h2 : Integrable (fun x => w x * Dot042.mode 3 x) volume :=
      hw_mem.integrable_mul (Dot042.mode_two hn)
    have h3 : Dot042.dot w v - c * Dot042.dot w (Dot042.mode 3) = 0 := by
      rw [hdv, Dot042.dot_symm w (Dot042.mode 3), show Dot042.dot (Dot042.mode 3) w = 0 from hc,
        mul_zero, sub_zero]
    unfold Dot042.dot at h3
    rw [← integral_const_mul, ← integral_sub h1 (h2.const_mul _)] at h3
    rw [← Dot042.dot_self]
    refine Eq.trans (integral_congr_ae ?_) h3
    filter_upwards with x
    unfold w
    ring
  have hc_ae : v =ᵐ[volume] fun x => c * Dot042.mode 3 x := by
    filter_upwards [Dot042.mass_zero_ae hw_mem hw0] with x hx
    exact sub_eq_zero.mp hx
  let H : TF082.X → ℝ := fun x =>
    (-Dot042.entropyTest 3 x - Dot042.centering 3 * Dot042.bubble 3 x) * v x * c
  have hi : Integrable (fun x => Dot042.entropyTest 3 x * v x) volume :=
    hent_mem.integrable_mul hv_mem
  have hj : Integrable (fun x => Dot042.bubble 3 x * v x) volume :=
    (Dot042.bubble_l2 3 hn).integrable_mul hv_mem
  have he : H = fun x =>
      (-(Dot042.entropyTest 3 x * v x) - Dot042.centering 3 * (Dot042.bubble 3 x * v x)) * c := by
    funext x
    unfold H
    ring
  have h1 : Integrable (fun x => -(Dot042.entropyTest 3 x * v x)) volume := hi.neg
  have h2 : Integrable H volume := by
    rw [he]
    exact (h1.sub (hj.const_mul _)).mul_const _
  have h0 : (∫ x, H x) = 0 := by
    rw [he, integral_mul_const, integral_sub h1 (hj.const_mul _), integral_neg, integral_const_mul,
      show (∫ x, Dot042.entropyTest 3 x * v x) = 0 from hent_orth,
      show (∫ x, Dot042.bubble 3 x * v x) = 0 from hmass]
    ring
  have hp : ∀ᵐ x ∂volume, v x ≠ 0 → 0 < H x := by
    filter_upwards [hc_ae] with x hx hne
    rw [hx] at hne
    have hpos := Dot042.sign_mode hn x (right_ne_zero_of_mul hne)
    unfold H
    rw [hx]
    exact (mul_pos hpos (sq_pos_of_ne_zero (left_ne_zero_of_mul hne))).trans_eq (by ring)
  have hnn : 0 ≤ᵐ[volume] H := by
    filter_upwards [hp] with x hx
    by_cases hz : v x = 0
    · simp [H, hz]
    · exact (hx hz).le
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn h2).mp h0
  filter_upwards [hp, hz] with x hx hx'
  by_contra hne
  exact (hx hne).ne' hx'

end TF085
end
