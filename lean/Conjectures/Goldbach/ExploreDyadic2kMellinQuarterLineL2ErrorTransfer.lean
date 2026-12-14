import Mathlib

set_option maxHeartbeats 1600000 in
theorem Conjectures.Goldbach.ExploreDyadic2kMellinQuarterLineL2ErrorTransfer : (letI := Classical.propDecidable;
∀ (k : ℕ) (M R : ℝ → ℂ),
  1 ≤ k →
  let μ := MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Icc (0 : ℝ) 1);
  MeasureTheory.AEStronglyMeasurable M μ →
  MeasureTheory.AEStronglyMeasurable R μ →
  MeasureTheory.Integrable (fun α : ℝ => ‖M α‖ ^ 2) μ →
  MeasureTheory.Integrable (fun α : ℝ => ‖R α‖ ^ 2) μ →
  ‖MeasureTheory.integral μ (fun α : ℝ =>
      ((M α + R α) ^ 2) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((2 ^ k : ℕ) : ℝ) : ℂ) * (α : ℂ))) -
    MeasureTheory.integral μ (fun α : ℝ =>
      ((M α) ^ 2) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((2 ^ k : ℕ) : ℝ) : ℂ) * (α : ℂ)))‖ ≤
  2 * Real.sqrt (MeasureTheory.integral μ (fun α : ℝ => ‖M α‖ ^ 2)) *
      Real.sqrt (MeasureTheory.integral μ (fun α : ℝ => ‖R α‖ ^ 2)) +
    MeasureTheory.integral μ (fun α : ℝ => ‖R α‖ ^ 2)) := by
  intros k M R hk μ hM hR hM2 hR2
  classical
  let e : ℝ → ℂ := fun α =>
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (((2 ^ k : ℕ) : ℝ) : ℂ) * (α : ℂ))
  let x : ℝ → ℝ := fun α => -2 * Real.pi * (((2 ^ k : ℕ) : ℝ)) * α
  let a : ℝ → ℝ := fun α => ‖M α‖
  let b : ℝ → ℝ := fun α => ‖R α‖
  let F : ℝ → ℂ := fun α => (M α + R α) * (M α + R α) * e α
  let G : ℝ → ℂ := fun α => M α * M α * e α
  let Q : ℝ → ℂ := fun α => (2 * M α * R α + R α * R α) * e α
  let D : ℝ → ℝ := fun α => 2 * (a α * b α) + b α ^ 2

  have hx_cast : ∀ α, (x α : ℂ) =
      -2 * (Real.pi : ℂ) * (((2 ^ k : ℕ) : ℝ) : ℂ) * (α : ℂ) := by
    intro α
    dsimp only [x]
    norm_cast
  have harg : ∀ (α : ℝ),
      -2 * (Real.pi : ℂ) * Complex.I * (((2 ^ k : ℕ) : ℝ) : ℂ) * (α : ℂ) =
        Complex.I * (x α : ℂ) := by
    intro α
    rw [hx_cast α]
    ring
  have he_norm : ∀ α, ‖e α‖ = 1 := by
    intro α
    dsimp only [e]
    rw [harg α]
    exact Complex.norm_exp_I_mul_ofReal (x α)
  have he_cont : Continuous e := by
    dsimp only [e]
    fun_prop
  have he_meas : MeasureTheory.AEStronglyMeasurable e μ :=
    he_cont.aestronglyMeasurable

  have ha_meas : MeasureTheory.AEStronglyMeasurable a μ := hM.norm
  have hb_meas : MeasureTheory.AEStronglyMeasurable b μ := hR.norm
  have hM2a : MeasureTheory.Integrable (fun α => a α ^ 2) μ := hM2
  have hR2a : MeasureTheory.Integrable (fun α => b α ^ 2) μ := hR2
  have ha_nonneg : ∀ α, 0 ≤ a α := fun α => norm_nonneg (M α)
  have hb_nonneg : ∀ α, 0 ≤ b α := fun α => norm_nonneg (R α)

  have hab_meas : MeasureTheory.AEStronglyMeasurable (fun α => a α * b α) μ :=
    ha_meas.mul hb_meas
  have hab_le : ∀ α, a α * b α ≤ (a α ^ 2 + b α ^ 2) / 2 := by
    intro α
    nlinarith [sq_nonneg (a α - b α)]
  have hab_int : MeasureTheory.Integrable (fun α => a α * b α) μ := by
    have hdom : MeasureTheory.Integrable (fun α => (a α ^ 2 + b α ^ 2) / 2) μ :=
      (hM2a.add hR2a).div_const 2
    exact hdom.mono' hab_meas (Filter.Eventually.of_forall fun α => by
      rw [Real.norm_of_nonneg (mul_nonneg (ha_nonneg α) (hb_nonneg α))]
      exact hab_le α)

  have hD_int : MeasureTheory.Integrable D μ :=
    (hab_int.const_mul 2).add hR2a

  have hF_meas : MeasureTheory.AEStronglyMeasurable F μ :=
    ((hM.add hR).mul (hM.add hR)).mul he_meas
  have hG_meas : MeasureTheory.AEStronglyMeasurable G μ :=
    (hM.mul hM).mul he_meas
  have hQ_meas : MeasureTheory.AEStronglyMeasurable Q μ :=
    (((hM.const_mul (2 : ℂ)).mul hR).add (hR.mul hR)).mul he_meas

  have hG_bound : ∀ α, ‖G α‖ ≤ ‖M α‖ ^ 2 := by
    intro α
    dsimp only [G]
    rw [norm_mul, norm_mul, he_norm α, mul_one]
    rw [← pow_two]
  have hG_int : MeasureTheory.Integrable G μ :=
    hM2.mono' hG_meas (Filter.Eventually.of_forall hG_bound)

  have hQ_bound : ∀ α, ‖Q α‖ ≤ D α := by
    intro α
    dsimp only [Q]
    rw [norm_mul, he_norm α, mul_one]
    calc
      ‖2 * M α * R α + R α * R α‖ ≤ ‖2 * M α * R α‖ + ‖R α * R α‖ :=
        norm_add_le _ _
      _ = 2 * ‖M α‖ * ‖R α‖ + ‖R α‖ * ‖R α‖ := by
        simp only [norm_mul, Complex.norm_two]
      _ = D α := by
        dsimp only [D, a, b]
        ring

  have hQ_int : MeasureTheory.Integrable Q μ :=
    hD_int.mono' hQ_meas (Filter.Eventually.of_forall hQ_bound)

  have hFGQ_pt : ∀ α, F α - G α = Q α := by
    intro α
    dsimp only [F, G, Q]
    ring
  have hFGQ_add_pt : ∀ α, F α = G α + Q α := by
    intro α
    dsimp only [F, G, Q]
    ring
  have hFQG : F - G = Q := by
    funext α
    exact hFGQ_pt α
  have hF_eq : F = fun α => G α + Q α := by
    funext α
    exact hFGQ_add_pt α
  have hF_int : MeasureTheory.Integrable F μ := by
    rw [hF_eq]
    exact hG_int.add hQ_int

  have hsub : MeasureTheory.integral μ F - MeasureTheory.integral μ G =
      MeasureTheory.integral μ Q := by
    have h := MeasureTheory.integral_sub hF_int hG_int
    have hq : MeasureTheory.integral μ (fun α => F α - G α) =
        MeasureTheory.integral μ Q :=
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall hFGQ_pt)
    exact h.symm.trans hq

  have hMlp := (MeasureTheory.memLp_two_iff_integrable_sq ha_meas).2 hM2a
  have hRlp := (MeasureTheory.memLp_two_iff_integrable_sq hb_meas).2 hR2a
  have hcs0 := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
    Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall ha_nonneg)
    (Filter.Eventually.of_forall hb_nonneg)
    hMlp hRlp
  have hArpow : MeasureTheory.integral μ (fun α => a α ^ (2 : ℝ)) =
      MeasureTheory.integral μ (fun α => a α ^ 2) :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun α =>
      Real.rpow_two (a α))
  have hBrpow : MeasureTheory.integral μ (fun α => b α ^ (2 : ℝ)) =
      MeasureTheory.integral μ (fun α => b α ^ 2) :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun α =>
      Real.rpow_two (b α))
  rw [hArpow, hBrpow] at hcs0
  set A : ℝ := MeasureTheory.integral μ (fun α => a α ^ 2) with hA_def
  set B : ℝ := MeasureTheory.integral μ (fun α => b α ^ 2) with hB_def
  have hcs : MeasureTheory.integral μ (fun α => a α * b α) ≤
      Real.sqrt A * Real.sqrt B := by
    have hA_sqrt : A ^ (1 / (2 : ℝ)) = Real.sqrt A :=
      (Real.sqrt_eq_rpow A).symm
    have hB_sqrt : B ^ (1 / (2 : ℝ)) = Real.sqrt B :=
      (Real.sqrt_eq_rpow B).symm
    rw [hA_sqrt, hB_sqrt] at hcs0
    exact hcs0
  have hcs_raw : MeasureTheory.integral μ (fun α => ‖M α‖ * ‖R α‖) ≤
      Real.sqrt (MeasureTheory.integral μ (fun α => ‖M α‖ ^ 2)) *
        Real.sqrt (MeasureTheory.integral μ (fun α => ‖R α‖ ^ 2)) := by
    rw [hA_def, hB_def] at hcs
    simpa only [a, b] using hcs

  have hD_eq : MeasureTheory.integral μ D =
      2 * MeasureTheory.integral μ (fun α => a α * b α) +
        MeasureTheory.integral μ (fun α => b α ^ 2) := by
    have h2ab : MeasureTheory.Integrable (fun α => 2 * (a α * b α)) μ :=
      hab_int.const_mul 2
    rw [show D = fun α => 2 * (a α * b α) + b α ^ 2 from rfl]
    rw [MeasureTheory.integral_add h2ab hR2a, MeasureTheory.integral_const_mul]
  have hD_eq_raw : MeasureTheory.integral μ D =
      2 * MeasureTheory.integral μ (fun α => ‖M α‖ * ‖R α‖) +
        MeasureTheory.integral μ (fun α => ‖R α‖ ^ 2) := by
    simpa only [D, a, b] using hD_eq

  have hF_raw : (fun α : ℝ => ((M α + R α) ^ 2) * e α) = F := by
    funext α
    dsimp only [F]
    ring
  have hG_raw : (fun α : ℝ => (M α) ^ 2 * e α) = G := by
    funext α
    dsimp only [G]
    ring
  have hraw_sub :
      MeasureTheory.integral μ (fun α : ℝ => ((M α + R α) ^ 2) * e α) -
          MeasureTheory.integral μ (fun α : ℝ => (M α) ^ 2 * e α) =
        MeasureTheory.integral μ Q := by
    rw [hF_raw, hG_raw]
    exact hsub

  rw [hraw_sub]
  calc
    ‖MeasureTheory.integral μ Q‖ ≤ MeasureTheory.integral μ (fun α => ‖Q α‖) :=
      MeasureTheory.norm_integral_le_integral_norm Q
    _ ≤ MeasureTheory.integral μ D :=
      MeasureTheory.integral_mono_ae hQ_int.norm hD_int
        (Filter.Eventually.of_forall hQ_bound)
    _ = 2 * MeasureTheory.integral μ (fun α => ‖M α‖ * ‖R α‖) +
        MeasureTheory.integral μ (fun α => ‖R α‖ ^ 2) := hD_eq_raw
    _ ≤ 2 * Real.sqrt (MeasureTheory.integral μ (fun α => ‖M α‖ ^ 2)) *
          Real.sqrt (MeasureTheory.integral μ (fun α => ‖R α‖ ^ 2)) +
        MeasureTheory.integral μ (fun α => ‖R α‖ ^ 2) := by
      have h2cs : 2 * MeasureTheory.integral μ (fun α => ‖M α‖ * ‖R α‖) ≤
          2 * (Real.sqrt (MeasureTheory.integral μ (fun α => ‖M α‖ ^ 2)) *
            Real.sqrt (MeasureTheory.integral μ (fun α => ‖R α‖ ^ 2))) :=
        mul_le_mul_of_nonneg_left hcs_raw (by norm_num)
      linarith
