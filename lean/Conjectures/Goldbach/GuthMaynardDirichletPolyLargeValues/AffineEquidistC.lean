import Conjectures.Goldbach.GuthMaynardDirichletPolyLargeValues.AffineEquidistB

namespace GMProof
noncomputable section
open Complex MeasureTheory Finset Filter Topology Metric
open scoped BigOperators FourierTransform Convolution


lemma aff_Sigma_II_pair_bound {T R η CN2 : ℝ} {K : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    {N₂ M₂ M₃ : ℕ}
    (hT : 2 ≤ T) (hR21 : R ≤ 21) (hη : 0 < η) (hη_le : η ≤ 1 / 100) (hM₂ : 1 ≤ M₂)
    (hN2_ge2 : 2 ≤ N₂) (hN2_ge : 4 / η + 1 ≤ (N₂ : ℝ) - 1)
    (hCN2_pos : 0 < CN2)
    (hCN2 : ∀ ξ : ℝ, (1 + |ξ| ^ N₂) * ‖gmFourier (fun y => (aff_psi2 y : ℂ)) ξ‖ ≤ CN2)
    (hf : aff_Good T R K f) (hI1 : ∫ u : ℝ, f u = 1)
    (hL2_ge1 : 1 ≤ 2 * T ^ (1 + η) / (M₂ : ℝ))
    {m₂ m₂' : ℕ} (hm₂ : m₂ ∈ Finset.Icc M₂ (2 * M₂)) (hm₂' : m₂' ∈ Finset.Icc M₂ (2 * M₂)) :
    let L₂ : ℝ := 2 * T ^ (1 + η) / (M₂ : ℝ)
    ‖∫ u : ℝ, ∫ u' : ℝ, ((f u * f u' : ℝ) : ℂ) *
        aff_Z1 M₃ T η m₂ m₂' u u' * aff_Z2 L₂ m₂ m₂' u u'‖ ≤
      (2 * T ^ η) * (6 * CN2 * T ^ (-2 : ℝ) +
        (2 * aff_I2 * aff_I0 * T ^ η / (M₂ : ℝ)) *
          ∫ u : ℝ, f u *
            ∑ j ∈ Finset.Icc (-(100 * M₂ : ℤ)) (100 * M₂ : ℤ),
              aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ))) := by
  intro L₂
  have hTpos : 0 < T := by linarith
  have hM2_pos : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast (by omega : 0 < M₂)
  have hL2_pos : 0 < L₂ := by linarith
  let Lset := Finset.Icc (-(Nat.ceil (2 * L₂) : ℤ)) (Nat.ceil (2 * L₂) : ℤ)
  let Jset := Finset.Icc (-(100 * M₂ : ℤ)) (100 * M₂ : ℤ)
  have hZ1_le := fun u u' => aff_Z1_norm_le M₃ hT (η := η) m₂ m₂' u u'
  have hinner_u : ∀ u : ℝ,
      ‖∫ u' : ℝ, ((f u * f u' : ℝ) : ℂ) * aff_Z1 M₃ T η m₂ m₂' u u' * aff_Z2 L₂ m₂ m₂' u u'‖ ≤
      (2 * T ^ η) * (6 * CN2 * T ^ (-2 : ℝ) * f u +
        (2 * aff_I2 * aff_I0 * T ^ η / (M₂ : ℝ)) * (f u *
          ∑ j ∈ Jset, aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ)))) := by
    intro u
    by_cases hu : u ∈ Set.Icc (-R) R
    · have hpt_u' : ∀ u' : ℝ,
          ‖((f u * f u' : ℝ) : ℂ) * aff_Z1 M₃ T η m₂ m₂' u u' * aff_Z2 L₂ m₂ m₂' u u'‖ ≤
          (2 * T ^ η) * f u *
            (6 * CN2 * T ^ (-2 : ℝ) * f u' +
              L₂ * aff_I2 * ∑ j ∈ Jset,
                if |((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u'| ≤ 1 / (2 * T) then f u'
                else 0) := by
        intro u'
        by_cases hu' : u' ∈ Set.Icc (-R) R
        · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (hf.2.1 u) (hf.2.1 u'))]
          have h1 := hZ1_le u u'
          have h2 := aff_Sigma_II_Z2_bound hT hR21 hη hη_le hM₂ hN2_ge2 hN2_ge hCN2_pos hCN2
            hL2_ge1 hm₂ hm₂' hu hu'
          have h12 : ‖aff_Z1 M₃ T η m₂ m₂' u u'‖ * ‖aff_Z2 L₂ m₂ m₂' u u'‖ ≤
              (2 * T ^ η) * (6 * CN2 * T ^ (-2 : ℝ) +
                L₂ * aff_I2 * ∑ j ∈ Jset,
                  if |((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u'| ≤ 1 / (2 * T) then (1 : ℝ)
                  else 0) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          have hmul := mul_le_mul_of_nonneg_left h12 (mul_nonneg (hf.2.1 u) (hf.2.1 u'))
          have hrew : f u * f u' * ((2 * T ^ η) * (6 * CN2 * T ^ (-2 : ℝ) +
              L₂ * aff_I2 * ∑ j ∈ Jset,
                if |((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u'| ≤ 1 / (2 * T) then (1 : ℝ)
                else 0)) =
              (2 * T ^ η) * f u *
                (6 * CN2 * T ^ (-2 : ℝ) * f u' +
                  L₂ * aff_I2 * ∑ j ∈ Jset,
                    if |((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u'| ≤ 1 / (2 * T) then f u'
                    else 0) := by
            have hsum_f : (∑ j ∈ Jset,
                if |((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u'| ≤ 1 / (2 * T) then f u'
                else 0) =
                f u' * ∑ j ∈ Jset,
                  if |((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u'| ≤ 1 / (2 * T) then (1 : ℝ)
                  else 0 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              split_ifs <;> ring
            rw [hsum_f]; ring
          rw [mul_assoc]
          exact hmul.trans_eq hrew
        · rw [hf.2.2.1 u' hu', mul_zero, Complex.ofReal_zero, zero_mul, zero_mul, norm_zero]
          have hzero_sum : (∑ j ∈ Jset,
              if |((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u'| ≤ 1 / (2 * T) then (0 : ℝ)
              else 0) = 0 := by simp
          rw [hzero_sum]; simp
      have hint_j : ∀ j ∈ Jset, Integrable (fun u' : ℝ =>
          if |((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u'| ≤ 1 / (2 * T) then f u' else 0)
          volume := by
        intro j _
        have hS : MeasurableSet {u' : ℝ | |((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u'| ≤ 1 / (2 * T)} :=
          measurableSet_le (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
            measurable_const
        have heq : (fun u' : ℝ =>
            if |((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u'| ≤ 1 / (2 * T) then f u' else 0) =
            ({u' : ℝ | |((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u'| ≤ 1 / (2 * T)}).indicator f := by
          ext u'; simp [Set.indicator]
        rw [heq]
        exact (aff_Good_integrable hf).indicator hS
      have hint_rhs : Integrable (fun u' : ℝ =>
          (2 * T ^ η) * f u *
            (6 * CN2 * T ^ (-2 : ℝ) * f u' +
              L₂ * aff_I2 * ∑ j ∈ Jset,
                if |((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u'| ≤ 1 / (2 * T) then f u'
                else 0)) volume :=
        (((aff_Good_integrable hf).const_mul _).add
          ((aff_integrable_finset_sum Jset _ hint_j).const_mul _)).const_mul _
      have hint_lhs : Integrable (fun u' : ℝ =>
          ‖((f u * f u' : ℝ) : ℂ) * aff_Z1 M₃ T η m₂ m₂' u u' * aff_Z2 L₂ m₂ m₂' u u'‖) volume := by
        have hc_Z1 : Continuous (fun u' : ℝ => aff_Z1 M₃ T η m₂ m₂' u u') := by
          dsimp only [aff_Z1]
          refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
          · intro u'
            exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              ((continuous_const.mul continuous_id).mul continuous_const)).mul
                continuous_const)).aestronglyMeasurable
          · intro u'; filter_upwards with τ; rw [Complex.norm_exp_ofReal_mul_I]
          · filter_upwards with τ
            exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul ((continuous_const.mul continuous_id).sub
                continuous_const))).mul continuous_const)
        have hc_Z2 : Continuous (fun u' : ℝ => aff_Z2 L₂ m₂ m₂' u u') := by
          dsimp only [aff_Z2]
          exact aff_continuous_finset_sum_complex Lset _ fun ℓ _ =>
            continuous_const.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
              (continuous_const.mul ((continuous_const.mul continuous_id).sub
                continuous_const))).mul continuous_const))
        have hc_all : Continuous (fun u' : ℝ =>
            ‖((f u * f u' : ℝ) : ℂ) * aff_Z1 M₃ T η m₂ m₂' u u' * aff_Z2 L₂ m₂ m₂' u u'‖) :=
          (((Complex.continuous_ofReal.comp (continuous_const.mul hf.1)).mul hc_Z1).mul hc_Z2).norm
        refine hint_rhs.mono' hc_all.aestronglyMeasurable ?_
        filter_upwards with u'
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hpt_u' u'
      calc ‖∫ u' : ℝ, ((f u * f u' : ℝ) : ℂ) * aff_Z1 M₃ T η m₂ m₂' u u' * aff_Z2 L₂ m₂ m₂' u u'‖
          ≤ ∫ u' : ℝ, ‖((f u * f u' : ℝ) : ℂ) * aff_Z1 M₃ T η m₂ m₂' u u' * aff_Z2 L₂ m₂ m₂' u u'‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ u' : ℝ, (2 * T ^ η) * f u *
              (6 * CN2 * T ^ (-2 : ℝ) * f u' +
                L₂ * aff_I2 * ∑ j ∈ Jset,
                  if |((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u'| ≤ 1 / (2 * T) then f u'
                  else 0) := integral_mono hint_lhs hint_rhs hpt_u'
        _ = (2 * T ^ η) * f u *
              (6 * CN2 * T ^ (-2 : ℝ) * (∫ u' : ℝ, f u') +
                L₂ * aff_I2 * ∑ j ∈ Jset,
                  ∫ u' : ℝ, if |((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u'| ≤ 1 / (2 * T)
                    then f u' else 0) := by
            rw [integral_const_mul,
              integral_add ((aff_Good_integrable hf).const_mul _)
                ((aff_integrable_finset_sum Jset _ hint_j).const_mul _),
              integral_const_mul, integral_const_mul,
              aff_integral_finset_sum Jset _ hint_j]
        _ ≤ (2 * T ^ η) * f u *
              (6 * CN2 * T ^ (-2 : ℝ) * 1 +
                L₂ * aff_I2 * ∑ j ∈ Jset,
                  (aff_I0 / T) * aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ))) := by
            rw [hI1]
            have hsum_sm : (∑ j ∈ Jset,
                ∫ u' : ℝ, if |((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u'| ≤ 1 / (2 * T)
                  then f u' else 0) ≤
                ∑ j ∈ Jset, (aff_I0 / T) *
                  aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              have hS : MeasurableSet
                  {u' : ℝ | |((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u'| ≤ 1 / (2 * T)} :=
                measurableSet_le (continuous_abs.comp (continuous_const.sub continuous_id)).measurable
                  measurable_const
              have hind : (∫ u' : ℝ,
                  if |((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u'| ≤ 1 / (2 * T) then f u'
                  else 0) =
                  ∫ u' in {u' : ℝ | |((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ) - u'| ≤ 1 / (2 * T)},
                    f u' := by
                rw [← integral_indicator hS]
                congr 1 with u'
              rw [hind]
              exact aff_indicator_le_smooth hTpos hf _
            have hpos1 : 0 ≤ (2 * T ^ η) * f u := mul_nonneg (by positivity) (hf.2.1 u)
            have hpos2 : 0 ≤ L₂ * aff_I2 := mul_nonneg hL2_pos.le aff_I2_pos.le
            exact mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_sm hpos2)) hpos1
        _ = (2 * T ^ η) * (6 * CN2 * T ^ (-2 : ℝ) * f u +
              (2 * aff_I2 * aff_I0 * T ^ η / (M₂ : ℝ)) * (f u *
                ∑ j ∈ Jset, aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ)))) := by
            rw [← Finset.mul_sum]
            have hcoef : L₂ * aff_I2 * (aff_I0 / T) =
                2 * aff_I2 * aff_I0 * T ^ η / (M₂ : ℝ) := by
              dsimp only [L₂]
              have hTpow : T ^ (1 + η) = T * T ^ η := by
                rw [Real.rpow_add hTpos, Real.rpow_one]
              rw [hTpow]
              field_simp [hTpos.ne', hM2_pos.ne']
            rw [← mul_assoc (L₂ * aff_I2), hcoef]
            ring
    · rw [hf.2.2.1 u hu]
      simp only [zero_mul, Complex.ofReal_zero, integral_zero, norm_zero, mul_zero, add_zero, le_refl]
  have hsm_cont : Continuous (aff_smooth T f) := aff_smooth_continuous hTpos hf
  have hsm_bd : ∃ Csm : ℝ, ∀ x : ℝ, aff_smooth T f x ≤ Csm := by
    have hsmG := aff_smooth_Good hTpos hf
    obtain ⟨Csm, hCsm⟩ := (aff_Good_hasCompactSupport hsmG).exists_bound_of_continuous hsmG.1
    exact ⟨max Csm 0, fun x => (le_abs_self _).trans ((hCsm x).trans (le_max_left _ _))⟩
  obtain ⟨Csm, hCsm⟩ := hsm_bd
  have hint_f_sm : Integrable (fun u : ℝ =>
      f u * ∑ j ∈ Jset, aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ))) volume := by
    have hc : Continuous (fun u : ℝ =>
        f u * ∑ j ∈ Jset, aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ))) :=
      hf.1.mul (aff_continuous_finset_sum Jset _ fun j _ =>
        hsm_cont.comp (((continuous_const.mul continuous_id).add continuous_const).div_const _))
    refine ((aff_Good_integrable hf).const_mul ((Jset.card : ℝ) * max Csm 0)).mono'
      hc.aestronglyMeasurable ?_
    filter_upwards with u
    have hnonneg : 0 ≤ ∑ j ∈ Jset, aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ)) :=
      Finset.sum_nonneg fun _ _ => aff_smooth_nonneg hTpos hf _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf.2.1 u) hnonneg)]
    have hsum_le : ∑ j ∈ Jset, aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ)) ≤
        (Jset.card : ℝ) * max Csm 0 := by
      calc ∑ j ∈ Jset, aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ))
          ≤ ∑ _j ∈ Jset, max Csm 0 := Finset.sum_le_sum fun j _ =>
            (hCsm _).trans (le_max_left _ _)
        _ = (Jset.card : ℝ) * max Csm 0 := by rw [Finset.sum_const, nsmul_eq_mul]
    calc f u * ∑ j ∈ Jset, aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ))
        ≤ f u * ((Jset.card : ℝ) * max Csm 0) :=
          mul_le_mul_of_nonneg_left hsum_le (hf.2.1 u)
      _ = (Jset.card : ℝ) * max Csm 0 * f u := by ring
  have hint_rhs_u : Integrable (fun u : ℝ =>
      (2 * T ^ η) * (6 * CN2 * T ^ (-2 : ℝ) * f u +
        (2 * aff_I2 * aff_I0 * T ^ η / (M₂ : ℝ)) * (f u *
          ∑ j ∈ Jset, aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ))))) volume :=
    (((aff_Good_integrable hf).const_mul _).add (hint_f_sm.const_mul _)).const_mul _
  have hint_lhs_u : Integrable (fun u : ℝ =>
      ‖∫ u' : ℝ, ((f u * f u' : ℝ) : ℂ) * aff_Z1 M₃ T η m₂ m₂' u u' * aff_Z2 L₂ m₂ m₂' u u'‖) volume := by
    have hZ1_cont' : Continuous (fun p : ℝ × ℝ => aff_Z1 M₃ T η m₂ m₂' p.1 p.2) := by
      dsimp only [aff_Z1]
      refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
      · intro p
        exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_const.mul continuous_id).mul continuous_const)).mul
            continuous_const)).aestronglyMeasurable
      · intro p; filter_upwards with τ; rw [Complex.norm_exp_ofReal_mul_I]
      · filter_upwards with τ
        exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul ((continuous_const.mul continuous_snd).sub
            (continuous_const.mul continuous_fst)))).mul continuous_const)
    have hZ2_cont' : Continuous (fun p : ℝ × ℝ => aff_Z2 L₂ m₂ m₂' p.1 p.2) := by
      dsimp only [aff_Z2]
      exact aff_continuous_finset_sum_complex_prod Lset _ fun ℓ _ =>
        continuous_const.mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul ((continuous_const.mul continuous_snd).sub
            (continuous_const.mul continuous_fst)))).mul continuous_const))
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        ((f p.1 * f p.2 : ℝ) : ℂ) * aff_Z1 M₃ T η m₂ m₂' p.1 p.2 * aff_Z2 L₂ m₂ m₂' p.1 p.2)
        (volume.prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ =>
          ((Lset.card : ℝ) * (2 * T ^ η)) * (f p.1 * f p.2)) (volume.prod volume) :=
        ((aff_Good_integrable hf).mul_prod (aff_Good_integrable hf)).const_mul _
      have hc : Continuous (fun p : ℝ × ℝ =>
          ((f p.1 * f p.2 : ℝ) : ℂ) * aff_Z1 M₃ T η m₂ m₂' p.1 p.2 * aff_Z2 L₂ m₂ m₂' p.1 p.2) :=
        ((Complex.continuous_ofReal.comp ((hf.1.comp continuous_fst).mul
          (hf.1.comp continuous_snd))).mul hZ1_cont').mul hZ2_cont'
      refine hdom.mono' hc.aestronglyMeasurable ?_
      filter_upwards with p
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (hf.2.1 p.1) (hf.2.1 p.2))]
      have hZ2_triv : ‖aff_Z2 L₂ m₂ m₂' p.1 p.2‖ ≤ (Lset.card : ℝ) := by
        dsimp only [aff_Z2]
        calc ‖∑ ℓ ∈ Lset, _‖
            ≤ ∑ ℓ ∈ Lset, ‖((aff_psi2 ((ℓ : ℝ) / L₂) : ℝ) : ℂ) *
                Complex.exp (((2 * Real.pi * (ℓ : ℝ) * ((m₂' : ℝ) * p.2 - (m₂ : ℝ) * p.1) : ℝ) : ℂ) *
                  Complex.I)‖ := norm_sum_le _ _
          _ ≤ ∑ _ℓ ∈ Lset, (1 : ℝ) := Finset.sum_le_sum fun ℓ _ => by
              rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
                Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (aff_psi2_nonneg _)]
              exact aff_psi2_le_one _
          _ = (Lset.card : ℝ) := by simp
      have h12 : ‖aff_Z1 M₃ T η m₂ m₂' p.1 p.2‖ * ‖aff_Z2 L₂ m₂ m₂' p.1 p.2‖ ≤
          (2 * T ^ η) * (Lset.card : ℝ) :=
        mul_le_mul (hZ1_le p.1 p.2) hZ2_triv (norm_nonneg _) (by positivity)
      rw [mul_assoc]
      calc f p.1 * f p.2 * (‖aff_Z1 M₃ T η m₂ m₂' p.1 p.2‖ * ‖aff_Z2 L₂ m₂ m₂' p.1 p.2‖)
          ≤ f p.1 * f p.2 * ((2 * T ^ η) * (Lset.card : ℝ)) :=
            mul_le_mul_of_nonneg_left h12 (mul_nonneg (hf.2.1 p.1) (hf.2.1 p.2))
        _ = (Lset.card : ℝ) * (2 * T ^ η) * (f p.1 * f p.2) := by ring
    exact hprod_int.integral_prod_left.norm
  calc ‖∫ u : ℝ, ∫ u' : ℝ, ((f u * f u' : ℝ) : ℂ) * aff_Z1 M₃ T η m₂ m₂' u u' * aff_Z2 L₂ m₂ m₂' u u'‖
      ≤ ∫ u : ℝ, ‖∫ u' : ℝ, ((f u * f u' : ℝ) : ℂ) * aff_Z1 M₃ T η m₂ m₂' u u' * aff_Z2 L₂ m₂ m₂' u u'‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u : ℝ, (2 * T ^ η) * (6 * CN2 * T ^ (-2 : ℝ) * f u +
          (2 * aff_I2 * aff_I0 * T ^ η / (M₂ : ℝ)) * (f u *
            ∑ j ∈ Jset, aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ)))) :=
        integral_mono hint_lhs_u hint_rhs_u hinner_u
    _ = (2 * T ^ η) * (6 * CN2 * T ^ (-2 : ℝ) * (∫ u : ℝ, f u) +
          (2 * aff_I2 * aff_I0 * T ^ η / (M₂ : ℝ)) *
            ∫ u : ℝ, f u *
              ∑ j ∈ Jset, aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ))) := by
        rw [integral_const_mul,
          integral_add ((aff_Good_integrable hf).const_mul _) (hint_f_sm.const_mul _),
          integral_const_mul, integral_const_mul]
    _ = _ := by rw [hI1, mul_one]

lemma aff_Sigma_II_bound {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 100) :
    ∃ C_sig : ℝ, 0 < C_sig ∧
      ∀ (T R : ℝ) (K : ℕ → ℝ → ℝ) (M₂ M₃ : ℕ) (f : ℝ → ℝ),
        2 ≤ T → 0 ≤ R → R ≤ 21 → 1 ≤ M₂ → 1 ≤ M₃ →
        aff_Good T R K f → (∫ u : ℝ, f u) = 1 →
        let L₂ : ℝ := 2 * T ^ (1 + η) / (M₂ : ℝ)
        1 ≤ L₂ →
        ∑ ℓ ∈ Finset.Icc (-(Nat.ceil (2 * L₂) : ℤ)) (Nat.ceil (2 * L₂) : ℤ),
          aff_psi2 ((ℓ : ℝ) / L₂) *
            ∫ τ in Set.Icc (-(T ^ η)) (T ^ η), ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 ≤
          C_sig * (M₂ : ℝ) ^ 4 +
          C_sig * T ^ (2 * η) * (M₂ : ℝ) *
            ∫ u : ℝ, f u * aff_sum M₂ M₂ M₂ (aff_smooth T f) u := by
  let N₂ : ℕ := Nat.ceil (4 / η) + 2
  have hN2_ge2 : 2 ≤ N₂ := by omega
  have hN2_ge : 4 / η + 1 ≤ (N₂ : ℝ) - 1 := by
    have hceil : 4 / η ≤ (Nat.ceil (4 / η) : ℝ) := Nat.le_ceil _
    have hN2_eq : (N₂ : ℝ) = (Nat.ceil (4 / η) : ℝ) + 2 := by dsimp only [N₂]; push_cast; ring
    linarith
  obtain ⟨CN2, hCN2_pos, hCN2⟩ := aff_bump_fourier_decay aff_psi2 aff_psi2_contDiff
    aff_psi2_hasCompactSupport N₂
  let C_sig : ℝ := max (192 * CN2) (32 * aff_I2 * aff_I0) + 1
  have hC_sig_pos : 0 < C_sig := by
    have := aff_I2_pos; have := aff_I0_pos; positivity
  refine ⟨C_sig, hC_sig_pos, ?_⟩
  intro T R K M₂ M₃ f hT hR0 hR21 hM₂ hM₃ hf hI1 L₂ hL2_ge1
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hM2_pos : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast (by omega : 0 < M₂)
  let Lset := Finset.Icc (-(Nat.ceil (2 * L₂) : ℤ)) (Nat.ceil (2 * L₂) : ℤ)
  let M2set := Finset.Icc M₂ (2 * M₂)
  let Iτ := Set.Icc (-(T ^ η)) (T ^ η)
  let S_II : ℝ := ∑ ℓ ∈ Lset, aff_psi2 ((ℓ : ℝ) / L₂) *
    ∫ τ in Iτ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2
  have hS_nonneg : 0 ≤ S_II := Finset.sum_nonneg fun ℓ _ =>
    mul_nonneg (aff_psi2_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  -- Step B: Assemble `(S_II : ℂ)` via `aff_Z1 * aff_Z2`
  have hS_complex : ((S_II : ℝ) : ℂ) =
      ∑ m₂ ∈ M2set, ∑ m₂' ∈ M2set,
        ((m₂ : ℝ) : ℂ) * ((m₂' : ℝ) : ℂ) *
          ∫ u : ℝ, ∫ u' : ℝ, ((f u * f u' : ℝ) : ℂ) *
            aff_Z1 M₃ T η m₂ m₂' u u' * aff_Z2 L₂ m₂ m₂' u u' := by
    dsimp only [S_II]
    rw [Complex.ofReal_sum]
    have hℓ_eq : ∀ ℓ ∈ Lset,
        (((aff_psi2 ((ℓ : ℝ) / L₂) * ∫ τ in Iτ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 : ℝ) : ℂ)) =
        ∑ m₂ ∈ M2set, ∑ m₂' ∈ M2set,
          ((m₂ : ℝ) : ℂ) * ((m₂' : ℝ) : ℂ) *
            ∫ u : ℝ, ∫ u' : ℝ,
              ((aff_psi2 ((ℓ : ℝ) / L₂) : ℝ) : ℂ) *
                (((f u * f u' : ℝ) : ℂ) * aff_Z1 M₃ T η m₂ m₂' u u' *
                  Complex.exp (((2 * Real.pi * (ℓ : ℝ) * ((m₂' : ℝ) * u' - (m₂ : ℝ) * u) : ℝ) : ℂ) *
                    Complex.I)) := by
      intro ℓ _
      rw [Complex.ofReal_mul]
      have hint_T : IntegrableOn (fun τ : ℝ => ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2) Iτ volume :=
        ((aff_Tsum_continuous M₂ M₃ ℓ hf).norm.pow 2).continuousOn.integrableOn_Icc
      have hof : ((∫ τ in Iτ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 : ℝ) : ℂ) =
          ∫ τ in Iτ, ((‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 : ℝ) : ℂ) :=
        (Complex.ofRealCLM.integral_comp_comm hint_T).symm
      rw [hof]
      have hexp_sq : ∀ τ : ℝ, ((‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 : ℝ) : ℂ) =
          ∑ m₂ ∈ M2set, ∑ m₂' ∈ M2set,
            ((m₂ : ℝ) : ℂ) * ((m₂' : ℝ) : ℂ) *
              (gmFourier (fun u => (f u : ℂ)) ((ℓ : ℝ) * (m₂ : ℝ) + ((m₂ : ℝ) / (M₃ : ℝ)) * τ) *
                starRingEnd ℂ (gmFourier (fun u => (f u : ℂ))
                  ((ℓ : ℝ) * (m₂' : ℝ) + ((m₂' : ℝ) / (M₃ : ℝ)) * τ))) := by
        intro τ
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        unfold aff_Tsum
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m₂' _ => ?_
        rw [map_mul, Complex.conj_ofReal]
        ring
      simp_rw [hexp_sq]
      have hcont_F : Continuous (gmFourier (fun u => (f u : ℂ))) := by
        unfold gmFourier
        exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ (aff_Good_integrable_complex hf)
      have hint_pair : ∀ m₂ ∈ M2set, ∀ m₂' ∈ M2set,
          Integrable (fun τ : ℝ =>
            ((m₂ : ℝ) : ℂ) * ((m₂' : ℝ) : ℂ) *
              (gmFourier (fun u => (f u : ℂ)) ((ℓ : ℝ) * (m₂ : ℝ) + ((m₂ : ℝ) / (M₃ : ℝ)) * τ) *
                starRingEnd ℂ (gmFourier (fun u => (f u : ℂ))
                  ((ℓ : ℝ) * (m₂' : ℝ) + ((m₂' : ℝ) / (M₃ : ℝ)) * τ))))
            (volume.restrict Iτ) := by
        intro m₂ _ m₂' _
        have hc : Continuous (fun τ : ℝ =>
            ((m₂ : ℝ) : ℂ) * ((m₂' : ℝ) : ℂ) *
              (gmFourier (fun u => (f u : ℂ)) ((ℓ : ℝ) * (m₂ : ℝ) + ((m₂ : ℝ) / (M₃ : ℝ)) * τ) *
                starRingEnd ℂ (gmFourier (fun u => (f u : ℂ))
                  ((ℓ : ℝ) * (m₂' : ℝ) + ((m₂' : ℝ) / (M₃ : ℝ)) * τ)))) :=
          continuous_const.mul
            ((hcont_F.comp (continuous_const.add (continuous_const.mul continuous_id))).mul
              (Complex.continuous_conj.comp
                (hcont_F.comp (continuous_const.add (continuous_const.mul continuous_id)))))
        exact hc.continuousOn.integrableOn_Icc
      rw [aff_integral_finset_sum_mu (volume.restrict Iτ) M2set _ (fun m₂ hm₂ =>
        aff_integrable_finset_sum_mu (volume.restrict Iτ) M2set _ (fun m₂' hm₂' =>
          hint_pair m₂ hm₂ m₂' hm₂'))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂ hm₂ => ?_
      rw [aff_integral_finset_sum_mu (volume.restrict Iτ) M2set _ (fun m₂' hm₂' =>
        hint_pair m₂ hm₂ m₂' hm₂')]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m₂' _ => ?_
      rw [integral_const_mul, aff_Sigma_II_fubini_term (M₃ := M₃) (η := η) hf ℓ m₂ m₂']
      have hpush : ((aff_psi2 ((ℓ : ℝ) / L₂) : ℝ) : ℂ) *
          (((m₂ : ℝ) : ℂ) * ((m₂' : ℝ) : ℂ) *
            ∫ u : ℝ, ∫ u' : ℝ, ((f u * f u' : ℝ) : ℂ) * aff_Z1 M₃ T η m₂ m₂' u u' *
              Complex.exp (((2 * Real.pi * (ℓ : ℝ) * ((m₂' : ℝ) * u' - (m₂ : ℝ) * u) : ℝ) : ℂ) *
                Complex.I)) =
          ((m₂ : ℝ) : ℂ) * ((m₂' : ℝ) : ℂ) *
            ∫ u : ℝ, ∫ u' : ℝ, ((aff_psi2 ((ℓ : ℝ) / L₂) : ℝ) : ℂ) *
              (((f u * f u' : ℝ) : ℂ) * aff_Z1 M₃ T η m₂ m₂' u u' *
                Complex.exp (((2 * Real.pi * (ℓ : ℝ) * ((m₂' : ℝ) * u' - (m₂ : ℝ) * u) : ℝ) : ℂ) *
                  Complex.I)) := by
        simp_rw [integral_const_mul]
        ring
      exact hpush
    rw [Finset.sum_congr rfl hℓ_eq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂ hm₂ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m₂' hm₂' => ?_
    rw [← Finset.mul_sum]
    congr 1
    have hZ1_cont : Continuous (fun p : ℝ × ℝ => aff_Z1 M₃ T η m₂ m₂' p.1 p.2) := by
      dsimp only [aff_Z1]
      refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_
      · intro p
        have hc : Continuous (fun τ : ℝ => Complex.exp
            (((2 * Real.pi * τ * (((m₂' : ℝ) / (M₃ : ℝ)) * p.2 - ((m₂ : ℝ) / (M₃ : ℝ)) * p.1) : ℝ) : ℂ) *
              Complex.I)) :=
          Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const)
        exact hc.aestronglyMeasurable
      · intro p
        filter_upwards with τ
        rw [Complex.norm_exp_ofReal_mul_I]
      · filter_upwards with τ
        exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul ((continuous_const.mul continuous_snd).sub
            (continuous_const.mul continuous_fst)))).mul continuous_const)
    have hint_u' : ∀ ℓ ∈ Lset, ∀ u : ℝ,
        Integrable (fun u' : ℝ =>
          ((aff_psi2 ((ℓ : ℝ) / L₂) : ℝ) : ℂ) *
            (((f u * f u' : ℝ) : ℂ) * aff_Z1 M₃ T η m₂ m₂' u u' *
              Complex.exp (((2 * Real.pi * (ℓ : ℝ) * ((m₂' : ℝ) * u' - (m₂ : ℝ) * u) : ℝ) : ℂ) *
                Complex.I))) volume := by
      intro ℓ _ u
      refine ((aff_Good_integrable hf).const_mul (f u * (2 * T ^ η))).mono' ?_ ?_
      · have hc : Continuous (fun u' : ℝ =>
            ((aff_psi2 ((ℓ : ℝ) / L₂) : ℝ) : ℂ) *
              (((f u * f u' : ℝ) : ℂ) * aff_Z1 M₃ T η m₂ m₂' u u' *
                Complex.exp (((2 * Real.pi * (ℓ : ℝ) * ((m₂' : ℝ) * u' - (m₂ : ℝ) * u) : ℝ) : ℂ) *
                  Complex.I))) :=
          continuous_const.mul
            (((Complex.continuous_ofReal.comp (continuous_const.mul hf.1)).mul
              (hZ1_cont.comp (continuous_const.prodMk continuous_id))).mul
              (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
                (continuous_const.mul ((continuous_const.mul continuous_id).sub continuous_const))).mul
                  continuous_const)))
        exact hc.aestronglyMeasurable
      · filter_upwards with u'
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (aff_psi2_nonneg _), abs_of_nonneg (mul_nonneg (hf.2.1 u) (hf.2.1 u'))]
        have h1 : aff_psi2 ((ℓ : ℝ) / L₂) ≤ 1 := aff_psi2_le_one _
        have h2 := aff_Z1_norm_le M₃ hT (η := η) m₂ m₂' u u'
        calc aff_psi2 ((ℓ : ℝ) / L₂) * (f u * f u' * ‖aff_Z1 M₃ T η m₂ m₂' u u'‖)
            ≤ 1 * (f u * f u' * (2 * T ^ η)) := by
              have : f u * f u' * ‖aff_Z1 M₃ T η m₂ m₂' u u'‖ ≤ f u * f u' * (2 * T ^ η) :=
                mul_le_mul_of_nonneg_left h2 (mul_nonneg (hf.2.1 u) (hf.2.1 u'))
              exact mul_le_mul h1 this
                (mul_nonneg (mul_nonneg (hf.2.1 u) (hf.2.1 u')) (norm_nonneg _)) zero_le_one
          _ = f u * (2 * T ^ η) * f u' := by ring
    have hint_u : ∀ ℓ ∈ Lset,
        Integrable (fun u : ℝ => ∫ u' : ℝ,
          ((aff_psi2 ((ℓ : ℝ) / L₂) : ℝ) : ℂ) *
            (((f u * f u' : ℝ) : ℂ) * aff_Z1 M₃ T η m₂ m₂' u u' *
              Complex.exp (((2 * Real.pi * (ℓ : ℝ) * ((m₂' : ℝ) * u' - (m₂ : ℝ) * u) : ℝ) : ℂ) *
                Complex.I))) volume := by
      intro ℓ _
      have hint_prod : Integrable (fun p : ℝ × ℝ =>
          ((aff_psi2 ((ℓ : ℝ) / L₂) : ℝ) : ℂ) *
            (((f p.1 * f p.2 : ℝ) : ℂ) * aff_Z1 M₃ T η m₂ m₂' p.1 p.2 *
              Complex.exp (((2 * Real.pi * (ℓ : ℝ) * ((m₂' : ℝ) * p.2 - (m₂ : ℝ) * p.1) : ℝ) : ℂ) *
                Complex.I))) (volume.prod volume) := by
        have hdom : Integrable (fun p : ℝ × ℝ => (2 * T ^ η) * (f p.1 * f p.2))
            (volume.prod volume) :=
          ((aff_Good_integrable hf).mul_prod (aff_Good_integrable hf)).const_mul (2 * T ^ η)
        have hc : Continuous (fun p : ℝ × ℝ =>
            ((aff_psi2 ((ℓ : ℝ) / L₂) : ℝ) : ℂ) *
              (((f p.1 * f p.2 : ℝ) : ℂ) * aff_Z1 M₃ T η m₂ m₂' p.1 p.2 *
                Complex.exp (((2 * Real.pi * (ℓ : ℝ) * ((m₂' : ℝ) * p.2 - (m₂ : ℝ) * p.1) : ℝ) : ℂ) *
                  Complex.I))) :=
          continuous_const.mul
            (((Complex.continuous_ofReal.comp ((hf.1.comp continuous_fst).mul
              (hf.1.comp continuous_snd))).mul hZ1_cont).mul
              (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
                (continuous_const.mul ((continuous_const.mul continuous_snd).sub
                  (continuous_const.mul continuous_fst)))).mul continuous_const)))
        refine hdom.mono' hc.aestronglyMeasurable ?_
        filter_upwards with p
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (aff_psi2_nonneg _), abs_of_nonneg (mul_nonneg (hf.2.1 p.1) (hf.2.1 p.2))]
        have h1 : aff_psi2 ((ℓ : ℝ) / L₂) ≤ 1 := aff_psi2_le_one _
        have h2 := aff_Z1_norm_le M₃ hT (η := η) m₂ m₂' p.1 p.2
        calc aff_psi2 ((ℓ : ℝ) / L₂) * (f p.1 * f p.2 * ‖aff_Z1 M₃ T η m₂ m₂' p.1 p.2‖)
            ≤ 1 * (f p.1 * f p.2 * (2 * T ^ η)) := by
              have := mul_le_mul_of_nonneg_left h2 (mul_nonneg (hf.2.1 p.1) (hf.2.1 p.2))
              exact mul_le_mul h1 this
                (mul_nonneg (mul_nonneg (hf.2.1 p.1) (hf.2.1 p.2)) (norm_nonneg _)) zero_le_one
          _ = 2 * T ^ η * (f p.1 * f p.2) := by ring
      exact hint_prod.integral_prod_left
    rw [← aff_integral_finset_sum Lset _ hint_u]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [← aff_integral_finset_sum Lset _ (fun ℓ hℓ => hint_u' ℓ hℓ u)]
    refine integral_congr_ae (ae_of_all _ fun u' => ?_)
    dsimp only [aff_Z2]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    ring
  -- Step D: Bound `S_II` via `aff_Sigma_II_pair_bound`
  have hS_norm : S_II ≤ ∑ m₂ ∈ M2set, ∑ m₂' ∈ M2set,
      ((m₂ : ℝ) * (m₂' : ℝ)) * (2 * T ^ η) *
        (6 * CN2 * T ^ (-2 : ℝ) +
          (2 * aff_I2 * aff_I0 * T ^ η / (M₂ : ℝ)) *
            ∫ u : ℝ, f u *
              ∑ j ∈ Finset.Icc (-(100 * M₂ : ℤ)) (100 * M₂ : ℤ),
                aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ))) := by
    have hnorm_eq : S_II = ‖((S_II : ℝ) : ℂ)‖ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS_nonneg]
    rw [hnorm_eq, hS_complex]
    calc ‖∑ m₂ ∈ M2set, ∑ m₂' ∈ M2set, _‖
        ≤ ∑ m₂ ∈ M2set, ‖∑ m₂' ∈ M2set, _‖ := norm_sum_le _ _
      _ ≤ ∑ m₂ ∈ M2set, ∑ m₂' ∈ M2set,
            ‖((m₂ : ℝ) : ℂ) * ((m₂' : ℝ) : ℂ) *
              ∫ u : ℝ, ∫ u' : ℝ, ((f u * f u' : ℝ) : ℂ) *
                aff_Z1 M₃ T η m₂ m₂' u u' * aff_Z2 L₂ m₂ m₂' u u'‖ :=
          Finset.sum_le_sum fun _ _ => norm_sum_le _ _
      _ ≤ _ := by
          refine Finset.sum_le_sum fun m₂ hm₂ => Finset.sum_le_sum fun m₂' hm₂' => ?_
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (Nat.cast_nonneg _),
            mul_assoc ((m₂ : ℝ) * (m₂' : ℝ))]
          exact mul_le_mul_of_nonneg_left
            (aff_Sigma_II_pair_bound (M₃ := M₃) hT hR21 hη hη_le hM₂ hN2_ge2 hN2_ge
              hCN2_pos hCN2 hf hI1 hL2_ge1 hm₂ hm₂') (by positivity)
  -- Step E: Sum over `m₂, m₂'` and relate to `aff_sum M₂ M₂ M₂ (aff_smooth T f)`
  have hsm_int : ∀ m₂ ∈ M2set, ∀ m₂' ∈ M2set,
      Integrable (fun u : ℝ => f u *
        ∑ j ∈ Finset.Icc (-(100 * M₂ : ℤ)) (100 * M₂ : ℤ),
          aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ))) volume := by
    intro m₂ _ m₂' _
    have hsmG := aff_smooth_Good hTpos hf
    obtain ⟨Csm, hCsm⟩ := (aff_Good_hasCompactSupport hsmG).exists_bound_of_continuous hsmG.1
    let Jset := Finset.Icc (-(100 * M₂ : ℤ)) (100 * M₂ : ℤ)
    have hc : Continuous (fun u : ℝ =>
        f u * ∑ j ∈ Jset, aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ))) :=
      hf.1.mul (aff_continuous_finset_sum Jset _ fun j _ =>
        hsmG.1.comp (((continuous_const.mul continuous_id).add continuous_const).div_const _))
    refine ((aff_Good_integrable hf).const_mul ((Jset.card : ℝ) * max Csm 0)).mono'
      hc.aestronglyMeasurable ?_
    filter_upwards with u
    have hnonneg : 0 ≤ ∑ j ∈ Jset, aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ)) :=
      Finset.sum_nonneg fun _ _ => aff_smooth_nonneg hTpos hf _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf.2.1 u) hnonneg)]
    have hsum_le : ∑ j ∈ Jset, aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ)) ≤
        (Jset.card : ℝ) * max Csm 0 := by
      calc ∑ j ∈ Jset, aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ))
          ≤ ∑ _j ∈ Jset, max Csm 0 := Finset.sum_le_sum fun j _ =>
            (le_abs_self _).trans ((hCsm _).trans (le_max_left _ _))
        _ = (Jset.card : ℝ) * max Csm 0 := by rw [Finset.sum_const, nsmul_eq_mul]
    calc f u * ∑ j ∈ Jset, aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ))
        ≤ f u * ((Jset.card : ℝ) * max Csm 0) := mul_le_mul_of_nonneg_left hsum_le (hf.2.1 u)
      _ = (Jset.card : ℝ) * max Csm 0 * f u := by ring
  have hterm_split : ∀ m₂ ∈ M2set, ∀ m₂' ∈ M2set,
      ((m₂ : ℝ) * (m₂' : ℝ)) * (2 * T ^ η) *
        (6 * CN2 * T ^ (-2 : ℝ) +
          (2 * aff_I2 * aff_I0 * T ^ η / (M₂ : ℝ)) *
            ∫ u : ℝ, f u *
              ∑ j ∈ Finset.Icc (-(100 * M₂ : ℤ)) (100 * M₂ : ℤ),
                aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ))) ≤
      48 * CN2 * (M₂ : ℝ) ^ 2 +
      16 * aff_I2 * aff_I0 * T ^ (2 * η) * (M₂ : ℝ) *
        ∫ u : ℝ, f u *
          ∑ j ∈ Finset.Icc (-(100 * M₂ : ℤ)) (100 * M₂ : ℤ),
            aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ)) := by
    intro m₂ hm₂ m₂' hm₂'
    rw [Finset.mem_Icc] at hm₂ hm₂'
    have hm2_le : (m₂ : ℝ) ≤ 2 * (M₂ : ℝ) := by exact_mod_cast hm₂.2
    have hm2'_le : (m₂' : ℝ) ≤ 2 * (M₂ : ℝ) := by exact_mod_cast hm₂'.2
    have hprod_le : (m₂ : ℝ) * (m₂' : ℝ) ≤ 4 * (M₂ : ℝ) ^ 2 := by nlinarith
    have hTη2 : T ^ η * T ^ (-2 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add hTpos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hT1 (by linarith)
    have hT2η : T ^ η * T ^ η = T ^ (2 * η) := by
      rw [← Real.rpow_add hTpos]; ring_nf
    have hint_nonneg : 0 ≤ ∫ u : ℝ, f u *
        ∑ j ∈ Finset.Icc (-(100 * M₂ : ℤ)) (100 * M₂ : ℤ),
          aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ)) :=
      integral_nonneg fun u => mul_nonneg (hf.2.1 u)
        (Finset.sum_nonneg fun _ _ => aff_smooth_nonneg hTpos hf _)
    have h1 : ((m₂ : ℝ) * (m₂' : ℝ)) * (2 * T ^ η) * (6 * CN2 * T ^ (-2 : ℝ)) ≤
        48 * CN2 * (M₂ : ℝ) ^ 2 := by
      calc ((m₂ : ℝ) * (m₂' : ℝ)) * (2 * T ^ η) * (6 * CN2 * T ^ (-2 : ℝ))
          = 12 * CN2 * ((m₂ : ℝ) * (m₂' : ℝ)) * (T ^ η * T ^ (-2 : ℝ)) := by ring
        _ ≤ 12 * CN2 * (4 * (M₂ : ℝ) ^ 2) * 1 := by gcongr
        _ = 48 * CN2 * (M₂ : ℝ) ^ 2 := by ring
    have h2 : ((m₂ : ℝ) * (m₂' : ℝ)) * (2 * T ^ η) * (2 * aff_I2 * aff_I0 * T ^ η / (M₂ : ℝ)) ≤
        16 * aff_I2 * aff_I0 * T ^ (2 * η) * (M₂ : ℝ) := by
      calc ((m₂ : ℝ) * (m₂' : ℝ)) * (2 * T ^ η) * (2 * aff_I2 * aff_I0 * T ^ η / (M₂ : ℝ))
          = 4 * aff_I2 * aff_I0 * (T ^ η * T ^ η) * (((m₂ : ℝ) * (m₂' : ℝ)) / (M₂ : ℝ)) := by ring
        _ ≤ 4 * aff_I2 * aff_I0 * T ^ (2 * η) * ((4 * (M₂ : ℝ) ^ 2) / (M₂ : ℝ)) := by
            rw [hT2η]
            have := aff_I2_pos; have := aff_I0_pos
            gcongr
        _ = 16 * aff_I2 * aff_I0 * T ^ (2 * η) * (M₂ : ℝ) := by
            field_simp [hM2_pos.ne']; ring
    calc ((m₂ : ℝ) * (m₂' : ℝ)) * (2 * T ^ η) *
          (6 * CN2 * T ^ (-2 : ℝ) +
            (2 * aff_I2 * aff_I0 * T ^ η / (M₂ : ℝ)) *
              ∫ u : ℝ, f u *
                ∑ j ∈ Finset.Icc (-(100 * M₂ : ℤ)) (100 * M₂ : ℤ),
                  aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ)))
        = ((m₂ : ℝ) * (m₂' : ℝ)) * (2 * T ^ η) * (6 * CN2 * T ^ (-2 : ℝ)) +
          (((m₂ : ℝ) * (m₂' : ℝ)) * (2 * T ^ η) * (2 * aff_I2 * aff_I0 * T ^ η / (M₂ : ℝ))) *
            ∫ u : ℝ, f u *
              ∑ j ∈ Finset.Icc (-(100 * M₂ : ℤ)) (100 * M₂ : ℤ),
                aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ)) := by ring
      _ ≤ 48 * CN2 * (M₂ : ℝ) ^ 2 +
          16 * aff_I2 * aff_I0 * T ^ (2 * η) * (M₂ : ℝ) *
            ∫ u : ℝ, f u *
              ∑ j ∈ Finset.Icc (-(100 * M₂ : ℤ)) (100 * M₂ : ℤ),
                aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ)) := by
          exact add_le_add h1 (mul_le_mul_of_nonneg_right h2 hint_nonneg)
  have hsum_aff_le : (∑ m₂ ∈ M2set, ∑ m₂' ∈ M2set,
      ∫ u : ℝ, f u *
        ∑ j ∈ Finset.Icc (-(100 * M₂ : ℤ)) (100 * M₂ : ℤ),
          aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ))) ≤
      ∫ u : ℝ, f u * aff_sum M₂ M₂ M₂ (aff_smooth T f) u := by
    have hswap : (∑ m₂ ∈ M2set, ∑ m₂' ∈ M2set,
        ∫ u : ℝ, f u *
          ∑ j ∈ Finset.Icc (-(100 * M₂ : ℤ)) (100 * M₂ : ℤ),
            aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ))) =
        ∫ u : ℝ, ∑ m₂ ∈ M2set, ∑ m₂' ∈ M2set,
          f u * ∑ j ∈ Finset.Icc (-(100 * M₂ : ℤ)) (100 * M₂ : ℤ),
            aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ)) := by
      rw [aff_integral_finset_sum M2set _ (fun m₂ hm₂ =>
        aff_integrable_finset_sum M2set _ (fun m₂' hm₂' => hsm_int m₂ hm₂ m₂' hm₂'))]
      refine Finset.sum_congr rfl fun m₂ hm₂ => ?_
      rw [aff_integral_finset_sum M2set _ (fun m₂' hm₂' => hsm_int m₂ hm₂ m₂' hm₂')]
    rw [hswap]
    have hsmG := aff_smooth_Good hTpos hf
    have hint_lhs := aff_integrable_finset_sum M2set _ (fun m₂ hm₂ =>
      aff_integrable_finset_sum M2set _ (fun m₂' hm₂' => hsm_int m₂ hm₂ m₂' hm₂'))
    have hint_rhs : Integrable (fun u : ℝ => f u * aff_sum M₂ M₂ M₂ (aff_smooth T f) u) volume := by
      have hc : Continuous (fun u : ℝ => f u * aff_sum M₂ M₂ M₂ (aff_smooth T f) u) :=
        hf.1.mul (aff_sum_continuous M₂ M₂ M₂ hsmG)
      exact hc.integrable_of_hasCompactSupport (aff_Good_hasCompactSupport hf).mul_right
    refine integral_mono hint_lhs hint_rhs fun u => ?_
    simp_rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hf.2.1 u)
    unfold aff_sum
    have himg : (M2set.image (fun m : ℕ => (m : ℤ))) ⊆ aff_m1Set M₂ := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨m, hm, rfl⟩
      rw [Finset.mem_Icc] at hm
      rw [aff_m1Set, Finset.mem_filter, Finset.mem_Icc]
      have h0 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
      rw [abs_of_nonneg h0]
      exact ⟨⟨by omega, by omega⟩, by exact_mod_cast hm.1, by exact_mod_cast hm.2⟩
    have hsum_img : (∑ m₂ ∈ M2set, ∑ m₂' ∈ M2set,
        ∑ j ∈ Finset.Icc (-(100 * M₂ : ℤ)) (100 * M₂ : ℤ),
          aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ))) =
        ∑ m₁ ∈ M2set.image (fun m : ℕ => (m : ℤ)),
          ∑ m₂' ∈ Finset.Icc M₂ (2 * M₂),
            ∑ j ∈ Finset.Icc (-(100 * M₂ : ℤ)) (100 * M₂ : ℤ),
              aff_smooth T f (((m₁ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ)) := by
      rw [Finset.sum_image (fun a _ b _ h => Nat.cast_injective h)]
      rfl
    rw [hsum_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => aff_smooth_nonneg hTpos hf _
  have hM2_card := aff_Icc_M2_card_le M₂ hM₂
  have h192 : 192 * CN2 ≤ C_sig := by
    dsimp only [C_sig]
    linarith [le_max_left (192 * CN2) (32 * aff_I2 * aff_I0)]
  have h16 : 16 * aff_I2 * aff_I0 ≤ C_sig := by
    dsimp only [C_sig]
    have := aff_I2_pos; have := aff_I0_pos
    linarith [le_max_right (192 * CN2) (32 * aff_I2 * aff_I0)]
  have hfinal_int_nonneg : 0 ≤ ∫ u : ℝ, f u * aff_sum M₂ M₂ M₂ (aff_smooth T f) u :=
    integral_nonneg fun u => mul_nonneg (hf.2.1 u) (aff_sum_nonneg M₂ M₂ M₂ (aff_smooth_Good hTpos hf) u)
  calc S_II
      ≤ ∑ m₂ ∈ M2set, ∑ m₂' ∈ M2set,
          (48 * CN2 * (M₂ : ℝ) ^ 2 +
            16 * aff_I2 * aff_I0 * T ^ (2 * η) * (M₂ : ℝ) *
              ∫ u : ℝ, f u *
                ∑ j ∈ Finset.Icc (-(100 * M₂ : ℤ)) (100 * M₂ : ℤ),
                  aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ))) :=
        hS_norm.trans (Finset.sum_le_sum fun m₂ hm₂ => Finset.sum_le_sum fun m₂' hm₂' =>
          hterm_split m₂ hm₂ m₂' hm₂')
    _ = ((M2set.card : ℝ) ^ 2) * (48 * CN2 * (M₂ : ℝ) ^ 2) +
        (16 * aff_I2 * aff_I0 * T ^ (2 * η) * (M₂ : ℝ)) *
          ∑ m₂ ∈ M2set, ∑ m₂' ∈ M2set,
            ∫ u : ℝ, f u *
              ∑ j ∈ Finset.Icc (-(100 * M₂ : ℤ)) (100 * M₂ : ℤ),
                aff_smooth T f (((m₂ : ℝ) * u + (j : ℝ)) / (m₂' : ℝ)) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
        ring
    _ ≤ ((2 * (M₂ : ℝ)) ^ 2) * (48 * CN2 * (M₂ : ℝ) ^ 2) +
        (16 * aff_I2 * aff_I0 * T ^ (2 * η) * (M₂ : ℝ)) *
          ∫ u : ℝ, f u * aff_sum M₂ M₂ M₂ (aff_smooth T f) u := by
        have h1 : (M2set.card : ℝ) ^ 2 ≤ (2 * (M₂ : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hM2_card 2
        have := aff_I2_pos; have := aff_I0_pos
        exact add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity))
          (mul_le_mul_of_nonneg_left hsum_aff_le (by positivity))
    _ = 192 * CN2 * (M₂ : ℝ) ^ 4 +
        16 * aff_I2 * aff_I0 * T ^ (2 * η) * (M₂ : ℝ) *
          ∫ u : ℝ, f u * aff_sum M₂ M₂ M₂ (aff_smooth T f) u := by ring
    _ ≤ C_sig * (M₂ : ℝ) ^ 4 +
        C_sig * T ^ (2 * η) * (M₂ : ℝ) *
          ∫ u : ℝ, f u * aff_sum M₂ M₂ M₂ (aff_smooth T f) u := by
        exact add_le_add (mul_le_mul_of_nonneg_right h192 (by positivity))
          (by
            have hcoef : 16 * aff_I2 * aff_I0 * T ^ (2 * η) * (M₂ : ℝ) ≤
                C_sig * T ^ (2 * η) * (M₂ : ℝ) := by gcongr
            exact mul_le_mul_of_nonneg_right hcoef hfinal_int_nonneg)

def aff_Dset (M₃ : ℕ) (T η : ℝ) (ℓ : ℤ) : Set ℝ :=
  {τ : ℝ | |τ| ≤ T ^ η ∧ (3 / 2 : ℝ) * T ^ η / (M₃ : ℝ) < |(ℓ : ℝ) + τ / (M₃ : ℝ)|}

lemma aff_region_II_pointwise {T η C_div : ℝ} {M₁ M₂ M₃ : ℕ} {f : ℝ → ℝ}
    (hT : 2 ≤ T) (hη : 0 < η) (hη_le : η ≤ 1 / 100)
    (hCdiv_pos : 0 < C_div)
    (hCdiv : ∀ n : ℕ, 1 ≤ n → ((Nat.divisors n).card : ℝ) ≤ C_div * (n : ℝ) ^ (η / 7))
    (hM₁ : 1 ≤ M₁) (hM₃ : 1 ≤ M₃)
    {ξ : ℝ} (hξ : 3 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ) < |ξ| ∧ |ξ| ≤ 4 * T ^ 7) :
    ‖aff_Near M₁ M₂ M₃ T η f ξ‖ ^ 2 ≤
      (280 * aff_I1 ^ 2 * C_div) * T ^ (2 * η) * ((M₃ : ℝ) * ((M₁ : ℝ) + (M₃ : ℝ))) *
        ∑ m₁ ∈ aff_m1Set M₁,
          ∑ ℓ ∈ Finset.Icc (-(Nat.ceil (5 * T ^ 7) : ℤ)) (Nat.ceil (5 * T ^ 7) : ℤ),
            if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then ‖aff_S M₂ f m₁ ξ‖ ^ 2 else 0 := by
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hTη_ge1 : 1 ≤ T ^ η := Real.one_le_rpow hT1 hη.le
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hM3_pos : (0 : ℝ) < (M₃ : ℝ) := by exact_mod_cast (by omega : 0 < M₃)
  let Lmax : ℤ := Nat.ceil (5 * T ^ 7)
  let Lset := Finset.Icc (-Lmax) Lmax
  let Ξ₀ : ℝ := 3 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ)
  let P := (aff_m1Set M₁ ×ˢ Lset).filter
    (fun p : ℤ × ℤ => (M₃ : ℝ) * |(p.2 : ℝ) - ξ / (p.1 : ℝ)| ≤ T ^ η)
  let S := (Finset.Icc (Int.ceil (ξ - 2 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ)))
    (Int.floor (ξ + 2 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ)))).filter
    (fun s : ℤ => s ≠ 0 ∧ |(s : ℝ)| ≤ 7 * T ^ 7)
  have hmaps : ∀ p ∈ P, p.1 * p.2 ∈ S := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    have hm1 := hp.1.1
    rw [aff_m1Set, Finset.mem_filter] at hm1
    have hm1_le : |(p.1 : ℝ)| ≤ 2 * (M₁ : ℝ) := by exact_mod_cast hm1.2.2
    have hm1_ge : (M₁ : ℝ) ≤ |(p.1 : ℝ)| := by exact_mod_cast hm1.2.1
    have hm1_ne : (p.1 : ℝ) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hm1_ge; linarith
    have hdiff : |(p.1 * p.2 : ℝ) - ξ| ≤ 2 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ) := by
      have heq : (p.1 : ℝ) * (p.2 : ℝ) - ξ = (p.1 : ℝ) * ((p.2 : ℝ) - ξ / (p.1 : ℝ)) := by
        field_simp [hm1_ne]
      rw [heq, abs_mul]
      have h1 : |(p.2 : ℝ) - ξ / (p.1 : ℝ)| ≤ T ^ η / (M₃ : ℝ) :=
        (le_div_iff₀' hM3_pos).mpr hp.2
      calc |(p.1 : ℝ)| * |(p.2 : ℝ) - ξ / (p.1 : ℝ)|
          ≤ (2 * (M₁ : ℝ)) * (T ^ η / (M₃ : ℝ)) :=
            mul_le_mul hm1_le h1 (abs_nonneg _) (by positivity)
        _ = 2 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ) := by ring
    have hdiff_int : |((p.1 * p.2 : ℤ) : ℝ) - ξ| ≤ 2 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ) := by
      simpa [Int.cast_mul] using hdiff
    have hne : p.1 * p.2 ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero, zero_sub, abs_neg] at hdiff_int
      have hgt : Ξ₀ < |ξ| := hξ.1
      dsimp only [Ξ₀] at hgt
      let q : ℝ := T ^ η * (M₁ : ℝ) / (M₃ : ℝ)
      have h2q : 2 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ) = 2 * q := by dsimp only [q]; ring
      have h3q : 3 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ) = 3 * q := by dsimp only [q]; ring
      have hpos_q : 0 < q := by dsimp only [q]; positivity
      linarith
    have hle7 : |((p.1 * p.2 : ℤ) : ℝ)| ≤ 7 * T ^ 7 := by
      have htri := abs_add_le (((p.1 * p.2 : ℤ) : ℝ) - ξ) ξ
      have heq : ((p.1 * p.2 : ℤ) : ℝ) - ξ + ξ = ((p.1 * p.2 : ℤ) : ℝ) := by ring
      rw [heq] at htri
      have h23 : 2 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ) < (2 / 3 : ℝ) * |ξ| := by
        have hgt : Ξ₀ < |ξ| := hξ.1
        dsimp only [Ξ₀] at hgt
        let q : ℝ := T ^ η * (M₁ : ℝ) / (M₃ : ℝ)
        have h2q : 2 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ) = 2 * q := by dsimp only [q]; ring
        have h3q : 3 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ) = 3 * q := by dsimp only [q]; ring
        linarith
      have hξ4 : |ξ| ≤ 4 * T ^ 7 := hξ.2
      have hT7_nonneg : 0 ≤ T ^ 7 := by positivity
      linarith
    dsimp only [S]
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩, hne, hle7⟩
    · linarith [(abs_le.mp hdiff_int).1]
    · linarith [(abs_le.mp hdiff_int).2]
  have hfiber : ∀ s ∈ S,
      ((P.filter (fun p => p.1 * p.2 = s)).card : ℝ) ≤ 14 * C_div * T ^ η := by
    intro s hs
    rw [Finset.mem_filter] at hs
    have hs_ne : s ≠ 0 := hs.2.1
    have hs_pos : 1 ≤ s.natAbs := Int.natAbs_pos.mpr hs_ne
    let φ : ℤ × ℤ → Bool × ℕ := fun p => (decide (p.1 < 0), p.1.natAbs)
    have hφ_inj : Set.InjOn φ (P.filter (fun p => p.1 * p.2 = s) : Set (ℤ × ℤ)) := by
      intro p hp q hq heq
      rw [Finset.mem_coe, Finset.mem_filter] at hp hq
      have h1 : decide (p.1 < 0) = decide (q.1 < 0) := congrArg Prod.fst heq
      have h2 : p.1.natAbs = q.1.natAbs := congrArg Prod.snd heq
      have hp1_eq : p.1 = q.1 := by
        by_cases hneg : p.1 < 0
        · have hqneg : q.1 < 0 := by simpa [hneg] using h1.symm
          omega
        · have hqnonneg : ¬(q.1 < 0) := by simpa [hneg] using h1.symm
          omega
      have hp1_ne : p.1 ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hp; exact hs_ne hp.2.symm
      have hp2_eq : p.2 = q.2 := by
        have hmul : p.1 * p.2 = p.1 * q.2 := by rw [hp.2, ← hq.2, hp1_eq]
        exact mul_left_cancel₀ hp1_ne hmul
      exact Prod.ext hp1_eq hp2_eq
    have hφ_maps : (P.filter (fun p => p.1 * p.2 = s)).image φ ⊆
        (Finset.univ : Finset Bool) ×ˢ Nat.divisors s.natAbs := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_product]
      refine ⟨Finset.mem_univ _, Nat.mem_divisors.mpr ⟨?_, by omega⟩⟩
      exact ⟨p.2.natAbs, by rw [← Int.natAbs_mul, hp.2]⟩
    have hcard_nat : (P.filter (fun p => p.1 * p.2 = s)).card ≤ 2 * (Nat.divisors s.natAbs).card := by
      calc (P.filter (fun p => p.1 * p.2 = s)).card
          = ((P.filter (fun p => p.1 * p.2 = s)).image φ).card :=
            (Finset.card_image_of_injOn hφ_inj).symm
        _ ≤ ((Finset.univ : Finset Bool) ×ˢ Nat.divisors s.natAbs).card :=
            Finset.card_le_card hφ_maps
        _ = 2 * (Nat.divisors s.natAbs).card := by simp [Finset.card_product]
    have hdiv := hCdiv s.natAbs hs_pos
    have hs_le : (s.natAbs : ℝ) ≤ 7 * T ^ 7 := by
      have : (s.natAbs : ℝ) = |(s : ℝ)| := by
        rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs]
      rw [this]; exact hs.2.2
    have hpow : (s.natAbs : ℝ) ^ (η / 7) ≤ 7 * T ^ η := by
      calc (s.natAbs : ℝ) ^ (η / 7)
          ≤ (7 * T ^ 7) ^ (η / 7) := Real.rpow_le_rpow (Nat.cast_nonneg _) hs_le (by linarith)
        _ = 7 ^ (η / 7) * (T ^ 7) ^ (η / 7) := Real.mul_rpow (by positivity) (by positivity)
        _ = 7 ^ (η / 7) * T ^ η := by
            rw [← Real.rpow_natCast T 7, ← Real.rpow_mul hTpos.le]
            congr 2; ring
        _ ≤ 7 * T ^ η := by
            have h7 : (7 : ℝ) ^ (η / 7) ≤ 7 := by
              have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 7)
                (show η / 7 ≤ 1 by linarith)
              simpa using this
            exact mul_le_mul_of_nonneg_right h7 (by positivity)
    calc ((P.filter (fun p => p.1 * p.2 = s)).card : ℝ)
        ≤ 2 * ((Nat.divisors s.natAbs).card : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ 2 * (C_div * (s.natAbs : ℝ) ^ (η / 7)) := by linarith
      _ ≤ 2 * (C_div * (7 * T ^ η)) := by gcongr
      _ = 14 * C_div * T ^ η := by ring
  have hS_card : (S.card : ℝ) ≤ 5 * T ^ η * (1 + (M₁ : ℝ) / (M₃ : ℝ)) := by
    have h1 : (S.card : ℝ) ≤
        ((ξ + 2 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ)) - (ξ - 2 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ))) + 1 := by
      refine aff_card_int_in_interval _ _ (by
        have : 0 ≤ 2 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ) := by positivity
        linarith) S fun s hs => ?_
      rw [Finset.mem_filter, Finset.mem_Icc] at hs
      exact ⟨(Int.le_ceil _).trans (by exact_mod_cast hs.1.1),
        (by exact_mod_cast hs.1.2 : (s : ℝ) ≤ _).trans (Int.floor_le _)⟩
    have h2 : ((ξ + 2 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ)) -
        (ξ - 2 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ))) + 1 =
        4 * T ^ η * ((M₁ : ℝ) / (M₃ : ℝ)) + 1 := by ring
    rw [h2] at h1
    have h3 : 4 * T ^ η * ((M₁ : ℝ) / (M₃ : ℝ)) + 1 ≤
        5 * T ^ η * (1 + (M₁ : ℝ) / (M₃ : ℝ)) := by
      have hpos : 0 ≤ T ^ η * ((M₁ : ℝ) / (M₃ : ℝ)) := by positivity
      linarith
    exact h1.trans h3
  have hP_card : (P.card : ℝ) ≤ 70 * C_div * T ^ (2 * η) * (1 + (M₁ : ℝ) / (M₃ : ℝ)) := by
    have hfib_sum : P.card = ∑ s ∈ S, (P.filter (fun p => p.1 * p.2 = s)).card :=
      Finset.card_eq_sum_card_fiberwise hmaps
    have hT2 : T ^ η * T ^ η = T ^ (2 * η) := by rw [← Real.rpow_add hTpos]; ring_nf
    calc (P.card : ℝ)
        = ∑ s ∈ S, ((P.filter (fun p => p.1 * p.2 = s)).card : ℝ) := by
          rw [hfib_sum, Nat.cast_sum]
      _ ≤ ∑ _s ∈ S, (14 * C_div * T ^ η) := Finset.sum_le_sum hfiber
      _ = (S.card : ℝ) * (14 * C_div * T ^ η) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (5 * T ^ η * (1 + (M₁ : ℝ) / (M₃ : ℝ))) * (14 * C_div * T ^ η) :=
          mul_le_mul_of_nonneg_right hS_card (by positivity)
      _ = 70 * C_div * (T ^ η * T ^ η) * (1 + (M₁ : ℝ) / (M₃ : ℝ)) := by ring
      _ = 70 * C_div * T ^ (2 * η) * (1 + (M₁ : ℝ) / (M₃ : ℝ)) := by rw [hT2]
  have hNear_eq : aff_Near M₁ M₂ M₃ T η f ξ =
      ∑ p ∈ P, ((M₃ : ℝ) : ℂ) * gmFourier (fun y => (aff_psi1 y : ℂ))
        ((M₃ : ℝ) * ((p.2 : ℝ) - ξ / (p.1 : ℝ))) * aff_S M₂ f p.1 ξ := by
    unfold aff_Near
    rw [← Finset.sum_product', Finset.sum_filter]
  have hcs_norm : ‖aff_Near M₁ M₂ M₃ T η f ξ‖ ^ 2 ≤
      (P.card : ℝ) * ∑ p ∈ P, ((M₃ : ℝ) * aff_I1 * ‖aff_S M₂ f p.1 ξ‖) ^ 2 := by
    have h1 : ‖aff_Near M₁ M₂ M₃ T η f ξ‖ ≤ ∑ p ∈ P, (M₃ : ℝ) * aff_I1 * ‖aff_S M₂ f p.1 ξ‖ := by
      rw [hNear_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM3_pos]
      have hpsi := aff_norm_fourier_psi1_le ((M₃ : ℝ) * ((p.2 : ℝ) - ξ / (p.1 : ℝ)))
      have h12 : (M₃ : ℝ) * ‖gmFourier (fun y => (aff_psi1 y : ℂ))
          ((M₃ : ℝ) * ((p.2 : ℝ) - ξ / (p.1 : ℝ)))‖ ≤ (M₃ : ℝ) * aff_I1 :=
        mul_le_mul_of_nonneg_left hpsi hM3_pos.le
      exact mul_le_mul_of_nonneg_right h12 (norm_nonneg _)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact hsq.trans (sq_sum_le_card_mul_sum_sq (s := P)
      (f := fun p => (M₃ : ℝ) * aff_I1 * ‖aff_S M₂ f p.1 ξ‖))
  have hsum_P_eq : ∑ p ∈ P, ((M₃ : ℝ) * aff_I1 * ‖aff_S M₂ f p.1 ξ‖) ^ 2 =
      (M₃ : ℝ) ^ 2 * aff_I1 ^ 2 *
        ∑ m₁ ∈ aff_m1Set M₁, ∑ ℓ ∈ Lset,
          if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then ‖aff_S M₂ f m₁ ξ‖ ^ 2 else 0 := by
    have h1 : ∑ p ∈ P, ((M₃ : ℝ) * aff_I1 * ‖aff_S M₂ f p.1 ξ‖) ^ 2 =
        (M₃ : ℝ) ^ 2 * aff_I1 ^ 2 * ∑ p ∈ P, ‖aff_S M₂ f p.1 ξ‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    rw [h1]
    congr 1
    dsimp only [P]
    rw [Finset.sum_filter, Finset.sum_product]
  have hsum_nonneg : 0 ≤ ∑ m₁ ∈ aff_m1Set M₁, ∑ ℓ ∈ Lset,
      if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then ‖aff_S M₂ f m₁ ξ‖ ^ 2 else 0 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  calc ‖aff_Near M₁ M₂ M₃ T η f ξ‖ ^ 2
      ≤ (70 * C_div * T ^ (2 * η) * (1 + (M₁ : ℝ) / (M₃ : ℝ))) *
          ((M₃ : ℝ) ^ 2 * aff_I1 ^ 2 *
            ∑ m₁ ∈ aff_m1Set M₁, ∑ ℓ ∈ Lset,
              if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then ‖aff_S M₂ f m₁ ξ‖ ^ 2 else 0) := by
        rw [← hsum_P_eq]
        refine hcs_norm.trans (mul_le_mul_of_nonneg_right hP_card ?_)
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ = (70 * aff_I1 ^ 2 * C_div) * T ^ (2 * η) * ((M₃ : ℝ) * ((M₁ : ℝ) + (M₃ : ℝ))) *
          ∑ m₁ ∈ aff_m1Set M₁, ∑ ℓ ∈ Lset,
            if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then ‖aff_S M₂ f m₁ ξ‖ ^ 2 else 0 := by
        field_simp [hM3_pos.ne']; ring
    _ ≤ (280 * aff_I1 ^ 2 * C_div) * T ^ (2 * η) * ((M₃ : ℝ) * ((M₁ : ℝ) + (M₃ : ℝ))) *
          ∑ m₁ ∈ aff_m1Set M₁, ∑ ℓ ∈ Lset,
            if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then ‖aff_S M₂ f m₁ ξ‖ ^ 2 else 0 := by
        have hcoef : 70 * aff_I1 ^ 2 * C_div ≤ 280 * aff_I1 ^ 2 * C_div := by
          have := aff_I1_pos; nlinarith [sq_nonneg aff_I1]
        gcongr

lemma aff_region_II_cov {T R η : ℝ} {K : ℕ → ℝ → ℝ} {M₁ M₂ M₃ : ℕ} {f : ℝ → ℝ}
    (hM₁ : 1 ≤ M₁) (hM₃ : 1 ≤ M₃) (hf : aff_Good T R K f)
    {m₁ : ℤ} (hm₁ : m₁ ∈ aff_m1Set M₁) (ℓ : ℤ) :
    let Ξ₀ : ℝ := 3 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ)
    let RII : Set ℝ := {ξ : ℝ | Ξ₀ < |ξ| ∧ |ξ| ≤ 4 * T ^ 7}
    ∫ ξ in RII, (if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then ‖aff_S M₂ f m₁ ξ‖ ^ 2 else 0) ≤
      (1 / ((M₁ : ℝ) * (M₃ : ℝ))) * ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 := by
  intro Ξ₀ RII
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hM3_pos : (0 : ℝ) < (M₃ : ℝ) := by exact_mod_cast (by omega : 0 < M₃)
  have hRII_meas : MeasurableSet RII :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hRII_sub : RII ⊆ Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7) := fun _ hξ => abs_le.mp hξ.2
  have hD_meas : MeasurableSet (aff_Dset M₃ T η ℓ) :=
    (measurableSet_le continuous_abs.measurable measurable_const).inter
      (measurableSet_lt measurable_const
        (continuous_abs.comp (continuous_const.add (continuous_id.div_const _))).measurable)
  have hD_sub : aff_Dset M₃ T η ℓ ⊆ Set.Icc (-(T ^ η)) (T ^ η) := fun _ hτ => abs_le.mp hτ.1
  have hcont_F : Continuous (gmFourier (fun u => (f u : ℂ))) := by
    unfold gmFourier
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (aff_Good_integrable_complex hf)
  have hS_cont : Continuous (aff_S M₂ f m₁) := by
    unfold aff_S
    exact aff_continuous_finset_sum_complex (Finset.Icc M₂ (2 * M₂))
      (fun m₂ ξ => (((m₂ : ℝ) / |(m₁ : ℝ)| : ℝ) : ℂ) *
        gmFourier (fun u => (f u : ℂ)) (((m₂ : ℝ) / (m₁ : ℝ)) * ξ))
      (fun m₂ _ => continuous_const.mul (hcont_F.comp (continuous_const.mul continuous_id)))
  have hhm1 := hm₁
  rw [aff_m1Set, Finset.mem_filter] at hhm1
  have hm1_ge : (M₁ : ℝ) ≤ |(m₁ : ℝ)| := by exact_mod_cast hhm1.2.1
  have hm1_le : |(m₁ : ℝ)| ≤ 2 * (M₁ : ℝ) := by exact_mod_cast hhm1.2.2
  have hm1_pos : 0 < |(m₁ : ℝ)| := by linarith
  have hm1_ne : (m₁ : ℝ) ≠ 0 := abs_pos.mp hm1_pos
  let E := RII ∩ {ξ : ℝ | (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η}
  have hE_meas : MeasurableSet E :=
    hRII_meas.inter (measurableSet_le (measurable_const.mul (continuous_abs.comp
      (continuous_const.sub (continuous_id.div_const _))).measurable) measurable_const)
  have hrew1 : (∫ ξ in RII,
      if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then ‖aff_S M₂ f m₁ ξ‖ ^ 2 else 0) =
      ∫ ξ : ℝ, E.indicator (fun ξ => ‖aff_S M₂ f m₁ ξ‖ ^ 2) ξ := by
    rw [← integral_indicator hRII_meas]
    congr 1 with ξ
    by_cases h1 : ξ ∈ RII <;> by_cases h2 : (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η <;>
      simp [E, Set.indicator, h1, h2]
  rw [hrew1]
  have ha_ne : ((m₁ : ℝ) / (M₃ : ℝ)) ≠ 0 := div_ne_zero hm1_ne hM3_pos.ne'
  have haff := aff_integral_comp_affine
    (f := E.indicator (fun ξ => ‖aff_S M₂ f m₁ ξ‖ ^ 2))
    (a := (m₁ : ℝ) / (M₃ : ℝ)) (b := (ℓ : ℝ) * (m₁ : ℝ)) (c := 1) ha_ne zero_lt_one
  have hscale : (∫ ξ : ℝ, E.indicator (fun ξ => ‖aff_S M₂ f m₁ ξ‖ ^ 2) ξ) =
      (|(m₁ : ℝ)| / (M₃ : ℝ)) *
        ∫ τ : ℝ, E.indicator (fun ξ => ‖aff_S M₂ f m₁ ξ‖ ^ 2)
          ((ℓ : ℝ) * (m₁ : ℝ) + ((m₁ : ℝ) / (M₃ : ℝ)) * τ) := by
    have habs_a : |(m₁ : ℝ) / (M₃ : ℝ)| = |(m₁ : ℝ)| / (M₃ : ℝ) := by
      rw [abs_div, abs_of_pos hM3_pos]
    have hcomm : (fun τ : ℝ => E.indicator (fun ξ => ‖aff_S M₂ f m₁ ξ‖ ^ 2)
          (((m₁ : ℝ) / (M₃ : ℝ) * τ + (ℓ : ℝ) * (m₁ : ℝ)) / 1)) =
        (fun τ : ℝ => E.indicator (fun ξ => ‖aff_S M₂ f m₁ ξ‖ ^ 2)
          ((ℓ : ℝ) * (m₁ : ℝ) + ((m₁ : ℝ) / (M₃ : ℝ)) * τ)) := by
      ext τ; congr 1; ring
    rw [hcomm, habs_a] at haff
    have hmul := congrArg (fun x => (|(m₁ : ℝ)| / (M₃ : ℝ)) * x) haff
    have hcancel : (|(m₁ : ℝ)| / (M₃ : ℝ)) * (1 / (|(m₁ : ℝ)| / (M₃ : ℝ))) = 1 := by
      field_simp [hm1_pos.ne', hM3_pos.ne']
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul.symm
  rw [hscale]
  have hpt_cov : ∀ τ : ℝ,
      E.indicator (fun ξ => ‖aff_S M₂ f m₁ ξ‖ ^ 2)
        ((ℓ : ℝ) * (m₁ : ℝ) + ((m₁ : ℝ) / (M₃ : ℝ)) * τ) ≤
      (aff_Dset M₃ T η ℓ).indicator (fun τ => (|(m₁ : ℝ)|⁻¹) ^ 2 * ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2) τ := by
    intro τ
    by_cases hmem : (ℓ : ℝ) * (m₁ : ℝ) + ((m₁ : ℝ) / (M₃ : ℝ)) * τ ∈ E
    · have hτ_mem : τ ∈ aff_Dset M₃ T η ℓ := by
        have h1 : (M₃ : ℝ) * |(ℓ : ℝ) - ((ℓ : ℝ) * (m₁ : ℝ) + ((m₁ : ℝ) / (M₃ : ℝ)) * τ) / (m₁ : ℝ)| ≤
            T ^ η := hmem.2
        have hsimp : (ℓ : ℝ) - ((ℓ : ℝ) * (m₁ : ℝ) + ((m₁ : ℝ) / (M₃ : ℝ)) * τ) / (m₁ : ℝ) =
            -(τ / (M₃ : ℝ)) := by field_simp [hm1_ne, hM3_pos.ne']; ring
        rw [hsimp, abs_neg, abs_div, abs_of_pos hM3_pos, mul_div_cancel₀ _ hM3_pos.ne'] at h1
        have h2 : Ξ₀ < |(ℓ : ℝ) * (m₁ : ℝ) + ((m₁ : ℝ) / (M₃ : ℝ)) * τ| := hmem.1.1
        have hfac : (ℓ : ℝ) * (m₁ : ℝ) + ((m₁ : ℝ) / (M₃ : ℝ)) * τ =
            (m₁ : ℝ) * ((ℓ : ℝ) + τ / (M₃ : ℝ)) := by ring
        rw [hfac, abs_mul] at h2
        refine ⟨h1, ?_⟩
        have hmul_le : |(m₁ : ℝ)| * |(ℓ : ℝ) + τ / (M₃ : ℝ)| ≤
            (2 * (M₁ : ℝ)) * |(ℓ : ℝ) + τ / (M₃ : ℝ)| :=
          mul_le_mul_of_nonneg_right hm1_le (abs_nonneg _)
        dsimp only [Ξ₀] at h2
        have : 3 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ) < (2 * (M₁ : ℝ)) * |(ℓ : ℝ) + τ / (M₃ : ℝ)| :=
          h2.trans_le hmul_le
        have hpos2M : 0 < 2 * (M₁ : ℝ) := by positivity
        have hdiv := (div_lt_iff₀' hpos2M).mpr this
        have hrew : (3 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ)) / (2 * (M₁ : ℝ)) =
            (3 / 2 : ℝ) * T ^ η / (M₃ : ℝ) := by field_simp [hM1_pos.ne', hM3_pos.ne']
        rwa [hrew] at hdiv
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hτ_mem,
        aff_S_comp_affine ℓ τ hm1_ne, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (abs_nonneg _))]
    · rw [Set.indicator_of_notMem hmem]
      exact Set.indicator_nonneg (fun _ _ => by positivity) _
  have hint_rhs : Integrable
      ((aff_Dset M₃ T η ℓ).indicator (fun τ => (|(m₁ : ℝ)|⁻¹) ^ 2 * ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2)) volume := by
    rw [integrable_indicator_iff hD_meas]
    exact ((((aff_Tsum_continuous M₂ M₃ ℓ hf).norm.pow 2).const_mul _).continuousOn.integrableOn_Icc).mono_set
      hD_sub
  have hint_lhs : Integrable (fun τ : ℝ =>
      E.indicator (fun ξ => ‖aff_S M₂ f m₁ ξ‖ ^ 2)
        ((ℓ : ℝ) * (m₁ : ℝ) + ((m₁ : ℝ) / (M₃ : ℝ)) * τ)) volume := by
    have hint_E : Integrable (E.indicator (fun ξ => ‖aff_S M₂ f m₁ ξ‖ ^ 2)) volume := by
      rw [integrable_indicator_iff hE_meas]
      exact ((hS_cont.norm.pow 2).continuousOn.integrableOn_Icc).mono_set
        (Set.inter_subset_left.trans hRII_sub)
    have heq : (fun τ : ℝ => E.indicator (fun ξ => ‖aff_S M₂ f m₁ ξ‖ ^ 2)
          ((ℓ : ℝ) * (m₁ : ℝ) + ((m₁ : ℝ) / (M₃ : ℝ)) * τ)) =
        (fun τ : ℝ => E.indicator (fun ξ => ‖aff_S M₂ f m₁ ξ‖ ^ 2)
          (((m₁ : ℝ) / (M₃ : ℝ)) * τ + (ℓ : ℝ) * (m₁ : ℝ))) := by
      ext τ; congr 1; ring
    rw [heq]
    exact (hint_E.comp_add_right _).comp_mul_left' ha_ne
  calc (|(m₁ : ℝ)| / (M₃ : ℝ)) *
          ∫ τ : ℝ, E.indicator (fun ξ => ‖aff_S M₂ f m₁ ξ‖ ^ 2)
            ((ℓ : ℝ) * (m₁ : ℝ) + ((m₁ : ℝ) / (M₃ : ℝ)) * τ)
      ≤ (|(m₁ : ℝ)| / (M₃ : ℝ)) *
          ∫ τ : ℝ, (aff_Dset M₃ T η ℓ).indicator
            (fun τ => (|(m₁ : ℝ)|⁻¹) ^ 2 * ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2) τ :=
        mul_le_mul_of_nonneg_left (integral_mono hint_lhs hint_rhs hpt_cov) (by positivity)
    _ = (|(m₁ : ℝ)| / (M₃ : ℝ)) *
          ((|(m₁ : ℝ)|⁻¹) ^ 2 * ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2) := by
        rw [integral_indicator hD_meas, integral_const_mul]
    _ = (1 / (|(m₁ : ℝ)| * (M₃ : ℝ))) * ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 := by
        field_simp [hm1_pos.ne', hM3_pos.ne']
    _ ≤ (1 / ((M₁ : ℝ) * (M₃ : ℝ))) * ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun _ => sq_nonneg _)
        exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hm1_ge hM3_pos.le)

lemma aff_region_II_large_bound {T R η : ℝ} {K : ℕ → ℝ → ℝ} {M₂ M₃ : ℕ} {f : ℝ → ℝ}
    (hK : ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → 0 < K j ε)
    (hT : 2 ≤ T) (hη : 0 < η) (hη_le : η ≤ 1 / 100)
    (hM₂ : 1 ≤ M₂) (hM₃ : 1 ≤ M₃) (hf : aff_Good T R K f) (hI1 : ∫ u : ℝ, f u = 1) :
    let j_tail : ℕ := Nat.ceil (40 / η) + 2
    let Lmax : ℤ := Nat.ceil (5 * T ^ 7)
    let L₂ : ℝ := 2 * T ^ (1 + η) / (M₂ : ℝ)
    ∑ ℓ ∈ (Finset.Icc (-Lmax) Lmax).filter (fun ℓ : ℤ => L₂ < |(ℓ : ℝ)|),
        ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 ≤
      416 * (K j_tail 1) ^ 2 * (M₂ : ℝ) ^ 4 * T ^ (-2 : ℝ) := by
  intro j_tail Lmax L₂
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hM2_pos : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast (by omega : 0 < M₂)
  have hM3_pos : (0 : ℝ) < (M₃ : ℝ) := by exact_mod_cast (by omega : 0 < M₃)
  have hL2_pos : 0 < L₂ := by positivity
  let Lset := Finset.Icc (-Lmax) Lmax
  let Llarge := Lset.filter (fun ℓ : ℤ => L₂ < |(ℓ : ℝ)|)
  have hD_meas : ∀ ℓ : ℤ, MeasurableSet (aff_Dset M₃ T η ℓ) := fun ℓ =>
    (measurableSet_le continuous_abs.measurable measurable_const).inter
      (measurableSet_lt measurable_const
        (continuous_abs.comp (continuous_const.add (continuous_id.div_const _))).measurable)
  have hD_sub : ∀ ℓ : ℤ, aff_Dset M₃ T η ℓ ⊆ Set.Icc (-(T ^ η)) (T ^ η) := fun _ _ hτ => abs_le.mp hτ.1
  have hpt_large : ∀ ℓ ∈ Llarge, ∀ τ ∈ aff_Dset M₃ T η ℓ,
      ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 ≤ 16 * (K j_tail 1) ^ 2 * (M₂ : ℝ) ^ 4 * T ^ (-74 : ℝ) := by
    intro ℓ hℓ τ hτ
    rw [Finset.mem_filter] at hℓ
    have hτ1 : |τ| ≤ T ^ η := hτ.1
    have hτ2 : (3 / 2 : ℝ) * T ^ η / (M₃ : ℝ) < |(ℓ : ℝ) + τ / (M₃ : ℝ)| := hτ.2
    have hratio_ℓ : (3 / 5 : ℝ) * |(ℓ : ℝ)| < |(ℓ : ℝ) + τ / (M₃ : ℝ)| := by
      have htri := abs_add_le ((ℓ : ℝ) + τ / (M₃ : ℝ)) (-(τ / (M₃ : ℝ)))
      have heq : (ℓ : ℝ) + τ / (M₃ : ℝ) + -(τ / (M₃ : ℝ)) = (ℓ : ℝ) := by ring
      rw [heq, abs_neg, abs_div, abs_of_pos hM3_pos] at htri
      have h1 : |τ| / (M₃ : ℝ) ≤ T ^ η / (M₃ : ℝ) :=
        div_le_div_of_nonneg_right hτ1 hM3_pos.le
      have h32 : (3 / 2 : ℝ) * T ^ η / (M₃ : ℝ) = (3 / 2 : ℝ) * (T ^ η / (M₃ : ℝ)) := by ring
      linarith
    have hnorm : ‖aff_Tsum M₂ M₃ f ℓ τ‖ ≤ 4 * K j_tail 1 * (M₂ : ℝ) ^ 2 * T ^ (-37 : ℝ) := by
      unfold aff_Tsum
      calc ‖∑ m₂ ∈ Finset.Icc M₂ (2 * M₂), _‖
          ≤ ∑ m₂ ∈ Finset.Icc M₂ (2 * M₂),
              ‖((m₂ : ℝ) : ℂ) * gmFourier (fun u => (f u : ℂ))
                ((ℓ : ℝ) * (m₂ : ℝ) + ((m₂ : ℝ) / (M₃ : ℝ)) * τ)‖ := norm_sum_le _ _
        _ ≤ ∑ _m₂ ∈ Finset.Icc M₂ (2 * M₂), (2 * (M₂ : ℝ) * (K j_tail 1 * T ^ (-37 : ℝ))) := by
            refine Finset.sum_le_sum fun m₂ hm₂ => ?_
            rw [Finset.mem_Icc] at hm₂
            have hm2_ge : (M₂ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hm₂.1
            have hm2_le : (m₂ : ℝ) ≤ 2 * (M₂ : ℝ) := by exact_mod_cast hm₂.2
            have harg_eq : (ℓ : ℝ) * (m₂ : ℝ) + ((m₂ : ℝ) / (M₃ : ℝ)) * τ =
                (m₂ : ℝ) * ((ℓ : ℝ) + τ / (M₃ : ℝ)) := by ring
            have harg_gt : T ^ (1 + η) < |(ℓ : ℝ) * (m₂ : ℝ) + ((m₂ : ℝ) / (M₃ : ℝ)) * τ| := by
              rw [harg_eq, abs_mul, abs_of_nonneg (Nat.cast_nonneg m₂)]
              have h1 : (M₂ : ℝ) * ((3 / 5 : ℝ) * |(ℓ : ℝ)|) < (m₂ : ℝ) * |(ℓ : ℝ) + τ / (M₃ : ℝ)| := by
                have hpos_ℓ : 0 < (3 / 5 : ℝ) * |(ℓ : ℝ)| := by linarith [hℓ.2]
                calc (M₂ : ℝ) * ((3 / 5 : ℝ) * |(ℓ : ℝ)|)
                    ≤ (m₂ : ℝ) * ((3 / 5 : ℝ) * |(ℓ : ℝ)|) :=
                      mul_le_mul_of_nonneg_right hm2_ge hpos_ℓ.le
                  _ < (m₂ : ℝ) * |(ℓ : ℝ) + τ / (M₃ : ℝ)| :=
                      mul_lt_mul_of_pos_left hratio_ℓ (by linarith)
              have h2 : (6 / 5 : ℝ) * T ^ (1 + η) < (M₂ : ℝ) * ((3 / 5 : ℝ) * |(ℓ : ℝ)|) := by
                have hmul := mul_lt_mul_of_pos_left hℓ.2 (by positivity : 0 < (M₂ : ℝ) * (3 / 5))
                dsimp only [L₂] at hmul
                have hsimp : (M₂ : ℝ) * (3 / 5) * (2 * T ^ (1 + η) / (M₂ : ℝ)) =
                    (6 / 5 : ℝ) * T ^ (1 + η) := by field_simp [hM2_pos.ne']; ring
                linarith
              have hposT : 0 < T ^ (1 + η) := by positivity
              linarith
            have harg_ne : (ℓ : ℝ) * (m₂ : ℝ) + ((m₂ : ℝ) / (M₃ : ℝ)) * τ ≠ 0 :=
              abs_pos.mp (by linarith [show 0 < T ^ (1 + η) by positivity])
            have hF := hf.2.2.2 j_tail 1 zero_lt_one _ harg_ne
            rw [Real.rpow_one, hI1, mul_one] at hF
            have hrat : T / |(ℓ : ℝ) * (m₂ : ℝ) + ((m₂ : ℝ) / (M₃ : ℝ)) * τ| ≤ T ^ (-η) := by
              have h1 : T / |(ℓ : ℝ) * (m₂ : ℝ) + ((m₂ : ℝ) / (M₃ : ℝ)) * τ| ≤ T / T ^ (1 + η) :=
                div_le_div_of_nonneg_left hTpos.le (by positivity) harg_gt.le
              refine h1.trans_eq ?_
              rw [Real.rpow_add hTpos, Real.rpow_one, Real.rpow_neg hTpos.le]
              field_simp [hTpos.ne', (by positivity : (0 : ℝ) < T ^ η).ne']
            have hF_bd : ‖gmFourier (fun u => (f u : ℂ))
                ((ℓ : ℝ) * (m₂ : ℝ) + ((m₂ : ℝ) / (M₃ : ℝ)) * τ)‖ ≤
                K j_tail 1 * T ^ (-37 : ℝ) := by
              have hpow : (T / |(ℓ : ℝ) * (m₂ : ℝ) + ((m₂ : ℝ) / (M₃ : ℝ)) * τ|) ^ j_tail ≤
                  (T ^ (-η)) ^ j_tail :=
                pow_le_pow_left₀ (by positivity) hrat j_tail
              have hKpos := hK j_tail 1 zero_lt_one
              calc ‖gmFourier (fun u => (f u : ℂ))
                    ((ℓ : ℝ) * (m₂ : ℝ) + ((m₂ : ℝ) / (M₃ : ℝ)) * τ)‖
                  ≤ K j_tail 1 * T * (T ^ (-η)) ^ j_tail * T ^ 2 := by
                    exact hF.trans (by gcongr)
                _ = K j_tail 1 * T ^ (3 + (-η) * (j_tail : ℝ)) := by
                    rw [← Real.rpow_natCast (T ^ (-η)) j_tail, ← Real.rpow_mul hTpos.le]
                    have hT3 : K j_tail 1 * T * T ^ ((-η) * (j_tail : ℝ)) * T ^ 2 =
                        K j_tail 1 * (T ^ (3 : ℝ) * T ^ ((-η) * (j_tail : ℝ))) := by
                      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
                    rw [hT3, ← Real.rpow_add hTpos]
                _ ≤ K j_tail 1 * T ^ (-37 : ℝ) := by
                    refine mul_le_mul_of_nonneg_left ?_ hKpos.le
                    refine Real.rpow_le_rpow_of_exponent_le hT1 ?_
                    have hceil : 40 / η ≤ (Nat.ceil (40 / η) : ℝ) := Nat.le_ceil _
                    have hj_ge : 40 / η ≤ (j_tail : ℝ) := by
                      dsimp only [j_tail]; push_cast; linarith
                    have hmul := mul_le_mul_of_nonneg_left hj_ge hη.le
                    rw [mul_div_cancel₀ 40 hη.ne'] at hmul
                    linarith
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            have hKpos := hK j_tail 1 zero_lt_one
            exact mul_le_mul hm2_le hF_bd (norm_nonneg _) (by positivity)
        _ = ((Finset.Icc M₂ (2 * M₂)).card : ℝ) * (2 * (M₂ : ℝ) * (K j_tail 1 * T ^ (-37 : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (M₂ : ℝ)) * (2 * (M₂ : ℝ) * (K j_tail 1 * T ^ (-37 : ℝ))) := by
            have := hK j_tail 1 zero_lt_one
            exact mul_le_mul_of_nonneg_right (aff_Icc_M2_card_le M₂ hM₂) (by positivity)
        _ = 4 * K j_tail 1 * (M₂ : ℝ) ^ 2 * T ^ (-37 : ℝ) := by ring
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    refine hsq.trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (T ^ (-37 : ℝ)) 2, ← Real.rpow_mul hTpos.le,
      show (-37 : ℝ) * ((2 : ℕ) : ℝ) = (-74 : ℝ) by norm_num]
    ring
  have hLcard : (Llarge.card : ℝ) ≤ 13 * T ^ 7 := by
    have h1 : (Llarge.card : ℝ) ≤ (Lset.card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have h2 : (Lset.card : ℝ) ≤ 13 * T ^ 7 := by
      dsimp only [Lset, Lmax]
      rw [Int.card_Icc]
      have htoNat : ((Nat.ceil (5 * T ^ 7) : ℤ) + 1 - -(Nat.ceil (5 * T ^ 7) : ℤ)).toNat =
          2 * Nat.ceil (5 * T ^ 7) + 1 := by omega
      rw [htoNat]
      have hlt : (Nat.ceil (5 * T ^ 7) : ℝ) < 5 * T ^ 7 + 1 := Nat.ceil_lt_add_one (by positivity)
      have hT7 : (1 : ℝ) ≤ T ^ 7 := one_le_pow₀ hT1
      push_cast
      linarith
    exact h1.trans h2
  have hvol_D : ∀ ℓ : ℤ, volume.real (aff_Dset M₃ T η ℓ) ≤ 2 * T ^ η := by
    intro ℓ
    have hle : volume (aff_Dset M₃ T η ℓ) ≤ volume (Set.Icc (-(T ^ η)) (T ^ η)) :=
      measure_mono (hD_sub ℓ)
    rw [Measure.real_def]
    calc (volume (aff_Dset M₃ T η ℓ)).toReal
        ≤ (volume (Set.Icc (-(T ^ η)) (T ^ η))).toReal :=
          ENNReal.toReal_mono (by simp [Real.volume_Icc]) hle
      _ = 2 * T ^ η := by
          rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith [show 0 < T ^ η by positivity])]
          ring
  have heach : ∀ ℓ ∈ Llarge,
      ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 ≤
        (2 * T ^ η) * (16 * (K j_tail 1) ^ 2 * (M₂ : ℝ) ^ 4 * T ^ (-74 : ℝ)) := by
    intro ℓ hℓ
    have hint_T : IntegrableOn (fun τ => ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2) (aff_Dset M₃ T η ℓ) volume :=
      (((aff_Tsum_continuous M₂ M₃ ℓ hf).norm.pow 2).continuousOn.integrableOn_Icc).mono_set (hD_sub ℓ)
    have hfin : volume (aff_Dset M₃ T η ℓ) ≠ ⊤ :=
      ((measure_mono (hD_sub ℓ)).trans_lt (by simp [Real.volume_Icc])).ne
    calc ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2
        ≤ ∫ _τ in aff_Dset M₃ T η ℓ, (16 * (K j_tail 1) ^ 2 * (M₂ : ℝ) ^ 4 * T ^ (-74 : ℝ)) :=
          setIntegral_mono_on hint_T (integrableOn_const hfin) (hD_meas ℓ) (hpt_large ℓ hℓ)
      _ = volume.real (aff_Dset M₃ T η ℓ) * (16 * (K j_tail 1) ^ 2 * (M₂ : ℝ) ^ 4 * T ^ (-74 : ℝ)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ (2 * T ^ η) * (16 * (K j_tail 1) ^ 2 * (M₂ : ℝ) ^ 4 * T ^ (-74 : ℝ)) := by
          have := hK j_tail 1 zero_lt_one
          exact mul_le_mul_of_nonneg_right (hvol_D ℓ) (by positivity)
  have hTexp : T ^ 7 * T ^ η * T ^ (-74 : ℝ) ≤ T ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast T 7, ← Real.rpow_add hTpos, ← Real.rpow_add hTpos]
    exact Real.rpow_le_rpow_of_exponent_le hT1 (by push_cast; linarith)
  calc ∑ ℓ ∈ Llarge, ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2
      ≤ ∑ _ℓ ∈ Llarge, ((2 * T ^ η) * (16 * (K j_tail 1) ^ 2 * (M₂ : ℝ) ^ 4 * T ^ (-74 : ℝ))) :=
        Finset.sum_le_sum heach
    _ = (Llarge.card : ℝ) * ((2 * T ^ η) * (16 * (K j_tail 1) ^ 2 * (M₂ : ℝ) ^ 4 * T ^ (-74 : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (13 * T ^ 7) * ((2 * T ^ η) * (16 * (K j_tail 1) ^ 2 * (M₂ : ℝ) ^ 4 * T ^ (-74 : ℝ))) := by
        have := hK j_tail 1 zero_lt_one
        exact mul_le_mul_of_nonneg_right hLcard (by positivity)
    _ = 416 * (K j_tail 1) ^ 2 * (M₂ : ℝ) ^ 4 * (T ^ 7 * T ^ η * T ^ (-74 : ℝ)) := by ring
    _ ≤ 416 * (K j_tail 1) ^ 2 * (M₂ : ℝ) ^ 4 * T ^ (-2 : ℝ) := by
        have := hK j_tail 1 zero_lt_one
        gcongr

lemma aff_region_II_bound {K : ℕ → ℝ → ℝ}
    (hK : ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → 0 < K j ε)
    {η : ℝ} (hη : 0 < η) (hη_le : η ≤ 1 / 100) :
    ∃ C_II : ℝ, 0 < C_II ∧
      ∀ (T R : ℝ) (M M₁ M₂ M₃ : ℕ) (f : ℝ → ℝ),
        2 ≤ T → 0 ≤ R → R ≤ 21 → 1 ≤ M → (M : ℝ) ≤ T ^ 5 →
        1 ≤ M₁ → M₁ ≤ M → 1 ≤ M₂ → M₂ ≤ M → 1 ≤ M₃ → M₃ ≤ M →
        aff_Good T R K f → (∫ u : ℝ, f u) = 1 →
        let Ξ₀ : ℝ := 3 * T ^ η * (M₁ : ℝ) / (M₃ : ℝ)
        ∫ ξ in {ξ : ℝ | Ξ₀ < |ξ| ∧ |ξ| ≤ 4 * T ^ 7}, ‖aff_Near M₁ M₂ M₃ T η f ξ‖ ^ 2 ≤
          C_II * T ^ (4 * η) *
            ((M : ℝ) ^ 6 + (M : ℝ) ^ 2 * ∫ u : ℝ, f u * aff_sum M₂ M₂ M₂ (aff_smooth T f) u) := by
  obtain ⟨C_div, hCdiv_pos, hCdiv⟩ := aff_divisor_bound (η / 7) (by linarith)
  obtain ⟨C_sig, hCsig_pos, hCsig⟩ := aff_Sigma_II_bound hη hη_le
  let j_tail : ℕ := Nat.ceil (40 / η) + 2
  let C_II1 : ℝ := 280 * aff_I1 ^ 2 * C_div * 4
  let C_tail : ℝ := 2 * C_II1 * 416 * (K j_tail 1) ^ 2
  let C_II : ℝ := C_tail + 2 * C_II1 * C_sig + 1
  have hC_II1_pos : 0 < C_II1 := by have := aff_I1_pos; positivity
  have hC_II_pos : 0 < C_II := by
    have := hK j_tail 1 zero_lt_one; positivity
  refine ⟨C_II, hC_II_pos, ?_⟩
  intro T R M M₁ M₂ M₃ f hT hR0 hR21 hM hMT5 hM₁ hM₁M hM₂ hM₂M hM₃ hM₃M hf hI1 Ξ₀
  have hTpos : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hM1_pos : (0 : ℝ) < (M₁ : ℝ) := by exact_mod_cast (by omega : 0 < M₁)
  have hM2_pos : (0 : ℝ) < (M₂ : ℝ) := by exact_mod_cast (by omega : 0 < M₂)
  have hM3_pos : (0 : ℝ) < (M₃ : ℝ) := by exact_mod_cast (by omega : 0 < M₃)
  let Lmax : ℤ := Nat.ceil (5 * T ^ 7)
  let Lset := Finset.Icc (-Lmax) Lmax
  let RII : Set ℝ := {ξ : ℝ | Ξ₀ < |ξ| ∧ |ξ| ≤ 4 * T ^ 7}
  have hRII_meas : MeasurableSet RII :=
    (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  have hRII_sub : RII ⊆ Set.Icc (-(4 * T ^ 7)) (4 * T ^ 7) := fun _ hξ => abs_le.mp hξ.2
  have hD_sub : ∀ ℓ : ℤ, aff_Dset M₃ T η ℓ ⊆ Set.Icc (-(T ^ η)) (T ^ η) := fun _ _ hτ => abs_le.mp hτ.1
  have hcont_F : Continuous (gmFourier (fun u => (f u : ℂ))) := by
    unfold gmFourier
    exact VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (aff_Good_integrable_complex hf)
  have hS_cont : ∀ m₁ : ℤ, Continuous (aff_S M₂ f m₁) := fun m₁ => by
    unfold aff_S
    exact aff_continuous_finset_sum_complex (Finset.Icc M₂ (2 * M₂))
      (fun m₂ ξ => (((m₂ : ℝ) / |(m₁ : ℝ)| : ℝ) : ℂ) *
        gmFourier (fun u => (f u : ℂ)) (((m₂ : ℝ) / (m₁ : ℝ)) * ξ))
      (fun m₂ _ => continuous_const.mul (hcont_F.comp (continuous_const.mul continuous_id)))
  have hterm_int : ∀ m₁ ∈ aff_m1Set M₁, ∀ ℓ ∈ Lset,
      Integrable (fun ξ : ℝ =>
        if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then ‖aff_S M₂ f m₁ ξ‖ ^ 2 else 0)
        (volume.restrict RII) := by
    intro m₁ _ ℓ _
    have hE : MeasurableSet {ξ : ℝ | (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η} :=
      measurableSet_le (measurable_const.mul (continuous_abs.comp
        (continuous_const.sub (continuous_id.div_const _))).measurable) measurable_const
    have hind : (fun ξ : ℝ =>
        if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then ‖aff_S M₂ f m₁ ξ‖ ^ 2 else 0) =
        ({ξ : ℝ | (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η}).indicator
          (fun ξ => ‖aff_S M₂ f m₁ ξ‖ ^ 2) := by
      ext ξ; simp [Set.indicator]
    rw [hind]
    exact (((hS_cont m₁).norm.pow 2).continuousOn.integrableOn_Icc.mono_set hRII_sub).indicator hE
  -- Assemble the `RII` integral bound in terms of `∑ ℓ ∈ Lset, ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum ...‖^2`
  have hRII_to_Tsum :
      ∫ ξ in RII, ‖aff_Near M₁ M₂ M₃ T η f ξ‖ ^ 2 ≤
        C_II1 * T ^ (2 * η) * ((M₁ : ℝ) + (M₃ : ℝ)) *
          ∑ ℓ ∈ Lset, ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 := by
    have hint_N := (aff_Near_integrableOn (T := T) (η := η) (M₃ := M₃) hM₁ hM₂ hf hI1
      (4 * T ^ 7)).mono_set hRII_sub
    have hint_sum := aff_integrable_finset_sum_mu (volume.restrict RII) (aff_m1Set M₁) _
      (fun m₁ hm₁ => aff_integrable_finset_sum_mu (volume.restrict RII) Lset _
        (fun ℓ hℓ => hterm_int m₁ hm₁ ℓ hℓ))
    let coef := (280 * aff_I1 ^ 2 * C_div) * T ^ (2 * η) * ((M₃ : ℝ) * ((M₁ : ℝ) + (M₃ : ℝ)))
    calc ∫ ξ in RII, ‖aff_Near M₁ M₂ M₃ T η f ξ‖ ^ 2
        ≤ ∫ ξ in RII, coef * ∑ m₁ ∈ aff_m1Set M₁, ∑ ℓ ∈ Lset,
            if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then ‖aff_S M₂ f m₁ ξ‖ ^ 2 else 0 :=
          setIntegral_mono_on hint_N (hint_sum.const_mul coef) hRII_meas fun ξ hξ =>
            aff_region_II_pointwise (M₂ := M₂) (f := f) hT hη hη_le hCdiv_pos hCdiv hM₁ hM₃ hξ
      _ = coef * ∑ m₁ ∈ aff_m1Set M₁, ∑ ℓ ∈ Lset,
            ∫ ξ in RII,
              if (M₃ : ℝ) * |(ℓ : ℝ) - ξ / (m₁ : ℝ)| ≤ T ^ η then ‖aff_S M₂ f m₁ ξ‖ ^ 2 else 0 := by
          rw [integral_const_mul, aff_integral_finset_sum_mu (volume.restrict RII) (aff_m1Set M₁) _
            (fun m₁ hm₁ => aff_integrable_finset_sum_mu (volume.restrict RII) Lset _
              (fun ℓ hℓ => hterm_int m₁ hm₁ ℓ hℓ))]
          congr 1
          refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
          exact aff_integral_finset_sum_mu (volume.restrict RII) Lset _ (fun ℓ hℓ => hterm_int m₁ hm₁ ℓ hℓ)
      _ ≤ coef * ∑ _m₁ ∈ aff_m1Set M₁, ∑ ℓ ∈ Lset,
            (1 / ((M₁ : ℝ) * (M₃ : ℝ))) * ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum fun m₁ hm₁ => Finset.sum_le_sum fun ℓ _ =>
            aff_region_II_cov (η := η) (M₂ := M₂) hM₁ hM₃ hf hm₁ ℓ
      _ = coef * (((aff_m1Set M₁).card : ℝ) / ((M₁ : ℝ) * (M₃ : ℝ))) *
            ∑ ℓ ∈ Lset, ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
      _ ≤ coef * ((4 * (M₁ : ℝ)) / ((M₁ : ℝ) * (M₃ : ℝ))) *
            ∑ ℓ ∈ Lset, ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 := by
          have hcard := aff_m1Set_card_le M₁ hM₁
          have hnonneg : 0 ≤ ∑ ℓ ∈ Lset, ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
          have hcoef_nonneg : 0 ≤ coef := by positivity
          gcongr
      _ = C_II1 * T ^ (2 * η) * ((M₁ : ℝ) + (M₃ : ℝ)) *
            ∑ ℓ ∈ Lset, ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 := by
          dsimp only [coef, C_II1]
          field_simp [hM1_pos.ne', hM3_pos.ne']
  let L₂ : ℝ := 2 * T ^ (1 + η) / (M₂ : ℝ)
  have hL2_pos : 0 < L₂ := by positivity
  let Llarge := Lset.filter (fun ℓ : ℤ => L₂ < |(ℓ : ℝ)|)
  let Lsmall := Lset.filter (fun ℓ : ℤ => |(ℓ : ℝ)| ≤ L₂)
  have hL_split : (∑ ℓ ∈ Lset, ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2) =
      (∑ ℓ ∈ Llarge, ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2) +
      (∑ ℓ ∈ Lsmall, ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2) := by
    have hdisj : Disjoint Llarge Lsmall := by
      rw [Finset.disjoint_left]
      intro ℓ h1 h2
      rw [Finset.mem_filter] at h1 h2; linarith
    have hunion : Llarge ∪ Lsmall = Lset := by
      ext ℓ; simp only [Llarge, Lsmall, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (h | h) <;> exact h.1
      · intro h; rcases lt_or_ge L₂ |(ℓ : ℝ)| with hlt | hle
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hle⟩
    rw [← Finset.sum_union hdisj, hunion]
  have hlarge_bd : ∑ ℓ ∈ Llarge, ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 ≤
      416 * (K j_tail 1) ^ 2 * (M₂ : ℝ) ^ 4 * T ^ (-2 : ℝ) :=
    aff_region_II_large_bound hK hT hη hη_le hM₂ hM₃ hf hI1
  have hsmall_bd : ∑ ℓ ∈ Lsmall, ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 ≤
      C_sig * (M₂ : ℝ) ^ 4 +
      C_sig * T ^ (2 * η) * (M₂ : ℝ) *
        ∫ u : ℝ, f u * aff_sum M₂ M₂ M₂ (aff_smooth T f) u := by
    by_cases hL2_ge1 : 1 ≤ L₂
    · let Lset2 := Finset.Icc (-(Nat.ceil (2 * L₂) : ℤ)) (Nat.ceil (2 * L₂) : ℤ)
      have hsub : Lsmall ⊆ Lset2 := by
        intro ℓ hℓ
        rw [Finset.mem_filter] at hℓ
        dsimp only [Lset2]
        rw [Finset.mem_Icc]
        have hceil : 2 * L₂ ≤ (Nat.ceil (2 * L₂) : ℝ) := Nat.le_ceil _
        have h1 : ((-(Nat.ceil (2 * L₂) : ℤ) : ℤ) : ℝ) ≤ (ℓ : ℝ) := by
          push_cast; linarith [(abs_le.mp hℓ.2).1]
        have h2 : (ℓ : ℝ) ≤ ((Nat.ceil (2 * L₂) : ℤ) : ℝ) := by
          push_cast; linarith [(abs_le.mp hℓ.2).2]
        exact ⟨Int.cast_le.mp h1, Int.cast_le.mp h2⟩
      have hle_sum : ∑ ℓ ∈ Lsmall, ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 ≤
          ∑ ℓ ∈ Lset2, aff_psi2 ((ℓ : ℝ) / L₂) *
            ∫ τ in Set.Icc (-(T ^ η)) (T ^ η), ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 := by
        calc ∑ ℓ ∈ Lsmall, ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2
            ≤ ∑ ℓ ∈ Lsmall, aff_psi2 ((ℓ : ℝ) / L₂) *
                ∫ τ in Set.Icc (-(T ^ η)) (T ^ η), ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 := by
              refine Finset.sum_le_sum fun ℓ hℓ => ?_
              rw [Finset.mem_filter] at hℓ
              have hdiv : |(ℓ : ℝ) / L₂| ≤ 1 := by
                rw [abs_div, abs_of_pos hL2_pos, div_le_one hL2_pos]; exact hℓ.2
              rw [aff_psi2_one_of_abs_le hdiv, one_mul]
              exact setIntegral_mono_set
                (((aff_Tsum_continuous M₂ M₃ ℓ hf).norm.pow 2).continuousOn.integrableOn_Icc)
                (ae_of_all _ fun _ => sq_nonneg _) (Eventually.of_forall (hD_sub ℓ))
          _ ≤ ∑ ℓ ∈ Lset2, aff_psi2 ((ℓ : ℝ) / L₂) *
                ∫ τ in Set.Icc (-(T ^ η)) (T ^ η), ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun ℓ _ _ =>
                mul_nonneg (aff_psi2_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
      exact hle_sum.trans (hCsig T R K M₂ M₃ f hT hR0 hR21 hM₂ hM₃ hf hI1 hL2_ge1)
    · have hzero : ∀ ℓ ∈ Lsmall, ∫ τ in aff_Dset M₃ T η ℓ, ‖aff_Tsum M₂ M₃ f ℓ τ‖ ^ 2 = 0 := by
        intro ℓ hℓ
        rw [Finset.mem_filter] at hℓ
        have hℓ0 : ℓ = 0 := by
          have hlt1 : |(ℓ : ℝ)| < 1 := lt_of_le_of_lt hℓ.2 (not_le.mp hL2_ge1)
          have h1 : |ℓ| < 1 := by exact_mod_cast hlt1
          have h2 := abs_lt.mp h1
          omega
        subst hℓ0
        have hempty : aff_Dset M₃ T η 0 = ∅ := by
          ext τ
          simp only [aff_Dset, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_lt]
          intro hτ
          rw [Int.cast_zero, zero_add, abs_div, abs_of_pos hM3_pos]
          have h1 : |τ| / (M₃ : ℝ) ≤ T ^ η / (M₃ : ℝ) :=
            div_le_div_of_nonneg_right hτ hM3_pos.le
          have h32 : (3 / 2 : ℝ) * T ^ η / (M₃ : ℝ) = (3 / 2 : ℝ) * (T ^ η / (M₃ : ℝ)) := by ring
          have hpos_r : 0 < T ^ η / (M₃ : ℝ) := by positivity
          linarith
        rw [hempty, setIntegral_empty]
      rw [Finset.sum_eq_zero hzero]
      have hnonneg : 0 ≤ ∫ u : ℝ, f u * aff_sum M₂ M₂ M₂ (aff_smooth T f) u :=
        integral_nonneg fun u => mul_nonneg (hf.2.1 u) (aff_sum_nonneg M₂ M₂ M₂ (aff_smooth_Good hTpos hf) u)
      positivity
  have hM1_le : (M₁ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₁M
  have hM2_le : (M₂ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₂M
  have hM3_le : (M₃ : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM₃M
  have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM13 : (M₁ : ℝ) + (M₃ : ℝ) ≤ 2 * (M : ℝ) := by linarith
  have hM5 : (M : ℝ) * (M₂ : ℝ) ^ 4 ≤ (M : ℝ) ^ 6 := by
    calc (M : ℝ) * (M₂ : ℝ) ^ 4
        ≤ (M : ℝ) * (M : ℝ) ^ 4 := by gcongr
      _ = (M : ℝ) ^ 5 := by ring
      _ ≤ (M : ℝ) ^ 6 := pow_le_pow_right₀ hM_ge1 (by norm_num)
  have hT2_le : T ^ (2 * η) ≤ T ^ (4 * η) := Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hT_mul : T ^ (2 * η) * T ^ (2 * η) = T ^ (4 * η) := by
    rw [← Real.rpow_add hTpos]; ring_nf
  have hTneg_le : T ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hT1 (by norm_num)
  have hfinal_int_nonneg : 0 ≤ ∫ u : ℝ, f u * aff_sum M₂ M₂ M₂ (aff_smooth T f) u :=
    integral_nonneg fun u => mul_nonneg (hf.2.1 u) (aff_sum_nonneg M₂ M₂ M₂ (aff_smooth_Good hTpos hf) u)
  calc ∫ ξ in RII, ‖aff_Near M₁ M₂ M₃ T η f ξ‖ ^ 2
      ≤ C_II1 * T ^ (2 * η) * ((M₁ : ℝ) + (M₃ : ℝ)) *
          (416 * (K j_tail 1) ^ 2 * (M₂ : ℝ) ^ 4 * T ^ (-2 : ℝ) +
            (C_sig * (M₂ : ℝ) ^ 4 +
              C_sig * T ^ (2 * η) * (M₂ : ℝ) *
                ∫ u : ℝ, f u * aff_sum M₂ M₂ M₂ (aff_smooth T f) u)) := by
        rw [hL_split] at hRII_to_Tsum
        exact hRII_to_Tsum.trans (mul_le_mul_of_nonneg_left (add_le_add hlarge_bd hsmall_bd) (by positivity))
    _ ≤ C_II1 * T ^ (2 * η) * (2 * (M : ℝ)) *
          ((416 * (K j_tail 1) ^ 2 + C_sig) * (M₂ : ℝ) ^ 4 +
            C_sig * T ^ (2 * η) * (M₂ : ℝ) *
              ∫ u : ℝ, f u * aff_sum M₂ M₂ M₂ (aff_smooth T f) u) := by
        have hKpos := hK j_tail 1 zero_lt_one
        have h1 : 416 * (K j_tail 1) ^ 2 * (M₂ : ℝ) ^ 4 * T ^ (-2 : ℝ) ≤
            416 * (K j_tail 1) ^ 2 * (M₂ : ℝ) ^ 4 := by
          have := mul_le_mul_of_nonneg_left hTneg_le (by positivity : 0 ≤ 416 * (K j_tail 1) ^ 2 * (M₂ : ℝ) ^ 4)
          simpa using this
        have hinner : 416 * (K j_tail 1) ^ 2 * (M₂ : ℝ) ^ 4 * T ^ (-2 : ℝ) +
            (C_sig * (M₂ : ℝ) ^ 4 +
              C_sig * T ^ (2 * η) * (M₂ : ℝ) *
                ∫ u : ℝ, f u * aff_sum M₂ M₂ M₂ (aff_smooth T f) u) ≤
            (416 * (K j_tail 1) ^ 2 + C_sig) * (M₂ : ℝ) ^ 4 +
            C_sig * T ^ (2 * η) * (M₂ : ℝ) *
              ∫ u : ℝ, f u * aff_sum M₂ M₂ M₂ (aff_smooth T f) u := by linarith
        have hinner_nonneg : 0 ≤ (416 * (K j_tail 1) ^ 2 + C_sig) * (M₂ : ℝ) ^ 4 +
            C_sig * T ^ (2 * η) * (M₂ : ℝ) *
              ∫ u : ℝ, f u * aff_sum M₂ M₂ M₂ (aff_smooth T f) u := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hM13 (by positivity)) hinner (by positivity) (by positivity)
    _ = (C_tail + 2 * C_II1 * C_sig) * T ^ (2 * η) * ((M : ℝ) * (M₂ : ℝ) ^ 4) +
        (2 * C_II1 * C_sig) * (T ^ (2 * η) * T ^ (2 * η)) * ((M : ℝ) * (M₂ : ℝ)) *
          ∫ u : ℝ, f u * aff_sum M₂ M₂ M₂ (aff_smooth T f) u := by
        dsimp only [C_tail]; ring
    _ ≤ C_II * T ^ (4 * η) * (M : ℝ) ^ 6 +
        C_II * T ^ (4 * η) * (M : ℝ) ^ 2 *
          ∫ u : ℝ, f u * aff_sum M₂ M₂ M₂ (aff_smooth T f) u := by
        rw [hT_mul]
        have hCtail_nonneg : 0 ≤ C_tail := by
          dsimp only [C_tail]; have := hK j_tail 1 zero_lt_one; positivity
        have h1 : C_tail + 2 * C_II1 * C_sig ≤ C_II := by dsimp only [C_II]; linarith
        have h2 : 2 * C_II1 * C_sig ≤ C_II := by dsimp only [C_II]; linarith
        have hMM2 : (M : ℝ) * (M₂ : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
        have hpart1 : (C_tail + 2 * C_II1 * C_sig) * T ^ (2 * η) * ((M : ℝ) * (M₂ : ℝ) ^ 4) ≤
            C_II * T ^ (4 * η) * (M : ℝ) ^ 6 := by
          have h12 : (C_tail + 2 * C_II1 * C_sig) * T ^ (2 * η) ≤ C_II * T ^ (4 * η) :=
            mul_le_mul h1 hT2_le (by positivity) hC_II_pos.le
          exact mul_le_mul h12 hM5 (by positivity) (by positivity)
        have hpart2 : (2 * C_II1 * C_sig) * T ^ (4 * η) * ((M : ℝ) * (M₂ : ℝ)) *
              (∫ u : ℝ, f u * aff_sum M₂ M₂ M₂ (aff_smooth T f) u) ≤
            C_II * T ^ (4 * η) * (M : ℝ) ^ 2 *
              (∫ u : ℝ, f u * aff_sum M₂ M₂ M₂ (aff_smooth T f) u) := by
          have hcoef : (2 * C_II1 * C_sig) * T ^ (4 * η) * ((M : ℝ) * (M₂ : ℝ)) ≤
              C_II * T ^ (4 * η) * (M : ℝ) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_right h2 (by positivity)) hMM2 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right hcoef hfinal_int_nonneg
        exact add_le_add hpart1 hpart2
    _ = C_II * T ^ (4 * η) *
          ((M : ℝ) ^ 6 + (M : ℝ) ^ 2 * ∫ u : ℝ, f u * aff_sum M₂ M₂ M₂ (aff_smooth T f) u) := by
        ring

lemma aff_integral_cauchy_schwarz {A B : ℝ → ℝ}
    (hAc : Continuous A) (hBc : Continuous B)
    (_hA0 : ∀ u, 0 ≤ A u) (_hB0 : ∀ u, 0 ≤ B u)
    (hA2 : Integrable (fun u => A u ^ 2) volume)
    (hB2 : Integrable (fun u => B u ^ 2) volume)
    (hAB : Integrable (fun u => A u * B u) volume) :
    ∫ u : ℝ, A u * B u ≤ Real.sqrt (∫ u : ℝ, A u ^ 2) * Real.sqrt (∫ u : ℝ, B u ^ 2) := by
  let X := ∫ u : ℝ, A u ^ 2
  let Y := ∫ u : ℝ, B u ^ 2
  have hX0 : 0 ≤ X := integral_nonneg fun _ => sq_nonneg _
  have hY0 : 0 ≤ Y := integral_nonneg fun _ => sq_nonneg _
  have hzero_of_cont : ∀ (h : ℝ → ℝ), Continuous h → (∀ u, 0 ≤ h u) → Integrable h volume →
      ∫ u : ℝ, h u = 0 → ∀ u, h u = 0 := by
    intro h hc h0 hi hz u
    by_contra hne
    have hpos : 0 < h u := lt_of_le_of_ne (h0 u) (Ne.symm hne)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc.continuousAt (h u / 2) (by linarith)
    have hge : ∀ x ∈ Set.Icc (u - δ / 2) (u + δ / 2), h u / 2 ≤ h x := by
      intro x hx
      have hdist : dist x u < δ := by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hfx := hball hdist
      rw [Real.dist_eq, abs_lt] at hfx
      linarith [hfx.1]
    have hlow : (h u / 2) * δ ≤ ∫ x in Set.Icc (u - δ / 2) (u + δ / 2), h x := by
      calc (h u / 2) * δ
          = ∫ _x in Set.Icc (u - δ / 2) (u + δ / 2), (h u / 2) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith)]; ring
        _ ≤ ∫ x in Set.Icc (u - δ / 2) (u + δ / 2), h x :=
            setIntegral_mono_on (integrableOn_const (by simp)) hi.integrableOn
              measurableSet_Icc hge
    have hle : ∫ x in Set.Icc (u - δ / 2) (u + δ / 2), h x ≤ ∫ x : ℝ, h x :=
      setIntegral_le_integral hi (ae_of_all _ h0)
    nlinarith
  rcases eq_or_lt_of_le hX0 with hXz | hXpos
  · have hA_eq : ∀ u, A u = 0 := fun u => by
      have := hzero_of_cont (fun u => A u ^ 2) (hAc.pow 2) (fun _ => sq_nonneg _) hA2 hXz.symm u
      exact sq_eq_zero_iff.mp this
    simp [hA_eq]
  · rcases eq_or_lt_of_le hY0 with hYz | hYpos
    · have hB_eq : ∀ u, B u = 0 := fun u => by
        have := hzero_of_cont (fun u => B u ^ 2) (hBc.pow 2) (fun _ => sq_nonneg _) hB2 hYz.symm u
        exact sq_eq_zero_iff.mp this
      simp [hB_eq]
    · let c : ℝ := Real.sqrt Y / Real.sqrt X
      have hc_pos : 0 < c := div_pos (Real.sqrt_pos.mpr hYpos) (Real.sqrt_pos.mpr hXpos)
      have hpt : ∀ u : ℝ, A u * B u ≤ (c / 2) * A u ^ 2 + (1 / (2 * c)) * B u ^ 2 := by
        intro u
        have hsq : 0 ≤ (c * A u - B u) ^ 2 := sq_nonneg _
        have hdiv := div_nonneg hsq (by positivity : (0 : ℝ) ≤ 2 * c)
        have hrew : (c * A u - B u) ^ 2 / (2 * c) =
            (c / 2) * A u ^ 2 + (1 / (2 * c)) * B u ^ 2 - A u * B u := by
          field_simp [hc_pos.ne']; ring
        linarith
      have hrhs_int : Integrable (fun u : ℝ => (c / 2) * A u ^ 2 + (1 / (2 * c)) * B u ^ 2) volume :=
        (hA2.const_mul (c / 2)).add (hB2.const_mul (1 / (2 * c)))
      calc ∫ u : ℝ, A u * B u
          ≤ ∫ u : ℝ, ((c / 2) * A u ^ 2 + (1 / (2 * c)) * B u ^ 2) :=
            integral_mono hAB hrhs_int hpt
        _ = (c / 2) * X + (1 / (2 * c)) * Y := by
            rw [integral_add (hA2.const_mul (c / 2)) (hB2.const_mul (1 / (2 * c))),
              integral_const_mul, integral_const_mul]
        _ = Real.sqrt X * Real.sqrt Y := by
            dsimp only [c]
            have hXs : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr hXpos).ne'
            have hYs : Real.sqrt Y ≠ 0 := (Real.sqrt_pos.mpr hYpos).ne'
            have h1 : Real.sqrt Y / Real.sqrt X / 2 * (Real.sqrt X * Real.sqrt X) =
                Real.sqrt X * Real.sqrt Y / 2 := by field_simp [hXs]
            have h2 : 1 / (2 * (Real.sqrt Y / Real.sqrt X)) * (Real.sqrt Y * Real.sqrt Y) =
                Real.sqrt X * Real.sqrt Y / 2 := by field_simp [hXs, hYs]
            rw [Real.mul_self_sqrt hX0] at h1
            rw [Real.mul_self_sqrt hY0] at h2
            rw [h1, h2]
            ring


end
end GMProof
