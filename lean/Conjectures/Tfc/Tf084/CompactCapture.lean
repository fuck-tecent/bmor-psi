import Conjectures.Tfc.Tf084.Common

open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal

noncomputable section

namespace TF084

private theorem memLp_of_area {f : X → ℝ} (hm : AEMeasurable f volume) (ha : area f = 1) :
    MemLp f 2 volume := by
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  by_contra h
  unfold area at ha
  rw [integral_undef h] at ha
  exact zero_ne_one ha

private theorem radial_decay_basic {f : X → ℝ} (hm : AEMeasurable f volume)
    (hnn : ∀ᵐ x ∂volume, 0 ≤ f x) (ha : area f = 1) (hr : TF082.decreasing f)
    {r : ℝ} (hr0 : 0 < r) :
    ∀ᵐ x ∂volume, r < ‖x‖ → (r ^ 3 * TF082.U) * f x ^ 2 ≤ 1 := by
  obtain ⟨g, hg, he⟩ := hr
  have hj := (memLp_of_area hm ha).integrable_sq
  filter_upwards [hnn, he] with x hx hxg
  intro hxr
  have hi : IntegrableOn (fun _ : X => f x ^ 2) (closedBall (0 : X) r) volume :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hle : ∀ᵐ y ∂volume.restrict (closedBall (0 : X) r), f x ^ 2 ≤ f y ^ 2 := by
    filter_upwards [ae_restrict_of_ae he, ae_restrict_of_ae (volume.ae_ne (0 : X)),
      ae_restrict_mem (μ := volume) measurableSet_closedBall] with y hy hy0 hyR
    have hy' : ‖y‖ ≤ r := by simpa using hyR
    apply pow_le_pow_left₀ hx _ _
    rw [hxg, hy]
    exact hg (norm_pos_iff.mpr hy0) (hr0.trans hxr) (hy'.trans hxr.le)
  have hb := (integral_mono_ae hi hj.integrableOn hle).trans
    (setIntegral_le_integral hj (.of_forall fun _ => sq_nonneg _))
  rw [setIntegral_const, Measure.addHaar_real_closedBall _ _ hr0.le, smul_eq_mul] at hb
  change _ ≤ area f at hb
  rw [ha] at hb
  simpa [X, TF082.U] using hb

private theorem small_tail_basic {f : X → ℝ} (hm : AEMeasurable f volume)
    (hnn : ∀ᵐ x ∂volume, 0 ≤ f x) (ha : area f = 1) (hr : TF082.decreasing f)
    {T r : ℝ} (hr0 : 0 < r) (hv : (Real.exp T) ^ 2 ≤ r ^ 3 * TF082.U) :
    ∀ᵐ x ∂volume, r < ‖x‖ → f x = 0 ∨ Real.log (f x) ≤ -T := by
  filter_upwards [hnn, radial_decay_basic hm hnn ha hr hr0] with x hx hb
  intro hxr
  rcases hx.eq_or_lt with he | hp
  · exact Or.inl he.symm
  right
  have h := (mul_le_mul_of_nonneg_right hv (sq_nonneg (f x))).trans (hb hxr)
  rw [← mul_pow] at h
  rw [Real.log_le_iff_le_exp hp, Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos T), mul_comm]
  nlinarith only [h, sq_nonneg (Real.exp T * f x - 1)]

private theorem radial_extract_basic {G : ℕ → X → ℝ}
    (hm : ∀ n, AEMeasurable (G n) volume)
    (hnn : ∀ n, ∀ᵐ x ∂volume, 0 ≤ G n x)
    (ha : ∀ n, area (G n) = 1)
    (hr : ∀ n, TF082.decreasing (G n)) :
    ∃ (j : ℕ → ℕ) (f : X → ℝ), StrictMono j ∧ TF082.decreasing f ∧
      ∀ᵐ x ∂volume, Tendsto (fun n => G (j n) x) atTop (𝓝 (f x)) := by
  choose g hg he using hr
  let u := fun n r => max (g n r) 0
  have hu (n : ℕ) : AntitoneOn (u n) (Ioi 0) := fun _ ha' _ hb' hab =>
    max_le_max (hg n ha' hb' hab) le_rfl
  have hp (n : ℕ) (r : ℝ) : 0 ≤ u n r := le_max_right _ _
  have hu' (n : ℕ) : ∀ᵐ x ∂volume, G n x = u n ‖x‖ := by
    filter_upwards [he n, hnn n] with x hx hx'
    rw [show u n ‖x‖ = max (g n ‖x‖) 0 by rfl, ← hx, max_eq_left hx']
  have hb (r : ℝ) (hr' : 0 < r) : ∃ C : ℝ, ∀ n, u n r ≤ C := by
    let S0 := closedBall (0 : X) r
    have hv : 0 < volume.real S0 :=
      ENNReal.toReal_pos (measure_closedBall_pos _ _ hr').ne' measure_closedBall_lt_top.ne
    refine ⟨1 + 1 / volume.real S0, fun n => ?_⟩
    have hi : IntegrableOn (fun _ : X => u n r ^ 2) S0 volume :=
      integrableOn_const measure_closedBall_lt_top.ne
    have hj := (memLp_of_area (hm n) (ha n)).integrable_sq
    have hle : ∀ᵐ y ∂volume.restrict S0, u n r ^ 2 ≤ G n y ^ 2 := by
      filter_upwards [ae_restrict_of_ae (hu' n), ae_restrict_of_ae (volume.ae_ne (0 : X)),
        ae_restrict_mem (μ := volume) (show MeasurableSet S0 from measurableSet_closedBall)]
          with y hy hy0 hyR
      rw [hy]
      exact pow_le_pow_left₀ (hp n r) (hu n (norm_pos_iff.mpr hy0) hr'
        (mem_closedBall_zero_iff.mp hyR)) _
    have hq := (integral_mono_ae hi hj.integrableOn hle).trans
      (setIntegral_le_integral hj (.of_forall fun _ => sq_nonneg _))
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hq
    change _ ≤ area (G n) at hq
    rw [ha n] at hq
    nlinarith only [(le_div_iff₀ hv).mpr hq, sq_nonneg (u n r - 1)]
  obtain ⟨j, hj, v, hv, _, hd, ht⟩ := TF082.Helly.positive_radius_helly_subsequence
    hu (fun n r _ => hp n r) hb
  refine ⟨j, fun x => v ‖x‖, hj, ⟨v, hv, .of_forall fun _ => rfl⟩, ?_⟩
  let D := {r : ℝ | 0 < r ∧ ¬ ContinuousWithinAt v (Ioi 0) r}
  let _ : Countable D := hd.to_subtype
  have hd' : ∀ᵐ x : X ∂volume, ∀ r : D, ‖x‖ ≠ r.1 :=
    ae_all_iff.mpr (fun r => TF082.sphere_ae r.1)
  filter_upwards [ae_all_iff.mpr hu', volume.ae_ne (0 : X), hd'] with x hx hx' hxD
  have hs := norm_pos_iff.mpr hx'
  have hc : ContinuousWithinAt v (Ioi 0) ‖x‖ := by
    by_contra hn
    exact hxD ⟨‖x‖, hs, hn⟩ rfl
  exact (ht ‖x‖ hs hc).congr (fun n => (hx (j n)).symm)

theorem strong_l2_extract {G : ℕ → X → ℝ} {C : ℝ}
    (hm : ∀ n, AEMeasurable (G n) volume)
    (hnn : ∀ n, ∀ᵐ x ∂volume, 0 ≤ G n x)
    (ha : ∀ n, area (G n) = 1)
    (hint : ∀ n, Integrable (fun x => (G n x * Real.log (G n x)) ^ 2) volume)
    (hb : ∀ n, M (G n) ≤ C)
    (hc : ∀ n, centered (G n)) :
    ∃ (k : ℕ → ℕ) (g : X → ℝ), StrictMono k ∧ strong 2 (fun j => G (k j)) g := by
  obtain ⟨k, g, hk, _, hl⟩ := radial_extract_basic hm hnn ha (fun n => centered_decreasing (hc n))
  let F' := fun j => G (k j)
  have hFmem (j : ℕ) : MemLp (F' j) 2 volume := memLp_of_area (hm (k j)) (ha (k j))
  have hsq : Integrable (fun x => g x ^ 2) volume ∧
      Tendsto (fun j => ∫ x, ‖F' j x ^ 2 - g x ^ 2‖) atTop (𝓝 0) ∧
      Tendsto (fun j => ∫ x, F' j x ^ 2) atTop (𝓝 (∫ x, g x ^ 2)) := by
    apply TF082.l1_pass (fun j => ((hm (k j)).pow_const 2).aestronglyMeasurable)
    · filter_upwards [hl] with x hx using hx.pow 2
    intro ε hε
    let T := max 1 (max C 1 / ε)
    have hT : 1 ≤ T := le_max_left _ _
    have ht : 0 < T := zero_lt_one.trans_le hT
    obtain ⟨r, hr0, hv⟩ := TF082.radius_choice T
    let B0 := (closedBall (0 : X) r).indicator (fun _ => (Real.exp T) ^ 2)
    have hBp (x : X) : 0 ≤ B0 x := indicator_nonneg (fun _ _ => sq_nonneg _) _
    refine ⟨B0, (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const measure_closedBall_lt_top.ne), hBp, ?_⟩
    intro j
    let d0 := fun x => (1 / T ^ 2) * (F' j x * Real.log (F' j x)) ^ 2
    have hdp (x : X) : 0 ≤ d0 x := by unfold d0; positivity
    refine ⟨d0, (hint (k j)).const_mul _, hdp, ?_, ?_⟩
    · unfold d0
      rw [integral_const_mul]
      change (1 / T ^ 2) * M (G (k j)) ≤ ε
      have hTsq : T ≤ T ^ 2 := by nlinarith
      have hdiv : 1 / T ^ 2 ≤ 1 / T := one_div_le_one_div_of_le ht hTsq
      have hMnn : 0 ≤ M (G (k j)) := integral_nonneg fun _ => sq_nonneg _
      have h1 : (1 / T ^ 2) * M (G (k j)) ≤ (1 / T) * max C 1 := by
        calc
          (1 / T ^ 2) * M (G (k j)) ≤ (1 / T) * M (G (k j)) :=
            mul_le_mul_of_nonneg_right hdiv hMnn
          _ ≤ (1 / T) * max C 1 :=
            mul_le_mul_of_nonneg_left ((hb (k j)).trans (le_max_left C 1)) (by positivity)
      have h2 : max C 1 / ε ≤ T := le_max_right _ _
      have h3 : (1 / T) * max C 1 ≤ ε := by
        rw [one_div, inv_mul_eq_div, div_le_iff₀ ht]
        exact (div_le_iff₀ hε).mp h2 |>.trans (by linarith)
      exact h1.trans h3
    · filter_upwards [hnn (k j),
        small_tail_basic (hm (k j)) (hnn (k j)) (ha (k j)) (centered_decreasing (hc (k j))) hr0 hv]
        with x hx hx'
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hlog : T ≤ |Real.log (F' j x)|
      · have hco := (TF082.cost_outside ht hlog).1
        exact le_add_of_nonneg_of_le (hBp x) hco
      by_cases hz : F' j x = 0
      · change F' j x ^ 2 ≤ B0 x + d0 x
        rw [hz, zero_pow (by decide)]
        exact add_nonneg (hBp x) (hdp x)
      have hxR : x ∈ closedBall (0 : X) r := by
        by_contra hnot
        have hlt : r < ‖x‖ := by simpa using hnot
        have he' := (hx' hlt).resolve_left hz
        exact hlog (by linarith [neg_le_abs (Real.log (F' j x))])
      have hxT : F' j x ≤ Real.exp T := (Real.log_le_iff_le_exp (hx.lt_of_ne (Ne.symm hz))).mp
        ((le_abs_self _).trans (not_le.mp hlog).le)
      unfold B0
      rw [indicator_of_mem hxR]
      exact (pow_le_pow_left₀ hx hxT 2).trans (le_add_of_nonneg_right (hdp x))
  have hgmeas : AEStronglyMeasurable g volume :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun j => (hFmem j).aestronglyMeasurable) hl
  have hgmem : MemLp g 2 volume := (memLp_two_iff_integrable_sq hgmeas).mpr hsq.1
  have hgnn : ∀ᵐ x ∂volume, 0 ≤ g x := by
    filter_upwards [hl, ae_all_iff.mpr (fun j => hnn (k j))] with x hx hx'
    exact ge_of_tendsto hx (.of_forall hx')
  have hL2 : Tendsto (fun j => ∫ x, (F' j x - g x) ^ 2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsq.2.1
    · intro j; exact integral_nonneg fun _ => sq_nonneg _
    · intro j
      apply integral_mono_ae ((hFmem j).sub hgmem).integrable_sq
        (((hFmem j).integrable_sq.sub hsq.1).norm)
      filter_upwards [hnn (k j), hgnn] with x hn hx
      change (F' j x - g x) ^ 2 ≤ ‖F' j x ^ 2 - g x ^ 2‖
      rw [Real.norm_eq_abs]
      rcases le_total (F' j x) (g x) with hle | hle
      · nlinarith only [neg_le_abs (F' j x ^ 2 - g x ^ 2), mul_le_mul_of_nonneg_left hle hn]
      · nlinarith only [le_abs_self (F' j x ^ 2 - g x ^ 2), mul_le_mul_of_nonneg_left hle hx]
  refine ⟨k, g, hk, ?_⟩
  unfold strong
  have h := ENNReal.tendsto_ofReal hL2.sqrt
  simp only [Real.sqrt_zero, ENNReal.ofReal_zero] at h
  refine h.congr fun j => ?_
  rw [ENNReal.ofReal_ofNat]
  change _ = eLpNorm (F' j - g) 2 volume
  rw [((hFmem j).sub hgmem).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp [Real.sqrt_eq_rpow, Real.norm_eq_abs, Pi.sub_apply]

end TF084

end
