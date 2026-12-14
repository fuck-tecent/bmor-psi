import Conjectures.Tfc.Q4OneOrbitNearBase

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Tf77

open TfcRoute251 TfcTf000

noncomputable section

private theorem bounded_power {x q B : ℝ}
    (hx : 0 ≤ x) (hxB : x ≤ B) (hB : 1 ≤ B) (hq : 0 ≤ q) (hq' : q ≤ 3) :
    x ^ q ≤ B ^ 3 := by
  calc
    x ^ q ≤ B ^ q := Real.rpow_le_rpow hx hxB hq
    _ ≤ B ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB hq'
    _ = B ^ 3 := by norm_num

private theorem power_log_bound {x q B : ℝ} (hx : 0 ≤ x) (hxB : x ≤ B) (hB : 1 ≤ B)
    (hq : 3 ≤ q) (hq' : q ≤ 5) : ‖x ^ q * Real.log x‖ ≤ B ^ 4 * x ^ 2 := by
  by_cases hzero : x = 0
  · simp [hzero]
  have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hzero)
  have hfactor : x ^ q = x ^ 2 * x ^ (q-2) := by
    rw [← Real.rpow_two, ← Real.rpow_add hxpos]
    ring_nf
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hx _), hfactor, mul_assoc,
    mul_comm (B ^ 4)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg x)
  by_cases hsmall : x ≤ 1
  · calc
      x ^ (q-2) * |Real.log x| ≤ x * |Real.log x| := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_ge hxpos hsmall (show (1 : ℝ) ≤ q-2 by linarith)
      _ ≤ 1 := by
        simpa only [abs_mul, abs_of_nonneg hx, mul_comm] using
          (Real.abs_log_mul_self_lt x hxpos hsmall).le
      _ ≤ B ^ 4 := one_le_pow₀ hB
  · have hxone : 1 ≤ x := le_of_lt (lt_of_not_ge hsmall)
    rw [abs_of_nonneg (Real.log_nonneg hxone)]
    calc
      x ^ (q-2) * Real.log x ≤ B ^ 3 * B := mul_le_mul
        (bounded_power hx hxB hB (by linarith) (by linarith))
        ((Real.log_le_self hx).trans hxB) (Real.log_nonneg hxone) (by positivity)
      _ = B ^ 4 := by ring

private theorem centered_bound {u : X3 → ℝ} (hu : Nearby.State 4 u) (hc : Q4C.Center u) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᵐ x ∂volume, |u x| ≤ B := by
  obtain ⟨w, hw, he⟩ := hc
  refine ⟨max 1 (w 0), le_max_left _ _, ?_⟩
  filter_upwards [he, hu.isSolution.2.1] with x hx hn
  rw [abs_of_nonneg hn, hx]
  exact (hw (zero_le : 0 ≤ ‖x‖₊)).trans (le_max_right _ _)

private theorem integral_abs_sq {u : X3 → ℝ} (hu : Nearby.State 4 u) :
    Integrable (fun x => |u x| ^ 2) volume := hu.isSolution.1.massL2_integrable

private theorem trial_memLp {u : X3 → ℝ} (hu : Nearby.State 4 u) (hc : Q4C.Center u)
    {q : ℝ} (hq : 3 ≤ q) (hq' : q ≤ 5) : AdmissibleFunction (Nearby.par q) u := by
  obtain ⟨B, hB, hbound⟩ := centered_bound hu hc
  have hmeas := hu.isSolution.1.1.aestronglyMeasurable
  have hq0 : 0 < q := by linarith
  refine ⟨hu.isSolution.1.1, (integrable_norm_rpow_iff hmeas (by simp [hq0]) (by simp)).mp ?_⟩
  rw [ENNReal.toReal_ofReal hq0.le]
  refine ((integral_abs_sq hu).const_mul (B ^ 3)).mono'
    (hmeas.aemeasurable.norm.pow_const q).aestronglyMeasurable ?_
  filter_upwards [hbound] with x hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs]
  have heq : |u x| ^ q = |u x| ^ 2 * |u x| ^ (q-2) := by
    rw [← Real.rpow_two, ← Real.rpow_add_of_nonneg (abs_nonneg _) (by norm_num) (by linarith)]
    ring_nf
  rw [heq, mul_comm (B ^ 3)]
  exact mul_le_mul_of_nonneg_left
    (bounded_power (abs_nonneg _) hx hB (by linarith) (by linarith)) (sq_nonneg _)

private theorem hasDerivAt_absPow (x q : ℝ) (hq : 0 < q) :
    HasDerivAt (fun s : ℝ => |x| ^ s) (|x| ^ q * Real.log |x|) q := by
  rcases (abs_nonneg x).eq_or_lt with h | h
  · rw [← h, Real.zero_rpow hq.ne', zero_mul]
    apply (hasDerivAt_const q (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hq] with s hs
    exact Real.zero_rpow hs.ne'
  · simpa [mul_comm] using (hasDerivAt_id q).const_rpow h

private theorem abs_rpow_four (x : ℝ) : |x| ^ (4 : ℝ) = x^4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_abs,
    abs_of_nonneg (by positivity)]

private theorem localLq_slope {u : X3 → ℝ} (hu : Nearby.State 4 u) (hc : Q4C.Center u) :
    HasDerivAt (fun q : ℝ => localLq q u)
      (∫ x : X3, (u x)^4 * Real.log (u x)) 4 := by
  obtain ⟨B, hB, hbound⟩ := centered_bound hu hc
  have hm := hu.isSolution.1.1.aemeasurable
  let F (q : ℝ) (x : X3) := |u x| ^ q
  let G (q : ℝ) (x : X3) := F q x * Real.log |u x|
  have hFmeas (q : ℝ) : AEStronglyMeasurable (F q) volume :=
    (hm.abs.pow_const q).aestronglyMeasurable
  have hFint : Integrable (F 4) volume := hu.isSolution.1.localLq_integrable hu.isAdmissible.q_pos
  have hGmeas : AEStronglyMeasurable (G 4) volume :=
    ((hFmeas 4).aemeasurable.mul (Real.measurable_log.comp_aemeasurable hm.abs)).aestronglyMeasurable
  have hGbound : ∀ᵐ x ∂volume, ∀ q ∈ Ioo (3 : ℝ) 5, ‖G q x‖ ≤ B^4 * |u x|^2 := by
    filter_upwards [hbound] with x hx q hq
    exact power_log_bound (abs_nonneg _) hx hB hq.1.le hq.2.le
  have hdiff : ∀ᵐ x ∂volume, ∀ q ∈ Ioo (3 : ℝ) 5, HasDerivAt (fun q => F q x) (G q x) q :=
    Eventually.of_forall fun x q hq => hasDerivAt_absPow (u x) q (by linarith [hq.1])
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    (Ioo_mem_nhds (by norm_num : (3 : ℝ) < 4) (by norm_num : (4 : ℝ) < 5))
    (Eventually.of_forall hFmeas) hFint hGmeas hGbound ((integral_abs_sq hu).const_mul _) hdiff).2
  have hG (x : X3) : G 4 x = (u x)^4 * Real.log (u x) := by
    simp only [G, F, abs_rpow_four, Real.log_abs]
  simpa only [localLq, absPow, lebesgue, hG, F] using h

theorem energy_slope {g : ℝ → ℝ} {u : X3 → ℝ} (hu : Nearby.State 4 u)
    (hcenter : Q4C.Center u) (ha : AnalyticAt ℝ g 4) (he : g 4 = energy (Nearby.par 4) u)
    (hg : ∀ᶠ q : ℝ in 𝓝 4, ∀ w : X3 → ℝ, Nearby.Legal q w →
      g q ≤ energy (Nearby.par q) w) :
    HasDerivAt g ((∫ x : X3, (u x)^4 * Real.log (u x))/4 - (∫ x : X3, (u x)^4)/16) 4 := by
  let C (q : ℝ) := localEnergy (Nearby.par q) u
  let D := interaction (Nearby.par 4) u
  let d := (∫ x : X3, (u x)^4 * Real.log (u x))/4 - (∫ x : X3, (u x)^4)/16
  let trial (q : ℝ) := C q / 4 * (C q / C 4)^3
  have hC : 0 < C 4 := hu.localEnergy_pos
  have hD : 0 < D := hu.isPohozaevCompetitor.interaction_pos hu.isAdmissible
  have hbal : 4*D = 9*C 4 := by
    have hb := hu.isPohozaevCompetitor.cost_balance
    change (3 : ℝ) * C 4 = (3 + 1) * D / (2 * (3/2)) at hb
    linarith
  have hrest (q : ℝ) :
      Restoration.restoredEnergy 3 1 (3/2) (C q) D = trial q := by
    unfold Restoration.restoredEnergy Restoration.restoringRatio trial
    norm_num
    rw [hbal]
    field_simp [hC.ne']
  have hdC : HasDerivAt C d 4 := by
    have h := (hasDerivAt_const (4 : ℝ) (massL2 u / 2)).add
      ((localLq_slope hu hcenter).div (hasDerivAt_id 4) (by norm_num))
    have hLq : localLq 4 u = ∫ x : X3, (u x)^4 := by
      apply integral_congr_ae
      exact Eventually.of_forall fun x => abs_rpow_four (u x)
    have heq : 0 + ((∫ x : X3, (u x)^4 * Real.log (u x)) * id 4
        - localLq 4 u * 1) / (id 4)^2 = d := by
      simp only [id_eq, zero_add, mul_one, hLq, d]
      ring
    exact heq ▸ h
  have hdTrial : HasDerivAt trial d 4 := by
    have h := (hdC.div_const 4).mul ((hdC.div_const (C 4)).pow 3)
    convert h using 1
    change d = d / 4 * (C 4 / C 4)^3 + C 4 / 4 *
      (3 * (C 4 / C 4)^(3-1 : ℕ) * (d / C 4))
    rw [div_self hC.ne']
    field_simp [hC.ne']
    ring
  have heq : trial 4 = g 4 := by
    rw [← hrest, he]
    exact hu.isPohozaevCompetitor.restoredEnergy_eq_energy hu.isAdmissible
  have hle : ∀ᶠ q : ℝ in 𝓝 4, g q ≤ trial q := by
    filter_upwards [hg, Ioo_mem_nhds (by norm_num : (3 : ℝ) < 4)
      (by norm_num : (4 : ℝ) < 5)] with q hq hband
    have hp := Nearby.valid hband.1.le
    have hw := trial_memLp hu hcenter hband.1.le hband.2.le
    have hn := hu.isSolution.2.2.1
    have hCost := hw.localEnergy_pos hp hn
    have hcomp := original_restoration_competitor hp u hw hn hCost hD
    have hh := hq _ ((Nearby.leg q _).mpr hcomp)
    rw [original_restoration_energy hp u hCost hD] at hh
    exact hh.trans_eq (hrest q)
  have hmin : IsLocalMin (fun q => trial q - g q) 4 := by
    change ∀ᶠ q : ℝ in 𝓝 4, trial 4 - g 4 ≤ trial q - g q
    rw [heq, sub_self]
    exact hle.mono fun _ h => sub_nonneg.mpr h
  have hdg := ha.differentiableAt.hasDerivAt
  have hd := hmin.hasDerivAt_eq_zero (hdTrial.sub hdg)
  have hd_eq : d = deriv g 4 := sub_eq_zero.mp hd
  change HasDerivAt g d 4
  rwa [hd_eq]

end
end Tf77
