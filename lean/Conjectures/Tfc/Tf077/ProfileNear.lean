import Conjectures.Tfc.Tf077.ProfileInverse
import Conjectures.Tfc.Tf077.Joint

namespace Tf77

open TfcRoute251 Route255Cert

noncomputable section

private theorem valAt_ref_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {q : ℝ}, 3 ≤ q → q ≤ 5 → |q - 4| < δ →
      ∀ t : I, |Nearby.valAt t q (yStarField t) - WStarField t| < ε := by
  let S : Set (ℝ × I) := Set.Icc 3 5 ×ˢ Set.univ
  let f : ℝ × I → ℝ := fun qt => Nearby.valAt qt.2 qt.1 (yStarField qt.2)
  have hv : Continuous (fun qt : ℝ × I => vI qt.2) := continuous_vI.comp continuous_snd
  have hy : Continuous (fun qt : ℝ × I => yStarField qt.2) := yStarField.continuous.comp continuous_snd
  have hE : Continuous (fun qt : ℝ × I => 2 * qt.1 - 4) :=
    (continuous_fst.const_mul 2).sub continuous_const
  have hE' : Continuous (fun qt : ℝ × I => 2 * qt.1 - 3) :=
    (continuous_fst.const_mul 2).sub continuous_const
  have hc : ContinuousOn f S :=
    hy.continuousOn.add
      ((hv.continuousOn.rpow hE.continuousOn (fun p hp => Or.inr (by
        have h : 3 ≤ p.1 := hp.1.1
        linarith only [h]))).mul
        (hy.continuousOn.rpow hE'.continuousOn (fun p _ => Or.inl (yStar_pos p.2).ne')))
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_univ : IsCompact S).uniformContinuousOn_of_continuous hc) ε hε
  refine ⟨δ, hδ, fun {q} hq₁ hq₂ hq t => ?_⟩
  have ha : (q, t) ∈ S := ⟨⟨hq₁, hq₂⟩, Set.mem_univ _⟩
  have hb : ((4 : ℝ), t) ∈ S := ⟨⟨by norm_num, by norm_num⟩, Set.mem_univ _⟩
  have hh := hd (q, t) ha (4, t) hb (by
    simpa only [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg (q - 4))] using hq)
  simpa only [Real.dist_eq, f, Nearby.val_ref] using hh

/-- A small normalized potential difference and a small exponent change
give uniform control of the logarithm of the scalar amplitude. -/
theorem profile_log_near {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ {q : ℝ}, |q - 4| < δ →
      ∀ (Y W : Field), (∀ t : I, 0 ≤ Y t) →
        (∀ t : I, Nearby.valAt t q (Y t) = W t) →
        (∀ t : I, |W t - WStarField t| ≤ δ) →
        ∃ z : Field, ‖z - zStar‖ < r ∧
          (∀ t : I, Real.exp (z t) = Y t) := by
  let T : Set ℝ := Set.Icc (1 / 40) 2
  have hT : ContinuousOn Real.log T :=
    Real.continuousOn_log.mono (fun _ ht => ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 40).trans_le ht.1))
  obtain ⟨ρ, hρ, hlog⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc : IsCompact T).uniformContinuousOn_of_continuous hT) r hr
  let a := min ρ (1 / 40)
  have ha : 0 < a := lt_min hρ (by norm_num)
  obtain ⟨d, hd, hshift⟩ := valAt_ref_uniform (half_pos ha)
  let δ := min d (a / 2)
  have hδ : 0 < δ := lt_min hd (half_pos ha)
  have hδ₁ : δ ≤ a / 2 := min_le_right _ _
  have ha₁ : a ≤ 1 / 40 := min_le_right _ _
  have hδsmall : δ < 1 := by linarith only [hδ₁, ha₁]
  refine ⟨δ, hδ, hδsmall, fun {q} hq Y W hY hVal hW => ?_⟩
  have hq₁ : 3 ≤ q := by linarith only [(abs_lt.mp hq).1, hδsmall]
  have hq₂ : q ≤ 5 := by linarith only [(abs_lt.mp hq).2, hδsmall]
  have hdist (t : I) : |Y t - yStarField t| < a := by
    have hs := hshift hq₁ hq₂ (hq.trans_le (min_le_left _ _)) t
    calc
      _ ≤ |Nearby.valAt t q (Y t) - Nearby.valAt t q (yStarField t)| :=
        profile_val_gap hq₁ t (hY t) (yStar_pos t).le
      _ ≤ |W t - WStarField t| + |Nearby.valAt t q (yStarField t) - WStarField t| := by
        rw [hVal t, abs_sub_comm (Nearby.valAt t q (yStarField t)) (WStarField t)]
        exact abs_sub_le _ _ _
      _ < _ := by linarith only [hW t, hs, hδ₁]
  have hYT (t : I) : Y t ∈ T := by
    have h := abs_lt.mp (hdist t)
    have hh := yStar_bounds t
    exact ⟨by linarith only [h.1, hh.1, ha₁], by linarith only [h.2, hh.2, ha₁]⟩
  have hYpos (t : I) : 0 < Y t := (by norm_num : (0 : ℝ) < 1 / 40).trans_le (hYT t).1
  let z : Field := ⟨fun t => Real.log (Y t), Y.continuous.log (fun t => (hYpos t).ne')⟩
  refine ⟨z, (ContinuousMap.norm_lt_iff _ hr).mpr ?_, fun t => Real.exp_log (hYpos t)⟩
  intro t
  have hstarT : yStarField t ∈ T := by
    have h := yStar_bounds t
    exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  have hdρ : dist (Y t) (yStarField t) < ρ := by
    rw [Real.dist_eq]
    exact (hdist t).trans_le (min_le_left _ _)
  change ‖Real.log (Y t) - zStar t‖ < r
  rw [zStar_apply, Real.norm_eq_abs, ← Real.dist_eq]
  exact hlog (Y t) (hYT t) (yStarField t) hstarT hdρ

end

end Tf77
