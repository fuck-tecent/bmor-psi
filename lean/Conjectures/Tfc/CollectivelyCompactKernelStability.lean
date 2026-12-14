import Mathlib

open Filter

set_option maxHeartbeats 600000 in
theorem Conjectures.Tfc.CollectivelyCompactKernelStability : (by
  classical
  exact
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
    ∀ T : E →L[ℝ] E, ∀ A : ℕ → E →L[ℝ] E,
      (∀ x, Filter.Tendsto (fun j => A j x) Filter.atTop (nhds (T x))) →
      (∃ K : Set E, IsCompact K ∧ ∀ j x, ‖x‖ ≤ 1 → A j x ∈ K) →
      (∀ x, T x = x → x = 0) →
      ∃ c : ℝ, 0 < c ∧ ∃ J : ℕ, ∀ j ≥ J, ∀ x, c * ‖x‖ ≤ ‖x - A j x‖) := by
  intro E _ _ _ T A hT hc hfix
  obtain ⟨K,hK,hA⟩ := hc
  obtain ⟨M,hM⟩ := hK.isBounded.exists_norm_le
  have hop (j : ℕ) : ‖A j‖ ≤ max M 0 :=
    ContinuousLinearMap.opNorm_le_of_unit_norm (le_max_right _ _)
      (fun x hx => (hM _ (hA j x hx.le)).trans (le_max_left _ _))
  by_contra! h
  have hseq (n : ℕ) : ∃ j ≥ n, ∃ u : E, ‖u‖ = 1 ∧
      ‖u - A j u‖ < 1/((n : ℝ) + 1) := by
    obtain ⟨j,hj,x,hx⟩ := h (1/((n : ℝ) + 1)) (by positivity) n
    have hn : x ≠ 0 := by rintro rfl; simp at hx
    have hp := norm_pos_iff.mpr hn
    refine ⟨j,hj,‖x‖⁻¹ • x, ?_, ?_⟩
    · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
    · rw [map_smul,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
        inv_mul_lt_iff₀ hp, mul_comm ‖x‖]
      exact hx
  choose j hj u hu he using hseq
  have h0 : Tendsto (fun n => u n - A (j n) (u n)) atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (he n).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨v,_,φ,hφ,hv⟩ := hK.tendsto_subseq
    (x := fun n => A (j n) (u n)) (fun n => hA _ _ (hu n).le)
  have hlim : Tendsto (fun n => u (φ n)) atTop (nhds v) := by
    simpa [Function.comp_def] using (h0.comp hφ.tendsto_atTop).add hv
  have ht : Tendsto (fun n => A (j (φ n)) v) atTop (nhds (T v)) :=
    (hT v).comp ((tendsto_atTop_mono hj tendsto_id).comp hφ.tendsto_atTop)
  have hd : Tendsto (fun n => A (j (φ n)) (u (φ n) - v)) atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n =>
      ((A (j (φ n))).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hop _) (norm_nonneg _)))
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hlim).const_mul (max M 0)
  have hv' : Tendsto (fun n => A (j (φ n)) (u (φ n))) atTop (nhds (T v)) := by
    simpa [map_sub] using hd.add ht
  have hz := hfix v (tendsto_nhds_unique hv' hv)
  have hn : ‖v‖ = 1 := tendsto_nhds_unique hlim.norm (by simpa only [hu] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds 1)))
  simp [hz] at hn
