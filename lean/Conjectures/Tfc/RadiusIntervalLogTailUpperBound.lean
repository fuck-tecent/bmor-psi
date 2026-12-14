import Mathlib

open MeasureTheory intervalIntegral Set Filter Topology

-- Work up to b < 1. The omitted endpoint term has favorable sign,
-- so only the primitive of the given integrable function needs a limit.
private theorem log_tail_bound (a A B : ℝ) (ha : a < 1) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (f : ℝ → ℝ) (hf : IntervalIntegrable f volume a 1)
    (hh : ∀ t ∈ Ioo a 1, f t ≤ A + B * Real.log (2 / (1-t)) ^ 2) :
    (∫ t in a..1, f t) ≤ (1-a) * (A + B * (Real.log (2 / (1-a)) ^ 2 +
      2 * Real.log (2 / (1-a)) + 2)) := by
  let L := fun t : ℝ => Real.log (2 / (1-t))
  let F := fun t : ℝ => (t-1) * (A + B * (L t ^ 2 + 2 * L t + 2))
  let g := fun t : ℝ => A + B * L t ^ 2
  have dL (t : ℝ) (ht : t < 1) : HasDerivAt L (1 / (1-t)) t := by
    have hn : 0 < 1-t := sub_pos.mpr ht
    convert ((hasDerivAt_const t (2 : ℝ)).div ((hasDerivAt_id' t).const_sub 1) hn.ne').log
      (show (2:ℝ) / (1-t) ≠ 0 by positivity) using 1
    simp only [Pi.div_apply]
    field_simp
    ring
  have dF (t : ℝ) (ht : t < 1) : HasDerivAt F (g t) t := by
    have hn : 0 < 1-t := sub_pos.mpr ht
    have h := dL t ht
    convert ((hasDerivAt_id' t).sub_const 1).mul
      (((((h.pow 2).add (h.const_mul 2)).add_const 2).const_mul B).const_add A) using 1
    dsimp [g]
    field_simp
    ring
  have hc : ContinuousWithinAt (fun b => ∫ t in a..b, f t) (Icc a 1) 1 := by
    apply continuousWithinAt_primitive (measure_singleton _)
    rwa [min_self,max_eq_right ha.le]
  apply le_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_of_mem (Icc_mem_nhdsLT ha)))
  filter_upwards [Ioo_mem_nhdsLT ha] with b hb
  have hgi : IntervalIntegrable g volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb.1.le]
    intro t ht
    exact (continuousAt_const.add (continuousAt_const.mul
      ((dL t (ht.2.trans_lt hb.2)).continuousAt.pow 2))).continuousWithinAt
  have hi := integral_mono_on_of_le_Ioo hb.1.le
    (hf.mono_set (by rw [uIcc_of_le ha.le, uIcc_of_le hb.1.le]
                     exact Icc_subset_Icc_right hb.2.le)) hgi
    (fun t ht => hh t ⟨ht.1,ht.2.trans hb.2⟩)
  rw [integral_eq_sub_of_hasDerivAt (f := F) (fun t ht =>
    dF t (((uIcc_of_le hb.1.le) ▸ ht : t ∈ Icc a b).2.trans_lt hb.2)) hgi] at hi
  have hs : 0 ≤ L b ^ 2 + 2 * L b + 2 := by nlinarith [sq_nonneg (L b + 1)]
  have hn : F b ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb.2.le)
    (add_nonneg hA (mul_nonneg hB hs))
  change (∫ t in a..b, f t) ≤ (1-a) * (A + B * (L a ^ 2 + 2 * L a + 2))
  apply hi.trans
  simp only [F] at hn ⊢
  linarith only [hn]

theorem Conjectures.Tfc.RadiusIntervalLogTailUpperBound : (by
    classical
    exact
      ∀ (n : ℕ) (a U : ℕ → ℝ) (η A B : ℝ) (f : ℝ → ℝ),
        let I := Set.Ioo (0 : ℝ) 1
        0 < η → η < 1 → a 0 = 0 → a n = 1 - η →
        (∀ i < n, a i ≤ a (i + 1)) → 0 ≤ A → 0 ≤ B →
        MeasureTheory.IntegrableOn f I →
        (∀ i < n, ∀ t ∈ Set.Ioo (a i) (a (i + 1)), f t ≤ U i * t ^ 2) →
        (∀ t ∈ Set.Ioo (1 - η) 1, f t ≤ A + B * (Real.log (2 / (1 - t))) ^ 2) →
        (∫ t in I, f t) ≤
          Finset.sum (Finset.range n) (fun i => U i * ((a (i + 1)) ^ 3 - (a i) ^ 3) / 3) +
          η * (A + B * ((Real.log (2 / η)) ^ 2 + 2 * Real.log (2 / η) + 2))) := by
  intro n a U η A B f I hη hη' ha hn hmono hA hB hf hcell htail
  have step (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
      IntervalIntegrable f volume u v :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le huv).mpr
      (hf.mono_set (Ioo_subset_Ioo hu hv))
  have sub (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n) : a i ≤ a j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih => exact (ih (by omega)).trans (hmono j hj)
  have hparts (i : ℕ) (hi : i < n) : IntervalIntegrable f volume (a i) (a (i+1)) :=
    step _ _ (ha ▸ sub 0 i (Nat.zero_le _) hi.le) (hmono i hi)
      ((sub _ _ hi le_rfl).trans (by linarith))
  have h₁ : (∫ t in (0:ℝ)..1-η, f t) ≤
      ∑ i ∈ Finset.range n, U i * (a (i+1)^3 - a i^3) / 3 := by
    have he := sum_integral_adjacent_intervals hparts
    rw [ha,hn] at he
    rw [← he]
    refine Finset.sum_le_sum fun i hi => ?_
    have h := Finset.mem_range.mp hi
    have hm := integral_mono_on_of_le_Ioo (hmono i h) (hparts i h)
      (g := fun t => U i * t ^ 2) (by apply Continuous.intervalIntegrable; fun_prop) (hcell i h)
    rw [intervalIntegral.integral_const_mul, integral_pow] at hm
    norm_num at hm
    linarith
  have h₂ := step (1-η) 1 (by linarith) (by linarith) le_rfl
  have ht := log_tail_bound (1-η) A B (by linarith) hA hB f h₂ htail
  rw [sub_sub_cancel] at ht
  change (∫ t in Ioo (0:ℝ) 1, f t) ≤ _
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_of_le zero_le_one,
    ← integral_add_adjacent_intervals (step 0 (1-η) le_rfl (by linarith) (by linarith)) h₂]
  exact add_le_add h₁ ht
