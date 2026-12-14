import Mathlib
open Filter

theorem Conjectures.Tfc.Width08 : (by
    classical
    exact ∀ {X : Type*} [TopologicalSpace X] [T2Space X] (K : Set X) (A h : X → ℝ), IsCompact K → K.Nonempty → ContinuousOn A K → ContinuousOn h K → ∀ f : ℝ → ℝ, (∀ t : ℝ, IsLeast (Set.image (fun x => A x + t * h x) K) (f t)) → ∀ u : ℝ, IsGreatest (Set.image h (K ∩ {x | A x = f 0})) u → HasDerivWithinAt f u (Set.Iic 0) 0) := by
  classical
  intro X _ _ K A h hc hn ca ch f hf u hu
  obtain ⟨z, ⟨hz, hzA⟩, hzu⟩ := hu.1
  change A z = f 0 at hzA
  have amin (x) (hx : x ∈ K) : f 0 ≤ A x := by
    simpa using (hf 0).2 (Set.mem_image_of_mem (fun x => A x + 0 * h x) hx)
  have sl (t : ℝ) : slope f 0 t = (f t - f 0)/t := by simp [slope, div_eq_inv_mul]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have eqset : Set.Iic (0:ℝ) \ {0} = Set.Iio 0 := by
    ext t
    simp only [Set.mem_sdiff, Set.mem_Iic, Set.mem_singleton_iff, Set.mem_Iio]
    exact ⟨fun h => lt_of_le_of_ne h.1 h.2, fun h => ⟨h.le,h.ne⟩⟩
  rw [eqset]
  have ht : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Iio 0), t < 0 := self_mem_nhdsWithin
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [ht] with t tn
    have hv := (hf t).2 (Set.mem_image_of_mem (fun x => A x + t * h x) hz)
    change f t ≤ A z + t * h z at hv
    rw [sl, lt_div_iff_of_neg tn]
    rw [hzA,hzu] at hv
    nlinarith [mul_neg_of_neg_of_pos tn (sub_pos.mpr hb)]
  · intro b hb
    let B := K ∩ h ⁻¹' Set.Ici b
    have cb : IsCompact B := ch.upperSemicontinuousOn.isCompact_inter_preimage_Ici hc b
    have upper (t : ℝ) (tn : t < 0) (hh : ∀ x ∈ B, t*b < A x - f 0 + t*h x) :
        slope f 0 t < b := by
      obtain ⟨x,hx,he⟩ := (hf t).1
      rw [sl, div_lt_iff_of_neg tn, ← he]
      by_cases H : b ≤ h x
      · linarith [hh x ⟨hx,H⟩]
      · nlinarith [mul_neg_of_neg_of_pos tn (sub_pos.mpr (lt_of_not_ge H)), amin x hx]
    by_cases H : B.Nonempty
    · obtain ⟨w,hw,hwmin⟩ := cb.exists_isMinOn H (ca.mono Set.inter_subset_left)
      obtain ⟨v,hv,hvmax⟩ := hc.exists_isMaxOn hn ch
      have gap : f 0 < A w := by
        refine lt_of_le_of_ne (amin w hw.1) ?_
        intro eq
        have hh := hu.2 (Set.mem_image_of_mem h (show w ∈ K ∩ {x | A x = f 0} from ⟨hw.1,eq.symm⟩))
        have lo : b ≤ h w := hw.2
        linarith
      have tend : Filter.Tendsto (fun t : ℝ => t * (b-h v)) (nhdsWithin 0 (Set.Iio 0)) (nhds (0 * (b-h v))) :=
        tendsto_nhdsWithin_of_tendsto_nhds (Filter.Tendsto.mul tendsto_id tendsto_const_nhds)
      filter_upwards [ht, tend.eventually_lt_const (show 0*(b-h v) < A w-f 0 by linarith)] with t tn sm
      apply upper t tn
      intro x hx
      have h1 : A w ≤ A x := hwmin hx
      have h2 : h x ≤ h v := hvmax hx.1
      nlinarith [mul_le_mul_of_nonpos_left h2 tn.le]
    · filter_upwards [ht] with t tn
      exact upper t tn (fun x hx => (H ⟨x,hx⟩).elim)
