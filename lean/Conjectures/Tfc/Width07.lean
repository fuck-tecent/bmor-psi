import Mathlib
open Filter

theorem Conjectures.Tfc.Width07 : (by
    classical
    exact ∀ {X : Type*} [TopologicalSpace X] [T2Space X] (K : Set X) (A h : X → ℝ), IsCompact K → K.Nonempty → ContinuousOn A K → ContinuousOn h K → ∀ f : ℝ → ℝ, (∀ t : ℝ, IsLeast (Set.image (fun x => A x + t * h x) K) (f t)) → ∀ l : ℝ, IsLeast (Set.image h (K ∩ {x | A x = f 0})) l → HasDerivWithinAt f l (Set.Ici 0) 0) := by
  classical
  intro X _ _ K A h hc hn ca ch f hf l hl
  obtain ⟨z, ⟨hz, hzA⟩, hzl⟩ := hl.1
  change A z = f 0 at hzA
  have amin (x) (hx : x ∈ K) : f 0 ≤ A x := by
    simpa using (hf 0).2 (Set.mem_image_of_mem (fun x => A x + 0 * h x) hx)
  have sl (t : ℝ) : slope f 0 t = (f t - f 0)/t := by
    simp [slope, div_eq_inv_mul]
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have eqset : Set.Ici (0:ℝ) \ {0} = Set.Ioi 0 := by ext t; simp only [Set.mem_sdiff, Set.mem_Ici, Set.mem_singleton_iff, Set.mem_Ioi]; exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun h => ⟨h.le,h.ne'⟩⟩
  rw [eqset]
  have ht : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  apply tendsto_order.mpr
  constructor
  · intro b hb
    let B := K ∩ h ⁻¹' Set.Iic b
    have cb : IsCompact B := ch.lowerSemicontinuousOn.isCompact_inter_preimage_Iic hc b
    have lower (t : ℝ) (ht' : 0 < t) (hh : ∀ x ∈ B, t*b < A x - f 0 + t*h x) :
        b < slope f 0 t := by
      obtain ⟨x,hx,he⟩ := (hf t).1
      rw [sl, lt_div_iff₀ ht', ← he]
      by_cases H : h x ≤ b
      · linarith [hh x ⟨hx,H⟩]
      · nlinarith [mul_pos ht' (sub_pos.mpr (lt_of_not_ge H)), amin x hx]
    by_cases H : B.Nonempty
    · obtain ⟨w,hw,hwmin⟩ := cb.exists_isMinOn H (ca.mono Set.inter_subset_left)
      obtain ⟨v,hv,hvmin⟩ := hc.exists_isMinOn hn ch
      have gap : f 0 < A w := by
        refine lt_of_le_of_ne (amin w hw.1) ?_
        intro eq
        have hh := hl.2 (Set.mem_image_of_mem h (show w ∈ K ∩ {x | A x = f 0} from ⟨hw.1,eq.symm⟩))
        have lo : h w ≤ b := hw.2
        linarith
      have tend : Filter.Tendsto (fun t : ℝ => t * (b-h v)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * (b-h v))) :=
        tendsto_nhdsWithin_of_tendsto_nhds (Filter.Tendsto.mul tendsto_id tendsto_const_nhds)
      filter_upwards [ht, tend.eventually_lt_const (show 0*(b-h v) < A w-f 0 by linarith)] with t tp sm
      apply lower t tp
      intro x hx
      have h1 : A w ≤ A x := hwmin hx
      have h2 : h v ≤ h x := hvmin hx.1
      nlinarith [mul_le_mul_of_nonneg_left h2 tp.le]
    · filter_upwards [ht] with t tp
      exact lower t tp (fun x hx => (H ⟨x,hx⟩).elim)
  · intro b hb
    filter_upwards [ht] with t tp
    have hu := (hf t).2 (Set.mem_image_of_mem (fun x => A x + t * h x) hz)
    change f t ≤ A z + t * h z at hu
    rw [sl, div_lt_iff₀ tp]
    rw [hzA,hzl] at hu
    nlinarith [mul_pos tp (sub_pos.mpr hb)]
