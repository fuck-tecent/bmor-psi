import Conjectures.Tfc.Route256.TiltSlope
namespace GroundTilt
open Set Filter Topology
variable {X : Type*} [TopologicalSpace X]
theorem right_tilt (K : Set X) (hk : IsCompact K) (A c : X → ℝ)
    (ha : Continuous A) (hc : Continuous c) (a m : ℝ) (hA : ∀ x ∈ K, a ≤ A x)
    (hM : ∀ x ∈ K, A x = a → m ≤ c x) (hz : ∃ z ∈ K, A z = a ∧ c z = m) :
    HasDerivWithinAt (fun s : ℝ => sInf ((fun x => A x+s*c x) '' K)) m (Ici 0) 0 := by
  obtain ⟨z,hz,hza,hzm⟩ := hz
  let f := fun s : ℝ => sInf ((fun x => A x+s*c x) '' K)
  have low (s l : ℝ) (h : ∀ x ∈ K, l ≤ A x+s*c x) : l ≤ f s :=
    le_csInf ⟨_,⟨z,hz,rfl⟩⟩ (by rintro _ ⟨x,hx,rfl⟩; exact h x hx)
  have high (s : ℝ) : f s ≤ a+s*m := by
    have hb : BddBelow ((fun x => A x+s*c x) '' K) := (hk.image (ha.add (continuous_const.mul hc))).bddBelow
    simpa only [hza,hzm] using (csInf_le hb (Set.mem_image_of_mem (fun x => A x+s*c x) hz))
  have h0 : f 0 = a := le_antisymm (by simpa using high 0) (low _ _ (by simpa using hA))
  change HasDerivWithinAt f m _ _
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε he
  obtain ⟨δ,hd,hδ⟩ := lower_tilt_near K hk A c ha hc a m hA hM (ε/2) (by linarith)
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds] with s hs hsd
  have hp : 0 < s := lt_of_le_of_ne hs.1 (fun heq => hs.2 (by simp [← heq]))
  have hl := low s (a+s*(m-ε/2)) (hδ s ⟨hp.le,hsd.le⟩)
  have hu := high s
  have hsl : slope f 0 s = (f s-a)/s := by simp [slope_def_field,h0]
  rw [hsl,Real.dist_eq,abs_lt]
  constructor
  · have h := (le_div_iff₀ hp).mpr (show (m-ε/2)*s ≤ f s-a by linarith [hl])
    linarith
  · have h := (div_le_iff₀ hp).mpr (show f s-a ≤ m*s by linarith [hu])
    linarith
end GroundTilt
