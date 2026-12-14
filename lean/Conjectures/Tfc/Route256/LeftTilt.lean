import Conjectures.Tfc.Route256.TiltDerivative
namespace GroundTilt
open Set Filter Topology
variable {X : Type*} [TopologicalSpace X]
theorem left_tilt (K : Set X) (hk : IsCompact K) (A c : X → ℝ)
    (ha : Continuous A) (hc : Continuous c) (a m : ℝ) (hA : ∀ x ∈ K, a ≤ A x)
    (hM : ∀ x ∈ K, A x = a → c x ≤ m) (hz : ∃ z ∈ K, A z = a ∧ c z = m) :
    HasDerivWithinAt (fun s : ℝ => sInf ((fun x => A x+s*c x) '' K)) m (Iic 0) 0 := by
  obtain ⟨z,hz,hza,hzm⟩ := hz
  have hr := right_tilt K hk A (fun x => -c x) ha hc.neg a (-m) hA
    (fun x hx h => neg_le_neg (hM x hx h)) ⟨z,hz,hza,congrArg Neg.neg hzm⟩
  have hd : HasDerivWithinAt (fun s : ℝ => -s) (-1) (Iic 0) 0 := (hasDerivAt_id (0:ℝ)).neg.hasDerivWithinAt
  have hmaps : MapsTo (fun s : ℝ => -s) (Iic 0) (Ici 0) := by
    intro s hs
    change 0 ≤ -s
    exact neg_nonneg.mpr (show s ≤ 0 from hs)
  have hr' := hr.comp (0:ℝ) hd (by simpa using hmaps)
  simpa [Function.comp_def] using hr'
end GroundTilt
