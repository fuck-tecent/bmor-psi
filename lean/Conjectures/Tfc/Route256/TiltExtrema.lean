import Conjectures.Tfc.Route256.LeftTilt
import Conjectures.Tfc.Route256.Tilt
namespace GroundTilt
open Set Filter Topology
variable {X : Type*} [TopologicalSpace X]
theorem tilt_extrema (K : Set X) (hk : IsCompact K) (hne : K.Nonempty)
    (A c : X → ℝ) (ha : Continuous A) (hc : Continuous c) :
    let a := sInf (A '' K)
    let M := {x | x ∈ K ∧ A x = a}
    let lo := sInf (c '' M)
    let hi := sSup (c '' M)
    let f := fun s : ℝ => sInf ((fun x => A x+s*c x) '' K)
    M.Nonempty ∧ IsCompact M ∧ HasDerivWithinAt f lo (Ici 0) 0 ∧
      HasDerivWithinAt f hi (Iic 0) 0 ∧ 0 ≤ hi-lo ∧
      ∀ s : ℝ, 0 < s → hi-lo ≤ (2*a-f s-f (-s))/s := by
  intro a M lo hi f
  obtain ⟨z,hz,hza⟩ := (hk.image ha).sInf_mem (hne.image A)
  have hn : M.Nonempty := ⟨z,hz,hza⟩
  have hm : IsCompact M := hk.inter_right (isClosed_eq ha continuous_const)
  have him := hm.image hc
  obtain ⟨x,hx,hlo⟩ := him.sInf_mem (hn.image c)
  obtain ⟨y,hy,hhi⟩ := him.sSup_mem (hn.image c)
  have hA (z) (hz : z ∈ K) : a ≤ A z := csInf_le (hk.image ha).bddBelow ⟨z,hz,rfl⟩
  have hl (z) (hz : z ∈ M) : lo ≤ c z := csInf_le him.bddBelow ⟨z,hz,rfl⟩
  have hh (z) (hz : z ∈ M) : c z ≤ hi := le_csSup him.bddAbove ⟨z,hz,rfl⟩
  refine ⟨hn,hm,right_tilt K hk A c ha hc a lo hA (fun z h he => hl z ⟨h,he⟩)
    ⟨x,hx.1,hx.2,hlo⟩,left_tilt K hk A c ha hc a hi hA (fun z h he => hh z ⟨h,he⟩)
    ⟨y,hy.1,hy.2,hhi⟩,sub_nonneg.mpr ((hl z ⟨hz,hza⟩).trans (hh z ⟨hz,hza⟩)),?_⟩
  intro s hs
  have bounded (t : ℝ) : BddBelow ((fun z => A z+t*c z) '' K) :=
    (hk.image (ha.add (continuous_const.mul hc))).bddBelow
  have h := finite_tilt K A c x y hx.1 hy.1 (hy.2.trans hx.2.symm) s hs (bounded s) (bounded (-s))
  simpa only [f,show c y = hi from hhi,show c x = lo from hlo,show A x = a from hx.2] using h
end GroundTilt
