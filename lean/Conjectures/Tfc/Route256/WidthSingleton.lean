import Mathlib
namespace GroundTilt
open Set
theorem width_zero_iff {ι : Type*} (M : Set (ι → ℝ)) (hn : M.Nonempty) (hk : IsCompact M) :
    (∀ i, sSup ((fun x : ι → ℝ => x i) '' M) = sInf ((fun x : ι → ℝ => x i) '' M)) ↔
      M.Subsingleton := by
  constructor
  · intro hw x hx y hy
    funext i
    have hk' := hk.image (continuous_apply i)
    have bounds (z : ι → ℝ) (hz : z ∈ M) :
        sInf ((fun x : ι → ℝ => x i) '' M) ≤ z i ∧ z i ≤ sSup ((fun x : ι → ℝ => x i) '' M) :=
      ⟨csInf_le hk'.bddBelow ⟨z,hz,rfl⟩,le_csSup hk'.bddAbove ⟨z,hz,rfl⟩⟩
    have h1 := bounds x hx
    have h2 := bounds y hy
    linarith [hw i]
  · intro hs i
    obtain ⟨z,hz⟩ := hn
    have he : M = {z} := Set.Subsingleton.eq_singleton_of_mem hs hz
    simp [he]
end GroundTilt
