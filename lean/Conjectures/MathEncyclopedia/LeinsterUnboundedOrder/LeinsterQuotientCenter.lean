import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.LeinsterProductNormal
import Mathlib.GroupTheory.Subgroup.Center

open scoped commutatorElement

namespace SelectionLeinster

variable {B Q : Type*} [Group B] [Group Q]

 
theorem quotient_center_eq_image_kernel (q : B →* Q) (hq : Function.Surjective q)
    (hker : q.ker ≤ Subgroup.center B) (hQ : NormalCenterless Q)
    (N : Subgroup B) [N.Normal] :
    Subgroup.center (B ⧸ N) = q.ker.map (QuotientGroup.mk' N) := by
  let K : Subgroup Q := N.map q
  haveI : K.Normal := Subgroup.Normal.map inferInstance _ hq
  ext z
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N z
  constructor
  · intro hx
    have hqx : q x ∈ K := by
      apply hQ K (q x)
      intro y
      obtain ⟨b, rfl⟩ := hq y
      have hcomm : ⁅x,b⁆ ∈ N := by
        apply (QuotientGroup.eq_one_iff ⁅x,b⁆).mp
        change (QuotientGroup.mk' N) ⁅x,b⁆ = 1
        rw [map_commutatorElement]
        exact commutatorElement_eq_one_iff_mul_comm.mpr
          (Subgroup.mem_center_iff.mp hx (QuotientGroup.mk' N b)).symm
      rw [← map_commutatorElement]
      exact Subgroup.mem_map_of_mem q hcomm
    obtain ⟨n, hn, hnx⟩ := hqx
    refine ⟨n⁻¹ * x, ?_, ?_⟩
    · change q (n⁻¹ * x) = 1
      simp [hnx]
    · have hnπ : (QuotientGroup.mk' N) n = 1 := (QuotientGroup.eq_one_iff n).mpr hn
      change (QuotientGroup.mk' N) (n⁻¹ * x) = (QuotientGroup.mk' N) x
      rw [map_mul, map_inv, hnπ, inv_one, one_mul]
  · rintro ⟨y, hy, hπ⟩
    rw [← hπ, Subgroup.mem_center_iff]
    intro z
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective N z
    have hyc := Subgroup.mem_center_iff.mp (hker hy) b
    simpa only [map_mul] using congrArg (QuotientGroup.mk' N) hyc

end SelectionLeinster
