import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Data.Finset.NoncommProd
import Mathlib.Tactic

open scoped commutatorElement

namespace SelectionLeinster

 
def NormalCenterless (G : Type*) [Group G] : Prop :=
  ∀ (N : Subgroup G) [N.Normal], ∀ x : G, (∀ y : G, ⁅x,y⁆ ∈ N) → x ∈ N

theorem NormalCenterless.ofMulEquiv {G Q : Type*} [Group G] [Group Q]
    (e : G ≃* Q) (hQ : NormalCenterless Q) : NormalCenterless G := by
  intro N _ x hx
  let K : Subgroup Q := N.map e.toMonoidHom
  haveI : K.Normal := Subgroup.Normal.map inferInstance _ e.surjective
  have hmem : e x ∈ K := by
    apply hQ K (e x)
    intro y
    obtain ⟨b, rfl⟩ := e.surjective y
    rw [← map_commutatorElement]
    exact Subgroup.mem_map_of_mem e.toMonoidHom (hx b)
  obtain ⟨n, hn, hnx⟩ := hmem
  have : n = x := e.injective hnx
  rwa [← this]

variable {S : Type*} [Fintype S] [DecidableEq S] {H : S → Type*} [∀ s, Group (H s)]

lemma commutator_mulSingle (x : ∀ s, H s) (s : S) (y : H s) :
    ⁅x, Pi.mulSingle s y⁆ = Pi.mulSingle s ⁅x s,y⁆ := by
  funext t
  by_cases ht : t = s
  · subst t
    simp [commutatorElement_def]
  · simp [commutatorElement_def, Pi.mulSingle_eq_of_ne ht]

theorem normalCenterless_pi (hH : ∀ s, NormalCenterless (H s)) :
    NormalCenterless (∀ s, H s) := by
  intro N _ x hx
  have hsingle : ∀ s, Pi.mulSingle s (x s) ∈ N := by
    intro s
    let K : Subgroup (H s) := N.comap (MonoidHom.mulSingle H s)
    haveI : K.Normal := inferInstance
    apply hH s K (x s)
    intro y
    change Pi.mulSingle s ⁅x s,y⁆ ∈ N
    rw [← commutator_mulSingle]
    exact hx _
  rw [← Finset.noncommProd_mulSingle x]
  exact N.noncommProd_mem _ (fun s _ => hsingle s)

theorem normal_pi_mem_iff (hH : ∀ s, NormalCenterless (H s))
    (N : Subgroup (∀ s, H s)) [N.Normal] (x : ∀ s, H s) :
    x ∈ N ↔ ∀ s, Pi.mulSingle s (x s) ∈ N := by
  constructor
  · intro hx s
    let K : Subgroup (H s) := N.comap (MonoidHom.mulSingle H s)
    haveI : K.Normal := inferInstance
    apply hH s K (x s)
    intro y
    change Pi.mulSingle s ⁅x s,y⁆ ∈ N
    rw [← commutator_mulSingle]
    exact Subgroup.commutator_le_left N ⊤
      (Subgroup.commutator_mem_commutator hx (Subgroup.mem_top _))
  · intro hx
    rw [← Finset.noncommProd_mulSingle x]
    exact N.noncommProd_mem _ (fun s _ => hx s)

theorem normalCenterless_iff_quotient (G : Type*) [Group G] :
    NormalCenterless G ↔ ∀ (N : Subgroup G) [N.Normal], Subgroup.center (G ⧸ N) = ⊥ := by
  constructor
  · intro h N _
    apply (Subgroup.center (G ⧸ N)).eq_bot_iff_forall.mpr
    intro q hq
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
    apply (QuotientGroup.eq_one_iff x).mpr
    apply h N x
    intro y
    rw [← QuotientGroup.eq_one_iff]
    change (QuotientGroup.mk' N) ⁅x,y⁆ = 1
    rw [map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp hq (QuotientGroup.mk' N y)).symm
  · intro h N _ x hx
    apply (QuotientGroup.eq_one_iff x).mp
    have hc : QuotientGroup.mk' N x ∈ Subgroup.center (G ⧸ N) := by
      rw [Subgroup.mem_center_iff]
      intro q
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective N q
      apply (commutatorElement_eq_one_iff_mul_comm.mp ?_).symm
      rw [← map_commutatorElement]
      exact (QuotientGroup.eq_one_iff ⁅x,y⁆).mpr (hx y)
    rw [h N, Subgroup.mem_bot] at hc
    exact hc

end SelectionLeinster
