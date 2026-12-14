import Mathlib
import Conjectures.Goldbach.Ogp14Tight.Division

open scoped Classical
open Filter Topology Finset FiniteLevel SieveBalance SieveIndex IdealCount Artin
open OAI.NumberTheory.Transcendence Arith Local
open Artin.DivisionAux
noncomputable section
namespace Tight

variable {r n : ℕ} {G : Type} [AddCommGroup G] [Finite G] (Q : Fin r → G)

lemma tor_index (G : Type) [AddCommGroup G] [Finite G] (n : ℕ) :
    Nat.card (Tor G n) = (nsmulAddMonoidHom (α := G) n).range.index := by
  let f := nsmulAddMonoidHom (α := G) n
  apply Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := f.range))
  change Nat.card f.ker * Nat.card f.range = f.range.index * Nat.card f.range
  rw [f.range.index_mul_card,← AddSubgroup.index_ker,f.ker.card_mul_index]

lemma tor_quot (H : AddSubgroup G) (n : ℕ) :
    Nat.card (Tor (G ⧸ H) n) = (H ⊔ (nsmulAddMonoidHom (α := G) n).range).index := by
  let q := QuotientAddGroup.mk' H
  have h : (nsmulAddMonoidHom (α := G ⧸ H) n).range =
      (nsmulAddMonoidHom (α := G) n).range.map q := by
    rw [AddMonoidHom.map_range]
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective H y
      exact ⟨z,map_nsmul q n z⟩
    · rintro ⟨z,rfl⟩
      exact ⟨q z,(map_nsmul q n z).symm⟩
  rw [tor_index,h,AddSubgroup.index_map, q.range_eq_top_of_surjective
    (QuotientAddGroup.mk'_surjective H),AddSubgroup.index_top,mul_one,
    QuotientAddGroup.ker_mk',sup_comm]

variable [NeZero n]
set_option maxHeartbeats 1000000 in
lemma fiber_card :
    Nat.card (Fiber Q n) = n^r * Nat.card (Tor (G ⧸ (comb Q).range) n) := by
  let N := (nsmulAddMonoidHom (α := G) n).range
  let q := QuotientAddGroup.mk' N
  have hq (x : G) : q (n • x) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,rfl⟩
  have eq (a : Fin r → ℤ) :
      q (pairSum Q (fun i => (a i : ZMod n))) = q (comb Q a) := by
    obtain ⟨v,hv⟩ := carry (l := n) Q a 0
    change pairSum Q (fun i => (a i : ZMod n)) + n • v = comb Q a + n • (0:G) at hv
    simpa only [map_add,hq,add_zero] using congrArg q hv
  let f : Coeff r n →+ G ⧸ N := {
    toFun := fun a => q (pairSum Q a)
    map_zero' := by simp [pairSum]
    map_add' := by
      intro a b
      have h := eq (fun i => (a i).val + ((b i).val : ℤ))
      simp only [Int.cast_add,Int.cast_natCast,ZMod.natCast_zmod_val,comb,
        AddMonoidHom.coe_mk,ZeroHom.coe_mk,add_smul,natCast_zsmul,sum_add_distrib,map_add] at h
      exact h }
  have hr : f.range = (comb Q).range.map q := by
    rw [AddMonoidHom.map_range]
    ext x
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨fun i => (a i).val,by simp only [comb,f,pairSum,AddMonoidHom.comp_apply,AddMonoidHom.coe_mk,ZeroHom.coe_mk,natCast_zsmul]⟩
    · rintro ⟨a,rfl⟩
      exact ⟨fun i => (a i : ZMod n),eq a⟩
  have hi : Nat.card (Tor (G ⧸ (comb Q).range) n) = f.range.index := by
    rw [tor_quot,hr,AddSubgroup.index_map,q.range_eq_top_of_surjective
      (QuotientAddGroup.mk'_surjective N),AddSubgroup.index_top,mul_one,
      QuotientAddGroup.ker_mk']
  have hk (a : Coeff r n) : a ∈ f.ker ↔ ∃ u : G, n • u = pairSum Q a :=
    QuotientAddGroup.eq_zero_iff _
  choose u hu using fun a : f.ker => (hk _).mp a.property
  let k (x : Fiber Q n) : f.ker := ⟨x.val.1,(hk _).mpr ⟨x.val.2,x.property⟩⟩
  let e : Fiber Q n ≃ f.ker × Tor G n := {
    toFun := fun x => (k x,⟨x.val.2-u (k x),by
      change n • (x.val.2-u (k x)) = 0
      rw [smul_sub,hu,x.property]; exact sub_self _⟩)
    invFun := fun a => ⟨(a.1.val,a.2.val+u a.1),by
      change n • (a.2.val+u a.1) = _
      rw [smul_add,hu,show n • a.2.val = 0 from a.2.property,zero_add]⟩
    left_inv := fun x => Subtype.ext (Prod.ext rfl (sub_add_cancel ..))
    right_inv := fun y => Prod.ext rfl (Subtype.ext (add_sub_cancel_right ..)) }
  have hc : Nat.card (Coeff r n) = n^r := by simp [Coeff,Nat.card_eq_fintype_card,ZMod.card]
  rw [Nat.card_congr e,Nat.card_prod,tor_index,AddSubgroup.index_eq_card N,
    ← f.range.index_mul_card,hi,← hc,← f.ker.card_mul_index,AddSubgroup.index_ker]
  ring
